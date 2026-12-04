/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.CKInversion

/-!
# The generalized Cauchy kernels

[DSS92, III.3.1, p. 333]. For `Pₖ` homogeneous monogenic of degree `k` in `x ∈ ℝⁿ`, the function
`Pₖ(x)` of `(x₀, x)` is monogenic on `ℝ^{n+1}`
(`smoothCKMonogenicOnNhd_cliffordPolynomialRealize_snd`), and its Kelvin inversion is `(−1)ᵏ`
times the generalized Cauchy kernel

`Eₖ(x) = x̄ Pₖ(x)/|x|^{n+1+2k}`   (`ckInversion_cliffordPolynomialRealize_snd`),

which is therefore monogenic off the origin (`smoothCKMonogenicOnNhd_generalizedCauchyKernel`) and
homogeneous of degree `−(n + k)` (`generalizedCauchyKernel_smul`): the source's
`x̄ Pₖ(x)/|x|^{m+1+2k} ∈ M⁻(m + 1; k)`. For `k = 0`, `P = 1`, it is the Cauchy kernel.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **`Pₖ(x)` is monogenic as a function of `(x₀, x)`**: `(∂₀ + D) Pₖ = D Pₖ = 0`. -/
theorem smoothCKMonogenicOnNhd_cliffordPolynomialRealize_snd {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    SmoothCKMonogenicOnNhd (fun p => cliffordPolynomialRealize n P p.2) univ := by
  obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hCR : AxialCauchyRiemannOn ((n : ℝ) + 2 * (k : ℝ)) (fun _ => 1) (fun _ => 0) univ :=
    ⟨fun q _ => by simp [axialTimeDeriv, axialRadialDeriv],
      fun q _ => by simp [axialTimeDeriv, axialRadialDeriv]⟩
  have h := smoothCKMonogenicOnNhd_smoothAxialMul (lam := (k : ℝ)) hCR isOpen_univ
    contDiffOn_const contDiffOn_const (polynomialMonogenic_realize_smoothMonogenic hmono)
    (smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous hhom)
  have hfun : smoothAxialMul n (fun _ => 1) (fun _ => 0) (cliffordPolynomialRealize n P) =
      fun p => cliffordPolynomialRealize n P p.2 := by
    funext p
    simp [smoothAxialMul_apply]
  rw [hfun] at h
  exact h.mono fun p _ => trivial

/-- **The generalized Cauchy kernel** `Eₖ(x) = x̄ Pₖ(x)/|x|^{n+1+2k}`. -/
def generalizedCauchyKernel (k : ℕ) (P : CliffordPolynomial n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  ckNormSq p ^ (-((n : ℝ) + 1) / 2 - k) • (ckParavectorConj p * cliffordPolynomialRealize n P p.2)

/-- **The Kelvin inversion of `Pₖ` is `(−1)ᵏ Eₖ`**. -/
theorem ckInversion_cliffordPolynomialRealize_snd {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    ckInversion (fun q => cliffordPolynomialRealize n P q.2) p =
      ((-1 : ℝ) ^ k) • generalizedCauchyKernel k P p := by
  have hρ := ckNormSq_pos hp
  have h2 : (ckInversionMap p).2 = (-(ckNormSq p)⁻¹) • p.2 := by
    simp [ckInversionMap, ckConjMap, neg_smul]
  simp only [ckInversion, generalizedCauchyKernel]
  rw [h2, cliffordPolynomialRealize_smul_of_mem_homogeneous hP, ckCauchyKernel_eq_smul_conj,
    smul_mul_smul_comm, smul_smul, neg_pow, inv_pow]
  congr 1
  rw [show (-((n : ℝ) + 1) / 2 - k) = (-((n : ℝ) + 1) / 2) - (k : ℝ) by ring,
    Real.rpow_sub hρ, Real.rpow_natCast]
  ring

/-- **The generalized Cauchy kernel is monogenic off the origin** [DSS92, III.3.1, p. 333]. -/
theorem smoothCKMonogenicOnNhd_generalizedCauchyKernel {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    SmoothCKMonogenicOnNhd (generalizedCauchyKernel k P) {p | p ≠ 0} := by
  have hhom := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hI := (smoothCKMonogenicOnNhd_cliffordPolynomialRealize_snd hP).ckInversion
  intro p hp
  have hp' : p ∈ ({0}ᶜ ∩ ckInversionMap ⁻¹' univ : Set (ℝ × EuclideanPoint n)) := ⟨hp, trivial⟩
  have hO : IsOpen {p : ℝ × EuclideanPoint n | p ≠ 0} := isOpen_ne
  have h1 : (1 : ℝ) = (-1) ^ k * (-1) ^ k := by rw [← mul_pow]; norm_num
  have hfun : generalizedCauchyKernel k P =ᶠ[𝓝 p]
      fun q => ((-1 : ℝ) ^ k) • ckInversion (fun q => cliffordPolynomialRealize n P q.2) q := by
    filter_upwards [hO.mem_nhds hp] with q hq
    rw [ckInversion_cliffordPolynomialRealize_snd hhom hq, smul_smul, ← h1, one_smul]
  refine SmoothCKMonogenicAt.congr_of_eventuallyEq ?_ hfun.symm
  have h := hI p hp'
  have hneg := h.mul_const (algebraMap ℝ (EuclideanCliffordAlgebra n) ((-1 : ℝ) ^ k))
  have hfun' : (fun q => ckInversion (fun q => cliffordPolynomialRealize n P q.2) q *
      algebraMap ℝ (EuclideanCliffordAlgebra n) ((-1 : ℝ) ^ k)) =
      fun q => ((-1 : ℝ) ^ k) • ckInversion (fun q => cliffordPolynomialRealize n P q.2) q := by
    funext q
    rw [← Algebra.commutes, Algebra.smul_def]
  rwa [hfun'] at hneg

/-- The generalized Cauchy kernel is homogeneous of degree `−(n + k)`. -/
theorem generalizedCauchyKernel_smul {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {c : ℝ} (hc : 0 < c) (p : ℝ × EuclideanPoint n) :
    generalizedCauchyKernel k P (c • p) = c ^ (-((n : ℝ) + k)) • generalizedCauchyKernel k P p := by
  simp only [generalizedCauchyKernel]
  have hconj : ckParavectorConj (c • p) = c • ckParavectorConj p := by
    simp [ckParavectorConj, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]
  rw [ckNormSq_smul, Real.mul_rpow (by positivity) (ckNormSq_nonneg p), hconj, Prod.smul_snd,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hP, smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le, ← Real.rpow_natCast c k]
  rw [show c * c ^ (k : ℝ) = c ^ ((k : ℝ) + 1) by rw [Real.rpow_add_one hc.ne']; ring]
  rw [mul_right_comm, ← Real.rpow_add hc]
  congr 2
  push_cast
  ring

end CliffordAnalysis
