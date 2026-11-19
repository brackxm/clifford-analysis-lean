/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.GeneralizedCKCauchyKernel
public import CliffordAnalysis.CKSmooth.CKDerivative

/-!
# The conjugated inversion preserves monogenicity of `∂₀ + D`

[DDG23, (3.2), p. 8, and Lemma 4.5 i), p. 11]. For the paravector `x = x₀ + x` of `ℝ^{n+1}`, the
Kelvin inversion

`I f(x) = x̄/|x|^{n+1} f(x̄/|x|²)`   (`ckInversion`),

the Cauchy kernel `E` of `∂₀ + D` times `f` composed with the conjugated inversion
`x ↦ x̄/|x|²` (`ckInversionMap`), satisfies, off the origin,

`(∂₀ + D)(I f)(x) = −|x|^{−n−3} x ((∂₀ + D) f)(x̄/|x|²)`   (`smoothCKDirac_ckInversion_apply`),

so it carries monogenic functions to monogenic functions (`SmoothCKMonogenicAt.ckInversion`).
The proof is direct, as for `D` alone (`Smooth/Inversion.lean`): with the directional derivatives
`dᵦ = ∂ᵦ f(x̄/|x|²)`, the product rule and `(∂₀ + D) E = 0` leave `∑ₐ eₐ E ∂ₐ (f ∘ φ)`, and the
Jacobian of `φ(x) = x̄/ρ`, `ρ = |x|²`, reduces it through the Clifford identities
`x̄ − 2x₀ = −x` and `−(eⱼ x̄ − 2xⱼ) = −x eⱼ` (`ckParavectorConj_sub`, `neg_ι_mul_ckParavectorConj`).

[DDG23] cites [DSS92, II.0.2.5, Theorem, p. 155], which proves it for the Dirac operator
`∂ₓ = ∑ⱼ eⱼ ∂ⱼ` of `ℝ^{m+1}` (the library's `Smooth/Inversion.lean`) through the Kelvin transform
of `Δ` and the criterion `∂ₓf = 0 ⟺ Δf = 0 ∧ Δ(xf) = 0`; neither is used here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The paravector and the inversion map -/

/-- `|x|² = x₀² + |x|²` for `x = (x₀, x)`. -/
def ckNormSq (p : ℝ × EuclideanPoint n) : ℝ := p.1 ^ 2 + euclideanNormSq p.2

@[deprecated (since := "2026-11-18")] alias ckSqNorm := ckNormSq

theorem continuous_ckNormSq : Continuous (ckNormSq (n := n)) := by
  unfold ckNormSq euclideanNormSq
  fun_prop

@[deprecated (since := "2026-11-18")] alias continuous_ckSqNorm := continuous_ckNormSq

/-- The paravector `x₀ + x`. -/
def ckParavector (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  algebraMap ℝ _ p.1 + ιₙ p.2

/-- Its conjugate `x₀ − x`. -/
def ckParavectorConj (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  algebraMap ℝ _ p.1 - ιₙ p.2

/-- The conjugation `(x₀, x) ↦ (x₀, −x)`. -/
def ckConjMap : (ℝ × EuclideanPoint n) →L[ℝ] ℝ × EuclideanPoint n :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n)).prod
    (-(ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n)))

/-- **The conjugated inversion** `x ↦ x̄/|x|²`. -/
def ckInversionMap (p : ℝ × EuclideanPoint n) : ℝ × EuclideanPoint n :=
  (ckNormSq p)⁻¹ • ckConjMap p

theorem ckNormSq_pos {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) : 0 < ckNormSq p := by
  rcases eq_or_ne p.2 0 with h2 | h2
  · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
    have := euclideanNormSq_nonneg p.2
    unfold ckNormSq
    positivity
  · have : 0 < euclideanNormSq p.2 :=
      (euclideanNormSq_nonneg _).lt_of_ne' fun h => h2 (euclideanNormSq_eq_zero_iff.1 h)
    unfold ckNormSq
    positivity

@[deprecated (since := "2026-11-18")] alias ckSqNorm_pos := ckNormSq_pos

theorem mem_ckKernelDomain {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    p ∈ axialDomain n ckKernelDomain := ckNormSq_pos hp

/-- `x x̄ = |x|²`. -/
theorem ckParavector_mul_conj (p : ℝ × EuclideanPoint n) :
    ckParavector p * ckParavectorConj p = algebraMap ℝ _ (ckNormSq p) := by
  have hX : ιₙ p.2 * ιₙ p.2 = algebraMap ℝ _ (-euclideanNormSq p.2) := by
    rw [ι_mul_ι_self, Algebra.algebraMap_eq_smul_one]
  have hc : algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 * ιₙ p.2 =
      ιₙ p.2 * algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 := Algebra.commutes _ _ |>.symm.symm
  simp only [ckParavector, ckParavectorConj, ckNormSq, add_mul, mul_sub, hX, hc, ← map_mul]
  rw [show ∀ A B C : EuclideanCliffordAlgebra n, A + B - (B + C) = A - C from fun A B C => by abel,
    ← map_sub]
  congr 1
  ring

/-- The Cauchy kernel is `|x|^{−(n+1)} x̄`. -/
theorem ckCauchyKernel_eq_smul_conj (p : ℝ × EuclideanPoint n) :
    ckCauchyKernel n p = ckNormSq p ^ (-((n : ℝ) + 1) / 2) • ckParavectorConj p := by
  simp only [ckCauchyKernel, smoothAxial, ckKernelA, ckKernelB, ckParavectorConj, ckNormSq,
    Algebra.algebraMap_eq_smul_one, neg_smul, sub_eq_add_neg]
  rw [smul_add, smul_neg, smul_smul, mul_comm]

/-- `x̄ − 2x₀ = −x`. -/
theorem ckParavectorConj_sub (p : ℝ × EuclideanPoint n) :
    ckParavectorConj p - (2 * p.1) • (1 : EuclideanCliffordAlgebra n) = -ckParavector p := by
  simp only [ckParavectorConj, ckParavector, Algebra.algebraMap_eq_smul_one]
  rw [mul_smul, two_smul]
  abel

/-- `−(eⱼ x̄ − 2xⱼ) = −x eⱼ`. -/
theorem neg_ι_mul_ckParavectorConj (p : ℝ × EuclideanPoint n) (j : Fin n) :
    -(ιₙ (standardBasisVector j) * ckParavectorConj p -
        (2 * p.2 j) • (1 : EuclideanCliffordAlgebra n)) =
      -(ckParavector p * ιₙ (standardBasisVector j)) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm n) p.2
    (standardBasisVector j)
  rw [polar_euclideanQuadraticForm_standardBasisVector] at h
  have hc : ιₙ (standardBasisVector j) * algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 =
      algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 * ιₙ (standardBasisVector j) :=
    (Algebra.commutes _ _).symm
  simp only [ckParavectorConj, ckParavector, mul_sub, add_mul, hc]
  rw [Algebra.algebraMap_eq_smul_one (-2 * p.2 j)] at h
  rw [show (2 * p.2 j) • (1 : EuclideanCliffordAlgebra n) =
    -(ιₙ p.2 * ιₙ (standardBasisVector j) + ιₙ (standardBasisVector j) * ιₙ p.2) by
      rw [h, ← neg_smul]; congr 1; ring]
  abel

/-! ## Calculus -/

theorem hasFDerivAt_ckNormSq (p : ℝ × EuclideanPoint n) :
    HasFDerivAt ckNormSq ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n) +
      ∑ i, (2 * p.2 i) • (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))) p := by
  have h1 : HasFDerivAt (fun q : ℝ × EuclideanPoint n => q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n)) p := by
    have := (hasFDerivAt_fst (p := p) (𝕜 := ℝ)).pow 2
    simpa [mul_comm] using this
  have h2 : ∀ i, HasFDerivAt (fun q : ℝ × EuclideanPoint n => q.2 i ^ 2)
      ((2 * p.2 i) • (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))) p := fun i => by
    have := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))).hasFDerivAt (x := p)).pow 2
    simpa [mul_comm] using this
  have h := h1.add (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h2 i)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  simp [ckNormSq, euclideanNormSq]

@[deprecated (since := "2026-11-18")] alias hasFDerivAt_ckSqNorm := hasFDerivAt_ckNormSq

/-- The derivative `Dρ(p)` of `ρ = |x|²`. -/
def ckNormSqDeriv (p : ℝ × EuclideanPoint n) : (ℝ × EuclideanPoint n) →L[ℝ] ℝ :=
  (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n) +
    ∑ i, (2 * p.2 i) • (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))

@[deprecated (since := "2026-11-18")] alias ckSqNormDeriv := ckNormSqDeriv

/-- The derivative of the inversion: `Dφ(p) v = ρ⁻¹ v̄ − ρ⁻² Dρ(v) p̄`. -/
def ckInversionDeriv (p : ℝ × EuclideanPoint n) :
    (ℝ × EuclideanPoint n) →L[ℝ] ℝ × EuclideanPoint n :=
  (ckNormSq p)⁻¹ • ckConjMap + (-((ckNormSq p) ^ 2)⁻¹ • ckNormSqDeriv p).smulRight (ckConjMap p)

theorem ckInversionDeriv_apply (p v : ℝ × EuclideanPoint n) :
    ckInversionDeriv p v =
      (ckNormSq p)⁻¹ • ckConjMap v + (-((ckNormSq p) ^ 2)⁻¹ * ckNormSqDeriv p v) • ckConjMap p := by
  simp [ckInversionDeriv]

theorem ckNormSqDeriv_fst (p : ℝ × EuclideanPoint n) :
    ckNormSqDeriv p ((1 : ℝ), (0 : EuclideanPoint n)) = 2 * p.1 := by
  simp [ckNormSqDeriv]

@[deprecated (since := "2026-11-18")] alias ckSqNormDeriv_fst := ckNormSqDeriv_fst

theorem ckNormSqDeriv_snd (p : ℝ × EuclideanPoint n) (j : Fin n) :
    ckNormSqDeriv p ((0 : ℝ), standardBasisVector j) = 2 * p.2 j := by
  simp [ckNormSqDeriv, standardBasisVector, Pi.single_apply]

@[deprecated (since := "2026-11-18")] alias ckSqNormDeriv_snd := ckNormSqDeriv_snd

theorem hasFDerivAt_ckInversionMap {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    HasFDerivAt ckInversionMap (ckInversionDeriv p) p := by
  have hρ := (hasFDerivAt_inv (𝕜 := ℝ) (ckNormSq_pos hp).ne').comp p (hasFDerivAt_ckNormSq p)
  have h := hρ.smul ckConjMap.hasFDerivAt
  have hfun : (ckInversionMap : _ → ℝ × EuclideanPoint n) = fun q => (ckNormSq q)⁻¹ • ckConjMap q :=
    rfl
  rw [hfun]
  have h' : HasFDerivAt (fun q => (ckNormSq q)⁻¹ • ckConjMap q) _ p := h
  refine h'.congr_fderiv ?_
  ext v <;> simp [ckInversionDeriv, ckNormSqDeriv, ckConjMap, mul_comm, Finset.mul_sum]

theorem contDiffAt_ckInversionMap {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ ckInversionMap p := by
  have hρ : ContDiff ℝ ∞ (ckNormSq (n := n)) :=
    (contDiff_fst.pow 2).add (contDiff_euclideanNormSq.comp contDiff_snd)
  exact (hρ.contDiffAt.inv (ckNormSq_pos hp).ne').smul ckConjMap.contDiff.contDiffAt

/-- The directional derivative of a product. -/
theorem ckDirDeriv_mul {A B : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hA : DifferentiableAt ℝ (ckCoordinates A) p)
    (hB : DifferentiableAt ℝ (ckCoordinates B) p) (v : ℝ × EuclideanPoint n) :
    ckDirDeriv (fun q => A q * B q) v p = ckDirDeriv A v p * B p + A p * ckDirDeriv B v p := by
  set L := LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
  have hcoord : ckCoordinates (fun q => A q * B q) =
      fun q => (L (ckCoordinates A q)) (ckCoordinates B q) := by
    funext q
    simp [L, ckCoordinates]
  have h : HasFDerivAt (fun q => (L (ckCoordinates A q)) (ckCoordinates B q)) _ p :=
    (L.hasFDerivAt.comp p hA.hasFDerivAt).clm_apply hB.hasFDerivAt
  apply (𝔈).injective
  rw [ckDirDeriv, LinearEquiv.apply_symm_apply, hcoord, h.fderiv]
  have h1 := cliffordCoordinateMul_apply (A p) ((𝔈).symm (fderiv ℝ (ckCoordinates B) p v))
  have h2 := cliffordCoordinateMul_apply ((𝔈).symm (fderiv ℝ (ckCoordinates A) p v)) (B p)
  simp only [LinearEquiv.apply_symm_apply] at h1 h2
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add,
    Function.comp_apply, L, LinearMap.coe_toContinuousLinearMap', ckCoordinates, ckDirDeriv]
  rw [h1, h2, add_comm]

/-- The directional derivative of a composition. -/
theorem ckDirDeriv_comp {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {φ' : ℝ × EuclideanPoint n → ℝ × EuclideanPoint n} {p : ℝ × EuclideanPoint n}
    {Dφ : (ℝ × EuclideanPoint n) →L[ℝ] ℝ × EuclideanPoint n}
    (hf : DifferentiableAt ℝ (ckCoordinates f) (φ' p)) (hφ : HasFDerivAt φ' Dφ p)
    (v : ℝ × EuclideanPoint n) :
    ckDirDeriv (fun q => f (φ' q)) v p = ckDirDeriv f (Dφ v) (φ' p) := by
  have hc : ckCoordinates (fun q => f (φ' q)) = ckCoordinates f ∘ φ' := rfl
  rw [ckDirDeriv, ckDirDeriv, hc, (hf.hasFDerivAt.comp p hφ).fderiv]
  rfl

/-- `∂₀ + D` through the directional derivatives. -/
theorem smoothCKDirac_eq_ckDirDeriv {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    smoothCKDirac F p = ckDirDeriv F (1, 0) p +
      ∑ j, ιₙ (standardBasisVector j) * ckDirDeriv F (0, standardBasisVector j) p := by
  apply (𝔈).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hF, map_add, map_sum]
  simp only [ckDirDeriv, LinearEquiv.apply_symm_apply]
  rfl

theorem ckDirDeriv_add_smul (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p v w : ℝ × EuclideanPoint n) (a b : ℝ) :
    ckDirDeriv F (a • v + b • w) p = a • ckDirDeriv F v p + b • ckDirDeriv F w p := by
  simp [ckDirDeriv, map_add, map_smul]

theorem ckDirDeriv_neg (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p v : ℝ × EuclideanPoint n) : ckDirDeriv F (-v) p = -ckDirDeriv F v p := by
  simp [ckDirDeriv, map_neg]

theorem ckDirDeriv_sub_sum (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p v : ℝ × EuclideanPoint n) (w : Fin n → ℝ × EuclideanPoint n) (a : ℝ) (b : Fin n → ℝ) :
    ckDirDeriv F (a • v - ∑ j, b j • w j) p =
      a • ckDirDeriv F v p - ∑ j, b j • ckDirDeriv F (w j) p := by
  simp [ckDirDeriv, map_sub, map_sum, map_smul]

theorem differentiableAt_ckCoordinates_mul {A B : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hA : DifferentiableAt ℝ (ckCoordinates A) p)
    (hB : DifferentiableAt ℝ (ckCoordinates B) p) :
    DifferentiableAt ℝ (ckCoordinates fun q => A q * B q) p := by
  set L := LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
  have hcoord : ckCoordinates (fun q => A q * B q) =
      fun q => (L (ckCoordinates A q)) (ckCoordinates B q) := by
    funext q
    simp [L, ckCoordinates]
  rw [hcoord]
  exact (L.differentiableAt.comp p hA).clm_apply hB

theorem contDiffAt_ckCoordinates_mul {A B : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hA : ContDiffAt ℝ ∞ (ckCoordinates A) p)
    (hB : ContDiffAt ℝ ∞ (ckCoordinates B) p) :
    ContDiffAt ℝ ∞ (ckCoordinates fun q => A q * B q) p := by
  set L := LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
  have hcoord : ckCoordinates (fun q => A q * B q) =
      fun q => (L (ckCoordinates A q)) (ckCoordinates B q) := by
    funext q
    simp [L, ckCoordinates]
  rw [hcoord]
  exact (L.contDiff.contDiffAt.comp p hA).clm_apply hB

/-! ## The inversion of a function -/

/-- **The Kelvin inversion** `I f(x) = x̄/|x|^{n+1} f(x̄/|x|²)` [DDG23, (3.2), p. 8]. -/
def ckInversion (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun q => ckCauchyKernel n q * f (ckInversionMap q)

/-- `(1, 0)` and `(0, eⱼ)` under the conjugation, and the decomposition of `p̄`. -/
theorem ckConjMap_eq_sum (p : ℝ × EuclideanPoint n) :
    ckConjMap p = p.1 • ((1 : ℝ), (0 : EuclideanPoint n)) -
      ∑ j, p.2 j • ((0 : ℝ), standardBasisVector j) := by
  ext
  · simp [ckConjMap, Prod.fst_sum]
  · simp [ckConjMap, Prod.snd_sum, Finset.sum_apply, standardBasisVector, Pi.single_apply]

/-- **`∂₀ + D` under the inversion**: for `x ≠ 0` and `f` differentiable at `x̄/|x|²`,
`(∂₀ + D)(I f)(x) = −|x|^{−n−3} x ((∂₀ + D) f)(x̄/|x|²)`. -/
theorem smoothCKDirac_ckInversion_apply {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hp : p ≠ 0)
    (hf : DifferentiableAt ℝ (ckCoordinates f) (ckInversionMap p)) :
    smoothCKDirac (ckInversion f) p =
      -(ckNormSq p ^ (-((n : ℝ) + 1) / 2 - 1)) •
        (ckParavector p * smoothCKDirac f (ckInversionMap p)) := by
  classical
  set ρ := ckNormSq p with hρdef
  have hρ : 0 < ρ := ckNormSq_pos hp
  set c : ℝ := ρ ^ (-((n : ℝ) + 1) / 2) with hc
  set P := ckParavector p with hP
  set Q := ckParavectorConj p with hQ
  set e : Fin n → EuclideanCliffordAlgebra n := fun j => ιₙ (standardBasisVector j) with he
  set u₀ : ℝ × EuclideanPoint n := ((1 : ℝ), (0 : EuclideanPoint n)) with hu₀
  set u : Fin n → ℝ × EuclideanPoint n := fun j => ((0 : ℝ), standardBasisVector j) with hu
  set φp := ckInversionMap p with hφp
  set d : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun v => ckDirDeriv f v φp with hd
  set M := d (ckConjMap p) with hMdef
  have hφ := hasFDerivAt_ckInversionMap hp
  have hE : SmoothCKMonogenicAt (ckCauchyKernel n) p :=
    smoothCKMonogenicOnNhd_ckCauchyKernel p (mem_ckKernelDomain hp)
  have hEd : DifferentiableAt ℝ (ckCoordinates (ckCauchyKernel n)) p :=
    hE.1.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ (ckCoordinates fun q => f (ckInversionMap q)) p := by
    change DifferentiableAt ℝ (ckCoordinates f ∘ ckInversionMap) p
    exact hf.comp p hφ.differentiableAt
  have hGd : DifferentiableAt ℝ (ckCoordinates (ckInversion f)) p :=
    differentiableAt_ckCoordinates_mul hEd hgd
  -- the derivatives of `I f` along the axes
  have hpart : ∀ v, ckDirDeriv (ckInversion f) v p =
      ckDirDeriv (ckCauchyKernel n) v p * f φp + ckCauchyKernel n p * d (ckInversionDeriv p v) :=
    fun v => by
      rw [show ckInversion f = fun q => ckCauchyKernel n q * f (ckInversionMap q) from rfl,
        ckDirDeriv_mul hEd hgd, ckDirDeriv_comp hf hφ]
  have h0 : ckDirDeriv (ckInversion f) u₀ p =
      ckDirDeriv (ckCauchyKernel n) u₀ p * f φp +
        ckCauchyKernel n p * (ρ⁻¹ • d u₀ + (-(ρ ^ 2)⁻¹ * (2 * p.1)) • M) := by
    rw [hpart, ckInversionDeriv_apply, ckNormSqDeriv_fst,
      show ckConjMap u₀ = u₀ by ext <;> simp [u₀, ckConjMap]]
    simp only [hd, hMdef]
    rw [ckDirDeriv_add_smul]
  have hj : ∀ j, ckDirDeriv (ckInversion f) (u j) p =
      ckDirDeriv (ckCauchyKernel n) (u j) p * f φp +
        ckCauchyKernel n p * (-(ρ⁻¹ • d (u j)) + (-(ρ ^ 2)⁻¹ * (2 * p.2 j)) • M) := by
    intro j
    rw [hpart, ckInversionDeriv_apply, ckNormSqDeriv_snd,
      show ckConjMap (u j) = -u j by ext <;> simp [u, ckConjMap]]
    simp only [hd, hMdef]
    rw [ckDirDeriv_add_smul, ckDirDeriv_neg, smul_neg]
  -- `(∂₀ + D) E = 0`
  have hDE : ckDirDeriv (ckCauchyKernel n) u₀ p +
      ∑ j, e j * ckDirDeriv (ckCauchyKernel n) (u j) p = 0 := by
    rw [← smoothCKDirac_eq_ckDirDeriv hEd]; exact hE.2
  have hM : M = p.1 • d u₀ - ∑ j, p.2 j • d (u j) := by
    simp only [hMdef, hd]
    rw [ckConjMap_eq_sum, ckDirDeriv_sub_sum]
  have hEq : ckCauchyKernel n p = c • Q := ckCauchyKernel_eq_smul_conj p
  have hPsum : P = p.1 • (1 : EuclideanCliffordAlgebra n) + ∑ j, p.2 j • e j := by
    rw [hP, ckParavector, Algebra.algebraMap_eq_smul_one, ι_eq_sum_smul_generator]
  have hPQ : P * Q = ρ • (1 : EuclideanCliffordAlgebra n) := by
    rw [hP, hQ, ckParavector_mul_conj, Algebra.algebraMap_eq_smul_one]
  have hQ0 : Q = (2 * p.1) • (1 : EuclideanCliffordAlgebra n) - P := by
    have h : Q - (2 * p.1) • (1 : EuclideanCliffordAlgebra n) = -P := ckParavectorConj_sub p
    rw [sub_eq_iff_eq_add] at h
    rw [h]; abel
  have hQj : ∀ j, e j * Q = (2 * p.2 j) • (1 : EuclideanCliffordAlgebra n) + P * e j := by
    intro j
    have h : -(e j * Q - (2 * p.2 j) • (1 : EuclideanCliffordAlgebra n)) = -(P * e j) :=
      neg_ι_mul_ckParavectorConj p j
    rw [neg_inj, sub_eq_iff_eq_add] at h
    rw [h]; abel
  have hDf : smoothCKDirac f φp = d u₀ + ∑ j, e j * d (u j) := smoothCKDirac_eq_ckDirDeriv hf
  set g := f φp
  set d₀ := d u₀
  set dE₀ := ckDirDeriv (ckCauchyKernel n) u₀ p
  set D : Fin n → EuclideanCliffordAlgebra n := fun j => d (u j) with hD
  set dE : Fin n → EuclideanCliffordAlgebra n := fun j => ckDirDeriv (ckCauchyKernel n) (u j) p
  set κ : ℝ := c * ρ⁻¹
  rw [smoothCKDirac_eq_ckDirDeriv hGd, h0, hDf]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [show ((0 : ℝ), standardBasisVector j) = u j from rfl, hj j]]
  -- the kernel's derivatives drop out
  have hA : ∀ j, e j * (dE j * g + c • Q * (-(ρ⁻¹ • D j) + (-(ρ ^ 2)⁻¹ * (2 * p.2 j)) • M)) =
      e j * dE j * g + ((-κ) • ((2 * p.2 j) • D j + P * e j * D j) +
        (c * (-(ρ ^ 2)⁻¹ * (2 * p.2 j))) • (e j * Q * M)) := by
    intro j
    have hD' : e j * Q * D j = (2 * p.2 j) • D j + P * e j * D j := by
      rw [hQj j, add_mul, smul_mul_assoc, one_mul]
    rw [mul_add, ← mul_assoc (e j) (dE j)]
    congr 1
    calc e j * (c • Q * (-(ρ⁻¹ • D j) + (-(ρ ^ 2)⁻¹ * (2 * p.2 j)) • M))
        = c • (-(ρ⁻¹ • (e j * Q * D j)) + (-(ρ ^ 2)⁻¹ * (2 * p.2 j)) • (e j * Q * M)) := by
          rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, mul_add, mul_neg, mul_smul_comm,
            mul_smul_comm]
      _ = _ := by
          rw [hD']
          simp only [κ]
          module
  rw [hEq]
  simp only [show ∀ j, ckDirDeriv (ckCauchyKernel n) (u j) p = dE j from fun _ => rfl,
    show ∀ j, d (u j) = D j from fun _ => rfl] at *
  rw [Finset.sum_congr rfl fun j _ => hA j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hE0 : dE₀ * g + ∑ j, e j * dE j * g = 0 := by
    rw [← Finset.sum_mul, ← add_mul, hDE, zero_mul]
  have hM' : (c * (-(ρ ^ 2)⁻¹ * (2 * p.1))) • (Q * M) +
      ∑ j, (c * (-(ρ ^ 2)⁻¹ * (2 * p.2 j))) • (e j * Q * M) =
        (-(2 * κ)) • (p.1 • d₀ - ∑ j, p.2 j • D j) := by
    have h1 : ∀ j, (c * (-(ρ ^ 2)⁻¹ * (2 * p.2 j))) • (e j * Q * M) =
        (c * (-(ρ ^ 2)⁻¹ * 2)) • ((p.2 j • e j) * Q * M) := fun j => by
      rw [smul_mul_assoc, smul_mul_assoc, smul_smul]; congr 1; ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.smul_sum, ← Finset.sum_mul,
      ← Finset.sum_mul, ← hM]
    have h2 : ∑ j, p.2 j • e j = P - p.1 • (1 : EuclideanCliffordAlgebra n) := by
      rw [hPsum]; abel
    rw [h2, sub_mul, sub_mul, hPQ, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]
    have hk : c * (-(ρ ^ 2)⁻¹ * 2) * ρ = -(2 * κ) := by
      simp only [κ]
      field_simp
    rw [smul_sub, smul_smul, hk, smul_mul_assoc, smul_smul]
    module
  have hQd0 : Q * d₀ = (2 * p.1) • d₀ - P * d₀ := by rw [hQ0, sub_mul, smul_mul_assoc, one_mul]
  have hQd : c • Q * (ρ⁻¹ • d₀ + (-(ρ ^ 2)⁻¹ * (2 * p.1)) • M) =
      κ • ((2 * p.1) • d₀ - P * d₀) + (c * (-(ρ ^ 2)⁻¹ * (2 * p.1))) • (Q * M) := by
    rw [smul_mul_assoc, mul_add, mul_smul_comm, mul_smul_comm, hQd0]
    simp only [κ]
    module
  have hr : ρ ^ (-((n : ℝ) + 1) / 2 - 1) = κ := by
    rw [Real.rpow_sub_one hρ.ne', div_eq_mul_inv]
  have hT : ∑ x, -κ • ((2 * p.2 x) • D x + P * e x * D x) =
      (-κ) • ((2 : ℝ) • ∑ x, p.2 x • D x + ∑ x, P * (e x * D x)) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_smul, mul_assoc]
  rw [hQd, hr, mul_add, Finset.mul_sum, hT]
  calc dE₀ * g + (κ • ((2 * p.1) • d₀ - P * d₀) + (c * (-(ρ ^ 2)⁻¹ * (2 * p.1))) • (Q * M)) +
        (∑ x, e x * dE x * g + ((-κ) • ((2 : ℝ) • ∑ x, p.2 x • D x + ∑ x, P * (e x * D x)) +
          ∑ x, (c * (-(ρ ^ 2)⁻¹ * (2 * p.2 x))) • (e x * Q * M)))
      = (dE₀ * g + ∑ x, e x * dE x * g) +
          (κ • ((2 * p.1) • d₀ - P * d₀) +
            (-κ) • ((2 : ℝ) • ∑ x, p.2 x • D x + ∑ x, P * (e x * D x))) +
          ((c * (-(ρ ^ 2)⁻¹ * (2 * p.1))) • (Q * M) +
            ∑ x, (c * (-(ρ ^ 2)⁻¹ * (2 * p.2 x))) • (e x * Q * M)) := by abel
    _ = 0 + (κ • ((2 * p.1) • d₀ - P * d₀) +
            (-κ) • ((2 : ℝ) • ∑ x, p.2 x • D x + ∑ x, P * (e x * D x))) +
          (-(2 * κ)) • (p.1 • d₀ - ∑ j, p.2 j • D j) := by rw [hE0, hM']
    _ = _ := by module

/-- The inversion of a function smooth at `x̄/|x|²` is smooth at `x ≠ 0`. -/
theorem contDiffAt_ckCoordinates_ckInversion {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hp : p ≠ 0)
    (hf : ContDiffAt ℝ ∞ (ckCoordinates f) (ckInversionMap p)) :
    ContDiffAt ℝ ∞ (ckCoordinates (ckInversion f)) p :=
  contDiffAt_ckCoordinates_mul (smoothCKMonogenicOnNhd_ckCauchyKernel p (mem_ckKernelDomain hp)).1
    (hf.comp (g := ckCoordinates f) p (contDiffAt_ckInversionMap hp))

/-- **The inversion preserves monogenicity** [DDG23, (3.2), p. 8]: if `f` is monogenic at
`x̄/|x|²` and `x ≠ 0`, then `I f` is monogenic at `x`. -/
theorem SmoothCKMonogenicAt.ckInversion {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) (hf : SmoothCKMonogenicAt f (ckInversionMap p)) :
    SmoothCKMonogenicAt (CliffordAnalysis.ckInversion f) p :=
  ⟨contDiffAt_ckCoordinates_ckInversion hp hf.1, by
    rw [smoothCKDirac_ckInversion_apply hp (hf.1.differentiableAt (by simp)), hf.2, mul_zero,
      smul_zero]⟩

/-- **The inversion preserves monogenicity on open sets**: if `f` is monogenic near `Ω`, then
`I f` is monogenic near `{x ≠ 0 : x̄/|x|² ∈ Ω}`. -/
theorem SmoothCKMonogenicOnNhd.ckInversion {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hf : SmoothCKMonogenicOnNhd f Ω) :
    SmoothCKMonogenicOnNhd (CliffordAnalysis.ckInversion f) ({0}ᶜ ∩ ckInversionMap ⁻¹' Ω) :=
  fun _ hq => (hf _ hq.2).ckInversion hq.1

/-- The inversion of `1` is the Cauchy kernel. -/
theorem ckInversion_one :
    ckInversion (fun _ => (1 : EuclideanCliffordAlgebra n)) = ckCauchyKernel n := by
  funext q
  simp [ckInversion]

/-- `|x̄/|x|²|² = 1/|x|²`. -/
theorem ckNormSq_ckInversionMap (p : ℝ × EuclideanPoint n) :
    ckNormSq (ckInversionMap p) = (ckNormSq p)⁻¹ := by
  rcases eq_or_ne (ckNormSq p) 0 with h | h
  · have h0 : ckNormSq (ckInversionMap p) = 0 := by
      rw [ckInversionMap, h, inv_zero, zero_smul]
      simp [ckNormSq, euclideanNormSq]
    rw [h0, h, inv_zero]
  · simp only [ckNormSq, ckInversionMap, ckConjMap, euclideanNormSq] at h ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, mul_pow, neg_sq, ← Finset.mul_sum]
    field_simp

@[deprecated (since := "2026-11-18")] alias ckSqNorm_ckInversionMap := ckNormSq_ckInversionMap

/-- The inversion map is an involution off the origin. -/
theorem ckInversionMap_ckInversionMap {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    ckInversionMap (ckInversionMap p) = p := by
  have hρ := (ckNormSq_pos hp).ne'
  rw [ckInversionMap, ckNormSq_ckInversionMap, inv_inv, ckInversionMap, map_smul, smul_smul,
    mul_inv_cancel₀ hρ, one_smul]
  ext <;> simp [ckConjMap]

/-- `x̄ x = |x|²`. -/
theorem ckParavectorConj_mul (p : ℝ × EuclideanPoint n) :
    ckParavectorConj p * ckParavector p = algebraMap ℝ _ (ckNormSq p) := by
  have hX : ιₙ p.2 * ιₙ p.2 = algebraMap ℝ _ (-euclideanNormSq p.2) := by
    rw [ι_mul_ι_self, Algebra.algebraMap_eq_smul_one]
  have hc : ιₙ p.2 * algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 =
      algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 * ιₙ p.2 := (Algebra.commutes _ _).symm
  simp only [ckParavector, ckParavectorConj, ckNormSq, sub_mul, mul_add, hX, hc, ← map_mul]
  rw [show ∀ A B C : EuclideanCliffordAlgebra n, A - B + (B - C) = A - C from fun A B C => by abel,
    ← map_sub]
  congr 1
  ring

/-- **The inversion is an involution** [DSS92, II.0.2.5, Theorem (ii), p. 155, for `∂ₓ`]:
`I (I f) = f` off the origin, since `E(x) E(x̄/|x|²) = 1`. -/
theorem ckInversion_ckInversion (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) : ckInversion (ckInversion f) p = f p := by
  have hρ := ckNormSq_pos hp
  have hconj : ckParavectorConj (ckInversionMap p) = (ckNormSq p)⁻¹ • ckParavector p := by
    simp only [ckParavectorConj, ckParavector, ckInversionMap, ckConjMap,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      neg_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul, map_neg,
      Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
    rw [smul_neg, sub_neg_eq_add]
  have hE : ckCauchyKernel n p * ckCauchyKernel n (ckInversionMap p) = 1 := by
    rw [ckCauchyKernel_eq_smul_conj, ckCauchyKernel_eq_smul_conj, ckNormSq_ckInversionMap, hconj,
      smul_mul_smul_comm, mul_smul_comm, ckParavectorConj_mul, Algebra.algebraMap_eq_smul_one,
      smul_smul, smul_smul, Real.inv_rpow hρ.le]
    have hr : ckNormSq p ^ (-((n : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    rw [show ckNormSq p ^ (-((n : ℝ) + 1) / 2) * (ckNormSq p ^ (-((n : ℝ) + 1) / 2))⁻¹ *
      (ckNormSq p)⁻¹ * ckNormSq p = 1 by
        field_simp]
    rw [one_smul]
  simp only [ckInversion]
  rw [ckInversionMap_ckInversionMap hp, ← mul_assoc, hE, one_mul]

theorem ckNormSq_nonneg (p : ℝ × EuclideanPoint n) : 0 ≤ ckNormSq p := by
  have := euclideanNormSq_nonneg p.2
  unfold ckNormSq
  positivity

@[deprecated (since := "2026-11-18")] alias ckSqNorm_nonneg := ckNormSq_nonneg

/-- `|λx|² = λ² |x|²`. -/
theorem ckNormSq_smul (c : ℝ) (p : ℝ × EuclideanPoint n) :
    ckNormSq (c • p) = c ^ 2 * ckNormSq p := by
  simp only [ckNormSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, euclideanNormSq,
    Pi.smul_apply, mul_pow, ← Finset.mul_sum]
  ring

@[deprecated (since := "2026-11-18")] alias ckSqNorm_smul := ckNormSq_smul

/-- The Cauchy kernel is homogeneous of degree `−n`. -/
theorem ckCauchyKernel_smul {c : ℝ} (hc : 0 < c) (p : ℝ × EuclideanPoint n) :
    ckCauchyKernel n (c • p) = c ^ (-(n : ℝ)) • ckCauchyKernel n p := by
  rw [ckCauchyKernel_eq_smul_conj, ckCauchyKernel_eq_smul_conj, ckNormSq_smul,
    Real.mul_rpow (by positivity) (ckNormSq_nonneg p), smul_smul]
  have hconj : ckParavectorConj (c • p) = c • ckParavectorConj p := by
    simp [ckParavectorConj, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]
  rw [hconj, smul_smul]
  congr 1
  rw [show (c ^ 2) ^ (-((n : ℝ) + 1) / 2) = c ^ (-((n : ℝ) + 1)) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; congr 1; push_cast; ring]
  rw [show c ^ (-(n : ℝ)) = c ^ (-((n : ℝ) + 1)) * c by
    rw [← Real.rpow_add_one hc.ne']; congr 1; ring]
  ring

/-- The inversion map is homogeneous of degree `−1`. -/
theorem ckInversionMap_smul {c : ℝ} (hc : c ≠ 0) (p : ℝ × EuclideanPoint n) :
    ckInversionMap (c • p) = c⁻¹ • ckInversionMap p := by
  rw [ckInversionMap, ckInversionMap, ckNormSq_smul, map_smul, smul_smul, smul_smul]
  congr 1
  rcases eq_or_ne (ckNormSq p) 0 with h | h
  · simp [h]
  · field_simp

/-- **The inversion of a function homogeneous of degree `s` is homogeneous of degree `−n − s`**:
`I f(λx) = λ^{−n−s} I f(x)` for `λ > 0`; so `I` carries the inner spherical monogenics of degree `s`
to the outer ones of degree `−(n + s)`. -/
theorem ckInversion_smul {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {s : ℝ}
    (hf : ∀ c : ℝ, 0 < c → ∀ q, f (c • q) = c ^ s • f q) {c : ℝ} (hc : 0 < c)
    (p : ℝ × EuclideanPoint n) :
    ckInversion f (c • p) = c ^ (-(n : ℝ) - s) • ckInversion f p := by
  simp only [ckInversion]
  rw [ckCauchyKernel_smul hc, ckInversionMap_smul hc.ne', hf _ (inv_pos.2 hc), smul_mul_smul_comm,
    Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
  congr 2

end CliffordAnalysis
