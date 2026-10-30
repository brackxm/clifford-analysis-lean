/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.Continuation
public import CliffordAnalysis.FunctionTheory.CKPrimitive
public import CliffordAnalysis.CKSmooth.GeneralizedPowerHomogeneous

/-!
# The continuations off the axis are homogeneous

The generalized powers are homogeneous on `{|x₀| < |x|}` [DSS92, III.2.3, Remarks 2.3.2 (2),
p. 322] (`CKSmooth/GeneralizedPowerHomogeneous.lean`). The dilation `x ↦ t x` scales `∂₀ + D` by `t`
(`smoothCKDirac_comp_smul`), so it keeps monogenicity and maps `{x ≠ 0}` and `{|x₀| < |x|}` to
themselves. By the uniqueness of the continuations
(`eqOn_compl_axis_of_eqOn_generalizedPowerDomain`), for `n ≥ 2` and `t > 0` every monogenic
continuation `G` to `{x ≠ 0}` is homogeneous there:

`G(t x) = t^{γ+k} G(x)` for `CK(|x|^γ Pₖ)`   (`continuation_innerGeneralizedPower_smul`),
`G(t x) = t^{β+k+1} G(x)` for `CK(x |x|^β Pₖ)`   (`continuation_outerGeneralizedPower_smul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-- **`∂₀ + D` under a dilation**: `(∂₀ + D)[f(t ·)](p) = t (∂₀ + D) f (t p)`. -/
theorem smoothCKDirac_comp_smul {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (t : ℝ) (hf : DifferentiableAt ℝ (ckCoordinates f) (t • p)) :
    smoothCKDirac (fun q => f (t • q)) p = t • smoothCKDirac f (t • p) := by
  have hs : HasFDerivAt (fun q : ℝ × EuclideanPoint n => t • q)
      (t • ContinuousLinearMap.id ℝ (ℝ × EuclideanPoint n)) p := (hasFDerivAt_id p).const_smul t
  have hd : DifferentiableAt ℝ (ckCoordinates fun q => f (t • q)) p := by
    change DifferentiableAt ℝ (ckCoordinates f ∘ fun q => t • q) p
    exact hf.comp p hs.differentiableAt
  rw [smoothCKDirac_eq_ckDirDeriv hd, smoothCKDirac_eq_ckDirDeriv hf,
    ckDirDeriv_comp (φ' := fun q => t • q) hf hs, smul_add, Finset.smul_sum]
  have h : ∀ v, ckDirDeriv f (t • v) (t • p) = t • ckDirDeriv f v (t • p) := fun v => by
    simpa using ckDirDeriv_add_smul f (t • p) v 0 t 0
  simp only [smul_apply, ContinuousLinearMap.id_apply, h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ckDirDeriv_comp (φ' := fun q => t • q) hf hs]
  simp only [smul_apply, ContinuousLinearMap.id_apply, h, mul_smul_comm]

/-- The dilation keeps monogenicity. -/
theorem SmoothCKMonogenicAt.comp_smul {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (t : ℝ) (hf : SmoothCKMonogenicAt f (t • p)) :
    SmoothCKMonogenicAt (fun q => f (t • q)) p := by
  refine ⟨?_, ?_⟩
  · change ContDiffAt ℝ ∞ (ckCoordinates f ∘ fun q => t • q) p
    exact hf.1.comp p (contDiffAt_id.const_smul t)
  · rw [smoothCKDirac_comp_smul t (hf.1.differentiableAt (by simp)), hf.2, smul_zero]

theorem smul_mem_generalizedPowerDomain {t : ℝ} (ht : 0 < t) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n generalizedPowerDomain) : t • p ∈
        axialDomain n generalizedPowerDomain := by
  rw [mem_axialDomain_generalizedPowerDomain] at hp ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, euclideanSqNorm_smul, mul_pow]
  exact ⟨mul_pos (by positivity) hp.1, mul_lt_mul_of_pos_left hp.2 (by positivity)⟩

/-- A continuation to `{x ≠ 0}` of a function homogeneous on `{|x₀| < |x|}` is homogeneous. -/
theorem continuation_smul_of_eqOn (hn : 2 ≤ n)
    {G F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0}) (hGF :
        EqOn G F (axialDomain n generalizedPowerDomain))
    {t c : ℝ} (ht : 0 < t)
    (hF : ∀ p ∈ axialDomain n generalizedPowerDomain, F (t • p) = c • F p)
    {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0) : G (t • p) = c • G p := by
  have hO : IsOpen {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have h1 : SmoothCKMonogenicOnNhd (fun q => G (t • q)) {p | p.2 ≠ 0} := fun q hq =>
    SmoothCKMonogenicAt.comp_smul t (hG _ (by
      simpa [Prod.smul_snd, smul_eq_zero, ht.ne'] using hq))
  refine eqOn_compl_axis_of_eqOn_generalizedPowerDomain hn h1 (hG.const_smul hO c)
      (fun q hq => ?_) hp
  simp only
  rw [hGF (smul_mem_generalizedPowerDomain ht hq), hGF hq, hF q hq]

/-- **The continuations of the inner generalized powers are homogeneous**, `n ≥ 2`: a monogenic
continuation `G` of `CK(|x|^γ Pₖ)` to `{x ≠ 0}` has `G(t x) = t^{γ+k} G(x)` there, `t > 0`. -/
theorem continuation_innerGeneralizedPower_smul (hn : 2 ≤ n) {γ : ℝ} {k : ℕ}
    {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0})
    (hGF : EqOn G (innerGeneralizedPower γ k P) (axialDomain n generalizedPowerDomain)) {t : ℝ}
        (ht : 0 < t)
    {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0) : G (t • p) = (t ^ γ * t ^ k) • G p :=
  continuation_smul_of_eqOn hn hG hGF ht (fun _ hq => innerGeneralizedPower_smul γ hP ht hq) hp

/-- **The continuations of the outer generalized powers are homogeneous**, `n ≥ 2`: a monogenic
continuation `G` of `CK(x |x|^β Pₖ)` to `{x ≠ 0}` has `G(t x) = t^{β+k+1} G(x)` there, `t > 0`. -/
theorem continuation_outerGeneralizedPower_smul (hn : 2 ≤ n) {β : ℝ} {k : ℕ}
    {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0})
    (hGF : EqOn G (outerGeneralizedPower β k P) (axialDomain n generalizedPowerDomain)) {t : ℝ}
        (ht : 0 < t)
    {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0) : G (t • p) = (t ^ β * t * t ^ k) • G p :=
  continuation_smul_of_eqOn hn hG hGF ht (fun _ hq => outerGeneralizedPower_smul β hP ht hq) hp

end CliffordAnalysis
