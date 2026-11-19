/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.MonogenicProjectionExpansion
public import CliffordAnalysis.Spherical.PolynomialCliffordHermiteMonogenic
public import ClassicalAnalysis.DiracWeyl.DiracWeylCasimir

/-!
# The `𝔬𝔰𝔭(1|2)` Casimir operator on Clifford polynomials

On the Clifford polynomials the Dirac–Weyl system `polynomialDiracWeyl` realizes `𝔬𝔰𝔭(1|2)`
(`ClassicalAnalysis/DiracWeyl/DiracWeylCasimir.lean`): `F⁺ = x`, `F⁻ = ∂`, `H = E + n/2`, `X = ½ r²`,
`Y = −½ Δ`.  Its Casimir operator (`polynomialOspCasimir`) is

`C = −Γ(n − 1 − Γ) + n(n − 2)/4`   (`polynomialOspCasimir_eq`),

so on every piece `xˢ M_l` of the Fischer decomposition it acts by the scalar
`l(l + n − 1) + n(n − 2)/4` (`polynomialOspCasimir_polynomialPositionPower`), the same for all
`s`, and these values are pairwise distinct in `l` for `n ≥ 1`
(`ospCasimirValue_injective`): [BDeSES08, pp. 2–3].

The paper prints the eigenvalue as `j(j + m − 1)`, which is the eigenvalue of `C − m(m − 2)/4`
(`not_forall_polynomialOspCasimir_printed`), and the step `2(XY + YX) = XY − 2H`, which should read
`4XY − 2H` (`not_two_smul_ospX_mul_ospY_add_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

variable (n) in
/-- **The Casimir operator of `𝔬𝔰𝔭(1|2)`** on the Clifford polynomials,
`C = H² + 2(XY + YX) + ½(x∂ − ∂x)`. -/
abbrev polynomialOspCasimir : Module.End ℝ (CliffordPolynomial n) :=
  (polynomialDiracWeyl n).ospCasimir

/-- **[BDeSES08, (1)], p. 2**: `C = −Γ(n − 1 − Γ) + n(n − 2)/4`. -/
theorem polynomialOspCasimir_eq :
    polynomialOspCasimir n = -(polynomialAngularLinearMap *
        ((n : Module.End ℝ (CliffordPolynomial n)) - 1 - polynomialAngularLinearMap)) +
      ((n : ℝ) * (n - 2) / 4) • (1 : Module.End ℝ (CliffordPolynomial n)) := by
  rw [polynomialOspCasimir, DiracWeylSystem.ospCasimir_eq, polynomialDiracWeyl_gamma]

/-- `C` is the polynomial `−X(n − 1 − X) + n(n − 2)/4` in `Γ`. -/
theorem polynomialOspCasimir_eq_aeval :
    polynomialOspCasimir n = aeval polynomialAngularLinearMap
      (-(X * (C ((n : ℝ) - 1) - X)) + C ((n : ℝ) * (n - 2) / 4)) := by
  rw [polynomialOspCasimir_eq,
    ← map_natCast (algebraMap ℝ (Module.End ℝ (CliffordPolynomial n)))]
  simp [Algebra.algebraMap_eq_smul_one]

/-- The value `l(l + n − 1) + n(n − 2)/4` of `C` on `xˢ M_l`. -/
def ospCasimirValue (n l : ℕ) : ℝ := (l : ℝ) * (l + n - 1) + (n : ℝ) * (n - 2) / 4

/-- **[BDeSES08, Theorem 1], p. 2, corrected**: `C` acts on `xˢ M_l` by
`l(l + n − 1) + n(n − 2)/4`, for every `s`. -/
theorem polynomialOspCasimir_polynomialPositionPower {l : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n l) (s : ℕ) :
    polynomialOspCasimir n (polynomialPositionPower s M) =
      ospCasimirValue n l • polynomialPositionPower s M := by
  rw [mem_homogeneousMonogenicSubmodule] at hM
  have hΓ := polynomialAngular_polynomialPositionPower hM.1 hM.2 s
  rw [← polynomialAngularLinearMap_apply] at hΓ
  rw [polynomialOspCasimir_eq_aeval, Module.End.aeval_apply_of_mem_apply_eq_smul hΓ]
  congr 1
  simp only [eval_add, eval_neg, eval_mul, eval_X, eval_sub, eval_C, ospCasimirValue]
  split_ifs <;> ring

/-- **The values of `C` are pairwise distinct** ([BDeSES08, p. 2]), for `n ≥ 1`. -/
theorem ospCasimirValue_injective (hn : 0 < n) : Function.Injective (ospCasimirValue n) := by
  intro a b h
  apply casimirProjectionValue_injective hn
  unfold ospCasimirValue at h
  unfold casimirProjectionValue
  linarith

/-- The constant polynomial `1` is not zero. -/
theorem tmul_one_one_ne_zero : CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 1 ≠ 0 := by
  intro h
  have := congrFun (congrArg (cliffordPolynomialRealize n) h) 0
  rw [cliffordPolynomialRealize_tmul, map_one, one_smul, map_zero, Pi.zero_apply] at this
  exact euclideanClifford_one_ne_zero this

/-- The constant polynomial `1 ⊗ 1` is monogenic of degree `0`
(`one_mem_homogeneousMonogenicSubmodule`). -/
theorem tmul_one_one_mem_monogenic :
    CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 1 ∈
      homogeneousMonogenicSubmodule n 0 :=
  one_mem_homogeneousMonogenicSubmodule

/-- **[BDeSES08, Theorem 1], p. 2, as printed**: "the eigenvalue of `C` on `x^{k−j} Mⱼ` is
`j(j + m − 1)`"; false for `n ≥ 3` at `k = j = 0`, where `C 1 = n(n − 2)/4`. -/
theorem not_forall_polynomialOspCasimir_printed (hn : 3 ≤ n) :
    ¬ ∀ (k j : ℕ), j ≤ k → ∀ M ∈ homogeneousMonogenicSubmodule n j,
      polynomialOspCasimir n (polynomialPositionPower (k - j) M) =
        ((j : ℝ) * (j + n - 1)) • polynomialPositionPower (k - j) M := by
  intro h
  have hp := h 0 0 le_rfl _ tmul_one_one_mem_monogenic
  rw [polynomialOspCasimir_polynomialPositionPower tmul_one_one_mem_monogenic] at hp
  simp only [ospCasimirValue, Nat.cast_zero, zero_mul, zero_add, Nat.sub_self,
    polynomialPositionPower_zero] at hp
  have hc : (n : ℝ) * (n - 2) / 4 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) < n * (n - 2) := by nlinarith
    positivity
  exact tmul_one_one_ne_zero ((smul_eq_zero.mp (hp.trans (zero_smul ℝ _))).resolve_left hc)

/-- `x² · 1 ≠ 0`. -/
theorem polynomialPositionPower_two_ne_zero (hn : 0 < n) :
    polynomialPositionPower 2 (CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 1) ≠ 0 := by
  intro h
  have := eq_of_polynomialPositionPower_eq hn (d := 2) (s := 2) (t := 0) le_rfl (by omega)
    tmul_one_one_mem_monogenic (zero_mem (homogeneousMonogenicSubmodule n (2 - 0)))
    tmul_one_one_ne_zero (by rw [h, polynomialPositionPower_zero])
  omega

/-- **[BDeSES08, p. 2], as printed**: `2(XY + YX) = XY − 2H`; false on the Clifford polynomials
for `n ≥ 1`, the correct step being `2(XY + YX) = 4XY − 2H`
(`DiracWeylSystem.two_smul_ospX_mul_ospY_add`): the printed one forces `r²Δ = 0`, while
`r²Δ (x² · 1) = 2n x² · 1`. -/
theorem not_two_smul_ospX_mul_ospY_add_printed (hn : 0 < n) :
    ¬ (2 : ℝ) • ((polynomialDiracWeyl n).ospX * (polynomialDiracWeyl n).ospY +
        (polynomialDiracWeyl n).ospY * (polynomialDiracWeyl n).ospX) =
      (polynomialDiracWeyl n).ospX * (polynomialDiracWeyl n).ospY -
        (2 : ℝ) • (polynomialDiracWeyl n).ospH := by
  intro h
  set S := polynomialDiracWeyl n
  have hc := S.two_smul_ospX_mul_ospY_add
  have hXY : S.ospX * S.ospY = 0 := by
    have h3 : (3 : ℝ) • (S.ospX * S.ospY) = 0 := by
      have h4 := congrArg (· + (2 : ℝ) • S.ospH) (h.symm.trans hc)
      simp only [sub_add_cancel] at h4
      rw [show (3 : ℝ) • (S.ospX * S.ospY) = (4 : ℝ) • (S.ospX * S.ospY) - S.ospX * S.ospY by
        module, ← h4]
      abel
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  rw [DiracWeylSystem.ospX_mul_ospY] at hXY
  have hL : S.normSq * S.laplacian = 0 := (smul_eq_zero.mp hXY).resolve_left (by norm_num)
  rw [DiracWeylSystem.normSq_mul_laplacian] at hL
  set v := polynomialPositionPower 2 (CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 1)
  have hv0 := polynomialPositionPower_two_ne_zero hn
  have hmem := polynomialPositionPower_mem_homogeneous 2
    ((mem_homogeneousMonogenicSubmodule _).mp (tmul_one_one_mem_monogenic (n := n))).1
  have hE : S.euler v = (2 : ℝ) • v := by
    rw [polynomialDiracWeyl_euler]
    change polynomialEuler v = _
    rw [polynomialEuler_eq_nsmul_of_mem_homogeneous hmem, ← Nat.cast_smul_eq_nsmul ℝ]
    rfl
  have hΓ : S.gamma v = (0 : ℝ) • v := by
    rw [polynomialDiracWeyl_gamma, polynomialAngularLinearMap_apply,
      polynomialAngular_polynomialPositionPower
        ((mem_homogeneousMonogenicSubmodule _).mp (tmul_one_one_mem_monogenic (n := n))).1
        ((mem_homogeneousMonogenicSubmodule _).mp (tmul_one_one_mem_monogenic (n := n))).2]
    simp
  have hv := congrArg (fun T : Module.End ℝ (CliffordPolynomial n) => T v) hL
  simp only [LinearMap.add_apply, LinearMap.zero_apply, mul_apply_eq_comp, LinearMap.sub_apply,
    natCast_apply_eq_smul, Module.End.ofNat_apply, hE, hΓ, map_add, map_sub, map_nsmul,
    map_smul, zero_smul, smul_zero, sub_zero, add_zero] at hv
  have hv' : (2 * (n : ℝ)) • v = 0 := by rw [← hv]; module
  refine hv0 ((smul_eq_zero.mp hv').resolve_left ?_)
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  positivity

end CliffordAnalysis
