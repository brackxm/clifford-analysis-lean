/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeFischerDecomposition
public import CliffordAnalysis.Spherical.HodgeHarmonicFormsIrreducibility
public import CliffordAnalysis.Spherical.HodgeDeRhamInequivalenceLowDimension
public import CliffordAnalysis.Spherical.MoisilTheodorescoHodgeDeRham
public import ClassicalAnalysis.Algebra.IsotypicComponent

/-!
# The Fischer decomposition for the `H`-action

[DLS12, Theorem 1, Lemma 2, Proposition 1, pp. 4–8], in `ℝ^m` with values in `Cl_{0,m}` (notation
of `Spherical/HodgeHarmonicForms.lean`).  In the source's signs `x = −∑ xⱼ dxⱼ ∧` and
`x* = ∑ xⱼ dxⱼ ⌋` [DLS12, (12)] are `hodgeX m = −(x ∧)` and `hodgeXStar m = −(x ·)` (the library's
`eⱼ ·` is `−dxⱼ ⌋`), `d = ∂^+`, `d* = ∂^−`, and the skew Euler operator `Ê = ∑ (dxⱼ ∧)(dxⱼ ⌋)` is
`skewEuler m`.

* **Lemma 2**: `eulerOn_univ_of_mem_form`, `skewEuler_of_mem_form` — `EP = kP`, `ÊP = sP` on
  `P^s_k`; `hodgeX_mul_self`, `hodgeXStar_mul_self`, `hodgeX_anticomm_hodgeXStar` — `{x, x} = 0`,
  `{x*, x*} = 0`, `{x, x*} = −r²`; `hodgeXStar_anticomm_diracOuterOn`,
  `hodgeX_anticomm_diracInnerOn`, `hodgeXStar_anticomm_diracInnerOn`, `hodgeX_anticomm_diracOuterOn`
  — `{x*, d} = E + Ê`, `{x, d*} = E − Ê + m`, `{x*, d*} = 0 = {x, d}`;
* `HodgeWord`, `hodgeOmega` — the words `Ω = {1, x, x*, xx*, x*x, xx*x, …}` of (6), alternating in
  `x` and `x*`; `hodgeOmega_x`, … — their closed forms `x(x*x)^p = (−r²)^p x`,
  `(xx*)^{p+1} = (−r²)^p xx*`;
* `hodgeIsotypic m s k = P*_{(s,k)} = ⨁_{w ∈ Ω} w H^s_k`; **Theorem 1**:
  `iSupIndep_hodgeOmegaPiece`, `iSup_hodgeOmegaPiece` — the pieces `w H^s_k` are independent and
  span `P*`, hence `iSupIndep_hodgeIsotypic`, `iSup_hodgeIsotypic` — `P* = P*_{(0,0)} ⊕
  ⨁_{s=1}^{m−1} ⨁_k P*_{(s,k)} ⊕ P*_{(m,0)}`; `hodgeDeRhamSubmodule_ne_bot` — the `H^s_k` occurring
  are nonzero; `hodgeIsotypic_eq_iSup` — `P*_{(s,k)}` is the `O(m)`-isotypic component of type
  `H^s_k`: the sum of all invariant subspaces equivariantly isomorphic to `H^s_k`;
* the displays of the proof: `hodgeZSubmodule_eq_sup` (`Z^s_k = xx*H^s_{k−2} ⊕ x*xH^s_{k−2}`) and
  `radialFormPiece_hodgeU_eq`, `radialFormPiece_hodgeV_eq`, `radialFormPiece_hodgeZ_eq`;
* **Proposition 1**: `hodgeProjW_eq`, `hodgeProjU_eq`, `hodgeProjV_eq` — the projections of
  `Ker^s_k Δ` onto `W`, `U`, `V`.

## The argument

The closed forms reduce `w H^s_k` to the pieces `r^{2p}U`, `r^{2p}V` and the two halves
`r^{2p}xx*H`, `r^{2p}x*xH` of `r^{2p}Z` of [DLS11, (7)]
(`Spherical/HodgeFischerDecomposition.lean`). Independence is read along fibres
(`ClassicalAnalysis.iSupIndep_of_fiber`): the pieces lie in the grade-and-degree spaces `P^t_n`,
independent by the grade and homogeneous projections, inside which [DLS11, (7)] is direct, and the
two halves of `Z` are separated by `d` and `d*`.  The isotypic statement is Schur's lemma
(`ClassicalAnalysis.le_iSup_of_equivariant_eq_zero`) with the irreducibility and the mutual
inequivalence of the `H^s_k` ([DLS11]).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔡⁺" => diracOuterOn (univ : Finset (Fin m))
local notation "𝔡⁻" => diracInnerOn (univ : Finset (Fin m))
local notation "𝔵⁺" => positionOuterOn (univ : Finset (Fin m))
local notation "𝔵⁻" => positionInnerOn (univ : Finset (Fin m))

/-! ### The operators `x`, `x*`, `Ê` and Lemma 2 -/

/-- **`x = −∑ⱼ xⱼ dxⱼ ∧`** [DLS12, (12)]: minus the outer multiplication by the vector variable. -/
def hodgeX (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  -positionOuterOn (univ : Finset (Fin m))

/-- **`x* = ∑ⱼ xⱼ dxⱼ ⌋`** [DLS12, (12)]: the contraction, minus the library's inner multiplication
(`eⱼ · = −dxⱼ ⌋`). -/
def hodgeXStar (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  -positionInnerOn (univ : Finset (Fin m))

/-- **The skew Euler operator `Ê = ∑ⱼ (dxⱼ ∧)(dxⱼ ⌋)`** [DLS12, Lemma 2]. -/
def skewEuler (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  -∑ i, coeffOuter i * coeffInner i

/-- `r²` as an endomorphism. -/
local notation "𝔯" => (polynomialRadiusSqLinearMap (n := m) : Module.End ℝ (CliffordPolynomial m))

theorem hodgeX_apply (P : CliffordPolynomial m) : hodgeX m P = -𝔵⁺ P := rfl

theorem hodgeXStar_apply (P : CliffordPolynomial m) : hodgeXStar m P = -𝔵⁻ P := rfl

/-- **[DLS12, Lemma 2]**: `EP = kP` on `P^s_k`. -/
theorem eulerOn_univ_of_mem_form {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) : eulerOn univ P = (k : ℝ) • P :=
  eulerOn_univ_of_mem_homogeneous hP.2

/-- **[DLS12, Lemma 2]**: `ÊP = sP` on `P^s_k`. -/
theorem skewEuler_of_mem_form {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) : skewEuler m P = (s : ℝ) • P := by
  rw [skewEuler, LinearMap.neg_apply, sum_coeffOuter_mul_coeffInner_of_mem_grade hP.1]
  module

/-- **[DLS12, Lemma 2]**: `{x, x} = 0`. -/
theorem hodgeX_mul_self : hodgeX m * hodgeX m = 0 :=
  LinearMap.ext fun P => by
    simp [hodgeX, positionOuterOn_positionOuterOn_apply]

/-- **[DLS12, Lemma 2]**: `{x*, x*} = 0`. -/
theorem hodgeXStar_mul_self : hodgeXStar m * hodgeXStar m = 0 :=
  LinearMap.ext fun P => by
    simp [hodgeXStar, positionInnerOn_positionInnerOn_apply]

/-- **[DLS12, Lemma 2]**: `{x, x*} = −r²`. -/
theorem hodgeX_anticomm_hodgeXStar :
    hodgeX m * hodgeXStar m + hodgeXStar m * hodgeX m = -𝔯 :=
  LinearMap.ext fun P => by
    simp only [hodgeX, hodgeXStar, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply,
      map_neg, neg_neg]
    rw [← polynomialRadiusSq, polynomialRadiusSq_eq_neg_outer_inner, neg_neg]

/-- **[DLS12, Lemma 2]**: `{d, d*} = −Δ`. -/
theorem diracOuterOn_anticomm_diracInnerOn :
    𝔡⁺ * 𝔡⁻ + 𝔡⁻ * 𝔡⁺ =
      -((polynomialLaplacianLinearMap (n := m)).restrictScalars ℝ : Module.End ℝ _) :=
  LinearMap.ext fun P => by
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply,
      LinearMap.restrictScalars_apply, polynomialLaplacianLinearMap_apply]
    exact diracOuter_diracInner_add P

/-- **[DLS12, Lemma 2]**: `{x*, d} = E + Ê`. -/
theorem hodgeXStar_anticomm_diracOuterOn :
    hodgeXStar m * 𝔡⁺ + 𝔡⁺ * hodgeXStar m = eulerOn univ + skewEuler m :=
  LinearMap.ext fun P => by
    have h := LinearMap.congr_fun (diracOuterOn_mul_positionInnerOn (univ : Finset (Fin m))) P
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply] at h
    simp only [hodgeXStar, skewEuler, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply,
      map_neg, h]
    module

/-- **[DLS12, Lemma 2]**: `{x, d*} = E − Ê + m`. -/
theorem hodgeX_anticomm_diracInnerOn :
    hodgeX m * 𝔡⁻ + 𝔡⁻ * hodgeX m = eulerOn univ - skewEuler m + (m : ℝ) • 1 :=
  LinearMap.ext fun P => by
    have h := LinearMap.congr_fun (diracInnerOn_mul_positionOuterOn (univ : Finset (Fin m))) P
    have hs : (∑ i, coeffInner i * coeffOuter i) P =
        -(∑ i : Fin m, coeffOuter i * coeffInner i) P - (m : ℝ) • P := by
      have hi : ∀ i, (coeffInner i * coeffOuter i) P = -(coeffOuter i * coeffInner i) P - P :=
        fun i => by
          rw [coeffInner_mul_coeffOuter]
          simp only [ite_true, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
            one_apply_eq_self]
          module
      rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_congr rfl fun i _ => hi i,
        sum_sub_distrib, sum_neg_distrib, sum_const, card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply] at h
    simp only [hodgeX, skewEuler, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.neg_apply, map_neg, h, hs, LinearMap.smul_apply, one_apply_eq_self]
    module

/-- **[DLS12, Lemma 2]**: `{x*, d*} = 0`. -/
theorem hodgeXStar_anticomm_diracInnerOn : hodgeXStar m * 𝔡⁻ + 𝔡⁻ * hodgeXStar m = 0 :=
  LinearMap.ext fun P => by
    have h := LinearMap.congr_fun (diracInnerOn_mul_positionInnerOn (univ : Finset (Fin m))) P
    simp only [coeffInner_mul_self, sum_const_zero, zero_smul, add_zero, mul_apply_eq_comp,
      LinearMap.sub_apply, LinearMap.zero_apply, zero_sub] at h
    simp only [hodgeXStar, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply, map_neg, h,
      LinearMap.zero_apply]
    abel

/-- **[DLS12, Lemma 2]**: `{x, d} = 0`. -/
theorem hodgeX_anticomm_diracOuterOn : hodgeX m * 𝔡⁺ + 𝔡⁺ * hodgeX m = 0 :=
  LinearMap.ext fun P => by
    have h := LinearMap.congr_fun (diracOuterOn_mul_positionOuterOn (univ : Finset (Fin m))) P
    simp only [coeffOuter_mul_self, sum_const_zero, zero_smul, add_zero, mul_apply_eq_comp,
      LinearMap.sub_apply, LinearMap.zero_apply, zero_sub] at h
    simp only [hodgeX, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply, map_neg, h,
      LinearMap.zero_apply]
    abel

/-- **[DLS12, Lemma 2]**, the ten relations: `{x, x} = 0`, `{x*, x*} = 0`, `{x, x*} = −r²`,
`{d, d} = 0`, `{d*, d*} = 0`, `{d, d*} = −Δ`, `{x*, d} = E + Ê`, `{x, d*} = E − Ê + m`,
`{x*, d*} = 0 = {x, d}`. -/
theorem hodge_lemma_2 :
    hodgeX m * hodgeX m + hodgeX m * hodgeX m = 0 ∧
    hodgeXStar m * hodgeXStar m + hodgeXStar m * hodgeXStar m = 0 ∧
    hodgeX m * hodgeXStar m + hodgeXStar m * hodgeX m = -𝔯 ∧
    𝔡⁺ * 𝔡⁺ + 𝔡⁺ * 𝔡⁺ = 0 ∧ 𝔡⁻ * 𝔡⁻ + 𝔡⁻ * 𝔡⁻ = 0 ∧
    𝔡⁺ * 𝔡⁻ + 𝔡⁻ * 𝔡⁺ =
      -((polynomialLaplacianLinearMap (n := m)).restrictScalars ℝ : Module.End ℝ _) ∧
    hodgeXStar m * 𝔡⁺ + 𝔡⁺ * hodgeXStar m = eulerOn univ + skewEuler m ∧
    hodgeX m * 𝔡⁻ + 𝔡⁻ * hodgeX m = eulerOn univ - skewEuler m + (m : ℝ) • 1 ∧
    hodgeXStar m * 𝔡⁻ + 𝔡⁻ * hodgeXStar m = 0 ∧ hodgeX m * 𝔡⁺ + 𝔡⁺ * hodgeX m = 0 := by
  refine ⟨by rw [hodgeX_mul_self, add_zero], by rw [hodgeXStar_mul_self, add_zero],
    hodgeX_anticomm_hodgeXStar, by rw [diracOuterOn_mul_self, add_zero],
    by rw [diracInnerOn_mul_self, add_zero], diracOuterOn_anticomm_diracInnerOn,
    hodgeXStar_anticomm_diracOuterOn, hodgeX_anticomm_diracInnerOn,
    hodgeXStar_anticomm_diracInnerOn, hodgeX_anticomm_diracOuterOn⟩

/-- `x` and `x*` commute with `r²`. -/
private theorem hodgeX_mul_radiusSq : hodgeX m * 𝔯 = 𝔯 * hodgeX m :=
  LinearMap.ext fun P => by
    simp only [hodgeX, mul_apply_eq_comp, LinearMap.neg_apply, map_neg]
    exact congrArg Neg.neg (positionOuterOn_polynomialRadiusSq P)

private theorem hodgeXStar_mul_radiusSq : hodgeXStar m * 𝔯 = 𝔯 * hodgeXStar m :=
  LinearMap.ext fun P => by
    simp only [hodgeXStar, mul_apply_eq_comp, LinearMap.neg_apply, map_neg]
    exact congrArg Neg.neg (positionInnerOn_polynomialRadiusSq P)

/-- `x x* x = −r² x`. -/
private theorem hodgeX_mul_hodgeXStar_mul_hodgeX :
    hodgeX m * (hodgeXStar m * hodgeX m) = -𝔯 * hodgeX m :=
  LinearMap.ext fun P => by
    have h := LinearMap.congr_fun (hodgeX_anticomm_hodgeXStar (m := m)) (hodgeX m P)
    have h2 := LinearMap.congr_fun (hodgeX_mul_self (m := m)) P
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.zero_apply] at h h2 ⊢
    rw [h2, map_zero, add_zero] at h
    exact h

/-- `x* x x* = −r² x*`. -/
private theorem hodgeXStar_mul_hodgeX_mul_hodgeXStar :
    hodgeXStar m * (hodgeX m * hodgeXStar m) = -𝔯 * hodgeXStar m :=
  LinearMap.ext fun P => by
    have h := LinearMap.congr_fun (hodgeX_anticomm_hodgeXStar (m := m)) (hodgeXStar m P)
    have h2 := LinearMap.congr_fun (hodgeXStar_mul_self (m := m)) P
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.zero_apply] at h h2 ⊢
    rw [h2, map_zero, zero_add] at h
    exact h

/-- `(−r²)^p P = (−1)^p r^{2p} P`. -/
theorem neg_radiusSq_pow_apply (p : ℕ) (P : CliffordPolynomial m) :
    ((-𝔯) ^ p) P = ((-1 : ℝ) ^ p) • polynomialRadiusPowerLinearMap p P := by
  rw [polynomialRadiusPowerLinearMap_apply]
  induction p generalizing P with
  | zero => simp [polynomialRadiusPower_zero]
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.neg_apply, map_smul,
      polynomialRadiusPower_succ, pow_succ']
    change _ = _ • polynomialRadiusSqLinearMap _
    module

/-- `(xx*)² = −r² xx*`. -/
private theorem hodgeX_mul_hodgeXStar_sq :
    hodgeX m * hodgeXStar m * (hodgeX m * hodgeXStar m) = -𝔯 * (hodgeX m * hodgeXStar m) :=
  LinearMap.ext fun P => by
    have h := LinearMap.congr_fun (hodgeX_mul_hodgeXStar_mul_hodgeX (m := m)) (hodgeXStar m P)
    simpa only [mul_apply_eq_comp] using h

/-- `(x*x)² = −r² x*x`. -/
private theorem hodgeXStar_mul_hodgeX_sq :
    hodgeXStar m * hodgeX m * (hodgeXStar m * hodgeX m) = -𝔯 * (hodgeXStar m * hodgeX m) :=
  LinearMap.ext fun P => by
    have h := LinearMap.congr_fun (hodgeXStar_mul_hodgeX_mul_hodgeXStar (m := m)) (hodgeX m P)
    simpa only [mul_apply_eq_comp] using h

/-! ### The words `Ω` -/

/-- **The words of `Ω`** [DLS12, (6)], alternating in `x` and `x*`: `one = 1`, `x p = x(x*x)^p`,
`xStar p = x*(xx*)^p`, `xxStar p = (xx*)^{p+1}`, `xStarX p = (x*x)^{p+1}`. -/
inductive HodgeWord : Type
  | one
  | x (p : ℕ)
  | xStar (p : ℕ)
  | xxStar (p : ℕ)
  | xStarX (p : ℕ)
  deriving DecidableEq

/-- **`Ω = {1, x, x*, xx*, x*x, xx*x, x*xx*, …}`** [DLS12, (6)]: the word as an operator. -/
def hodgeOmega (m : ℕ) : HodgeWord → Module.End ℝ (CliffordPolynomial m)
  | .one => 1
  | .x p => hodgeX m * (hodgeXStar m * hodgeX m) ^ p
  | .xStar p => hodgeXStar m * (hodgeX m * hodgeXStar m) ^ p
  | .xxStar p => (hodgeX m * hodgeXStar m) ^ (p + 1)
  | .xStarX p => (hodgeXStar m * hodgeX m) ^ (p + 1)

/-- `x(x*x)^p = (−r²)^p x`. -/
theorem hodgeOmega_x (p : ℕ) : hodgeOmega m (.x p) = (-𝔯) ^ p * hodgeX m := by
  induction p with
  | zero => simp [hodgeOmega]
  | succ p ih =>
    rw [hodgeOmega] at ih ⊢
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, hodgeX_mul_hodgeXStar_mul_hodgeX, ← mul_assoc,
      pow_succ]

/-- `x*(xx*)^p = (−r²)^p x*`. -/
private theorem hodgeOmega_xStar (p : ℕ) : hodgeOmega m (.xStar p) = (-𝔯) ^ p * hodgeXStar m := by
  induction p with
  | zero => simp [hodgeOmega]
  | succ p ih =>
    rw [hodgeOmega] at ih ⊢
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, hodgeXStar_mul_hodgeX_mul_hodgeXStar, ← mul_assoc,
      pow_succ]

/-- `(xx*)^{p+1} = (−r²)^p xx*`. -/
private theorem hodgeOmega_xxStar (p : ℕ) :
    hodgeOmega m (.xxStar p) = (-𝔯) ^ p * (hodgeX m * hodgeXStar m) := by
  induction p with
  | zero => simp [hodgeOmega]
  | succ p ih =>
    rw [hodgeOmega] at ih ⊢
    rw [pow_succ, ih, mul_assoc, hodgeX_mul_hodgeXStar_sq, ← mul_assoc, ← pow_succ]

/-- `(x*x)^{p+1} = (−r²)^p x*x`. -/
private theorem hodgeOmega_xStarX (p : ℕ) :
    hodgeOmega m (.xStarX p) = (-𝔯) ^ p * (hodgeXStar m * hodgeX m) := by
  induction p with
  | zero => simp [hodgeOmega]
  | succ p ih =>
    rw [hodgeOmega] at ih ⊢
    rw [pow_succ, ih, mul_assoc, hodgeXStar_mul_hodgeX_sq, ← mul_assoc, ← pow_succ]

/-- `Ω(w) P` for the words, applied. -/
theorem hodgeOmega_x_apply (p : ℕ) (P : CliffordPolynomial m) :
    hodgeOmega m (.x p) P = ((-1 : ℝ) ^ p) • polynomialRadiusPowerLinearMap p (-𝔵⁺ P) := by
  rw [hodgeOmega_x, mul_apply_eq_comp, neg_radiusSq_pow_apply, hodgeX_apply]

theorem hodgeOmega_xStar_apply (p : ℕ) (P : CliffordPolynomial m) :
    hodgeOmega m (.xStar p) P = ((-1 : ℝ) ^ p) • polynomialRadiusPowerLinearMap p (-𝔵⁻ P) := by
  rw [hodgeOmega_xStar, mul_apply_eq_comp, neg_radiusSq_pow_apply, hodgeXStar_apply]

theorem hodgeOmega_xxStar_apply (p : ℕ) (P : CliffordPolynomial m) :
    hodgeOmega m (.xxStar p) P = ((-1 : ℝ) ^ p) • polynomialRadiusPowerLinearMap p (𝔵⁺ (𝔵⁻ P)) := by
  rw [hodgeOmega_xxStar, mul_apply_eq_comp, neg_radiusSq_pow_apply, mul_apply_eq_comp,
    hodgeX_apply, hodgeXStar_apply]
  simp only [map_neg, neg_neg]

theorem hodgeOmega_xStarX_apply (p : ℕ) (P : CliffordPolynomial m) :
    hodgeOmega m (.xStarX p) P = ((-1 : ℝ) ^ p) • polynomialRadiusPowerLinearMap p (𝔵⁻ (𝔵⁺ P)) := by
  rw [hodgeOmega_xStarX, mul_apply_eq_comp, neg_radiusSq_pow_apply, mul_apply_eq_comp,
    hodgeX_apply, hodgeXStar_apply]
  simp only [map_neg, neg_neg]

/-- The words commute with the action of `O(m)`. -/
theorem hodgeOmega_formOrthogonalAction (w : HodgeWord) (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    hodgeOmega m w (formOrthogonalAction A P) = formOrthogonalAction A (hodgeOmega m w P) := by
  have hX : hodgeX m * formOrthogonalAction A = formOrthogonalAction A * hodgeX m :=
    LinearMap.ext fun Q => by
      simp [hodgeX, positionOuterOn_formOrthogonalAction]
  have hXs : hodgeXStar m * formOrthogonalAction A = formOrthogonalAction A * hodgeXStar m :=
    LinearMap.ext fun Q => by
      simp [hodgeXStar, positionInnerOn_formOrthogonalAction]
  have hc : Commute (hodgeOmega m w) (formOrthogonalAction A) := by
    have h1 : Commute (hodgeX m) (formOrthogonalAction A) := hX
    have h2 : Commute (hodgeXStar m) (formOrthogonalAction A) := hXs
    cases w with
    | one => exact Commute.one_left _
    | x p => exact h1.mul_left ((h2.mul_left h1).pow_left p)
    | xStar p => exact h2.mul_left ((h1.mul_left h2).pow_left p)
    | xxStar p => exact (h1.mul_left h2).pow_left _
    | xStarX p => exact (h2.mul_left h1).pow_left _
  exact LinearMap.congr_fun hc.eq P

/-! ### The pieces `w H^s_k` and `P*_{(s,k)}` -/

/-- **`w H^s_k`**, for `i = ((s, k), w)`. -/
abbrev hodgeOmegaPiece (m : ℕ) (i : (ℕ × ℕ) × HodgeWord) : Submodule ℝ (CliffordPolynomial m) :=
  (hodgeDeRhamSubmodule m i.1.1 i.1.2).map (hodgeOmega m i.2)

/-- **`P*_{(s,k)} = ⨁_{w ∈ Ω} w H^s_k`** [DLS12, (7)]. -/
def hodgeIsotypic (m s k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  ⨆ w : HodgeWord, (hodgeDeRhamSubmodule m s k).map (hodgeOmega m w)

/-- The index set of [DLS12, (7)]: `(0, 0)`, `(m, 0)` and `(s, k)` with `1 ≤ s ≤ m − 1`. -/
def hodgeIndexSet (m : ℕ) : Set (ℕ × ℕ) :=
  {c | c = (0, 0) ∨ c = (m, 0) ∨ (1 ≤ c.1 ∧ c.1 ≤ m - 1)}

/-- **[DLS12, Lemma 1 (a1)]**: `Ker^s_0 Δ = H^s_0`. -/
theorem harmonicFormSubmodule_zero (s : ℕ) :
    harmonicFormSubmodule m s 0 = hodgeDeRhamSubmodule m s 0 := by
  refine le_antisymm (fun P hP => ?_) (hodgeDeRham_le_harmonicForm s 0)
  rw [hodgeDeRhamSubmodule_zero]
  exact (mem_harmonicFormSubmodule.1 hP).1

/-- Outside the index set, `H^s_k = 0`. -/
private theorem hodgeDeRhamSubmodule_eq_bot_of_not_mem (hm : 0 < m) {s k : ℕ}
    (h : (s, k) ∉ hodgeIndexSet m) : hodgeDeRhamSubmodule m s k = ⊥ := by
  simp only [hodgeIndexSet, Set.mem_ofPred_eq, Prod.mk.injEq, not_or, not_and] at h
  rcases Nat.lt_or_ge m s with hs | hs
  · exact hodgeDeRhamSubmodule_eq_bot_of_lt hs
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · exact hodgeDeRhamSubmodule_zero_left_eq_bot (h.1 rfl)
  · have : s = m := by
      by_contra hne
      exact h.2.2 hs0 (by omega)
    subst this
    exact hodgeDeRhamSubmodule_self_eq_bot (h.2.1 rfl)

/-- `(s, 0)` lies in the index set for `s ≤ m`. -/
theorem mem_hodgeIndexSet_zero {s : ℕ} (hs : s ≤ m) : (s, 0) ∈ hodgeIndexSet m := by
  rcases Nat.eq_zero_or_pos s with rfl | h0
  · exact Or.inl rfl
  rcases hs.lt_or_eq with h | rfl
  · exact Or.inr (Or.inr ⟨h0, by omega⟩)
  · exact Or.inr (Or.inl rfl)

/-- **[DLS12, Lemma 1 (a2)], Theorem 1**: the `H^s_k` with `(s, k)` in the index set are nonzero. -/
theorem hodgeDeRhamSubmodule_ne_bot {s k : ℕ} (h : (s, k) ∈ hodgeIndexSet m) :
    hodgeDeRhamSubmodule m s k ≠ ⊥ := by
  have hconst : ∀ A : Finset (Fin m), hodgeDeRhamSubmodule m A.card 0 ≠ ⊥ := fun A hb => by
    have := ofClifford_mem_hodgeDeRham (euclideanCliffordMonomial_mem_euclideanGrade A)
    rw [hb, Submodule.mem_bot] at this
    have h0 : euclideanCliffordMonomial m A = 0 := ofClifford_injective (this.trans
      (by simp [CliffordPolynomial.ofClifford]))
    rw [← euclideanCliffordBasis_eq_monomial] at h0
    exact (euclideanCliffordBasis m).ne_zero A h0
  rcases h with h | h | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa using hconst ∅
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa using hconst univ
  · intro hb
    have hm : 2 ≤ m := by omega
    have hd := finrank_hodgeDeRhamSubmodule hm (s := s) (by omega) k
    rw [hb, finrank_bot, hodgeDeRhamDim, ite_eq_right (by omega)] at hd
    have c1 : (0 : ℝ) < (m - 2).choose (s - 1) := by exact_mod_cast Nat.choose_pos (by omega)
    have c2 : (0 : ℝ) < (k + m - 2).choose (m - 2) := by exact_mod_cast Nat.choose_pos (by omega)
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast h1
    have hsm : (s : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : s + 1 ≤ m)
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have : (0 : ℝ) < ((m - 2).choose (s - 1) : ℝ) * ((k + m - 2).choose (m - 2) : ℝ) *
        ((2 * (k : ℝ) + m) * ((k : ℝ) + m - 1) / (((k : ℝ) + s) * ((k : ℝ) + m - s))) :=
      mul_pos (mul_pos c1 c2) (div_pos (mul_pos (by linarith) (by linarith))
        (mul_pos (by linarith) (by linarith)))
    rw [← hd] at this
    simp at this

/-! ### Independence -/

/-- The grade-and-degree spaces `P^t_n` are independent. -/
theorem iSupIndep_formPolynomials :
    iSupIndep fun c : ℕ × ℕ => formPolynomials m c.1 c.2 := by
  refine ClassicalAnalysis.iSupIndep_of_proj
    (fun c => polyGradeProj m c.1 * ((cliffordHomogeneousComponent c.2).restrictScalars ℝ))
    (fun c P hP => ?_) (fun c c' hne P hP => ?_)
  · simp only [mul_apply_eq_comp, LinearMap.restrictScalars_apply,
      cliffordHomogeneousComponent_of_mem hP.2, ite_true]
    exact polyGradeProj_of_mem hP.1
  · simp only [mul_apply_eq_comp, LinearMap.restrictScalars_apply,
      cliffordHomogeneousComponent_of_mem hP.2]
    split_ifs with h
    · rw [polyGradeProj_of_mem_of_ne hP.1 fun h' => hne (Prod.ext h' h.symm)]
    · exact map_zero _

/-- The grade-and-degree spaces `P^t_n` span. -/
theorem iSup_formPolynomials : ⨆ c : ℕ × ℕ, formPolynomials m c.1 c.2 = ⊤ := by
  refine eq_top_iff.2 fun P _ => ?_
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent P
  rw [← hN N le_rfl]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [← sum_polyGradeProj (cliffordHomogeneousComponent n P)]
  refine Submodule.sum_mem _ fun t _ => Submodule.mem_iSup_of_mem (t, n) ?_
  exact ⟨polyGradeProj_mem t _, polyGradeProj_mem_homogeneous t (cliffordHomogeneousComponent_mem n P)⟩

/-- **The pieces of [DLS11, (7)]** in `P^t_n`, for `c = ((t, n), l)`: `l = none` is `H^t_n`, and
`l = some (j, a)` is `r^{2j}U^t_{n−2j}`, `r^{2j}V^t_{n−2j}`, `r^{2j}Z^t_{n−2j}` for `a = 0, 1, 2`.
-/
def hodgeFischerPiece (m : ℕ) (c : (ℕ × ℕ) × Option (ℕ × Fin 3)) :
    Submodule ℝ (CliffordPolynomial m) :=
  match c.2 with
  | none => hodgeDeRhamSubmodule m c.1.1 c.1.2
  | some (j, a) => radialFormPiece (![hodgeUSubmodule m c.1.1 (c.1.2 - 2 * j),
      hodgeVSubmodule m c.1.1 (c.1.2 - 2 * j), hodgeZSubmodule m c.1.1 (c.1.2 - 2 * j)] a) j

private theorem radialFormPiece_le_form {t n j : ℕ} {S : Submodule ℝ (CliffordPolynomial m)}
    (hS : S ≤ formPolynomials m t (n - 2 * j)) (h0 : n < 2 * j → S = ⊥) :
    radialFormPiece S j ≤ formPolynomials m t n := by
  rintro _ ⟨Q, hQ, rfl⟩
  rw [polynomialRadiusPowerLinearMap_apply]
  by_cases hj : 2 * j ≤ n
  · have := polynomialRadiusPower_mem_form j (hS hQ)
    rwa [Nat.sub_add_cancel hj] at this
  · rw [h0 (by omega)] at hQ
    rw [(Submodule.mem_bot ℝ).1 hQ, polynomialRadiusPower_zero_value]
    exact zero_mem _

private theorem harmonicForm_le_form (s k : ℕ) :
    harmonicFormSubmodule m s k ≤ formPolynomials m s k := fun _ hP =>
  (mem_harmonicFormSubmodule.1 hP).1

private theorem hodgeFischerPiece_le (c : (ℕ × ℕ) × Option (ℕ × Fin 3)) :
    hodgeFischerPiece m c ≤ formPolynomials m c.1.1 c.1.2 := by
  obtain ⟨⟨t, n⟩, _ | ⟨j, a⟩⟩ := c
  · exact hodgeDeRham_le_formPolynomials t n
  · rcases a with ⟨_ | _ | _ | _, ha⟩
    · change radialFormPiece (hodgeUSubmodule m t (n - 2 * j)) j ≤ _
      exact radialFormPiece_le_form ((hodgeUSubmodule_le _ _).trans (harmonicForm_le_form _ _))
        fun h => by
          have h' : n < 2 * j := h
          rw [show n - 2 * j = 0 by omega, hodgeUSubmodule_zero_right]
    · change radialFormPiece (hodgeVSubmodule m t (n - 2 * j)) j ≤ _
      exact radialFormPiece_le_form ((hodgeVSubmodule_le _ _).trans (harmonicForm_le_form _ _))
        fun h => by
          have h' : n < 2 * j := h
          rw [show n - 2 * j = 0 by omega, hodgeVSubmodule_zero]
    · exact radialZ_le_form j
    · omega

/-- **[DLS11, (7)] as an independent family**, `m ≥ 1`. -/
theorem iSupIndep_hodgeFischerPiece_fiber (hm : 0 < m) (t n : ℕ) :
    iSupIndep fun l : Option (ℕ × Fin 3) => hodgeFischerPiece m ((t, n), l) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S v hv hsum
  set v' : Option (ℕ × Fin 3) → CliffordPolynomial m := fun l => if l ∈ S then v l else 0
  have hv' : ∀ l, v' l ∈ hodgeFischerPiece m ((t, n), l) := fun l => by
    by_cases hl : l ∈ S
    · simp only [v', hl, ite_true]; exact hv l hl
    · simp only [v', hl, ite_false]; exact zero_mem _
  have hbig : ∀ j a, n / 2 < j → v' (some (j, a)) = 0 := fun j a hj => by
    have h := hv' (some (j, a))
    have hn : n - 2 * j = 0 := by omega
    have hbot : hodgeFischerPiece m ((t, n), some (j, a)) = ⊥ := by
      rcases a with ⟨_ | _ | _ | _, ha⟩
      · change radialFormPiece (hodgeUSubmodule m t (n - 2 * j)) j = ⊥
        rw [hn, hodgeUSubmodule_zero_right]; exact Submodule.map_bot _
      · change radialFormPiece (hodgeVSubmodule m t (n - 2 * j)) j = ⊥
        rw [hn, hodgeVSubmodule_zero]; exact Submodule.map_bot _
      · change radialFormPiece (hodgeZSubmodule m t (n - 2 * j)) j = ⊥
        rw [hn, hodgeZSubmodule, ite_eq_right (by omega)]; exact Submodule.map_bot _
      · omega
    rw [hbot] at h
    exact (Submodule.mem_bot ℝ).1 h
  set T : Finset (Option (ℕ × Fin 3)) :=
    insert none ((range (n / 2 + 1) ×ˢ (univ : Finset (Fin 3))).map Function.Embedding.some)
  have hST : ∑ l ∈ S, v l = ∑ l ∈ T, v' l := by
    have e1 : ∑ l ∈ S, v l = ∑ l ∈ S ∪ T, v' l := by
      rw [← sum_subset subset_union_left fun l _ hl => by simp [v', hl]]
      exact sum_congr rfl fun l hl => by simp [v', hl]
    rw [e1, ← sum_subset subset_union_right fun l _ hl => ?_]
    rcases l with _ | ⟨j, a⟩
    · simp [T] at hl
    · refine hbig j a ?_
      simp only [T, mem_insert, reduceCtorEq, false_or, mem_map, mem_product, mem_range,
        mem_univ, and_true, Function.Embedding.some_apply, Option.some.injEq, Prod.exists] at hl
      by_contra hj
      exact hl ⟨j, a, by omega, rfl⟩
  have hT : ∑ l ∈ T, v' l = v' none + ∑ j ∈ range (n / 2 + 1),
      (v' (some (j, 0)) + v' (some (j, 1)) + v' (some (j, 2))) := by
    rw [sum_insert (by simp), sum_map, sum_product]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_three]
    rfl
  have huniq := hodgeFischer_unique hm (s := t) (k := n) (h := v' none)
    (u := fun j => v' (some (j, 0))) (v := fun j => v' (some (j, 1)))
    (z := fun j => v' (some (j, 2))) (hv' none) (fun j => hv' (some (j, 0)))
    (fun j => hv' (some (j, 1))) (fun j => hv' (some (j, 2))) (by rw [← hT, ← hST, hsum])
  intro l hl
  have hvl : v l = v' l := by simp [v', hl]
  rw [hvl]
  rcases l with _ | ⟨j, a⟩
  · exact huniq.1
  · by_cases hj : j ∈ range (n / 2 + 1)
    · obtain ⟨h0, h1, h2⟩ := huniq.2 j hj
      rcases a with ⟨_ | _ | _ | _, ha⟩
      · exact h0
      · exact h1
      · exact h2
      · omega
    · exact hbig j a (by simp at hj; omega)

/-- **[DLS11, (7)] across all grades and degrees**: the pieces `hodgeFischerPiece` are
independent, `m ≥ 1`. -/
theorem iSupIndep_hodgeFischerPiece (hm : 0 < m) : iSupIndep (hodgeFischerPiece m) := by
  refine ClassicalAnalysis.iSupIndep_of_fiber Prod.fst iSupIndep_formPolynomials
    hodgeFischerPiece_le fun c => ?_
  have := (iSupIndep_hodgeFischerPiece_fiber hm c.1 c.2).comp
    (f := fun i : {i : (ℕ × ℕ) × Option (ℕ × Fin 3) // i.1 = c} => i.1.2)
    fun a b hab => Subtype.ext (Prod.ext (a.2.trans b.2.symm) hab)
  refine this.mono fun i => ?_
  obtain ⟨⟨c', l⟩, rfl⟩ := i
  exact le_rfl

/-- `xx* h ∈ Z^s_{k+2}` for `h ∈ H^s_k`: `xx*h = (2k + m)⁻¹ (w(h) − (k + s) r²h)`. -/
private theorem positionOuterOn_positionInnerOn_mem_hodgeZ (hm : 0 < m) {s k : ℕ}
    {h : CliffordPolynomial m} (hh : h ∈ hodgeDeRhamSubmodule m s k) :
    𝔵⁺ (𝔵⁻ h) ∈ hodgeZSubmodule m s (k + 2) := by
  rw [hodgeZSubmodule, ite_eq_left (by omega), Nat.add_sub_cancel, hodgeWSubmodule_add_two]
  have hc : (2 * (k : ℝ) + m) ≠ 0 := by positivity
  refine Submodule.mem_sup.2 ⟨polynomialRadiusSqLinearMap ((-((k : ℝ) + s) / (2 * k + m)) • h),
    ⟨_, Submodule.smul_mem _ _ hh, rfl⟩, hodgeWMap m s k ((2 * (k : ℝ) + m)⁻¹ • h),
    ⟨_, Submodule.smul_mem _ _ hh, rfl⟩, ?_⟩
  rw [map_smul, map_smul, hodgeWMap_eq_radiusSq]
  change _ • polynomialRadiusSq h + _ = _
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, ← add_assoc,
    add_right_comm, ← add_smul]
  have key : -((k : ℝ) + s) / (2 * k + m) + (2 * (k : ℝ) + m)⁻¹ * (k + s) = 0 := by
    field_simp
    ring
  rw [key, zero_smul, zero_add]

/-- `x*x h ∈ Z^s_{k+2}` for `h ∈ H^s_k`: `x*x = −r² − xx*`. -/
private theorem positionInnerOn_positionOuterOn_mem_hodgeZ (hm : 0 < m) {s k : ℕ}
    {h : CliffordPolynomial m} (hh : h ∈ hodgeDeRhamSubmodule m s k) :
    𝔵⁻ (𝔵⁺ h) ∈ hodgeZSubmodule m s (k + 2) := by
  have hZ := positionOuterOn_positionInnerOn_mem_hodgeZ hm hh
  have hr : polynomialRadiusSq h ∈ hodgeZSubmodule m s (k + 2) := by
    rw [hodgeZSubmodule, ite_eq_left (by omega), Nat.add_sub_cancel]
    exact Submodule.mem_sup_left ⟨h, hh, rfl⟩
  have : 𝔵⁻ (𝔵⁺ h) = -polynomialRadiusSq h - 𝔵⁺ (𝔵⁻ h) := by
    rw [polynomialRadiusSq_eq_neg_outer_inner]; abel
  rw [this]
  exact sub_mem (neg_mem hr) hZ

/-- The label of a piece `w H^s_k`: its grade and degree `(t, n)`, and the piece of
[DLS11, (7)] in `P^t_n` that contains it. -/
private def hodgeWordLabel : (ℕ × ℕ) × HodgeWord → (ℕ × ℕ) × Option (ℕ × Fin 3)
  | ((s, k), .one) => ((s, k), none)
  | ((s, k), .x p) => ((s + 1, k + 2 * p + 1), some (p, 0))
  | ((s, k), .xStar p) => ((s - 1, k + 2 * p + 1), some (p, 1))
  | ((s, k), .xxStar p) => ((s, k + 2 * p + 2), some (p, 2))
  | ((s, k), .xStarX p) => ((s, k + 2 * p + 2), some (p, 2))

/-- `x* H^0_k = 0`. -/
private theorem hodgeOmegaPiece_zero_xStar (k p : ℕ) : hodgeOmegaPiece m ((0, k), .xStar p) = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨h, hh, rfl⟩
  rw [Submodule.mem_bot, hodgeOmega_xStar_apply,
    positionInnerOn_of_mem_grade_zero (hodgeDeRham_le_formPolynomials _ _ hh).1, neg_zero,
    map_zero, smul_zero]

private theorem hodgeOmegaPiece_le_label (hm : 0 < m) (i : (ℕ × ℕ) × HodgeWord) :
    hodgeOmegaPiece m i ≤ hodgeFischerPiece m (hodgeWordLabel i) := by
  obtain ⟨⟨s, k⟩, w⟩ := i
  rintro _ ⟨h, hh, rfl⟩
  cases w with
  | one =>
    change (1 : Module.End ℝ (CliffordPolynomial m)) h ∈ hodgeDeRhamSubmodule m s k
    exact hh
  | x p =>
    change _ ∈ radialFormPiece (hodgeUSubmodule m (s + 1) (k + 2 * p + 1 - 2 * p)) p
    rw [show k + 2 * p + 1 - 2 * p = k + 1 by omega, hodgeUSubmodule_succ, hodgeOmega_x_apply,
      ← map_smul]
    exact ⟨_, Submodule.smul_mem _ _ (neg_mem ⟨h, hh, rfl⟩), rfl⟩
  | xStar p =>
    change _ ∈ radialFormPiece (hodgeVSubmodule m (s - 1) (k + 2 * p + 1 - 2 * p)) p
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [hodgeOmega_xStar_apply,
        positionInnerOn_of_mem_grade_zero (hodgeDeRham_le_formPolynomials _ _ hh).1, neg_zero,
        map_zero, smul_zero]
      exact zero_mem _
    rw [show k + 2 * p + 1 - 2 * p = k + 1 by omega, hodgeVSubmodule_succ, Nat.sub_add_cancel hs,
      hodgeOmega_xStar_apply, ← map_smul]
    exact ⟨_, Submodule.smul_mem _ _ (neg_mem ⟨h, hh, rfl⟩), rfl⟩
  | xxStar p =>
    change _ ∈ radialFormPiece (hodgeZSubmodule m s (k + 2 * p + 2 - 2 * p)) p
    rw [show k + 2 * p + 2 - 2 * p = k + 2 by omega, hodgeOmega_xxStar_apply, ← map_smul]
    exact ⟨_, Submodule.smul_mem _ _ (positionOuterOn_positionInnerOn_mem_hodgeZ hm hh), rfl⟩
  | xStarX p =>
    change _ ∈ radialFormPiece (hodgeZSubmodule m s (k + 2 * p + 2 - 2 * p)) p
    rw [show k + 2 * p + 2 - 2 * p = k + 2 by omega, hodgeOmega_xStarX_apply, ← map_smul]
    exact ⟨_, Submodule.smul_mem _ _ (positionInnerOn_positionOuterOn_mem_hodgeZ hm hh), rfl⟩

/-- **`xx*H^s_k ∩ x*xH^s_k = 0`**: if `xx*h₁ = x*xh₂`, applying `d*` and `d` gives
`(k + m − s + 2)h₁ + (k + m − s)h₂ = 0` and `(k + s)h₁ + (k + s + 2)h₂ = 0`, a system of determinant
`2(2k + m + 2) ≠ 0`. -/
theorem positionOuterOn_positionInnerOn_eq_zero_of_eq {s k : ℕ} {h₁ h₂ : CliffordPolynomial m}
    (hh₁ : h₁ ∈ hodgeDeRhamSubmodule m s k) (hh₂ : h₂ ∈ hodgeDeRhamSubmodule m s k)
    (he : 𝔵⁺ (𝔵⁻ h₁) = 𝔵⁻ (𝔵⁺ h₂)) : 𝔵⁺ (𝔵⁻ h₁) = 0 := by
  have hP₁ := hodgeDeRham_le_formPolynomials _ _ hh₁
  have hP₂ := hodgeDeRham_le_formPolynomials _ _ hh₂
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [positionInnerOn_of_mem_grade_zero hP₁.1, map_zero]
  rcases Nat.lt_or_ge s m with hsm | hsm
  · obtain ⟨-, hd₁, hδ₁⟩ := mem_hodgeDeRham_iff_form.1 hh₁
    obtain ⟨-, hd₂, hδ₂⟩ := mem_hodgeDeRham_iff_form.1 hh₂
    -- `d*` of both sides
    have e₁ := congrArg 𝔡⁻ he
    rw [diracInnerOn_positionOuterOn_positionInnerOn hP₁, hδ₁, map_zero, map_zero, add_zero,
      diracInnerOn_positionInnerOn, diracInnerOn_positionOuterOn_of_mem hh₂, map_smul] at e₁
    -- `d` of both sides
    have e₂ := congrArg 𝔡⁺ he
    rw [diracOuterOn_positionOuterOn, diracOuterOn_positionInnerOn_of_mem hh₁, map_smul,
      diracOuterOn_positionInnerOn_positionOuterOn hP₂, hd₂, map_zero, map_zero, add_zero] at e₂
    have f₁ : 𝔵⁻ (((k : ℝ) + m - s + 2) • h₁ + ((k : ℝ) + m - s) • h₂) = 𝔵⁻ 0 := by
      rw [map_add, map_smul, map_smul, map_zero]
      linear_combination (norm := module) -e₁
    have f₂ : 𝔵⁺ (((k : ℝ) + s) • h₁ + ((k : ℝ) + s + 2) • h₂) = 𝔵⁺ 0 := by
      rw [map_add, map_smul, map_smul, map_zero]
      linear_combination (norm := module) e₂
    have g₁ := injOn_positionInnerOn (Or.inl hs)
      (add_mem (Submodule.smul_mem _ _ hh₁) (Submodule.smul_mem _ _ hh₂)) (zero_mem _) f₁
    have g₂ := injOn_positionOuterOn (Or.inl hsm)
      (add_mem (Submodule.smul_mem _ _ hh₁) (Submodule.smul_mem _ _ hh₂)) (zero_mem _) f₂
    have hdet : (2 * (2 * (k : ℝ) + m + 2)) • h₁ = 0 := by
      have : (2 * (2 * (k : ℝ) + m + 2)) • h₁ =
          ((k : ℝ) + s + 2) • (((k : ℝ) + m - s + 2) • h₁ + ((k : ℝ) + m - s) • h₂) -
            ((k : ℝ) + m - s) • (((k : ℝ) + s) • h₁ + ((k : ℝ) + s + 2) • h₂) := by
        module
      rw [this, g₁, g₂, smul_zero, smul_zero, sub_zero]
    have h0 : h₁ = 0 := (smul_eq_zero.1 hdet).resolve_left (by positivity)
    rw [h0, map_zero, map_zero]
  · rcases hsm.lt_or_eq with hsm | rfl
    · have hb : h₁ ∈ (⊥ : Submodule ℝ (CliffordPolynomial m)) := by
        rw [← hodgeDeRhamSubmodule_eq_bot_of_lt (k := k) hsm]; exact hh₁
      rw [(Submodule.mem_bot ℝ).1 hb, map_zero, map_zero]
    · rw [he, positionOuterOn_of_mem_grade_top hP₂.1, map_zero]

/-- **[DLS12, p. 7]**: `(xx*)^{p+1}H^s_k ∩ (x*x)^{p+1}H^s_k = 0`, `m ≥ 1`. -/
theorem disjoint_hodgeOmega_xxStar_xStarX (hm : 0 < m) (s k p : ℕ) :
    Disjoint ((hodgeDeRhamSubmodule m s k).map (hodgeOmega m (.xxStar p)))
      ((hodgeDeRhamSubmodule m s k).map (hodgeOmega m (.xStarX p))) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, he⟩
  rw [hodgeOmega_xxStar_apply, hodgeOmega_xStarX_apply] at he
  rw [hodgeOmega_xxStar_apply]
  have hp : ((-1 : ℝ) ^ p) ≠ 0 := pow_ne_zero _ (by norm_num)
  have he' := smul_right_injective _ hp he
  simp only [polynomialRadiusPowerLinearMap_apply] at he'
  have := positionOuterOn_positionInnerOn_eq_zero_of_eq hh₁ hh₂
    (polynomialRadiusPower_injective hm p he').symm
  rw [this, map_zero, smul_zero]

private theorem hodgeWordLabel_fiber {i j : (ℕ × ℕ) × HodgeWord}
    (hij : hodgeWordLabel i = hodgeWordLabel j) (hi : hodgeOmegaPiece m i ≠ ⊥)
    (hj : hodgeOmegaPiece m j ≠ ⊥) :
    i = j ∨ ∃ s k p, (i = ((s, k), .xxStar p) ∧ j = ((s, k), .xStarX p)) ∨
      (i = ((s, k), .xStarX p) ∧ j = ((s, k), .xxStar p)) := by
  obtain ⟨⟨s, k⟩, w⟩ := i
  obtain ⟨⟨s', k'⟩, w'⟩ := j
  cases w <;> cases w' <;> simp [hodgeWordLabel] at hij
  · obtain ⟨rfl, rfl⟩ := hij
    exact Or.inl rfl
  · obtain ⟨⟨rfl, h⟩, rfl⟩ := hij
    obtain rfl : k = k' := by omega
    exact Or.inl rfl
  · rename_i p p'
    obtain ⟨⟨h1, h⟩, rfl⟩ := hij
    have hs : s ≠ 0 := fun h0 => by subst h0; exact hi (hodgeOmegaPiece_zero_xStar k p)
    have hs' : s' ≠ 0 := fun h0 => by subst h0; exact hj (hodgeOmegaPiece_zero_xStar k' p)
    obtain rfl : s = s' := by omega
    obtain rfl : k = k' := by omega
    exact Or.inl rfl
  · obtain ⟨⟨rfl, h⟩, rfl⟩ := hij
    obtain rfl : k = k' := by omega
    exact Or.inl rfl
  · obtain ⟨⟨rfl, h⟩, rfl⟩ := hij
    obtain rfl : k = k' := by omega
    exact Or.inr ⟨s, k, _, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨⟨rfl, h⟩, rfl⟩ := hij
    obtain rfl : k = k' := by omega
    exact Or.inr ⟨s, k, _, Or.inr ⟨rfl, rfl⟩⟩
  · obtain ⟨⟨rfl, h⟩, rfl⟩ := hij
    obtain rfl : k = k' := by omega
    exact Or.inl rfl

/-- **[DLS12, Theorem 1]**, directness: the pieces `w H^s_k`, over all `(s, k)` and `w ∈ Ω`, are
independent, `m ≥ 1`. -/
theorem iSupIndep_hodgeOmegaPiece (hm : 0 < m) : iSupIndep (hodgeOmegaPiece m) := by
  refine ClassicalAnalysis.iSupIndep_of_fiber hodgeWordLabel (iSupIndep_hodgeFischerPiece hm)
    (hodgeOmegaPiece_le_label hm) fun c => ?_
  refine ClassicalAnalysis.iSupIndep_of_ne_bot_pair fun i j hij hi hj => ?_
  have hdisj : ∀ s k p, Disjoint (hodgeOmegaPiece m ((s, k), .xxStar p))
      (hodgeOmegaPiece m ((s, k), .xStarX p)) := fun s k p =>
    disjoint_hodgeOmega_xxStar_xStarX hm s k p
  rcases hodgeWordLabel_fiber (i.2.trans j.2.symm) hi hj with h | ⟨s, k, p, h⟩
  · exact absurd (Subtype.ext h) hij
  · refine ⟨?_, fun l hl => ?_⟩
    · change Disjoint (hodgeOmegaPiece m i.1) (hodgeOmegaPiece m j.1)
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        exact hdisj s k p
      · rw [h1, h2]
        exact (hdisj s k p).symm
    · rcases hodgeWordLabel_fiber (l.2.trans i.2.symm) hl hi with h' | ⟨s', k', p', h'⟩
      · exact Or.inl (Subtype.ext h')
      · right
        apply Subtype.ext
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
          rw [h1] at h2' <;> simp only [Prod.mk.injEq] at h2'
        · simp at h2'
        · obtain ⟨⟨rfl, rfl⟩, h3⟩ := h2'
          simp only [HodgeWord.xxStar.injEq] at h3
          rw [h1', h2, h3]
        · obtain ⟨⟨rfl, rfl⟩, h3⟩ := h2'
          simp only [HodgeWord.xStarX.injEq] at h3
          rw [h1', h2, h3]
        · simp at h2'

/-! ### The displays of the proof of Theorem 1 -/

private theorem hodgeOmega_x_eq_smul (p : ℕ) :
    hodgeOmega m (.x p) = ((-1 : ℝ) ^ p) • (polynomialRadiusPowerLinearMap p * hodgeX m) :=
  LinearMap.ext fun P => by
    rw [hodgeOmega_x, mul_apply_eq_comp, neg_radiusSq_pow_apply]
    rfl

private theorem hodgeOmega_xStar_eq_smul (p : ℕ) :
    hodgeOmega m (.xStar p) = ((-1 : ℝ) ^ p) • (polynomialRadiusPowerLinearMap p * hodgeXStar m) :=
  LinearMap.ext fun P => by
    rw [hodgeOmega_xStar, mul_apply_eq_comp, neg_radiusSq_pow_apply]
    rfl

private theorem hodgeOmega_xxStar_eq_smul (p : ℕ) :
    hodgeOmega m (.xxStar p) =
      ((-1 : ℝ) ^ p) • (polynomialRadiusPowerLinearMap p * (hodgeX m * hodgeXStar m)) :=
  LinearMap.ext fun P => by
    rw [hodgeOmega_xxStar, mul_apply_eq_comp, neg_radiusSq_pow_apply]
    rfl

private theorem hodgeOmega_xStarX_eq_smul (p : ℕ) :
    hodgeOmega m (.xStarX p) =
      ((-1 : ℝ) ^ p) • (polynomialRadiusPowerLinearMap p * (hodgeXStar m * hodgeX m)) :=
  LinearMap.ext fun P => by
    rw [hodgeOmega_xStarX, mul_apply_eq_comp, neg_radiusSq_pow_apply]
    rfl

private theorem neg_one_pow_ne_zero (p : ℕ) : ((-1 : ℝ) ^ p) ≠ 0 := pow_ne_zero _ (by norm_num)

private theorem map_mul_eq (S : Submodule ℝ (CliffordPolynomial m))
    (f g : Module.End ℝ (CliffordPolynomial m)) : S.map (f * g) = (S.map g).map f := by
  rw [Module.End.mul_eq_comp, Submodule.map_comp]

/-- **[DLS12, p. 7]**: `r^{2p}U^s_k = (xx*)^p x H^{s−1}_{k−1}` for `s, k ≥ 1` (the word
`(xx*)^p x = x(x*x)^p`). -/
theorem radialFormPiece_hodgeU_eq {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (p : ℕ) :
    radialFormPiece (hodgeUSubmodule m s k) p =
      (hodgeDeRhamSubmodule m (s - 1) (k - 1)).map (hodgeOmega m (.x p)) := by
  rw [hodgeOmega_x_eq_smul, Submodule.map_smul _ _ _ (neg_one_pow_ne_zero p), map_mul_eq,
    hodgeX, Submodule.map_neg, hodgeUSubmodule_eq_map hs hk]

/-- **[DLS12, p. 7]**: `r^{2p}V^s_k = (x*x)^p x* H^{s+1}_{k−1}` for `k ≥ 1`. -/
theorem radialFormPiece_hodgeV_eq {s k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    radialFormPiece (hodgeVSubmodule m s k) p =
      (hodgeDeRhamSubmodule m (s + 1) (k - 1)).map (hodgeOmega m (.xStar p)) := by
  rw [hodgeOmega_xStar_eq_smul, Submodule.map_smul _ _ _ (neg_one_pow_ne_zero p), map_mul_eq,
    hodgeXStar, Submodule.map_neg, hodgeVSubmodule_eq_map hk]

/-- **[DLS12, p. 7]**: `Z^s_k = (xx*)H^s_{k−2} ⊕ (x*x)H^s_{k−2}` for `k ≥ 2`, `m ≥ 1`. -/
theorem hodgeZSubmodule_eq_sup (hm : 0 < m) {s k : ℕ} (hk : 2 ≤ k) :
    hodgeZSubmodule m s k = (hodgeDeRhamSubmodule m s (k - 2)).map (hodgeX m * hodgeXStar m) ⊔
        (hodgeDeRhamSubmodule m s (k - 2)).map (hodgeXStar m * hodgeX m) ∧
      Disjoint ((hodgeDeRhamSubmodule m s (k - 2)).map (hodgeX m * hodgeXStar m))
        ((hodgeDeRhamSubmodule m s (k - 2)).map (hodgeXStar m * hodgeX m)) := by
  have hxx : ∀ P, (hodgeX m * hodgeXStar m) P = 𝔵⁺ (𝔵⁻ P) := fun P => by
    simp [hodgeX, hodgeXStar]
  have hxx' : ∀ P, (hodgeXStar m * hodgeX m) P = 𝔵⁻ (𝔵⁺ P) := fun P => by
    simp [hodgeX, hodgeXStar]
  refine ⟨le_antisymm ?_ (sup_le ?_ ?_), ?_⟩
  · rw [hodgeZSubmodule, ite_eq_left hk, hodgeWSubmodule_eq_map hk]
    refine sup_le ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      have : polynomialRadiusSqLinearMap a =
          -((hodgeX m * hodgeXStar m) a) + -((hodgeXStar m * hodgeX m) a) := by
        rw [hxx, hxx', ← neg_add, ← polynomialRadiusSq_eq_neg_outer_inner]; rfl
      rw [this]
      exact add_mem (Submodule.mem_sup_left (neg_mem ⟨a, ha, rfl⟩))
        (Submodule.mem_sup_right (neg_mem ⟨a, ha, rfl⟩))
    · rintro _ ⟨b, hb, rfl⟩
      have : hodgeWMap m s (k - 2) b =
          ((((k - 2 : ℕ) : ℝ) + m - s) • (hodgeX m * hodgeXStar m) b) +
            -((((k - 2 : ℕ) : ℝ) + s) • (hodgeXStar m * hodgeX m) b) := by
        rw [hodgeWMap_apply, hxx, hxx', sub_eq_add_neg]
      rw [this]
      exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ ⟨b, hb, rfl⟩))
        (Submodule.mem_sup_right (neg_mem (Submodule.smul_mem _ _ ⟨b, hb, rfl⟩)))
  · rintro _ ⟨h, hh, rfl⟩
    rw [hxx]
    have := positionOuterOn_positionInnerOn_mem_hodgeZ hm hh
    rwa [Nat.sub_add_cancel hk] at this
  · rintro _ ⟨h, hh, rfl⟩
    rw [hxx']
    have := positionInnerOn_positionOuterOn_mem_hodgeZ hm hh
    rwa [Nat.sub_add_cancel hk] at this
  · have := disjoint_hodgeOmega_xxStar_xStarX hm s (k - 2) 0
    simpa [hodgeOmega] using this

/-- **[DLS12, p. 7]**: `r^{2p}Z^s_k = (xx*)^{p+1}H^s_{k−2} ⊕ (x*x)^{p+1}H^s_{k−2}` for `k ≥ 2`,
`m ≥ 1`. -/
theorem radialFormPiece_hodgeZ_eq (hm : 0 < m) {s k : ℕ} (hk : 2 ≤ k) (p : ℕ) :
    radialFormPiece (hodgeZSubmodule m s k) p =
        (hodgeDeRhamSubmodule m s (k - 2)).map (hodgeOmega m (.xxStar p)) ⊔
          (hodgeDeRhamSubmodule m s (k - 2)).map (hodgeOmega m (.xStarX p)) ∧
      Disjoint ((hodgeDeRhamSubmodule m s (k - 2)).map (hodgeOmega m (.xxStar p)))
        ((hodgeDeRhamSubmodule m s (k - 2)).map (hodgeOmega m (.xStarX p))) := by
  refine ⟨?_, disjoint_hodgeOmega_xxStar_xStarX hm s (k - 2) p⟩
  rw [hodgeOmega_xxStar_eq_smul, hodgeOmega_xStarX_eq_smul,
    Submodule.map_smul _ _ _ (neg_one_pow_ne_zero p),
    Submodule.map_smul _ _ _ (neg_one_pow_ne_zero p),
    map_mul_eq _ (polynomialRadiusPowerLinearMap p) (hodgeX m * hodgeXStar m),
    map_mul_eq _ (polynomialRadiusPowerLinearMap p) (hodgeXStar m * hodgeX m),
    (hodgeZSubmodule_eq_sup hm hk).1]
  exact Submodule.map_sup _ _ _

/-! ### Theorem 1 -/

/-- **[DLS12, Theorem 1]**, spanning: the pieces `w H^s_k` span `P*`, `m ≥ 1`. -/
theorem iSup_hodgeOmegaPiece (hm : 0 < m) : ⨆ i, hodgeOmegaPiece m i = ⊤ := by
  rw [eq_top_iff, ← iSup_formPolynomials]
  refine iSup_le fun c P hP => ?_
  obtain ⟨h, hh, u, v, z, hu, hv, hz, rfl⟩ := exists_hodgeFischer hm hP
  have hle : ∀ i, hodgeOmegaPiece m i ≤ ⨆ i, hodgeOmegaPiece m i := le_iSup _
  refine add_mem (hle ((c.1, c.2), .one) ⟨h, hh, rfl⟩) (Submodule.sum_mem _ fun j _ => ?_)
  refine add_mem (add_mem ?_ ?_) ?_
  · have h' := hu j
    by_cases h1 : 1 ≤ c.1 ∧ 1 ≤ c.2 - 2 * j
    · rw [radialFormPiece_hodgeU_eq h1.1 h1.2] at h'
      exact hle ((c.1 - 1, c.2 - 2 * j - 1), .x j) h'
    · rw [hodgeUSubmodule, ite_eq_right h1] at h'
      simp only [radialFormPiece, Submodule.map_bot, Submodule.mem_bot] at h'
      rw [h']
      exact zero_mem _
  · have h' := hv j
    by_cases h1 : 1 ≤ c.2 - 2 * j
    · rw [radialFormPiece_hodgeV_eq h1] at h'
      exact hle ((c.1 + 1, c.2 - 2 * j - 1), .xStar j) h'
    · rw [hodgeVSubmodule, ite_eq_right h1] at h'
      simp only [radialFormPiece, Submodule.map_bot, Submodule.mem_bot] at h'
      rw [h']
      exact zero_mem _
  · have h' := hz j
    by_cases h1 : 2 ≤ c.2 - 2 * j
    · rw [(radialFormPiece_hodgeZ_eq hm h1 j).1] at h'
      exact (sup_le (hle ((c.1, c.2 - 2 * j - 2), .xxStar j))
        (hle ((c.1, c.2 - 2 * j - 2), .xStarX j))) h'
    · rw [hodgeZSubmodule, ite_eq_right h1] at h'
      simp only [radialFormPiece, Submodule.map_bot, Submodule.mem_bot] at h'
      rw [h']
      exact zero_mem _

/-- **[DLS12, Theorem 1]**: `P*_{(s,k)} = ⨁_{w ∈ Ω} w H^s_k`, the sum direct, `m ≥ 1`. -/
theorem iSupIndep_hodgeOmega_word (hm : 0 < m) (s k : ℕ) :
    iSupIndep fun w : HodgeWord => (hodgeDeRhamSubmodule m s k).map (hodgeOmega m w) :=
  (iSupIndep_hodgeOmegaPiece hm).comp (f := fun w => ((s, k), w)) fun _ _ h => (Prod.mk.inj h).2

/-- `P*_{(s,k)} = 0` outside the index set. -/
private theorem hodgeIsotypic_eq_bot_of_not_mem (hm : 0 < m) {s k : ℕ}
    (h : (s, k) ∉ hodgeIndexSet m) :
    hodgeIsotypic m s k = ⊥ := by
  rw [hodgeIsotypic, hodgeDeRhamSubmodule_eq_bot_of_not_mem hm h]
  simp

private theorem hodgeIsotypic_eq_iSup_piece (s k : ℕ) :
    hodgeIsotypic m s k = ⨆ (i) (_ : i.1 = (s, k)), hodgeOmegaPiece m i := by
  refine le_antisymm (iSup_le fun w => le_iSup₂_of_le ((s, k), w) rfl le_rfl)
    (iSup₂_le fun i hi => ?_)
  obtain ⟨⟨s', k'⟩, w⟩ := i
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
  exact le_iSup (fun w => (hodgeDeRhamSubmodule m s' k').map (hodgeOmega m w)) w

/-- **[DLS12, Theorem 1]**: the spaces `P*_{(s,k)}` are independent, `m ≥ 1`. -/
theorem iSupIndep_hodgeIsotypic (hm : 0 < m) :
    iSupIndep fun c : hodgeIndexSet m => hodgeIsotypic m c.1.1 c.1.2 := by
  have h := ClassicalAnalysis.iSupIndep.iSup_fiber_of_iSup_eq_top (iSupIndep_hodgeOmegaPiece hm)
    (iSup_hodgeOmegaPiece hm) Prod.fst
  refine (h.comp Subtype.val_injective).mono fun c => ?_
  rw [hodgeIsotypic_eq_iSup_piece]
  exact le_rfl

/-- **[DLS12, Theorem 1, (7)]**: `P* = P*_{(0,0)} ⊕ ⨁_{s=1}^{m−1} ⨁_k P*_{(s,k)} ⊕ P*_{(m,0)}`, the
spanning half, `m ≥ 1`. -/
theorem iSup_hodgeIsotypic (hm : 0 < m) :
    hodgeIsotypic m 0 0 ⊔ (⨆ s ∈ Icc 1 (m - 1), ⨆ k, hodgeIsotypic m s k) ⊔
      hodgeIsotypic m m 0 = ⊤ := by
  rw [eq_top_iff, ← iSup_hodgeOmegaPiece hm]
  refine iSup_le fun i => ?_
  obtain ⟨⟨s, k⟩, w⟩ := i
  have hw : hodgeOmegaPiece m ((s, k), w) ≤ hodgeIsotypic m s k :=
    le_iSup (fun w => (hodgeDeRhamSubmodule m s k).map (hodgeOmega m w)) w
  set L := hodgeIsotypic m 0 0 ⊔ (⨆ s ∈ Icc 1 (m - 1), ⨆ k, hodgeIsotypic m s k) ⊔
    hodgeIsotypic m m 0 with hL
  have hmid : ∀ s k, s ∈ Icc 1 (m - 1) → hodgeIsotypic m s k ≤ L := fun s k hs => by
    have h1 : hodgeIsotypic m s k ≤ ⨆ k, hodgeIsotypic m s k :=
      le_iSup (fun k => hodgeIsotypic m s k) k
    have h2 : (⨆ k, hodgeIsotypic m s k) ≤ ⨆ s ∈ Icc 1 (m - 1), ⨆ k, hodgeIsotypic m s k :=
      le_iSup₂_of_le (f := fun s (_ : s ∈ Icc 1 (m - 1)) => ⨆ k, hodgeIsotypic m s k) s hs le_rfl
    exact h1.trans (h2.trans (le_sup_right.trans le_sup_left))
  by_cases hI : (s, k) ∈ hodgeIndexSet m
  · rcases hI with h | h | ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hw.trans (le_sup_left.trans le_sup_left)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hw.trans le_sup_right
    · exact hw.trans (hmid s k (mem_Icc.2 ⟨h1, h2⟩))
  · rw [hodgeIsotypic_eq_bot_of_not_mem hm hI] at hw
    exact hw.trans bot_le

/-! ### Isotypic components -/

/-- **`V` is a copy of `H^s_k`**: an `O(m)`-invariant subspace with an `O(m)`-equivariant linear
isomorphism `H^s_k ≅ V`. -/
def IsHodgeDeRhamCopy (m s k : ℕ) (V : Submodule ℝ (CliffordPolynomial m)) : Prop :=
  (∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) ∧
    ∃ e : hodgeDeRhamSubmodule m s k ≃ₗ[ℝ] V,
      ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s k),
        (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
          CliffordPolynomial m) = formOrthogonalAction A (e P)

private theorem hodgeOmegaPiece_invariant (i : (ℕ × ℕ) × HodgeWord)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) : ∀ P ∈ hodgeOmegaPiece m i,
      formOrthogonalAction A P ∈ hodgeOmegaPiece m i := by
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨_, formOrthogonalAction_mem_hodgeDeRham A hh, hodgeOmega_formOrthogonalAction _ A h⟩

private theorem hodgeDeRham_irreducible (hm : 0 < m) (s k : ℕ) :
    ∀ U ≤ hodgeDeRhamSubmodule m s k, (∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ U,
      formOrthogonalAction A P ∈ U) → U = ⊥ ∨ U = hodgeDeRhamSubmodule m s k :=
  fun _ hU hinv => hodgeDeRham_eq_bot_or_eq_of_invariant' hm hU hinv

private theorem hodgeOmegaPiece_irreducible (hm : 0 < m) (i : (ℕ × ℕ) × HodgeWord) :
    ∀ U ≤ hodgeOmegaPiece m i, (∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ U,
      formOrthogonalAction A P ∈ U) → U = ⊥ ∨ U = hodgeOmegaPiece m i :=
  fun _ hU hinv => map_eq_bot_or_eq_of_invariant hm _
    (fun A P => hodgeOmega_formOrthogonalAction i.2 A P) hU hinv

/-- The restriction `H^s_k → w H^s_k` of a word, onto. -/
private def hodgeOmegaRestrict (i : (ℕ × ℕ) × HodgeWord) :
    hodgeDeRhamSubmodule m i.1.1 i.1.2 →ₗ[ℝ] hodgeOmegaPiece m i :=
  ((hodgeOmega m i.2).comp (hodgeDeRhamSubmodule m i.1.1 i.1.2).subtype).codRestrict _
    fun h => ⟨h, h.2, rfl⟩

private theorem hodgeOmegaRestrict_apply (i : (ℕ × ℕ) × HodgeWord)
    (h : hodgeDeRhamSubmodule m i.1.1 i.1.2) :
    ((hodgeOmegaRestrict i h : hodgeOmegaPiece m i) : CliffordPolynomial m) = hodgeOmega m i.2 h :=
  rfl

private theorem hodgeOmegaRestrict_bijective (hm : 0 < m) (i : (ℕ × ℕ) × HodgeWord)
    (hne : hodgeOmegaPiece m i ≠ ⊥) : Function.Bijective (hodgeOmegaRestrict (m := m) i) := by
  refine ClassicalAnalysis.bijective_of_equivariant_of_irreducible formOrthogonalAction
    (fun A P hP => formOrthogonalAction_mem_hodgeDeRham A hP)
    (hodgeDeRham_irreducible hm _ _) (hodgeOmegaPiece_irreducible hm i) _
    (fun A P => ?_) fun h0 => hne ?_
  · rw [hodgeOmegaRestrict_apply, hodgeOmegaRestrict_apply, hodgeOmega_formOrthogonalAction]
  · refine eq_bot_iff.2 ?_
    rintro _ ⟨h, hh, rfl⟩
    have := congrArg (fun f => ((f ⟨h, hh⟩ : hodgeOmegaPiece m i) : CliffordPolynomial m)) h0
    simp only [hodgeOmegaRestrict_apply, LinearMap.zero_apply, Submodule.coe_zero] at this
    rw [Submodule.mem_bot]
    exact this

/-- **[DLS12, Theorem 1]**: `P*_{(s,k)}` is the `O(m)`-isotypic component of `P*` of type `H^s_k`:
the sum of all invariant subspaces equivariantly isomorphic to `H^s_k`, `m ≥ 1`. -/
theorem hodgeIsotypic_eq_iSup (hm : 0 < m) (s k : ℕ) :
    hodgeIsotypic m s k = ⨆ (V : Submodule ℝ (CliffordPolynomial m))
      (_ : IsHodgeDeRhamCopy m s k V), V := by
  refine le_antisymm (iSup_le fun w => ?_) (iSup₂_le fun V ⟨hinv, e, he⟩ => ?_)
  · by_cases hne : hodgeOmegaPiece m ((s, k), w) = ⊥
    · exact (le_of_eq hne).trans bot_le
    refine le_iSup₂_of_le (f := fun V (_ : IsHodgeDeRhamCopy m s k V) => V)
      (hodgeOmegaPiece m ((s, k), w))
      ⟨hodgeOmegaPiece_invariant _, LinearEquiv.ofBijective _
        (hodgeOmegaRestrict_bijective hm ((s, k), w) hne), fun A P => ?_⟩ le_rfl
    simp only [LinearEquiv.ofBijective_apply]
    rw [hodgeOmegaRestrict_apply, hodgeOmegaRestrict_apply, hodgeOmega_formOrthogonalAction]
  rw [hodgeIsotypic_eq_iSup_piece]
  refine ClassicalAnalysis.le_iSup_of_equivariant_eq_zero formOrthogonalAction
    (iSupIndep_hodgeOmegaPiece hm) (iSup_hodgeOmegaPiece hm)
    (fun i A => hodgeOmegaPiece_invariant i A) hinv {i | i.1 = (s, k)} fun i hi f hf => ?_
  by_contra hf0
  -- `f ∘ e : H^s_k → w H^{s'}_{k'}` is a nonzero equivariant map, hence bijective
  set g : hodgeDeRhamSubmodule m s k →ₗ[ℝ] hodgeOmegaPiece m i := f ∘ₗ e.toLinearMap
  have hg : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s k),
      (g ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) = formOrthogonalAction A (g P) := fun A P => by
    have h1 : e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ =
        ⟨formOrthogonalAction A (e P), hinv A _ (e P).2⟩ := Subtype.ext (he A P)
    simp only [g, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h1]
    exact hf A (e P)
  have hg0 : g ≠ 0 := fun h0 => hf0 (by
    ext v
    have := congrArg (fun F => ((F (e.symm v) : hodgeOmegaPiece m i) : CliffordPolynomial m)) h0
    simpa [g] using this)
  have hgb := ClassicalAnalysis.bijective_of_equivariant_of_irreducible formOrthogonalAction
    (fun A P hP => formOrthogonalAction_mem_hodgeDeRham A hP)
    (hodgeDeRham_irreducible hm s k) (hodgeOmegaPiece_irreducible hm i) g hg hg0
  -- the pieces are nonzero
  have hH : hodgeDeRhamSubmodule m s k ≠ ⊥ := fun hb => hg0 (by
    ext ⟨P, hP⟩
    rw [hb, Submodule.mem_bot] at hP
    subst hP
    exact congrArg Subtype.val (map_zero g))
  have hN : hodgeOmegaPiece m i ≠ ⊥ := fun hb => hH (by
    refine eq_bot_iff.2 fun P hP => ?_
    have h0 : g ⟨P, hP⟩ = 0 := by
      apply Subtype.ext
      have h1 : ((g ⟨P, hP⟩ : hodgeOmegaPiece m i) : CliffordPolynomial m) ∈
          (⊥ : Submodule ℝ (CliffordPolynomial m)) := hb ▸ (g ⟨P, hP⟩).2
      exact (Submodule.mem_bot ℝ).1 h1
    have := hgb.1 (h0.trans (map_zero g).symm)
    exact (Submodule.mem_bot ℝ).2 (congrArg Subtype.val this))
  have hrb := hodgeOmegaRestrict_bijective hm i hN
  have hH' : hodgeDeRhamSubmodule m i.1.1 i.1.2 ≠ ⊥ := fun hb => hN (by
    rw [hodgeOmegaPiece, hb, Submodule.map_bot])
  -- the composite `H^s_k ≅ H^{s'}_{k'}` is equivariant
  set E := (LinearEquiv.ofBijective g hgb).trans (LinearEquiv.ofBijective _ hrb).symm
  have hr : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (Q : hodgeDeRhamSubmodule m i.1.1 i.1.2),
      ((hodgeOmegaRestrict i ⟨formOrthogonalAction A Q,
        formOrthogonalAction_mem_hodgeDeRham A Q.2⟩ : hodgeOmegaPiece m i) :
          CliffordPolynomial m) = formOrthogonalAction A (hodgeOmegaRestrict i Q) := fun A Q => by
    rw [hodgeOmegaRestrict_apply, hodgeOmegaRestrict_apply, hodgeOmega_formOrthogonalAction]
  have hE : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s k),
      (E ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) = formOrthogonalAction A (E P) := fun A P => by
    set Q := E P with hQ
    have hQ' : hodgeOmegaRestrict i Q = g P := by
      rw [hQ]
      simp [E]
    have key : hodgeOmegaRestrict i ⟨formOrthogonalAction A Q,
        formOrthogonalAction_mem_hodgeDeRham A Q.2⟩ =
        g ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ := by
      apply Subtype.ext
      rw [hr, hg, hQ']
    have : E ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ =
        ⟨formOrthogonalAction A Q, formOrthogonalAction_mem_hodgeDeRham A Q.2⟩ := by
      apply hrb.1
      rw [key]
      simp [E]
    rw [this]
  obtain ⟨h1, h2⟩ := hodgeDeRham_inequivalent' hm hH hH' E hE
  exact hi (Prod.ext h1.symm h2.symm)

/-! ### Proposition 1: the projections of `Ker^s_k Δ` -/

/-- **`π₄ = (c₂ xx* − c₁ x*x) dd* / (c₁ c₂ (c₁ + c₂ + 2))`** for `1 ≤ s ≤ m − 1`, `k ≥ 2`, else `0`,
with `c₁ = k − 2 + s`, `c₂ = k − 2 + m − s` [DLS12, Proposition 1]. -/
def hodgeProjW (m s k : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  if 1 ≤ s ∧ s + 1 ≤ m ∧ 2 ≤ k then
    (((k : ℝ) - 2 + s) * ((k : ℝ) - 2 + m - s) * (((k : ℝ) - 2 + s) + ((k : ℝ) - 2 + m - s) + 2))⁻¹ •
      ((((k : ℝ) - 2 + m - s) • (hodgeX m * hodgeXStar m) -
        ((k : ℝ) - 2 + s) • (hodgeXStar m * hodgeX m)) *
          (diracOuterOn (univ : Finset (Fin m)) * diracInnerOn univ))
  else 0

/-- **`π₂ = x d* π / (c₂ + 2)`**, `π = 1 − π₄`, for `1 ≤ s ≤ m`, `k ≥ 1`, else `0`
[DLS12, Proposition 1]. -/
def hodgeProjU (m s k : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  if 1 ≤ s ∧ 1 ≤ k then
    ((k : ℝ) - 2 + m - s + 2)⁻¹ •
      (hodgeX m * diracInnerOn (univ : Finset (Fin m)) * (1 - hodgeProjW m s k))
  else 0

/-- **`π₃ = x* d π / (c₁ + 2)`** for `0 ≤ s ≤ m − 1`, `k ≥ 1`, else `0` [DLS12, Proposition 1]. -/
def hodgeProjV (m s k : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  if s + 1 ≤ m ∧ 1 ≤ k then
    ((k : ℝ) - 2 + s + 2)⁻¹ •
      (hodgeXStar m * diracOuterOn (univ : Finset (Fin m)) * (1 - hodgeProjW m s k))
  else 0

/-- **`π₁ = 1 − π₂ − π₃ − π₄`** [DLS12, Proposition 1]. -/
def hodgeProjH (m s k : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  1 - hodgeProjU m s k - hodgeProjV m s k - hodgeProjW m s k

/-- **[DLS12, proof of Proposition 1]**: for `P = P₁ + xP₂ + x*P₃ + (c₂xx* − c₁x*x)P₄` in
`Ker^s_k Δ`, `dd*P = c₁c₂(c₁ + c₂ + 2)P₄ = −d*dP`. -/
theorem diracOuterOn_diracInnerOn_of_hodge_decomposition {s k : ℕ}
    {h u v b : CliffordPolynomial m} (hh : h ∈ hodgeDeRhamSubmodule m s k)
    (hu : u ∈ hodgeUSubmodule m s k) (hv : v ∈ hodgeVSubmodule m s k)
    (hb : b ∈ hodgeDeRhamSubmodule m s (k - 2)) (hk : 2 ≤ k) :
    𝔡⁺ (𝔡⁻ (h + u + v + hodgeWMap m s (k - 2) b)) =
        (((k : ℝ) - 2 + s) * ((k : ℝ) - 2 + m - s) *
          (((k : ℝ) - 2 + s) + ((k : ℝ) - 2 + m - s) + 2)) • b ∧
      -𝔡⁻ (𝔡⁺ (h + u + v + hodgeWMap m s (k - 2) b)) =
        (((k : ℝ) - 2 + s) * ((k : ℝ) - 2 + m - s) *
          (((k : ℝ) - 2 + s) + ((k : ℝ) - 2 + m - s) + 2)) • b := by
  obtain ⟨-, hd, hδ⟩ := mem_hodgeDeRham_iff_form.1 hh
  have hc : (((k - 2 : ℕ) : ℝ) + s) * (((k - 2 : ℕ) : ℝ) + m - s) * (2 * ((k - 2 : ℕ) : ℝ) + m + 2) =
      ((k : ℝ) - 2 + s) * ((k : ℝ) - 2 + m - s) *
        (((k : ℝ) - 2 + s) + ((k : ℝ) - 2 + m - s) + 2) := by
    rw [Nat.cast_sub hk]; push_cast; ring
  constructor
  · simp only [map_add, hδ, map_zero, zero_add, diracOuterOn_diracInnerOn_eq_zero_of_mem_hodgeU hu,
      diracInnerOn_eq_zero_of_mem_hodgeV hv, diracOuterOn_diracInnerOn_hodgeWMap hb, hc]
  · simp only [map_add, hd, zero_add, diracOuterOn_eq_zero_of_mem_hodgeU hu,
      diracInnerOn_diracOuterOn_eq_zero_of_mem_hodgeV hv, diracInnerOn_diracOuterOn_hodgeWMap hb, hc]
    module

/-- **[DLS12, Proposition 1]**: for `0 ≤ s ≤ m` and `P = h + u + v + w` in
`Ker^s_k Δ = H^s_k ⊕ U^s_k ⊕ V^s_k ⊕ W^s_k`, the operators `π₄`, `π₂`, `π₃`, `π₁` return `w`, `u`,
`v`, `h`: they are the projections onto the four pieces. -/
theorem hodgeProj_eq {s k : ℕ} (hs : s ≤ m) {h u v w : CliffordPolynomial m}
    (hh : h ∈ hodgeDeRhamSubmodule m s k) (hu : u ∈ hodgeUSubmodule m s k)
    (hv : v ∈ hodgeVSubmodule m s k) (hw : w ∈ hodgeWSubmodule m s k) :
    hodgeProjW m s k (h + u + v + w) = w ∧ hodgeProjU m s k (h + u + v + w) = u ∧
      hodgeProjV m s k (h + u + v + w) = v ∧ hodgeProjH m s k (h + u + v + w) = h := by
  obtain ⟨-, hd, hδ⟩ := mem_hodgeDeRham_iff_form.1 hh
  -- `π₄`
  have hW : hodgeProjW m s k (h + u + v + w) = w := by
    unfold hodgeProjW
    split_ifs with hc
    · obtain ⟨hs1, hsm, hk⟩ := hc
      rw [hodgeWSubmodule_eq_map hk] at hw
      obtain ⟨b, hb, rfl⟩ := hw
      have e := (diracOuterOn_diracInnerOn_of_hodge_decomposition hh hu hv hb hk).1
      set κ := ((k : ℝ) - 2 + s) * ((k : ℝ) - 2 + m - s) *
        (((k : ℝ) - 2 + s) + ((k : ℝ) - 2 + m - s) + 2)
      have hκ : κ ≠ 0 := by
        have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
        have h2 : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
        have h3 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> linarith
      simp only [LinearMap.smul_apply, mul_apply_eq_comp, e, LinearMap.sub_apply, map_smul,
        smul_smul, inv_mul_cancel₀ hκ, one_smul]
      rw [hodgeWMap_apply]
      simp only [hodgeX, hodgeXStar, LinearMap.neg_apply, map_neg, neg_neg, Nat.cast_sub hk]
      congr 2
    · rw [LinearMap.zero_apply]
      have : hodgeWSubmodule m s k = ⊥ := by
        by_cases hk : 2 ≤ k
        · exact hodgeWSubmodule_eq_bot (by omega)
        · exact hodgeWSubmodule_of_lt (by omega)
      rw [this, Submodule.mem_bot] at hw
      exact hw.symm
  have hπ : (1 - hodgeProjW m s k) (h + u + v + w) = h + u + v := by
    rw [LinearMap.sub_apply, one_apply_eq_self, hW, add_sub_cancel_right]
  have hU : hodgeProjU m s k (h + u + v + w) = u := by
    unfold hodgeProjU
    split_ifs with hc
    · rw [hodgeUSubmodule_eq_map hc.1 hc.2] at hu
      obtain ⟨g, hg, rfl⟩ := hu
      rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, hπ]
      simp only [map_add, hδ, diracInnerOn_eq_zero_of_mem_hodgeV hv, add_zero, zero_add,
        diracInnerOn_positionOuterOn_of_mem hg, hodgeX_apply, map_smul]
      have hne : ((k : ℝ) - 2 + m - s + 2) ≠ 0 := by
        have h1 : (s : ℝ) ≤ m := by exact_mod_cast hs
        have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hc.2
        linarith
      rw [Nat.cast_sub hc.1, Nat.cast_sub hc.2]
      match_scalars
      field_simp
      ring
    · rw [LinearMap.zero_apply]
      have : hodgeUSubmodule m s k = ⊥ := by rw [hodgeUSubmodule, ite_eq_right hc]
      rw [this, Submodule.mem_bot] at hu
      exact hu.symm
  have hV : hodgeProjV m s k (h + u + v + w) = v := by
    unfold hodgeProjV
    split_ifs with hc
    · rw [hodgeVSubmodule_eq_map hc.2] at hv
      obtain ⟨g, hg, rfl⟩ := hv
      rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, hπ]
      simp only [map_add, hd, diracOuterOn_eq_zero_of_mem_hodgeU hu, add_zero, zero_add,
        diracOuterOn_positionInnerOn_of_mem hg, hodgeXStar_apply, map_smul]
      have hne : ((k : ℝ) - 2 + s + 2) ≠ 0 := by
        have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hc.2
        have : (0 : ℝ) ≤ s := s.cast_nonneg
        linarith
      rw [Nat.cast_sub hc.2]
      push_cast
      match_scalars
      field_simp
      ring
    · rw [LinearMap.zero_apply]
      have : hodgeVSubmodule m s k = ⊥ := by
        by_cases hk : 1 ≤ k
        · have : s = m := by omega
          subst this
          exact hodgeVSubmodule_top_eq_bot
        · rw [hodgeVSubmodule, ite_eq_right hk]
      rw [this, Submodule.mem_bot] at hv
      exact hv.symm
  refine ⟨hW, hU, hV, ?_⟩
  rw [hodgeProjH, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self,
    hU, hV, hW]
  abel

/-! ### (6): the algebra generated by `x`, `x*` is spanned by `Ω` -/

private theorem hodgeX_mul_hodgeOmega (w : HodgeWord) :
    hodgeX m * hodgeOmega m w = 0 ∨ ∃ w', hodgeX m * hodgeOmega m w = hodgeOmega m w' := by
  cases w with
  | one => exact Or.inr ⟨.x 0, by simp [hodgeOmega]⟩
  | x p => exact Or.inl (by rw [hodgeOmega, ← mul_assoc, hodgeX_mul_self, zero_mul])
  | xStar p => exact Or.inr ⟨.xxStar p, by rw [hodgeOmega, hodgeOmega, ← mul_assoc, pow_succ']⟩
  | xxStar p => exact Or.inl (by rw [hodgeOmega, pow_succ', ← mul_assoc, ← mul_assoc,
      hodgeX_mul_self, zero_mul, zero_mul])
  | xStarX p => exact Or.inr ⟨.x (p + 1), rfl⟩

private theorem hodgeXStar_mul_hodgeOmega (w : HodgeWord) :
    hodgeXStar m * hodgeOmega m w = 0 ∨ ∃ w', hodgeXStar m * hodgeOmega m w = hodgeOmega m w' := by
  cases w with
  | one => exact Or.inr ⟨.xStar 0, by simp [hodgeOmega]⟩
  | x p => exact Or.inr ⟨.xStarX p, by rw [hodgeOmega, hodgeOmega, ← mul_assoc, pow_succ']⟩
  | xStar p => exact Or.inl (by rw [hodgeOmega, ← mul_assoc, hodgeXStar_mul_self, zero_mul])
  | xxStar p => exact Or.inr ⟨.xStar (p + 1), rfl⟩
  | xStarX p => exact Or.inl (by rw [hodgeOmega, pow_succ', ← mul_assoc, ← mul_assoc,
      hodgeXStar_mul_self, zero_mul, zero_mul])

/-- **[DLS12, (6)]**: since `x² = (x*)² = 0`, the algebra generated by `x` and `x*` is spanned by
the words `Ω = {1, x, x*, xx*, x*x, xx*x, x*xx*, …}`. -/
theorem adjoin_hodgeX_hodgeXStar :
    Subalgebra.toSubmodule (Algebra.adjoin ℝ {hodgeX m, hodgeXStar m}) =
      Submodule.span ℝ (Set.range (hodgeOmega m)) := by
  set S := Submodule.span ℝ (Set.range (hodgeOmega m))
  have hletter : ∀ a ∈ ({hodgeX m, hodgeXStar m} : Set (Module.End ℝ (CliffordPolynomial m))),
      ∀ b ∈ S, a * b ∈ S := by
    intro a ha b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨w, rfl⟩ := hb
      rcases ha with rfl | rfl
      · rcases hodgeX_mul_hodgeOmega (m := m) w with h | ⟨w', h⟩
        · rw [h]; exact zero_mem _
        · rw [h]; exact Submodule.subset_span ⟨w', rfl⟩
      · rcases hodgeXStar_mul_hodgeOmega (m := m) w with h | ⟨w', h⟩
        · rw [h]; exact zero_mem _
        · rw [h]; exact Submodule.subset_span ⟨w', rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hb
  have h1 : (1 : Module.End ℝ (CliffordPolynomial m)) ∈ S :=
    Submodule.subset_span ⟨.one, rfl⟩
  refine le_antisymm ?_ ?_
  · -- every element of the adjoin maps `S` into `S`; apply it to `1`
    intro a ha
    have : ∀ b ∈ S, a * b ∈ S := by
      refine Algebra.adjoin_induction (fun a ha b hb => hletter a ha b hb) (fun r b hb => ?_)
        (fun a a' _ _ ha ha' b hb => ?_) (fun a a' _ _ ha ha' b hb => ?_) ha
      · rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem _ r hb
      · rw [add_mul]; exact add_mem (ha b hb) (ha' b hb)
      · rw [mul_assoc]; exact ha _ (ha' b hb)
    simpa using this 1 h1
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl⟩
    have hx : hodgeX m ∈ Algebra.adjoin ℝ {hodgeX m, hodgeXStar m} :=
      Algebra.subset_adjoin (Set.mem_insert _ _)
    have hxs : hodgeXStar m ∈ Algebra.adjoin ℝ {hodgeX m, hodgeXStar m} :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    cases w with
    | one => exact Subalgebra.one_mem _
    | x p => exact Subalgebra.mul_mem _ hx (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ hxs hx) _)
    | xStar p => exact Subalgebra.mul_mem _ hxs (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ hx hxs) _)
    | xxStar p => exact Subalgebra.pow_mem _ (Subalgebra.mul_mem _ hx hxs) _
    | xStarX p => exact Subalgebra.pow_mem _ (Subalgebra.mul_mem _ hxs hx) _

end CliffordAnalysis
