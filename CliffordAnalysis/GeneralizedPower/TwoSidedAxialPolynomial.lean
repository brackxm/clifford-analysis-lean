/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedAxialBasic
public import CliffordAnalysis.Spherical.HodgeTwoSided

/-!
# Homogeneous two-sided monogenic polynomials: the polynomial algebra

[PSS17b, §2, pp. 5–10], for Clifford polynomials in `ℝ^m`, `m ≥ 1`; `x ·` is `polynomialPosition`,
`· x` is `polynomialRightPosition`, `|x|²` is `polynomialRadiusSq`, `[·]_ℓ` is `polyGradeProj`.

* `twoSidedFischerSum m k R S` — the sum (15); `eq_zero_of_twoSidedFischerSum_eq_zero` —
  **Lemma 1, p. 7**: for `R_n, S_n ∈ M_l(n) ∩ M_r(n)`, `S_k = 0`, if (15) vanishes then
  `R_n = S_n = 0` (`1 ≤ n ≤ k`), `[R₀]_ℓ = [S₀]_ℓ = 0` (`1 ≤ ℓ ≤ m − 1`), `[R₀]₀ = (−1)ᵏ[S₀]₀`,
  `[R₀]_m = (−1)^{m+k−1}[S₀]_m`;
* `exists_twoSided_add_position_add_rightPosition` — **Theorem 2, p. 8**, the second Fischer
  decomposition `P_k = M_k + x P_{k−1} + Q_{k−1} x` (the first, `P_k = H_k + |x|² P_{k−2}`, is
  `homogeneousCliffordSubmodule_eq_sup_harmonic_radiusSq`);
* `twoSidedLambda`, `twoSidedAxialSum` and `exists_eq_twoSidedAxialSum` — **Theorem 3, p. 8**, on
  `x₀ = 0`: a homogeneous `g` with `∂ₓ g = g ∂ₓ` is
  `S_k + ∑_{n odd} |x|ⁿ⁻¹(x S_{k−n} + S_{k−n} x) + ∑_{n ≥ 2 even} ∑_ℓ (λ_{n,ℓ}|x|ⁿ[S_{k−n}]_ℓ +
  |x|ⁿ⁻² x [S_{k−n}]_ℓ x)`, `S_n ∈ M_l(n) ∩ M_r(n)` (the CK form is in `GeneralizedPower/TwoSidedAxialCK.lean`);
* `polynomialDirac_twoSidedAxialEven`, `polynomialDirac_twoSidedAxialOdd` — the polynomials (17)
  satisfy `∂ₓ g = g ∂ₓ` (**Corollary 1, p. 10**); `twoSidedAxialPolynomials`,
  `twoSidedAxialSum_mem_span` — `twoSidedAxialSum` is a finite sum of them;
  `mem_hodgeDeRhamSubmodule_iff_monogenic_grade` — `H^ℓ_d` is the space of homogeneous monogenic
  `ℓ`-vector valued polynomials;
* `polynomialDirac_radiusPower_of_mem_hodgeDeRham`, `…_position_…`, `…_rightPosition_…`,
  `…_position_rightPosition_…` — **(11)–(14), p. 6**, `∂ₓ` on `|x|^{2p} P`, `|x|^{2p} x P`,
  `|x|^{2p} P x`, `|x|^{2p} x P x` for `P ∈ H^s_d`.

## The argument

Not the paper's induction. In the notation of `Spherical/HodgeDeRhamFischer.lean`
(`x ∧`, `x ·`, `d`, `d*`), `x P = x ∧ P + x · P`, `P x = (−1)ˢ(x ∧ P − x · P)` on `Cl^s`-valued `P`
and `|x|² = −(x ∧ x · + x · x ∧)`, so each term of (15) and of the decomposition of a homogeneous
polynomial is a sum of words `r^{2p} x ∧ h`, `r^{2p} x · h`, `r^{2p} x ∧ x · h`, `r^{2p} x · x ∧ h`
applied to `h ∈ H^s_d`, lying in the isotypic component `P*_{(s,d)}`; the components are
independent ([DLS12, Theorem 1]). On `Cl^t`-valued `P`, `∂P − P∂ = (1 − (−1)ᵗ) dP + (1 + (−1)ᵗ) d*P`,
and `d`, `d*` act on the words by explicit scalars (from `{x*, d} = E + Ê`, `{x, d*} = E − Ê + m`),
which also give the injectivity of the words on `H^s_d` except for `s ∈ {0, m}`, `d = 0` — the
source of the exceptional relations of Lemma 1 and of the `ℓ ∈ {0, m}` cases of Theorem 3.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔡⁺" => diracOuterOn (univ : Finset (Fin m))
local notation "𝔡⁻" => diracInnerOn (univ : Finset (Fin m))
local notation "𝔵⁺" => positionOuterOn (univ : Finset (Fin m))
local notation "𝔵⁻" => positionInnerOn (univ : Finset (Fin m))
local notation "𝔯" => polynomialRadiusPower

/-! ### Radial powers -/

private theorem iterate_radiusSq (n : ℕ) (P : CliffordPolynomial m) :
    polynomialRadiusSq^[n] P = 𝔯 n P := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, polynomialRadiusPower_succ]

private theorem radiusPower_add (p : ℕ) (P Q : CliffordPolynomial m) :
    𝔯 p (P + Q) = 𝔯 p P + 𝔯 p Q := by
  simpa only [polynomialRadiusPowerLinearMap_apply] using
    map_add (polynomialRadiusPowerLinearMap (n := m) p) P Q

private theorem radiusPower_smul (p : ℕ) (c : ℝ) (P : CliffordPolynomial m) :
    𝔯 p (c • P) = c • 𝔯 p P := by
  simpa only [polynomialRadiusPowerLinearMap_apply] using
    map_smul (polynomialRadiusPowerLinearMap (n := m) p) c P

private theorem radiusPower_neg (p : ℕ) (P : CliffordPolynomial m) :
    𝔯 p (-P) = -𝔯 p P := by
  simpa only [polynomialRadiusPowerLinearMap_apply] using
    map_neg (polynomialRadiusPowerLinearMap (n := m) p) P

private theorem radiusPower_sub (p : ℕ) (P Q : CliffordPolynomial m) :
    𝔯 p (P - Q) = 𝔯 p P - 𝔯 p Q := by
  simpa only [polynomialRadiusPowerLinearMap_apply] using
    map_sub (polynomialRadiusPowerLinearMap (n := m) p) P Q

private theorem radiusPower_sum (p : ℕ) {ι : Type*} (S : Finset ι) (f : ι → CliffordPolynomial m) :
    𝔯 p (∑ i ∈ S, f i) = ∑ i ∈ S, 𝔯 p (f i) := by
  simpa only [polynomialRadiusPowerLinearMap_apply] using
    map_sum (polynomialRadiusPowerLinearMap (n := m) p) f S

private theorem radiusPower_succ' (p : ℕ) (P : CliffordPolynomial m) :
    𝔯 (p + 1) P = 𝔯 p (polynomialRadiusSq P) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [polynomialRadiusPower_succ, ih, polynomialRadiusPower_succ]

private theorem positionOuterOn_radiusPower (p : ℕ) (P : CliffordPolynomial m) :
    𝔵⁺ (𝔯 p P) = 𝔯 p (𝔵⁺ P) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [polynomialRadiusPower_succ, polynomialRadiusPower_succ, positionOuterOn_polynomialRadiusSq,
      ih]

private theorem positionInnerOn_radiusPower (p : ℕ) (P : CliffordPolynomial m) :
    𝔵⁻ (𝔯 p P) = 𝔯 p (𝔵⁻ P) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [polynomialRadiusPower_succ, polynomialRadiusPower_succ, positionInnerOn_polynomialRadiusSq,
      ih]

/-- `p r^{2(p−1)} r² P = p r^{2p} P`. -/
private theorem smul_radiusPower_pred (p : ℕ) (c : ℝ) (P : CliffordPolynomial m) :
    ((p : ℝ) * c) • 𝔯 (p - 1) (polynomialRadiusSq P) = ((p : ℝ) * c) • 𝔯 p P := by
  rcases p with _ | p
  · simp
  · rw [Nat.add_sub_cancel, radiusPower_succ']

/-- `d(r^{2p}Q) = r^{2p}dQ + 2p r^{2(p−1)} x ∧ Q` on forms. -/
private theorem diracOuterOn_radiusPower (p : ℕ) {t e : ℕ} {Q : CliffordPolynomial m}
    (hQ : Q ∈ formPolynomials m t e) :
    𝔡⁺ (𝔯 p Q) = 𝔯 p (𝔡⁺ Q) + (2 * (p : ℝ)) • 𝔯 (p - 1) (𝔵⁺ Q) := by
  rcases p with _ | p
  · simp
  · rw [diracOuterOn_polynomialRadiusPower p hQ, Nat.add_sub_cancel]
    push_cast
    rfl

/-- `d*(r^{2p}Q) = r^{2p}d*Q + 2p r^{2(p−1)} x · Q` on forms. -/
private theorem diracInnerOn_radiusPower (p : ℕ) {t e : ℕ} {Q : CliffordPolynomial m}
    (hQ : Q ∈ formPolynomials m t e) :
    𝔡⁻ (𝔯 p Q) = 𝔯 p (𝔡⁻ Q) + (2 * (p : ℝ)) • 𝔯 (p - 1) (𝔵⁻ Q) := by
  rcases p with _ | p
  · simp
  · rw [diracInnerOn_polynomialRadiusPower p hQ, Nat.add_sub_cancel]
    push_cast
    rfl

/-! ### `d`, `d*` against `x ∧`, `x ·` -/

private theorem outer_inner_eq (P : CliffordPolynomial m) :
    𝔵⁺ (𝔵⁻ P) = -polynomialRadiusSq P - 𝔵⁻ (𝔵⁺ P) := by
  rw [polynomialRadiusSq_eq_neg_outer_inner]
  abel

private theorem inner_outer_eq (P : CliffordPolynomial m) :
    𝔵⁻ (𝔵⁺ P) = -polynomialRadiusSq P - 𝔵⁺ (𝔵⁻ P) := by
  rw [polynomialRadiusSq_eq_neg_outer_inner]
  abel

/-! ### The action of `d`, `d*` on `r^{2p} w h`, `h ∈ H^s_d` -/

section Words

variable {s d : ℕ} {h : CliffordPolynomial m}

private theorem form_of (hh : h ∈ hodgeDeRhamSubmodule m s d) : h ∈ formPolynomials m s d :=
  (mem_hodgeDeRham_iff_form.1 hh).1

private theorem dOuter_h (hh : h ∈ hodgeDeRhamSubmodule m s d) : 𝔡⁺ h = 0 :=
  (mem_hodgeDeRham_iff_form.1 hh).2.1

private theorem dInner_h (hh : h ∈ hodgeDeRhamSubmodule m s d) : 𝔡⁻ h = 0 :=
  (mem_hodgeDeRham_iff_form.1 hh).2.2

/-- `d(x · h) = −(d + s) h`. -/
private theorem dOuter_inner (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁺ (𝔵⁻ h) = -(((d : ℝ) + s) • h) := by
  have e := LinearMap.congr_fun (hodgeXStar_anticomm_diracOuterOn (m := m)) h
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hodgeXStar_apply, dOuter_h hh, map_zero,
    zero_add, map_neg, eulerOn_univ_of_mem_form (form_of hh),
    skewEuler_of_mem_form (form_of hh)] at e
  linear_combination (norm := module) -e

/-- `d*(x ∧ h) = −(d − s + m) h`. -/
private theorem dInner_outer (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁻ (𝔵⁺ h) = -(((d : ℝ) - s + m) • h) := by
  have e := LinearMap.congr_fun (hodgeX_anticomm_diracInnerOn (m := m)) h
  simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, hodgeX_apply,
    dInner_h hh, map_zero, zero_add, map_neg, eulerOn_univ_of_mem_form (form_of hh),
    skewEuler_of_mem_form (form_of hh), LinearMap.smul_apply, one_apply_eq_self] at e
  linear_combination (norm := module) -e

private theorem dOuter_outer (hh : h ∈ hodgeDeRhamSubmodule m s d) : 𝔡⁺ (𝔵⁺ h) = 0 := by
  rw [diracOuterOn_positionOuterOn, dOuter_h hh, map_zero, neg_zero]

private theorem dInner_inner (hh : h ∈ hodgeDeRhamSubmodule m s d) : 𝔡⁻ (𝔵⁻ h) = 0 := by
  rw [diracInnerOn_positionInnerOn, dInner_h hh, map_zero, neg_zero]

/-- `d(x ∧ x · h) = (d + s) x ∧ h`. -/
private theorem dOuter_outer_inner (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁺ (𝔵⁺ (𝔵⁻ h)) = ((d : ℝ) + s) • 𝔵⁺ h := by
  rw [diracOuterOn_positionOuterOn, dOuter_inner hh, map_neg, map_smul, neg_neg]

/-- `d*(x · x ∧ h) = (d − s + m) x · h`. -/
private theorem dInner_inner_outer (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁻ (𝔵⁻ (𝔵⁺ h)) = ((d : ℝ) - s + m) • 𝔵⁻ h := by
  rw [diracInnerOn_positionInnerOn, dInner_outer hh, map_neg, map_smul, neg_neg]

private theorem dOuter_radiusSq (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁺ (polynomialRadiusSq h) = (2 : ℝ) • 𝔵⁺ h := by
  have := diracOuterOn_radiusPower 1 (form_of hh)
  rw [dOuter_h hh, polynomialRadiusPower_zero_value, zero_add] at this
  simpa using this

private theorem dInner_radiusSq (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁻ (polynomialRadiusSq h) = (2 : ℝ) • 𝔵⁻ h := by
  have := diracInnerOn_radiusPower 1 (form_of hh)
  rw [dInner_h hh, polynomialRadiusPower_zero_value, zero_add] at this
  simpa using this

/-- `d(x · x ∧ h) = −(d + s + 2) x ∧ h`. -/
private theorem dOuter_inner_outer (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁺ (𝔵⁻ (𝔵⁺ h)) = -(((d : ℝ) + s + 2) • 𝔵⁺ h) := by
  rw [inner_outer_eq, map_sub, map_neg, dOuter_radiusSq hh, dOuter_outer_inner hh]
  module

/-- `d*(x ∧ x · h) = −(d − s + m + 2) x · h`. -/
private theorem dInner_outer_inner (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁻ (𝔵⁺ (𝔵⁻ h)) = -(((d : ℝ) - s + m + 2) • 𝔵⁻ h) := by
  rw [outer_inner_eq, map_sub, map_neg, dInner_radiusSq hh, dInner_inner_outer hh]
  module

private theorem outer_mem (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔵⁺ h ∈ formPolynomials m (s + 1) (d + 1) := positionOuterOn_mem_form (form_of hh)

private theorem inner_mem (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔵⁻ h ∈ formPolynomials m (s - 1) (d + 1) := positionInnerOn_mem_form (form_of hh)

private theorem outer_inner_mem (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔵⁺ (𝔵⁻ h) ∈ formPolynomials m (s - 1 + 1) (d + 1 + 1) :=
  positionOuterOn_mem_form (inner_mem hh)

private theorem inner_outer_mem (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔵⁻ (𝔵⁺ h) ∈ formPolynomials m (s + 1 - 1) (d + 1 + 1) :=
  positionInnerOn_mem_form (outer_mem hh)

/-- `d(r^{2p} x ∧ h) = 0`. -/
private theorem dOuter_rOuter (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁺ (𝔯 p (𝔵⁺ h)) = 0 := by
  rw [diracOuterOn_radiusPower p (outer_mem hh), dOuter_outer hh,
    positionOuterOn_positionOuterOn_apply, polynomialRadiusPower_zero_value,
    polynomialRadiusPower_zero_value, smul_zero, add_zero]

/-- `d*(r^{2p} x · h) = 0`. -/
private theorem dInner_rInner (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁻ (𝔯 p (𝔵⁻ h)) = 0 := by
  rw [diracInnerOn_radiusPower p (inner_mem hh), dInner_inner hh,
    positionInnerOn_positionInnerOn_apply, polynomialRadiusPower_zero_value,
    polynomialRadiusPower_zero_value, smul_zero, add_zero]

/-- `d(r^{2p} x · h) = −(d + s) r^{2p} h + 2p r^{2(p−1)} x ∧ x · h`. -/
private theorem dOuter_rInner (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁺ (𝔯 p (𝔵⁻ h)) =
      -(((d : ℝ) + s) • 𝔯 p h) + (2 * (p : ℝ)) • 𝔯 (p - 1) (𝔵⁺ (𝔵⁻ h)) := by
  rw [diracOuterOn_radiusPower p (inner_mem hh), dOuter_inner hh, radiusPower_neg,
    radiusPower_smul]

/-- `d*(r^{2p} x ∧ h) = −(d − s + m) r^{2p} h + 2p r^{2(p−1)} x · x ∧ h`. -/
private theorem dInner_rOuter (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁻ (𝔯 p (𝔵⁺ h)) =
      -(((d : ℝ) - s + m) • 𝔯 p h) + (2 * (p : ℝ)) • 𝔯 (p - 1) (𝔵⁻ (𝔵⁺ h)) := by
  rw [diracInnerOn_radiusPower p (outer_mem hh), dInner_outer hh, radiusPower_neg,
    radiusPower_smul]

/-- `d(r^{2p} x ∧ x · h) = (d + s) r^{2p} x ∧ h`. -/
private theorem dOuter_rOuterInner (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁺ (𝔯 p (𝔵⁺ (𝔵⁻ h))) = ((d : ℝ) + s) • 𝔯 p (𝔵⁺ h) := by
  rw [diracOuterOn_radiusPower p (outer_inner_mem hh), dOuter_outer_inner hh,
    positionOuterOn_positionOuterOn_apply, polynomialRadiusPower_zero_value, smul_zero, add_zero,
    radiusPower_smul]

/-- `d*(r^{2p} x · x ∧ h) = (d − s + m) r^{2p} x · h`. -/
private theorem dInner_rInnerOuter (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁻ (𝔯 p (𝔵⁻ (𝔵⁺ h))) = ((d : ℝ) - s + m) • 𝔯 p (𝔵⁻ h) := by
  rw [diracInnerOn_radiusPower p (inner_outer_mem hh), dInner_inner_outer hh,
    positionInnerOn_positionInnerOn_apply, polynomialRadiusPower_zero_value, smul_zero, add_zero,
    radiusPower_smul]

/-- `d(r^{2p} x · x ∧ h) = −(d + s + 2 + 2p) r^{2p} x ∧ h`. -/
private theorem dOuter_rInnerOuter (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁺ (𝔯 p (𝔵⁻ (𝔵⁺ h))) = -(((d : ℝ) + s + 2 + 2 * p) • 𝔯 p (𝔵⁺ h)) := by
  have e : 𝔵⁺ (𝔵⁻ (𝔵⁺ h)) = -polynomialRadiusSq (𝔵⁺ h) := by
    rw [outer_inner_eq, positionOuterOn_positionOuterOn_apply, map_zero, sub_zero]
  rw [diracOuterOn_radiusPower p (inner_outer_mem hh), dOuter_inner_outer hh, e]
  simp only [radiusPower_neg, smul_neg, radiusPower_smul]
  rw [show (2 * (p : ℝ)) = (p : ℝ) * 2 from mul_comm _ _, smul_radiusPower_pred]
  module

/-- `d*(r^{2p} x ∧ x · h) = −(d − s + m + 2 + 2p) r^{2p} x · h`. -/
private theorem dInner_rOuterInner (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔡⁻ (𝔯 p (𝔵⁺ (𝔵⁻ h))) = -(((d : ℝ) - s + m + 2 + 2 * p) • 𝔯 p (𝔵⁻ h)) := by
  have e : 𝔵⁻ (𝔵⁺ (𝔵⁻ h)) = -polynomialRadiusSq (𝔵⁻ h) := by
    rw [inner_outer_eq, positionInnerOn_positionInnerOn_apply, map_zero, sub_zero]
  rw [diracInnerOn_radiusPower p (outer_inner_mem hh), dInner_outer_inner hh, e]
  simp only [radiusPower_neg, smul_neg, radiusPower_smul]
  rw [show (2 * (p : ℝ)) = (p : ℝ) * 2 from mul_comm _ _, smul_radiusPower_pred]
  module

end Words

/-! ### Injectivity of the words on `H^s_d` -/

section Injective

variable {s d : ℕ} {h : CliffordPolynomial m}

private theorem eq_zero_of_outer (hsm : s ≤ m) (hh : h ∈ hodgeDeRhamSubmodule m s d)
    (h0 : 𝔵⁺ h = 0) (hne : ¬(s = m ∧ d = 0)) : h = 0 := by
  have e := dInner_outer hh
  rw [h0, map_zero, eq_comm, neg_eq_zero] at e
  refine (smul_eq_zero.1 e).resolve_left ?_
  have : (s : ℝ) ≤ m := by exact_mod_cast hsm
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have hs : s < m := lt_of_le_of_ne hsm fun h' => hne ⟨h', hd⟩
    have : (s : ℝ) < m := by exact_mod_cast hs
    subst hd
    simp only [Nat.cast_zero, zero_sub]
    linarith
  · have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith

private theorem eq_zero_of_inner (hh : h ∈ hodgeDeRhamSubmodule m s d)
    (h0 : 𝔵⁻ h = 0) (hne : ¬(s = 0 ∧ d = 0)) : h = 0 := by
  have e := dOuter_inner hh
  rw [h0, map_zero, eq_comm, neg_eq_zero] at e
  refine (smul_eq_zero.1 e).resolve_left ?_
  have hpos : 0 < d + s := by omega
  have : (0 : ℝ) < d + s := by exact_mod_cast hpos
  linarith

private theorem eq_zero_of_outer_inner (hsm : s ≤ m) (hh : h ∈ hodgeDeRhamSubmodule m s d)
    (h0 : 𝔵⁺ (𝔵⁻ h) = 0) (hne : ¬(s = 0 ∧ d = 0)) : h = 0 := by
  have e := dInner_outer_inner hh
  rw [h0, map_zero, eq_comm, neg_eq_zero] at e
  refine eq_zero_of_inner hh ((smul_eq_zero.1 e).resolve_left ?_) hne
  have : (s : ℝ) ≤ m := by exact_mod_cast hsm
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

private theorem eq_zero_of_inner_outer (hsm : s ≤ m) (hh : h ∈ hodgeDeRhamSubmodule m s d)
    (h0 : 𝔵⁻ (𝔵⁺ h) = 0) (hne : ¬(s = m ∧ d = 0)) : h = 0 := by
  have e := dOuter_inner_outer hh
  rw [h0, map_zero, eq_comm, neg_eq_zero] at e
  refine eq_zero_of_outer hsm hh ((smul_eq_zero.1 e).resolve_left ?_) hne
  have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

private theorem inner_eq_zero_of_grade_zero (hh : h ∈ hodgeDeRhamSubmodule m 0 d) : 𝔵⁻ h = 0 :=
  positionInnerOn_of_mem_grade_zero (form_of hh).1

private theorem outer_eq_zero_of_grade_top (hh : h ∈ hodgeDeRhamSubmodule m m d) : 𝔵⁺ h = 0 :=
  positionOuterOn_of_mem_grade_top (form_of hh).1

end Injective

/-! ### The isotypic components `P*_{(s,d)}` -/

section Isotypic

variable {s d : ℕ} {h : CliffordPolynomial m}

private theorem neg_one_pow_smul_smul (p : ℕ) (X : CliffordPolynomial m) :
    (-1 : ℝ) ^ p • (-1 : ℝ) ^ p • X = X := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

private theorem word_mem_iso (w : HodgeWord) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    hodgeOmega m w h ∈ hodgeIsotypic m s d :=
  Submodule.mem_iSup_of_mem w ⟨h, hh, rfl⟩

private theorem mem_iso (hh : h ∈ hodgeDeRhamSubmodule m s d) : h ∈ hodgeIsotypic m s d :=
  word_mem_iso .one hh

private theorem rOuter_mem_iso (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔯 p (𝔵⁺ h) ∈ hodgeIsotypic m s d := by
  have e : 𝔯 p (𝔵⁺ h) = -((-1 : ℝ) ^ p • hodgeOmega m (.x p) h) := by
    rw [hodgeOmega_x_apply, polynomialRadiusPowerLinearMap_apply, radiusPower_neg]
    simp only [smul_neg, neg_one_pow_smul_smul, neg_neg]
  rw [e]
  exact neg_mem (Submodule.smul_mem _ _ (word_mem_iso _ hh))

private theorem rInner_mem_iso (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔯 p (𝔵⁻ h) ∈ hodgeIsotypic m s d := by
  have e : 𝔯 p (𝔵⁻ h) = -((-1 : ℝ) ^ p • hodgeOmega m (.xStar p) h) := by
    rw [hodgeOmega_xStar_apply, polynomialRadiusPowerLinearMap_apply, radiusPower_neg]
    simp only [smul_neg, neg_one_pow_smul_smul, neg_neg]
  rw [e]
  exact neg_mem (Submodule.smul_mem _ _ (word_mem_iso _ hh))

private theorem rOuterInner_eq (p : ℕ) (h : CliffordPolynomial m) :
    𝔯 p (𝔵⁺ (𝔵⁻ h)) = (-1 : ℝ) ^ p • hodgeOmega m (.xxStar p) h := by
  rw [hodgeOmega_xxStar_apply, polynomialRadiusPowerLinearMap_apply, neg_one_pow_smul_smul]

private theorem rInnerOuter_eq (p : ℕ) (h : CliffordPolynomial m) :
    𝔯 p (𝔵⁻ (𝔵⁺ h)) = (-1 : ℝ) ^ p • hodgeOmega m (.xStarX p) h := by
  rw [hodgeOmega_xStarX_apply, polynomialRadiusPowerLinearMap_apply, neg_one_pow_smul_smul]

private theorem rOuterInner_mem_iso (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔯 p (𝔵⁺ (𝔵⁻ h)) ∈ hodgeIsotypic m s d := by
  rw [rOuterInner_eq]
  exact Submodule.smul_mem _ _ (word_mem_iso _ hh)

private theorem rInnerOuter_mem_iso (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔯 p (𝔵⁻ (𝔵⁺ h)) ∈ hodgeIsotypic m s d := by
  rw [rInnerOuter_eq]
  exact Submodule.smul_mem _ _ (word_mem_iso _ hh)

private theorem radiusPower_succ_eq (p : ℕ) (h : CliffordPolynomial m) :
    𝔯 (p + 1) h = -(𝔯 p (𝔵⁺ (𝔵⁻ h)) + 𝔯 p (𝔵⁻ (𝔵⁺ h))) := by
  rw [radiusPower_succ', polynomialRadiusSq_eq_neg_outer_inner, radiusPower_neg, radiusPower_add]

private theorem r_mem_iso (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    𝔯 p h ∈ hodgeIsotypic m s d := by
  rcases p with _ | p
  · exact mem_iso hh
  · rw [radiusPower_succ_eq]
    exact neg_mem (add_mem (rOuterInner_mem_iso p hh) (rInnerOuter_mem_iso p hh))

/-- The `P*_{(s,d)}`, over all `(s, d)`, are independent. -/
private theorem iSupIndep_iso (hm : 0 < m) :
    iSupIndep fun c : ℕ × ℕ => hodgeIsotypic m c.1 c.2 := by
  refine (ClassicalAnalysis.iSupIndep.iSup_fiber_of_iSup_eq_top (iSupIndep_hodgeOmegaPiece hm)
    (iSup_hodgeOmegaPiece hm) Prod.fst).mono fun c => ?_
  exact iSup_le fun w => le_iSup₂_of_le (c, w) rfl le_rfl

/-- A finite sum of elements of distinct `P*_{(s,d)}` vanishes only termwise. -/
private theorem eq_zero_of_sum_mem_iso (hm : 0 < m) {κ : Type*} {D : Finset κ}
    {g : κ → ℕ × ℕ} (hg : Set.InjOn g D) {y : κ → CliffordPolynomial m}
    (hy : ∀ c ∈ D, y c ∈ hodgeIsotypic m (g c).1 (g c).2) (h0 : ∑ c ∈ D, y c = 0) :
    ∀ c ∈ D, y c = 0 := by
  classical
  have hI := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 (iSupIndep_iso (m := m) hm)
  have key := hI (D.image g) (fun i => ∑ c ∈ D with g c = i, y c)
    (fun i _ => Submodule.sum_mem _ fun c hc => by
      obtain ⟨hcD, rfl⟩ := Finset.mem_filter.1 hc
      exact hy c hcD)
    (by rw [Finset.sum_fiberwise_of_maps_to (fun c hc => Finset.mem_image_of_mem g hc)]; exact h0)
  intro c hc
  have := key (g c) (Finset.mem_image_of_mem g hc)
  have hfilt : D.filter (fun c' => g c' = g c) = {c} := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact hg h1 hc h2
    · rintro rfl
      exact ⟨hc, rfl⟩
  rwa [hfilt, Finset.sum_singleton] at this

/-- `r^{2q}(xx* h₁) + r^{2q}(x*x h₂) = 0` forces both words to vanish. -/
private theorem eq_zero_of_rOuterInner_add (hm : 0 < m) {h₁ h₂ : CliffordPolynomial m}
    (hh₁ : h₁ ∈ hodgeDeRhamSubmodule m s d) (hh₂ : h₂ ∈ hodgeDeRhamSubmodule m s d) (q : ℕ)
    (h0 : 𝔯 q (𝔵⁺ (𝔵⁻ h₁)) + 𝔯 q (𝔵⁻ (𝔵⁺ h₂)) = 0) :
    𝔵⁺ (𝔵⁻ h₁) = 0 ∧ 𝔵⁻ (𝔵⁺ h₂) = 0 := by
  have hd := Submodule.disjoint_def.1 (disjoint_hodgeOmega_xxStar_xStarX hm s d q)
  have h1 : hodgeOmega m (.xxStar q) h₁ = -hodgeOmega m (.xStarX q) h₂ := by
    rw [rOuterInner_eq, rInnerOuter_eq, ← smul_add] at h0
    have := (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))
    exact eq_neg_of_add_eq_zero_left this
  have z1 : hodgeOmega m (.xxStar q) h₁ = 0 :=
    hd _ ⟨h₁, hh₁, rfl⟩ (h1 ▸ neg_mem ⟨h₂, hh₂, rfl⟩)
  have z2 : hodgeOmega m (.xStarX q) h₂ = 0 := by
    rw [z1, eq_comm, neg_eq_zero] at h1
    exact h1
  have inj := polynomialRadiusPower_injective hm q
  refine ⟨inj ?_, inj ?_⟩
  · rw [rOuterInner_eq, z1, smul_zero, polynomialRadiusPower_zero_value]
  · rw [rInnerOuter_eq, z2, smul_zero, polynomialRadiusPower_zero_value]

end Isotypic

/-! ### Grade parts, `x ·` and `· x` -/

section Grade

private theorem polyGradeProj_mem_hodgeDeRham_of_twoSided {j s : ℕ} {R : CliffordPolynomial m}
    (hR : R ∈ homogeneousTwoSidedMonogenicSubmodule m j) :
    polyGradeProj m s R ∈ hodgeDeRhamSubmodule m s j := by
  obtain ⟨hk, hts⟩ := (mem_homogeneousTwoSidedMonogenicSubmodule R).1 hR
  obtain ⟨hd, hδ⟩ := (diracOuterOn_eq_zero_and_iff R).2 hts
  refine mem_hodgeDeRham_iff_form.2 ⟨⟨polyGradeProj_mem s R, polyGradeProj_mem_homogeneous s hk⟩,
    by rw [← polyGradeProj_diracOuterOn, hd, map_zero], ?_⟩
  rcases s with _ | s
  · exact diracInnerOn_of_mem_grade_zero _ (polyGradeProj_mem 0 R)
  · rw [← polyGradeProj_diracInnerOn, hδ, map_zero]

private theorem mem_twoSided_of_mem_hodgeDeRham {s j : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ hodgeDeRhamSubmodule m s j) : P ∈ homogeneousTwoSidedMonogenicSubmodule m j := by
  obtain ⟨hf, hd, hδ⟩ := mem_hodgeDeRham_iff_form.1 hP
  exact (mem_homogeneousTwoSidedMonogenicSubmodule P).2
    ⟨hf.2, (diracOuterOn_eq_zero_and_iff P).1 ⟨hd, hδ⟩⟩

private theorem position_eq (P : CliffordPolynomial m) :
    polynomialPosition P = 𝔵⁺ P + 𝔵⁻ P :=
  (positionOuterOn_add_positionInnerOn P).symm

private theorem rightPosition_of_mem_grade {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) :
    polynomialRightPosition P = (-1 : ℝ) ^ s • (𝔵⁺ P - 𝔵⁻ P) := by
  rw [polynomialRightPosition_eq, polyInvolute_of_mem_grade hP, map_smul, map_smul, smul_sub]

private theorem position_zero : polynomialPosition (0 : CliffordPolynomial m) = 0 := by
  rw [position_eq, map_zero, map_zero, add_zero]

private theorem rightPosition_zero : polynomialRightPosition (0 : CliffordPolynomial m) = 0 := by
  rw [polynomialRightPosition_eq, map_zero, map_zero, map_zero, sub_zero]

private theorem polyInvolute_eq_sum (P : CliffordPolynomial m) :
    polyInvolute m P = ∑ s ∈ range (m + 1), (-1 : ℝ) ^ s • polyGradeProj m s P := by
  conv_lhs => rw [← sum_polyGradeProj P]
  rw [map_sum]
  exact sum_congr rfl fun s _ => polyInvolute_of_mem_grade (polyGradeProj_mem s P)

/-- `x R + S x = ∑ₛ (x ∧ ([R]ₛ + (−1)ˢ[S]ₛ) + x · ([R]ₛ − (−1)ˢ[S]ₛ))`. -/
private theorem position_add_rightPosition_eq (R S : CliffordPolynomial m) :
    polynomialPosition R + polynomialRightPosition S =
      ∑ s ∈ range (m + 1), (𝔵⁺ (polyGradeProj m s R + (-1 : ℝ) ^ s • polyGradeProj m s S) +
        𝔵⁻ (polyGradeProj m s R - (-1 : ℝ) ^ s • polyGradeProj m s S)) := by
  rw [position_eq, polynomialRightPosition_eq, polyInvolute_eq_sum]
  conv_lhs => rw [← sum_polyGradeProj R]
  simp only [map_sum, map_add, map_sub, map_smul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  module

/-- `|x|² R + x S x = −∑ₛ (x ∧ x · ([R]ₛ + (−1)ˢ[S]ₛ) + x · x ∧ ([R]ₛ − (−1)ˢ[S]ₛ))`. -/
private theorem radiusSq_add_position_rightPosition_eq (R S : CliffordPolynomial m) :
    polynomialRadiusSq R + polynomialPosition (polynomialRightPosition S) =
      -∑ s ∈ range (m + 1), (𝔵⁺ (𝔵⁻ (polyGradeProj m s R + (-1 : ℝ) ^ s • polyGradeProj m s S)) +
        𝔵⁻ (𝔵⁺ (polyGradeProj m s R - (-1 : ℝ) ^ s • polyGradeProj m s S))) := by
  have h1 : polynomialRadiusSq R = ∑ s ∈ range (m + 1), polynomialRadiusSq (polyGradeProj m s R) := by
    conv_lhs => rw [← sum_polyGradeProj R]
    exact map_sum (polynomialRadiusSqLinearMap (n := m)) _ _
  have h2 : polynomialPosition (polynomialRightPosition S) =
      ∑ s ∈ range (m + 1), polynomialPosition (polynomialRightPosition (polyGradeProj m s S)) := by
    conv_lhs => rw [← sum_polyGradeProj S]
    exact map_sum ((polynomialPositionLinearMap (n := m)).comp polynomialRightPositionLinearMap) _ _
  rw [h1, h2, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [polynomialRadiusSq_eq_neg_outer_inner, rightPosition_of_mem_grade (polyGradeProj_mem s S),
    position_eq]
  simp only [map_add, map_sub, map_smul, positionOuterOn_positionOuterOn_apply,
    positionInnerOn_positionInnerOn_apply]
  module

end Grade

/-! ### Sums of words applied to `H^s_d` -/

section WordSums

variable {k : ℕ} {h : ℕ → CliffordPolynomial m} {U V : ℕ → ℕ → CliffordPolynomial m}

/-- The `(n, s)` term of a sum of words of degree `k`: `h_s` for `n = 0`,
`r^{2p}(x ∧ U_{k−n,s} + x · V_{k−n,s})` for `n = 2p + 1`, and
`−r^{2p}(x ∧ x · U_{k−n,s} + x · x ∧ V_{k−n,s})` for `n = 2p + 2`. -/
private def wordTerm (k : ℕ) (h : ℕ → CliffordPolynomial m) (U V : ℕ → ℕ → CliffordPolynomial m)
    (n s : ℕ) : CliffordPolynomial m :=
  if n = 0 then h s
  else if Even n then -𝔯 (n / 2 - 1) (𝔵⁺ (𝔵⁻ (U (k - n) s)) + 𝔵⁻ (𝔵⁺ (V (k - n) s)))
  else 𝔯 (n / 2) (𝔵⁺ (U (k - n) s) + 𝔵⁻ (V (k - n) s))

private theorem wordTerm_mem (hh : ∀ s, h s ∈ hodgeDeRhamSubmodule m s k)
    (hU : ∀ j ≤ k, ∀ s, U j s ∈ hodgeDeRhamSubmodule m s j)
    (hV : ∀ j ≤ k, ∀ s, V j s ∈ hodgeDeRhamSubmodule m s j) (n s : ℕ) :
    wordTerm k h U V n s ∈ hodgeIsotypic m s (k - n) := by
  have hU' := hU (k - n) (Nat.sub_le k n) s
  have hV' := hV (k - n) (Nat.sub_le k n) s
  unfold wordTerm
  split_ifs with h0 he
  · subst h0
    exact mem_iso (hh s)
  · rw [radiusPower_add]
    exact neg_mem (add_mem (rOuterInner_mem_iso _ hU') (rInnerOuter_mem_iso _ hV'))
  · rw [radiusPower_add]
    exact add_mem (rOuter_mem_iso _ hU') (rInner_mem_iso _ hV')

/-- A double sum over `n ≤ k`, `s ≤ m` of elements of `P*_{(s, k−n)}` vanishes only termwise. -/
private theorem eq_zero_of_sum_sum_mem_iso (hm : 0 < m) {y : ℕ → ℕ → CliffordPolynomial m}
    (hy : ∀ n s, y n s ∈ hodgeIsotypic m s (k - n))
    (h0 : ∑ n ∈ range (k + 1), ∑ s ∈ range (m + 1), y n s = 0) :
    ∀ n ≤ k, ∀ s ≤ m, y n s = 0 := by
  have key := eq_zero_of_sum_mem_iso hm (D := range (k + 1) ×ˢ range (m + 1))
    (g := fun c => (c.2, k - c.1)) (y := fun c => y c.1 c.2) ?_ (fun c _ => hy c.1 c.2) ?_
  · exact fun n hn s hs => key (n, s) (mem_product.2 ⟨mem_range.2 (by omega),
      mem_range.2 (by omega)⟩)
  · rintro ⟨n, s⟩ h1 ⟨n', s'⟩ h2 he
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, Prod.mk.injEq] at h1 h2 he
    ext <;> simp only <;> omega
  · rw [sum_product]
    exact h0

private theorem eq_zero_of_radiusPower_eq_zero (hm : 0 < m) {p : ℕ} {X : CliffordPolynomial m}
    (h : 𝔯 p X = 0) : X = 0 :=
  polynomialRadiusPower_injective hm p (h.trans (polynomialRadiusPower_zero_value p).symm)

/-- `r^{2p}(x ∧ h₁ + x · h₂) = 0` forces both words to vanish (they have different grades). -/
private theorem eq_zero_of_rOuter_add_rInner (hm : 0 < m) {s d : ℕ} {h₁ h₂ : CliffordPolynomial m}
    (hh₁ : h₁ ∈ hodgeDeRhamSubmodule m s d) (hh₂ : h₂ ∈ hodgeDeRhamSubmodule m s d) (p : ℕ)
    (h0 : 𝔯 p (𝔵⁺ h₁ + 𝔵⁻ h₂) = 0) : 𝔵⁺ h₁ = 0 ∧ 𝔵⁻ h₂ = 0 := by
  rw [radiusPower_add] at h0
  have g1 := (polynomialRadiusPower_mem_form p (outer_mem hh₁)).1
  have g2 := (polynomialRadiusPower_mem_form p (inner_mem hh₂)).1
  have e := congrArg (polyGradeProj m (s + 1)) h0
  rw [map_add, polyGradeProj_of_mem g1, polyGradeProj_of_mem_of_ne g2 (by omega), add_zero,
    map_zero] at e
  rw [e, zero_add] at h0
  exact ⟨eq_zero_of_radiusPower_eq_zero hm e, eq_zero_of_radiusPower_eq_zero hm h0⟩

/-- The local content of `wordTerm k h U V n s = 0`, `1 ≤ n ≤ k`. -/
private theorem wordUV_eq_zero (hm : 0 < m)
    (hU : ∀ j ≤ k, ∀ s, U j s ∈ hodgeDeRhamSubmodule m s j)
    (hV : ∀ j ≤ k, ∀ s, V j s ∈ hodgeDeRhamSubmodule m s j) {n s : ℕ} (hn : 1 ≤ n)
    (hsm : s ≤ m) (h0 : wordTerm k h U V n s = 0) :
    (Odd n → (¬(s = m ∧ k - n = 0) → U (k - n) s = 0) ∧ (¬(s = 0 ∧ k - n = 0) → V (k - n) s = 0)) ∧
    (Even n → (¬(s = 0 ∧ k - n = 0) → U (k - n) s = 0) ∧
      (¬(s = m ∧ k - n = 0) → V (k - n) s = 0)) := by
  have hU' := hU (k - n) (Nat.sub_le k n) s
  have hV' := hV (k - n) (Nat.sub_le k n) s
  unfold wordTerm at h0
  simp only [show n ≠ 0 by omega, ↓reduceIte] at h0
  refine ⟨fun ho => ?_, fun he => ?_⟩
  · simp only [Nat.not_even_iff_odd.2 ho, ↓reduceIte] at h0
    obtain ⟨e1, e2⟩ := eq_zero_of_rOuter_add_rInner hm hU' hV' _ h0
    exact ⟨eq_zero_of_outer hsm hU' e1, eq_zero_of_inner hV' e2⟩
  · simp only [he, ↓reduceIte] at h0
    rw [neg_eq_zero, radiusPower_add] at h0
    obtain ⟨e1, e2⟩ := eq_zero_of_rOuterInner_add hm hU' hV' _ h0
    exact ⟨eq_zero_of_outer_inner hsm hU' e1, eq_zero_of_inner_outer hsm hV' e2⟩

end WordSums

/-! ### Lemma 1 -/

/-- **The sum (15)** of [PSS17b, Lemma 1, p. 7]:
`∑_{n ≤ k, n even} (|x|ⁿ R_{k−n} + |x|ⁿ⁻² x S_{k−n} x) + ∑_{n ≤ k, n odd} |x|ⁿ⁻¹ (x R_{k−n} + S_{k−n} x)`
(the term `n = 0` is `R_k + x S_k x`; in Lemma 1 and Theorem 3 `S_k = 0`). -/
def twoSidedFischerSum (m k : ℕ) (R S : ℕ → CliffordPolynomial m) : CliffordPolynomial m :=
  ∑ n ∈ range (k + 1), if Even n then
      polynomialRadiusSq^[n / 2] (R (k - n)) +
        polynomialRadiusSq^[n / 2 - 1] (polynomialPosition (polynomialRightPosition (S (k - n))))
    else polynomialRadiusSq^[n / 2] (polynomialPosition (R (k - n)) +
      polynomialRightPosition (S (k - n)))

section LemmaOne

variable {k : ℕ} {R S : ℕ → CliffordPolynomial m}

/-- `[R_j]ₛ + (−1)ˢ[S_j]ₛ`. -/
private def tsU (R S : ℕ → CliffordPolynomial m) (j s : ℕ) : CliffordPolynomial m :=
  polyGradeProj m s (R j) + (-1 : ℝ) ^ s • polyGradeProj m s (S j)

/-- `[R_j]ₛ − (−1)ˢ[S_j]ₛ`. -/
private def tsV (R S : ℕ → CliffordPolynomial m) (j s : ℕ) : CliffordPolynomial m :=
  polyGradeProj m s (R j) - (-1 : ℝ) ^ s • polyGradeProj m s (S j)

/-- The grade-`s` part of the `n`-th term of (15), written in the words of `Ω`. -/
private abbrev tsTerm (k : ℕ) (R S : ℕ → CliffordPolynomial m) : ℕ → ℕ → CliffordPolynomial m :=
  wordTerm k (fun s => polyGradeProj m s (R k)) (tsU R S) (tsV R S)

private theorem twoSidedFischerSum_eq_sum_tsTerm (hSk : S k = 0) :
    twoSidedFischerSum m k R S =
      ∑ n ∈ range (k + 1), ∑ s ∈ range (m + 1), tsTerm k R S n s := by
  unfold twoSidedFischerSum
  refine sum_congr rfl fun n _ => ?_
  simp only [tsTerm, wordTerm, iterate_radiusSq]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.sub_zero, hSk, rightPosition_zero, position_zero, Even.zero, ↓reduceIte,
      Nat.zero_div, polynomialRadiusPower_zero, polynomialRadiusPower_zero_value, add_zero]
    exact (sum_polyGradeProj _).symm
  · simp only [Nat.pos_iff_ne_zero.1 hn0, ↓reduceIte]
    by_cases he : Even n
    · simp only [he, ↓reduceIte]
      obtain ⟨r, hr⟩ := he
      have hq : n / 2 = n / 2 - 1 + 1 := by omega
      rw [hq, Nat.add_sub_cancel, radiusPower_succ', ← radiusPower_add,
        radiusSq_add_position_rightPosition_eq, radiusPower_neg, radiusPower_sum,
        ← sum_neg_distrib]
      rfl
    · simp only [he, ↓reduceIte]
      rw [position_add_rightPosition_eq, radiusPower_sum]
      rfl

private theorem tsU_mem (hR : ∀ n ≤ k, R n ∈ homogeneousTwoSidedMonogenicSubmodule m n)
    (hS : ∀ n ≤ k, S n ∈ homogeneousTwoSidedMonogenicSubmodule m n) {j : ℕ} (hj : j ≤ k)
    (s : ℕ) : tsU R S j s ∈ hodgeDeRhamSubmodule m s j :=
  add_mem (polyGradeProj_mem_hodgeDeRham_of_twoSided (hR j hj))
    (Submodule.smul_mem _ _ (polyGradeProj_mem_hodgeDeRham_of_twoSided (hS j hj)))

private theorem tsV_mem (hR : ∀ n ≤ k, R n ∈ homogeneousTwoSidedMonogenicSubmodule m n)
    (hS : ∀ n ≤ k, S n ∈ homogeneousTwoSidedMonogenicSubmodule m n) {j : ℕ} (hj : j ≤ k)
    (s : ℕ) : tsV R S j s ∈ hodgeDeRhamSubmodule m s j :=
  sub_mem (polyGradeProj_mem_hodgeDeRham_of_twoSided (hR j hj))
    (Submodule.smul_mem _ _ (polyGradeProj_mem_hodgeDeRham_of_twoSided (hS j hj)))

private theorem grade_parts_of_UV {s : ℕ} {Rs Ss : CliffordPolynomial m}
    (hU : Rs + (-1 : ℝ) ^ s • Ss = 0) (hV : Rs - (-1 : ℝ) ^ s • Ss = 0) : Rs = 0 ∧ Ss = 0 := by
  have h1 : (2 : ℝ) • Rs = 0 := by linear_combination (norm := module) hU + hV
  have h2 : ((2 : ℝ) * (-1 : ℝ) ^ s) • Ss = 0 := by linear_combination (norm := module) hU - hV
  exact ⟨(smul_eq_zero.1 h1).resolve_left two_ne_zero,
    (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num)))⟩

/-- **[PSS17b, Lemma 1, p. 7]**: for `R_n, S_n ∈ M_l(n) ∩ M_r(n)` (`n ≤ k`) with `S_k = 0`, if the
sum (15) vanishes then `R_n = S_n = 0` for `1 ≤ n ≤ k`, `[R₀]_ℓ = [S₀]_ℓ = 0` for
`1 ≤ ℓ ≤ m − 1`, `[R₀]₀ = (−1)ᵏ[S₀]₀` and `[R₀]_m = (−1)^{m+k−1}[S₀]_m`; `m ≥ 1`. -/
theorem eq_zero_of_twoSidedFischerSum_eq_zero (hm : 0 < m)
    (hR : ∀ n ≤ k, R n ∈ homogeneousTwoSidedMonogenicSubmodule m n)
    (hS : ∀ n ≤ k, S n ∈ homogeneousTwoSidedMonogenicSubmodule m n) (hSk : S k = 0)
    (h0 : twoSidedFischerSum m k R S = 0) :
    (∀ n, 1 ≤ n → n ≤ k → R n = 0 ∧ S n = 0) ∧
    (∀ l, 1 ≤ l → l ≤ m - 1 → polyGradeProj m l (R 0) = 0 ∧ polyGradeProj m l (S 0) = 0) ∧
    polyGradeProj m 0 (R 0) = (-1 : ℝ) ^ k • polyGradeProj m 0 (S 0) ∧
    polyGradeProj m m (R 0) = (-1 : ℝ) ^ (m + k - 1) • polyGradeProj m m (S 0) := by
  -- every term vanishes
  have hT : ∀ n ∈ range (k + 1), ∀ s ∈ range (m + 1), tsTerm k R S n s = 0 := by
    have key := eq_zero_of_sum_sum_mem_iso hm
      (wordTerm_mem (fun s => polyGradeProj_mem_hodgeDeRham_of_twoSided (hR k le_rfl))
        (fun j hj s => tsU_mem hR hS hj s) (fun j hj s => tsV_mem hR hS hj s))
      ((twoSidedFischerSum_eq_sum_tsTerm hSk).symm.trans h0)
    exact fun n hn s hs => key n (by simpa [Nat.lt_succ_iff] using hn) s
      (by simpa [Nat.lt_succ_iff] using hs)
  have hRk : R k = 0 := by
    rw [← sum_polyGradeProj (R k)]
    refine sum_eq_zero fun s hs => ?_
    have := hT 0 (mem_range.2 (Nat.succ_pos k)) s hs
    simpa only [tsTerm, wordTerm, ↓reduceIte] using this
  have hloc := fun n (hn : 1 ≤ n) (hnk : n ≤ k) s (hsm : s ≤ m) =>
    wordUV_eq_zero hm (fun j hj s => tsU_mem hR hS hj s) (fun j hj s => tsV_mem hR hS hj s) hn hsm
      (hT n (mem_range.2 (by omega)) s (mem_range.2 (by omega)))
  -- the generic case: both `U` and `V` vanish
  have hgen : ∀ n, 1 ≤ n → n ≤ k → ∀ s ≤ m, ¬(s = 0 ∧ k - n = 0) → ¬(s = m ∧ k - n = 0) →
      polyGradeProj m s (R (k - n)) = 0 ∧ polyGradeProj m s (S (k - n)) = 0 := by
    intro n hn hnk s hsm h1 h2
    obtain ⟨ho, he⟩ := hloc n hn hnk s hsm
    rcases Nat.even_or_odd n with hev | hod
    · exact grade_parts_of_UV ((he hev).1 h1) ((he hev).2 h2)
    · exact grade_parts_of_UV ((ho hod).1 h2) ((ho hod).2 h1)
  refine ⟨fun n hn hnk => ?_, ?_⟩
  · rcases hnk.lt_or_eq with hlt | rfl
    · have hkn : k - (k - n) = n := by omega
      have hz : ∀ s ∈ range (m + 1), polyGradeProj m s (R n) = 0 ∧ polyGradeProj m s (S n) = 0 :=
        fun s hs => by
          have := hgen (k - n) (by omega) (Nat.sub_le k n) s (by simpa [Nat.lt_succ_iff] using hs)
            (by omega) (by omega)
          rwa [hkn] at this
      refine ⟨?_, ?_⟩
      · rw [← sum_polyGradeProj (R n)]
        exact sum_eq_zero fun s hs => (hz s hs).1
      · rw [← sum_polyGradeProj (S n)]
        exact sum_eq_zero fun s hs => (hz s hs).2
    · exact ⟨hRk, hSk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [hRk, hSk, map_zero, smul_zero, and_self, implies_true]
  have hkk : k - k = 0 := Nat.sub_self k
  refine ⟨fun l hl hlm => ?_, ?_, ?_⟩
  · have := hgen k hk le_rfl l (by omega) (by omega) (by omega)
    rwa [hkk] at this
  · obtain ⟨ho, he⟩ := hloc k hk le_rfl 0 (Nat.zero_le m)
    rw [hkk] at ho he
    rcases Nat.even_or_odd k with hev | hod
    · have hV := (he hev).2 (by omega)
      rw [tsV, pow_zero, one_smul, sub_eq_zero] at hV
      rw [hev.neg_one_pow, one_smul, hV]
    · have hU := (ho hod).1 (by omega)
      rw [tsU, pow_zero, one_smul] at hU
      rw [hod.neg_one_pow, eq_neg_of_add_eq_zero_left hU]
      module
  · obtain ⟨ho, he⟩ := hloc k hk le_rfl m le_rfl
    rw [hkk] at ho he
    have hpow : (-1 : ℝ) ^ (m + k - 1) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have hk1 : (-1 : ℝ) ^ k = -(-1 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = k - 1 + 1 by omega]
      rw [pow_succ, mul_neg_one]
    rcases Nat.even_or_odd k with hev | hod
    · have hU := (he hev).1 (by omega)
      rw [tsU] at hU
      rw [hev.neg_one_pow] at hk1
      rw [hpow, show (-1 : ℝ) ^ (k - 1) = -1 by linarith, eq_neg_of_add_eq_zero_left hU]
      module
    · have hV := (ho hod).2 (by omega)
      rw [tsV, sub_eq_zero] at hV
      rw [hod.neg_one_pow] at hk1
      rw [hpow, show (-1 : ℝ) ^ (k - 1) = 1 by linarith, mul_one, hV]

end LemmaOne

/-! ### Theorem 2 -/

section TheoremTwo

private theorem skewEuler_mem_homogeneous {k : ℕ} {C : CliffordPolynomial m}
    (hC : C ∈ homogeneousCliffordSubmodule m k) : skewEuler m C ∈ homogeneousCliffordSubmodule m k := by
  rw [skewEuler, LinearMap.neg_apply, LinearMap.sum_apply]
  exact neg_mem (sum_mem fun i _ =>
    polyCoeffMap_mem_homogeneous _ (polyCoeffMap_mem_homogeneous _ hC))

private theorem polyInvolute_mem_homogeneous {k : ℕ} {C : CliffordPolynomial m}
    (hC : C ∈ homogeneousCliffordSubmodule m k) :
    polyInvolute m C ∈ homogeneousCliffordSubmodule m k :=
  polyCoeffMap_mem_homogeneous _ hC

/-- The Hodge form of the second Fischer decomposition: `P = T + x ∧ A + x · B` with
`T ∈ H_{k+1}` and `A`, `B` homogeneous of degree `k`. -/
private theorem exists_hodge_add_outer_add_inner (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m (k + 1)) :
    ∃ T ∈ hodgeTwoSidedSubmodule m (k + 1), ∃ A ∈ homogeneousCliffordSubmodule m k,
      ∃ B ∈ homogeneousCliffordSubmodule m k, P = T + 𝔵⁺ A + 𝔵⁻ B := by
  -- the harmonic part
  obtain ⟨H, hH, A₀, hA₀, B₀, hB₀, hPH⟩ : ∃ H ∈ homogeneousHarmonicSubmodule m (k + 1),
      ∃ A₀ ∈ homogeneousCliffordSubmodule m k, ∃ B₀ ∈ homogeneousCliffordSubmodule m k,
        P = H + 𝔵⁺ A₀ + 𝔵⁻ B₀ := by
    rcases k with _ | d
    · refine ⟨P, (mem_homogeneousHarmonicSubmodule P).2
        ⟨hP, polynomialLaplacian_eq_zero_of_mem_degree_lt_two (by norm_num) hP⟩,
        0, zero_mem _, 0, zero_mem _, by simp⟩
    · obtain ⟨H, Q, hHQ⟩ := homogeneous_exists_harmonic_add_radiusSq hm ⟨P, hP⟩
      refine ⟨H.1, H.2, -𝔵⁻ Q.1, neg_mem (positionInnerOn_mem_homogeneous _ Q.2), -𝔵⁺ Q.1,
        neg_mem (positionOuterOn_mem_homogeneous _ Q.2), ?_⟩
      change P = _ at hHQ
      rw [hHQ, polynomialRadiusSq_eq_neg_outer_inner, map_neg, map_neg]
      abel
  -- the monogenic parts
  obtain ⟨A', hA', B', hB', hH'⟩ := exists_homogeneousMonogenic_add_polynomialPosition hm hH
  rw [(homogeneousMonogenic_eq_hodgeTwoSided_sup hm k).1] at hA'
  obtain ⟨T, hT, Y, hY, hTY⟩ := Submodule.mem_sup.1 hA'
  obtain ⟨C, hC, rfl⟩ := hY
  have hCk := (mem_hodgeTwoSidedSubmodule.1 hC).1
  have hB'k := ((mem_homogeneousMonogenicSubmodule B').1 hB').1
  have hE : eulerOn univ C ∈ homogeneousCliffordSubmodule m k := by
    rw [eulerOn_univ_of_mem_homogeneous hCk]
    exact Submodule.smul_of_tower_mem _ _ hCk
  have hEs : skewEulerDual m C ∈ homogeneousCliffordSubmodule m k := by
    rw [skewEulerDual_eq, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact sub_mem (Submodule.smul_of_tower_mem _ _ hCk) (skewEuler_mem_homogeneous hCk)
  refine ⟨T, hT, A₀ + B' + (eulerOn univ C + skewEuler m C),
    add_mem (add_mem hA₀ hB'k) (add_mem hE (skewEuler_mem_homogeneous hCk)),
    B₀ + B' - (eulerOn univ C + skewEulerDual m C), sub_mem (add_mem hB₀ hB'k) (add_mem hE hEs), ?_⟩
  rw [hPH, hH', ← hTY, position_eq B']
  simp only [hodgeLavX, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply, map_add,
    map_sub]
  abel

/-- **The second Fischer decomposition** [PSS17b, Theorem 2, p. 8]: for `m ≥ 1` every homogeneous
`P_k`, `k ≥ 1`, is `M_k + x P_{k−1} + Q_{k−1} x` with `M_k ∈ M_l(k) ∩ M_r(k)` and `P_{k−1}`,
`Q_{k−1}` homogeneous of degree `k − 1`. (The first decomposition `P_k = H_k + |x|² P_{k−2}` is
`homogeneousCliffordSubmodule_eq_sup_harmonic_radiusSq`.) -/
theorem exists_twoSided_add_position_add_rightPosition (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) :
    ∃ M ∈ homogeneousTwoSidedMonogenicSubmodule m k,
      ∃ P₁ ∈ homogeneousCliffordSubmodule m (k - 1), ∃ Q₁ ∈ homogeneousCliffordSubmodule m (k - 1),
        P = M + polynomialPosition P₁ + polynomialRightPosition Q₁ := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨T, hT, A, hA, B, hB, rfl⟩ := exists_hodge_add_outer_add_inner hm hP
  obtain ⟨hTk, hd, hδ⟩ := mem_hodgeTwoSidedSubmodule.1 hT
  refine ⟨T, (mem_homogeneousTwoSidedMonogenicSubmodule T).2
      ⟨hTk, (diracOuterOn_eq_zero_and_iff T).1 ⟨hd, hδ⟩⟩,
    (2 : ℝ)⁻¹ • (A + B), Submodule.smul_of_tower_mem _ _ (add_mem hA hB),
    (2 : ℝ)⁻¹ • polyInvolute m (A - B),
    Submodule.smul_of_tower_mem _ _ (polyInvolute_mem_homogeneous (sub_mem hA hB)), ?_⟩
  rw [position_eq, polynomialRightPosition_eq]
  simp only [map_add, map_sub, map_smul, polyInvolute_polyInvolute]
  module

end TheoremTwo

/-! ### Every homogeneous polynomial is a sum of words -/

section WordDecomposition

private theorem mem_twoSided_zero {g : CliffordPolynomial m}
    (hg : g ∈ homogeneousCliffordSubmodule m 0) : g ∈ homogeneousTwoSidedMonogenicSubmodule m 0 := by
  refine (mem_homogeneousTwoSidedMonogenicSubmodule g).2 ⟨hg,
    ((mem_homogeneousMonogenicSubmodule g).1 (mem_homogeneousMonogenicSubmodule_zero hg)).2, ?_⟩
  show polynomialRightDirac g = 0
  rw [polynomialRightDirac_eq_sum]
  exact sum_eq_zero fun i _ => by
    rw [polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero i hg, map_zero]

private theorem radiusSq_add' (X Y : CliffordPolynomial m) :
    polynomialRadiusSq (X + Y) = polynomialRadiusSq X + polynomialRadiusSq Y :=
  map_add (polynomialRadiusSqLinearMap (n := m)) X Y

private theorem outer_inner_outer (X : CliffordPolynomial m) :
    𝔵⁺ (𝔵⁻ (𝔵⁺ X)) = -polynomialRadiusSq (𝔵⁺ X) := by
  rw [outer_inner_eq, positionOuterOn_positionOuterOn_apply, map_zero, sub_zero]

private theorem inner_outer_inner (X : CliffordPolynomial m) :
    𝔵⁻ (𝔵⁺ (𝔵⁻ X)) = -polynomialRadiusSq (𝔵⁻ X) := by
  rw [inner_outer_eq, positionInnerOn_positionInnerOn_apply, map_zero, sub_zero]

/-- `x ∧ (w_n) + x · (w'_n)` is the `(n + 1)`-th word sum. -/
private theorem wordTerm_succ (k : ℕ) (hA hB : ℕ → CliffordPolynomial m)
    (UA VA UB VB : ℕ → ℕ → CliffordPolynomial m) (n s : ℕ) (hn : n ≤ k) :
    𝔵⁺ (wordTerm k hA UA VA n s) + 𝔵⁻ (wordTerm k hB UB VB n s) =
      wordTerm (k + 1) (fun _ => 0)
        (fun j s => if j < k then (if Even (k + 1 - j) then -VA j s else VA j s)
          else if j = k then hA s else 0)
        (fun j s => if j < k then (if Even (k + 1 - j) then -UB j s else UB j s)
          else if j = k then hB s else 0) (n + 1) s := by
  have hkn : k + 1 - (n + 1) = k - n := by omega
  unfold wordTerm
  simp only [Nat.succ_ne_zero, ↓reduceIte, hkn]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [↓reduceIte, Nat.sub_zero, lt_irrefl, Nat.zero_add,
      show ¬Even 1 from Nat.not_even_one, show (1 : ℕ) / 2 = 0 from rfl, polynomialRadiusPower_zero]
  · have hlt : k - n < k := by omega
    have hkk : k + 1 - (k - n) = n + 1 := by omega
    simp only [Nat.pos_iff_ne_zero.1 hn0, ↓reduceIte, hlt, hkk]
    by_cases he : Even n
    · have he1 : ¬Even (n + 1) := Nat.not_even_iff_odd.2 (Even.add_one he)
      simp only [he, he1, ↓reduceIte]
      obtain ⟨r, hr⟩ := he
      have h1 : (n + 1) / 2 = n / 2 - 1 + 1 := by omega
      rw [h1, radiusPower_succ']
      simp only [map_neg, map_add, positionOuterOn_radiusPower, positionInnerOn_radiusPower,
        positionOuterOn_positionOuterOn_apply, positionInnerOn_positionInnerOn_apply,
        outer_inner_outer, inner_outer_inner, polynomialRadiusPower_zero_value, zero_add, add_zero,
        radiusPower_neg, neg_neg, radiusSq_add', radiusPower_add]
    · have he1 : Even (n + 1) := Nat.even_add_one.2 he
      simp only [he, he1, ↓reduceIte]
      have h1 : (n + 1) / 2 - 1 = n / 2 := by
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 he
        omega
      rw [h1]
      simp only [map_neg, map_add, positionOuterOn_radiusPower, positionInnerOn_radiusPower,
        positionOuterOn_positionOuterOn_apply, positionInnerOn_positionInnerOn_apply,
        polynomialRadiusPower_zero_value, zero_add, add_zero, radiusPower_neg, radiusPower_add]
      abel

/-- **Every homogeneous polynomial of degree `k` is a sum of words applied to the `H^s_j`**
(the decomposition of [PSS17b, p. 9], iterating Theorem 2). -/
private theorem exists_wordSum (hm : 0 < m) : ∀ (k : ℕ) (g : CliffordPolynomial m),
    g ∈ homogeneousCliffordSubmodule m k →
    ∃ h : ℕ → CliffordPolynomial m, ∃ U V : ℕ → ℕ → CliffordPolynomial m,
      (∀ s, h s ∈ hodgeDeRhamSubmodule m s k) ∧
      (∀ j ≤ k, ∀ s, U j s ∈ hodgeDeRhamSubmodule m s j) ∧
      (∀ j ≤ k, ∀ s, V j s ∈ hodgeDeRhamSubmodule m s j) ∧
      g = ∑ n ∈ range (k + 1), ∑ s ∈ range (m + 1), wordTerm k h U V n s
  | 0, g, hg => by
    refine ⟨fun s => polyGradeProj m s g, fun _ _ => 0, fun _ _ => 0,
      fun s => polyGradeProj_mem_hodgeDeRham_of_twoSided (mem_twoSided_zero hg),
      fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, ?_⟩
    simp only [zero_add, range_one, sum_singleton, wordTerm, ↓reduceIte]
    exact (sum_polyGradeProj g).symm
  | k + 1, g, hg => by
    obtain ⟨T, hT, A, hA, B, hB, rfl⟩ := exists_hodge_add_outer_add_inner hm hg
    obtain ⟨hA', UA, VA, hhA, hUA, hVA, rfl⟩ := exists_wordSum hm k A hA
    obtain ⟨hB', UB, VB, hhB, hUB, hVB, rfl⟩ := exists_wordSum hm k B hB
    have hTs : ∀ s, polyGradeProj m s T ∈ hodgeDeRhamSubmodule m s (k + 1) := fun s => by
      obtain ⟨hTk, hd, hδ⟩ := mem_hodgeTwoSidedSubmodule.1 hT
      exact polyGradeProj_mem_hodgeDeRham_of_twoSided ((mem_homogeneousTwoSidedMonogenicSubmodule
        T).2 ⟨hTk, (diracOuterOn_eq_zero_and_iff T).1 ⟨hd, hδ⟩⟩)
    refine ⟨fun s => polyGradeProj m s T,
      fun j s => if j < k then (if Even (k + 1 - j) then -VA j s else VA j s)
          else if j = k then hA' s else 0,
      fun j s => if j < k then (if Even (k + 1 - j) then -UB j s else UB j s)
          else if j = k then hB' s else 0, hTs, ?_, ?_, ?_⟩
    · intro j hj s
      dsimp only
      split_ifs with h1 h2 h3
      · exact neg_mem (hVA j h1.le s)
      · exact hVA j h1.le s
      · subst h3; exact hhA s
      · exact zero_mem _
    · intro j hj s
      dsimp only
      split_ifs with h1 h2 h3
      · exact neg_mem (hUB j h1.le s)
      · exact hUB j h1.le s
      · subst h3; exact hhB s
      · exact zero_mem _
    · rw [add_assoc]
      simp only [map_sum, ← sum_add_distrib]
      rw [sum_range_succ' _ (k + 1), add_comm T]
      congr 1
      · refine sum_congr rfl fun n hn => sum_congr rfl fun s _ => ?_
        exact wordTerm_succ k hA' hB' UA VA UB VB n s (by simpa [Nat.lt_succ_iff] using hn)
      · simp only [wordTerm, ↓reduceIte]
        exact (sum_polyGradeProj T).symm

end WordDecomposition

/-! ### `∂g − g∂` on the words -/

section Commutator

/-- `P ↦ ∂P − P∂`, as `d + d* − ∂̃ ∘ (·)^`. -/
private def tsL (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  diracOuterOn univ + diracInnerOn univ - modifiedDirac m * polyInvolute m

private theorem tsL_apply (P : CliffordPolynomial m) :
    tsL m P = polynomialDirac P - polynomialRightDirac P := by
  rw [polynomialDirac_eq_diracOuterOn_add_diracInnerOn, polynomialRightDirac_eq_modifiedDirac]
  rfl

private theorem tsL_of_mem_grade {t : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m t) :
    tsL m P = (1 - (-1 : ℝ) ^ t) • 𝔡⁺ P + (1 + (-1 : ℝ) ^ t) • 𝔡⁻ P := by
  simp only [tsL, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    polyInvolute_of_mem_grade hP, map_smul, modifiedDirac]
  module

variable {s d : ℕ} {h : CliffordPolynomial m}

private theorem tsL_h (hh : h ∈ hodgeDeRhamSubmodule m s d) : tsL m h = 0 := by
  rw [tsL_of_mem_grade (form_of hh).1, dOuter_h hh, dInner_h hh, smul_zero, smul_zero, add_zero]

private theorem tsL_rOuter (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    tsL m (𝔯 p (𝔵⁺ h)) = (1 - (-1 : ℝ) ^ s) • 𝔡⁻ (𝔯 p (𝔵⁺ h)) := by
  rw [tsL_of_mem_grade (polynomialRadiusPower_mem_form p (outer_mem hh)).1, dOuter_rOuter p hh,
    smul_zero, zero_add, pow_succ]
  congr 1
  ring

private theorem tsL_rInner (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    tsL m (𝔯 p (𝔵⁻ h)) = (1 + (-1 : ℝ) ^ s) • 𝔡⁺ (𝔯 p (𝔵⁻ h)) := by
  rcases s with _ | s
  · rw [inner_eq_zero_of_grade_zero hh, polynomialRadiusPower_zero_value, map_zero, map_zero,
      smul_zero]
  · rw [tsL_of_mem_grade (polynomialRadiusPower_mem_form p (inner_mem hh)).1, dInner_rInner p hh,
      smul_zero, add_zero, Nat.add_sub_cancel, pow_succ]
    congr 1
    ring

private theorem tsL_rOuterInner (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    tsL m (𝔯 p (𝔵⁺ (𝔵⁻ h))) =
      (1 - (-1 : ℝ) ^ s) • 𝔡⁺ (𝔯 p (𝔵⁺ (𝔵⁻ h))) + (1 + (-1 : ℝ) ^ s) • 𝔡⁻ (𝔯 p (𝔵⁺ (𝔵⁻ h))) := by
  rcases s with _ | s
  · simp only [inner_eq_zero_of_grade_zero hh, map_zero, polynomialRadiusPower_zero_value,
      smul_zero, add_zero]
  · have := tsL_of_mem_grade (polynomialRadiusPower_mem_form p (outer_inner_mem hh)).1
    rwa [Nat.add_sub_cancel] at this

private theorem tsL_rInnerOuter (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    tsL m (𝔯 p (𝔵⁻ (𝔵⁺ h))) =
      (1 - (-1 : ℝ) ^ s) • 𝔡⁺ (𝔯 p (𝔵⁻ (𝔵⁺ h))) + (1 + (-1 : ℝ) ^ s) • 𝔡⁻ (𝔯 p (𝔵⁻ (𝔵⁺ h))) := by
  have := tsL_of_mem_grade (polynomialRadiusPower_mem_form p (inner_outer_mem hh)).1
  rwa [Nat.add_sub_cancel] at this

private theorem tsL_rOuter_mem_iso (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    tsL m (𝔯 p (𝔵⁺ h)) ∈ hodgeIsotypic m s d := by
  rw [tsL_rOuter p hh, dInner_rOuter p hh]
  exact Submodule.smul_mem _ _ (add_mem (neg_mem (Submodule.smul_mem _ _ (r_mem_iso p hh)))
    (Submodule.smul_mem _ _ (rInnerOuter_mem_iso _ hh)))

private theorem tsL_rInner_mem_iso (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    tsL m (𝔯 p (𝔵⁻ h)) ∈ hodgeIsotypic m s d := by
  rw [tsL_rInner p hh, dOuter_rInner p hh]
  exact Submodule.smul_mem _ _ (add_mem (neg_mem (Submodule.smul_mem _ _ (r_mem_iso p hh)))
    (Submodule.smul_mem _ _ (rOuterInner_mem_iso _ hh)))

private theorem tsL_rOuterInner_mem_iso (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    tsL m (𝔯 p (𝔵⁺ (𝔵⁻ h))) ∈ hodgeIsotypic m s d := by
  rw [tsL_rOuterInner p hh, dOuter_rOuterInner p hh, dInner_rOuterInner p hh]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (rOuter_mem_iso p hh)))
    (Submodule.smul_mem _ _ (neg_mem (Submodule.smul_mem _ _ (rInner_mem_iso p hh))))

private theorem tsL_rInnerOuter_mem_iso (p : ℕ) (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    tsL m (𝔯 p (𝔵⁻ (𝔵⁺ h))) ∈ hodgeIsotypic m s d := by
  rw [tsL_rInnerOuter p hh, dOuter_rInnerOuter p hh, dInner_rInnerOuter p hh]
  exact add_mem (Submodule.smul_mem _ _ (neg_mem (Submodule.smul_mem _ _ (rOuter_mem_iso p hh))))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (rInner_mem_iso p hh)))

private theorem tsL_wordTerm_mem {k : ℕ} {h : ℕ → CliffordPolynomial m}
    {U V : ℕ → ℕ → CliffordPolynomial m} (hh : ∀ s, h s ∈ hodgeDeRhamSubmodule m s k)
    (hU : ∀ j ≤ k, ∀ s, U j s ∈ hodgeDeRhamSubmodule m s j)
    (hV : ∀ j ≤ k, ∀ s, V j s ∈ hodgeDeRhamSubmodule m s j) (n s : ℕ) :
    tsL m (wordTerm k h U V n s) ∈ hodgeIsotypic m s (k - n) := by
  have hU' := hU (k - n) (Nat.sub_le k n) s
  have hV' := hV (k - n) (Nat.sub_le k n) s
  unfold wordTerm
  split_ifs with h0 he
  · rw [tsL_h (hh s)]
    exact zero_mem _
  · rw [radiusPower_add, map_neg, map_add]
    exact neg_mem (add_mem (tsL_rOuterInner_mem_iso _ hU') (tsL_rInnerOuter_mem_iso _ hV'))
  · rw [radiusPower_add, map_add]
    exact add_mem (tsL_rOuter_mem_iso _ hU') (tsL_rInner_mem_iso _ hV')

end Commutator

/-! ### Theorem 3 -/

/-- **`λ_{n,ℓ} = −(2k + m − n − μ_ℓ)/n`** [PSS17b, Theorem 3, p. 8]. -/
def twoSidedLambda (m k n l : ℕ) : ℝ := -((2 * k + m - n : ℝ) - twoSidedMu m l) / n

/-- **The right side of [PSS17b, Theorem 3, p. 8]** before the CK extension:
`S_k + ∑_{n ≤ k odd} |x|ⁿ⁻¹ (x S_{k−n} + S_{k−n} x)
  + ∑_{2 ≤ n ≤ k even} ∑_ℓ (λ_{n,ℓ} |x|ⁿ [S_{k−n}]_ℓ + |x|ⁿ⁻² x [S_{k−n}]_ℓ x)`. -/
def twoSidedAxialSum (m k : ℕ) (S : ℕ → CliffordPolynomial m) : CliffordPolynomial m :=
  ∑ n ∈ range (k + 1), if n = 0 then S k else if Even n then
      ∑ l ∈ range (m + 1), (twoSidedLambda m k n l • polynomialRadiusSq^[n / 2]
          (polyGradeProj m l (S (k - n))) + polynomialRadiusSq^[n / 2 - 1]
          (polynomialPosition (polynomialRightPosition (polyGradeProj m l (S (k - n))))))
    else polynomialRadiusSq^[n / 2] (polynomialPosition (S (k - n)) +
      polynomialRightPosition (S (k - n)))

section TheoremThree

/-- The `(n, ℓ)` block of `twoSidedAxialSum`. -/
private def tsBlock (m k n s : ℕ) (P : CliffordPolynomial m) : CliffordPolynomial m :=
  if n = 0 then P else if Even n then
    twoSidedLambda m k n s • 𝔯 (n / 2) P + 𝔯 (n / 2 - 1) (polynomialPosition (polynomialRightPosition P))
  else 𝔯 (n / 2) (polynomialPosition P + polynomialRightPosition P)

private theorem twoSidedAxialSum_eq_sum_tsBlock (k : ℕ) (S : ℕ → CliffordPolynomial m) :
    twoSidedAxialSum m k S = ∑ n ∈ range (k + 1), ∑ s ∈ range (m + 1),
      tsBlock m k n s (polyGradeProj m s (S (k - n))) := by
  unfold twoSidedAxialSum tsBlock
  refine sum_congr rfl fun n _ => ?_
  by_cases h0 : n = 0
  · subst h0
    simp only [↓reduceIte, Nat.sub_zero]
    exact (sum_polyGradeProj _).symm
  · simp only [h0, ↓reduceIte, iterate_radiusSq]
    by_cases he : Even n
    · simp only [he, ↓reduceIte]
    · simp only [he, ↓reduceIte]
      rw [← radiusPower_sum]
      congr 1
      have e := map_sum ((polynomialPositionLinearMap (n := m)) + polynomialRightPositionLinearMap)
        (fun s => polyGradeProj m s (S (k - n))) (range (m + 1))
      rw [sum_polyGradeProj] at e
      exact e

/-- `r^{2p}(x σ + σ x) = r^{2p}((1 + ε) x ∧ σ + (1 − ε) x · σ)`, `ε = (−1)ˢ`. -/
private theorem block_odd_eq {s : ℕ} {σ : CliffordPolynomial m} (hσ : σ ∈ gradePolynomials m s)
    (p : ℕ) : 𝔯 p (polynomialPosition σ + polynomialRightPosition σ) =
      𝔯 p ((1 + (-1 : ℝ) ^ s) • 𝔵⁺ σ + (1 - (-1 : ℝ) ^ s) • 𝔵⁻ σ) := by
  rw [position_eq, rightPosition_of_mem_grade hσ]
  congr 1
  module

/-- `λ r^{2q+2} σ + r^{2q} x σ x = r^{2q}(−(λ + ε) x ∧ x · σ − (λ − ε) x · x ∧ σ)`. -/
private theorem block_even_eq {s : ℕ} {σ : CliffordPolynomial m} (hσ : σ ∈ gradePolynomials m s)
    (c : ℝ) (q : ℕ) : c • 𝔯 (q + 1) σ + 𝔯 q (polynomialPosition (polynomialRightPosition σ)) =
      𝔯 q (-((c + (-1 : ℝ) ^ s) • 𝔵⁺ (𝔵⁻ σ)) - (c - (-1 : ℝ) ^ s) • 𝔵⁻ (𝔵⁺ σ)) := by
  rw [radiusPower_succ', polynomialRadiusSq_eq_neg_outer_inner, rightPosition_of_mem_grade hσ,
    position_eq, ← radiusPower_smul, ← radiusPower_add]
  congr 1
  simp only [map_smul, map_sub, positionOuterOn_positionOuterOn_apply,
    positionInnerOn_positionInnerOn_apply]
  module

private theorem cast_sub_two_mul_add_two {k d q : ℕ} (hk : k = d + (2 * q + 2)) :
    ((k : ℝ)) = d + 2 * q + 2 := by
  subst hk; push_cast; ring

/-- The local step of Theorem 3 for even `n = 2q + 2`. -/
private theorem local_even (hm : 0 < m) {k s d q : ℕ} (hk : k = d + (2 * q + 2)) (hsm : s ≤ m)
    {U V : CliffordPolynomial m} (hU : U ∈ hodgeDeRhamSubmodule m s d)
    (hV : V ∈ hodgeDeRhamSubmodule m s d)
    (hL : tsL m (𝔯 q (𝔵⁺ (𝔵⁻ U))) + tsL m (𝔯 q (𝔵⁻ (𝔵⁺ V))) = 0) :
    ∃ σ ∈ hodgeDeRhamSubmodule m s d, -𝔯 q (𝔵⁺ (𝔵⁻ U) + 𝔵⁻ (𝔵⁺ V)) =
      twoSidedLambda m k (2 * q + 2) s • 𝔯 (q + 1) σ +
        𝔯 q (polynomialPosition (polynomialRightPosition σ)) := by
  have hkR := cast_sub_two_mul_add_two hk
  rw [tsL_rOuterInner q hU, tsL_rInnerOuter q hV, dOuter_rOuterInner q hU, dInner_rOuterInner q hU,
    dOuter_rInnerOuter q hV, dInner_rInnerOuter q hV] at hL
  have hsR : (s : ℝ) ≤ m := by exact_mod_cast hsm
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hqR : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hn : ((2 * q + 2 : ℕ) : ℝ) = 2 * q + 2 := by push_cast; ring
  rcases Nat.even_or_odd s with hse | hso
  · -- `s` even: `x · ((d − s + m) V − (d − s + m + 2 + 2q) U) = 0`
    rw [hse.neg_one_pow] at hL
    set lam := twoSidedLambda m k (2 * q + 2) s with hlam
    have hl1 : lam + 1 = -2 * ((d : ℝ) - s + m) / (2 * q + 2) := by
      rw [hlam, twoSidedLambda, twoSidedMu, hse.neg_one_pow, hn, hkR]
      field_simp
      ring
    have hl2 : lam - 1 = -2 * ((d : ℝ) - s + m + 2 + 2 * q) / (2 * q + 2) := by
      rw [hlam, twoSidedLambda, twoSidedMu, hse.neg_one_pow, hn, hkR]
      field_simp
      ring
    have hWmem : ((d : ℝ) - s + m) • V - ((d : ℝ) - s + m + 2 + 2 * q) • U ∈
        hodgeDeRhamSubmodule m s d :=
      sub_mem (Submodule.smul_mem _ _ hV) (Submodule.smul_mem _ _ hU)
    have hbW : 𝔵⁻ (((d : ℝ) - s + m) • V - ((d : ℝ) - s + m + 2 + 2 * q) • U) = 0 := by
      apply eq_zero_of_radiusPower_eq_zero hm (p := q)
      rw [map_sub, map_smul, map_smul, radiusPower_sub, radiusPower_smul, radiusPower_smul]
      linear_combination (norm := module) (2 : ℝ)⁻¹ • hL
    have hne' : lam - 1 ≠ 0 := by
      rw [hl2]
      have : (0 : ℝ) < (d : ℝ) - s + m + 2 + 2 * q := by linarith
      exact div_ne_zero (mul_ne_zero (by norm_num) this.ne') (by positivity)
    by_cases h00 : s = 0 ∧ d = 0
    · obtain ⟨rfl, rfl⟩ := h00
      have hne := hne'
      refine ⟨(lam - 1)⁻¹ • V, Submodule.smul_mem _ _ hV, ?_⟩
      rw [block_even_eq (form_of (Submodule.smul_mem _ _ hV : (lam - 1)⁻¹ • V ∈ _)).1,
        inner_eq_zero_of_grade_zero hU, inner_eq_zero_of_grade_zero
        (Submodule.smul_mem _ _ hV : (lam - 1)⁻¹ • V ∈ _), map_zero]
      simp only [map_smul, pow_zero]
      have e : (lam - 1) * (lam - 1)⁻¹ = 1 := mul_inv_cancel₀ hne
      rw [← radiusPower_neg]
      congr 1
      linear_combination (norm := module) e • 𝔵⁻ (𝔵⁺ V)
    · have hW0 := eq_zero_of_inner hWmem hbW h00
      by_cases hm0 : s = m ∧ d = 0
      · obtain ⟨hs, hd0⟩ := hm0
        subst hd0
        rw [hs] at hU hV hW0
        have hU0 : U = 0 := by
          push_cast at hW0
          have : ((2 : ℝ) + 2 * q) • U = 0 := by
            linear_combination (norm := module) -hW0
          exact (smul_eq_zero.1 this).resolve_left (by positivity)
        refine ⟨0, zero_mem _, ?_⟩
        rw [hU0]
        simp only [map_zero, outer_eq_zero_of_grade_top hV, add_zero, neg_zero,
          polynomialRadiusPower_zero_value, rightPosition_zero, position_zero, smul_zero]
      · have hc1 : (d : ℝ) - s + m ≠ 0 := by
          intro hc
          apply hm0
          constructor
          · have : (s : ℝ) = m := by linarith
            exact_mod_cast this
          · have : (d : ℝ) = 0 := by linarith
            exact_mod_cast this
        have hne : lam + 1 ≠ 0 := by
          rw [hl1]
          exact div_ne_zero (mul_ne_zero (by norm_num) hc1) (by positivity)
        refine ⟨(lam + 1)⁻¹ • U, Submodule.smul_mem _ _ hU, ?_⟩
        rw [block_even_eq (form_of (Submodule.smul_mem _ _ hU : (lam + 1)⁻¹ • U ∈ _)).1,
          hse.neg_one_pow]
        simp only [map_smul]
        have e1 : (lam + 1) * (lam + 1)⁻¹ = 1 := mul_inv_cancel₀ hne
        have e2 : (lam - 1) * (lam + 1)⁻¹ = ((d : ℝ) - s + m + 2 + 2 * q) * ((d : ℝ) - s + m)⁻¹ := by
          rw [hl1, hl2]
          field_simp
        have e3 : ((d : ℝ) - s + m)⁻¹ * ((d : ℝ) - s + m) = 1 := inv_mul_cancel₀ hc1
        have hW' := congrArg (fun X => 𝔵⁻ (𝔵⁺ X)) hW0
        simp only [map_sub, map_smul, map_zero] at hW'
        rw [← radiusPower_neg]
        congr 1
        linear_combination (norm := module) e1 • 𝔵⁺ (𝔵⁻ U) + e2 • 𝔵⁻ (𝔵⁺ U) -
          ((d : ℝ) - s + m)⁻¹ • hW' + e3 • 𝔵⁻ (𝔵⁺ V)
  · -- `s` odd: `x ∧ ((d + s) U − (d + s + 2 + 2q) V) = 0`
    rw [hso.neg_one_pow] at hL
    set lam := twoSidedLambda m k (2 * q + 2) s with hlam
    have hl1 : lam + 1 = -2 * ((d : ℝ) + s) / (2 * q + 2) := by
      rw [hlam, twoSidedLambda, twoSidedMu, hso.neg_one_pow, hn, hkR]
      field_simp
      ring
    have hl2 : lam - 1 = -2 * ((d : ℝ) + s + 2 + 2 * q) / (2 * q + 2) := by
      rw [hlam, twoSidedLambda, twoSidedMu, hso.neg_one_pow, hn, hkR]
      field_simp
      ring
    have hc3 : (d : ℝ) + s + 2 + 2 * q ≠ 0 := by positivity
    have hne : lam - 1 ≠ 0 := by
      rw [hl2]
      exact div_ne_zero (mul_ne_zero (by norm_num) hc3) (by positivity)
    have hWmem : ((d : ℝ) + s) • U - ((d : ℝ) + s + 2 + 2 * q) • V ∈ hodgeDeRhamSubmodule m s d :=
      sub_mem (Submodule.smul_mem _ _ hU) (Submodule.smul_mem _ _ hV)
    have haW : 𝔵⁺ (((d : ℝ) + s) • U - ((d : ℝ) + s + 2 + 2 * q) • V) = 0 := by
      apply eq_zero_of_radiusPower_eq_zero hm (p := q)
      rw [map_sub, map_smul, map_smul, radiusPower_sub, radiusPower_smul, radiusPower_smul]
      linear_combination (norm := module) (2 : ℝ)⁻¹ • hL
    refine ⟨(lam - 1)⁻¹ • U, Submodule.smul_mem _ _ hU, ?_⟩
    rw [block_even_eq (form_of (Submodule.smul_mem _ _ hU : (lam - 1)⁻¹ • U ∈ _)).1,
      hso.neg_one_pow]
    simp only [map_smul]
    have e1 : (lam - 1) * (lam - 1)⁻¹ = 1 := mul_inv_cancel₀ hne
    rw [← radiusPower_neg]
    congr 1
    by_cases hm0 : s = m ∧ d = 0
    · obtain ⟨hs, hd0⟩ := hm0
      subst hd0
      rw [hs] at hU hV
      rw [outer_eq_zero_of_grade_top hU, outer_eq_zero_of_grade_top hV]
      simp only [map_zero, smul_zero, sub_zero, add_zero]
      linear_combination (norm := module) e1 • 𝔵⁺ (𝔵⁻ U)
    · have hW0 := eq_zero_of_outer hsm hWmem haW hm0
      have e2 : (lam + 1) * (lam - 1)⁻¹ = ((d : ℝ) + s) * ((d : ℝ) + s + 2 + 2 * q)⁻¹ := by
        rw [hl1, hl2]
        field_simp
      have e3 : ((d : ℝ) + s + 2 + 2 * q)⁻¹ * ((d : ℝ) + s + 2 + 2 * q) = 1 := inv_mul_cancel₀ hc3
      have hW' := congrArg (fun X => 𝔵⁻ (𝔵⁺ X)) hW0
      simp only [map_sub, map_smul, map_zero] at hW'
      linear_combination (norm := module) e1 • 𝔵⁺ (𝔵⁻ U) + e2 • 𝔵⁻ (𝔵⁺ U) +
        ((d : ℝ) + s + 2 + 2 * q)⁻¹ • hW' + e3 • 𝔵⁻ (𝔵⁺ V)

end TheoremThree

section TheoremThreeB

/-- The local step of Theorem 3 for odd `n = 2p + 1`. -/
private theorem local_odd (hm : 0 < m) {s d p : ℕ} (hsm : s ≤ m) {U V : CliffordPolynomial m}
    (hU : U ∈ hodgeDeRhamSubmodule m s d) (hV : V ∈ hodgeDeRhamSubmodule m s d)
    (hL : tsL m (𝔯 p (𝔵⁺ U)) + tsL m (𝔯 p (𝔵⁻ V)) = 0) :
    ∃ σ ∈ hodgeDeRhamSubmodule m s d,
      𝔯 p (𝔵⁺ U + 𝔵⁻ V) = 𝔯 p (polynomialPosition σ + polynomialRightPosition σ) := by
  rw [tsL_rOuter p hU, tsL_rInner p hV, dInner_rOuter p hU, dOuter_rInner p hV] at hL
  have hsR : (s : ℝ) ≤ m := by exact_mod_cast hsm
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rcases Nat.even_or_odd s with hse | hso
  · rw [hse.neg_one_pow] at hL
    have hbV : 𝔵⁻ V = 0 := by
      rcases p with _ | q
      · simp only [polynomialRadiusPower_zero, Nat.cast_zero, mul_zero, zero_smul,
          add_zero] at hL
        have h1 : ((d : ℝ) + s) • V = 0 := by linear_combination (norm := module) -(2 : ℝ)⁻¹ • hL
        by_cases h00 : s = 0 ∧ d = 0
        · obtain ⟨rfl, rfl⟩ := h00
          exact inner_eq_zero_of_grade_zero hV
        · have hne : (d : ℝ) + s ≠ 0 := by
            intro hc
            apply h00
            constructor
            · have : (s : ℝ) = 0 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
              exact_mod_cast this
            · have : (d : ℝ) = 0 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
              exact_mod_cast this
          rw [(smul_eq_zero.1 h1).resolve_left hne, map_zero]
      · rw [Nat.add_sub_cancel] at hL
        simp only [radiusPower_succ_eq] at hL
        have key : 𝔯 q (𝔵⁺ (𝔵⁻ (((d : ℝ) + s + 2 * q + 2) • V))) +
            𝔯 q (𝔵⁻ (𝔵⁺ (((d : ℝ) + s) • V))) = 0 := by
          simp only [map_smul, radiusPower_smul]
          push_cast at hL
          linear_combination (norm := module) (2 : ℝ)⁻¹ • hL
        obtain ⟨e1, -⟩ := eq_zero_of_rOuterInner_add hm (Submodule.smul_mem _ _ hV)
          (Submodule.smul_mem _ _ hV) q key
        have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        have e2 : 𝔵⁺ (𝔵⁻ V) = 0 := by
          rw [map_smul, map_smul] at e1
          exact (smul_eq_zero.1 e1).resolve_left (by positivity)
        by_cases h00 : s = 0 ∧ d = 0
        · obtain ⟨rfl, rfl⟩ := h00
          exact inner_eq_zero_of_grade_zero hV
        · rw [eq_zero_of_outer_inner hsm hV e2 h00, map_zero]
    refine ⟨(2 : ℝ)⁻¹ • U, Submodule.smul_mem _ _ hU, ?_⟩
    rw [block_odd_eq (form_of (Submodule.smul_mem _ _ hU : (2 : ℝ)⁻¹ • U ∈ _)).1 p,
      hse.neg_one_pow, hbV]
    congr 1
    simp only [map_smul]
    module
  · rw [hso.neg_one_pow] at hL
    have haU : 𝔵⁺ U = 0 := by
      rcases p with _ | q
      · simp only [polynomialRadiusPower_zero, Nat.cast_zero, mul_zero, zero_smul,
          add_zero] at hL
        have h1 : ((d : ℝ) - s + m) • U = 0 := by
          linear_combination (norm := module) -(2 : ℝ)⁻¹ • hL
        by_cases hm0 : s = m ∧ d = 0
        · obtain ⟨hs, hd0⟩ := hm0
          subst hd0
          rw [hs] at hU
          exact outer_eq_zero_of_grade_top hU
        · have hne : (d : ℝ) - s + m ≠ 0 := by
            intro hc
            apply hm0
            constructor
            · have : (s : ℝ) = m := by linarith
              exact_mod_cast this
            · have : (d : ℝ) = 0 := by linarith
              exact_mod_cast this
          rw [(smul_eq_zero.1 h1).resolve_left hne, map_zero]
      · rw [Nat.add_sub_cancel] at hL
        simp only [radiusPower_succ_eq] at hL
        have key : 𝔯 q (𝔵⁺ (𝔵⁻ (((d : ℝ) - s + m) • U))) +
            𝔯 q (𝔵⁻ (𝔵⁺ (((d : ℝ) - s + m + 2 * q + 2) • U))) = 0 := by
          simp only [map_smul, radiusPower_smul]
          push_cast at hL
          linear_combination (norm := module) (2 : ℝ)⁻¹ • hL
        obtain ⟨-, e1⟩ := eq_zero_of_rOuterInner_add hm (Submodule.smul_mem _ _ hU)
          (Submodule.smul_mem _ _ hU) q key
        have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        have e2 : 𝔵⁻ (𝔵⁺ U) = 0 := by
          rw [map_smul, map_smul] at e1
          refine (smul_eq_zero.1 e1).resolve_left ?_
          have : (0 : ℝ) < (d : ℝ) - s + m + 2 * q + 2 := by linarith
          exact this.ne'
        by_cases hm0 : s = m ∧ d = 0
        · obtain ⟨hs, hd0⟩ := hm0
          subst hd0
          rw [hs] at hU
          exact outer_eq_zero_of_grade_top hU
        · rw [eq_zero_of_inner_outer hsm hU e2 hm0, map_zero]
    refine ⟨(2 : ℝ)⁻¹ • V, Submodule.smul_mem _ _ hV, ?_⟩
    rw [block_odd_eq (form_of (Submodule.smul_mem _ _ hV : (2 : ℝ)⁻¹ • V ∈ _)).1 p,
      hso.neg_one_pow, haU]
    congr 1
    simp only [map_smul]
    module

private theorem wordTerm_eq_tsBlock (hm : 0 < m) {k : ℕ} {h : ℕ → CliffordPolynomial m}
    {U V : ℕ → ℕ → CliffordPolynomial m} (hh : ∀ s, h s ∈ hodgeDeRhamSubmodule m s k)
    (hU : ∀ j ≤ k, ∀ s, U j s ∈ hodgeDeRhamSubmodule m s j)
    (hV : ∀ j ≤ k, ∀ s, V j s ∈ hodgeDeRhamSubmodule m s j) {n s : ℕ} (hn : n ≤ k)
    (hsm : s ≤ m) (hL : tsL m (wordTerm k h U V n s) = 0) :
    ∃ σ ∈ hodgeDeRhamSubmodule m s (k - n), wordTerm k h U V n s = tsBlock m k n s σ := by
  have hU' := hU (k - n) (Nat.sub_le k n) s
  have hV' := hV (k - n) (Nat.sub_le k n) s
  by_cases h0 : n = 0
  · subst h0
    exact ⟨h s, by simpa using hh s, by simp [wordTerm, tsBlock]⟩
  unfold wordTerm at hL ⊢
  unfold tsBlock
  simp only [h0, ↓reduceIte] at hL ⊢
  by_cases he : Even n
  · simp only [he, ↓reduceIte] at hL ⊢
    obtain ⟨q, hq⟩ : ∃ q, n = 2 * q + 2 := ⟨n / 2 - 1, by obtain ⟨r, hr⟩ := he; omega⟩
    have h1 : n / 2 - 1 = q := by omega
    have h2 : n / 2 = q + 1 := by omega
    rw [h1] at hL ⊢
    rw [h2]
    rw [radiusPower_add, map_neg, map_add, neg_eq_zero] at hL
    obtain ⟨σ, hσ, e⟩ := local_even hm (k := k) (d := k - n) (q := q) (by omega) hsm hU' hV' hL
    rw [← hq] at e
    exact ⟨σ, hσ, e⟩
  · simp only [he, ↓reduceIte] at hL ⊢
    rw [radiusPower_add, map_add] at hL
    obtain ⟨σ, hσ, e⟩ := local_odd hm hsm hU' hV' hL
    exact ⟨σ, hσ, e⟩

/-- **[PSS17b, Theorem 3, p. 8]**, on the boundary: for `m ≥ 1`, a homogeneous polynomial `g` of
degree `k` with `∂ₓ g = g ∂ₓ` is `twoSidedAxialSum m k S`
(`S_k + ∑_{n odd} |x|ⁿ⁻¹(x S_{k−n} + S_{k−n} x) + ∑_{n ≥ 2 even} ∑_ℓ (λ_{n,ℓ}|x|ⁿ[S_{k−n}]_ℓ +
|x|ⁿ⁻² x [S_{k−n}]_ℓ x)`) for some `S_n ∈ M_l(n) ∩ M_r(n)`, `n ≤ k`. -/
theorem exists_eq_twoSidedAxialSum (hm : 0 < m) {k : ℕ} {g : CliffordPolynomial m}
    (hg : g ∈ homogeneousCliffordSubmodule m k)
    (hL : polynomialDirac g = polynomialRightDirac g) :
    ∃ S : ℕ → CliffordPolynomial m,
      (∀ n ≤ k, S n ∈ homogeneousTwoSidedMonogenicSubmodule m n) ∧ g = twoSidedAxialSum m k S := by
  obtain ⟨h, U, V, hh, hU, hV, rfl⟩ := exists_wordSum hm k g hg
  have hT : ∀ n ≤ k, ∀ s ≤ m, tsL m (wordTerm k h U V n s) = 0 := by
    refine eq_zero_of_sum_sum_mem_iso hm (tsL_wordTerm_mem hh hU hV) ?_
    have : tsL m (∑ n ∈ range (k + 1), ∑ s ∈ range (m + 1), wordTerm k h U V n s) = 0 := by
      rw [tsL_apply, hL, sub_self]
    simpa only [map_sum] using this
  have hσ := fun n (hn : n ≤ k) s (hs : s ≤ m) =>
    wordTerm_eq_tsBlock hm hh hU hV hn hs (hT n hn s hs)
  choose! σ hσmem hσeq using hσ
  refine ⟨fun j => ∑ s ∈ range (m + 1), σ (k - j) s, fun j hj => ?_, ?_⟩
  · refine Submodule.sum_mem _ fun s hs => mem_twoSided_of_mem_hodgeDeRham (s := s) ?_
    have := hσmem (k - j) (Nat.sub_le _ _) s (Nat.lt_succ_iff.1 (mem_range.1 hs))
    rwa [Nat.sub_sub_self hj] at this
  · rw [twoSidedAxialSum_eq_sum_tsBlock]
    refine sum_congr rfl fun n hn => sum_congr rfl fun s hs => ?_
    have hn' : n ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hn)
    have hs' : s ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hs)
    rw [hσeq n hn' s hs']
    congr 1
    rw [Nat.sub_sub_self hn', map_sum, sum_eq_single s]
    · exact (polyGradeProj_of_mem (form_of (hσmem n hn' s hs')).1).symm
    · intro t ht hts
      exact polyGradeProj_of_mem_of_ne (form_of (hσmem n hn' t
        (Nat.lt_succ_iff.1 (mem_range.1 ht)))).1 hts
    · intro hs''
      exact absurd hs hs''

end TheoremThreeB

/-! ### The axial polynomials (17) satisfy `∂ₓ g = g ∂ₓ` -/

section Axial

variable {d l : ℕ} {P : CliffordPolynomial m}

/-- A homogeneous monogenic `ℓ`-vector valued polynomial is an element of `H^ℓ_d`. -/
theorem mem_hodgeDeRhamSubmodule_iff_monogenic_grade :
    P ∈ hodgeDeRhamSubmodule m l d ↔
      P ∈ homogeneousMonogenicSubmodule m d ∧ polyGradeProj m l P = P := by
  rw [hodgeDeRhamSubmodule, Submodule.mem_inf]
  exact and_congr_right fun _ =>
    ⟨polyGradeProj_of_mem, fun h => h ▸ polyGradeProj_mem l P⟩

private theorem tsL_odd_eq_zero (hP : P ∈ hodgeDeRhamSubmodule m l d) (q : ℕ) :
    tsL m (𝔯 q (polynomialPosition P + polynomialRightPosition P)) = 0 := by
  rw [block_odd_eq (form_of hP).1, radiusPower_add, radiusPower_smul, radiusPower_smul, map_add,
    map_smul, map_smul, tsL_rOuter q hP, tsL_rInner q hP, smul_smul, smul_smul]
  have e : (1 + (-1 : ℝ) ^ l) * (1 - (-1 : ℝ) ^ l) = 0 := by
    rcases Nat.even_or_odd l with h | h
    · rw [h.neg_one_pow]; ring
    · rw [h.neg_one_pow]; ring
  rw [e, mul_comm, e, zero_smul, zero_smul, add_zero]

private theorem tsL_even_eq_zero (hP : P ∈ hodgeDeRhamSubmodule m l d) (q : ℕ) :
    tsL m ((-(((2 * d + 2 * (q + 1) + m : ℕ) : ℝ) - twoSidedMu m l) / (2 * ((q + 1 : ℕ) : ℝ))) •
      𝔯 (q + 1) P + 𝔯 q (polynomialPosition (polynomialRightPosition P))) = 0 := by
  rw [block_even_eq (form_of hP).1, radiusPower_sub, radiusPower_neg, radiusPower_smul,
    radiusPower_smul, map_sub, map_neg, map_smul, map_smul, tsL_rOuterInner q hP,
    tsL_rInnerOuter q hP, dOuter_rOuterInner q hP, dInner_rOuterInner q hP,
    dOuter_rInnerOuter q hP, dInner_rInnerOuter q hP]
  have hq : (2 * ((q + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rcases Nat.even_or_odd l with h | h
  · rw [h.neg_one_pow]
    have e : ((-(((2 * d + 2 * (q + 1) + m : ℕ) : ℝ) - twoSidedMu m l) / (2 * ((q + 1 : ℕ) : ℝ))) + 1)
        * ((d : ℝ) - l + m + 2 + 2 * q) - ((-(((2 * d + 2 * (q + 1) + m : ℕ) : ℝ) - twoSidedMu m l) /
        (2 * ((q + 1 : ℕ) : ℝ))) - 1) * ((d : ℝ) - l + m) = 0 := by
      rw [twoSidedMu, h.neg_one_pow]
      field_simp
      push_cast
      ring
    linear_combination (norm := module) (2 * e) • 𝔯 q (𝔵⁻ P)
  · rw [h.neg_one_pow]
    have e : ((-(((2 * d + 2 * (q + 1) + m : ℕ) : ℝ) - twoSidedMu m l) / (2 * ((q + 1 : ℕ) : ℝ))) + -1)
        * ((d : ℝ) + l) - ((-(((2 * d + 2 * (q + 1) + m : ℕ) : ℝ) - twoSidedMu m l) /
        (2 * ((q + 1 : ℕ) : ℝ))) - -1) * ((d : ℝ) + l + 2 + 2 * q) = 0 := by
      rw [twoSidedMu, h.neg_one_pow]
      field_simp
      push_cast
      ring
    linear_combination (norm := module) (-2 * e) • 𝔯 q (𝔵⁺ P)

/-- **The second family of (17) satisfies `∂ₓ g = g ∂ₓ`** [PSS17b, Corollary 1, p. 10]:
`|x|²ⁿ (x Pₖ,ₗ + Pₖ,ₗ x)` for a homogeneous monogenic `ℓ`-vector valued `Pₖ,ₗ`. -/
theorem polynomialDirac_twoSidedAxialOdd (hP : P ∈ homogeneousMonogenicSubmodule m d)
    (hl : polyGradeProj m l P = P) (n : ℕ) :
    polynomialDirac (twoSidedAxialOdd m n P) = polynomialRightDirac (twoSidedAxialOdd m n P) := by
  rw [← sub_eq_zero, ← tsL_apply, twoSidedAxialOdd, iterate_radiusSq]
  exact tsL_odd_eq_zero (mem_hodgeDeRhamSubmodule_iff_monogenic_grade.2 ⟨hP, hl⟩) n

/-- **The first family of (17) satisfies `∂ₓ g = g ∂ₓ`** [PSS17b, Corollary 1, p. 10]:
`αₙ,ₗ |x|²ⁿ Pₖ,ₗ + |x|²ⁿ⁻² x Pₖ,ₗ x`, `n ≥ 1`. -/
theorem polynomialDirac_twoSidedAxialEven (hP : P ∈ homogeneousMonogenicSubmodule m d)
    (hl : polyGradeProj m l P = P) {n : ℕ} (hn : 1 ≤ n) :
    polynomialDirac (twoSidedAxialEven m d l n P) =
      polynomialRightDirac (twoSidedAxialEven m d l n P) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  rw [← sub_eq_zero, ← tsL_apply, twoSidedAxialEven, iterate_radiusSq, iterate_radiusSq,
    Nat.add_sub_cancel]
  have := tsL_even_eq_zero (mem_hodgeDeRhamSubmodule_iff_monogenic_grade.2 ⟨hP, hl⟩) q
  push_cast at this ⊢
  exact this

end Axial

/-! ### The polynomials (17) span -/

/-- **The boundary values of the axial two-sided monogenic polynomials of [PSS17b, Corollary 1,
p. 10]**: `Pₖ,ₗ`, `αₙ,ₗ |x|²ⁿ Pₖ,ₗ + |x|²ⁿ⁻² x Pₖ,ₗ x` (`n ≥ 1`) and `|x|²ⁿ (x Pₖ,ₗ + Pₖ,ₗ x)`, for
`Pₖ,ₗ` homogeneous left monogenic with `ℓ`-vector values. -/
def twoSidedAxialPolynomials (m : ℕ) : Set (CliffordPolynomial m) :=
  {g | ∃ d l : ℕ, ∃ P ∈ homogeneousMonogenicSubmodule m d, polyGradeProj m l P = P ∧
    (g = P ∨ (∃ n, 1 ≤ n ∧ g = twoSidedAxialEven m d l n P) ∨ ∃ n, g = twoSidedAxialOdd m n P)}

/-- `twoSidedAxialSum m k S` is a finite sum of polynomials (17). -/
theorem twoSidedAxialSum_mem_span {k : ℕ} {S : ℕ → CliffordPolynomial m}
    (hS : ∀ n ≤ k, S n ∈ homogeneousTwoSidedMonogenicSubmodule m n) :
    twoSidedAxialSum m k S ∈ Submodule.span ℝ (twoSidedAxialPolynomials m) := by
  rw [twoSidedAxialSum_eq_sum_tsBlock]
  refine Submodule.sum_mem _ fun n hn => Submodule.sum_mem _ fun l _ => Submodule.subset_span ?_
  have hn' : n ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hn)
  obtain ⟨hP, hl⟩ := mem_hodgeDeRhamSubmodule_iff_monogenic_grade.1
    (polyGradeProj_mem_hodgeDeRham_of_twoSided (s := l) (hS (k - n) (Nat.sub_le k n)))
  refine ⟨k - n, l, _, hP, hl, ?_⟩
  unfold tsBlock
  by_cases h0 : n = 0
  · exact Or.inl (by simp [h0])
  · simp only [h0, ↓reduceIte]
    by_cases he : Even n
    · simp only [he, ↓reduceIte]
      obtain ⟨r, hr⟩ := he
      refine Or.inr (Or.inl ⟨n / 2, by omega, ?_⟩)
      rw [twoSidedAxialEven, iterate_radiusSq, iterate_radiusSq]
      congr 2
      rw [twoSidedLambda]
      have h2 : n / 2 = r := by omega
      rw [h2, hr, Nat.cast_sub (by omega)]
      push_cast
      ring
    · simp only [he, ↓reduceIte]
      exact Or.inr (Or.inr ⟨n / 2, by rw [twoSidedAxialOdd, iterate_radiusSq]⟩)

/-- An element of `H^s_j` is two-sided monogenic ([PSS17b, p. 4]). -/
theorem mem_homogeneousTwoSidedMonogenicSubmodule_of_mem_hodgeDeRham {s j : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ hodgeDeRhamSubmodule m s j) :
    P ∈ homogeneousTwoSidedMonogenicSubmodule m j :=
  mem_twoSided_of_mem_hodgeDeRham hP

/-! ### The Dirac operator on the four blocks -/

section BlockDirac

/-- `(|x|²)^[n] P = r^{2n} P`. -/
theorem polynomialRadiusSq_iterate (n : ℕ) (P : CliffordPolynomial m) :
    polynomialRadiusSq^[n] P = polynomialRadiusPower n P :=
  iterate_radiusSq n P

variable {s d : ℕ} {h : CliffordPolynomial m}

private theorem two_mul_radiusPower_pred_sum (p : ℕ) (h : CliffordPolynomial m) :
    (2 * (p : ℝ)) • 𝔯 (p - 1) (𝔵⁺ (𝔵⁻ h)) + (2 * (p : ℝ)) • 𝔯 (p - 1) (𝔵⁻ (𝔵⁺ h)) =
      -((2 * (p : ℝ)) • 𝔯 p h) := by
  have e : 𝔵⁺ (𝔵⁻ h) + 𝔵⁻ (𝔵⁺ h) = -polynomialRadiusSq h := by
    rw [polynomialRadiusSq_eq_neg_outer_inner, neg_neg]
  rw [← smul_add, ← radiusPower_add, e, radiusPower_neg, smul_neg,
    show (2 * (p : ℝ)) = (p : ℝ) * 2 from mul_comm _ _, smul_radiusPower_pred]

/-- **[PSS17b, (11), p. 6]**, polynomial form: `∂ₓ(|x|^{2p} P) = 2p |x|^{2p−2} x P` for
`P ∈ H^s_d`. -/
theorem polynomialDirac_radiusPower_of_mem_hodgeDeRham (p : ℕ)
    (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    polynomialDirac (polynomialRadiusPower p h) =
      (2 * (p : ℝ)) • polynomialRadiusPower (p - 1) (polynomialPosition h) := by
  rw [polynomialDirac_eq_diracOuterOn_add_diracInnerOn, diracOuterOn_radiusPower p (form_of hh),
    diracInnerOn_radiusPower p (form_of hh), dOuter_h hh, dInner_h hh, position_eq,
    radiusPower_add, polynomialRadiusPower_zero_value, zero_add, zero_add, smul_add]

/-- **[PSS17b, (12), p. 6]**: `∂ₓ(|x|^{2p} x P) = −(2p + 2d + m) |x|^{2p} P`. -/
theorem polynomialDirac_radiusPower_position_of_mem_hodgeDeRham (p : ℕ)
    (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    polynomialDirac (polynomialRadiusPower p (polynomialPosition h)) =
      -((2 * (p : ℝ) + 2 * d + m) • polynomialRadiusPower p h) := by
  rw [polynomialDirac_eq_diracOuterOn_add_diracInnerOn, position_eq, radiusPower_add, map_add,
    map_add, dOuter_rOuter p hh, dInner_rInner p hh, dInner_rOuter p hh, dOuter_rInner p hh]
  linear_combination (norm := module) two_mul_radiusPower_pred_sum p h

/-- **[PSS17b, (13), p. 6]**: `∂ₓ(|x|^{2p} P x) = 2p |x|^{2p−2} x P x + μₛ |x|^{2p} P`. -/
theorem polynomialDirac_radiusPower_rightPosition_of_mem_hodgeDeRham (p : ℕ)
    (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    polynomialDirac (polynomialRadiusPower p (polynomialRightPosition h)) =
      (2 * (p : ℝ)) • polynomialRadiusPower (p - 1)
          (polynomialPosition (polynomialRightPosition h)) +
        twoSidedMu m s • polynomialRadiusPower p h := by
  rw [polynomialDirac_eq_diracOuterOn_add_diracInnerOn, rightPosition_of_mem_grade (form_of hh).1,
    position_eq]
  simp only [map_smul, map_sub, positionOuterOn_positionOuterOn_apply,
    positionInnerOn_positionInnerOn_apply, radiusPower_smul, radiusPower_sub, radiusPower_add,
    dOuter_rOuter p hh, dInner_rInner p hh, dInner_rOuter p hh, dOuter_rInner p hh, twoSidedMu,
    zero_sub, sub_zero, radiusPower_neg]
  module

/-- **[PSS17b, (14), p. 6]**: `∂ₓ(|x|^{2p} x P x) = −(2p + 2d + m + 2)|x|^{2p} P x −
μₛ |x|^{2p} x P`. -/
theorem polynomialDirac_radiusPower_position_rightPosition_of_mem_hodgeDeRham (p : ℕ)
    (hh : h ∈ hodgeDeRhamSubmodule m s d) :
    polynomialDirac (polynomialRadiusPower p (polynomialPosition (polynomialRightPosition h))) =
      -((2 * (p : ℝ) + 2 * d + m + 2) • polynomialRadiusPower p (polynomialRightPosition h)) -
        twoSidedMu m s • polynomialRadiusPower p (polynomialPosition h) := by
  rw [polynomialDirac_eq_diracOuterOn_add_diracInnerOn, rightPosition_of_mem_grade (form_of hh).1,
    position_eq, position_eq]
  simp only [map_smul, map_sub, map_add, positionOuterOn_positionOuterOn_apply,
    positionInnerOn_positionInnerOn_apply, radiusPower_smul, radiusPower_sub, radiusPower_add,
    dOuter_rOuterInner p hh, dInner_rOuterInner p hh, dOuter_rInnerOuter p hh,
    dInner_rInnerOuter p hh, twoSidedMu, zero_sub, sub_zero, radiusPower_neg, map_neg]
  module

end BlockDirac

end CliffordAnalysis
