/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.GeneralizedMoisilTheodoresco

/-!
# Harmonic forms: the four pieces `H ⊕ U ⊕ V ⊕ W`

[DLS11, Lemma 3, Theorem 3, pp. 7–9], after [Hom01], in `ℝ^m` with values in `Cl_{0,m}`: forms of
degree `s` are the `Cl^s_m`-valued polynomials, `d = ∂^+` and `d* = ∂^−` (`diracOuterOn univ`,
`diracInnerOn univ`), `dd* + d*d = −Δ`, `x ∧` and `x ·` are `positionOuterOn univ`,
`positionInnerOn univ`, and `|x|² = −(x ∧ x · + x · x ∧)`.

* `formPolynomials m s k = P^s_k`, `harmonicFormSubmodule m s k = Ker^s_k Δ`,
  `formKernel m s k T = Ker^s_k T` (the `P ∈ P^s_k` with `TP = 0`);
* `hodgeUSubmodule m s k = U^s_k = x ∧ H^{s−1}_{k−1}`, `hodgeVSubmodule m s k = V^s_k =
  x · H^{s+1}_{k−1}` and `hodgeWSubmodule m s k = W^s_k = w(H^s_{k−2})`, with
  `w(h) = (k + m − s) x ∧ (x · h) − (k + s) x · (x ∧ h)` on `H^s_k` (`hodgeWMap`), the harmonic
  combination of `x ∧ (x · h)` and `|x|² h`;
* `hodge_decomposition` — **[DLS11, Lemma 3]**: `Ker^s_k Δ = H^s_k ⊕ U^s_k ⊕ V^s_k ⊕ W^s_k`;
  `hodgeUEquiv`, `hodgeVEquiv`, `hodgeWEquiv` — `U^s_k ≅ H^{s−1}_{k−1}` (`1 ≤ s`, `k ≥ 1`),
  `V^s_k ≅ H^{s+1}_{k−1}` (`k ≥ 1`), `W^s_k ≅ H^s_{k−2}` (`1 ≤ s ≤ m − 1`, `k ≥ 2`), and the zero
  cases `U^0_k = 0`, `V^m_k = 0`, `W^0_k = W^m_k = 0`;
* `formKernel_dd_eq`, `formKernel_dd'_eq` — `Ker^s_k dd* = Ker^s_k d* ⊕ U^s_k` and
  `Ker^s_k d*d = Ker^s_k d ⊕ V^s_k` (the proof of [DLS11, Theorem 3]), and **Theorem 3** (c), (d):
  `Ker dd* ∩ Ker d = H ⊕ U`, `Ker d*d ∩ Ker d* = H ⊕ V`, `Ker dd* ∩ Ker d*d = H ⊕ U ⊕ V`.

## The argument

Everything is the homotopy formulas `d(x · P) + x · dP = −(k + s)P`,
`d*(x ∧ P) + x ∧ d*P = −(k + m − s)P` on `P^s_k` (`Spherical/HodgeDeRhamPoincare.lean`) with
`d(x ∧ ·) = −x ∧ d`, `d*(x · ·) = −x · d*`.  On `H^s_k`: `d*(x ∧ h) = −(k + m − s)h`,
`d(x · h) = −(k + s)h`, `dd*(w h) = (k + s)(k + m − s)(2k + m + 2)h`.  For a harmonic `P`,
`dd*P ∈ H^s_{k−2}` fixes the `W`-part, then `d*` and `d` of the rest are in `H^{s−1}_{k−1}`,
`H^{s+1}_{k−1}` and fix the `U`- and `V`-parts; applying `dd*`, `d*`, `d` in turn to a vanishing sum
gives uniqueness.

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

/-! ### The spaces `P^s_k`, `Ker^s_k Δ`, `Ker^s_k T` -/

/-- **`P^s_k`**: the `Cl^s_m`-valued polynomials homogeneous of degree `k`, the polynomial
`s`-forms of homogeneity `k`. -/
def formPolynomials (m s k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  gradePolynomials m s ⊓ (homogeneousCliffordSubmodule m k).restrictScalars ℝ

private theorem mem_formPolynomials {s k : ℕ} {P : CliffordPolynomial m} :
    P ∈ formPolynomials m s k ↔ P ∈ gradePolynomials m s ∧ P ∈ homogeneousCliffordSubmodule m k :=
  Iff.rfl

/-- **`Ker^s_k Δ`**: the harmonic polynomial `s`-forms of homogeneity `k`. -/
def harmonicFormSubmodule (m s k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  gradePolynomials m s ⊓ homogeneousHarmonicSubmodule m k

theorem mem_harmonicFormSubmodule {s k : ℕ} {P : CliffordPolynomial m} :
    P ∈ harmonicFormSubmodule m s k ↔
      P ∈ formPolynomials m s k ∧ polynomialLaplacian P = 0 := by
  rw [harmonicFormSubmodule, Submodule.mem_inf, mem_homogeneousHarmonicSubmodule,
    mem_formPolynomials, PolynomialHarmonic, and_assoc]

/-- **`Ker^s_k T`**: the `P ∈ P^s_k` with `TP = 0`. -/
def formKernel (m s k : ℕ) (T : Module.End ℝ (CliffordPolynomial m)) :
    Submodule ℝ (CliffordPolynomial m) :=
  formPolynomials m s k ⊓ LinearMap.ker T

theorem mem_formKernel {s k : ℕ} {T : Module.End ℝ (CliffordPolynomial m)}
    {P : CliffordPolynomial m} : P ∈ formKernel m s k T ↔ P ∈ formPolynomials m s k ∧ T P = 0 :=
  Iff.rfl

theorem mem_hodgeDeRham_iff_form {s k : ℕ} {P : CliffordPolynomial m} :
    P ∈ hodgeDeRhamSubmodule m s k ↔ P ∈ formPolynomials m s k ∧ 𝔡⁺ P = 0 ∧ 𝔡⁻ P = 0 := by
  rw [mem_hodgeDeRhamSubmodule_iff, mem_formPolynomials]
  tauto

theorem hodgeDeRham_le_formPolynomials (s k : ℕ) :
    hodgeDeRhamSubmodule m s k ≤ formPolynomials m s k := fun _ hP =>
  (mem_hodgeDeRham_iff_form.1 hP).1

theorem hodgeDeRham_le_harmonicForm (s k : ℕ) :
    hodgeDeRhamSubmodule m s k ≤ harmonicFormSubmodule m s k := fun P hP => by
  obtain ⟨hP, hd, hδ⟩ := mem_hodgeDeRham_iff_form.1 hP
  refine mem_harmonicFormSubmodule.2 ⟨hP, ?_⟩
  have h := diracOuter_diracInner_add P
  rw [hd, hδ, map_zero, map_zero, add_zero, eq_comm, neg_eq_zero] at h
  exact h

/-! ### Membership of the images -/

section Mem

variable {s k : ℕ} {P : CliffordPolynomial m}

theorem diracOuterOn_mem_form (hP : P ∈ formPolynomials m s k) :
    𝔡⁺ P ∈ formPolynomials m (s + 1) (k - 1) :=
  ⟨diracOuterOn_mem_gradePolynomials _ hP.1, diracOuterOn_mem_homogeneous _ hP.2⟩

theorem diracInnerOn_mem_form (hP : P ∈ formPolynomials m s k) :
    𝔡⁻ P ∈ formPolynomials m (s - 1) (k - 1) :=
  ⟨diracInnerOn_mem_gradePolynomials _ hP.1, diracInnerOn_mem_homogeneous _ hP.2⟩

theorem positionOuterOn_mem_form (hP : P ∈ formPolynomials m s k) :
    𝔵⁺ P ∈ formPolynomials m (s + 1) (k + 1) :=
  ⟨positionOuterOn_mem_gradePolynomials _ hP.1, positionOuterOn_mem_homogeneous _ hP.2⟩

theorem positionInnerOn_mem_form (hP : P ∈ formPolynomials m s k) :
    𝔵⁻ P ∈ formPolynomials m (s - 1) (k + 1) :=
  ⟨positionInnerOn_mem_gradePolynomials _ hP.1, positionInnerOn_mem_homogeneous _ hP.2⟩

end Mem

/-- There are no `s`-vectors for `s > m`. -/
theorem eq_zero_of_mem_gradePolynomials_of_lt {s : ℕ} (hs : m < s) {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : P = 0 := by
  have hF : cliffordCoordFilter (fun A : Finset (Fin m) => A.card = s) = 0 := by
    apply (euclideanCliffordBasis m).ext
    intro B
    rw [euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial, LinearMap.zero_apply,
      ite_eq_right_iff]
    intro hB
    have := card_le_univ B
    rw [Fintype.card_fin] at this
    omega
  rw [gradePolynomials, mem_coordFilterPolynomials, hF, polyCoeffMap_zero] at hP
  exact hP.symm

/-! ### Operator identities -/

/-- `d(x ∧ Q) = −x ∧ dQ`. -/
theorem diracOuterOn_positionOuterOn (Q : CliffordPolynomial m) :
    𝔡⁺ (𝔵⁺ Q) = -𝔵⁺ (𝔡⁺ Q) := by
  have h := congrArg (fun T => T Q) (diracOuterOn_mul_positionOuterOn (univ : Finset (Fin m)))
  simpa only [mul_apply_eq_comp, coeffOuter_mul_self, sum_const_zero, zero_smul, add_zero,
    LinearMap.sub_apply, LinearMap.zero_apply, zero_sub] using h

/-- `d*(x · Q) = −x · d*Q`. -/
theorem diracInnerOn_positionInnerOn (Q : CliffordPolynomial m) :
    𝔡⁻ (𝔵⁻ Q) = -𝔵⁻ (𝔡⁻ Q) := by
  have h := congrArg (fun T => T Q) (diracInnerOn_mul_positionInnerOn (univ : Finset (Fin m)))
  simpa only [mul_apply_eq_comp, coeffInner_mul_self, sum_const_zero, zero_smul, add_zero,
    LinearMap.sub_apply, LinearMap.zero_apply, zero_sub] using h

/-- `|x|² P = −(x ∧ (x · P) + x · (x ∧ P))`. -/
theorem polynomialRadiusSq_eq_neg_outer_inner (P : CliffordPolynomial m) :
    polynomialRadiusSq P = -(𝔵⁺ (𝔵⁻ P) + 𝔵⁻ (𝔵⁺ P)) := by
  rw [polynomialRadiusSq_apply, ← positionOuterOn_add_positionInnerOn (polynomialPosition P),
    ← positionOuterOn_add_positionInnerOn P, map_add, map_add, positionOuterOn_positionOuterOn_apply,
    positionInnerOn_positionInnerOn_apply]
  abel

section Homotopy

variable {s k : ℕ} {P : CliffordPolynomial m}

/-- `d(x · P) = −(k + s)P − x · dP` on `P^s_k`. -/
theorem diracOuterOn_positionInnerOn (hP : P ∈ formPolynomials m s k) :
    𝔡⁺ (𝔵⁻ P) = (-((k : ℝ) + s)) • P - 𝔵⁻ (𝔡⁺ P) := by
  rw [← diracOuter_positionInner_add hP.1 hP.2]
  abel

/-- `d*(x ∧ P) = −(k + m − s)P − x ∧ d*P` on `P^s_k`. -/
theorem diracInnerOn_positionOuterOn (hP : P ∈ formPolynomials m s k) :
    𝔡⁻ (𝔵⁺ P) = (-((k : ℝ) + m - s)) • P - 𝔵⁺ (𝔡⁻ P) := by
  rw [← diracInner_positionOuter_add hP.1 hP.2]
  abel

/-- `d*(x ∧ (x · P)) = −(k + m − s + 2) x · P + x ∧ (x · d*P)` on `P^s_k`. -/
theorem diracInnerOn_positionOuterOn_positionInnerOn (hP : P ∈ formPolynomials m s k) :
    𝔡⁻ (𝔵⁺ (𝔵⁻ P)) = (-((k : ℝ) + m - s + 2)) • 𝔵⁻ P + 𝔵⁺ (𝔵⁻ (𝔡⁻ P)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [positionInnerOn_of_mem_grade_zero hP.1, diracInnerOn_of_mem_grade_zero _ hP.1, map_zero,
      map_zero, map_zero, map_zero, smul_zero, add_zero]
  rw [diracInnerOn_positionOuterOn (positionInnerOn_mem_form hP), diracInnerOn_positionInnerOn,
    map_neg, Nat.cast_sub hs, Nat.cast_add, Nat.cast_one]
  rw [sub_neg_eq_add]
  congr 2
  ring

/-- `d(x · (x ∧ P)) = −(k + s + 2) x ∧ P + x · (x ∧ dP)` on `P^s_k`. -/
theorem diracOuterOn_positionInnerOn_positionOuterOn (hP : P ∈ formPolynomials m s k) :
    𝔡⁺ (𝔵⁻ (𝔵⁺ P)) = (-((k : ℝ) + s + 2)) • 𝔵⁺ P + 𝔵⁻ (𝔵⁺ (𝔡⁺ P)) := by
  rw [diracOuterOn_positionInnerOn (positionOuterOn_mem_form hP), diracOuterOn_positionOuterOn,
    map_neg, sub_neg_eq_add]
  push_cast
  congr 2
  ring

end Homotopy

/-! ### The pieces `U`, `V`, `W` -/

/-- **`w(h) = (k + m − s) x ∧ (x · h) − (k + s) x · (x ∧ h)`** for `h ∈ H^s_k`:
`= (2k + m) x ∧ (x · h) + (k + s)|x|² h`, the harmonic combination. -/
def hodgeWMap (m s k : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  ((k : ℝ) + m - s) • (positionOuterOn (univ : Finset (Fin m)) * positionInnerOn univ) -
    ((k : ℝ) + s) • (positionInnerOn (univ : Finset (Fin m)) * positionOuterOn univ)

theorem hodgeWMap_apply (s k : ℕ) (P : CliffordPolynomial m) :
    hodgeWMap m s k P = ((k : ℝ) + m - s) • 𝔵⁺ (𝔵⁻ P) - ((k : ℝ) + s) • 𝔵⁻ (𝔵⁺ P) :=
  rfl

/-- `w(h) = (2k + m) x ∧ (x · h) + (k + s)|x|² h`. -/
theorem hodgeWMap_eq_radiusSq (s k : ℕ) (P : CliffordPolynomial m) :
    hodgeWMap m s k P = (2 * (k : ℝ) + m) • 𝔵⁺ (𝔵⁻ P) + ((k : ℝ) + s) • polynomialRadiusSq P := by
  rw [hodgeWMap_apply, polynomialRadiusSq_eq_neg_outer_inner]
  module

/-- **`U^s_k = x ∧ H^{s−1}_{k−1}`** (`s, k ≥ 1`; else `0`). -/
def hodgeUSubmodule (m s k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  if 1 ≤ s ∧ 1 ≤ k then (hodgeDeRhamSubmodule m (s - 1) (k - 1)).map (positionOuterOn (univ : Finset (Fin m))) else ⊥

/-- **`V^s_k = x · H^{s+1}_{k−1}`** (`k ≥ 1`; else `0`). -/
def hodgeVSubmodule (m s k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  if 1 ≤ k then (hodgeDeRhamSubmodule m (s + 1) (k - 1)).map (positionInnerOn (univ : Finset (Fin m))) else ⊥

/-- **`W^s_k = w(H^s_{k−2})`** (`k ≥ 2`; else `0`). -/
def hodgeWSubmodule (m s k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  if 2 ≤ k then (hodgeDeRhamSubmodule m s (k - 2)).map (hodgeWMap m s (k - 2)) else ⊥

theorem hodgeUSubmodule_succ (s k : ℕ) :
    hodgeUSubmodule m (s + 1) (k + 1) = (hodgeDeRhamSubmodule m s k).map 𝔵⁺ := by
  rw [hodgeUSubmodule, ite_eq_left ⟨by omega, by omega⟩]
  rfl

theorem hodgeUSubmodule_zero_left (k : ℕ) : hodgeUSubmodule m 0 k = ⊥ := by
  rw [hodgeUSubmodule, ite_eq_right (by omega)]

theorem hodgeUSubmodule_zero_right (s : ℕ) : hodgeUSubmodule m s 0 = ⊥ := by
  rw [hodgeUSubmodule, ite_eq_right (by omega)]

theorem hodgeVSubmodule_succ (s k : ℕ) :
    hodgeVSubmodule m s (k + 1) = (hodgeDeRhamSubmodule m (s + 1) k).map 𝔵⁻ := by
  rw [hodgeVSubmodule, ite_eq_left (by omega)]
  rfl

theorem hodgeVSubmodule_zero (s : ℕ) : hodgeVSubmodule m s 0 = ⊥ := by
  rw [hodgeVSubmodule, ite_eq_right (by omega)]

theorem hodgeWSubmodule_add_two (s k : ℕ) :
    hodgeWSubmodule m s (k + 2) = (hodgeDeRhamSubmodule m s k).map (hodgeWMap m s k) := by
  rw [hodgeWSubmodule, ite_eq_left (by omega)]
  rfl

theorem hodgeWSubmodule_of_lt {s k : ℕ} (hk : k < 2) : hodgeWSubmodule m s k = ⊥ := by
  rw [hodgeWSubmodule, ite_eq_right (by omega)]

/-! ### `d`, `d*` on the pieces -/

section Pieces

variable {s k : ℕ} {h : CliffordPolynomial m}

/-- On `H^s_k`: `d(x ∧ h) = 0`. -/
theorem diracOuterOn_positionOuterOn_of_mem (hh : h ∈ hodgeDeRhamSubmodule m s k) :
    𝔡⁺ (𝔵⁺ h) = 0 := by
  rw [diracOuterOn_positionOuterOn, (mem_hodgeDeRham_iff_form.1 hh).2.1, map_zero, neg_zero]

/-- On `H^s_k`: `d*(x ∧ h) = −(k + m − s)h`. -/
theorem diracInnerOn_positionOuterOn_of_mem (hh : h ∈ hodgeDeRhamSubmodule m s k) :
    𝔡⁻ (𝔵⁺ h) = (-((k : ℝ) + m - s)) • h := by
  obtain ⟨hP, -, hδ⟩ := mem_hodgeDeRham_iff_form.1 hh
  rw [diracInnerOn_positionOuterOn hP, hδ, map_zero, sub_zero]

/-- On `H^s_k`: `d*(x · h) = 0`. -/
theorem diracInnerOn_positionInnerOn_of_mem (hh : h ∈ hodgeDeRhamSubmodule m s k) :
    𝔡⁻ (𝔵⁻ h) = 0 := by
  rw [diracInnerOn_positionInnerOn, (mem_hodgeDeRham_iff_form.1 hh).2.2, map_zero, neg_zero]

/-- On `H^s_k`: `d(x · h) = −(k + s)h`. -/
theorem diracOuterOn_positionInnerOn_of_mem (hh : h ∈ hodgeDeRhamSubmodule m s k) :
    𝔡⁺ (𝔵⁻ h) = (-((k : ℝ) + s)) • h := by
  obtain ⟨hP, hd, -⟩ := mem_hodgeDeRham_iff_form.1 hh
  rw [diracOuterOn_positionInnerOn hP, hd, map_zero, sub_zero]

/-- On `H^s_k`: `d(w h) = (k + s)(2k + m + 2) x ∧ h`. -/
theorem diracOuterOn_hodgeWMap (hh : h ∈ hodgeDeRhamSubmodule m s k) :
    𝔡⁺ (hodgeWMap m s k h) = (((k : ℝ) + s) * (2 * k + m + 2)) • 𝔵⁺ h := by
  obtain ⟨hP, hd, -⟩ := mem_hodgeDeRham_iff_form.1 hh
  rw [hodgeWMap_apply, map_sub, map_smul, map_smul, diracOuterOn_positionOuterOn,
    diracOuterOn_positionInnerOn_of_mem hh, diracOuterOn_positionInnerOn_positionOuterOn hP, hd]
  simp only [map_zero, add_zero, map_smul]
  module

/-- On `H^s_k`: `d*(w h) = −(k + m − s)(2k + m + 2) x · h`. -/
theorem diracInnerOn_hodgeWMap (hh : h ∈ hodgeDeRhamSubmodule m s k) :
    𝔡⁻ (hodgeWMap m s k h) = (-(((k : ℝ) + m - s) * (2 * k + m + 2))) • 𝔵⁻ h := by
  obtain ⟨hP, -, hδ⟩ := mem_hodgeDeRham_iff_form.1 hh
  rw [hodgeWMap_apply, map_sub, map_smul, map_smul, diracInnerOn_positionInnerOn,
    diracInnerOn_positionOuterOn_of_mem hh, diracInnerOn_positionOuterOn_positionInnerOn hP, hδ]
  simp only [map_zero, add_zero, map_smul]
  module

/-- On `H^s_k`: `dd*(w h) = (k + s)(k + m − s)(2k + m + 2) h`. -/
theorem diracOuterOn_diracInnerOn_hodgeWMap (hh : h ∈ hodgeDeRhamSubmodule m s k) :
    𝔡⁺ (𝔡⁻ (hodgeWMap m s k h)) =
      (((k : ℝ) + s) * ((k : ℝ) + m - s) * (2 * k + m + 2)) • h := by
  rw [diracInnerOn_hodgeWMap hh, map_smul, diracOuterOn_positionInnerOn_of_mem hh, smul_smul]
  congr 1
  ring

/-- On `H^s_k`: `d*d(w h) = −(k + s)(k + m − s)(2k + m + 2) h`. -/
theorem diracInnerOn_diracOuterOn_hodgeWMap (hh : h ∈ hodgeDeRhamSubmodule m s k) :
    𝔡⁻ (𝔡⁺ (hodgeWMap m s k h)) =
      (-(((k : ℝ) + s) * ((k : ℝ) + m - s) * (2 * k + m + 2))) • h := by
  rw [diracOuterOn_hodgeWMap hh, map_smul, diracInnerOn_positionOuterOn_of_mem hh, smul_smul]
  congr 1
  ring

theorem hodgeWMap_mem_form (hh : h ∈ hodgeDeRhamSubmodule m s k) :
    hodgeWMap m s k h ∈ formPolynomials m s (k + 2) := by
  have hP := hodgeDeRham_le_formPolynomials s k hh
  rw [hodgeWMap_apply]
  refine sub_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [positionInnerOn_of_mem_grade_zero hP.1, map_zero]
      exact zero_mem _
    obtain ⟨h1, h2⟩ := positionOuterOn_mem_form (positionInnerOn_mem_form hP)
    rw [Nat.sub_add_cancel hs] at h1
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := positionInnerOn_mem_form (positionOuterOn_mem_form hP)
    rw [Nat.add_sub_cancel] at h1
    exact ⟨h1, h2⟩

/-- `w(h) = 0` for `h ∈ H^0_k` and `h ∈ H^m_k`: the cases `W^0 = W^m = 0`. -/
theorem hodgeWMap_eq_zero_of_mem {k : ℕ} (hs : s = 0 ∨ s = m)
    (hh : h ∈ hodgeDeRhamSubmodule m s k) : hodgeWMap m s k h = 0 := by
  have hP := hodgeDeRham_le_formPolynomials s k hh
  rcases hs with rfl | rfl
  · rw [hodgeWMap_apply, positionInnerOn_of_mem_grade_zero hP.1, map_zero, smul_zero, zero_sub,
      neg_eq_zero, Nat.cast_zero, add_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.cast_zero, zero_smul]
    · rw [eq_zero_of_diracOuterOn_eq_zero_of_grade_zero hk.ne' hP.1 hP.2
        (mem_hodgeDeRham_iff_form.1 hh).2.1, map_zero, map_zero, smul_zero]
  · rw [hodgeWMap_apply, positionOuterOn_of_mem_grade_top hP.1, map_zero, smul_zero, sub_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.cast_zero, zero_add, sub_self, zero_smul]
    · rw [eq_zero_of_diracInnerOn_eq_zero_of_grade_top hk.ne' hP.1 hP.2
        (mem_hodgeDeRham_iff_form.1 hh).2.2, map_zero, map_zero, smul_zero]

end Pieces

/-! ### The pieces are harmonic -/

private theorem polynomialLaplacian_eq_neg (P : CliffordPolynomial m) :
    polynomialLaplacian P = -(𝔡⁺ (𝔡⁻ P) + 𝔡⁻ (𝔡⁺ P)) := by
  rw [diracOuter_diracInner_add, neg_neg]

theorem hodgeUSubmodule_le (s k : ℕ) : hodgeUSubmodule m s k ≤ harmonicFormSubmodule m s k := by
  unfold hodgeUSubmodule
  split_ifs with h
  · rintro _ ⟨a, ha, rfl⟩
    have hP := hodgeDeRham_le_formPolynomials _ _ ha
    refine mem_harmonicFormSubmodule.2 ⟨?_, ?_⟩
    · have := positionOuterOn_mem_form hP
      rwa [Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2] at this
    · rw [polynomialLaplacian_eq_neg, diracOuterOn_positionOuterOn_of_mem ha,
        diracInnerOn_positionOuterOn_of_mem ha, map_smul,
        (mem_hodgeDeRham_iff_form.1 ha).2.1, map_zero, smul_zero, add_zero, neg_zero]
  · exact bot_le

theorem hodgeVSubmodule_le (s k : ℕ) : hodgeVSubmodule m s k ≤ harmonicFormSubmodule m s k := by
  unfold hodgeVSubmodule
  split_ifs with h
  · rintro _ ⟨a, ha, rfl⟩
    have hP := hodgeDeRham_le_formPolynomials _ _ ha
    refine mem_harmonicFormSubmodule.2 ⟨?_, ?_⟩
    · have := positionInnerOn_mem_form hP
      rwa [Nat.add_sub_cancel, Nat.sub_add_cancel h] at this
    · rw [polynomialLaplacian_eq_neg, diracInnerOn_positionInnerOn_of_mem ha,
        diracOuterOn_positionInnerOn_of_mem ha, map_smul,
        (mem_hodgeDeRham_iff_form.1 ha).2.2, map_zero, smul_zero, zero_add, neg_zero]
  · exact bot_le

theorem hodgeWSubmodule_le (s k : ℕ) : hodgeWSubmodule m s k ≤ harmonicFormSubmodule m s k := by
  unfold hodgeWSubmodule
  split_ifs with h
  · rintro _ ⟨a, ha, rfl⟩
    refine mem_harmonicFormSubmodule.2 ⟨?_, ?_⟩
    · have := hodgeWMap_mem_form ha
      rwa [Nat.sub_add_cancel h] at this
    · rw [polynomialLaplacian_eq_neg, diracOuterOn_diracInnerOn_hodgeWMap ha,
        diracInnerOn_diracOuterOn_hodgeWMap ha]
      module
  · exact bot_le

/-! ### Lemma 3: the decomposition -/

section Decomposition

variable {s k : ℕ}

/-- A `P ∈ P^s_k` with `dP = 0` and `d*P = 0` is in `H^s_k`. -/
theorem mem_hodgeDeRham_of_form {P : CliffordPolynomial m} (hP : P ∈ formPolynomials m s k)
    (hd : 𝔡⁺ P = 0) (hδ : 𝔡⁻ P = 0) : P ∈ hodgeDeRhamSubmodule m s k :=
  mem_hodgeDeRham_iff_form.2 ⟨hP, hd, hδ⟩

private theorem eq_zero_of_form_zero {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s 0) {T : Module.End ℝ (CliffordPolynomial m)}
    (hT : T = 𝔡⁺ ∨ T = 𝔡⁻) : T P = 0 := by
  rcases hT with rfl | rfl <;>
  · simp only [diracOuterOn, diracInnerOn, LinearMap.sum_apply, mul_apply_eq_comp]
    exact sum_eq_zero fun i _ => by rw [polyPartial_eq_zero_of_mem_homogeneous_zero i hP.2, map_zero]

/-- `d*P ∈ H^{s−1}_{k−1}` when `dd*P = 0`. -/
private theorem diracInnerOn_mem_hodgeDeRham {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) (h : 𝔡⁺ (𝔡⁻ P) = 0) :
    𝔡⁻ P ∈ hodgeDeRhamSubmodule m (s - 1) (k - 1) :=
  mem_hodgeDeRham_of_form (diracInnerOn_mem_form hP) h (diracInnerOn_diracInnerOn _ _)

/-- `dP ∈ H^{s+1}_{k−1}` when `d*dP = 0`. -/
private theorem diracOuterOn_mem_hodgeDeRham {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) (h : 𝔡⁻ (𝔡⁺ P) = 0) :
    𝔡⁺ P ∈ hodgeDeRhamSubmodule m (s + 1) (k - 1) :=
  mem_hodgeDeRham_of_form (diracOuterOn_mem_form hP) (diracOuterOn_diracOuterOn _ _) h

/-- **`U`-correction**: for `P ∈ P^s_k` with `dd*P = 0` there is `u ∈ U^s_k` with
`d*u = d*P`; namely `u = −(k + m − s)⁻¹ x ∧ d*P`. -/
theorem exists_hodgeU_diracInnerOn_eq {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) (h : 𝔡⁺ (𝔡⁻ P) = 0) :
    ∃ u ∈ hodgeUSubmodule m s k, 𝔡⁻ u = 𝔡⁻ P := by
  have ha := diracInnerOn_mem_hodgeDeRham hP h
  by_cases hsk : 1 ≤ s ∧ 1 ≤ k ∧ s ≤ m
  · refine ⟨(-((((k - 1 : ℕ) : ℝ)) + m - ((s - 1 : ℕ) : ℝ)))⁻¹ • 𝔵⁺ (𝔡⁻ P), ?_, ?_⟩
    · rw [hodgeUSubmodule, ite_eq_left ⟨hsk.1, hsk.2.1⟩]
      exact Submodule.smul_mem _ _ ⟨_, ha, rfl⟩
    · rw [map_smul, diracInnerOn_positionOuterOn_of_mem ha, smul_smul, inv_mul_cancel₀, one_smul]
      rw [Nat.cast_sub hsk.1, Nat.cast_sub hsk.2.1]
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hsk.2.1
      have h2 : (s : ℝ) ≤ m := by exact_mod_cast hsk.2.2
      intro h0
      push_cast at h0
      linarith
  · refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    simp only [not_and_or, not_le] at hsk
    rcases hsk with hs | hk | hm
    · rw [diracInnerOn_of_mem_grade_zero _ (by have := hP.1; rwa [show s = 0 by omega] at this)]
    · exact (eq_zero_of_form_zero (by have := hP; rwa [show k = 0 by omega] at this)
        (Or.inr rfl)).symm
    · rw [eq_zero_of_mem_gradePolynomials_of_lt hm hP.1, map_zero]

/-- **`V`-correction**: for `P ∈ P^s_k` with `d*dP = 0` there is `v ∈ V^s_k` with `dv = dP`;
namely `v = −(k + s)⁻¹ x · dP`. -/
theorem exists_hodgeV_diracOuterOn_eq {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) (h : 𝔡⁻ (𝔡⁺ P) = 0) :
    ∃ v ∈ hodgeVSubmodule m s k, 𝔡⁺ v = 𝔡⁺ P := by
  have hb := diracOuterOn_mem_hodgeDeRham hP h
  by_cases hk : 1 ≤ k
  · refine ⟨(-((((k - 1 : ℕ) : ℝ)) + ((s + 1 : ℕ) : ℝ)))⁻¹ • 𝔵⁻ (𝔡⁺ P), ?_, ?_⟩
    · rw [hodgeVSubmodule, ite_eq_left hk]
      exact Submodule.smul_mem _ _ ⟨_, hb, rfl⟩
    · rw [map_smul, diracOuterOn_positionInnerOn_of_mem hb, smul_smul, inv_mul_cancel₀, one_smul]
      rw [Nat.cast_sub hk]
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      intro h0
      push_cast at h0
      linarith
  · refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    exact (eq_zero_of_form_zero (by have := hP; rwa [show k = 0 by omega] at this)
      (Or.inl rfl)).symm

/-- `dd*P` is closed and coclosed for harmonic `P`. -/
private theorem diracOuterOn_diracInnerOn_mem_hodgeDeRham {P : CliffordPolynomial m}
    (hP : P ∈ harmonicFormSubmodule m s k) :
    𝔡⁺ (𝔡⁻ P) ∈ hodgeDeRhamSubmodule m s (k - 2) := by
  obtain ⟨hPf, hΔ⟩ := mem_harmonicFormSubmodule.1 hP
  have hδd : 𝔡⁻ (𝔡⁺ (𝔡⁻ P)) = 0 := by
    have e := diracOuter_diracInner_add P
    rw [hΔ, neg_zero, add_eq_zero_iff_eq_neg] at e
    rw [e, map_neg, diracInnerOn_diracInnerOn, neg_zero]
  have hf := diracOuterOn_mem_form (diracInnerOn_mem_form hPf)
  refine mem_hodgeDeRham_of_form ?_ (diracOuterOn_diracOuterOn _ _) hδd
  by_cases hs : 1 ≤ s
  · rwa [Nat.sub_add_cancel hs, show k - 1 - 1 = k - 2 by omega] at hf
  · rw [show s = 0 by omega] at hPf ⊢
    rw [diracInnerOn_of_mem_grade_zero _ hPf.1, map_zero]
    exact zero_mem _

/-- `dd*P = 0` for harmonic `P ∈ P^s_k` with `s = 0`, `s ≥ m` or `k < 2`. -/
private theorem diracOuterOn_diracInnerOn_eq_zero_of_harmonic {P : CliffordPolynomial m}
    (hP : P ∈ harmonicFormSubmodule m s k) (h : s = 0 ∨ m ≤ s ∨ k < 2) :
    𝔡⁺ (𝔡⁻ P) = 0 := by
  obtain ⟨hPf, hΔ⟩ := mem_harmonicFormSubmodule.1 hP
  rcases h with hs | hm | hk
  · rw [hs] at hPf
    rw [diracInnerOn_of_mem_grade_zero _ hPf.1, map_zero]
  · rcases Nat.lt_or_ge m s with hms | hms
    · rw [eq_zero_of_mem_gradePolynomials_of_lt hms hPf.1, map_zero, map_zero]
    · rw [show s = m by omega] at hPf
      have e := diracOuter_diracInner_add P
      rw [hΔ, neg_zero, add_eq_zero_iff_eq_neg] at e
      rw [e, eq_zero_of_mem_gradePolynomials_of_lt (Nat.lt_succ_self m)
        (diracOuterOn_mem_gradePolynomials _ hPf.1)]
      simp
  · have hf := diracInnerOn_mem_form hPf
    rcases Nat.lt_or_ge k 1 with hk0 | hk1
    · rw [eq_zero_of_form_zero (by have := hPf; rwa [show k = 0 by omega] at this)
        (Or.inr rfl), map_zero]
    · exact eq_zero_of_form_zero (by rwa [show k - 1 = 0 by omega] at hf) (Or.inl rfl)

private theorem hodgeKappa_ne_zero {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) :
    (((k : ℝ)) + s) * (((k : ℝ)) + m - s) * (2 * (k : ℝ) + m + 2) ≠ 0 := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
  have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> nlinarith

/-- **`W`-correction**: for `P ∈ Ker^s_k Δ` there is `w ∈ W^s_k` with `dd*w = dd*P`. -/
theorem exists_hodgeW_diracOuterOn_diracInnerOn_eq {P : CliffordPolynomial m}
    (hP : P ∈ harmonicFormSubmodule m s k) :
    ∃ w ∈ hodgeWSubmodule m s k, 𝔡⁺ (𝔡⁻ w) = 𝔡⁺ (𝔡⁻ P) := by
  by_cases hsk : 1 ≤ s ∧ s + 1 ≤ m ∧ 2 ≤ k
  · have hc := diracOuterOn_diracInnerOn_mem_hodgeDeRham hP
    have hκ := hodgeKappa_ne_zero (k := k - 2) hsk.1 hsk.2.1
    refine ⟨hodgeWMap m s (k - 2) ((((((k - 2 : ℕ) : ℝ)) + s) * ((((k - 2 : ℕ) : ℝ)) + m - s) *
        (2 * ((k - 2 : ℕ) : ℝ) + m + 2))⁻¹ • 𝔡⁺ (𝔡⁻ P)), ?_, ?_⟩
    · rw [hodgeWSubmodule, ite_eq_left hsk.2.2]
      exact ⟨_, Submodule.smul_mem _ _ hc, rfl⟩
    · rw [diracOuterOn_diracInnerOn_hodgeWMap (Submodule.smul_mem _ _ hc), smul_smul,
        mul_inv_cancel₀ hκ, one_smul]
  · refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, map_zero, diracOuterOn_diracInnerOn_eq_zero_of_harmonic hP (by omega)]

/-- `U^s_k` is closed. -/
theorem diracOuterOn_eq_zero_of_mem_hodgeU {u : CliffordPolynomial m}
    (hu : u ∈ hodgeUSubmodule m s k) : 𝔡⁺ u = 0 := by
  unfold hodgeUSubmodule at hu
  split_ifs at hu
  · obtain ⟨a, ha, rfl⟩ := hu
    exact diracOuterOn_positionOuterOn_of_mem ha
  · rw [(Submodule.mem_bot ℝ).1 hu, map_zero]

/-- `V^s_k` is coclosed. -/
theorem diracInnerOn_eq_zero_of_mem_hodgeV {v : CliffordPolynomial m}
    (hv : v ∈ hodgeVSubmodule m s k) : 𝔡⁻ v = 0 := by
  unfold hodgeVSubmodule at hv
  split_ifs at hv
  · obtain ⟨a, ha, rfl⟩ := hv
    exact diracInnerOn_positionInnerOn_of_mem ha
  · rw [(Submodule.mem_bot ℝ).1 hv, map_zero]

/-- `dd* = 0` on `U^s_k`. -/
theorem diracOuterOn_diracInnerOn_eq_zero_of_mem_hodgeU {u : CliffordPolynomial m}
    (hu : u ∈ hodgeUSubmodule m s k) : 𝔡⁺ (𝔡⁻ u) = 0 := by
  unfold hodgeUSubmodule at hu
  split_ifs at hu
  · obtain ⟨a, ha, rfl⟩ := hu
    rw [diracInnerOn_positionOuterOn_of_mem ha, map_smul, (mem_hodgeDeRham_iff_form.1 ha).2.1,
      smul_zero]
  · rw [(Submodule.mem_bot ℝ).1 hu, map_zero, map_zero]

/-- `d*d = 0` on `V^s_k`. -/
theorem diracInnerOn_diracOuterOn_eq_zero_of_mem_hodgeV {v : CliffordPolynomial m}
    (hv : v ∈ hodgeVSubmodule m s k) : 𝔡⁻ (𝔡⁺ v) = 0 := by
  unfold hodgeVSubmodule at hv
  split_ifs at hv
  · obtain ⟨a, ha, rfl⟩ := hv
    rw [diracOuterOn_positionInnerOn_of_mem ha, map_smul, (mem_hodgeDeRham_iff_form.1 ha).2.2,
      smul_zero]
  · rw [(Submodule.mem_bot ℝ).1 hv, map_zero, map_zero]

/-- `u ∈ U^s_k` with `d*u = 0` is `0`. -/
private theorem eq_zero_of_mem_hodgeU_of_diracInnerOn {u : CliffordPolynomial m}
    (hu : u ∈ hodgeUSubmodule m s k) (h : 𝔡⁻ u = 0) : u = 0 := by
  unfold hodgeUSubmodule at hu
  split_ifs at hu with hsk
  · obtain ⟨a, ha, rfl⟩ := hu
    rw [diracInnerOn_positionOuterOn_of_mem ha] at h
    have hP := hodgeDeRham_le_formPolynomials _ _ ha
    rcases Nat.lt_or_ge (s - 1) m with hms | hms
    swap
    · rcases Nat.lt_or_ge m (s - 1) with hms' | hms'
      · rw [eq_zero_of_mem_gradePolynomials_of_lt hms' hP.1, map_zero]
      · have := hP.1
        rw [show s - 1 = m by omega] at this
        exact positionOuterOn_of_mem_grade_top this
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hsk.2
    have h2 : ((s - 1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hms
    rw [Nat.cast_sub hsk.2] at h
    have hne : (-((k : ℝ) - (1 : ℕ) + m - ((s - 1 : ℕ) : ℝ))) ≠ 0 := by
      push_cast; intro h0; linarith
    rw [(smul_eq_zero.1 h).resolve_left hne, map_zero]
  · exact (Submodule.mem_bot ℝ).1 hu

/-- `v ∈ V^s_k` with `dv = 0` is `0`. -/
private theorem eq_zero_of_mem_hodgeV_of_diracOuterOn {v : CliffordPolynomial m}
    (hv : v ∈ hodgeVSubmodule m s k) (h : 𝔡⁺ v = 0) : v = 0 := by
  unfold hodgeVSubmodule at hv
  split_ifs at hv with hk
  · obtain ⟨a, ha, rfl⟩ := hv
    rw [diracOuterOn_positionInnerOn_of_mem ha] at h
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_sub hk] at h
    have hne : (-((k : ℝ) - (1 : ℕ) + ((s + 1 : ℕ) : ℝ))) ≠ 0 := by
      push_cast; intro h0; have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith
    rw [(smul_eq_zero.1 h).resolve_left hne, map_zero]
  · exact (Submodule.mem_bot ℝ).1 hv

/-- `w ∈ W^s_k` with `dd*w = 0` is `0`. -/
private theorem eq_zero_of_mem_hodgeW_of_diracOuterOn_diracInnerOn {w : CliffordPolynomial m}
    (hw : w ∈ hodgeWSubmodule m s k) (h : 𝔡⁺ (𝔡⁻ w) = 0) : w = 0 := by
  unfold hodgeWSubmodule at hw
  split_ifs at hw with hk
  · obtain ⟨c, hc, rfl⟩ := hw
    by_cases hsm : s = 0 ∨ s = m
    · exact hodgeWMap_eq_zero_of_mem hsm hc
    · rw [diracOuterOn_diracInnerOn_hodgeWMap hc] at h
      have hP := hodgeDeRham_le_formPolynomials _ _ hc
      rcases Nat.lt_or_ge m s with hms | hms
      · rw [eq_zero_of_mem_gradePolynomials_of_lt hms hP.1, map_zero]
      rw [(smul_eq_zero.1 h).resolve_left (hodgeKappa_ne_zero (by omega) (by omega)), map_zero]
  · exact (Submodule.mem_bot ℝ).1 hw

/-- **[DLS11, Lemma 3], existence**: every `P ∈ Ker^s_k Δ` is `h + u + v + w` with `h ∈ H^s_k`,
`u ∈ U^s_k`, `v ∈ V^s_k`, `w ∈ W^s_k`. -/
theorem exists_hodge_decomposition {P : CliffordPolynomial m}
    (hP : P ∈ harmonicFormSubmodule m s k) :
    ∃ h ∈ hodgeDeRhamSubmodule m s k, ∃ u ∈ hodgeUSubmodule m s k, ∃ v ∈ hodgeVSubmodule m s k,
      ∃ w ∈ hodgeWSubmodule m s k, P = h + u + v + w := by
  obtain ⟨w, hw, hdw⟩ := exists_hodgeW_diracOuterOn_diracInnerOn_eq hP
  have hP' : P - w ∈ harmonicFormSubmodule m s k := sub_mem hP (hodgeWSubmodule_le s k hw)
  have hP'f := (mem_harmonicFormSubmodule.1 hP').1
  have hdd : 𝔡⁺ (𝔡⁻ (P - w)) = 0 := by rw [map_sub, map_sub, hdw, sub_self]
  have hdd' : 𝔡⁻ (𝔡⁺ (P - w)) = 0 := by
    have e := diracOuter_diracInner_add (P - w)
    rw [(mem_harmonicFormSubmodule.1 hP').2, neg_zero, hdd, zero_add] at e
    exact e
  obtain ⟨u, hu, hδu⟩ := exists_hodgeU_diracInnerOn_eq hP'f hdd
  obtain ⟨v, hv, hdv⟩ := exists_hodgeV_diracOuterOn_eq hP'f hdd'
  refine ⟨P - w - u - v, mem_hodgeDeRham_of_form ?_ ?_ ?_, u, hu, v, hv, w, hw, by abel⟩
  · exact sub_mem (sub_mem hP'f (mem_harmonicFormSubmodule.1 (hodgeUSubmodule_le s k hu)).1)
      (mem_harmonicFormSubmodule.1 (hodgeVSubmodule_le s k hv)).1
  · rw [map_sub, map_sub, diracOuterOn_eq_zero_of_mem_hodgeU hu, hdv, sub_zero, sub_self]
  · rw [map_sub, map_sub, hδu, diracInnerOn_eq_zero_of_mem_hodgeV hv, sub_self, sub_zero]

/-- **[DLS11, Lemma 3], uniqueness**: `h + u + v + w = 0` forces `h = u = v = w = 0`. -/
theorem hodge_decomposition_unique {h u v w : CliffordPolynomial m}
    (hh : h ∈ hodgeDeRhamSubmodule m s k) (hu : u ∈ hodgeUSubmodule m s k)
    (hv : v ∈ hodgeVSubmodule m s k) (hw : w ∈ hodgeWSubmodule m s k) (hsum : h + u + v + w = 0) :
    h = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 := by
  obtain ⟨-, hhd, hhδ⟩ := mem_hodgeDeRham_iff_form.1 hh
  have hw0 : w = 0 := by
    refine eq_zero_of_mem_hodgeW_of_diracOuterOn_diracInnerOn hw ?_
    have e := congrArg (fun P => 𝔡⁺ (𝔡⁻ P)) hsum
    simpa only [map_add, hhδ, diracOuterOn_diracInnerOn_eq_zero_of_mem_hodgeU hu,
      diracInnerOn_eq_zero_of_mem_hodgeV hv, map_zero, zero_add] using e
  rw [hw0, add_zero] at hsum
  have hu0 : u = 0 := by
    refine eq_zero_of_mem_hodgeU_of_diracInnerOn hu ?_
    have e := congrArg (fun P => 𝔡⁻ P) hsum
    simpa only [map_add, hhδ, diracInnerOn_eq_zero_of_mem_hodgeV hv, zero_add, add_zero,
      map_zero] using e
  rw [hu0, add_zero] at hsum
  have hv0 : v = 0 := by
    refine eq_zero_of_mem_hodgeV_of_diracOuterOn hv ?_
    have e := congrArg (fun P => 𝔡⁺ P) hsum
    simpa only [map_add, hhd, zero_add, map_zero] using e
  rw [hv0, add_zero] at hsum
  exact ⟨hsum, hu0, hv0, hw0⟩

end Decomposition


/-! ### Lemma 3 as a direct sum -/

/-- The four pieces of `Ker^s_k Δ`, indexed `0, 1, 2, 3` for `H, U, V, W`. -/
abbrev hodgePieces (m s k : ℕ) : Fin 4 → Submodule ℝ (CliffordPolynomial m) :=
  ![hodgeDeRhamSubmodule m s k, hodgeUSubmodule m s k, hodgeVSubmodule m s k,
    hodgeWSubmodule m s k]

/-- **[DLS11, Lemma 3]**: `Ker^s_k Δ = H^s_k ⊕ U^s_k ⊕ V^s_k ⊕ W^s_k`, the pieces independent and
spanning. -/
theorem hodge_decomposition (s k : ℕ) :
    iSupIndep (hodgePieces m s k) ∧ ⨆ i, hodgePieces m s k i = harmonicFormSubmodule m s k := by
  classical
  constructor
  · refine iSupIndep_of_dfinsupp_lsum_injective _ fun v w hvw => ?_
    have e : ∀ u : Π₀ i, ↥(hodgePieces m s k i),
        DFinsupp.lsum ℕ (fun i => (hodgePieces m s k i).subtype) u =
          ∑ i : Fin 4, ((u i : CliffordPolynomial m)) := fun u => by
      simp [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
    rw [e, e, Fin.sum_univ_four, Fin.sum_univ_four] at hvw
    have hsum : ((v 0 : CliffordPolynomial m) - w 0) + ((v 1 : CliffordPolynomial m) - w 1) +
        ((v 2 : CliffordPolynomial m) - w 2) + ((v 3 : CliffordPolynomial m) - w 3) = 0 := by
      rw [← sub_eq_zero] at hvw
      rw [← hvw]
      abel
    obtain ⟨h0, h1, h2, h3⟩ := hodge_decomposition_unique (sub_mem (v 0).2 (w 0).2)
      (sub_mem (v 1).2 (w 1).2) (sub_mem (v 2).2 (w 2).2) (sub_mem (v 3).2 (w 3).2) hsum
    ext i : 1
    fin_cases i
    · exact Subtype.ext (sub_eq_zero.1 h0)
    · exact Subtype.ext (sub_eq_zero.1 h1)
    · exact Subtype.ext (sub_eq_zero.1 h2)
    · exact Subtype.ext (sub_eq_zero.1 h3)
  · refine le_antisymm (iSup_le fun i => ?_) fun P hP => ?_
    · fin_cases i
      · exact hodgeDeRham_le_harmonicForm s k
      · exact hodgeUSubmodule_le s k
      · exact hodgeVSubmodule_le s k
      · exact hodgeWSubmodule_le s k
    · obtain ⟨h, hh, u, hu, v, hv, w, hw, rfl⟩ := exists_hodge_decomposition hP
      exact add_mem (add_mem (add_mem (Submodule.mem_iSup_of_mem 0 hh)
        (Submodule.mem_iSup_of_mem 1 hu)) (Submodule.mem_iSup_of_mem 2 hv))
        (Submodule.mem_iSup_of_mem 3 hw)

/-! ### Lemma 3 (b)–(d): the isomorphisms -/

section Iso

variable {s k : ℕ}

/-- `x ∧` is injective on `H^s_k` for `s < m` or `k ≥ 1`: `d*(x ∧ h) = −(k + m − s)h`. -/
theorem injOn_positionOuterOn (hsk : s < m ∨ 1 ≤ k) :
    Set.InjOn 𝔵⁺ (hodgeDeRhamSubmodule m s k) := by
  intro a ha b hb hab
  rw [← sub_eq_zero]
  have hc : a - b ∈ hodgeDeRhamSubmodule m s k := sub_mem ha hb
  have h := diracInnerOn_positionOuterOn_of_mem hc
  rw [map_sub, hab, sub_self, map_zero, eq_comm] at h
  rcases Nat.lt_or_ge m s with hms | hms
  · exact eq_zero_of_mem_gradePolynomials_of_lt hms (hodgeDeRham_le_formPolynomials _ _ hc).1
  refine (smul_eq_zero.1 h).resolve_left ?_
  have h1 : (s : ℝ) ≤ m := by exact_mod_cast hms
  rcases hsk with hs | hk
  · have : (s : ℝ) + 1 ≤ m := by exact_mod_cast hs
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    intro h0; linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    intro h0; linarith

/-- `x ·` is injective on `H^s_k` for `s ≥ 1` or `k ≥ 1`: `d(x · h) = −(k + s)h`. -/
theorem injOn_positionInnerOn (hsk : 1 ≤ s ∨ 1 ≤ k) :
    Set.InjOn 𝔵⁻ (hodgeDeRhamSubmodule m s k) := by
  intro a ha b hb hab
  rw [← sub_eq_zero]
  have hc : a - b ∈ hodgeDeRhamSubmodule m s k := sub_mem ha hb
  have h := diracOuterOn_positionInnerOn_of_mem hc
  rw [map_sub, hab, sub_self, map_zero, eq_comm] at h
  refine (smul_eq_zero.1 h).resolve_left ?_
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rcases hsk with hs | hk
  · have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    intro h0; linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    intro h0; linarith

/-- `w` is injective on `H^s_k` for `1 ≤ s ≤ m − 1`: `dd*(w h) = (k + s)(k + m − s)(2k + m + 2)h`.
-/
theorem injOn_hodgeWMap (hs : 1 ≤ s) (hsm : s + 1 ≤ m) :
    Set.InjOn (hodgeWMap m s k) (hodgeDeRhamSubmodule m s k) := by
  intro a ha b hb hab
  rw [← sub_eq_zero]
  have hc : a - b ∈ hodgeDeRhamSubmodule m s k := sub_mem ha hb
  have h := diracOuterOn_diracInnerOn_hodgeWMap hc
  rw [map_sub, hab, sub_self, map_zero, map_zero, eq_comm] at h
  exact (smul_eq_zero.1 h).resolve_left (hodgeKappa_ne_zero hs hsm)

/-- **[DLS11, Lemma 3 (b)]**: for `1 ≤ s ≤ m` and `k ≥ 1`, `x ∧ : H^{s−1}_{k−1} → U^s_k` is a linear
isomorphism. -/
theorem hodgeUSubmodule_eq_map (hs : 1 ≤ s) (hk : 1 ≤ k) :
    hodgeUSubmodule m s k = (hodgeDeRhamSubmodule m (s - 1) (k - 1)).map 𝔵⁺ := by
  rw [hodgeUSubmodule, ite_eq_left ⟨hs, hk⟩]

/-- **[DLS11, Lemma 3 (c)]**: for `k ≥ 1`, `x · : H^{s+1}_{k−1} → V^s_k`. -/
theorem hodgeVSubmodule_eq_map (hk : 1 ≤ k) :
    hodgeVSubmodule m s k = (hodgeDeRhamSubmodule m (s + 1) (k - 1)).map 𝔵⁻ := by
  rw [hodgeVSubmodule, ite_eq_left hk]

/-- **[DLS11, Lemma 3 (d)]**: for `k ≥ 2`, `w : H^s_{k−2} → W^s_k`. -/
theorem hodgeWSubmodule_eq_map (hk : 2 ≤ k) :
    hodgeWSubmodule m s k = (hodgeDeRhamSubmodule m s (k - 2)).map (hodgeWMap m s (k - 2)) := by
  rw [hodgeWSubmodule, ite_eq_left hk]

/-- A map injective on `p` is a linear isomorphism of `p` onto `p.map f`. -/
def linearEquivMapOfInjOn {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (f : M →ₗ[ℝ] N) (p : Submodule ℝ M) (hf : Set.InjOn f p) :
    p ≃ₗ[ℝ] p.map f :=
  LinearEquiv.ofBijective ((f.domRestrict p).codRestrict (p.map f) fun x => ⟨x, x.2, rfl⟩)
    ⟨fun x y hxy => Subtype.ext (hf x.2 y.2 (congrArg Subtype.val hxy)), fun ⟨_, x, hx, rfl⟩ =>
      ⟨⟨x, hx⟩, rfl⟩⟩

/-- **[DLS11, Lemma 3 (b)]**: `U^s_k ≅ H^{s−1}_{k−1}` for `1 ≤ s ≤ m`, `k ≥ 1`. -/
def hodgeUEquiv (hs : 1 ≤ s) (hsm : s ≤ m) (hk : 1 ≤ k) :
    hodgeDeRhamSubmodule m (s - 1) (k - 1) ≃ₗ[ℝ] hodgeUSubmodule m s k :=
  (linearEquivMapOfInjOn _ _ (injOn_positionOuterOn (Or.inl (by omega)))).trans
    (LinearEquiv.ofEq _ _ (hodgeUSubmodule_eq_map hs hk).symm)

/-- **[DLS11, Lemma 3 (c)]**: `V^s_k ≅ H^{s+1}_{k−1}` for `k ≥ 1`. -/
def hodgeVEquiv (hk : 1 ≤ k) :
    hodgeDeRhamSubmodule m (s + 1) (k - 1) ≃ₗ[ℝ] hodgeVSubmodule m s k :=
  (linearEquivMapOfInjOn _ _ (injOn_positionInnerOn (Or.inl (by omega)))).trans
    (LinearEquiv.ofEq _ _ (hodgeVSubmodule_eq_map hk).symm)

/-- **[DLS11, Lemma 3 (d)]**: `W^s_k ≅ H^s_{k−2}` for `1 ≤ s ≤ m − 1`, `k ≥ 2`. -/
def hodgeWEquiv (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 2 ≤ k) :
    hodgeDeRhamSubmodule m s (k - 2) ≃ₗ[ℝ] hodgeWSubmodule m s k :=
  (linearEquivMapOfInjOn _ _ (injOn_hodgeWMap hs hsm)).trans
    (LinearEquiv.ofEq _ _ (hodgeWSubmodule_eq_map hk).symm)

/-- `H^s_k = 0` for `s > m`. -/
theorem hodgeDeRhamSubmodule_eq_bot_of_lt (hs : m < s) : hodgeDeRhamSubmodule m s k = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hP =>
    eq_zero_of_mem_gradePolynomials_of_lt hs (hodgeDeRham_le_formPolynomials _ _ hP).1

/-- **[DLS11, Lemma 3 (c)]**: `V^m_k = 0`. -/
theorem hodgeVSubmodule_top_eq_bot : hodgeVSubmodule m m k = ⊥ := by
  unfold hodgeVSubmodule
  split_ifs
  · rw [hodgeDeRhamSubmodule_eq_bot_of_lt (Nat.lt_succ_self m), Submodule.map_bot]
  · rfl

/-- **[DLS11, Lemma 3 (d)]**: `W^0_k = W^m_k = 0`. -/
theorem hodgeWSubmodule_eq_bot (hs : s = 0 ∨ s = m) : hodgeWSubmodule m s k = ⊥ := by
  unfold hodgeWSubmodule
  split_ifs
  · rw [Submodule.eq_bot_iff]
    rintro _ ⟨h, hh, rfl⟩
    exact hodgeWMap_eq_zero_of_mem hs hh
  · rfl

end Iso

/-! ### Theorem 3: the kernels of `dd*`, `d*d` -/

section Kernels

variable {s k : ℕ}

private theorem hodgeDeRham_le_formKernel_diracOuterOn :
    hodgeDeRhamSubmodule m s k ≤ formKernel m s k 𝔡⁺ := fun _ hP =>
  ⟨(mem_hodgeDeRham_iff_form.1 hP).1, (mem_hodgeDeRham_iff_form.1 hP).2.1⟩

private theorem hodgeDeRham_le_formKernel_diracInnerOn :
    hodgeDeRhamSubmodule m s k ≤ formKernel m s k 𝔡⁻ := fun _ hP =>
  ⟨(mem_hodgeDeRham_iff_form.1 hP).1, (mem_hodgeDeRham_iff_form.1 hP).2.2⟩

private theorem hodgeU_le_form : hodgeUSubmodule m s k ≤ formPolynomials m s k := fun _ hu =>
  (mem_harmonicFormSubmodule.1 (hodgeUSubmodule_le s k hu)).1

private theorem hodgeV_le_form : hodgeVSubmodule m s k ≤ formPolynomials m s k := fun _ hv =>
  (mem_harmonicFormSubmodule.1 (hodgeVSubmodule_le s k hv)).1

/-- **The proof of [DLS11, Theorem 3]**: `Ker^s_k dd* = Ker^s_k d* ⊕ U^s_k`. -/
theorem formKernel_dd_eq :
    formKernel m s k 𝔡⁻ ⊔ hodgeUSubmodule m s k = formKernel m s k (𝔡⁺ * 𝔡⁻) ∧
      Disjoint (formKernel m s k 𝔡⁻) (hodgeUSubmodule m s k) := by
  refine ⟨le_antisymm (sup_le ?_ ?_) fun P hP => ?_, ?_⟩
  · exact fun P hP => ⟨hP.1, by
      change 𝔡⁺ (𝔡⁻ P) = 0
      rw [show 𝔡⁻ P = 0 from hP.2, map_zero]⟩
  · exact fun u hu => ⟨hodgeU_le_form hu, diracOuterOn_diracInnerOn_eq_zero_of_mem_hodgeU hu⟩
  · obtain ⟨u, hu, hδu⟩ := exists_hodgeU_diracInnerOn_eq hP.1 hP.2
    rw [show P = (P - u) + u by abel]
    refine Submodule.add_mem_sup ⟨sub_mem hP.1 (hodgeU_le_form hu), ?_⟩ hu
    change 𝔡⁻ (P - u) = 0
    rw [map_sub, hδu, sub_self]
  · rw [Submodule.disjoint_def]
    exact fun u h hu => eq_zero_of_mem_hodgeU_of_diracInnerOn hu h.2

/-- **The proof of [DLS11, Theorem 3]**: `Ker^s_k d*d = Ker^s_k d ⊕ V^s_k`. -/
theorem formKernel_dd'_eq :
    formKernel m s k 𝔡⁺ ⊔ hodgeVSubmodule m s k = formKernel m s k (𝔡⁻ * 𝔡⁺) ∧
      Disjoint (formKernel m s k 𝔡⁺) (hodgeVSubmodule m s k) := by
  refine ⟨le_antisymm (sup_le ?_ ?_) fun P hP => ?_, ?_⟩
  · exact fun P hP => ⟨hP.1, by
      change 𝔡⁻ (𝔡⁺ P) = 0
      rw [show 𝔡⁺ P = 0 from hP.2, map_zero]⟩
  · exact fun v hv => ⟨hodgeV_le_form hv, diracInnerOn_diracOuterOn_eq_zero_of_mem_hodgeV hv⟩
  · obtain ⟨v, hv, hdv⟩ := exists_hodgeV_diracOuterOn_eq hP.1 hP.2
    rw [show P = (P - v) + v by abel]
    refine Submodule.add_mem_sup ⟨sub_mem hP.1 (hodgeV_le_form hv), ?_⟩ hv
    change 𝔡⁺ (P - v) = 0
    rw [map_sub, hdv, sub_self]
  · rw [Submodule.disjoint_def]
    exact fun v h hv => eq_zero_of_mem_hodgeV_of_diracOuterOn hv h.2

/-- **[DLS11, Theorem 3 (c)]**: `Ker^s_k dd* ∩ Ker^s_k d = H^s_k ⊕ U^s_k`. -/
theorem formKernel_dd_inf_d :
    formKernel m s k (𝔡⁺ * 𝔡⁻) ⊓ formKernel m s k 𝔡⁺ =
        hodgeDeRhamSubmodule m s k ⊔ hodgeUSubmodule m s k ∧
      Disjoint (hodgeDeRhamSubmodule m s k) (hodgeUSubmodule m s k) := by
  refine ⟨le_antisymm (fun P hP => ?_) (sup_le (fun h hh => ⟨?_, ?_⟩) fun u hu => ⟨?_, ?_⟩), ?_⟩
  · obtain ⟨u, hu, hδu⟩ := exists_hodgeU_diracInnerOn_eq hP.1.1 hP.1.2
    rw [show P = (P - u) + u by abel]
    refine Submodule.add_mem_sup (mem_hodgeDeRham_of_form (sub_mem hP.1.1 (hodgeU_le_form hu))
      ?_ ?_) hu
    · rw [map_sub, show 𝔡⁺ P = 0 from hP.2.2, diracOuterOn_eq_zero_of_mem_hodgeU hu, sub_self]
    · rw [map_sub, hδu, sub_self]
  · exact ⟨(mem_hodgeDeRham_iff_form.1 hh).1, by
      change 𝔡⁺ (𝔡⁻ h) = 0
      rw [(mem_hodgeDeRham_iff_form.1 hh).2.2, map_zero]⟩
  · exact hodgeDeRham_le_formKernel_diracOuterOn hh
  · exact ⟨hodgeU_le_form hu, diracOuterOn_diracInnerOn_eq_zero_of_mem_hodgeU hu⟩
  · exact ⟨hodgeU_le_form hu, diracOuterOn_eq_zero_of_mem_hodgeU hu⟩
  · rw [Submodule.disjoint_def]
    exact fun u h hu => eq_zero_of_mem_hodgeU_of_diracInnerOn hu (mem_hodgeDeRham_iff_form.1 h).2.2

/-- **[DLS11, Theorem 3 (c)]**: `Ker^s_k d*d ∩ Ker^s_k d* = H^s_k ⊕ V^s_k`. -/
theorem formKernel_dd'_inf_d' :
    formKernel m s k (𝔡⁻ * 𝔡⁺) ⊓ formKernel m s k 𝔡⁻ =
        hodgeDeRhamSubmodule m s k ⊔ hodgeVSubmodule m s k ∧
      Disjoint (hodgeDeRhamSubmodule m s k) (hodgeVSubmodule m s k) := by
  refine ⟨le_antisymm (fun P hP => ?_) (sup_le (fun h hh => ⟨?_, ?_⟩) fun v hv => ⟨?_, ?_⟩), ?_⟩
  · obtain ⟨v, hv, hdv⟩ := exists_hodgeV_diracOuterOn_eq hP.1.1 hP.1.2
    rw [show P = (P - v) + v by abel]
    refine Submodule.add_mem_sup (mem_hodgeDeRham_of_form (sub_mem hP.1.1 (hodgeV_le_form hv))
      ?_ ?_) hv
    · rw [map_sub, hdv, sub_self]
    · rw [map_sub, show 𝔡⁻ P = 0 from hP.2.2, diracInnerOn_eq_zero_of_mem_hodgeV hv, sub_self]
  · exact ⟨(mem_hodgeDeRham_iff_form.1 hh).1, by
      change 𝔡⁻ (𝔡⁺ h) = 0
      rw [(mem_hodgeDeRham_iff_form.1 hh).2.1, map_zero]⟩
  · exact hodgeDeRham_le_formKernel_diracInnerOn hh
  · exact ⟨hodgeV_le_form hv, diracInnerOn_diracOuterOn_eq_zero_of_mem_hodgeV hv⟩
  · exact ⟨hodgeV_le_form hv, diracInnerOn_eq_zero_of_mem_hodgeV hv⟩
  · rw [Submodule.disjoint_def]
    exact fun v h hv => eq_zero_of_mem_hodgeV_of_diracOuterOn hv (mem_hodgeDeRham_iff_form.1 h).2.1

/-- **[DLS11, Theorem 3 (d)]**: `Ker^s_k dd* ∩ Ker^s_k d*d = H^s_k ⊕ U^s_k ⊕ V^s_k`. -/
theorem formKernel_dd_inf_dd' :
    formKernel m s k (𝔡⁺ * 𝔡⁻) ⊓ formKernel m s k (𝔡⁻ * 𝔡⁺) =
      hodgeDeRhamSubmodule m s k ⊔ hodgeUSubmodule m s k ⊔ hodgeVSubmodule m s k := by
  refine le_antisymm (fun P hP => ?_) (sup_le (sup_le (fun h hh => ⟨?_, ?_⟩)
    fun u hu => ⟨?_, ?_⟩) fun v hv => ⟨?_, ?_⟩)
  · obtain ⟨u, hu, hδu⟩ := exists_hodgeU_diracInnerOn_eq hP.1.1 hP.1.2
    obtain ⟨v, hv, hdv⟩ := exists_hodgeV_diracOuterOn_eq hP.1.1 hP.2.2
    rw [show P = (P - u - v) + u + v by abel]
    refine Submodule.add_mem_sup (Submodule.add_mem_sup (mem_hodgeDeRham_of_form
      (sub_mem (sub_mem hP.1.1 (hodgeU_le_form hu)) (hodgeV_le_form hv)) ?_ ?_) hu) hv
    · rw [map_sub, map_sub, diracOuterOn_eq_zero_of_mem_hodgeU hu, hdv, sub_zero, sub_self]
    · rw [map_sub, map_sub, hδu, diracInnerOn_eq_zero_of_mem_hodgeV hv, sub_self, sub_zero]
  · exact (formKernel_dd_inf_d.1 ▸ Submodule.mem_sup_left hh : _).1
  · exact (formKernel_dd'_inf_d'.1 ▸ Submodule.mem_sup_left hh : _).1
  · exact ⟨hodgeU_le_form hu, diracOuterOn_diracInnerOn_eq_zero_of_mem_hodgeU hu⟩
  · exact ⟨hodgeU_le_form hu, by
      change 𝔡⁻ (𝔡⁺ u) = 0
      rw [diracOuterOn_eq_zero_of_mem_hodgeU hu, map_zero]⟩
  · exact ⟨hodgeV_le_form hv, by
      change 𝔡⁺ (𝔡⁻ v) = 0
      rw [diracInnerOn_eq_zero_of_mem_hodgeV hv, map_zero]⟩
  · exact ⟨hodgeV_le_form hv, diracInnerOn_diracOuterOn_eq_zero_of_mem_hodgeV hv⟩

/-- **[DLS11, Theorem 3 (b)]**, the complement: `Ker^s_k Δ = (Ker^s_k dd* ∩ Ker^s_k d*d) ⊕ W^s_k`.
-/
theorem harmonicForm_eq_sup_hodgeW :
    formKernel m s k (𝔡⁺ * 𝔡⁻) ⊓ formKernel m s k (𝔡⁻ * 𝔡⁺) ⊔ hodgeWSubmodule m s k =
        harmonicFormSubmodule m s k ∧
      Disjoint (formKernel m s k (𝔡⁺ * 𝔡⁻) ⊓ formKernel m s k (𝔡⁻ * 𝔡⁺))
        (hodgeWSubmodule m s k) := by
  refine ⟨le_antisymm (sup_le (fun P hP => ?_) (hodgeWSubmodule_le s k)) fun P hP => ?_, ?_⟩
  · refine mem_harmonicFormSubmodule.2 ⟨hP.1.1, ?_⟩
    rw [← neg_eq_zero, ← diracOuter_diracInner_add, show 𝔡⁺ (𝔡⁻ P) = 0 from hP.1.2,
      show 𝔡⁻ (𝔡⁺ P) = 0 from hP.2.2, add_zero]
  · obtain ⟨h, hh, u, hu, v, hv, w, hw, rfl⟩ := exists_hodge_decomposition hP
    refine Submodule.add_mem_sup ?_ hw
    rw [formKernel_dd_inf_dd']
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hh hu) hv
  · rw [Submodule.disjoint_def]
    exact fun w h hw => eq_zero_of_mem_hodgeW_of_diracOuterOn_diracInnerOn hw h.1.2

end Kernels

end CliffordAnalysis
