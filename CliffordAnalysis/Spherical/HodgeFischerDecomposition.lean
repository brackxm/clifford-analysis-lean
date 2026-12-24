/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRhamDimension

/-!
# The Fischer decomposition of polynomial forms and the kernels of `d`, `d*`

[DLS11, §4, (7), Lemma 4, pp. 8–9], in `ℝ^m` with values in `Cl_{0,m}` (notation of
`Spherical/HodgeHarmonicForms.lean`; `r^{2j}` is `polynomialRadiusPower j`).

* `diracOuterOn_polynomialRadiusPower`, `diracInnerOn_polynomialRadiusPower` —
  `d(r^{2j}P) = r^{2j}dP + 2j r^{2j−2} x ∧ P`, `d*(r^{2j}P) = r^{2j}d*P + 2j r^{2j−2} x · P`;
* `exists_formFischer`, `formFischer_unique` — **the Fischer decomposition of forms**
  `P^s_k = ⨁_{j ≤ k/2} r^{2j} Ker^s_{k−2j} Δ` (the grade parts of the Clifford one);
* `hodgeZSubmodule m s k = Z^s_k = r² H^s_{k−2} ⊕ W^s_k`; `exists_hodgeFischer`,
  `hodgeFischer_unique` — **(7)**: `P^s_k = H^s_k ⊕ ⨁_j r^{2j}U^s_{k−2j} ⊕ ⨁_j r^{2j}V^s_{k−2j} ⊕
  ⨁_j r^{2j}Z^s_{k−2j}`;
* `hodgeXSubmodule`, `hodgeYSubmodule` — `X^s_{k,j} = r^{2j}Z^s_{k−2j} ∩ Ker^s_k d`,
  `Y^s_{k,j} = r^{2j}Z^s_{k−2j} ∩ Ker^s_k d*`;
* **Lemma 4**: (a) `hodgeX_sup_hodgeY`, `hodgeXEquiv`, `hodgeYEquiv` — `r^{2j}Z^s_{k−2j} = X ⊕ Y`
  and `X ≅ Y ≅ H^s_{k−2−2j}` for `1 ≤ s ≤ m − 1`; `hodgeXSubmodule_zero_two_zero`,
  `not_nonempty_hodgeDeRham_equiv_hodgeX` — **for `s = 0` the printed `X ≅ H^0_{k−2−2j}` fails**:
  `X^0_{2,0} = 0` while `H^0_0 = ℝ`; (b) `exists_kernel_diracOuterOn` —
  `Ker^s_k d = H^s_k ⊕ ⨁ r^{2j}U^s_{k−2j} ⊕ ⨁ X^s_{k,j}`; (c) `exists_kernel_diracInnerOn` —
  `Ker^s_k d* = H^s_k ⊕ ⨁ r^{2j}V^s_{k−2j} ⊕ ⨁ Y^s_{k,j}` (the sums direct as sub-sums of (7)).

## The argument

(7) is the Fischer decomposition with Lemma 3 applied to each harmonic part, the parts
`r^{2j}·r²H^s_{k−2j−2}` regrouped into `Z`.  For (b), `π(P) = −(k + s)⁻¹ d(x · P)` is the projection
of `P^s_k` onto `Ker^s_k d` along `x · P^{s+1}_{k−1}` (the homotopy formula); it fixes `H`,
`r^{2j}U`, kills `r^{2j}V = x · r^{2j}H^{s+1}`, and maps `r^{2j}Z` into itself, hence into `X`.
(c) is the same with `−(k + m − s)⁻¹ d*(x ∧ P)`.  The source proves (a)–(c) by induction on `s`.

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

/-! ### `|x|²` and `r^{2j}` against `d`, `d*`, `x ∧`, `x ·` -/

section Radius

variable {s k : ℕ} {P : CliffordPolynomial m}

private theorem polyCoeffMap_polynomialRadiusSq (L : EuclideanCliffordAlgebra m →ₗ[ℝ]
    EuclideanCliffordAlgebra m) (P : CliffordPolynomial m) :
    polyCoeffMap L (polynomialRadiusSq P) = polynomialRadiusSq (polyCoeffMap L P) := by
  rw [polynomialRadiusSq_eq_sum, polynomialRadiusSq_eq_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := fun Q => congrArg (fun T => T Q) (polyCoeffMap_mul_polyCoordMul L i)
  simp only [mul_apply_eq_comp] at h
  change polyCoeffMap L (polyCoordMul i (polyCoordMul i P)) =
    polyCoordMul i (polyCoordMul i (polyCoeffMap L P))
  rw [h, h]

private theorem polynomialRadiusSq_mem_form (hP : P ∈ formPolynomials m s k) :
    polynomialRadiusSq P ∈ formPolynomials m s (k + 2) := by
  refine ⟨?_, polynomialRadiusSq_mem_homogeneous hP.2⟩
  have h1 : P ∈ gradePolynomials m s := hP.1
  show polynomialRadiusSq P ∈ gradePolynomials m s
  rw [gradePolynomials, mem_coordFilterPolynomials] at h1 ⊢
  rw [polyCoeffMap_polynomialRadiusSq, h1]

private theorem radiusSq_add (P Q : CliffordPolynomial m) :
    polynomialRadiusSq (P + Q) = polynomialRadiusSq P + polynomialRadiusSq Q :=
  map_add (polynomialRadiusSqLinearMap (n := m)) P Q

private theorem radiusSq_sub (P Q : CliffordPolynomial m) :
    polynomialRadiusSq (P - Q) = polynomialRadiusSq P - polynomialRadiusSq Q :=
  map_sub (polynomialRadiusSqLinearMap (n := m)) P Q

private theorem radiusSq_smul (c : ℝ) (P : CliffordPolynomial m) :
    polynomialRadiusSq (c • P) = c • polynomialRadiusSq P :=
  map_smul (polynomialRadiusSqLinearMap (n := m)) c P

theorem positionOuterOn_polynomialRadiusSq (P : CliffordPolynomial m) :
    𝔵⁺ (polynomialRadiusSq P) = polynomialRadiusSq (𝔵⁺ P) := by
  rw [polynomialRadiusSq_eq_neg_outer_inner, polynomialRadiusSq_eq_neg_outer_inner, map_neg,
    map_add, positionOuterOn_positionOuterOn_apply, positionOuterOn_positionOuterOn_apply,
    map_zero, add_zero, zero_add]

theorem positionInnerOn_polynomialRadiusSq (P : CliffordPolynomial m) :
    𝔵⁻ (polynomialRadiusSq P) = polynomialRadiusSq (𝔵⁻ P) := by
  rw [polynomialRadiusSq_eq_neg_outer_inner, polynomialRadiusSq_eq_neg_outer_inner, map_neg,
    map_add, positionInnerOn_positionInnerOn_apply, positionInnerOn_positionInnerOn_apply,
    map_zero, add_zero, zero_add]

/-- `d(|x|² P) = |x|² dP + 2 x ∧ P` on `P^s_k`. -/
private theorem diracOuterOn_polynomialRadiusSq (hP : P ∈ formPolynomials m s k) :
    𝔡⁺ (polynomialRadiusSq P) = polynomialRadiusSq (𝔡⁺ P) + (2 : ℝ) • 𝔵⁺ P := by
  rw [polynomialRadiusSq_eq_neg_outer_inner, polynomialRadiusSq_eq_neg_outer_inner, map_neg,
    map_add, diracOuterOn_positionOuterOn, diracOuterOn_positionInnerOn hP,
    diracOuterOn_positionInnerOn_positionOuterOn hP, map_sub, map_smul]
  module

/-- `d*(|x|² P) = |x|² d*P + 2 x · P` on `P^s_k`. -/
private theorem diracInnerOn_polynomialRadiusSq (hP : P ∈ formPolynomials m s k) :
    𝔡⁻ (polynomialRadiusSq P) = polynomialRadiusSq (𝔡⁻ P) + (2 : ℝ) • 𝔵⁻ P := by
  rw [polynomialRadiusSq_eq_neg_outer_inner, polynomialRadiusSq_eq_neg_outer_inner, map_neg,
    map_add, diracInnerOn_positionOuterOn_positionInnerOn hP, diracInnerOn_positionInnerOn,
    diracInnerOn_positionOuterOn hP, map_sub, map_smul]
  module

private theorem polynomialRadiusPower_sub (j : ℕ) (P Q : CliffordPolynomial m) :
    polynomialRadiusPower j (P - Q) = polynomialRadiusPower j P - polynomialRadiusPower j Q := by
  simpa using map_sub (polynomialRadiusPowerLinearMap (n := m) j) P Q

theorem polynomialRadiusPower_mem_form (j : ℕ) (hP : P ∈ formPolynomials m s k) :
    polynomialRadiusPower j P ∈ formPolynomials m s (k + 2 * j) := by
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    rw [polynomialRadiusPower_succ, show k + 2 * (j + 1) = k + 2 * j + 2 by ring]
    exact polynomialRadiusSq_mem_form ih

private theorem positionOuterOn_polynomialRadiusPower (j : ℕ) (P : CliffordPolynomial m) :
    𝔵⁺ (polynomialRadiusPower j P) = polynomialRadiusPower j (𝔵⁺ P) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [polynomialRadiusPower_succ, polynomialRadiusPower_succ, positionOuterOn_polynomialRadiusSq,
      ih]

private theorem positionInnerOn_polynomialRadiusPower (j : ℕ) (P : CliffordPolynomial m) :
    𝔵⁻ (polynomialRadiusPower j P) = polynomialRadiusPower j (𝔵⁻ P) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [polynomialRadiusPower_succ, polynomialRadiusPower_succ, positionInnerOn_polynomialRadiusSq,
      ih]

private theorem polyGradeProj_polynomialRadiusPower (t j : ℕ) (P : CliffordPolynomial m) :
    polyGradeProj m t (polynomialRadiusPower j P) = polynomialRadiusPower j (polyGradeProj m t P) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [polynomialRadiusPower_succ, polynomialRadiusPower_succ, polyGradeProj,
      polyCoeffMap_polynomialRadiusSq, ← polyGradeProj, ih]

/-- `d(r^{2(j+1)}P) = r^{2(j+1)}dP + 2(j + 1) r^{2j} x ∧ P` on `P^s_k`. -/
theorem diracOuterOn_polynomialRadiusPower (j : ℕ) (hP : P ∈ formPolynomials m s k) :
    𝔡⁺ (polynomialRadiusPower (j + 1) P) =
      polynomialRadiusPower (j + 1) (𝔡⁺ P) + (2 * ((j : ℝ) + 1)) • polynomialRadiusPower j (𝔵⁺ P) := by
  induction j with
  | zero =>
    rw [polynomialRadiusPower_succ, polynomialRadiusPower_zero, diracOuterOn_polynomialRadiusSq hP]
    simp
  | succ j ih =>
    rw [polynomialRadiusPower_succ (j + 1),
      diracOuterOn_polynomialRadiusSq (polynomialRadiusPower_mem_form (j + 1) hP), ih, radiusSq_add,
      radiusSq_smul, ← polynomialRadiusPower_succ, ← polynomialRadiusPower_succ,
      positionOuterOn_polynomialRadiusPower, add_assoc, ← add_smul]
    push_cast
    ring_nf

/-- `d*(r^{2(j+1)}P) = r^{2(j+1)}d*P + 2(j + 1) r^{2j} x · P` on `P^s_k`. -/
theorem diracInnerOn_polynomialRadiusPower (j : ℕ) (hP : P ∈ formPolynomials m s k) :
    𝔡⁻ (polynomialRadiusPower (j + 1) P) =
      polynomialRadiusPower (j + 1) (𝔡⁻ P) + (2 * ((j : ℝ) + 1)) • polynomialRadiusPower j (𝔵⁻ P) := by
  induction j with
  | zero =>
    rw [polynomialRadiusPower_succ, polynomialRadiusPower_zero, diracInnerOn_polynomialRadiusSq hP]
    simp
  | succ j ih =>
    rw [polynomialRadiusPower_succ (j + 1),
      diracInnerOn_polynomialRadiusSq (polynomialRadiusPower_mem_form (j + 1) hP), ih, radiusSq_add,
      radiusSq_smul, ← polynomialRadiusPower_succ, ← polynomialRadiusPower_succ,
      positionInnerOn_polynomialRadiusPower, add_assoc, ← add_smul]
    push_cast
    ring_nf

end Radius


/-! ### The Fischer decomposition of forms -/

section Fischer

variable {s k : ℕ}

/-- **The Fischer decomposition of forms**, existence: for `m ≥ 1`, every `P ∈ P^s_k` is
`∑_{j ≤ k/2} r^{2j} g_j` with `g_j ∈ Ker^s_{k−2j} Δ`. -/
theorem exists_formFischer (hm : 0 < m) {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) :
    ∃ g : ℕ → CliffordPolynomial m,
      (∀ j ∈ range (k / 2 + 1), g j ∈ harmonicFormSubmodule m s (k - 2 * j)) ∧
        P = ∑ j ∈ range (k / 2 + 1), polynomialRadiusPower j (g j) := by
  refine ⟨fun j => polyGradeProj m s (homogeneousHarmonicFischerComponent m k j P),
    fun j hj => ?_, ?_⟩
  · have hc := homogeneousHarmonicFischer_reconstruction_components hm hP.2 j hj
    obtain ⟨hck, hcΔ⟩ := (mem_homogeneousHarmonicSubmodule _).1 hc
    refine ⟨polyGradeProj_mem s _, (mem_homogeneousHarmonicSubmodule _).2
      ⟨polyGradeProj_mem_homogeneous s hck, ?_⟩⟩
    rw [PolynomialHarmonic] at hcΔ ⊢
    rw [← polyGradeProj_polynomialLaplacian, hcΔ, map_zero]
  · conv_lhs => rw [← polyGradeProj_of_mem hP.1,
      homogeneousHarmonicFischer_reconstruction (d := k) P]
    rw [map_sum]
    simp_rw [polyGradeProj_polynomialRadiusPower]

/-- **The Fischer decomposition of forms**, uniqueness: `∑_{j ≤ k/2} r^{2j} g_j = 0` with
`g_j ∈ Ker^s_{k−2j} Δ` forces every `g_j = 0`. -/
theorem formFischer_unique (hm : 0 < m) {g : ℕ → CliffordPolynomial m}
    (hg : ∀ j ∈ range (k / 2 + 1), g j ∈ harmonicFormSubmodule m s (k - 2 * j))
    (h0 : ∑ j ∈ range (k / 2 + 1), polynomialRadiusPower j (g j) = 0) :
    ∀ j ∈ range (k / 2 + 1), g j = 0 :=
  homogeneousHarmonicFischer_expansion_unique hm (fun j hj => (hg j hj).2)
    (fun _ _ => zero_mem _) (by rw [h0]; simp)

end Fischer

/-! ### (7) -/

/-- **`Z^s_k = r² H^s_{k−2} ⊕ W^s_k`** (`k ≥ 2`; else `0`). -/
def hodgeZSubmodule (m s k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  if 2 ≤ k then (hodgeDeRhamSubmodule m s (k - 2)).map polynomialRadiusSqLinearMap ⊔
    hodgeWSubmodule m s k else ⊥

/-- `r^{2j} S`, the image of `S` under `r^{2j}`. -/
abbrev radialFormPiece (S : Submodule ℝ (CliffordPolynomial m)) (j : ℕ) :
    Submodule ℝ (CliffordPolynomial m) :=
  S.map (polynomialRadiusPowerLinearMap j)

private theorem mem_radialFormPiece {S : Submodule ℝ (CliffordPolynomial m)} {j : ℕ}
    {P : CliffordPolynomial m} : P ∈ radialFormPiece S j ↔ ∃ Q ∈ S, polynomialRadiusPower j Q = P := by
  simp [radialFormPiece, Submodule.mem_map]

private theorem polynomialRadiusPower_radiusSq' (j : ℕ) (P : CliffordPolynomial m) :
    polynomialRadiusPower j (polynomialRadiusSq P) = polynomialRadiusPower (j + 1) P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [polynomialRadiusPower_succ, ih]; rfl

private theorem polynomialRadiusPower_sum (j : ℕ) {ι : Type*} (S : Finset ι)
    (f : ι → CliffordPolynomial m) :
    polynomialRadiusPower j (∑ i ∈ S, f i) = ∑ i ∈ S, polynomialRadiusPower j (f i) := by
  have h := map_sum (polynomialRadiusPowerLinearMap (n := m) j) f S
  simp only [polynomialRadiusPowerLinearMap_apply] at h
  exact h

private theorem mem_hodgeZ_of_lt {s k : ℕ} (hk : k < 2) {z : CliffordPolynomial m}
    (hz : z ∈ hodgeZSubmodule m s k) : z = 0 := by
  rw [hodgeZSubmodule, ite_eq_right (by omega)] at hz
  exact (Submodule.mem_bot ℝ).1 hz

/-- `Z^s_k ∋ r²a + w` for `a ∈ H^s_{k−2}`, `w ∈ W^s_k`, `k ≥ 2`. -/
private theorem add_mem_hodgeZ {s k : ℕ} (hk : 2 ≤ k) {a w : CliffordPolynomial m}
    (ha : a ∈ hodgeDeRhamSubmodule m s (k - 2)) (hw : w ∈ hodgeWSubmodule m s k) :
    polynomialRadiusSq a + w ∈ hodgeZSubmodule m s k := by
  rw [hodgeZSubmodule, ite_eq_left hk]
  exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ hw

/-- An element of `Z^s_k`, `k ≥ 2`, is `r²a + w`. -/
private theorem exists_of_mem_hodgeZ {s k : ℕ} {z : CliffordPolynomial m}
    (hz : z ∈ hodgeZSubmodule m s k) :
    ∃ a ∈ hodgeDeRhamSubmodule m s (k - 2), ∃ w ∈ hodgeWSubmodule m s k,
      z = polynomialRadiusSq a + w ∧ (k < 2 → a = 0) := by
  by_cases hk : 2 ≤ k
  · rw [hodgeZSubmodule, ite_eq_left hk, Submodule.mem_sup] at hz
    obtain ⟨_, ⟨a, ha, rfl⟩, w, hw, rfl⟩ := hz
    exact ⟨a, ha, w, hw, rfl, fun h => absurd hk (by omega)⟩
  · rw [mem_hodgeZ_of_lt (by omega) hz]
    exact ⟨0, zero_mem _, 0, zero_mem _, by simp [polynomialRadiusSq], fun _ => rfl⟩

/-- **[DLS11, (7)]**, existence: for `m ≥ 1` every `P ∈ P^s_k` is
`h + ∑_{j ≤ k/2} (u_j + v_j + z_j)` with `h ∈ H^s_k`, `u_j ∈ r^{2j}U^s_{k−2j}`,
`v_j ∈ r^{2j}V^s_{k−2j}`, `z_j ∈ r^{2j}Z^s_{k−2j}`. -/
theorem exists_hodgeFischer (hm : 0 < m) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) :
    ∃ h ∈ hodgeDeRhamSubmodule m s k, ∃ u v z : ℕ → CliffordPolynomial m,
      (∀ j, u j ∈ radialFormPiece (hodgeUSubmodule m s (k - 2 * j)) j) ∧
      (∀ j, v j ∈ radialFormPiece (hodgeVSubmodule m s (k - 2 * j)) j) ∧
      (∀ j, z j ∈ radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j) ∧
      P = h + ∑ j ∈ range (k / 2 + 1), (u j + v j + z j) := by
  classical
  obtain ⟨g, hg, hPg⟩ := exists_formFischer hm hP
  have hdec : ∀ j, ∃ a ∈ hodgeDeRhamSubmodule m s (k - 2 * j),
      ∃ b ∈ hodgeUSubmodule m s (k - 2 * j), ∃ c ∈ hodgeVSubmodule m s (k - 2 * j),
        ∃ d ∈ hodgeWSubmodule m s (k - 2 * j), (j ∈ range (k / 2 + 1) → g j = a + b + c + d) ∧
          (j ∉ range (k / 2 + 1) → a = 0) := by
    intro j
    by_cases hj : j ∈ range (k / 2 + 1)
    · obtain ⟨a, ha, b, hb, c, hc, d, hd, he⟩ := exists_hodge_decomposition (hg j hj)
      exact ⟨a, ha, b, hb, c, hc, d, hd, fun _ => he, fun h => absurd hj h⟩
    · exact ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, fun h => absurd h hj,
        fun _ => rfl⟩
  choose A hA B hB C hC D hD hg' hA0 using hdec
  refine ⟨A 0, by simpa using hA 0, fun j => polynomialRadiusPower j (B j),
    fun j => polynomialRadiusPower j (C j),
    fun j => polynomialRadiusPower j (polynomialRadiusSq (A (j + 1)) + D j),
    fun j => ⟨B j, hB j, polynomialRadiusPowerLinearMap_apply _ _⟩,
    fun j => ⟨C j, hC j, polynomialRadiusPowerLinearMap_apply _ _⟩,
    fun j => ⟨polynomialRadiusSq (A (j + 1)) + D j, ?_, polynomialRadiusPowerLinearMap_apply _ _⟩, ?_⟩
  · by_cases hk : 2 ≤ k - 2 * j
    · refine add_mem_hodgeZ hk ?_ (hD j)
      have := hA (j + 1)
      rwa [show k - 2 * (j + 1) = k - 2 * j - 2 by omega] at this
    · have h1 : A (j + 1) = 0 := hA0 (j + 1) (by simp; omega)
      have h2 : D j = 0 := by
        have := hD j
        rw [hodgeWSubmodule_of_lt (by omega)] at this
        exact (Submodule.mem_bot ℝ).1 this
      rw [h1, h2]
      simp [polynomialRadiusSq]
  · rw [hPg]
    have e1 : ∀ j ∈ range (k / 2 + 1), polynomialRadiusPower j (g j) =
        polynomialRadiusPower j (A j) + (polynomialRadiusPower j (B j) +
          polynomialRadiusPower j (C j) + polynomialRadiusPower j (D j)) := fun j hj => by
      rw [hg' j hj, polynomialRadiusPower_add, polynomialRadiusPower_add,
        polynomialRadiusPower_add]
      abel
    rw [sum_congr rfl e1, sum_add_distrib]
    have e2 : ∑ j ∈ range (k / 2 + 1), polynomialRadiusPower j (A j) =
        A 0 + ∑ j ∈ range (k / 2 + 1), polynomialRadiusPower (j + 1) (A (j + 1)) := by
      rw [sum_range_succ', sum_range_succ, hA0 (k / 2 + 1) (by simp)]
      simp only [polynomialRadiusPower_zero_value, add_zero, polynomialRadiusPower_zero]
      abel
    rw [e2, add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only []
    rw [polynomialRadiusPower_add, polynomialRadiusPower_radiusSq']
    abel

/-- **[DLS11, (7)]**, uniqueness: the sum is direct. -/
theorem hodgeFischer_unique (hm : 0 < m) {s k : ℕ} {h : CliffordPolynomial m}
    {u v z : ℕ → CliffordPolynomial m} (hh : h ∈ hodgeDeRhamSubmodule m s k)
    (hu : ∀ j, u j ∈ radialFormPiece (hodgeUSubmodule m s (k - 2 * j)) j)
    (hv : ∀ j, v j ∈ radialFormPiece (hodgeVSubmodule m s (k - 2 * j)) j)
    (hz : ∀ j, z j ∈ radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j)
    (h0 : h + ∑ j ∈ range (k / 2 + 1), (u j + v j + z j) = 0) :
    h = 0 ∧ ∀ j ∈ range (k / 2 + 1), u j = 0 ∧ v j = 0 ∧ z j = 0 := by
  classical
  choose B hB hBu using fun j => mem_radialFormPiece.1 (hu j)
  choose C hC hCv using fun j => mem_radialFormPiece.1 (hv j)
  choose Z hZ hZz using fun j => mem_radialFormPiece.1 (hz j)
  choose A hA D hD hZAD hA0 using fun j => exists_of_mem_hodgeZ (hZ j)
  -- the harmonic parts `g_j = a_j + B_j + C_j + D_j`, `a_0 = h`, `a_{j+1} = A_j`
  set a : ℕ → CliffordPolynomial m := fun j => if j = 0 then h else A (j - 1) with ha_def
  have ha : ∀ j, a j ∈ hodgeDeRhamSubmodule m s (k - 2 * j) := fun j => by
    rcases j with _ | j
    · simpa [ha_def] using hh
    · simp only [ha_def, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have := hA j
      rwa [show k - 2 * j - 2 = k - 2 * (j + 1) by omega] at this
  have hz' : ∀ j, z j = polynomialRadiusPower (j + 1) (A j) + polynomialRadiusPower j (D j) :=
    fun j => by rw [← hZz j, hZAD j, polynomialRadiusPower_add, polynomialRadiusPower_radiusSq']
  have hlast : A (k / 2) = 0 := hA0 (k / 2) (by omega)
  have hsum : ∑ j ∈ range (k / 2 + 1), polynomialRadiusPower j (a j + B j + C j + D j) = 0 := by
    rw [← h0]
    have e1 : ∀ j, polynomialRadiusPower j (a j + B j + C j + D j) = polynomialRadiusPower j (a j) +
        (u j + v j + polynomialRadiusPower j (D j)) := fun j => by
      rw [polynomialRadiusPower_add, polynomialRadiusPower_add, polynomialRadiusPower_add, hBu,
        hCv]
      abel
    have e2 : ∑ j ∈ range (k / 2 + 1), (u j + v j + z j) =
        ∑ j ∈ range (k / 2), polynomialRadiusPower (j + 1) (A j) +
          ∑ j ∈ range (k / 2 + 1), (u j + v j + polynomialRadiusPower j (D j)) := by
      have e3 : ∀ j ∈ range (k / 2 + 1), u j + v j + z j = polynomialRadiusPower (j + 1) (A j) +
          (u j + v j + polynomialRadiusPower j (D j)) := fun j _ => by
        rw [hz' j]
        abel
      rw [sum_congr rfl e3, sum_add_distrib, sum_range_succ (fun j => polynomialRadiusPower (j + 1)
        (A j)), hlast, polynomialRadiusPower_zero_value, add_zero]
    rw [sum_congr rfl fun j _ => e1 j, sum_add_distrib, sum_range_succ', e2]
    simp only [ha_def, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      polynomialRadiusPower_zero]
    abel
  have hall := formFischer_unique hm (fun j _ => add_mem (add_mem (add_mem
    (hodgeDeRham_le_harmonicForm s _ (ha j)) (hodgeUSubmodule_le s _ (hB j)))
      (hodgeVSubmodule_le s _ (hC j))) (hodgeWSubmodule_le s _ (hD j))) hsum
  have hpart : ∀ j ∈ range (k / 2 + 1), a j = 0 ∧ B j = 0 ∧ C j = 0 ∧ D j = 0 := fun j hj =>
    hodge_decomposition_unique (ha j) (hB j) (hC j) (hD j) (hall j hj)
  have hA' : ∀ j ∈ range (k / 2 + 1), A j = 0 := fun j hj => by
    by_cases hjk : j + 1 ∈ range (k / 2 + 1)
    · have := (hpart (j + 1) hjk).1
      simpa [ha_def] using this
    · exact hA0 j (by simp at hjk hj; omega)
  refine ⟨by simpa [ha_def] using (hpart 0 (by simp)).1, fun j hj => ⟨?_, ?_, ?_⟩⟩
  · rw [← hBu, (hpart j hj).2.1, polynomialRadiusPower_zero_value]
  · rw [← hCv, (hpart j hj).2.2.1, polynomialRadiusPower_zero_value]
  · rw [← hZz, hZAD, hA' j hj, (hpart j hj).2.2.2]
    simp [polynomialRadiusSq]


/-! ### Lemma 4 -/

/-- **`X^s_{k,j} = r^{2j} Z^s_{k−2j} ∩ Ker^s_k d`**. -/
def hodgeXSubmodule (m s k j : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j ⊓
    formKernel m s k (diracOuterOn (univ : Finset (Fin m)))

/-- **`Y^s_{k,j} = r^{2j} Z^s_{k−2j} ∩ Ker^s_k d*`**. -/
def hodgeYSubmodule (m s k j : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j ⊓
    formKernel m s k (diracInnerOn (univ : Finset (Fin m)))

section Lemma4

variable {s k : ℕ}

/-- `x ∧ w(P) = (k + s)|x|² x ∧ P`. -/
private theorem positionOuterOn_hodgeWMap (P : CliffordPolynomial m) :
    𝔵⁺ (hodgeWMap m s k P) = ((k : ℝ) + s) • polynomialRadiusSq (𝔵⁺ P) := by
  have e : 𝔵⁻ (𝔵⁺ P) = -polynomialRadiusSq P - 𝔵⁺ (𝔵⁻ P) := by
    rw [polynomialRadiusSq_eq_neg_outer_inner]; abel
  rw [hodgeWMap_apply, map_sub, map_smul, map_smul, positionOuterOn_positionOuterOn_apply, e,
    map_sub, map_neg, positionOuterOn_positionOuterOn_apply, positionOuterOn_polynomialRadiusSq]
  module

/-- `x · w(P) = −(k + m − s)|x|² x · P`. -/
private theorem positionInnerOn_hodgeWMap (P : CliffordPolynomial m) :
    𝔵⁻ (hodgeWMap m s k P) = (-((k : ℝ) + m - s)) • polynomialRadiusSq (𝔵⁻ P) := by
  have e : 𝔵⁻ (𝔵⁺ (𝔵⁻ P)) = -polynomialRadiusSq (𝔵⁻ P) := by
    rw [polynomialRadiusSq_eq_neg_outer_inner (𝔵⁻ P), positionInnerOn_positionInnerOn_apply,
      map_zero, zero_add, neg_neg]
  rw [hodgeWMap_apply, map_sub, map_smul, map_smul, e, positionInnerOn_positionInnerOn_apply]
  module

/-- `x ∧ (x · P) = (2k + m)⁻¹ (w(P) − (k + s)|x|² P)`. -/
private theorem positionOuterOn_positionInnerOn_eq (hm : 0 < m) (P : CliffordPolynomial m) :
    𝔵⁺ (𝔵⁻ P) = (2 * (k : ℝ) + m)⁻¹ • (hodgeWMap m s k P - ((k : ℝ) + s) • polynomialRadiusSq P) := by
  have hne : (2 * (k : ℝ) + m) ≠ 0 := by positivity
  rw [hodgeWMap_eq_radiusSq, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The projection `π(Q) = −(k + s)⁻¹ d(x · Q)` of `P^s_k` onto `Ker^s_k d`. -/
private def projD (m s k : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  (-((k : ℝ) + s))⁻¹ • (diracOuterOn (univ : Finset (Fin m)) * positionInnerOn univ)

/-- The projection `π(Q) = −(k + m − s)⁻¹ d*(x ∧ Q)` of `P^s_k` onto `Ker^s_k d*`. -/
private def projD' (m s k : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  (-((k : ℝ) + m - s))⁻¹ • (diracInnerOn (univ : Finset (Fin m)) * positionOuterOn univ)

private theorem projD_apply (Q : CliffordPolynomial m) :
    projD m s k Q = (-((k : ℝ) + s))⁻¹ • 𝔡⁺ (𝔵⁻ Q) := rfl

private theorem projD'_apply (Q : CliffordPolynomial m) :
    projD' m s k Q = (-((k : ℝ) + m - s))⁻¹ • 𝔡⁻ (𝔵⁺ Q) := rfl

private theorem projD_of_closed (hks : k + s ≠ 0) {Q : CliffordPolynomial m}
    (hQ : Q ∈ formPolynomials m s k) (hd : 𝔡⁺ Q = 0) : projD m s k Q = Q := by
  rw [projD_apply, diracOuterOn_positionInnerOn hQ, hd, map_zero, sub_zero, smul_smul,
    inv_mul_cancel₀ (by intro h; apply hks; exact_mod_cast (show ((k + s : ℕ) : ℝ) = 0 by
      push_cast; linarith)), one_smul]

private theorem projD'_of_coclosed (hks : s < m ∨ k ≠ 0) {Q : CliffordPolynomial m}
    (hQ : Q ∈ formPolynomials m s k) (hd : 𝔡⁻ Q = 0) : projD' m s k Q = Q := by
  rcases Nat.lt_or_ge m s with hms | hms
  · rw [eq_zero_of_mem_gradePolynomials_of_lt hms hQ.1, map_zero]
  rw [projD'_apply, diracInnerOn_positionOuterOn hQ, hd, map_zero, sub_zero, smul_smul,
    inv_mul_cancel₀, one_smul]
  have : (s : ℝ) ≤ m := by exact_mod_cast hms
  rcases hks with h | h
  · have : (s : ℝ) + 1 ≤ m := by exact_mod_cast h
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    intro h0; linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    intro h0; linarith

private theorem projD_mem (hQ : Q ∈ formPolynomials m s k) :
    projD m s k Q ∈ formKernel m s k 𝔡⁺ := by
  refine ⟨?_, ?_⟩
  · rw [projD_apply]
    refine Submodule.smul_mem _ _ ?_
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [positionInnerOn_of_mem_grade_zero hQ.1, map_zero]; exact zero_mem _
    obtain ⟨h1, h2⟩ := diracOuterOn_mem_form (positionInnerOn_mem_form hQ)
    rw [Nat.sub_add_cancel hs] at h1
    exact ⟨h1, h2⟩
  · change 𝔡⁺ (projD m s k Q) = 0
    rw [projD_apply, map_smul, diracOuterOn_diracOuterOn, smul_zero]

private theorem projD'_mem (hQ : Q ∈ formPolynomials m s k) :
    projD' m s k Q ∈ formKernel m s k 𝔡⁻ := by
  refine ⟨?_, ?_⟩
  · rw [projD'_apply]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨h1, h2⟩ := diracInnerOn_mem_form (positionOuterOn_mem_form hQ)
    rw [Nat.add_sub_cancel] at h1
    exact ⟨h1, h2⟩
  · change 𝔡⁻ (projD' m s k Q) = 0
    rw [projD'_apply, map_smul, diracInnerOn_diracInnerOn, smul_zero]

/-- `d(r^{2j}Q) = r^{2j}dQ + 2j r^{2j} R` when `x ∧ Q = |x|² R`. -/
private theorem diracOuterOn_polynomialRadiusPower_of {Q R : CliffordPolynomial m}
    (hQ : Q ∈ formPolynomials m s k) (hR : 𝔵⁺ Q = polynomialRadiusSq R) (j : ℕ) :
    𝔡⁺ (polynomialRadiusPower j Q) =
      polynomialRadiusPower j (𝔡⁺ Q) + (2 * (j : ℝ)) • polynomialRadiusPower j R := by
  rcases j with _ | j
  · simp
  · rw [diracOuterOn_polynomialRadiusPower j hQ, hR, polynomialRadiusPower_radiusSq']
    push_cast; ring_nf

/-- `d*(r^{2j}Q) = r^{2j}d*Q + 2j r^{2j} R` when `x · Q = |x|² R`. -/
private theorem diracInnerOn_polynomialRadiusPower_of {Q R : CliffordPolynomial m}
    (hQ : Q ∈ formPolynomials m s k) (hR : 𝔵⁻ Q = polynomialRadiusSq R) (j : ℕ) :
    𝔡⁻ (polynomialRadiusPower j Q) =
      polynomialRadiusPower j (𝔡⁻ Q) + (2 * (j : ℝ)) • polynomialRadiusPower j R := by
  rcases j with _ | j
  · simp
  · rw [diracInnerOn_polynomialRadiusPower j hQ, hR, polynomialRadiusPower_radiusSq']
    push_cast; ring_nf

/-- `π` maps `r^{2j}Z^s_{k−2j}` into itself. -/
private theorem projD_mem_radialZ (hm : 0 < m) {j : ℕ} {z : CliffordPolynomial m}
    (hz : z ∈ radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j) :
    projD m s k z ∈ radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j := by
  obtain ⟨ζ, hζ, rfl⟩ := mem_radialFormPiece.1 hz
  obtain ⟨a, ha, w, hw, rfl, ha0⟩ := exists_of_mem_hodgeZ hζ
  by_cases hk : 2 ≤ k - 2 * j
  swap
  · rw [ha0 (by omega), hodgeWSubmodule_of_lt (by omega)] at *
    rw [(Submodule.mem_bot ℝ).1 hw]
    simp [polynomialRadiusSq, projD_apply]
  set K := k - 2 * j - 2
  rw [hodgeWSubmodule_eq_map hk] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  set c := a - ((K : ℝ) + m - s) • b
  have hc : c ∈ hodgeDeRhamSubmodule m s K := sub_mem ha (Submodule.smul_mem _ _ hb)
  have hcP := hodgeDeRham_le_formPolynomials _ _ hc
  -- `x · z = r^{2(j+1)} x · c`
  have hx : 𝔵⁻ (polynomialRadiusPower j (polynomialRadiusSq a + hodgeWMap m s K b)) =
      polynomialRadiusPower (j + 1) (𝔵⁻ c) := by
    rw [positionInnerOn_polynomialRadiusPower, map_add, positionInnerOn_polynomialRadiusSq,
      positionInnerOn_hodgeWMap, ← polynomialRadiusPower_radiusSq',
      ← radiusSq_smul, ← radiusSq_add]
    congr 2
    simp only [c, map_sub, map_smul]
    module
  rw [projD_apply, hx]
  rcases Nat.eq_zero_or_pos s with hs0 | hs
  · rw [hs0] at hcP
    rw [positionInnerOn_of_mem_grade_zero hcP.1, polynomialRadiusPower_zero_value, map_zero,
      smul_zero]
    exact zero_mem _
  have hxc : 𝔵⁻ c ∈ formPolynomials m (s - 1) (K + 1) := positionInnerOn_mem_form hcP
  rw [diracOuterOn_polynomialRadiusPower j hxc, diracOuterOn_positionInnerOn_of_mem hc,
    positionOuterOn_positionInnerOn_eq (k := K) (s := s) hm c]
  have hZ1 : polynomialRadiusSq c ∈ hodgeZSubmodule m s (k - 2 * j) := by
    rw [hodgeZSubmodule, ite_eq_left hk]
    exact Submodule.mem_sup_left ⟨c, hc, rfl⟩
  have hZ2 : hodgeWMap m s K c ∈ hodgeZSubmodule m s (k - 2 * j) := by
    rw [hodgeZSubmodule, ite_eq_left hk]
    refine Submodule.mem_sup_right ?_
    rw [hodgeWSubmodule_eq_map hk]
    exact ⟨c, hc, rfl⟩
  have m1 : polynomialRadiusPower j (polynomialRadiusSq c) ∈
      radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j := mem_radialFormPiece.2 ⟨_, hZ1, rfl⟩
  have m2 : polynomialRadiusPower j (hodgeWMap m s K c) ∈
      radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j := mem_radialFormPiece.2 ⟨_, hZ2, rfl⟩
  rw [polynomialRadiusPower_real_smul, ← polynomialRadiusPower_radiusSq',
    polynomialRadiusPower_real_smul,
    polynomialRadiusPower_sub, polynomialRadiusPower_real_smul]
  exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (sub_mem m2 (Submodule.smul_mem _ _ m1)))))


/-- `π'` maps `r^{2j}Z^s_{k−2j}` into itself. -/
private theorem projD'_mem_radialZ (hm : 0 < m) {j : ℕ} {z : CliffordPolynomial m}
    (hz : z ∈ radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j) :
    projD' m s k z ∈ radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j := by
  obtain ⟨ζ, hζ, rfl⟩ := mem_radialFormPiece.1 hz
  obtain ⟨a, ha, w, hw, rfl, ha0⟩ := exists_of_mem_hodgeZ hζ
  by_cases hk : 2 ≤ k - 2 * j
  swap
  · rw [ha0 (by omega), hodgeWSubmodule_of_lt (by omega)] at *
    rw [(Submodule.mem_bot ℝ).1 hw]
    simp [polynomialRadiusSq, projD'_apply]
  set K := k - 2 * j - 2
  rw [hodgeWSubmodule_eq_map hk] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  set c := a + ((K : ℝ) + s) • b
  have hc : c ∈ hodgeDeRhamSubmodule m s K := add_mem ha (Submodule.smul_mem _ _ hb)
  have hcP := hodgeDeRham_le_formPolynomials _ _ hc
  have hx : 𝔵⁺ (polynomialRadiusPower j (polynomialRadiusSq a + hodgeWMap m s K b)) =
      polynomialRadiusPower (j + 1) (𝔵⁺ c) := by
    rw [positionOuterOn_polynomialRadiusPower, map_add, positionOuterOn_polynomialRadiusSq,
      positionOuterOn_hodgeWMap, ← polynomialRadiusPower_radiusSq', ← radiusSq_smul,
      ← radiusSq_add]
    congr 2
    simp only [c, map_add, map_smul]
  rw [projD'_apply, hx]
  have hxc : 𝔵⁺ c ∈ formPolynomials m (s + 1) (K + 1) := positionOuterOn_mem_form hcP
  have hxx : 𝔵⁻ (𝔵⁺ c) = -polynomialRadiusSq c - 𝔵⁺ (𝔵⁻ c) := by
    rw [polynomialRadiusSq_eq_neg_outer_inner]; abel
  rw [diracInnerOn_polynomialRadiusPower j hxc, diracInnerOn_positionOuterOn_of_mem hc, hxx,
    positionOuterOn_positionInnerOn_eq (k := K) (s := s) hm c]
  have hZ1 : polynomialRadiusSq c ∈ hodgeZSubmodule m s (k - 2 * j) := by
    rw [hodgeZSubmodule, ite_eq_left hk]
    exact Submodule.mem_sup_left ⟨c, hc, rfl⟩
  have hZ2 : hodgeWMap m s K c ∈ hodgeZSubmodule m s (k - 2 * j) := by
    rw [hodgeZSubmodule, ite_eq_left hk]
    refine Submodule.mem_sup_right ?_
    rw [hodgeWSubmodule_eq_map hk]
    exact ⟨c, hc, rfl⟩
  have m1 : polynomialRadiusPower j (polynomialRadiusSq c) ∈
      radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j := mem_radialFormPiece.2 ⟨_, hZ1, rfl⟩
  have m2 : polynomialRadiusPower j (hodgeWMap m s K c) ∈
      radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j := mem_radialFormPiece.2 ⟨_, hZ2, rfl⟩
  rw [polynomialRadiusPower_real_smul, ← polynomialRadiusPower_radiusSq', polynomialRadiusPower_sub,
    polynomialRadiusPower_real_smul, polynomialRadiusPower_sub, polynomialRadiusPower_real_smul,
    show polynomialRadiusPower j (-polynomialRadiusSq c) = -polynomialRadiusPower j
      (polynomialRadiusSq c) by
      simpa using map_neg (polynomialRadiusPowerLinearMap (n := m) j) (polynomialRadiusSq c)]
  exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _
    (sub_mem (neg_mem m1) (Submodule.smul_mem _ _ (sub_mem m2 (Submodule.smul_mem _ _ m1))))))

/-- An element of `r^{2j}U^s_{k−2j}` is in `P^s_k`, closed, and `x ∧ u = 0`. -/
private theorem radialU_spec {j : ℕ} {u : CliffordPolynomial m}
    (hu : u ∈ radialFormPiece (hodgeUSubmodule m s (k - 2 * j)) j) :
    u ∈ formPolynomials m s k ∧ 𝔡⁺ u = 0 ∧ 𝔵⁺ u = 0 := by
  obtain ⟨u', hu', rfl⟩ := mem_radialFormPiece.1 hu
  have hxu : 𝔵⁺ u' = 0 := by
    unfold hodgeUSubmodule at hu'
    split_ifs at hu'
    · obtain ⟨a, -, rfl⟩ := hu'
      exact positionOuterOn_positionOuterOn_apply _ _
    · rw [(Submodule.mem_bot ℝ).1 hu', map_zero]
  by_cases hjk : 2 * j ≤ k
  · have hP := (mem_harmonicFormSubmodule.1 (hodgeUSubmodule_le s _ hu')).1
    refine ⟨?_, ?_, ?_⟩
    · have := polynomialRadiusPower_mem_form j hP
      rwa [Nat.sub_add_cancel hjk] at this
    · rw [diracOuterOn_polynomialRadiusPower_of hP (R := 0) (by rw [hxu]; simp [polynomialRadiusSq]),
        diracOuterOn_eq_zero_of_mem_hodgeU hu']
      simp
    · rw [positionOuterOn_polynomialRadiusPower, hxu, polynomialRadiusPower_zero_value]
  · rw [show k - 2 * j = 0 by omega, hodgeUSubmodule_zero_right] at hu'
    rw [(Submodule.mem_bot ℝ).1 hu', polynomialRadiusPower_zero_value]
    exact ⟨zero_mem _, map_zero _, map_zero _⟩

/-- An element of `r^{2j}V^s_{k−2j}` is in `P^s_k`, coclosed, and `x · v = 0`. -/
private theorem radialV_spec {j : ℕ} {v : CliffordPolynomial m}
    (hv : v ∈ radialFormPiece (hodgeVSubmodule m s (k - 2 * j)) j) :
    v ∈ formPolynomials m s k ∧ 𝔡⁻ v = 0 ∧ 𝔵⁻ v = 0 := by
  obtain ⟨v', hv', rfl⟩ := mem_radialFormPiece.1 hv
  have hxv : 𝔵⁻ v' = 0 := by
    unfold hodgeVSubmodule at hv'
    split_ifs at hv'
    · obtain ⟨a, -, rfl⟩ := hv'
      exact positionInnerOn_positionInnerOn_apply _ _
    · rw [(Submodule.mem_bot ℝ).1 hv', map_zero]
  by_cases hjk : 2 * j ≤ k
  · have hP := (mem_harmonicFormSubmodule.1 (hodgeVSubmodule_le s _ hv')).1
    refine ⟨?_, ?_, ?_⟩
    · have := polynomialRadiusPower_mem_form j hP
      rwa [Nat.sub_add_cancel hjk] at this
    · rw [diracInnerOn_polynomialRadiusPower_of hP (R := 0) (by rw [hxv]; simp [polynomialRadiusSq]),
        diracInnerOn_eq_zero_of_mem_hodgeV hv']
      simp
    · rw [positionInnerOn_polynomialRadiusPower, hxv, polynomialRadiusPower_zero_value]
  · rw [show k - 2 * j = 0 by omega, hodgeVSubmodule_zero] at hv'
    rw [(Submodule.mem_bot ℝ).1 hv', polynomialRadiusPower_zero_value]
    exact ⟨zero_mem _, map_zero _, map_zero _⟩

/-- `r^{2j}Z^s_{k−2j} ≤ P^s_k`. -/
theorem radialZ_le_form (j : ℕ) :
    radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j ≤ formPolynomials m s k := by
  intro z hz
  obtain ⟨ζ, hζ, rfl⟩ := mem_radialFormPiece.1 hz
  by_cases hk : 2 ≤ k - 2 * j
  · obtain ⟨a, ha, w, hw, rfl, -⟩ := exists_of_mem_hodgeZ hζ
    have h1 := polynomialRadiusSq_mem_form (hodgeDeRham_le_formPolynomials _ _ ha)
    have h2 := (mem_harmonicFormSubmodule.1 (hodgeWSubmodule_le s _ hw)).1
    rw [show k - 2 * j - 2 + 2 = k - 2 * j by omega] at h1
    have := polynomialRadiusPower_mem_form j (add_mem h1 h2)
    rwa [show k - 2 * j + 2 * j = k by omega] at this
  · rw [mem_hodgeZ_of_lt (by omega) hζ, polynomialRadiusPower_zero_value]
    exact zero_mem _

/-- **[DLS11, Lemma 4 (b)]**: for `m ≥ 1`, every `P ∈ Ker^s_k d` is
`h + ∑_j (u_j + x_j)` with `h ∈ H^s_k`, `u_j ∈ r^{2j}U^s_{k−2j}`, `x_j ∈ X^s_{k,j}`; the sum is
direct by (7) (`hodgeFischer_unique`), and every such sum is closed. -/
theorem exists_kernel_diracOuterOn (hm : 0 < m) {P : CliffordPolynomial m}
    (hP : P ∈ formKernel m s k 𝔡⁺) :
    ∃ h ∈ hodgeDeRhamSubmodule m s k, ∃ u x : ℕ → CliffordPolynomial m,
      (∀ j, u j ∈ radialFormPiece (hodgeUSubmodule m s (k - 2 * j)) j) ∧
      (∀ j, x j ∈ hodgeXSubmodule m s k j) ∧ P = h + ∑ j ∈ range (k / 2 + 1), (u j + x j) := by
  by_cases hks : k + s = 0
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ s = 0 := by omega
    refine ⟨P, mem_hodgeDeRham_of_form hP.1 hP.2 (diracInnerOn_of_mem_grade_zero _ hP.1.1),
      fun _ => 0, fun _ => 0, fun _ => zero_mem _, fun _ => zero_mem _, by simp⟩
  obtain ⟨h, hh, u, v, z, hu, hv, hz, hPd⟩ := exists_hodgeFischer hm hP.1
  refine ⟨h, hh, u, fun j => projD m s k (z j), hu, fun j => ⟨projD_mem_radialZ hm (hz j),
    projD_mem (radialZ_le_form j (hz j))⟩, ?_⟩
  have e := congrArg (projD m s k) hPd
  rw [projD_of_closed hks hP.1 hP.2, map_add, map_sum] at e
  rw [e, projD_of_closed hks (hodgeDeRham_le_formPolynomials _ _ hh)
    (mem_hodgeDeRham_iff_form.1 hh).2.1]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨huP, hud, -⟩ := radialU_spec (hu j)
  obtain ⟨-, -, hvx⟩ := radialV_spec (hv j)
  rw [map_add, map_add, projD_of_closed hks huP hud, projD_apply (v j), hvx, map_zero,
    smul_zero, add_zero]

/-- **[DLS11, Lemma 4 (c)]**: for `m ≥ 1`, every `P ∈ Ker^s_k d*` is
`h + ∑_j (v_j + y_j)` with `h ∈ H^s_k`, `v_j ∈ r^{2j}V^s_{k−2j}`, `y_j ∈ Y^s_{k,j}`; the sum is
direct by (7), and every such sum is coclosed. -/
theorem exists_kernel_diracInnerOn (hm : 0 < m) {P : CliffordPolynomial m}
    (hP : P ∈ formKernel m s k 𝔡⁻) :
    ∃ h ∈ hodgeDeRhamSubmodule m s k, ∃ v y : ℕ → CliffordPolynomial m,
      (∀ j, v j ∈ radialFormPiece (hodgeVSubmodule m s (k - 2 * j)) j) ∧
      (∀ j, y j ∈ hodgeYSubmodule m s k j) ∧ P = h + ∑ j ∈ range (k / 2 + 1), (v j + y j) := by
  rcases Nat.lt_or_ge m s with hms | hms
  · refine ⟨0, zero_mem _, fun _ => 0, fun _ => 0, fun _ => zero_mem _, fun _ => zero_mem _, ?_⟩
    simp [eq_zero_of_mem_gradePolynomials_of_lt hms hP.1.1]
  by_cases hks : s = m ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := hks
    refine ⟨P, mem_hodgeDeRham_of_form hP.1 ?_ hP.2, fun _ => 0, fun _ => 0, fun _ => zero_mem _,
      fun _ => zero_mem _, by simp⟩
    exact eq_zero_of_mem_gradePolynomials_of_lt (Nat.lt_succ_self s)
      (diracOuterOn_mem_gradePolynomials _ hP.1.1)
  have hks' : s < m ∨ k ≠ 0 := by omega
  obtain ⟨h, hh, u, v, z, hu, hv, hz, hPd⟩ := exists_hodgeFischer hm hP.1
  refine ⟨h, hh, v, fun j => projD' m s k (z j), hv, fun j => ⟨projD'_mem_radialZ hm (hz j),
    projD'_mem (radialZ_le_form j (hz j))⟩, ?_⟩
  have e := congrArg (projD' m s k) hPd
  rw [projD'_of_coclosed hks' hP.1 hP.2, map_add, map_sum] at e
  rw [e, projD'_of_coclosed hks' (hodgeDeRham_le_formPolynomials _ _ hh)
    (mem_hodgeDeRham_iff_form.1 hh).2.2]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨-, -, hux⟩ := radialU_spec (hu j)
  obtain ⟨hvP, hvd, -⟩ := radialV_spec (hv j)
  rw [map_add, map_add, projD'_of_coclosed hks' hvP hvd, projD'_apply (u j), hux, map_zero,
    smul_zero, zero_add]

end Lemma4


/-! ### Lemma 4 (a) -/

section Lemma4a

variable {s k : ℕ}

/-- The coordinates of `|x|² P` are those of `P` times `∑ xᵢ²`. -/
private theorem cliffordPolynomialCoordinate_polynomialRadiusSq (P : CliffordPolynomial m)
    (A : Finset (Fin m)) :
    cliffordPolynomialCoordinate m (polynomialRadiusSq P) A =
      (∑ i : Fin m, MvPolynomial.X i ^ 2) * cliffordPolynomialCoordinate m P A := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial m) = CliffordPolynomial.tmul a p from rfl,
      polynomialRadiusSq_tmul]
    change cliffordPolynomialCoordinate m (a ⊗ₜ[ℝ] _) A = _ *
      cliffordPolynomialCoordinate m (a ⊗ₜ[ℝ] p) A
    rw [cliffordPolynomialCoordinate_tmul, cliffordPolynomialCoordinate_tmul, mul_smul_comm]
  | add P Q hP hQ => rw [radiusSq_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hP, hQ,
      mul_add]

/-- **`|x|²` is injective** for `m ≥ 1`. -/
theorem polynomialRadiusSq_injective (hm : 0 < m) :
    Function.Injective (polynomialRadiusSq (n := m)) := by
  intro P Q h
  rw [← sub_eq_zero]
  have h0 : polynomialRadiusSq (P - Q) = 0 := by
    have := map_sub (polynomialRadiusSqLinearMap (n := m)) P Q
    change polynomialRadiusSq (P - Q) = polynomialRadiusSq P - polynomialRadiusSq Q at this
    rw [this, h, sub_self]
  apply cliffordPolynomialCoordinate_injective m
  funext A
  have e := congrFun (congrArg (cliffordPolynomialCoordinate m) h0) A
  rw [cliffordPolynomialCoordinate_polynomialRadiusSq, map_zero] at e
  have hq : (∑ i : Fin m, MvPolynomial.X i ^ 2 : MvPolynomial (Fin m) ℝ) ≠ 0 := by
    intro hq
    have := congrArg (MvPolynomial.eval (fun i : Fin m => if i = ⟨0, hm⟩ then (1 : ℝ) else 0)) hq
    simp only [map_sum, map_pow, MvPolynomial.eval_X, map_zero] at this
    rw [Finset.sum_eq_single ⟨0, hm⟩ (fun b _ hb => by simp [hb]) (by simp)] at this
    simp at this
  rw [map_zero, Pi.zero_apply]
  exact (mul_eq_zero.1 e).resolve_left hq

theorem polynomialRadiusPower_injective (hm : 0 < m) (j : ℕ) :
    Function.Injective (polynomialRadiusPower (n := m) j) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih =>
    intro P Q h
    rw [polynomialRadiusPower_succ, polynomialRadiusPower_succ] at h
    exact ih (polynomialRadiusSq_injective hm h)

/-- `d(r^{2j}(r²a + w b)) = r^{2j} x ∧ (2(j + 1)a + (K + s)(2K + m + 2j + 2)b)` for
`a, b ∈ H^s_K`. -/
private theorem diracOuterOn_zElement {K : ℕ} {a b : CliffordPolynomial m}
    (ha : a ∈ hodgeDeRhamSubmodule m s K) (hb : b ∈ hodgeDeRhamSubmodule m s K) (j : ℕ) :
    𝔡⁺ (polynomialRadiusPower j (polynomialRadiusSq a + hodgeWMap m s K b)) =
      polynomialRadiusPower j (𝔵⁺ ((2 * ((j : ℝ) + 1)) • a +
        (((K : ℝ) + s) * (2 * K + m + 2 * j + 2)) • b)) := by
  have haP := hodgeDeRham_le_formPolynomials _ _ ha
  have hζ : polynomialRadiusSq a + hodgeWMap m s K b ∈ formPolynomials m s (K + 2) :=
    add_mem (polynomialRadiusSq_mem_form haP) (hodgeWMap_mem_form hb)
  have hR : 𝔵⁺ (polynomialRadiusSq a + hodgeWMap m s K b) =
      polynomialRadiusSq (𝔵⁺ (a + ((K : ℝ) + s) • b)) := by
    rw [map_add, positionOuterOn_polynomialRadiusSq, positionOuterOn_hodgeWMap, ← radiusSq_smul,
      ← radiusSq_add, map_add, map_smul]
  rw [diracOuterOn_polynomialRadiusPower_of hζ hR, map_add, diracOuterOn_polynomialRadiusSq haP,
    diracOuterOn_hodgeWMap hb, (mem_hodgeDeRham_iff_form.1 ha).2.1]
  simp only [polynomialRadiusSq, map_zero, zero_add]
  rw [← polynomialRadiusPower_real_smul, ← polynomialRadiusPower_add]
  congr 1
  simp only [map_add, map_smul]
  module

/-- `d*(r^{2j}(r²a + w b)) = r^{2j} x · (2(j + 1)a − (K + m − s)(2K + m + 2j + 2)b)`. -/
private theorem diracInnerOn_zElement {K : ℕ} {a b : CliffordPolynomial m}
    (ha : a ∈ hodgeDeRhamSubmodule m s K) (hb : b ∈ hodgeDeRhamSubmodule m s K) (j : ℕ) :
    𝔡⁻ (polynomialRadiusPower j (polynomialRadiusSq a + hodgeWMap m s K b)) =
      polynomialRadiusPower j (𝔵⁻ ((2 * ((j : ℝ) + 1)) • a -
        (((K : ℝ) + m - s) * (2 * K + m + 2 * j + 2)) • b)) := by
  have haP := hodgeDeRham_le_formPolynomials _ _ ha
  have hζ : polynomialRadiusSq a + hodgeWMap m s K b ∈ formPolynomials m s (K + 2) :=
    add_mem (polynomialRadiusSq_mem_form haP) (hodgeWMap_mem_form hb)
  have hR : 𝔵⁻ (polynomialRadiusSq a + hodgeWMap m s K b) =
      polynomialRadiusSq (𝔵⁻ (a - ((K : ℝ) + m - s) • b)) := by
    rw [map_add, positionInnerOn_polynomialRadiusSq, positionInnerOn_hodgeWMap, ← radiusSq_smul,
      ← radiusSq_add, map_sub, map_smul]
    congr 1
    module
  rw [diracInnerOn_polynomialRadiusPower_of hζ hR, map_add, diracInnerOn_polynomialRadiusSq haP,
    diracInnerOn_hodgeWMap hb, (mem_hodgeDeRham_iff_form.1 ha).2.2]
  simp only [polynomialRadiusSq, map_zero, zero_add]
  rw [← polynomialRadiusPower_real_smul, ← polynomialRadiusPower_add]
  congr 1
  simp only [map_sub, map_smul]
  module

/-- An element of `r^{2j}Z^s_{k−2j}`, `2j + 2 ≤ k`, is `r^{2j}(r²a + w b)` with
`a, b ∈ H^s_{k−2j−2}`. -/
private theorem exists_zElement {j : ℕ} (hk : 2 * j + 2 ≤ k) {z : CliffordPolynomial m}
    (hz : z ∈ radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j) :
    ∃ a ∈ hodgeDeRhamSubmodule m s (k - 2 * j - 2), ∃ b ∈ hodgeDeRhamSubmodule m s (k - 2 * j - 2),
      z = polynomialRadiusPower j (polynomialRadiusSq a + hodgeWMap m s (k - 2 * j - 2) b) := by
  obtain ⟨ζ, hζ, rfl⟩ := mem_radialFormPiece.1 hz
  obtain ⟨a, ha, w, hw, rfl, -⟩ := exists_of_mem_hodgeZ hζ
  rw [hodgeWSubmodule_eq_map (by omega)] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  exact ⟨a, ha, b, hb, rfl⟩

private theorem zElement_mem {j : ℕ} (hk : 2 * j + 2 ≤ k) {a b : CliffordPolynomial m}
    (ha : a ∈ hodgeDeRhamSubmodule m s (k - 2 * j - 2))
    (hb : b ∈ hodgeDeRhamSubmodule m s (k - 2 * j - 2)) :
    polynomialRadiusPower j (polynomialRadiusSq a + hodgeWMap m s (k - 2 * j - 2) b) ∈
      radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j := by
  refine mem_radialFormPiece.2 ⟨_, add_mem_hodgeZ (by omega) ha ?_, rfl⟩
  rw [hodgeWSubmodule_eq_map (by omega)]
  exact ⟨b, hb, rfl⟩

/-- For `1 ≤ s ≤ m − 1`: `r²a + w b = 0` with `a, b ∈ H^s_K` forces `a = b = 0`. -/
private theorem eq_zero_of_radiusSq_add_hodgeWMap (hs : 1 ≤ s) (hsm : s + 1 ≤ m) {K : ℕ}
    {a b : CliffordPolynomial m} (ha : a ∈ hodgeDeRhamSubmodule m s K)
    (hb : b ∈ hodgeDeRhamSubmodule m s K) (h : polynomialRadiusSq a + hodgeWMap m s K b = 0) :
    a = 0 ∧ b = 0 := by
  have h1 := diracOuterOn_zElement ha hb 0
  have h2 := diracInnerOn_zElement ha hb 0
  rw [h, polynomialRadiusPower_zero, map_zero] at h1 h2
  simp only [polynomialRadiusPower_zero, Nat.cast_zero] at h1 h2
  have e1 := injOn_positionOuterOn (Or.inl (by omega)) (add_mem (Submodule.smul_mem _ _ ha)
    (Submodule.smul_mem _ _ hb)) (zero_mem (hodgeDeRhamSubmodule m s K))
    (by rw [← h1, map_zero])
  have e2 := injOn_positionInnerOn (Or.inl hs) (sub_mem (Submodule.smul_mem _ _ ha)
    (Submodule.smul_mem _ _ hb)) (zero_mem (hodgeDeRhamSubmodule m s K))
    (by rw [← h2, map_zero])
  have hsR : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hb0 : b = 0 := by
    have e := congrArg₂ (· - ·) e1 e2
    simp only [sub_zero] at e
    have : (((K : ℝ) + s) * (2 * K + m + 2 * 0 + 2) + ((K : ℝ) + m - s) * (2 * K + m + 2 * 0 + 2))
        • b = 0 := by
      rw [← e]; module
    refine (smul_eq_zero.1 this).resolve_left ?_
    nlinarith
  rw [hb0, smul_zero, add_zero] at e1
  exact ⟨(smul_eq_zero.1 e1).resolve_left (by norm_num), hb0⟩

/-- The parametrization of `X^s_{k,j}`: `c ↦ r^{2j}(r²(−(K + s)N c) + w(2(j + 1) c))`,
`K = k − 2j − 2`, `N = 2K + m + 2j + 2`. -/
def hodgeXMap (m s k j : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  polynomialRadiusPowerLinearMap j ∘ₗ
    ((-(((k - 2 * j - 2 : ℕ) : ℝ) + s) * (2 * ((k - 2 * j - 2 : ℕ) : ℝ) + m + 2 * j + 2)) •
        polynomialRadiusSqLinearMap +
      (2 * ((j : ℝ) + 1)) • hodgeWMap m s (k - 2 * j - 2))

/-- The parametrization of `Y^s_{k,j}`: `c ↦ r^{2j}(r²((K + m − s)N c) + w(2(j + 1) c))`. -/
def hodgeYMap (m s k j : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  polynomialRadiusPowerLinearMap j ∘ₗ
    (((((k - 2 * j - 2 : ℕ) : ℝ) + m - s) * (2 * ((k - 2 * j - 2 : ℕ) : ℝ) + m + 2 * j + 2)) •
        polynomialRadiusSqLinearMap +
      (2 * ((j : ℝ) + 1)) • hodgeWMap m s (k - 2 * j - 2))

private theorem hodgeXMap_apply (j : ℕ) (c : CliffordPolynomial m) :
    hodgeXMap m s k j c = polynomialRadiusPower j (polynomialRadiusSq
      ((-(((k - 2 * j - 2 : ℕ) : ℝ) + s) * (2 * ((k - 2 * j - 2 : ℕ) : ℝ) + m + 2 * j + 2)) • c) +
        hodgeWMap m s (k - 2 * j - 2) ((2 * ((j : ℝ) + 1)) • c)) := by
  simp [hodgeXMap, polynomialRadiusSq]

private theorem hodgeYMap_apply (j : ℕ) (c : CliffordPolynomial m) :
    hodgeYMap m s k j c = polynomialRadiusPower j (polynomialRadiusSq
      (((((k - 2 * j - 2 : ℕ) : ℝ) + m - s) * (2 * ((k - 2 * j - 2 : ℕ) : ℝ) + m + 2 * j + 2)) • c) +
        hodgeWMap m s (k - 2 * j - 2) ((2 * ((j : ℝ) + 1)) • c)) := by
  simp [hodgeYMap, polynomialRadiusSq]

end Lemma4a


section Lemma4a'

variable {s k j : ℕ}

private theorem hodgeXMap_mem_hodgeDeRham_pair (hk : 2 * j + 2 ≤ k) {c : CliffordPolynomial m}
    (hc : c ∈ hodgeDeRhamSubmodule m s (k - 2 * j - 2)) :
    hodgeXMap m s k j c ∈ radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j ∧
      hodgeYMap m s k j c ∈ radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j := by
  rw [hodgeXMap_apply, hodgeYMap_apply]
  exact ⟨zElement_mem hk (Submodule.smul_mem _ _ hc) (Submodule.smul_mem _ _ hc),
    zElement_mem hk (Submodule.smul_mem _ _ hc) (Submodule.smul_mem _ _ hc)⟩

/-- **[DLS11, Lemma 4 (a)]**: for `m ≥ 1`, `1 ≤ s ≤ m − 1`, `2j + 2 ≤ k`,
`X^s_{k,j}` is the injective image of `H^s_{k−2−2j}` under `hodgeXMap`. -/
theorem hodgeXSubmodule_eq_map (hm : 0 < m) (hs : 1 ≤ s) (hsm : s + 1 ≤ m)
    (hk : 2 * j + 2 ≤ k) :
    hodgeXSubmodule m s k j = (hodgeDeRhamSubmodule m s (k - 2 * j - 2)).map (hodgeXMap m s k j) ∧
      Set.InjOn (hodgeXMap m s k j) (hodgeDeRhamSubmodule m s (k - 2 * j - 2)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = k - 2 * j - 2 := ⟨_, rfl⟩
  have hNK : ((K : ℝ) + s) * (2 * K + m + 2 * j + 2) ≠ 0 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    positivity
  have hβ : (2 * ((j : ℝ) + 1)) ≠ 0 := by positivity
  have hX : ∀ c, hodgeXMap m s k j c = polynomialRadiusPower j (polynomialRadiusSq
      ((-((K : ℝ) + s) * (2 * (K : ℝ) + m + 2 * j + 2)) • c) +
        hodgeWMap m s K ((2 * ((j : ℝ) + 1)) • c)) := fun c => by
    rw [hodgeXMap_apply, hK]
  rw [← hK]
  refine ⟨le_antisymm (fun z hz => ?_) ?_, fun c hc c' hc' h => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := exists_zElement hk hz.1
    have hd : 𝔡⁺ (polynomialRadiusPower j
        (polynomialRadiusSq a + hodgeWMap m s (k - 2 * j - 2) b)) = 0 := hz.2.2
    rw [← hK] at ha hb hd ⊢
    rw [diracOuterOn_zElement ha hb] at hd
    have hd' := injOn_positionOuterOn (Or.inl (by omega)) (add_mem (Submodule.smul_mem _ _ ha)
      (Submodule.smul_mem _ _ hb)) (zero_mem (hodgeDeRhamSubmodule m s K))
      (by rw [map_zero]; exact polynomialRadiusPower_injective hm j (by rw [hd,
        polynomialRadiusPower_zero_value]))
    refine ⟨(2 * ((j : ℝ) + 1))⁻¹ • b, Submodule.smul_mem _ _ hb, ?_⟩
    rw [hX]
    have e : (2 * ((j : ℝ) + 1)) • a = -((((K : ℝ) + s) * (2 * K + m + 2 * j + 2)) • b) :=
      eq_neg_of_add_eq_zero_left hd'
    have e2 : a = (2 * ((j : ℝ) + 1))⁻¹ • -((((K : ℝ) + s) * (2 * K + m + 2 * j + 2)) • b) := by
      rw [← e, smul_smul, inv_mul_cancel₀ hβ, one_smul]
    have h1 : (-((K : ℝ) + s) * (2 * (K : ℝ) + m + 2 * j + 2)) • ((2 * ((j : ℝ) + 1))⁻¹ • b) =
        (2 * ((j : ℝ) + 1))⁻¹ • -((((K : ℝ) + s) * (2 * K + m + 2 * j + 2)) • b) := by
      rw [smul_smul, smul_neg, smul_smul, ← neg_smul]
      congr 1
      ring
    have h2 : (2 * ((j : ℝ) + 1)) • ((2 * ((j : ℝ) + 1))⁻¹ • b) = b := by
      rw [smul_smul, mul_inv_cancel₀ hβ, one_smul]
    rw [h1, h2, ← e2]
  · rintro _ ⟨c, hc, rfl⟩
    rw [hK] at hc
    obtain ⟨hz, -⟩ := hodgeXMap_mem_hodgeDeRham_pair hk hc
    rw [← hK] at hc
    refine ⟨hz, radialZ_le_form j hz, ?_⟩
    change 𝔡⁺ (hodgeXMap m s k j c) = 0
    rw [hX, diracOuterOn_zElement (Submodule.smul_mem _ _ hc) (Submodule.smul_mem _ _ hc)]
    rw [show (2 * ((j : ℝ) + 1)) • (-((K : ℝ) + s) * (2 * (K : ℝ) + m + 2 * j + 2)) • c +
        (((K : ℝ) + s) * (2 * K + m + 2 * j + 2)) • (2 * ((j : ℝ) + 1)) • c = 0 by module,
      map_zero, polynomialRadiusPower_zero_value]
  · rw [hX, hX] at h
    have e := polynomialRadiusPower_injective hm j h
    rw [← sub_eq_zero]
    have hab := eq_zero_of_radiusSq_add_hodgeWMap hs hsm
      (Submodule.smul_mem _ (-((K : ℝ) + s) * (2 * (K : ℝ) + m + 2 * j + 2)) (sub_mem hc hc'))
      (Submodule.smul_mem _ (2 * ((j : ℝ) + 1)) (sub_mem hc hc')) (by
        rw [smul_sub, smul_sub, radiusSq_sub, map_sub,
          show ∀ p q r t : CliffordPolynomial m, p - q + (r - t) = (p + r) - (q + t) from
            fun p q r t => by abel, e, sub_self])
    exact (smul_eq_zero.1 hab.2).resolve_left hβ

end Lemma4a'


section Lemma4aY

variable {s k j : ℕ}

/-- **[DLS11, Lemma 4 (a)]**: for `m ≥ 1`, `1 ≤ s ≤ m − 1`, `2j + 2 ≤ k`,
`Y^s_{k,j}` is the injective image of `H^s_{k−2−2j}` under `hodgeYMap`. -/
theorem hodgeYSubmodule_eq_map (hm : 0 < m) (hs : 1 ≤ s) (hsm : s + 1 ≤ m)
    (hk : 2 * j + 2 ≤ k) :
    hodgeYSubmodule m s k j = (hodgeDeRhamSubmodule m s (k - 2 * j - 2)).map (hodgeYMap m s k j) ∧
      Set.InjOn (hodgeYMap m s k j) (hodgeDeRhamSubmodule m s (k - 2 * j - 2)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = k - 2 * j - 2 := ⟨_, rfl⟩
  have hβ : (2 * ((j : ℝ) + 1)) ≠ 0 := by positivity
  have hY : ∀ c, hodgeYMap m s k j c = polynomialRadiusPower j (polynomialRadiusSq
      ((((K : ℝ) + m - s) * (2 * (K : ℝ) + m + 2 * j + 2)) • c) +
        hodgeWMap m s K ((2 * ((j : ℝ) + 1)) • c)) := fun c => by
    rw [hodgeYMap_apply, hK]
  rw [← hK]
  refine ⟨le_antisymm (fun z hz => ?_) ?_, fun c hc c' hc' h => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := exists_zElement hk hz.1
    have hd : 𝔡⁻ (polynomialRadiusPower j
        (polynomialRadiusSq a + hodgeWMap m s (k - 2 * j - 2) b)) = 0 := hz.2.2
    rw [← hK] at ha hb hd ⊢
    rw [diracInnerOn_zElement ha hb] at hd
    have hd' := injOn_positionInnerOn (Or.inl hs) (sub_mem (Submodule.smul_mem _ _ ha)
      (Submodule.smul_mem _ _ hb)) (zero_mem (hodgeDeRhamSubmodule m s K))
      (by rw [map_zero]; exact polynomialRadiusPower_injective hm j (by rw [hd,
        polynomialRadiusPower_zero_value]))
    refine ⟨(2 * ((j : ℝ) + 1))⁻¹ • b, Submodule.smul_mem _ _ hb, ?_⟩
    rw [hY]
    have e : (2 * ((j : ℝ) + 1)) • a = (((K : ℝ) + m - s) * (2 * K + m + 2 * j + 2)) • b :=
      sub_eq_zero.1 hd'
    have e2 : a = (2 * ((j : ℝ) + 1))⁻¹ • ((((K : ℝ) + m - s) * (2 * K + m + 2 * j + 2)) • b) := by
      rw [← e, smul_smul, inv_mul_cancel₀ hβ, one_smul]
    have h1 : (((K : ℝ) + m - s) * (2 * (K : ℝ) + m + 2 * j + 2)) • ((2 * ((j : ℝ) + 1))⁻¹ • b) =
        (2 * ((j : ℝ) + 1))⁻¹ • ((((K : ℝ) + m - s) * (2 * K + m + 2 * j + 2)) • b) := by
      rw [smul_smul, smul_smul]
      congr 1
      ring
    have h2 : (2 * ((j : ℝ) + 1)) • ((2 * ((j : ℝ) + 1))⁻¹ • b) = b := by
      rw [smul_smul, mul_inv_cancel₀ hβ, one_smul]
    rw [h1, h2, ← e2]
  · rintro _ ⟨c, hc, rfl⟩
    rw [hK] at hc
    obtain ⟨-, hz⟩ := hodgeXMap_mem_hodgeDeRham_pair hk hc
    rw [← hK] at hc
    refine ⟨hz, radialZ_le_form j hz, ?_⟩
    change 𝔡⁻ (hodgeYMap m s k j c) = 0
    rw [hY, diracInnerOn_zElement (Submodule.smul_mem _ _ hc) (Submodule.smul_mem _ _ hc)]
    rw [show (2 * ((j : ℝ) + 1)) • (((K : ℝ) + m - s) * (2 * (K : ℝ) + m + 2 * j + 2)) • c -
        (((K : ℝ) + m - s) * (2 * K + m + 2 * j + 2)) • (2 * ((j : ℝ) + 1)) • c = 0 by module,
      map_zero, polynomialRadiusPower_zero_value]
  · rw [hY, hY] at h
    have e := polynomialRadiusPower_injective hm j h
    rw [← sub_eq_zero]
    have hab := eq_zero_of_radiusSq_add_hodgeWMap hs hsm
      (Submodule.smul_mem _ (((K : ℝ) + m - s) * (2 * (K : ℝ) + m + 2 * j + 2)) (sub_mem hc hc'))
      (Submodule.smul_mem _ (2 * ((j : ℝ) + 1)) (sub_mem hc hc')) (by
        rw [smul_sub, smul_sub, radiusSq_sub, map_sub,
          show ∀ p q r t : CliffordPolynomial m, p - q + (r - t) = (p + r) - (q + t) from
            fun p q r t => by abel, e, sub_self])
    exact (smul_eq_zero.1 hab.2).resolve_left hβ

/-- **[DLS11, Lemma 4 (a)]**: `r^{2j}Z^s_{k−2j} = X^s_{k,j} ⊕ Y^s_{k,j}` for `m ≥ 1`,
`1 ≤ s ≤ m − 1`, `2j + 2 ≤ k`. -/
theorem hodgeX_sup_hodgeY (hm : 0 < m) (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 2 * j + 2 ≤ k) :
    hodgeXSubmodule m s k j ⊔ hodgeYSubmodule m s k j =
        radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j ∧
      Disjoint (hodgeXSubmodule m s k j) (hodgeYSubmodule m s k j) := by
  obtain ⟨K, hK⟩ : ∃ K, K = k - 2 * j - 2 := ⟨_, rfl⟩
  have hβ : (2 * ((j : ℝ) + 1)) ≠ 0 := by positivity
  have hsR : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hD : (2 * (K : ℝ) + m) * (2 * K + m + 2 * j + 2) ≠ 0 := by positivity
  refine ⟨le_antisymm (sup_le inf_le_left inf_le_left) fun z hz => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := exists_zElement hk hz
    rw [← hK] at ha hb ⊢
    set B := (2 * ((j : ℝ) + 1))⁻¹ • b
    set E := a + (((K : ℝ) + s) * (2 * K + m + 2 * j + 2)) • B
    set c2 := ((2 * (K : ℝ) + m) * (2 * K + m + 2 * j + 2))⁻¹ • E
    set c1 := B - c2
    have hB : B ∈ hodgeDeRhamSubmodule m s K := Submodule.smul_mem _ _ hb
    have hc2 : c2 ∈ hodgeDeRhamSubmodule m s K :=
      Submodule.smul_mem _ _ (add_mem ha (Submodule.smul_mem _ _ hB))
    have hc1 : c1 ∈ hodgeDeRhamSubmodule m s K := sub_mem hB hc2
    have hX := (hodgeXSubmodule_eq_map hm hs hsm hk).1
    have hY := (hodgeYSubmodule_eq_map hm hs hsm hk).1
    rw [← hK] at hX hY
    have mX : hodgeXMap m s k j c1 ∈ hodgeXSubmodule m s k j := hX ▸ ⟨c1, hc1, rfl⟩
    have mY : hodgeYMap m s k j c2 ∈ hodgeYSubmodule m s k j := hY ▸ ⟨c2, hc2, rfl⟩
    convert Submodule.add_mem_sup mX mY using 1
    rw [hodgeXMap_apply, hodgeYMap_apply, ← hK, ← polynomialRadiusPower_add]
    congr 1
    have ea : (-((K : ℝ) + s) * (2 * (K : ℝ) + m + 2 * j + 2)) • c1 +
        (((K : ℝ) + m - s) * (2 * (K : ℝ) + m + 2 * j + 2)) • c2 = a := by
      have key : (-((K : ℝ) + s) * (2 * (K : ℝ) + m + 2 * j + 2)) • c1 +
          (((K : ℝ) + m - s) * (2 * (K : ℝ) + m + 2 * j + 2)) • c2 =
          a + (((2 * (K : ℝ) + m) * (2 * K + m + 2 * j + 2)) *
            ((2 * (K : ℝ) + m) * (2 * K + m + 2 * j + 2))⁻¹ - 1) • E := by
        simp only [c1, c2, E]
        module
      rw [key, mul_inv_cancel₀ hD, sub_self, zero_smul, add_zero]
    have eb : (2 * ((j : ℝ) + 1)) • c1 + (2 * ((j : ℝ) + 1)) • c2 = b := by
      rw [← smul_add, show c1 + c2 = B by simp only [c1]; abel, smul_smul, mul_inv_cancel₀ hβ,
        one_smul]
    rw [← ea, ← eb, radiusSq_add, map_add]
    abel
  · rw [Submodule.disjoint_def]
    intro z hzX hzY
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_zElement hk hzX.1
    have hd : 𝔡⁺ (polynomialRadiusPower j
        (polynomialRadiusSq a + hodgeWMap m s (k - 2 * j - 2) b)) = 0 := hzX.2.2
    have hd2 : 𝔡⁻ (polynomialRadiusPower j
        (polynomialRadiusSq a + hodgeWMap m s (k - 2 * j - 2) b)) = 0 := hzY.2.2
    rw [← hK] at ha hb hd hd2 ⊢
    rw [diracOuterOn_zElement ha hb] at hd
    rw [diracInnerOn_zElement ha hb] at hd2
    have e1 := injOn_positionOuterOn (Or.inl (by omega)) (add_mem (Submodule.smul_mem _ _ ha)
      (Submodule.smul_mem _ _ hb)) (zero_mem (hodgeDeRhamSubmodule m s K))
      (by rw [map_zero]; exact polynomialRadiusPower_injective hm j (by rw [hd,
        polynomialRadiusPower_zero_value]))
    have e2 := injOn_positionInnerOn (Or.inl hs) (sub_mem (Submodule.smul_mem _ _ ha)
      (Submodule.smul_mem _ _ hb)) (zero_mem (hodgeDeRhamSubmodule m s K))
      (by rw [map_zero]; exact polynomialRadiusPower_injective hm j (by rw [hd2,
        polynomialRadiusPower_zero_value]))
    have hb0 : b = 0 := by
      have e := congrArg₂ (· - ·) e1 e2
      simp only [sub_zero] at e
      have : (((K : ℝ) + s) * (2 * K + m + 2 * j + 2) + ((K : ℝ) + m - s) *
          (2 * K + m + 2 * j + 2)) • b = 0 := by
        rw [← e]; module
      refine (smul_eq_zero.1 this).resolve_left ?_
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    rw [hb0, smul_zero, add_zero] at e1
    rw [(smul_eq_zero.1 e1).resolve_left hβ, hb0, map_zero]
    simp [polynomialRadiusSq]

/-- **[DLS11, Lemma 4 (a)]**, `X ≅ H^s_{k−2−2j}`. -/
def hodgeXEquiv (hm : 0 < m) (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 2 * j + 2 ≤ k) :
    hodgeDeRhamSubmodule m s (k - 2 * j - 2) ≃ₗ[ℝ] hodgeXSubmodule m s k j :=
  (linearEquivMapOfInjOn _ _ (hodgeXSubmodule_eq_map hm hs hsm hk).2).trans
    (LinearEquiv.ofEq _ _ (hodgeXSubmodule_eq_map hm hs hsm hk).1.symm)

/-- **[DLS11, Lemma 4 (a)]**, `Y ≅ H^s_{k−2−2j}`. -/
def hodgeYEquiv (hm : 0 < m) (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 2 * j + 2 ≤ k) :
    hodgeDeRhamSubmodule m s (k - 2 * j - 2) ≃ₗ[ℝ] hodgeYSubmodule m s k j :=
  (linearEquivMapOfInjOn _ _ (hodgeYSubmodule_eq_map hm hs hsm hk).2).trans
    (LinearEquiv.ofEq _ _ (hodgeYSubmodule_eq_map hm hs hsm hk).1.symm)

/-- **The printed Lemma 4 (a) fails for `s = 0`**: `X^0_{2,0} = r²H^0_0 ∩ Ker d = 0`, since
`d(r² a) = 2 x ∧ a ≠ 0` for a nonzero constant `a`; the printed `X^0_{2,0} ≅ H^0_0 = ℝ` is false. -/
theorem hodgeXSubmodule_zero_two_zero (hm : 0 < m) : hodgeXSubmodule m 0 2 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_zElement (k := 2) (j := 0) (by norm_num) hz.1
  have hd : 𝔡⁺ (polynomialRadiusPower 0 (polynomialRadiusSq a + hodgeWMap m 0 0 b)) = 0 := hz.2.2
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.sub_self] at ha hb hd ⊢
  rw [hodgeWMap_eq_zero_of_mem (Or.inl rfl) hb, add_zero, polynomialRadiusPower_zero] at hd ⊢
  rw [diracOuterOn_polynomialRadiusSq (hodgeDeRham_le_formPolynomials _ _ ha),
    (mem_hodgeDeRham_iff_form.1 ha).2.1] at hd
  simp only [polynomialRadiusSq, map_zero, zero_add] at hd
  have hx : 𝔵⁺ a = 0 := (smul_eq_zero.1 hd).resolve_left (by norm_num)
  have := injOn_positionOuterOn (Or.inl hm) ha (zero_mem _) (by rw [hx, map_zero])
  rw [this]
  exact map_zero (polynomialRadiusSqLinearMap (n := m))

/-- **The printed Lemma 4 (a) fails for `s = 0`**: for `m ≥ 2`, `X^0_{2,0}` is not isomorphic to
`H^0_0`, which is one-dimensional. -/
theorem not_nonempty_hodgeDeRham_equiv_hodgeX (hm : 2 ≤ m) :
    ¬ Nonempty (hodgeDeRhamSubmodule m 0 (2 - 2 * 0 - 2) ≃ₗ[ℝ] hodgeXSubmodule m 0 2 0) := by
  rintro ⟨e⟩
  have h1 := finrank_hodgeDeRhamSubmodule hm (Nat.zero_le m) 0
  rw [e.finrank_eq, hodgeXSubmodule_zero_two_zero (by omega), finrank_bot] at h1
  simp [hodgeDeRhamDim] at h1

end Lemma4aY

end CliffordAnalysis
