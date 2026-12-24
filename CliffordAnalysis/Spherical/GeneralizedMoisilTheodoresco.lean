/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRhamPoincare

/-!
# Generalized Moisil–Théodoresco systems

[Del10, §1–§2, §4.2]: for `c ∈ ℤ` and `p ≤ q`, `Cl^{(c,p,q)}_m = ⨁_{j=p}^{q} Cl^{(c+2j)}_m` (the
grades `c + 2j ≥ 0`), `gmtPolynomials m c p q` the `Cl^{(c,p,q)}_m`-valued polynomials and
`gmtMonogenicSubmodule m c p q k` the space `MT⁺(m; k; Cl^{(c,p,q)})` of its homogeneous monogenic
elements of degree `k`; the integer `c` lets `(r − 1, p, q)` make sense at `r = 0`.

* `mem_coordFilter_card_iff` — a polynomial has its coefficients in the grades `G` iff its other
  grade parts vanish; `diracOuterOn_mem_coordFilter_card`, `diracInnerOn_mem_coordFilter_card` —
  `∂^±` shift the grades by `±1`;
* `exists_polynomialLaplacian_eq_of_mem_coordFilter` — `Δ` is onto every coefficient filter;
* `polyGradeProj_polynomialDirac_eq_zero_iff` — **the system (1.11)**: `∂W = 0` iff
  `∂^−W¹ = 0` and `∂^+Wˢ + ∂^−W^{s+2} = 0` for all `s`;
* `polynomialDirac_eq_zero_iff_gmtSystem` — **the generalized Moisil–Théodoresco system (1.13),
  (2.6)**: for `W ∈ Cl^{(r,p,q)}`, `∂W = 0` iff `∂^−W^{r+2p} = 0`,
  `∂^+W^{r+2j} + ∂^−W^{r+2j+2} = 0` (`p ≤ j < q`) and `∂^+W^{r+2q} = 0`;
* `exists_harmonic_polynomialDirac_eq_of_mem_gmt` — **Lemma 4.3**: for `p < q`, `−1 ≤ c`,
  `c + 2q ≤ m`, every `W ∈ MT⁺(m; k; Cl^{(c,p,q)})` is `∂H` for a harmonic
  `H ∈ H(m; k + 1) ⊗ Cl^{(c+1,p,q−1)}`; the converse `∂H` monogenic for harmonic `H` is `∂² = −Δ`.

## The argument

Lemma 4.3 is the source's construction: the extreme grades of the system give `∂^−W^{c+2p} = 0` and
`∂^+W^{c+2q} = 0`, Lemma 3.3 primitives `W^{c+2p} = ∂^−X` with `∂^+X = 0` and `W^{c+2q} = ∂^+Y` with
`∂^−Y = 0`, and the middle grades are `ΔZ` (the Laplacian is onto); then `H = X + Y − ∂Z` has
`∂H = W`, and `ΔH = −∂²H = −∂W = 0`.  For `c + 2p = −1` there is no bottom grade and `X = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ### Filters by sets of grades -/

private theorem cliffordCoordFilter_mul_of_imp {p q : Finset (Fin m) → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ A, p A → q A) :
    cliffordCoordFilter q * cliffordCoordFilter p = cliffordCoordFilter p := by
  apply (euclideanCliffordBasis m).ext
  intro B
  simp only [mul_apply_eq_comp, euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial]
  by_cases hB : p B
  · simp [hB, h B hB, cliffordCoordFilter_monomial]
  · simp [hB]

/-- Filters are monotone in their condition. -/
theorem coordFilterPolynomials_mono {p q : Finset (Fin m) → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ A, p A → q A) :
    coordFilterPolynomials p ≤ coordFilterPolynomials q := by
  intro P hP
  rw [mem_coordFilterPolynomials] at hP ⊢
  rw [← hP, ← mul_apply_eq_comp, polyCoeffMap_mul, cliffordCoordFilter_mul_of_imp h]

/-- The filter is a projection onto the filtered polynomials. -/
theorem polyCoeffMap_cliffordCoordFilter_mem (p : Finset (Fin m) → Prop) [DecidablePred p]
    (P : CliffordPolynomial m) :
    polyCoeffMap (cliffordCoordFilter p) P ∈ coordFilterPolynomials p := by
  rw [mem_coordFilterPolynomials, ← mul_apply_eq_comp, polyCoeffMap_mul,
    cliffordCoordFilter_mul_of_imp fun _ h => h]

theorem polynomialLaplacian_mem_coordFilter {p : Finset (Fin m) → Prop} [DecidablePred p]
    {P : CliffordPolynomial m} (hP : P ∈ coordFilterPolynomials p) :
    polynomialLaplacian P ∈ coordFilterPolynomials p := by
  rw [mem_coordFilterPolynomials] at hP ⊢
  rw [polyCoeffMap_polynomialLaplacian, hP]

/-- **`Δ` is onto every coefficient filter**: for `m ≥ 1` a filtered `P` homogeneous of degree `k`
is `ΔR` for a filtered `R` homogeneous of degree `k + 2`. -/
theorem exists_polynomialLaplacian_eq_of_mem_coordFilter (hm : 0 < m)
    {p : Finset (Fin m) → Prop} [DecidablePred p] {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ coordFilterPolynomials p) (hPk : P ∈ homogeneousCliffordSubmodule m k) :
    ∃ R ∈ coordFilterPolynomials p, R ∈ homogeneousCliffordSubmodule m (k + 2) ∧
      polynomialLaplacian R = P := by
  set R₀ := polynomialPosition (polynomialPosition (cliffordFischerCorrection m P))
  refine ⟨polyCoeffMap (cliffordCoordFilter p) R₀, polyCoeffMap_cliffordCoordFilter_mem p R₀,
    polyCoeffMap_mem_homogeneous _ (polynomialPosition_polynomialPosition_mem_homogeneous
      (cliffordFischerCorrection_mem_homogeneous hPk)), ?_⟩
  rw [← polyCoeffMap_polynomialLaplacian,
    polynomialLaplacian_polynomialPosition_cliffordFischerCorrection hm]
  exact hP

section Grades

variable {G G' : ℕ → Prop} [DecidablePred G] [DecidablePred G']

theorem polyGradeProj_eq_zero_of_mem_coordFilter_card {P : CliffordPolynomial m}
    (hP : P ∈ coordFilterPolynomials fun A : Finset (Fin m) => G A.card) {s : ℕ} (hs : ¬G s) :
    polyGradeProj m s P = 0 := by
  rw [polyGradeProj, gradeProj_eq_cliffordCoordFilter]
  exact polyCoeffMap_eq_zero_of_disjoint (q := fun A : Finset (Fin m) => A.card = s)
    (fun A hA h => hs (h ▸ hA)) hP

theorem gradePolynomials_le_coordFilter_card {s : ℕ} (hs : G s) :
    gradePolynomials m s ≤ coordFilterPolynomials fun A : Finset (Fin m) => G A.card :=
  coordFilterPolynomials_mono fun A hA => by simpa [show A.card = s from hA] using hs

private theorem polyGradeProj_mem_coordFilter_card {s : ℕ} (hs : G s) (P : CliffordPolynomial m) :
    polyGradeProj m s P ∈ coordFilterPolynomials fun A : Finset (Fin m) => G A.card :=
  gradePolynomials_le_coordFilter_card hs (polyGradeProj_mem s P)

/-- A filtered polynomial is the sum of its grade parts in the filter. -/
theorem eq_sum_polyGradeProj_of_mem_coordFilter_card {P : CliffordPolynomial m}
    (hP : P ∈ coordFilterPolynomials fun A : Finset (Fin m) => G A.card) :
    P = ∑ s ∈ (range (m + 1)).filter G, polyGradeProj m s P := by
  conv_lhs => rw [← sum_polyGradeProj P]
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rfl
  · exact polyGradeProj_eq_zero_of_mem_coordFilter_card hP h

/-- **A polynomial has its coefficients in the grades `G` iff its other grade parts vanish.** -/
theorem mem_coordFilter_card_iff {P : CliffordPolynomial m} :
    P ∈ (coordFilterPolynomials fun A : Finset (Fin m) => G A.card) ↔
      ∀ s, ¬G s → polyGradeProj m s P = 0 := by
  refine ⟨fun hP s hs => polyGradeProj_eq_zero_of_mem_coordFilter_card hP hs, fun h => ?_⟩
  rw [← sum_polyGradeProj P]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : G s
  · exact polyGradeProj_mem_coordFilter_card hs P
  · rw [h s hs]; exact zero_mem _

/-- `∂_S •` vanishes on scalar-valued polynomials. -/
theorem diracInnerOn_of_mem_grade_zero (S : Finset (Fin m)) {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m 0) : diracInnerOn S P = 0 := by
  rw [← sum_polyGradeProj (diracInnerOn S P)]
  refine sum_eq_zero fun t _ => ?_
  rw [polyGradeProj_diracInnerOn, polyGradeProj_of_mem_of_ne hP (by omega), map_zero]

/-- `∂_S ∧` raises the grades by one. -/
theorem diracOuterOn_mem_coordFilter_card (h : ∀ s, G s → G' (s + 1)) (S : Finset (Fin m))
    {P : CliffordPolynomial m}
      (hP : P ∈ coordFilterPolynomials fun A : Finset (Fin m) => G A.card) :
    diracOuterOn S P ∈ coordFilterPolynomials fun A : Finset (Fin m) => G' A.card := by
  rw [eq_sum_polyGradeProj_of_mem_coordFilter_card hP, map_sum]
  exact Submodule.sum_mem _ fun s hs => gradePolynomials_le_coordFilter_card
    (h s (mem_filter.1 hs).2) (diracOuterOn_mem_gradePolynomials S (polyGradeProj_mem s P))

/-- `∂_S •` lowers the grades by one. -/
theorem diracInnerOn_mem_coordFilter_card (h : ∀ s, G (s + 1) → G' s) (S : Finset (Fin m))
    {P : CliffordPolynomial m}
      (hP : P ∈ coordFilterPolynomials fun A : Finset (Fin m) => G A.card) :
    diracInnerOn S P ∈ coordFilterPolynomials fun A : Finset (Fin m) => G' A.card := by
  rw [eq_sum_polyGradeProj_of_mem_coordFilter_card hP, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rcases s with _ | s
  · rw [diracInnerOn_of_mem_grade_zero S (polyGradeProj_mem 0 P)]; exact zero_mem _
  · have := diracInnerOn_mem_gradePolynomials S (polyGradeProj_mem (s + 1) P)
    rw [Nat.add_sub_cancel] at this
    exact gradePolynomials_le_coordFilter_card (h s (mem_filter.1 hs).2) this

/-- `∂_S` moves the grades by `±1`. -/
private theorem diracOn_mem_coordFilter_card (hplus : ∀ s, G s → G' (s + 1))
    (hminus : ∀ s, G (s + 1) → G' s)
    (S : Finset (Fin m)) {P : CliffordPolynomial m}
    (hP : P ∈ coordFilterPolynomials fun A : Finset (Fin m) => G A.card) :
    diracOn S P ∈ coordFilterPolynomials fun A : Finset (Fin m) => G' A.card := by
  rw [← diracOuterOn_add_diracInnerOn, LinearMap.add_apply]
  exact add_mem (diracOuterOn_mem_coordFilter_card hplus S hP)
    (diracInnerOn_mem_coordFilter_card hminus S hP)

end Grades

/-! ### The system (1.11) -/

/-- **[Del10, (1.11)]**: `∂W = 0` iff its grade parts vanish: `∂^−W¹ = 0` and
`∂^+Wˢ + ∂^−W^{s+2} = 0` for every `s`. -/
theorem polyGradeProj_polynomialDirac_eq_zero_iff (W : CliffordPolynomial m) :
    polynomialDirac W = 0 ↔ diracInnerOn univ (polyGradeProj m 1 W) = 0 ∧
      ∀ s, diracOuterOn univ (polyGradeProj m s W) +
        diracInnerOn univ (polyGradeProj m (s + 2) W) = 0 := by
  rw [← diracOn_univ]
  constructor
  · intro h
    refine ⟨by rw [← polyGradeProj_zero_diracOn, h, map_zero], fun s => ?_⟩
    rw [← polyGradeProj_succ_diracOn, h, map_zero]
  · rintro ⟨h0, hs⟩
    rw [← sum_polyGradeProj (diracOn univ W)]
    refine sum_eq_zero fun g _ => ?_
    rcases g with _ | s
    · rw [polyGradeProj_zero_diracOn, h0]
    · rw [polyGradeProj_succ_diracOn, hs s]

/-! ### Generalized Moisil–Théodoresco systems -/

/-- The grades `c + 2j`, `p ≤ j ≤ q`, of `Cl^{(c,p,q)}`. -/
def IsGMTGrade (c : ℤ) (p q s : ℕ) : Prop :=
  ∃ j ∈ Finset.Icc p q, (s : ℤ) = c + 2 * j

instance (c : ℤ) (p q : ℕ) : DecidablePred (IsGMTGrade c p q) := fun s => by
  unfold IsGMTGrade; infer_instance

theorem isGMTGrade_iff {c : ℤ} {p q s : ℕ} :
    IsGMTGrade c p q s ↔ ∃ j : ℕ, p ≤ j ∧ j ≤ q ∧ (s : ℤ) = c + 2 * j := by
  simp [IsGMTGrade, and_assoc]

/-- **`Cl^{(c,p,q)}_m`-valued polynomials**: coefficients in the grades `c + 2j`, `p ≤ j ≤ q`. -/
def gmtPolynomials (m : ℕ) (c : ℤ) (p q : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  coordFilterPolynomials fun A : Finset (Fin m) => IsGMTGrade c p q A.card

/-- **`MT⁺(m; k; Cl^{(c,p,q)})`**: the `Cl^{(c,p,q)}_m`-valued homogeneous monogenic polynomials of
degree `k`, the homogeneous solutions of the generalized Moisil–Théodoresco system of type
`(c, p, q)` [Del10, §1, p. 150]. -/
def gmtMonogenicSubmodule (m : ℕ) (c : ℤ) (p q k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  homogeneousMonogenicSubmodule m k ⊓ gmtPolynomials m c p q

theorem gmtPolynomials_mono {c c' : ℤ} {p q p' q' : ℕ}
    (h : ∀ s, IsGMTGrade c p q s → IsGMTGrade c' p' q' s) :
    gmtPolynomials m c p q ≤ gmtPolynomials m c' p' q' :=
  coordFilterPolynomials_mono fun _ hA => h _ hA

/-- **[Del10, (1.13), (2.6)]**: for `W ∈ Cl^{(r,p,q)}`, `∂W = 0` iff `∂^−W^{r+2p} = 0`,
`∂^+W^{r+2j} + ∂^−W^{r+2j+2} = 0` for `p ≤ j < q`, and `∂^+W^{r+2q} = 0`. -/
theorem polynomialDirac_eq_zero_iff_gmtSystem {r p q : ℕ} {W : CliffordPolynomial m}
    (hW : W ∈ gmtPolynomials m r p q) :
    polynomialDirac W = 0 ↔ diracInnerOn univ (polyGradeProj m (r + 2 * p) W) = 0 ∧
      (∀ j ∈ Finset.Ico p q, diracOuterOn univ (polyGradeProj m (r + 2 * j) W) +
        diracInnerOn univ (polyGradeProj m (r + 2 * (j + 1)) W) = 0) ∧
      diracOuterOn univ (polyGradeProj m (r + 2 * q) W) = 0 := by
  have hz : ∀ s, ¬IsGMTGrade r p q s → polyGradeProj m s W = 0 := fun s hs =>
    polyGradeProj_eq_zero_of_mem_coordFilter_card hW hs
  rw [polyGradeProj_polynomialDirac_eq_zero_iff]
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨?_, fun j _ => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (r + 2 * p) with h | h
      · rw [h]; exact diracInnerOn_of_mem_grade_zero _ (polyGradeProj_mem 0 W)
      · rcases (show r + 2 * p = 1 ∨ 2 ≤ r + 2 * p by omega) with h1 | h2
        · rw [h1]; exact h0
        · have := hs (r + 2 * p - 2)
          rwa [hz (r + 2 * p - 2) (fun ⟨j, hj, he⟩ => by simp at hj; omega), map_zero, zero_add,
            show r + 2 * p - 2 + 2 = r + 2 * p by omega] at this
    · have := hs (r + 2 * j)
      rwa [show r + 2 * j + 2 = r + 2 * (j + 1) by ring] at this
    · have := hs (r + 2 * q)
      rwa [hz (r + 2 * q + 2) (fun ⟨j, hj, he⟩ => by simp at hj; omega), map_zero,
        add_zero] at this
  · rintro ⟨hb, hm, ht⟩
    refine ⟨?_, fun s => ?_⟩
    · by_cases h1 : IsGMTGrade r p q 1
      · obtain ⟨j, hj, he⟩ := h1
        simp at hj
        have : r + 2 * p = 1 := by omega
        rwa [this] at hb
      · rw [hz 1 h1, map_zero]
    · by_cases hsg : IsGMTGrade r p q s
      · obtain ⟨j, hj, he⟩ := hsg
        simp at hj
        have hs : s = r + 2 * j := by omega
        subst hs
        rcases lt_or_eq_of_le hj.2 with hjq | rfl
        · rw [show r + 2 * j + 2 = r + 2 * (j + 1) by ring]
          exact hm j (mem_Ico.2 ⟨hj.1, hjq⟩)
        · rw [hz (r + 2 * j + 2) (fun ⟨i, hi, he⟩ => by simp at hi; omega), map_zero, add_zero]
          exact ht
      · rw [hz s hsg, map_zero, zero_add]
        by_cases hs2 : IsGMTGrade r p q (s + 2)
        · obtain ⟨j, hj, he⟩ := hs2
          simp at hj
          have hjp : j = p := by
            by_contra hne
            exact hsg ⟨j - 1, by simp; omega, by push_cast [show 1 ≤ j by omega]; omega⟩
          subst hjp
          rwa [show s + 2 = r + 2 * j by omega]
        · rw [hz (s + 2) hs2, map_zero]

/-! ### Lemma 4.3 -/

private theorem isGMTGrade_of {c : ℤ} {p q s j : ℕ} (hpj : p ≤ j) (hjq : j ≤ q)
    (h : (s : ℤ) = c + 2 * j) : IsGMTGrade c p q s :=
  ⟨j, mem_Icc.2 ⟨hpj, hjq⟩, h⟩

private theorem polyGradeProj_polyGradeProj (s t : ℕ) (P : CliffordPolynomial m) :
    polyGradeProj m s (polyGradeProj m t P) = if t = s then polyGradeProj m s P else 0 := by
  split_ifs with h
  · subst h; exact polyGradeProj_of_mem (polyGradeProj_mem t P)
  · exact polyGradeProj_of_mem_of_ne (polyGradeProj_mem t P) h

private theorem polyGradeProj_sum_filter_eq (s : ℕ) (c : ℤ) (P : CliffordPolynomial m) :
    polyGradeProj m s (∑ t ∈ (range (m + 1)).filter (fun t : ℕ => (t : ℤ) = c), polyGradeProj m t P) =
      if (s : ℤ) = c then polyGradeProj m s P else 0 := by
  rw [map_sum]
  simp_rw [polyGradeProj_polyGradeProj]
  rw [sum_ite_eq']
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (mem_filter.1 h1).2 h2
  · rw [mem_filter, not_and] at h1
    rw [polyGradeProj_eq_zero_of_mem_coordFilter_card (G := fun t => t ≤ m)
      (coordFilterPolynomials_mono (p := fun _ => True) (fun A _ => by
        simpa using A.card_le_univ) (by
          rw [mem_coordFilterPolynomials]
          rw [show cliffordCoordFilter (fun _ : Finset (Fin m) => True) = 1 from
            (euclideanCliffordBasis m).ext fun B => by
              simp [euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial]]
          rw [polyCoeffMap_one]; rfl)) (fun hs => h1 (mem_range.2 (by omega)) h2)]
  · rfl

/-- **[Del10, Lemma 4.3]**: for `m ≥ 1`, `p < q`, `−1 ≤ c` and `c + 2q ≤ m`, every
`W ∈ MT⁺(m; k; Cl^{(c,p,q)})` is `∂H` for a harmonic `H ∈ H(m; k + 1) ⊗ Cl^{(c+1,p,q−1)}`. -/
theorem exists_harmonic_polynomialDirac_eq_of_mem_gmt (hm : 0 < m) {c : ℤ} {p q k : ℕ}
    (hpq : p < q) (hc : -1 ≤ c) (hcq : c + 2 * q ≤ m) {W : CliffordPolynomial m}
    (hW : W ∈ gmtMonogenicSubmodule m c p q k) :
    ∃ H ∈ gmtPolynomials m (c + 1) p (q - 1), H ∈ homogeneousHarmonicSubmodule m (k + 1) ∧
      polynomialDirac H = W := by
  obtain ⟨hWm, hWg⟩ := hW
  obtain ⟨hWk, hWD⟩ := (mem_homogeneousMonogenicSubmodule W).mp hWm
  have hz : ∀ s, ¬IsGMTGrade c p q s → polyGradeProj m s W = 0 := fun s hs =>
    polyGradeProj_eq_zero_of_mem_coordFilter_card hWg hs
  obtain ⟨h0, hs⟩ := (polyGradeProj_polynomialDirac_eq_zero_iff W).mp hWD
  -- the top grade `b = c + 2q`
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = c + 2 * q := ⟨(c + 2 * q).toNat, by omega⟩
  have hb1 : 1 ≤ b := by omega
  have hWB : diracOuterOn univ (polyGradeProj m b W) = 0 := by
    have := hs b
    rwa [hz (b + 2) (fun ⟨j, hj, he⟩ => by simp at hj; push_cast at he; omega), map_zero,
      add_zero] at this
  obtain ⟨Y, hYs, hYk, hYi, hYW⟩ := (diracOuterOn_eq_zero_iff_exists_diracInnerOn_eq_zero hm hb1
    (polyGradeProj_mem b W) (polyGradeProj_mem_homogeneous b hWk)).mp hWB
  -- the bottom grade `c + 2p`, if it is `≥ 0`
  set WA := ∑ t ∈ (range (m + 1)).filter (fun t : ℕ => (t : ℤ) = c + 2 * p), polyGradeProj m t W
  have hWAk : WA ∈ homogeneousCliffordSubmodule m k :=
    Submodule.sum_mem _ fun t _ => polyGradeProj_mem_homogeneous t hWk
  obtain ⟨X, hXg, hXk, hXo, hXW⟩ : ∃ X ∈ gmtPolynomials m (c + 1) p (q - 1),
      X ∈ homogeneousCliffordSubmodule m (k + 1) ∧ diracOuterOn univ X = 0 ∧
      diracInnerOn univ X = WA := by
    by_cases ha : 0 ≤ c + 2 * p
    · obtain ⟨a, ha'⟩ : ∃ a : ℕ, (a : ℤ) = c + 2 * p := ⟨(c + 2 * p).toNat, by omega⟩
      have hab : a < b := by omega
      have hWA : WA = polyGradeProj m a W := by
        simp only [WA, ← ha', Nat.cast_inj]
        rw [filter_eq' (range (m + 1)) a]
        simp [show a < m + 1 by omega]
      have hWAi : diracInnerOn univ (polyGradeProj m a W) = 0 := by
        rcases a with _ | a
        · exact diracInnerOn_of_mem_grade_zero _ (polyGradeProj_mem 0 W)
        · rcases a with _ | a
          · exact h0
          · have := hs a
            rwa [hz a (fun ⟨j, hj, he⟩ => by simp at hj; omega), map_zero,
              zero_add] at this
      obtain ⟨X, hXs, hXk, hXo, hXW⟩ := (diracInnerOn_eq_zero_iff_exists_diracOuterOn_eq_zero hm
        (by omega) (polyGradeProj_mem a W) (polyGradeProj_mem_homogeneous a hWk)).mp hWAi
      refine ⟨X, gradePolynomials_le_coordFilter_card
        (isGMTGrade_of le_rfl (by omega) (by push_cast; omega)) hXs, hXk, hXo, ?_⟩
      rw [hWA, hXW]
    · refine ⟨0, zero_mem _, zero_mem _, map_zero _, ?_⟩
      rw [map_zero]
      refine (sum_eq_zero fun t ht => ?_).symm
      exact absurd (mem_filter.1 ht).2 (by omega)
  -- the middle grades
  set D := W - WA - polyGradeProj m b W
  have hDk : D ∈ homogeneousCliffordSubmodule m k :=
    sub_mem (sub_mem hWk hWAk) (polyGradeProj_mem_homogeneous b hWk)
  have hDg : D ∈ gmtPolynomials m c (p + 1) (q - 1) := by
    rw [gmtPolynomials, mem_coordFilter_card_iff]
    intro s hsg
    simp only [D, WA, map_sub, polyGradeProj_sum_filter_eq, polyGradeProj_polyGradeProj]
    by_cases hsb : b = s
    · subst hsb
      simp only [show ¬((b : ℤ) = c + 2 * p) by omega, ite_false, ite_true, sub_zero, sub_self]
    · simp only [hsb, ite_false, sub_zero]
      split_ifs with hsa
      · exact sub_self _
      · rw [sub_zero]
        exact hz s fun ⟨j, hj, he⟩ => by
          simp at hj
          exact hsg ⟨j, by simp; omega, he⟩
  obtain ⟨Z, hZg, hZk, hZ⟩ := exists_polynomialLaplacian_eq_of_mem_coordFilter hm hDg hDk
  have hDirac : ∀ P : CliffordPolynomial m, polynomialDirac P =
      diracOuterOn univ P + diracInnerOn univ P := fun P => by
    rw [← diracOn_univ, ← diracOuterOn_add_diracInnerOn, LinearMap.add_apply]
  set H := X + Y - polynomialDirac Z
  have hHD : polynomialDirac H = W := by
    have h1 : polynomialDirac X = WA := by rw [hDirac, hXo, hXW, zero_add]
    have h2 : polynomialDirac Y = polyGradeProj m b W := by rw [hDirac, hYi, ← hYW, add_zero]
    have h3 : polynomialDirac (polynomialDirac Z) = -D := by rw [polynomialDirac_sq, hZ]
    simp only [H, ← diracOn_univ, map_sub, map_add] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    simp only [D]
    abel
  refine ⟨H, sub_mem (add_mem hXg (gradePolynomials_le_coordFilter_card
      (isGMTGrade_of (show p ≤ q - 1 by omega) le_rfl (by
        have : ((q - 1 : ℕ) : ℤ) = q - 1 := by omega
        push_cast [this]; omega)) hYs)) ?_, ?_, hHD⟩
  · rw [← diracOn_univ]
    exact diracOn_mem_coordFilter_card
      (fun s ⟨j, hj, he⟩ => ⟨j, by simp at hj ⊢; omega, by push_cast; omega⟩)
      (fun s ⟨j, hj, he⟩ => ⟨j - 1, by simp at hj ⊢; omega,
        by simp at hj; push_cast [show 1 ≤ j by omega] at he ⊢; omega⟩) _ hZg
  · rw [mem_homogeneousHarmonicSubmodule]
    refine ⟨sub_mem (add_mem hXk hYk) ?_, ?_⟩
    · have := polynomialDirac_mem_homogeneous hZk
      rwa [show k + 2 - 1 = k + 1 by omega] at this
    · rw [PolynomialHarmonic, ← neg_eq_zero, ← polynomialDirac_sq, hHD, hWD]

/-! ### Even and odd parts -/

/-- **`Cl⁺ = Cl^{(0,0,q)}`** for `n ≤ 2q + 1`: the even grades are `0, 2, …, 2q`. -/
theorem gmtPolynomials_zero_eq_even {n q : ℕ} (h : n ≤ 2 * q + 1) :
    gmtPolynomials n 0 0 q = coordFilterPolynomials fun A : Finset (Fin n) => Even A.card := by
  refine le_antisymm (coordFilterPolynomials_mono fun A ⟨j, _, he⟩ => ⟨j, by omega⟩)
    (coordFilterPolynomials_mono fun A ⟨j, hj⟩ => ⟨j, by
      have := A.card_le_univ; simp at this; simp; omega, by omega⟩)

/-- **`Cl⁻ = Cl^{(1,0,q)}`** for `n ≤ 2q + 2`: the odd grades are `1, 3, …, 2q + 1`. -/
theorem gmtPolynomials_one_eq_odd {n q : ℕ} (h : n ≤ 2 * q + 2) :
    gmtPolynomials n 1 0 q = coordFilterPolynomials fun A : Finset (Fin n) => Odd A.card := by
  refine le_antisymm (coordFilterPolynomials_mono fun A ⟨j, _, he⟩ => ⟨j, by omega⟩)
    (coordFilterPolynomials_mono fun A ⟨j, hj⟩ => ⟨j, by
      have := A.card_le_univ; simp at this; simp; omega, by omega⟩)

/-- **`Cl⁻ = Cl^{(−1,0,q)}`** for `n ≤ 2q`: the odd grades are `1, 3, …, 2q − 1`. -/
theorem gmtPolynomials_neg_one_eq_odd {n q : ℕ} (h : n ≤ 2 * q) :
    gmtPolynomials n (-1) 0 q = coordFilterPolynomials fun A : Finset (Fin n) => Odd A.card := by
  refine le_antisymm (coordFilterPolynomials_mono fun A ⟨j, _, he⟩ => ⟨j - 1, by omega⟩)
    (coordFilterPolynomials_mono fun A ⟨j, hj⟩ => ⟨j + 1, by
      have := A.card_le_univ; simp at this; simp; omega, by push_cast; omega⟩)

/-- **[Del10, (2.2), (2.5)]**: `W = W⁺ + W⁻`, and `W` is monogenic iff `W⁺` and `W⁻` are. -/
theorem polynomialDirac_eq_zero_iff_even_odd (W : CliffordPolynomial m) :
    W = polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin m) => Even A.card) W +
        polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin m) => Odd A.card) W ∧
      (polynomialDirac W = 0 ↔
        polynomialDirac (polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin m) =>
          Even A.card) W) = 0 ∧
        polynomialDirac (polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin m) =>
          Odd A.card) W) = 0) := by
  set E := polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin m) => Even A.card) W
  set O := polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin m) => Odd A.card) W
  have hsum : W = E + O := by
    have hL : cliffordCoordFilter (fun A : Finset (Fin m) => Even A.card) +
        cliffordCoordFilter (fun A : Finset (Fin m) => Odd A.card) = 1 := by
      apply (euclideanCliffordBasis m).ext
      intro B
      simp only [LinearMap.add_apply, euclideanCliffordBasis_eq_monomial,
        cliffordCoordFilter_monomial, one_apply_eq_self]
      rcases Nat.even_or_odd B.card with h | h
      · simp [h, Nat.not_odd_iff_even.2 h]
      · simp [h, Nat.not_even_iff_odd.2 h]
    rw [← LinearMap.add_apply, ← polyCoeffMap_add, hL, polyCoeffMap_one]; rfl
  refine ⟨hsum, ?_⟩
  have hE : E ∈ coordFilterPolynomials fun A : Finset (Fin m) => Even A.card :=
    polyCoeffMap_cliffordCoordFilter_mem _ W
  have hO : O ∈ coordFilterPolynomials fun A : Finset (Fin m) => Odd A.card :=
    polyCoeffMap_cliffordCoordFilter_mem _ W
  have hDE : polynomialDirac E ∈ coordFilterPolynomials fun A : Finset (Fin m) => Odd A.card := by
    rw [← diracOn_univ]
    exact diracOn_mem_coordFilter_card (G := Even) (fun s hs => hs.add_one)
      (fun s hs => by simpa [Nat.even_add_one] using hs) _ hE
  have hDO : polynomialDirac O ∈ coordFilterPolynomials fun A : Finset (Fin m) => Even A.card := by
    rw [← diracOn_univ]
    exact diracOn_mem_coordFilter_card (G := Odd) (fun s hs => hs.add_one)
      (fun s hs => by simpa [Nat.odd_add_one] using hs) _ hO
  rw [hsum, ← polynomialDiracLinearMap_apply, map_add, polynomialDiracLinearMap_apply,
    polynomialDiracLinearMap_apply]
  constructor
  · intro h
    have h1 := congrArg (polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin m) => Odd A.card)) h
    rw [map_add, map_zero, show polyCoeffMap _ (polynomialDirac E) = polynomialDirac E from hDE,
      polyCoeffMap_eq_zero_of_disjoint (fun A h1 h2 => Nat.not_even_iff_odd.2 h2 h1) hDO,
      add_zero] at h1
    rw [h1, zero_add] at h
    exact ⟨h1, h⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, add_zero]

/-- **[Del10, Lemma 4.3], (ii) ⇒ (i)**: `∂H` is in `MT⁺(m; k; Cl^{(c,p,q)})` for a harmonic
`H ∈ H(m; k + 1) ⊗ Cl^{(c+1,p,q−1)}`, `1 ≤ q`. -/
theorem polynomialDirac_mem_gmtMonogenic_of_harmonic {c : ℤ} {p q k : ℕ} (hq : 1 ≤ q)
    {H : CliffordPolynomial m} (hH : H ∈ gmtPolynomials m (c + 1) p (q - 1))
    (hHh : H ∈ homogeneousHarmonicSubmodule m (k + 1)) :
    polynomialDirac H ∈ gmtMonogenicSubmodule m c p q k := by
  rw [mem_homogeneousHarmonicSubmodule] at hHh
  refine ⟨(mem_homogeneousMonogenicSubmodule _).2 ⟨?_, ?_⟩, ?_⟩
  · simpa using polynomialDirac_mem_homogeneous hHh.1
  · rw [PolynomialMonogenic, polynomialDirac_sq,
      show polynomialLaplacian H = 0 from hHh.2, neg_zero]
  · rw [← diracOn_univ]
    exact diracOn_mem_coordFilter_card
      (fun s ⟨j, hj, he⟩ => ⟨j + 1, by simp at hj ⊢; omega, by push_cast; omega⟩)
      (fun s ⟨j, hj, he⟩ => ⟨j, by simp at hj ⊢; omega, by push_cast at he ⊢; omega⟩) _ hH

/-- **[Del10, Lemma 4.3]**: for `m ≥ 1`, `p < q`, `−1 ≤ c`, `c + 2q ≤ m` and `W` homogeneous of
degree `k` with values in `Cl^{(c,p,q)}`, `W ∈ MT⁺(m; k; Cl^{(c,p,q)})` iff `W = ∂H` for a harmonic
`H ∈ H(m; k + 1) ⊗ Cl^{(c+1,p,q−1)}`. -/
theorem mem_gmtMonogenic_iff_exists_harmonic (hm : 0 < m) {c : ℤ} {p q k : ℕ} (hpq : p < q)
    (hc : -1 ≤ c) (hcq : c + 2 * q ≤ m) {W : CliffordPolynomial m} :
    W ∈ gmtMonogenicSubmodule m c p q k ↔ ∃ H ∈ gmtPolynomials m (c + 1) p (q - 1),
      H ∈ homogeneousHarmonicSubmodule m (k + 1) ∧ polynomialDirac H = W :=
  ⟨exists_harmonic_polynomialDirac_eq_of_mem_gmt hm hpq hc hcq,
    fun ⟨_, hH, hHh, hHW⟩ => hHW ▸ polynomialDirac_mem_gmtMonogenic_of_harmonic (by omega) hH hHh⟩

end CliffordAnalysis
