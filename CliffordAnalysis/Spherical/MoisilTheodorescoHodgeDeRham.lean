/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRhamDimension

/-!
# Generalized Moisil–Théodoresco systems through Hodge–de Rham systems

[DLS11, Theorem 1 and Corollary 1, pp. 4–7], in `ℝ^m` with values in `Cl_{0,m}`:
`MT^{(r,p,q)}_k` is `gmtMonogenicSubmodule m r p q k` (the homogeneous solutions of the GMT system
of type `(r, p, q)`, grades `r + 2j`, `p ≤ j ≤ q`), `H^s_k` is `hodgeDeRhamSubmodule m s k`,
and `Φ = d|_{MT}` is `∂^+ = diracOuterOn univ` on `MT^{(r,p,q)}_k`.

* `gmtMonogenic_inf_ker_diracOuterOn` — **`Ker Φ = ⨁_{j=p}^{q} H^{r+2j}_k`**: a solution with
  `dW = 0` has every grade part in `H^{r+2j}_k`;
* `gmtMonogenic_map_diracOuterOn` — **`Im Φ = ⨁_{j=p}^{q−1} H^{r+2j+1}_{k−1}`** (`k ≥ 1`,
  `r + 2q ≤ m`): `dW^{r+2j} = −d*W^{r+2j+2}` is closed and coclosed, and conversely
  `h ∈ H^{r+2j+1}_{k−1}` is `d(A + B)` for `A ∈ P^{r+2j}_k`, `B ∈ P^{r+2j+2}_k` with `dA = h`,
  `d*A = 0`, `d*B = −h`, `dB = 0` (Lemma 1, the refined Poincaré lemmas), and `A + B ∈ MT`;
* `iSupIndep_of_le_gradePolynomials` — pieces in distinct grades are independent, so the sums are
  direct;
* `nonempty_gmtMonogenic_equiv_prod` — **`MT^{(r,p,q)}_k ≅ Ker Φ ⊕ Im Φ`**;
* `finrank_gmtMonogenicSubmodule` — **Corollary 1**: `dim MT^{(r,p,q)}_k =
  ∑_{j=p}^{q} d(k, m, r + 2j) + ∑_{j=p}^{q−1} d(k − 1, m, r + 2j + 1)`, `d(−1, m, s) = 0`.

The source builds the preimage of `Im Φ` by an induction along the grades; since the image is a
subspace, here each `H^{r+2j+1}_{k−1}` is reached separately.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔡⁺" => diracOuterOn (univ : Finset (Fin m))
local notation "𝔡⁻" => diracInnerOn (univ : Finset (Fin m))

/-! ### Pieces in distinct grades -/

/-- **Pieces in distinct grades are independent.** -/
theorem iSupIndep_of_le_gradePolynomials {ι : Type*} {g : ι → ℕ} (hg : Function.Injective g)
    {V : ι → Submodule ℝ (CliffordPolynomial m)} (hV : ∀ i, V i ≤ gradePolynomials m (g i)) :
    iSupIndep V := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h0 : ∀ y ∈ ⨆ j, ⨆ (_ : j ≠ i), V j, polyGradeProj m (g i) y = 0 := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem j y hy =>
      by_cases hj : j = i
      · subst hj
        simp only [ne_eq, not_true_eq_false, iSup_false,
          Submodule.mem_bot] at hy
        rw [hy, map_zero]
      · rw [iSup_pos hj] at hy
        exact polyGradeProj_of_mem_of_ne (hV j hy) fun h => hj (hg h)
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  rw [← polyGradeProj_of_mem (hV i hx)]
  exact h0 x hx'

/-- **The dimension of a sum of pieces in distinct grades** is the sum of the dimensions. -/
theorem finrank_biSup_of_le_gradePolynomials {g : ℕ → ℕ} (hg : Function.Injective g)
    {V : ℕ → Submodule ℝ (CliffordPolynomial m)} (hV : ∀ i, V i ≤ gradePolynomials m (g i))
    [hfin : ∀ i, FiniteDimensional ℝ (V i)] (S : Finset ℕ) :
    Module.finrank ℝ (⨆ i ∈ S, V i : Submodule ℝ (CliffordPolynomial m)) =
      ∑ i ∈ S, Module.finrank ℝ (V i) := by
  have hind := iSupIndep_of_le_gradePolynomials hg hV
  induction S using Finset.induction_on with
  | empty =>
    have h : (⨆ i ∈ (∅ : Finset ℕ), V i) = ⊥ := by simp
    rw [h, Finset.sum_empty, finrank_bot]
  | insert a S ha ih =>
    have hd : Disjoint (V a) (⨆ i ∈ S, V i) := by
      simpa using hind.disjoint_biSup (y := (S : Set ℕ)) (by simpa using ha)
    have : FiniteDimensional ℝ (⨆ i ∈ S, V i : Submodule ℝ (CliffordPolynomial m)) := by
      rw [iSup_subtype']
      exact Submodule.finiteDimensional_iSup _
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih,
      ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]

/-- **The splitting `M = (M ⊓ Ker T) ⊕ C`, `T : C ≅ T(M)`**, for a finite-dimensional `M`. -/
theorem exists_compl_ker_map (M : Submodule ℝ (CliffordPolynomial m))
    (T : Module.End ℝ (CliffordPolynomial m)) :
    ∃ C ≤ M, (M ⊓ LinearMap.ker T) ⊔ C = M ∧ Disjoint (M ⊓ LinearMap.ker T) C ∧
      Set.InjOn T C ∧ C.map T = M.map T := by
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (M ⊓ LinearMap.ker T)
  have hsup : (M ⊓ LinearMap.ker T) ⊔ C₀ ⊓ M = M := by
    rw [← sup_inf_assoc_of_le C₀ inf_le_left, hC₀.sup_eq_top, top_inf_eq]
  have hdisj : Disjoint (M ⊓ LinearMap.ker T) (C₀ ⊓ M) :=
    hC₀.disjoint.mono_right inf_le_left
  refine ⟨C₀ ⊓ M, inf_le_right, hsup, hdisj, fun x hx y hy hxy => ?_, ?_⟩
  · rw [← sub_eq_zero]
    refine (Submodule.disjoint_def.1 hdisj) _ ⟨sub_mem hx.2 hy.2, ?_⟩ (sub_mem hx hy)
    change T (x - y) = 0
    rw [map_sub, hxy, sub_self]
  · refine le_antisymm (Submodule.map_mono inf_le_right) ?_
    rintro _ ⟨W, hW, rfl⟩
    rw [← hsup] at hW
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hW
    refine ⟨c, hc, ?_⟩
    rw [map_add, show T a = 0 from ha.2, zero_add]

/-- The dimension count of the splitting: `dim M = dim (M ⊓ Ker T) + dim T(M)`. -/
private theorem finrank_eq_finrank_inf_ker_add_map (M : Submodule ℝ (CliffordPolynomial m))
    [FiniteDimensional ℝ M] (T : Module.End ℝ (CliffordPolynomial m)) :
    Module.finrank ℝ M = Module.finrank ℝ (M ⊓ LinearMap.ker T : Submodule ℝ _) +
      Module.finrank ℝ (M.map T) := by
  obtain ⟨C, hCM, hsup, hdisj, hinj, hmap⟩ := exists_compl_ker_map M T
  have hfin : FiniteDimensional ℝ C := Submodule.finiteDimensional_of_le hCM
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (M ⊓ LinearMap.ker T) C
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at e1
  rw [e1, ← hmap, (linearEquivMapOfInjOn T C hinj).finrank_eq]

/-! ### Theorem 1 -/

section Theorem1

variable {r p q k : ℕ}

private theorem isGMTGrade_iff_nat {s : ℕ} :
    IsGMTGrade (r : ℤ) p q s ↔ ∃ j ∈ Icc p q, s = r + 2 * j := by
  rw [isGMTGrade_iff]
  constructor
  · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, mem_Icc.2 ⟨h1, h2⟩, by omega⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, (mem_Icc.1 hj).1, (mem_Icc.1 hj).2, by push_cast; ring⟩

/-- The grade parts of a monogenic `W` with `dW = 0` are in `H^s_k`. -/
private theorem polyGradeProj_mem_hodgeDeRham {W : CliffordPolynomial m}
    (hW : W ∈ homogeneousMonogenicSubmodule m k) (hd : 𝔡⁺ W = 0) (s : ℕ) :
    polyGradeProj m s W ∈ hodgeDeRhamSubmodule m s k := by
  obtain ⟨hk, hD⟩ := (mem_homogeneousMonogenicSubmodule W).1 hW
  have hdg : ∀ t, 𝔡⁺ (polyGradeProj m t W) = 0 := fun t => by
    rw [← polyGradeProj_diracOuterOn, hd, map_zero]
  obtain ⟨h1, hsys⟩ := (polyGradeProj_polynomialDirac_eq_zero_iff W).1 hD
  refine mem_hodgeDeRham_of_form ⟨polyGradeProj_mem s W, polyGradeProj_mem_homogeneous s hk⟩
    (hdg s) ?_
  rcases s with _ | _ | s
  · exact diracInnerOn_of_mem_grade_zero _ (polyGradeProj_mem 0 W)
  · exact h1
  · have := hsys s
    rwa [hdg s, zero_add] at this

/-- **[DLS11, Theorem 1], the kernel**: `Ker Φ = ⨁_{j=p}^{q} H^{r+2j}_k`. -/
theorem gmtMonogenic_inf_ker_diracOuterOn :
    gmtMonogenicSubmodule m r p q k ⊓ LinearMap.ker 𝔡⁺ =
      ⨆ j ∈ Icc p q, hodgeDeRhamSubmodule m (r + 2 * j) k := by
  refine le_antisymm (fun W hW => ?_) (iSup₂_le fun j hj h hh => ⟨⟨?_, ?_⟩, ?_⟩)
  · obtain ⟨⟨hWm, hWg⟩, hd⟩ := hW
    replace hd : 𝔡⁺ W = 0 := hd
    rw [eq_sum_polyGradeProj_of_mem_coordFilter_card (G := IsGMTGrade (r : ℤ) p q) hWg]
    refine Submodule.sum_mem _ fun s hs => ?_
    obtain ⟨j, hj, rfl⟩ := isGMTGrade_iff_nat.1 (mem_filter.1 hs).2
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj
      (polyGradeProj_mem_hodgeDeRham hWm hd _))
  · exact hh.1
  · exact gradePolynomials_le_coordFilter_card (isGMTGrade_iff_nat.2 ⟨j, hj, rfl⟩) hh.2
  · exact (mem_hodgeDeRham_iff_form.1 hh).2.1

/-- `dW^{r+2j} ∈ H^{r+2j+1}_{k−1}` for a GMT solution `W`. -/
private theorem diracOuterOn_polyGradeProj_mem {W : CliffordPolynomial m}
    (hW : W ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    𝔡⁺ (polyGradeProj m s W) ∈ hodgeDeRhamSubmodule m (s + 1) (k - 1) := by
  obtain ⟨hk, hD⟩ := (mem_homogeneousMonogenicSubmodule W).1 hW
  obtain ⟨-, hsys⟩ := (polyGradeProj_polynomialDirac_eq_zero_iff W).1 hD
  have he : 𝔡⁺ (polyGradeProj m s W) = -𝔡⁻ (polyGradeProj m (s + 2) W) :=
    eq_neg_of_add_eq_zero_left (hsys s)
  refine mem_hodgeDeRham_of_form (diracOuterOn_mem_form ⟨polyGradeProj_mem s W,
    polyGradeProj_mem_homogeneous s hk⟩) (diracOuterOn_diracOuterOn _ _) ?_
  rw [he, map_neg, diracInnerOn_diracInnerOn, neg_zero]

/-- **[DLS11, Theorem 1], the image**: for `m ≥ 1`, `k ≥ 1`, `r + 2q ≤ m`,
`Im Φ = ⨁_{j=p}^{q−1} H^{r+2j+1}_{k−1}`. -/
theorem gmtMonogenic_map_diracOuterOn (hm : 0 < m) (hk : 1 ≤ k) (hrq : r + 2 * q ≤ m) :
    (gmtMonogenicSubmodule m r p q k).map 𝔡⁺ =
      ⨆ j ∈ Ico p q, hodgeDeRhamSubmodule m (r + 2 * j + 1) (k - 1) := by
  refine le_antisymm ?_ (iSup₂_le fun j hj h hh => ?_)
  · rintro _ ⟨W, ⟨hWm, hWg⟩, rfl⟩
    rw [eq_sum_polyGradeProj_of_mem_coordFilter_card (G := IsGMTGrade (r : ℤ) p q) hWg, map_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    obtain ⟨j, hj, rfl⟩ := isGMTGrade_iff_nat.1 (mem_filter.1 hs).2
    rcases lt_or_eq_of_le (mem_Icc.1 hj).2 with hjq | rfl
    · exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem
        (mem_Ico.2 ⟨(mem_Icc.1 hj).1, hjq⟩) (diracOuterOn_polyGradeProj_mem hWm _))
    · -- the top grade is closed: `dW^{r+2q} = −d*W^{r+2q+2} = 0`
      obtain ⟨-, hD⟩ := (mem_homogeneousMonogenicSubmodule W).1 hWm
      obtain ⟨-, hsys⟩ := (polyGradeProj_polynomialDirac_eq_zero_iff W).1 hD
      have h2 : polyGradeProj m (r + 2 * j + 2) W = 0 :=
        polyGradeProj_eq_zero_of_mem_coordFilter_card hWg fun h => by
          obtain ⟨i, hi, he⟩ := isGMTGrade_iff_nat.1 h
          have := (mem_Icc.1 hi).2
          omega
      have := hsys (r + 2 * j)
      rw [h2, map_zero, add_zero] at this
      rw [this]
      exact zero_mem _
  · obtain ⟨hjp, hjq⟩ := mem_Ico.1 hj
    obtain ⟨hP, hd, hδ⟩ := mem_hodgeDeRham_iff_form.1 hh
    -- `h = dA`, `d*A = 0`, `A ∈ P^{r+2j}_k`
    obtain ⟨A, hAg, hAk, hδA, hA⟩ :=
      (diracOuterOn_eq_zero_iff_exists_diracInnerOn_eq_zero hm (by omega) hP.1 hP.2).1 hd
    -- `−h = d*B`, `dB = 0`, `B ∈ P^{r+2j+2}_k`
    obtain ⟨B, hBg, hBk, hdB, hB⟩ :=
      (diracInnerOn_eq_zero_iff_exists_diracOuterOn_eq_zero hm (s := r + 2 * j + 1) (by omega)
        (neg_mem hP.1) (neg_mem hP.2)).1 (by rw [map_neg, hδ, neg_zero])
    rw [Nat.sub_add_cancel hk] at hAk hBk
    rw [Nat.add_sub_cancel] at hAg
    refine ⟨A + B, ⟨(mem_homogeneousMonogenicSubmodule _).2 ⟨add_mem hAk hBk, ?_⟩, ?_⟩, ?_⟩
    · rw [PolynomialMonogenic, ← diracOn_univ, ← diracOuterOn_add_diracInnerOn]
      simp only [LinearMap.add_apply, map_add, hδA, hdB, ← hA, ← hB]
      abel
    · exact add_mem (gradePolynomials_le_coordFilter_card (isGMTGrade_iff_nat.2
        ⟨j, mem_Icc.2 ⟨hjp, hjq.le⟩, rfl⟩) hAg)
        (gradePolynomials_le_coordFilter_card (isGMTGrade_iff_nat.2
          ⟨j + 1, mem_Icc.2 ⟨by omega, hjq⟩, by ring⟩) hBg)
    · change 𝔡⁺ (A + B) = h
      rw [map_add, hdB, add_zero, ← hA]

/-- The kernel pieces are independent: `Ker Φ` is a direct sum. -/
theorem iSupIndep_hodgeDeRham_even :
    iSupIndep fun j : Icc p q => hodgeDeRhamSubmodule m (r + 2 * j) k :=
  iSupIndep_of_le_gradePolynomials (g := fun j : Icc p q => r + 2 * j)
    (fun a b h => Subtype.ext (by simp only at h; omega)) fun _ =>
      hodgeDeRham_le_formPolynomials _ _ |>.trans inf_le_left

/-- The image pieces are independent: `Im Φ` is a direct sum. -/
theorem iSupIndep_hodgeDeRham_odd :
    iSupIndep fun j : Ico p q => hodgeDeRhamSubmodule m (r + 2 * j + 1) (k - 1) :=
  iSupIndep_of_le_gradePolynomials (g := fun j : Ico p q => r + 2 * j + 1)
    (fun a b h => Subtype.ext (by simp only at h; omega)) fun _ =>
      hodgeDeRham_le_formPolynomials _ _ |>.trans inf_le_left

/-- **[DLS11, Theorem 1]**: `MT^{(r,p,q)}_k ≅ Ker Φ ⊕ Im Φ`: `MT^{(r,p,q)}_k = Ker Φ ⊕ C` with
`Φ : C ≅ Im Φ`. -/
theorem gmtMonogenic_eq_ker_sup_compl :
    ∃ C ≤ gmtMonogenicSubmodule m r p q k,
      (gmtMonogenicSubmodule m r p q k ⊓ LinearMap.ker 𝔡⁺) ⊔ C = gmtMonogenicSubmodule m r p q k ∧
      Disjoint (gmtMonogenicSubmodule m r p q k ⊓ LinearMap.ker 𝔡⁺) C ∧ Set.InjOn 𝔡⁺ C ∧
      C.map 𝔡⁺ = (gmtMonogenicSubmodule m r p q k).map 𝔡⁺ :=
  exists_compl_ker_map _ _

end Theorem1

/-! ### Special cases -/

/-- **The GMT system of type `(r, 0, 0)` is the Hodge–de Rham system**:
`MT^{(r,0,0)}_k = H^r_k`. -/
theorem gmtMonogenicSubmodule_eq_hodgeDeRham (r k : ℕ) :
    gmtMonogenicSubmodule m r 0 0 k = hodgeDeRhamSubmodule m r k := by
  rw [gmtMonogenicSubmodule, hodgeDeRhamSubmodule, gmtPolynomials, gradePolynomials]
  congr 2
  ext A
  rw [isGMTGrade_iff_nat]
  simp

/-- `P^s_0 ⊆ Ker d`: constants have no derivatives. -/
private theorem diracOn_eq_zero_of_mem_homogeneous_zero {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m 0) : 𝔡⁺ P = 0 ∧ 𝔡⁻ P = 0 := by
  simp only [diracOuterOn, diracInnerOn, LinearMap.sum_apply, mul_apply_eq_comp]
  exact ⟨sum_eq_zero fun i _ => by rw [polyPartial_eq_zero_of_mem_homogeneous_zero i hP, map_zero],
    sum_eq_zero fun i _ => by rw [polyPartial_eq_zero_of_mem_homogeneous_zero i hP, map_zero]⟩

/-- **[DLS11, p. 4]**: `H^s_0 = P^s_0`. -/
theorem hodgeDeRhamSubmodule_zero (s : ℕ) :
    hodgeDeRhamSubmodule m s 0 = formPolynomials m s 0 :=
  le_antisymm (hodgeDeRham_le_formPolynomials s 0) fun _ hP =>
    mem_hodgeDeRham_of_form hP (diracOn_eq_zero_of_mem_homogeneous_zero hP.2).1
      (diracOn_eq_zero_of_mem_homogeneous_zero hP.2).2

/-- **[DLS11, Theorem 2 (a1)]**: `H^0_k = 0` and `H^m_k = 0` for `k ≥ 1`. -/
theorem hodgeDeRhamSubmodule_zero_top_eq_bot {k : ℕ} (hk : 1 ≤ k) :
    hodgeDeRhamSubmodule m 0 k = ⊥ ∧ hodgeDeRhamSubmodule m m k = ⊥ := by
  refine ⟨(Submodule.eq_bot_iff _).2 fun P hP => ?_, (Submodule.eq_bot_iff _).2 fun P hP => ?_⟩
  · obtain ⟨hPf, hd, -⟩ := mem_hodgeDeRham_iff_form.1 hP
    exact eq_zero_of_diracOuterOn_eq_zero_of_grade_zero (by omega) hPf.1 hPf.2 hd
  · obtain ⟨hPf, -, hδ⟩ := mem_hodgeDeRham_iff_form.1 hP
    exact eq_zero_of_diracInnerOn_eq_zero_of_grade_top (by omega) hPf.1 hPf.2 hδ

/-- **[DLS11, p. 4]**: `MT^{(r,p,q)}_0 = P^{(r,p,q)}_0`. -/
theorem gmtMonogenicSubmodule_zero_degree (r : ℤ) (p q : ℕ) :
    gmtMonogenicSubmodule m r p q 0 =
      gmtPolynomials m r p q ⊓ (homogeneousCliffordSubmodule m 0).restrictScalars ℝ := by
  refine le_antisymm (fun P hP => ⟨hP.2, hP.1.1⟩) fun P hP => ⟨?_, hP.1⟩
  refine (mem_homogeneousMonogenicSubmodule P).2 ⟨hP.2, ?_⟩
  rw [PolynomialMonogenic, ← diracOn_univ, ← diracOuterOn_add_diracInnerOn, LinearMap.add_apply,
    (diracOn_eq_zero_of_mem_homogeneous_zero hP.2).1,
    (diracOn_eq_zero_of_mem_homogeneous_zero hP.2).2, add_zero]

/-! ### Corollary 1 -/

/-- **[DLS11, Corollary 1]**: for `m ≥ 2`, `r + 2q ≤ m`, `dim MT^{(r,p,q)}_k =
∑_{j=p}^{q} d(k, m, r + 2j) + ∑_{j=p}^{q−1} d(k − 1, m, r + 2j + 1)`, with `d(−1, m, s) = 0`. -/
theorem finrank_gmtMonogenicSubmodule (hm : 2 ≤ m) {r p q : ℕ} (hrq : r + 2 * q ≤ m) (k : ℕ) :
    (Module.finrank ℝ (gmtMonogenicSubmodule m r p q k) : ℝ) =
      ∑ j ∈ Icc p q, hodgeDeRhamDim k m (r + 2 * j) +
        ∑ j ∈ Ico p q, (if k = 0 then 0 else hodgeDeRhamDim (k - 1) m (r + 2 * j + 1)) := by
  set M := gmtMonogenicSubmodule m r p q k
  have hfin : FiniteDimensional ℝ M := by
    have hK : FiniteDimensional ℝ (M ⊓ LinearMap.ker 𝔡⁺ : Submodule ℝ _) := by
      rw [gmtMonogenic_inf_ker_diracOuterOn, iSup_subtype']
      exact Submodule.finiteDimensional_iSup _
    obtain ⟨C, hCM, hsup, -, hinj, hmap⟩ := exists_compl_ker_map M 𝔡⁺
    have hC : FiniteDimensional ℝ C := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hC0 : C ≤ M ⊓ LinearMap.ker 𝔡⁺ := fun x hx => ⟨hCM hx, by
          change 𝔡⁺ x = 0
          simp only [diracOuterOn, LinearMap.sum_apply, mul_apply_eq_comp]
          exact sum_eq_zero fun i _ => by
            rw [polyPartial_eq_zero_of_mem_homogeneous_zero i (hCM hx).1.1, map_zero]⟩
        exact Submodule.finiteDimensional_of_le hC0
      · have hI : FiniteDimensional ℝ (C.map 𝔡⁺) := by
          rw [hmap, gmtMonogenic_map_diracOuterOn (by omega) hk hrq, iSup_subtype']
          exact Submodule.finiteDimensional_iSup _
        exact Module.Finite.equiv (linearEquivMapOfInjOn _ C hinj).symm
    rw [← hsup]
    exact Submodule.finiteDimensional_sup _ _
  have hrn := finrank_eq_finrank_inf_ker_add_map M 𝔡⁺
  -- the kernel
  have hK : (Module.finrank ℝ (M ⊓ LinearMap.ker 𝔡⁺ : Submodule ℝ (CliffordPolynomial m)) : ℝ) =
      ∑ j ∈ Icc p q, hodgeDeRhamDim k m (r + 2 * j) := by
    rw [gmtMonogenic_inf_ker_diracOuterOn, finrank_biSup_of_le_gradePolynomials
      (g := fun j => r + 2 * j) (fun a b h => by simp only at h; omega)
      (fun _ => hodgeDeRham_le_formPolynomials _ _ |>.trans inf_le_left)]
    push_cast
    exact sum_congr rfl fun j hj => finrank_hodgeDeRhamSubmodule hm (by
      have := (mem_Icc.1 hj).2; omega) k
  -- the image
  have hI : (Module.finrank ℝ (M.map 𝔡⁺) : ℝ) =
      ∑ j ∈ Ico p q, (if k = 0 then 0 else hodgeDeRhamDim (k - 1) m (r + 2 * j + 1)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : M.map 𝔡⁺ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro _ ⟨W, hW, rfl⟩
        simp only [diracOuterOn, LinearMap.sum_apply, mul_apply_eq_comp]
        exact sum_eq_zero fun i _ => by
          rw [polyPartial_eq_zero_of_mem_homogeneous_zero i hW.1.1, map_zero]
      simp [this]
    rw [gmtMonogenic_map_diracOuterOn (by omega) hk hrq, finrank_biSup_of_le_gradePolynomials
      (g := fun j => r + 2 * j + 1) (fun a b h => by simp only at h; omega)
      (fun _ => hodgeDeRham_le_formPolynomials _ _ |>.trans inf_le_left)]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (by omega)]
    exact finrank_hodgeDeRhamSubmodule hm (by have := (mem_Ico.1 hj).2; omega) (k - 1)
  rw [← hK, ← hI]
  exact_mod_cast hrn

end CliffordAnalysis
