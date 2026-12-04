/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stokes's theorem on the standard simplex

For a `p`-form `ω : ℝ^{p+1} → ℝ^{p+1} [⋀^Fin p]→L[ℝ] F` (mathlib's differential forms, values in a
complete normed space `F`) of class `C¹` on an open set containing the standard simplex
`Δ^{p+1} = {x : xᵢ ≥ 0, ∑ xᵢ ≤ 1}`,

`∫_{Δ^{p+1}} dω = ∑_{i=0}^{p+1} (−1)ⁱ ∫_{Δᵖ} Fᵢ*ω`,

with the affine face maps `F₀ y = (1 − ∑ y, y)` and `F_{j+1} y = (y₀, …, y_{j−1}, 0, y_j, …)`:

* `simplexSet n` — the standard simplex with vertices `0, e₀, …, e_{n−1}`, compact, of positive
  finite volume;
* `simplexFace p i`, `simplexFaceLinear p i` — the face maps and their linear parts
  (`hasFDerivAt_simplexFace`, `simplexFace_mapsTo`);
* `simplexIntegral ω = ∫_{Δᵖ} ω(x)(e₀, …, e_{p−1}) dx` — the integral of a top-degree form;
* `alternating_sub_cons` — for an alternating `p`-linear `f`,
  `f(e₁ − e₀, …, e_p − e₀) = ∑ⱼ (−1)ʲ f(e₀, …, êⱼ, …, e_p)`;
* `integral_fderiv_simplexSet` — the fundamental theorem of calculus in the coordinate `xⱼ` on the
  simplex: `∫_Δ ∂ⱼg = ∫_{Δᵖ} g(Pⱼy) − ∫_{Δᵖ} g(y with xⱼ = 0)`, `Pⱼy` the point of the slanted face;
* `integral_comp_simplexSlant` — the slanted face read through `F₀`: the vertex permutation of `Δᵖ`
  preserves the integral (its Jacobian has `|det| = 1` because it maps `Δᵖ` onto itself);
* `simplexIntegral_extDeriv` — **Stokes's theorem on the simplex**.

The proof strategy (integrate each coordinate derivative along its own coordinate, then compare
the slanted face with `F₀` by a vertex permutation) follows the outline of the TauCeti formalization
of Stokes's theorem; the proofs here are written independently.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset Filter Topology

namespace ClassicalAnalysis

/-! ## The simplex -/

/-- **The standard simplex** `Δⁿ = {x ∈ ℝⁿ : xᵢ ≥ 0, ∑ xᵢ ≤ 1}`, vertices `0, e₀, …, e_{n−1}`. -/
def simplexSet (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem mem_simplexSet {n : ℕ} {x : Fin n → ℝ} :
    x ∈ simplexSet n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := Iff.rfl

theorem isClosed_simplexSet (n : ℕ) : IsClosed (simplexSet n) := by
  have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  show IsClosed ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1})
  exact h1.inter (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i)
    continuous_const)

theorem simplexSet_subset_Icc (n : ℕ) : simplexSet n ⊆ Set.Icc 0 1 := fun _ hx =>
  ⟨fun i => hx.1 i, fun i => (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans
    hx.2⟩

theorem isCompact_simplexSet (n : ℕ) : IsCompact (simplexSet n) :=
  isCompact_Icc.of_isClosed_subset (isClosed_simplexSet n) (simplexSet_subset_Icc n)

theorem measurableSet_simplexSet (n : ℕ) : MeasurableSet (simplexSet n) :=
  (isClosed_simplexSet n).measurableSet

theorem volume_simplexSet_lt_top (n : ℕ) : volume (simplexSet n) < ⊤ :=
  (isCompact_simplexSet n).measure_lt_top

theorem volume_simplexSet_pos (n : ℕ) : 0 < volume (simplexSet n) := by
  set V : Set (Fin n → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}
  have hV : IsOpen V := by
    have h1 : IsOpen {x : Fin n → ℝ | ∀ i, 0 < x i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    show IsOpen ({x : Fin n → ℝ | ∀ i, 0 < x i} ∩ {x | ∑ i, x i < 1})
    exact h1.inter (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const)
  have hne : V.Nonempty := by
    refine ⟨fun _ => 1 / (2 * (n + 1)), fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  exact (hV.measure_pos volume hne).trans_le
    (measure_mono fun x hx => ⟨fun i => (hx.1 i).le, hx.2.le⟩)

theorem volume_real_simplexSet_ne_zero (n : ℕ) : volume.real (simplexSet n) ≠ 0 :=
  (ENNReal.toReal_pos (volume_simplexSet_pos n).ne' (volume_simplexSet_lt_top n).ne).ne'

/-! ## `Fin.insertNth` on real tuples -/

section InsertNth

variable {p : ℕ}

theorem insertNth_add_insertNth (j : Fin (p + 1)) (a b : ℝ) (u v : Fin p → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) j a u + Fin.insertNth (α := fun _ => ℝ) j b v =
      Fin.insertNth (α := fun _ => ℝ) j (a + b) (u + v) := by
  funext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp

theorem smul_insertNth (j : Fin (p + 1)) (c a : ℝ) (u : Fin p → ℝ) :
    c • Fin.insertNth (α := fun _ => ℝ) j a u =
      Fin.insertNth (α := fun _ => ℝ) j (c * a) (c • u) := by
  funext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp

theorem insertNth_zero_zero (j : Fin (p + 1)) :
    Fin.insertNth (α := fun _ => ℝ) j 0 (0 : Fin p → ℝ) = 0 := by
  funext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp

theorem insertNth_single_zero (j : Fin (p + 1)) (t : ℝ) :
    Fin.insertNth (α := fun _ => ℝ) j t (0 : Fin p → ℝ) = t • Pi.single j 1 := by
  funext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simp
  · simp [Fin.succAbove_ne]

theorem insertNth_eq_add_smul (j : Fin (p + 1)) (t : ℝ) (y : Fin p → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) j t y =
      Fin.insertNth (α := fun _ => ℝ) j 0 y + t • Pi.single j 1 := by
  rw [← insertNth_single_zero, insertNth_add_insertNth, zero_add, add_zero]

theorem insertNth_zero_single (j : Fin (p + 1)) (k : Fin p) :
    Fin.insertNth (α := fun _ => ℝ) j 0 (Pi.single k 1 : Fin p → ℝ) =
      Pi.single (j.succAbove k) 1 := by
  funext i
  refine Fin.succAboveCases j ?_ (fun l => ?_) i
  · simp [(Fin.succAbove_ne j k).symm]
  · simp [Pi.single_apply]

theorem insertNth_mem_simplexSet_iff (j : Fin (p + 1)) (t : ℝ) (y : Fin p → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) j t y ∈ simplexSet (p + 1) ↔
      y ∈ simplexSet p ∧ 0 ≤ t ∧ t ≤ 1 - ∑ i, y i := by
  simp only [mem_simplexSet, Fin.sum_insertNth, Fin.forall_iff_succAbove j,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht, hy⟩, hs⟩
    have : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy i
    exact ⟨⟨hy, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hy, -⟩, ht, hs⟩
    exact ⟨⟨ht, hy⟩, by linarith⟩

end InsertNth

/-! ## The faces -/

/-- The point `Pⱼ y = (y₀, …, y_{j−1}, 1 − ∑ y, y_j, …)` of the slanted face `∑ x = 1`. -/
def simplexSlantPoint {p : ℕ} (j : Fin (p + 1)) (y : Fin p → ℝ) : Fin (p + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) j (1 - ∑ i, y i) y

theorem sum_simplexSlantPoint {p : ℕ} (j : Fin (p + 1)) (y : Fin p → ℝ) :
    ∑ i, simplexSlantPoint j y i = 1 := by
  simp [simplexSlantPoint, Fin.sum_insertNth]

/-- **The face maps** `F₀ y = (1 − ∑ y, y)`, `F_{j+1} y = (y₀, …, y_{j−1}, 0, y_j, …)` of
`Δ^{p+1}`. -/
def simplexFace (p : ℕ) (i : Fin (p + 2)) : (Fin p → ℝ) → (Fin (p + 1) → ℝ) :=
  Fin.cases (fun y => Fin.cons (1 - ∑ k, y k) y)
    (fun j y => Fin.insertNth (α := fun _ => ℝ) j 0 y) i

/-- The linear part `y ↦ (−∑ y, y)` of `F₀`. -/
def simplexFaceZeroLinear (p : ℕ) : (Fin p → ℝ) →ₗ[ℝ] (Fin (p + 1) → ℝ) where
  toFun y := Fin.cons (-∑ k, y k) y
  map_add' u v := by
    funext i; refine Fin.cases ?_ (fun k => ?_) i
    · simp [Finset.sum_add_distrib]; ring
    · simp
  map_smul' c u := by
    funext i; refine Fin.cases ?_ (fun k => ?_) i
    · simp [Finset.mul_sum]
    · simp

/-- The linear map `y ↦ (y₀, …, y_{j−1}, 0, y_j, …)`. -/
def simplexFaceSuccLinear {p : ℕ} (j : Fin (p + 1)) : (Fin p → ℝ) →ₗ[ℝ] (Fin (p + 1) → ℝ) where
  toFun y := Fin.insertNth (α := fun _ => ℝ) j 0 y
  map_add' u v := by rw [insertNth_add_insertNth, add_zero]
  map_smul' c u := by rw [RingHom.id_apply, smul_insertNth, mul_zero]

/-- **The linear parts of the face maps**. -/
def simplexFaceLinear (p : ℕ) (i : Fin (p + 2)) : (Fin p → ℝ) →L[ℝ] (Fin (p + 1) → ℝ) :=
  Fin.cases (LinearMap.toContinuousLinearMap (simplexFaceZeroLinear p))
    (fun j => LinearMap.toContinuousLinearMap (simplexFaceSuccLinear j)) i

theorem simplexFace_eq_add (p : ℕ) (i : Fin (p + 2)) (y : Fin p → ℝ) :
    simplexFace p i y = simplexFace p i 0 + simplexFaceLinear p i y := by
  refine Fin.cases ?_ (fun j => ?_) i
  · funext k; refine Fin.cases ?_ (fun l => ?_) k
    · simp [simplexFace, simplexFaceLinear, simplexFaceZeroLinear, sub_eq_add_neg]
    · simp [simplexFace, simplexFaceLinear, simplexFaceZeroLinear]
  · simp [simplexFace, simplexFaceLinear, simplexFaceSuccLinear]

theorem hasFDerivAt_simplexFace (p : ℕ) (i : Fin (p + 2)) (y : Fin p → ℝ) :
    HasFDerivAt (simplexFace p i) (simplexFaceLinear p i) y := by
  have h : simplexFace p i = fun y => simplexFace p i 0 + simplexFaceLinear p i y :=
    funext (simplexFace_eq_add p i)
  rw [h]
  exact (simplexFaceLinear p i).hasFDerivAt.const_add _

theorem contDiff_simplexFace {n : WithTop ℕ∞} (p : ℕ) (i : Fin (p + 2)) :
    ContDiff ℝ n (simplexFace p i) := by
  have h : simplexFace p i = fun y => simplexFace p i 0 + simplexFaceLinear p i y :=
    funext (simplexFace_eq_add p i)
  rw [h]
  exact contDiff_const.add (simplexFaceLinear p i).contDiff

theorem simplexFace_zero_eq (p : ℕ) (y : Fin p → ℝ) :
    simplexFace p 0 y = simplexSlantPoint 0 y := by
  simp [simplexFace, simplexSlantPoint, Fin.insertNth_zero']

theorem simplexFace_succ (p : ℕ) (j : Fin (p + 1)) (y : Fin p → ℝ) :
    simplexFace p j.succ y = Fin.insertNth (α := fun _ => ℝ) j 0 y := rfl

theorem simplexFaceLinear_zero_single (p : ℕ) (k : Fin p) :
    simplexFaceLinear p 0 (Pi.single k 1) =
      (Pi.single k.succ 1 : Fin (p + 1) → ℝ) - Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [simplexFaceLinear, simplexFaceZeroLinear, Pi.single_apply, Fin.succ_ne_zero]
  · simp [simplexFaceLinear, simplexFaceZeroLinear, Pi.single_apply, Fin.succ_inj,
      Fin.succ_ne_zero]

theorem simplexFaceLinear_succ_single (p : ℕ) (j : Fin (p + 1)) (k : Fin p) :
    simplexFaceLinear p j.succ (Pi.single k 1) = Pi.single (j.succAbove k) 1 := by
  simp [simplexFaceLinear, simplexFaceSuccLinear, insertNth_zero_single]

theorem simplexSlantPoint_mem_iff {p : ℕ} (j : Fin (p + 1)) (y : Fin p → ℝ) :
    simplexSlantPoint j y ∈ simplexSet (p + 1) ↔ y ∈ simplexSet p := by
  rw [simplexSlantPoint, insertNth_mem_simplexSet_iff]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, by linarith [h.2], le_rfl⟩

theorem simplexFace_mapsTo (p : ℕ) (i : Fin (p + 2)) :
    MapsTo (simplexFace p i) (simplexSet p) (simplexSet (p + 1)) := by
  intro y hy
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [simplexFace_zero_eq]; exact (simplexSlantPoint_mem_iff 0 y).2 hy
  · rw [simplexFace_succ, insertNth_mem_simplexSet_iff]
    have : 0 ≤ 1 - ∑ i, y i := by linarith [hy.2]
    exact ⟨hy, le_rfl, this⟩

/-! ## The integral of a top-degree form -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The integral of a `p`-form over `Δᵖ`**, `∫_{Δᵖ} ω(x)(e₀, …, e_{p−1}) dx`. -/
def simplexIntegral {p : ℕ} (ω : (Fin p → ℝ) → (Fin p → ℝ) [⋀^Fin p]→L[ℝ] F) : F :=
  ∫ x in simplexSet p, ω x (fun i => Pi.single i 1)

/-! ## An identity for alternating maps -/

/-- `f(e₁ − e₀, …, e_p − e₀) = ∑ⱼ (−1)ʲ f(e₀, …, êⱼ, …, e_p)` for an alternating `p`-linear `f`. -/
theorem alternating_sub_cons {V : Type*} [AddCommGroup V] [Module ℝ V]
    {G : Type*} [AddCommGroup G] [Module ℝ G] {p : ℕ}
    (f : V [⋀^Fin p]→ₗ[ℝ] G) (e : Fin (p + 1) → V) :
    f (fun k => e k.succ - e 0) =
      ∑ j : Fin (p + 1), ((-1 : ℝ) ^ (j : ℕ)) • f (j.removeNth e) := by
  classical
  set v : Fin p → V := fun k => e k.succ
  set u : Fin p → V := fun _ => -e 0
  have hvu : (fun k => e k.succ - e 0) = v + u := by
    funext k; simp [v, u, sub_eq_add_neg]
  set T : Finset (Fin p) → G := fun s => f (s.piecewise v u)
  have hzero : ∀ s : Finset (Fin p), s ≠ Finset.univ → (∀ k, s ≠ Finset.univ.erase k) →
      T s = 0 := by
    intro s hs hk
    obtain ⟨a, ha⟩ : ∃ a, a ∉ s := by
      by_contra h
      exact hs (Finset.eq_univ_iff_forall.2 fun x => by by_contra hx; exact h ⟨x, hx⟩)
    obtain ⟨b, hb, hab⟩ : ∃ b, b ∉ s ∧ b ≠ a := by
      by_contra h
      refine hk a (Finset.ext fun x => ?_)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro hx rfl; exact ha hx
      · intro hx; by_contra hxs; exact h ⟨x, hxs, hx⟩
    exact f.map_eq_zero_of_eq _ (i := a) (j := b)
      (by simp [Finset.piecewise_eq_of_notMem _ _ _ ha, Finset.piecewise_eq_of_notMem _ _ _ hb, u])
      hab.symm
  have hsum : ∑ s : Finset (Fin p), T s = T Finset.univ + ∑ k, T (Finset.univ.erase k) := by
    set A : Finset (Finset (Fin p)) :=
      insert Finset.univ (Finset.univ.image fun k => Finset.univ.erase k)
    have hA : ∑ s ∈ A, T s = ∑ s, T s := by
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => hzero s ?_ ?_
      · intro h; exact hs (h ▸ Finset.mem_insert_self _ _)
      · intro k h; exact hs (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, by simp, h.symm⟩))
    rw [← hA, Finset.sum_insert, Finset.sum_image]
    · intro k _ l _ h
      simp only at h
      by_contra hkl
      have : l ∈ Finset.univ.erase k := by simp [Ne.symm hkl]
      rw [h] at this; simp at this
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro k h
      have : k ∈ Finset.univ.erase k := by rw [h]; exact Finset.mem_univ k
      simp at this
  have hcycle : ∀ k : Fin p,
      Function.update v k (e 0) = (k.succ.removeNth e) ∘ Fin.cycleRange k := by
    intro k
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := k.2; omega⟩
    funext m
    rcases lt_trichotomy m k with h | rfl | h
    · rw [Function.update_of_ne h.ne, Function.comp_apply, Fin.cycleRange_of_lt h, Fin.removeNth]
      simp only [v]
      congr 1
      have hm1 : ((m + 1 : Fin (q + 1)) : ℕ) = m + 1 :=
        Fin.val_add_one_of_lt (h.trans_le (Fin.le_last k))
      rw [Fin.succAbove_of_castSucc_lt]
      · ext; simp [hm1]
      · rw [Fin.lt_def]; simp [hm1]; exact h
    · rw [Function.update_self, Function.comp_apply, Fin.cycleRange_self, Fin.removeNth,
        Fin.succAbove_of_castSucc_lt]
      · rfl
      · rw [Fin.lt_def]; simp
    · rw [Function.update_of_ne h.ne', Function.comp_apply, Fin.cycleRange_of_gt h, Fin.removeNth,
        Fin.succAbove_of_le_castSucc]
      rw [Fin.le_def]; simp; exact h
  have hk : ∀ k : Fin p, T (Finset.univ.erase k) =
      ((-1 : ℝ) ^ ((k.succ : Fin (p + 1)) : ℕ)) • f (k.succ.removeNth e) := by
    intro k
    simp only [T, Finset.piecewise_erase_univ, u]
    rw [f.map_update_neg, hcycle k, f.map_perm, Fin.sign_cycleRange, Fin.val_succ, pow_succ,
      Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    rw [mul_neg_one, neg_smul]
  rw [hvu, f.map_add_univ, hsum, Fin.sum_univ_succ]
  simp only [T, Finset.piecewise_univ, hk, Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero]
  rfl

/-! ## The slanted face -/

section Slant

variable {p : ℕ}

theorem simplexSlantPoint_eq_add (j : Fin (p + 1)) (y : Fin p → ℝ) :
    simplexSlantPoint j y = simplexFaceSuccLinear j y + (1 - ∑ i, y i) • Pi.single j 1 := by
  rw [simplexSlantPoint, insertNth_eq_add_smul]; rfl

theorem continuous_simplexSlantPoint (j : Fin (p + 1)) : Continuous (simplexSlantPoint j) := by
  have h : simplexSlantPoint j = fun y => simplexFaceSuccLinear j y +
      (1 - ∑ i, y i) • (Pi.single j 1 : Fin (p + 1) → ℝ) := funext (simplexSlantPoint_eq_add j)
  rw [h]
  exact (LinearMap.continuous_of_finiteDimensional _).add ((continuous_const.sub
    (continuous_finsetSum _ fun i _ => continuous_apply i)).smul continuous_const)

theorem continuous_simplexFace (i : Fin (p + 2)) : Continuous (simplexFace p i) :=
  (contDiff_simplexFace (n := 0) p i).continuous

/-- The vertex permutation `S_j y = tail (Pⱼ y)` of `Δᵖ`: `F₀ ∘ S_j = Pⱼ`. -/
def simplexSlantMap (j : Fin (p + 1)) (y : Fin p → ℝ) : Fin p → ℝ :=
  Fin.tail (simplexSlantPoint j y)

theorem simplexFace_zero_simplexSlantMap (j : Fin (p + 1)) (y : Fin p → ℝ) :
    simplexFace p 0 (simplexSlantMap j y) = simplexSlantPoint j y := by
  have hs := sum_simplexSlantPoint j y
  rw [Fin.sum_univ_succ] at hs
  have h0 : 1 - ∑ i, simplexSlantMap j y i = simplexSlantPoint j y 0 := by
    simp only [simplexSlantMap, Fin.tail]; linarith
  simp only [simplexFace, Fin.cases_zero, h0]
  exact Fin.cons_self_tail _

/-- The linear part `y ↦ tail (y₀, …, −∑ y, …)` of `S_j`. -/
def simplexSlantLinear (j : Fin (p + 1)) : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun y := Fin.tail (Fin.insertNth (α := fun _ => ℝ) j (-∑ i, y i) y)
  map_add' u v := by
    rw [show -∑ i, (u + v) i = -∑ i, u i + -∑ i, v i by
      simp [Finset.sum_add_distrib]; ring, ← insertNth_add_insertNth]
    rfl
  map_smul' c u := by
    rw [RingHom.id_apply, show -∑ i, (c • u) i = c * -∑ i, u i by
      simp [Finset.mul_sum], ← smul_insertNth]
    rfl

theorem simplexSlantMap_eq_add (j : Fin (p + 1)) (y : Fin p → ℝ) :
    simplexSlantMap j y = simplexSlantMap j 0 + simplexSlantLinear j y := by
  have h : simplexSlantPoint j y = simplexSlantPoint j 0 +
      Fin.insertNth (α := fun _ => ℝ) j (-∑ i, y i) y := by
    rw [simplexSlantPoint, simplexSlantPoint, insertNth_add_insertNth]
    congr 1
    · simp [sub_eq_add_neg]
    · simp
  rw [simplexSlantMap, simplexSlantMap, h]
  rfl

theorem hasFDerivAt_simplexSlantMap (j : Fin (p + 1)) (y : Fin p → ℝ) :
    HasFDerivAt (simplexSlantMap j) (LinearMap.toContinuousLinearMap (simplexSlantLinear j)) y := by
  have h : simplexSlantMap j = fun y => simplexSlantMap j 0 +
      LinearMap.toContinuousLinearMap (simplexSlantLinear j) y :=
    funext (simplexSlantMap_eq_add j)
  rw [h]
  exact (LinearMap.toContinuousLinearMap (simplexSlantLinear j)).hasFDerivAt.const_add _

theorem simplexSlantPoint_injective (j : Fin (p + 1)) :
    Function.Injective (simplexSlantPoint j) := fun y₁ y₂ h => by
  have := congrArg (Fin.removeNth j) h
  simpa [simplexSlantPoint] using this

theorem simplexSlantMap_injective (j : Fin (p + 1)) : Function.Injective (simplexSlantMap j) :=
  fun y₁ y₂ h => simplexSlantPoint_injective j (by
    rw [← simplexFace_zero_simplexSlantMap, h, simplexFace_zero_simplexSlantMap])

theorem simplexFace_zero_mem_iff (z : Fin p → ℝ) :
    simplexFace p 0 z ∈ simplexSet (p + 1) ↔ z ∈ simplexSet p := by
  rw [simplexFace_zero_eq]; exact simplexSlantPoint_mem_iff 0 z

theorem image_simplexSlantMap (j : Fin (p + 1)) :
    simplexSlantMap j '' simplexSet p = simplexSet p := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← simplexFace_zero_mem_iff, simplexFace_zero_simplexSlantMap]
    exact (simplexSlantPoint_mem_iff j y).2 hy
  · intro hz
    set w := simplexFace p 0 z
    have hw : ∑ i, w i = 1 := by
      simp only [w]; rw [simplexFace_zero_eq]; exact sum_simplexSlantPoint 0 z
    have hP : simplexSlantPoint j (Fin.removeNth j w) = w := by
      have h1 : 1 - ∑ i, Fin.removeNth j w i = w j := by
        rw [Fin.sum_univ_succAbove w j] at hw
        simp only [Fin.removeNth]; linarith
      rw [simplexSlantPoint, h1, Fin.insertNth_self_removeNth]
    refine ⟨Fin.removeNth j w, ?_, ?_⟩
    · rw [← simplexSlantPoint_mem_iff j, hP]; exact (simplexFace_zero_mem_iff z).2 hz
    · rw [simplexSlantMap, hP]
      simp [w, simplexFace]

theorem abs_det_simplexSlantLinear (j : Fin (p + 1)) :
    |(LinearMap.toContinuousLinearMap (simplexSlantLinear j)).det| = 1 := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
    (measurableSet_simplexSet p)
    (fun y _ => (hasFDerivAt_simplexSlantMap j y).hasFDerivWithinAt)
    (simplexSlantMap_injective j).injOn (fun _ => (1 : ℝ))
  rw [image_simplexSlantMap, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one] at h
  have hv := volume_real_simplexSet_ne_zero p
  field_simp at h
  linarith [h.symm]

theorem integral_comp_simplexSlantMap (j : Fin (p + 1)) (h : (Fin p → ℝ) → F) :
    ∫ y in simplexSet p, h (simplexSlantMap j y) = ∫ y in simplexSet p, h y := by
  have H := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
    (measurableSet_simplexSet p)
    (fun y _ => (hasFDerivAt_simplexSlantMap j y).hasFDerivWithinAt)
    (simplexSlantMap_injective j).injOn h
  rw [image_simplexSlantMap, abs_det_simplexSlantLinear] at H
  simp only [one_smul] at H
  exact H.symm

end Slant

/-! ## The fundamental theorem of calculus on the simplex -/

omit [NormedSpace ℝ F] in
theorem integrableOn_simplexSet {n : ℕ} {f : (Fin n → ℝ) → F}
    (hf : ContinuousOn f (simplexSet n)) : IntegrableOn f (simplexSet n) :=
  hf.integrableOn_compact (isCompact_simplexSet n)

/-- **The fundamental theorem of calculus in the coordinate `xⱼ` on `Δ^{p+1}`**:
`∫_Δ ∂ⱼg = ∫_{Δᵖ} g(Pⱼy) dy − ∫_{Δᵖ} g(y₀, …, 0, …) dy`, for `g` of class `C¹` near `Δ`. -/
theorem integral_fderiv_simplexSet [CompleteSpace F] {p : ℕ} (j : Fin (p + 1))
    {g : (Fin (p + 1) → ℝ) → F} {U : Set (Fin (p + 1) → ℝ)} (hU : IsOpen U)
    (hΔ : simplexSet (p + 1) ⊆ U) (hg : ContDiffOn ℝ 1 g U) :
    ∫ x in simplexSet (p + 1), fderiv ℝ g x (Pi.single j 1) =
      (∫ y in simplexSet p, g (simplexSlantPoint j y)) -
        ∫ y in simplexSet p, g (Fin.insertNth (α := fun _ => ℝ) j 0 y) := by
  set k : (Fin (p + 1) → ℝ) → F := fun x => fderiv ℝ g x (Pi.single j 1)
  have hk : ContinuousOn k U :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ g x := fun x hx =>
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hint : IntegrableOn k (simplexSet (p + 1)) := integrableOn_simplexSet (hk.mono hΔ)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) j
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) j).symm
  have he : ∀ q : ℝ × (Fin p → ℝ), e.symm q = Fin.insertNth (α := fun _ => ℝ) j q.1 q.2 :=
    fun q => by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  set H := (simplexSet (p + 1)).indicator k
  have hInt : Integrable (H ∘ e.symm) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).2
      (hint.integrable_indicator (measurableSet_simplexSet _))
  have h1 : ∫ x in simplexSet (p + 1), k x =
      ∫ y : Fin p → ℝ, ∫ t : ℝ, H (Fin.insertNth (α := fun _ => ℝ) j t y) := by
    rw [← integral_indicator (measurableSet_simplexSet _), ← hmp.integral_comp' H]
    rw [show (volume : Measure (ℝ × (Fin p → ℝ))) = volume.prod volume from rfl]
    rw [show (∫ x, H (e.symm x) ∂(volume.prod volume)) =
      ∫ x, (H ∘ e.symm) x ∂(volume.prod volume) from rfl, integral_prod_symm _ hInt]
    simp only [Function.comp_apply, he]
  have hpath : ∀ (y : Fin p → ℝ) (t : ℝ),
      HasDerivAt (fun t => Fin.insertNth (α := fun _ => ℝ) j t y) (Pi.single j 1) t := by
    intro y t
    have h := ((hasDerivAt_id t).smul_const (Pi.single j 1 : Fin (p + 1) → ℝ)).const_add
      (Fin.insertNth (α := fun _ => ℝ) j 0 y)
    simp only [id, one_smul] at h
    convert h using 1
    funext t; exact insertNth_eq_add_smul j t y
  have hcont : ∀ y : Fin p → ℝ, Continuous fun t => Fin.insertNth (α := fun _ => ℝ) j t y :=
    fun y => continuous_iff_continuousAt.2 fun t => (hpath y t).continuousAt
  have hinner : ∀ y : Fin p → ℝ, ∫ t : ℝ, H (Fin.insertNth (α := fun _ => ℝ) j t y) =
      (simplexSet p).indicator (fun y => g (simplexSlantPoint j y) -
        g (Fin.insertNth (α := fun _ => ℝ) j 0 y)) y := by
    intro y
    by_cases hy : y ∈ simplexSet p
    · rw [Set.indicator_of_mem hy]
      set a := 1 - ∑ i, y i
      have ha : 0 ≤ a := by have := hy.2; simp only [a]; linarith
      have hH : (fun t => H (Fin.insertNth (α := fun _ => ℝ) j t y)) =
          (Set.Icc 0 a).indicator (fun t => k (Fin.insertNth (α := fun _ => ℝ) j t y)) := by
        funext t
        by_cases ht : t ∈ Set.Icc 0 a
        · rw [Set.indicator_of_mem ht]
          exact Set.indicator_of_mem ((insertNth_mem_simplexSet_iff j t y).2 ⟨hy, ht.1, ht.2⟩) _
        · rw [Set.indicator_of_notMem ht]
          exact Set.indicator_of_notMem (fun h => ht
            ⟨((insertNth_mem_simplexSet_iff j t y).1 h).2.1,
              ((insertNth_mem_simplexSet_iff j t y).1 h).2.2⟩) _
      have hmapsU : ∀ t ∈ Set.uIcc 0 a, Fin.insertNth (α := fun _ => ℝ) j t y ∈ U := by
        intro t ht
        rw [Set.uIcc_of_le ha] at ht
        exact hΔ ((insertNth_mem_simplexSet_iff j t y).2 ⟨hy, ht.1, ht.2⟩)
      rw [hH, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ha]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => g (Fin.insertNth (α := fun _ => ℝ) j t y))]
      · rfl
      · intro t ht
        exact (hdiff _ (hmapsU t ht)).hasFDerivAt.comp_hasDerivAt t (hpath y t)
      · exact (hk.comp (hcont y).continuousOn hmapsU).intervalIntegrable
    · rw [Set.indicator_of_notMem hy]
      have : ∀ t, H (Fin.insertNth (α := fun _ => ℝ) j t y) = 0 := fun t =>
        Set.indicator_of_notMem (fun h => hy ((insertNth_mem_simplexSet_iff j t y).1 h).1) _
      simp [this]
  have hP : ContinuousOn (fun y => g (simplexSlantPoint j y)) (simplexSet p) :=
    (hg.continuousOn.mono hΔ).comp (continuous_simplexSlantPoint j).continuousOn
      fun y hy => (simplexSlantPoint_mem_iff j y).2 hy
  have hZ : ContinuousOn (fun y => g (Fin.insertNth (α := fun _ => ℝ) j 0 y))
      (simplexSet p) :=
    (hg.continuousOn.mono hΔ).comp (continuous_simplexFace (Fin.succ j)).continuousOn
      (simplexFace_mapsTo p j.succ)
  rw [h1, integral_congr_ae (Eventually.of_forall hinner),
    integral_indicator (measurableSet_simplexSet p),
    integral_sub (integrableOn_simplexSet hP) (integrableOn_simplexSet hZ)]

/-! ## Stokes's theorem on the simplex -/

/-- **Stokes's theorem on the standard simplex**: for a `p`-form `ω` of class `C¹` on an open set
containing `Δ^{p+1}`, `∫_{Δ^{p+1}} dω = ∑ᵢ (−1)ⁱ ∫_{Δᵖ} Fᵢ*ω`. -/
theorem simplexIntegral_extDeriv [CompleteSpace F] {p : ℕ}
    {ω : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) [⋀^Fin p]→L[ℝ] F}
    {U : Set (Fin (p + 1) → ℝ)} (hU : IsOpen U) (hΔ : simplexSet (p + 1) ⊆ U)
    (hω : ContDiffOn ℝ 1 ω U) :
    simplexIntegral (extDeriv ω) = ∑ i : Fin (p + 2), ((-1 : ℝ) ^ (i : ℕ)) •
      simplexIntegral (fun y => (ω (simplexFace p i y)).compContinuousLinearMap
        (simplexFaceLinear p i)) := by
  set E : Fin (p + 1) → (Fin (p + 1) → ℝ) := fun i => Pi.single i 1 with hE
  set g : Fin (p + 1) → (Fin (p + 1) → ℝ) → F := fun j x => ω x (j.removeNth E) with hgdef
  have hg : ∀ j, ContDiffOn ℝ 1 (g j) U := fun j =>
    (ContinuousAlternatingMap.apply ℝ (Fin (p + 1) → ℝ) F (j.removeNth E)).contDiff.comp_contDiffOn
      hω
  have hgc : ∀ j, ContinuousOn (g j) U := fun j => (hg j).continuousOn
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ ω x := fun x hx =>
    (hω.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hpt : ∀ x ∈ simplexSet (p + 1), extDeriv ω x E =
      ∑ j : Fin (p + 1), ((-1 : ℝ) ^ (j : ℕ)) • fderiv ℝ (g j) x (Pi.single j 1) := by
    intro x hx
    rw [extDeriv_apply (hdiff x (hΔ hx))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    rfl
  have hL : simplexIntegral (extDeriv ω) = ∑ j : Fin (p + 1), ((-1 : ℝ) ^ (j : ℕ)) •
      ((∫ y in simplexSet p, g j (simplexSlantPoint j y)) -
        ∫ y in simplexSet p, g j (Fin.insertNth (α := fun _ => ℝ) j 0 y)) := by
    rw [simplexIntegral, setIntegral_congr_fun (measurableSet_simplexSet _) hpt,
      integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_smul, integral_fderiv_simplexSet j hU hΔ (hg j)]
    · intro j _
      exact (integrableOn_simplexSet ((((hg j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
        continuousOn_const).mono hΔ)).smul _
  have hface0 : ∀ y, (ω (simplexFace p 0 y)).compContinuousLinearMap (simplexFaceLinear p 0)
      (fun i => Pi.single i 1) =
        ∑ j : Fin (p + 1), ((-1 : ℝ) ^ (j : ℕ)) • g j (simplexFace p 0 y) := by
    intro y
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simp only [Function.comp_def, simplexFaceLinear_zero_single]
    exact alternating_sub_cons (ω (simplexFace p 0 y)).toAlternatingMap E
  have hfaceS : ∀ (j : Fin (p + 1)) y,
      (ω (simplexFace p j.succ y)).compContinuousLinearMap (simplexFaceLinear p j.succ)
        (fun i => Pi.single i 1) = g j (Fin.insertNth (α := fun _ => ℝ) j 0 y) := by
    intro j y
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simp only [Function.comp_def, simplexFaceLinear_succ_single, simplexFace_succ]
    rfl
  have hR0 : simplexIntegral (fun y => (ω (simplexFace p 0 y)).compContinuousLinearMap
      (simplexFaceLinear p 0)) =
      ∑ j : Fin (p + 1),
        ((-1 : ℝ) ^ (j : ℕ)) • ∫ y in simplexSet p, g j (simplexSlantPoint j y) := by
    rw [simplexIntegral]
    simp only [hface0]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_smul, ← integral_comp_simplexSlantMap j (fun z => g j (simplexFace p 0 z))]
      simp only [simplexFace_zero_simplexSlantMap]
    · intro j _
      exact (integrableOn_simplexSet (((hgc j).mono hΔ).comp
        (continuous_simplexFace 0).continuousOn (simplexFace_mapsTo p 0))).smul _
  rw [hL]
  conv_rhs => rw [Fin.sum_univ_succ, hR0]
  simp only [simplexIntegral, hfaceS, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_sub, mul_neg_one, neg_smul, sub_eq_add_neg]

end ClassicalAnalysis
