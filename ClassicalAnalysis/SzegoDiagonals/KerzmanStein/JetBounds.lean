/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Variation.ReproducingDifferentiation
public import ClassicalAnalysis.SzegoDiagonals.Variation.CounterexampleCore
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
# Calculus of spatially weighted parameter-jet bounds

These estimates concern actual iterated Fréchet directional derivatives.
The constants may depend on the derivative word, but are uniform over the
parameter set and the auxiliary spatial index. Genuine Leibniz rules give
closure under continuous bilinear maps. Finite-order aggregation supplies
one constant for the finite family of derivative words needed by the Schur
criterion. No analytic estimate is introduced as an axiom or admission.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff NNReal

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingJetBounds

open ReproducingDifferentiation

variable {Y Z E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Every actual parameter derivative has a spatial weight bound, with
a finite nonnegative constant depending on its derivative word. -/
def HasWeightedJetBounds (U : Set Parameters) (f : Y → Parameters → E)
    (W : Y → ℝ) : Prop :=
  ∀ w : List (Fin 4), ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ U, ∀ y,
      ‖iterDirection coordinateDirection w (f y) t‖ ≤ C * W y

variable {U V : Set Parameters} {f g : Y → Parameters → E} {W W' : Y → ℝ}

theorem HasWeightedJetBounds.mono (hf : HasWeightedJetBounds U f W)
    (hV : V ⊆ U) : HasWeightedJetBounds V f W := by
  intro w
  obtain ⟨C, hC, h⟩ := hf w
  exact ⟨C, hC, fun t ht y => h t (hV ht) y⟩

theorem HasWeightedJetBounds.reindex (hf : HasWeightedJetBounds U f W)
    (a : Z → Y) : HasWeightedJetBounds U (fun z => f (a z)) (fun z => W (a z)) := by
  intro w
  obtain ⟨C, hC, h⟩ := hf w
  exact ⟨C, hC, fun t ht z => h t ht (a z)⟩

theorem HasWeightedJetBounds.mono_weight (hf : HasWeightedJetBounds U f W)
    (hWW' : ∀ y, W y ≤ W' y) : HasWeightedJetBounds U f W' := by
  intro w
  obtain ⟨C, hC, h⟩ := hf w
  exact ⟨C, hC, fun t ht y => (h t ht y).trans
    (mul_le_mul_of_nonneg_left (hWW' y) hC)⟩

theorem HasWeightedJetBounds.congr (hf : HasWeightedJetBounds U f W)
    (hU : IsOpen U) (hfg : ∀ y, EqOn (f y) (g y) U) :
    HasWeightedJetBounds U g W := by
  intro w
  obtain ⟨C, hC, h⟩ := hf w
  refine ⟨C, hC, ?_⟩
  intro t ht y
  rw [← iterDirection_congr_on hU (hfg y) coordinateDirection w ht]
  exact h t ht y

/-- Parameter-independent families have no positive-order derivatives. -/
theorem hasWeightedJetBounds_parameter_const (c : Y → E) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ y, ‖c y‖ ≤ C * W y) :
    HasWeightedJetBounds U (fun y _ => c y) W := by
  intro w
  by_cases hw : w = []
  · subst w
    exact ⟨C, hC, fun _ _ y => hc y⟩
  · refine ⟨0, le_rfl, ?_⟩
    intro t ht y
    rw [iterDirection_const coordinateDirection w hw (c y)]
    simp

theorem HasWeightedJetBounds.clm (hf : HasWeightedJetBounds U f W)
    (hU : IsOpen U) (hsf : ∀ y, ContDiffOn ℝ ∞ (f y) U) (L : E →L[ℝ] F) :
    HasWeightedJetBounds U (fun y t => L (f y t)) W := by
  intro w
  obtain ⟨C, hC, h⟩ := hf w
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro t ht y
  rw [iterDirection_comp_clm hU (hsf y) coordinateDirection w L ht]
  calc
    ‖L (iterDirection coordinateDirection w (f y) t)‖ ≤
        ‖L‖ * ‖iterDirection coordinateDirection w (f y) t‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * W y) := mul_le_mul_of_nonneg_left (h t ht y) (norm_nonneg _)
    _ = (‖L‖ * C) * W y := (mul_assoc _ _ _).symm

theorem iterDirection_add (hU : IsOpen U)
    {a b : Parameters → E} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (w : List (Fin 4)) :
    EqOn (iterDirection coordinateDirection w (fun t => a t + b t))
      (fun t => iterDirection coordinateDirection w a t +
        iterDirection coordinateDirection w b t) U := by
  induction w with
  | nil => intro t ht; rfl
  | cons i w ih =>
    intro t ht
    change direction (coordinateDirection i)
      (iterDirection coordinateDirection w (fun t => a t + b t)) t = _
    rw [direction_congr_on hU ih (coordinateDirection i) ht]
    have had := ((contDiffOn_iterDirection hU ha coordinateDirection w).contDiffAt
      (hU.mem_nhds ht)).differentiableAt (by simp)
    have hbd := ((contDiffOn_iterDirection hU hb coordinateDirection w).contDiffAt
      (hU.mem_nhds ht)).differentiableAt (by simp)
    simp only [direction, fderiv_fun_add had hbd, add_apply, iterDirection]

theorem iterDirection_sub (hU : IsOpen U)
    {a b : Parameters → E} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (w : List (Fin 4)) :
    EqOn (iterDirection coordinateDirection w (fun t => a t - b t))
      (fun t => iterDirection coordinateDirection w a t -
        iterDirection coordinateDirection w b t) U := by
  intro t ht
  have hn : iterDirection coordinateDirection w (fun s => -(b s)) t =
      -(iterDirection coordinateDirection w b t) := by
    simpa only [neg_apply, ContinuousLinearMap.id_apply] using
      iterDirection_comp_clm hU hb coordinateDirection w (-ContinuousLinearMap.id ℝ E) ht
  simp only [sub_eq_add_neg]
  rw [iterDirection_add hU ha hb.neg w ht]
  exact congrArg (fun z => iterDirection coordinateDirection w a t + z) hn

theorem HasWeightedJetBounds.add (hf : HasWeightedJetBounds U f W)
    (hg : HasWeightedJetBounds U g W) (hU : IsOpen U)
    (hsf : ∀ y, ContDiffOn ℝ ∞ (f y) U) (hsg : ∀ y, ContDiffOn ℝ ∞ (g y) U) :
    HasWeightedJetBounds U (fun y t => f y t + g y t) W := by
  intro w
  obtain ⟨C, hC, hCf⟩ := hf w
  obtain ⟨D, hD, hDg⟩ := hg w
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro t ht y
  rw [iterDirection_add hU (hsf y) (hsg y) w ht]
  calc
    ‖iterDirection coordinateDirection w (f y) t +
        iterDirection coordinateDirection w (g y) t‖ ≤
      ‖iterDirection coordinateDirection w (f y) t‖ +
        ‖iterDirection coordinateDirection w (g y) t‖ := norm_add_le _ _
    _ ≤ C * W y + D * W y := add_le_add (hCf t ht y) (hDg t ht y)
    _ = (C + D) * W y := (add_mul _ _ _).symm

theorem HasWeightedJetBounds.neg (hf : HasWeightedJetBounds U f W)
    (hU : IsOpen U) (hsf : ∀ y, ContDiffOn ℝ ∞ (f y) U) :
    HasWeightedJetBounds U (fun y t => -(f y t)) W := by
  simpa only [neg_apply, ContinuousLinearMap.id_apply] using
    hf.clm hU hsf (-ContinuousLinearMap.id ℝ E)

theorem HasWeightedJetBounds.sub (hf : HasWeightedJetBounds U f W)
    (hg : HasWeightedJetBounds U g W) (hU : IsOpen U)
    (hsf : ∀ y, ContDiffOn ℝ ∞ (f y) U) (hsg : ∀ y, ContDiffOn ℝ ∞ (g y) U) :
    HasWeightedJetBounds U (fun y t => f y t - g y t) W := by
  simpa only [sub_eq_add_neg] using
    hf.add (hg.neg hU hsg) hU hsf (fun y => (hsg y).neg)

omit [NormedSpace ℝ E] in
/-- A finite sum of individually weighted norm bounds has the sum of
their constants as a common bound. -/
theorem norm_list_sum_le_weight {ι : Type*} (l : List ι) (a : ι → E)
    (C : ι → ℝ) (W : ℝ) (h : ∀ i ∈ l, ‖a i‖ ≤ C i * W) :
    ‖(l.map a).sum‖ ≤ (l.map C).sum * W := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      ‖a i + (l.map a).sum‖ ≤ ‖a i‖ + ‖(l.map a).sum‖ := norm_add_le _ _
      _ ≤ C i * W + (l.map C).sum * W := add_le_add (h i (by simp))
        (ih (fun j hj => h j (by simp [hj])))
      _ = (C i + (l.map C).sum) * W := (add_mul _ _ _).symm

/-- Genuine mixed Leibniz differentiation multiplies spatial weights.
The constant is the finite sum over all assignments of derivative
directions to the two factors. -/
theorem HasWeightedJetBounds.bilinear
    {a : Y → Parameters → E} {b : Y → Parameters → F} {Wa Wb : Y → ℝ}
    (ha : HasWeightedJetBounds U a Wa) (hb : HasWeightedJetBounds U b Wb)
    (hU : IsOpen U) (hsa : ∀ y, ContDiffOn ℝ ∞ (a y) U)
    (hsb : ∀ y, ContDiffOn ℝ ∞ (b y) U) (hWa : ∀ y, 0 ≤ Wa y)
    (B : E →L[ℝ] F →L[ℝ] G) :
    HasWeightedJetBounds U (fun y t => B (a y t) (b y t)) (fun y => Wa y * Wb y) := by
  classical
  choose C hC hCa using ha
  choose D hD hDb using hb
  intro w
  let constants : List (Fin 4) × List (Fin 4) → ℝ :=
    fun p => ‖B‖ * C p.1 * D p.2
  refine ⟨((splits w).map constants).sum, ?_, ?_⟩
  · apply List.sum_nonneg
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    exact mul_nonneg (mul_nonneg (norm_nonneg B) (hC p.1)) (hD p.2)
  · intro t ht y
    have hsA : ContDiffOn ℝ ∞ (fun s => B (a y s)) U :=
      B.contDiff.comp_contDiffOn (hsa y)
    rw [iterDirection_clm_apply hU hsA (hsb y) coordinateDirection w ht]
    apply norm_list_sum_le_weight
    intro p hp
    rw [iterDirection_comp_clm hU (hsa y) coordinateDirection p.1 B ht]
    calc
      ‖B (iterDirection coordinateDirection p.1 (a y) t)
          (iterDirection coordinateDirection p.2 (b y) t)‖ ≤
        ‖B‖ * ‖iterDirection coordinateDirection p.1 (a y) t‖ *
          ‖iterDirection coordinateDirection p.2 (b y) t‖ := B.le_opNorm₂ _ _
      _ ≤ (‖B‖ * (C p.1 * Wa y)) * (D p.2 * Wb y) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (hCa p.1 t ht y) (norm_nonneg B))
          (hDb p.2 t ht y) (norm_nonneg _)
          (mul_nonneg (norm_nonneg B) (mul_nonneg (hC p.1) (hWa y)))
      _ = constants p * (Wa y * Wb y) := by dsimp [constants]; ring

theorem HasWeightedJetBounds.smul
    {a : Y → Parameters → ℝ} {b : Y → Parameters → E} {Wa Wb : Y → ℝ}
    (ha : HasWeightedJetBounds U a Wa) (hb : HasWeightedJetBounds U b Wb)
    (hU : IsOpen U) (hsa : ∀ y, ContDiffOn ℝ ∞ (a y) U)
    (hsb : ∀ y, ContDiffOn ℝ ∞ (b y) U) (hWa : ∀ y, 0 ≤ Wa y) :
    HasWeightedJetBounds U (fun y t => a y t • b y t) (fun y => Wa y * Wb y) :=
  ha.bilinear hb hU hsa hsb hWa (ContinuousLinearMap.lsmul ℝ ℝ)

theorem HasWeightedJetBounds.mul
    {a b : Y → Parameters → ℝ} {Wa Wb : Y → ℝ}
    (ha : HasWeightedJetBounds U a Wa) (hb : HasWeightedJetBounds U b Wb)
    (hU : IsOpen U) (hsa : ∀ y, ContDiffOn ℝ ∞ (a y) U)
    (hsb : ∀ y, ContDiffOn ℝ ∞ (b y) U) (hWa : ∀ y, 0 ≤ Wa y) :
    HasWeightedJetBounds U (fun y t => a y t * b y t) (fun y => Wa y * Wb y) :=
  ha.bilinear hb hU hsa hsb hWa (ContinuousLinearMap.mul ℝ ℝ)

/-- Finitely many derivative words have one common bound. No uniform
bound across arbitrarily high derivative orders is assumed. -/
theorem HasWeightedJetBounds.finite_order (hf : HasWeightedJetBounds U f W)
    (hW : ∀ y, 0 ≤ W y) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List (Fin 4), w.length ≤ q →
      ∀ t ∈ U, ∀ y,
        ‖iterDirection coordinateDirection w (f y) t‖ ≤ C * W y := by
  classical
  choose C hC hb using hf
  let s := (List.finite_length_le (Fin 4) q).toFinset
  refine ⟨∑ w ∈ s, C w, Finset.sum_nonneg (fun w hw => hC w), ?_⟩
  intro w hw t ht y
  have hws : w ∈ s := by simpa only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hw
  have hle : C w ≤ ∑ v ∈ s, C v :=
    Finset.single_le_sum (fun v hv => hC v) hws
  exact (hb w t ht y).trans (mul_le_mul_of_nonneg_right hle (hW y))

theorem HasWeightedJetBounds.finite_order_nnreal (hf : HasWeightedJetBounds U f W)
    (hW : ∀ y, 0 ≤ W y) (q : ℕ) :
    ∃ C : ℝ≥0, ∀ w : List (Fin 4), w.length ≤ q →
      ∀ t ∈ U, ∀ y,
        ‖iterDirection coordinateDirection w (f y) t‖ ≤ (C : ℝ) * W y := by
  obtain ⟨C, hC, hb⟩ := hf.finite_order hW q
  exact ⟨⟨C, hC⟩, hb⟩

end ClassicalAnalysis.SzegoDiagonals.ExistingJetBounds
