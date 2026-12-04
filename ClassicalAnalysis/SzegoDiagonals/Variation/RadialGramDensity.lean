/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Variation.CounterexampleCore
public import ClassicalAnalysis.SzegoDiagonals.Variation.ReproducingDifferentiation
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# The pointwise radial Gram density

For homogeneous degrees a, b in ambient dimension m, the scalar weight in
the transported boundary pairing is the density below with exponent
a + b + m - 1. Its first variation and the disappearance of distinct mixed
variations are elementary calculus facts, independent of shape regularity
of the Szegő projection.

This file does not identify this formula with a particular domain's surface
Jacobian; that geometric transport remains a separate obligation.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace ClassicalAnalysis.SzegoDiagonals.RadialGramDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear form `t ↦ ∑ᵢ tᵢ hᵢ`. -/
def radiusLinear (h : Fin 4 → ℝ) : Parameters →L[ℝ] ℝ :=
  ∑ i : Fin 4, (ContinuousLinearMap.proj i).smulRight (h i)

/-- The linear map `t ↦ ∑ᵢ tᵢ Gᵢ`. -/
def slopeLinear (G : Fin 4 → E) : Parameters →L[ℝ] E :=
  ∑ i : Fin 4, (ContinuousLinearMap.proj i).smulRight (G i)

/-- The perturbed radius `1 + ∑ᵢ tᵢ hᵢ`. -/
def radius (h : Fin 4 → ℝ) (t : Parameters) : ℝ :=
  1 + radiusLinear h t

/-- The radial Gram density `ρᵃ √(1 + |∑ᵢ tᵢ Gᵢ|²/ρ²)`, `ρ = 1 + ∑ᵢ tᵢ hᵢ`. -/
def density (a : ℕ) (h : Fin 4 → ℝ) (G : Fin 4 → E) (t : Parameters) : ℝ :=
  radius h t ^ a * Real.sqrt (1 + ‖slopeLinear G t‖ ^ 2 / radius h t ^ 2)

@[simp] theorem radius_zero (h : Fin 4 → ℝ) : radius h 0 = 1 := by
  simp [radius]

@[simp] theorem density_zero (a : ℕ) (h : Fin 4 → ℝ) (G : Fin 4 → E) :
    density a h G 0 = 1 := by
  simp [density]

theorem hasFDerivAt_radius (h : Fin 4 → ℝ) (t : Parameters) :
    HasFDerivAt (radius h) (radiusLinear h) t := by
  simpa only [Pi.add_apply, zero_add, radius] using!
    (hasFDerivAt_const (1 : ℝ) t).add (radiusLinear h).hasFDerivAt

/-- The metric square-root factor has vanishing first derivative at the ball. -/
theorem hasFDerivAt_metricFactor_zero (h : Fin 4 → ℝ) (G : Fin 4 → E) :
    HasFDerivAt
      (fun t : Parameters => Real.sqrt (1 + ‖slopeLinear G t‖ ^ 2 / radius h t ^ 2))
      (0 : Parameters →L[ℝ] ℝ) (0 : Parameters) := by
  have hs : HasFDerivAt (fun t : Parameters => ‖slopeLinear G t‖ ^ 2)
      (0 : Parameters →L[ℝ] ℝ) (0 : Parameters) := by
    simpa using ((slopeLinear G).hasFDerivAt (x := (0 : Parameters))).norm_sq
  have hi := (hasDerivAt_inv (by simp : radius h 0 ^ 2 ≠ 0)).comp_hasFDerivAt
    (0 : Parameters) ((hasFDerivAt_radius h 0).pow 2)
  have hq := hs.fun_mul hi
  have hsum := (hasFDerivAt_const (1 : ℝ) (0 : Parameters)).fun_add hq
  simpa [Function.comp_def, div_eq_mul_inv] using hsum.sqrt (by simp)

/-- The actual first Fréchet derivative of the explicit radial Gram weight. -/
theorem hasFDerivAt_density_zero (a : ℕ) (h : Fin 4 → ℝ) (G : Fin 4 → E) :
    HasFDerivAt (density a h G) ((a : ℝ) • radiusLinear h) 0 := by
  simpa [density] using!
    ((hasFDerivAt_radius h 0).pow a).fun_mul (hasFDerivAt_metricFactor_zero h G)

theorem radiusLinear_coordinate (h : Fin 4 → ℝ) (i : Fin 4) :
    radiusLinear h (coordinateDirection i) = h i := by
  simp [radiusLinear, coordinateDirection]

/-- The first variation in a single amplitude coordinate. -/
theorem directionalDerivative_density_zero (a : ℕ) (h : Fin 4 → ℝ)
    (G : Fin 4 → E) (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (density a h G) 0 =
      (a : ℝ) * h i := by
  have hd := (hasFDerivAt_density_zero a h G).comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) (0 : Parameters)).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (coordinateDirection i)))
    (by simp)
  simpa [directionalDerivative, radiusLinear_coordinate, Function.comp_def] using hd.deriv

/-- Dependence on a finite set of active coordinates, without any
global differentiability assumption. -/
def DependsOnCoordinates {V : Type*} (S : Finset (Fin 4)) (f : Parameters → V) : Prop :=
  ∀ t s : Parameters, (∀ a ∈ S, t a = s a) → f t = f s

theorem DependsOnCoordinates.preserved_by_directionalDerivative
    {S : Finset (Fin 4)} {f : Parameters → ℝ}
    (hf : DependsOnCoordinates S f) (j : Fin 4) :
    DependsOnCoordinates S (directionalDerivative (coordinateDirection j) f) := by
  intro t s hts
  unfold directionalDerivative
  congr 1
  funext r
  apply hf
  intro a ha
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hts a ha]

theorem DependsOnCoordinates.preserved_by_mixedDirectional
    {S : Finset (Fin 4)} {f : Parameters → ℝ}
    (hf : DependsOnCoordinates S f) (w : List (Fin 4)) :
    DependsOnCoordinates S (mixedDirectional (w.map coordinateDirection) f) := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact ih.preserved_by_directionalDerivative j

theorem DependsOnCoordinates.directionalDerivative_eq_zero
    {S : Finset (Fin 4)} {j : Fin 4} {f : Parameters → ℝ}
    (hf : DependsOnCoordinates S f) (hj : j ∉ S) (t : Parameters) :
    directionalDerivative (coordinateDirection j) f t = 0 := by
  have heq : (fun r : ℝ => f (t + r • coordinateDirection j)) = fun _ => f t := by
    funext r
    apply hf
    intro a ha
    have haj : a ≠ j := by
      intro h
      subst a
      exact hj ha
    simp [coordinateDirection, haj]
  simp [directionalDerivative, heq]

/-- Any inactive direction kills the mixed derivative, wherever it occurs
in the word. The totalized scalar derivatives require no smoothness. -/
theorem DependsOnCoordinates.mixedDirectional_eq_zero
    {S : Finset (Fin 4)} {f : Parameters → ℝ}
    (hf : DependsOnCoordinates S f) (w : List (Fin 4))
    (hinactive : ∃ a ∈ w, a ∉ S) :
    mixedDirectional (w.map coordinateDirection) f = 0 := by
  induction w with
  | nil => simp at hinactive
  | cons j w ih =>
      by_cases hj : j ∈ S
      · have htail : ∃ a ∈ w, a ∉ S := by
          obtain ⟨a, ha, hna⟩ := hinactive
          rcases List.mem_cons.mp ha with rfl | ha
          · exact (hna hj).elim
          · exact ⟨a, ha, hna⟩
        simp only [List.map_cons, mixedDirectional, ih htail]
        funext t
        simp [directionalDerivative]
      · funext t
        exact (hf.preserved_by_mixedDirectional w).directionalDerivative_eq_zero hj t

/-- A list of distinct labels longer than the active set contains an
inactive coordinate. -/
theorem exists_inactive_of_card_lt_length
    (S : Finset (Fin 4)) (w : List (Fin 4))
    (hnd : w.Nodup) (hlen : S.card < w.length) :
    ∃ a ∈ w, a ∉ S := by
  classical
  by_contra h
  have hsub : w.toFinset ⊆ S := by
    intro a ha
    by_contra hn
    exact h ⟨a, List.mem_toFinset.mp ha, hn⟩
  have hle := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at hle
  exact (not_lt_of_ge hle) hlen

theorem DependsOnCoordinates.mixedDirectional_nodup_eq_zero
    {S : Finset (Fin 4)} {f : Parameters → ℝ}
    (hf : DependsOnCoordinates S f) (w : List (Fin 4))
    (hnd : w.Nodup) (hlen : S.card < w.length) :
    mixedDirectional (w.map coordinateDirection) f = 0 :=
  hf.mixedDirectional_eq_zero w (exists_inactive_of_card_lt_length S w hnd hlen)

section FrechetJets

open ReproducingDifferentiation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Translation invariance of the totalized Fréchet derivative preserves
dependence on the same active coordinates, even without differentiability. -/
theorem DependsOnCoordinates.preserved_by_direction
    {S : Finset (Fin 4)} {f : Parameters → V}
    (hf : DependsOnCoordinates S f) (j : Fin 4) :
    DependsOnCoordinates S (direction (coordinateDirection j) f) := by
  intro t s hts
  have heq : (fun x : Parameters => f (x + t)) =
      (fun x : Parameters => f (x + s)) := by
    funext x
    apply hf
    intro a ha
    simp only [Pi.add_apply, hts a ha]
  have hd : fderiv ℝ f t = fderiv ℝ f s := by
    have h := congrArg (fun g : Parameters → V => fderiv ℝ g (0 : Parameters)) heq
    simpa only [fderiv_comp_add_right, zero_add] using h
  exact congrArg (fun L : Parameters →L[ℝ] V => L (coordinateDirection j)) hd

theorem DependsOnCoordinates.preserved_by_iterDirection
    {S : Finset (Fin 4)} {f : Parameters → V}
    (hf : DependsOnCoordinates S f) (w : List (Fin 4)) :
    DependsOnCoordinates S (iterDirection coordinateDirection w f) := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact ih.preserved_by_direction j

/-- An inactive coordinate is a constant affine line for the function.
At a differentiability point its actual derivative along that line is zero;
elsewhere the totalized Fréchet derivative itself is zero. -/
theorem DependsOnCoordinates.direction_eq_zero
    {S : Finset (Fin 4)} {j : Fin 4} {f : Parameters → V}
    (hf : DependsOnCoordinates S f) (hj : j ∉ S) (t : Parameters) :
    direction (coordinateDirection j) f t = 0 := by
  by_cases hd : DifferentiableAt ℝ f t
  · have hline : (fun r : ℝ => f (t + r • coordinateDirection j)) = fun _ => f t := by
      funext r
      apply hf
      intro a ha
      have haj : a ≠ j := by
        intro h
        subst a
        exact hj ha
      simp [coordinateDirection, haj]
    have hc : HasDerivAt (fun r : ℝ => t + r • coordinateDirection j)
        (coordinateDirection j) 0 := by
      have hlin : HasDerivAt (fun r : ℝ => r • coordinateDirection j)
          ((1 : ℝ) • coordinateDirection j) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (coordinateDirection j)
      rw [one_smul] at hlin
      exact HasDerivAt.const_add t hlin
    have hfc : HasFDerivAt f (fderiv ℝ f t)
        (t + (0 : ℝ) • coordinateDirection j) := by
      simpa using hd.hasFDerivAt
    have h : deriv (fun r : ℝ => f (t + r • coordinateDirection j)) 0 =
        direction (coordinateDirection j) f t := by
      simpa only [Function.comp_def, direction] using
        (hfc.comp_hasDerivAt (0 : ℝ) hc).deriv
    rw [hline] at h
    simpa using h.symm
  · simp [direction, fderiv_zero_of_not_differentiableAt hd]

/-- Vector- and operator-valued mixed Fréchet jets vanish whenever the
derivative word contains an inactive coordinate. No smoothness or
scalar-coordinate extraction is required. -/
theorem DependsOnCoordinates.iterDirection_eq_zero
    {S : Finset (Fin 4)} {f : Parameters → V}
    (hf : DependsOnCoordinates S f) (w : List (Fin 4))
    (hinactive : ∃ a ∈ w, a ∉ S) :
    iterDirection coordinateDirection w f = 0 := by
  induction w with
  | nil => simp at hinactive
  | cons j w ih =>
      obtain ⟨a, ha, hna⟩ := hinactive
      rcases List.mem_cons.mp ha with rfl | ha
      · funext t
        exact (hf.preserved_by_iterDirection w).direction_eq_zero hna t
      · simp only [iterDirection, ih ⟨a, ha, hna⟩]
        funext t
        simp [direction]

end FrechetJets

/-- Coordinate dependence, stated without a differentiability assumption. -/
def DependsOn (i : Fin 4) (f : Parameters → ℝ) : Prop :=
  ∀ t s, t i = s i → f t = f s

theorem dependsOnCoordinates_singleton_iff (i : Fin 4) (f : Parameters → ℝ) :
    DependsOnCoordinates {i} f ↔ DependsOn i f := by
  constructor
  · intro hf t s h
    apply hf t s
    intro a ha
    have hai := Finset.mem_singleton.mp ha
    subst a
    exact h
  · intro hf t s h
    exact hf t s (h i (by simp))

theorem DependsOn.preserved_by_directionalDerivative {i : Fin 4} {f : Parameters → ℝ}
    (hf : DependsOn i f) (j : Fin 4) :
    DependsOn i (directionalDerivative (coordinateDirection j) f) := by
  exact (dependsOnCoordinates_singleton_iff i _).mp
    (((dependsOnCoordinates_singleton_iff i f).mpr hf).preserved_by_directionalDerivative j)

theorem DependsOn.preserved_by_mixedDirectional {i : Fin 4} {f : Parameters → ℝ}
    (hf : DependsOn i f) (is : List (Fin 4)) :
    DependsOn i (mixedDirectional (is.map coordinateDirection) f) := by
  exact (dependsOnCoordinates_singleton_iff i _).mp
    (((dependsOnCoordinates_singleton_iff i f).mpr hf).preserved_by_mixedDirectional is)

theorem DependsOn.directionalDerivative_eq_zero {i j : Fin 4}
    {f : Parameters → ℝ} (hf : DependsOn i f) (hji : j ≠ i) (t : Parameters) :
    directionalDerivative (coordinateDirection j) f t = 0 := by
  exact ((dependsOnCoordinates_singleton_iff i f).mpr hf).directionalDerivative_eq_zero
    (by simpa using hji) t

/-- An inactive coordinate kills a mixed derivative, regardless of order. -/
theorem DependsOn.mixedDirectional_eq_zero {i : Fin 4} {f : Parameters → ℝ}
    (hf : DependsOn i f) (is : List (Fin 4))
    (hinactive : ∃ j ∈ is, j ≠ i) :
    mixedDirectional (is.map coordinateDirection) f = 0 := by
  exact ((dependsOnCoordinates_singleton_iff i f).mpr hf).mixedDirectional_eq_zero is
    (by simpa using hinactive)

/-- Two or more distinct labels include one outside a single active coordinate. -/
theorem DependsOn.mixedDirectional_nodup_eq_zero {i : Fin 4}
    {f : Parameters → ℝ} (hf : DependsOn i f) (is : List (Fin 4))
    (hnd : is.Nodup) (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection) f = 0 := by
  exact ((dependsOnCoordinates_singleton_iff i f).mpr hf).mixedDirectional_nodup_eq_zero is hnd
    (by simpa only [Finset.card_singleton] using (Nat.lt_of_succ_le hlen))

theorem radiusLinear_eq_of_single (h : Fin 4 → ℝ) (i : Fin 4)
    (hh : ∀ j, j ≠ i → h j = 0) (t : Parameters) :
    radiusLinear h t = t i * h i := by
  simp only [radiusLinear, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_eq_single i (fun j _ hji => by simp [hh j hji]) (by simp)

theorem slopeLinear_eq_of_single (G : Fin 4 → E) (i : Fin 4)
    (hG : ∀ j, j ≠ i → G j = 0) (t : Parameters) :
    slopeLinear G t = t i • G i := by
  simp only [slopeLinear, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  exact Finset.sum_eq_single i (fun j _ hji => by simp [hG j hji]) (by simp)

theorem density_dependsOn_of_single (a : ℕ) (h : Fin 4 → ℝ) (G : Fin 4 → E)
    (i : Fin 4) (hh : ∀ j, j ≠ i → h j = 0) (hG : ∀ j, j ≠ i → G j = 0) :
    DependsOn i (density a h G) := by
  intro t s hts
  simp only [density, radius, radiusLinear_eq_of_single h i hh,
    slopeLinear_eq_of_single G i hG, hts]

/-- Vanishing of all distinct mixed derivatives of order at least two, at
every amplitude, for a density with a single active profile. -/
theorem mixedDirectional_density_eq_zero (a : ℕ) (h : Fin 4 → ℝ) (G : Fin 4 → E)
    (i : Fin 4) (hh : ∀ j, j ≠ i → h j = 0) (hG : ∀ j, j ≠ i → G j = 0)
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection) (density a h G) = 0 :=
  (density_dependsOn_of_single a h G i hh hG).mixedDirectional_nodup_eq_zero is hnd hlen

/-- A nonnegative smooth profile has zero derivative wherever it vanishes.
No differentiability assumption is needed for Mathlib's totalized derivative. -/
theorem fderiv_eq_zero_of_nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) {x : V} (hx : f x = 0) :
    fderiv ℝ f x = 0 := by
  have hmin : IsLocalMin f x := Filter.Eventually.of_forall fun y => by
    simpa [hx] using hf y
  exact hmin.fderiv_eq_zero

/-- Pairwise disjoint supports leave at most one nonzero profile or first
derivative at any point. Nonnegativity handles points where a support ends. -/
theorem exists_single_active_profile {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Fin 4 → V → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hdis : ∀ i j, i ≠ j → Disjoint (Function.support (f i)) (Function.support (f j)))
    (x : V) :
    ∃ i : Fin 4, ∀ j, j ≠ i → f j x = 0 ∧ fderiv ℝ (f j) x = 0 := by
  classical
  by_cases hex : ∃ i, f i x ≠ 0
  · obtain ⟨i, hi⟩ := hex
    refine ⟨i, fun j hji => ?_⟩
    have hj : f j x = 0 := by
      by_contra hj
      exact Set.disjoint_left.mp (hdis i j hji.symm) hi hj
    exact ⟨hj, fderiv_eq_zero_of_nonneg (hf j) hj⟩
  · refine ⟨0, fun j _ => ?_⟩
    have hj : f j x = 0 := by
      by_contra h
      exact hex ⟨j, h⟩
    exact ⟨hj, fderiv_eq_zero_of_nonneg (hf j) hj⟩

end ClassicalAnalysis.SzegoDiagonals.RadialGramDensity
