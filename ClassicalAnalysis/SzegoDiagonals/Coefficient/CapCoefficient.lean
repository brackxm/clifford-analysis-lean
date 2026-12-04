/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Coefficient.CenterGeometry
public import ClassicalAnalysis.SzegoDiagonals.Coefficient.GeneralDimension
public import ClassicalAnalysis.SzegoDiagonals.Geometry.CapLocalization
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# The actual continuous four-point coefficient and its center value

Distances below are sums of coordinate squares, not the supremum-metric
distances of `Fin m → ℝ`. The coefficient is defined on arbitrary four-point
configurations, and continuity is proved wherever the points are distinct.
The explicit centers are embedded in every dimension `4 + d` by zero extension.
No kernel variation identity or cap-limit statement is assumed here.
-/

noncomputable section

open scoped BigOperators
open Filter MeasureTheory
open scoped Topology

namespace ClassicalAnalysis.SzegoDiagonals.CapCoefficient

open FiniteCoefficient

/-- Four points `u₀, …, u₃` of `ℝᵐ`. -/
abbrev Configuration (m : ℕ) := Fin 4 → Fin m → ℝ

/-- The squared distance `|uᵢ − uⱼ|²`. -/
def distanceSq {m : ℕ} (u : Configuration m) (i j : Fin 4) : ℝ :=
  ∑ k : Fin m, (u i k - u j k) ^ 2

/-- The `4 × 4` matrix of the first four coordinates of the four points. -/
def firstMinor {m : ℕ} (hm : 4 ≤ m) (u : Configuration m) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j => u i (Fin.castLE hm j)

/-- The chain coefficient `(m²/4)(4/(ac) − m/b) a^{−m/2} b^{−m/2} c^{−m/2}` of three consecutive
squared edge lengths `a, b, c`. -/
def chainCoefficient (m : ℕ) (a b c : ℝ) : ℝ :=
  (m : ℝ) ^ 2 / 4 * (4 / (a * c) - (m : ℝ) / b) *
    a ^ (-((m : ℝ) / 2)) * b ^ (-((m : ℝ) / 2)) * c ^ (-((m : ℝ) / 2))

/-- The signed sum, over the 24 orders of the four points, of the chain coefficients of the three
consecutive squared edge lengths. -/
def alternatingCoefficient {m : ℕ} (u : Configuration m) : ℝ :=
  (orders.map fun o => (orderSign o : ℝ) *
    chainCoefficient m (distanceSq u o.1 o.2.1)
      (distanceSq u o.2.1 o.2.2.1) (distanceSq u o.2.2.1 o.2.2.2)).sum

/-- The cap integrand `det(first four coordinates) · (alternating coefficient) / σ⁵`. -/
def integrand {m : ℕ} (hm : 4 ≤ m) (σ : ℝ) (u : Configuration m) : ℝ :=
  (firstMinor hm u).det * alternatingCoefficient u / σ ^ 5

theorem orders_adjacent_ne : ∀ o ∈ orders,
    o.1 ≠ o.2.1 ∧ o.2.1 ≠ o.2.2.1 ∧ o.2.2.1 ≠ o.2.2.2 := by
  set_option maxRecDepth 4096 in
  decide

/-- Reversing an edge preserves its squared length. -/
theorem distanceSq_comm {m : ℕ} (u : Configuration m) (i j : Fin 4) :
    distanceSq u i j = distanceSq u j i := by
  unfold distanceSq
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Reversing the three edge lengths leaves the scalar chain coefficient
unchanged, including in odd dimension (the powers are real powers). -/
theorem chainCoefficient_reverse (m : ℕ) (a b c : ℝ) :
    chainCoefficient m c b a = chainCoefficient m a b c := by
  unfold chainCoefficient
  rw [mul_comm c a]
  ring

/-- Reversal reduction holds for every configuration, not just the
special centers. The integrand retains the full original signed sum. -/
theorem alternatingCoefficient_eq_half_sum {m : ℕ} (u : Configuration m) :
    alternatingCoefficient u =
      2 * (halfOrders.map fun o => (orderSign o : ℝ) *
        chainCoefficient m (distanceSq u o.1 o.2.1)
          (distanceSq u o.2.1 o.2.2.1) (distanceSq u o.2.2.1 o.2.2.2)).sum := by
  unfold alternatingCoefficient
  rw [sum_orders_of_reverse_invariant]
  · ring
  · exact signedChain_reverse (distanceSq u) (distanceSq_comm u)
      (chainCoefficient m) (chainCoefficient_reverse m)

theorem distanceSq_nonneg {m : ℕ} (u : Configuration m) (i j : Fin 4) :
    0 ≤ distanceSq u i j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem distanceSq_ne_zero {m : ℕ} {u : Configuration m} {i j : Fin 4}
    (h : u i ≠ u j) : distanceSq u i j ≠ 0 := by
  intro hz
  apply h
  funext k
  have hk : (u i k - u j k) ^ 2 ≤ distanceSq u i j := by
    unfold distanceSq
    exact Finset.single_le_sum (fun k _ => sq_nonneg (u i k - u j k))
      (Finset.mem_univ k)
  rw [hz] at hk
  nlinarith [sq_nonneg (u i k - u j k)]

theorem continuous_distanceSq {m : ℕ} (i j : Fin 4) :
    Continuous (fun u : Configuration m => distanceSq u i j) := by
  unfold distanceSq
  fun_prop

theorem continuous_minor_det {m : ℕ} (hm : 4 ≤ m) :
    Continuous (fun u : Configuration m => (firstMinor hm u).det) := by
  apply Continuous.matrix_det
  unfold firstMinor
  fun_prop

theorem continuousAt_chain {m : ℕ} {u : Configuration m} (i j k l : Fin 4)
    (hij : u i ≠ u j) (hjk : u j ≠ u k) (hkl : u k ≠ u l) :
    ContinuousAt (fun v => chainCoefficient m
      (distanceSq v i j) (distanceSq v j k) (distanceSq v k l)) u := by
  have ha := (continuous_distanceSq (m := m) i j).continuousAt (x := u)
  have hb := (continuous_distanceSq (m := m) j k).continuousAt (x := u)
  have hc := (continuous_distanceSq (m := m) k l).continuousAt (x := u)
  have hna := distanceSq_ne_zero hij
  have hnb := distanceSq_ne_zero hjk
  have hnc := distanceSq_ne_zero hkl
  unfold chainCoefficient
  exact (((continuousAt_const.mul
    ((continuousAt_const.div (ha.mul hc) (mul_ne_zero hna hnc)).sub
      (continuousAt_const.div hb hnb))).mul
        (ha.rpow_const (Or.inl hna))).mul
        (hb.rpow_const (Or.inl hnb))).mul
        (hc.rpow_const (Or.inl hnc))

theorem continuousAt_alternatingCoefficient {m : ℕ} {u : Configuration m}
    (hu : Function.Injective u) : ContinuousAt alternatingCoefficient u := by
  unfold alternatingCoefficient
  apply tendsto_list_sum orders
  intro o ho
  obtain ⟨h1, h2, h3⟩ := orders_adjacent_ne o ho
  exact continuousAt_const.mul (continuousAt_chain o.1 o.2.1 o.2.2.1 o.2.2.2
    (fun h => h1 (hu h)) (fun h => h2 (hu h)) (fun h => h3 (hu h)))

theorem continuousAt_integrand {m : ℕ} (hm : 4 ≤ m) (σ : ℝ)
    {u : Configuration m} (hu : Function.Injective u) :
    ContinuousAt (integrand hm σ) u :=
  ((continuous_minor_det hm).continuousAt.mul
    (continuousAt_alternatingCoefficient hu)).div_const _

theorem measurable_chain {m : ℕ} (i j k l : Fin 4) :
    Measurable (fun u : Configuration m => chainCoefficient m
      (distanceSq u i j) (distanceSq u j k) (distanceSq u k l)) := by
  have ha := (continuous_distanceSq (m := m) i j).measurable
  have hb := (continuous_distanceSq (m := m) j k).measurable
  have hc := (continuous_distanceSq (m := m) k l).measurable
  unfold chainCoefficient
  fun_prop

theorem measurable_alternatingCoefficient (m : ℕ) :
    Measurable (alternatingCoefficient (m := m)) := by
  have hl : ∀ l : List Order4, Measurable (fun u : Configuration m =>
      (l.map fun o => (orderSign o : ℝ) *
        chainCoefficient m (distanceSq u o.1 o.2.1)
          (distanceSq u o.2.1 o.2.2.1) (distanceSq u o.2.2.1 o.2.2.2)).sum) := by
    intro l
    induction l with
    | nil => simpa only [List.map_nil, List.sum_nil] using
        (measurable_const (a := (0 : ℝ)))
    | cons o os ih =>
      simpa only [List.map_cons, List.sum_cons] using
        ((measurable_const.fun_mul
          (measurable_chain o.1 o.2.1 o.2.2.1 o.2.2.2)).fun_add ih)
  exact hl orders

theorem measurable_integrand {m : ℕ} (hm : 4 ≤ m) (σ : ℝ) :
    Measurable (integrand hm σ) :=
  ((continuous_minor_det hm).measurable.mul
    (measurable_alternatingCoefficient m)).div_const _

/-- The four manuscript centers, with zero extra coordinates. -/
def extendedCenters (d : ℕ) : Configuration (4 + d) :=
  fun i => Fin.append (CenterGeometry.centers i) (fun _ : Fin d => 0)

theorem extendedCenters_first (d : ℕ) (i j : Fin 4) :
    extendedCenters d i (Fin.castAdd d j) = CenterGeometry.centers i j := by
  simp [extendedCenters]

theorem extendedCenters_unit (d : ℕ) (i : Fin 4) :
    ∑ k, (extendedCenters d i k) ^ 2 = 1 := by
  simpa [Fin.sum_univ_add, extendedCenters] using CenterGeometry.centers_unit i

theorem extendedCenters_distance (d : ℕ) (i j : Fin 4) :
    distanceSq (extendedCenters d) i j = CenterGeometry.squaredDistance i j := by
  simp [distanceSq, Fin.sum_univ_add, extendedCenters, CenterGeometry.squaredDistance]

theorem extendedCenters_injective (d : ℕ) : Function.Injective (extendedCenters d) := by
  intro i j h
  apply CenterGeometry.centers_injective
  funext k
  simpa only [extendedCenters_first] using congrFun h (Fin.castAdd d k)

theorem extendedCenters_minor (d : ℕ) (hm : 4 ≤ 4 + d) :
    firstMinor hm (extendedCenters d) = CenterGeometry.centers := by
  ext i j
  change extendedCenters d i (Fin.castAdd d j) = _
  exact extendedCenters_first d i j

theorem extendedCenters_distance_general (d : ℕ) (i j : Fin 4) :
    distanceSq (extendedCenters d) i j = generalDistance 1 (4 / 3) (5 / 3) i j := by
  rw [extendedCenters_distance, CenterGeometry.squaredDistance_eq]
  change ((starEdge (0 : ℚ) 1 (4 / 3) (5 / 3) 2 i j : ℚ) : ℝ) =
    starEdge (0 : ℝ) 1 (4 / 3) (5 / 3) 2 i j
  have he := starEdge_map (fun x : ℚ => (x : ℝ)) 0 1 (4 / 3) (5 / 3) 2 i j
  simpa only [Rat.cast_zero, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using he

theorem generalWeight_rpow (m : ℕ) (hm : 4 ≤ m) (i j : Fin 4) :
    (generalDistance 1 (4 / 3) (5 / 3) i j) ^ (-((m : ℝ) / 2)) =
      generalWeight ((1 : ℝ) ^ (-((m : ℝ) / 2)))
        ((4 / 3 : ℝ) ^ (-((m : ℝ) / 2)))
        ((5 / 3 : ℝ) ^ (-((m : ℝ) / 2)))
        ((2 : ℝ) ^ (-((m : ℝ) / 2))) i j := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) hm
  have hp : -((m : ℝ) / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (ne_of_gt hmpos) (by norm_num))
  have he := starEdge_map (fun x : ℝ => x ^ (-((m : ℝ) / 2)))
    0 1 (4 / 3) (5 / 3) 2 i j
  rw [Real.zero_rpow hp] at he
  exact he

theorem extendedCenters_alternating (d : ℕ) :
    alternatingCoefficient (extendedCenters d) =
      GeneralDimension.centerAlternatingSum (4 + d) := by
  rw [← GeneralDimension.weightedCenterSum_eq]
  unfold alternatingCoefficient GeneralDimension.weightedCenterSum weightedSum
  congr 1
  apply List.map_congr_left
  intro o ho
  simp only [chainCoefficient, extendedCenters_distance_general,
    generalWeight_rpow (4 + d) (Nat.le_add_right 4 d)]
  ring

theorem extendedCenters_integrand (d : ℕ) (hm : 4 ≤ 4 + d) (σ : ℝ) :
    integrand hm σ (extendedCenters d) =
      GeneralDimension.normalizedCenterCoefficient (4 + d) σ := by
  rw [integrand, extendedCenters_minor, CenterGeometry.centers_det,
    extendedCenters_alternating]
  rfl

theorem extendedCenters_integrand_pos (d : ℕ) (hm : 4 ≤ 4 + d)
    {σ : ℝ} (hσ : 0 < σ) : 0 < integrand hm σ (extendedCenters d) := by
  rw [extendedCenters_integrand]
  exact GeneralDimension.normalizedCenterCoefficient_pos hm hσ

/-- The cap limit for the explicit scalar expression is a theorem: only
probability normalization and actual shrinking supports are inputs. -/
theorem tendsto_integral_at_extendedCenters
    (d : ℕ) (hm : 4 ≤ 4 + d) (σ : ℝ)
    {ι : Type*} {l : Filter ι}
    {μ : ι → Measure (Configuration (4 + d))} {r : ι → ℝ}
    (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (hr : Tendsto r l (𝓝 0))
    (hsupport : ∀ᶠ i in l, ∀ᵐ u ∂μ i, dist u (extendedCenters d) ≤ r i) :
    Tendsto (fun i => ∫ u, integrand hm σ u ∂μ i) l
      (𝓝 (GeneralDimension.normalizedCenterCoefficient (4 + d) σ)) := by
  rw [← extendedCenters_integrand d hm σ]
  exact CapLocalization.tendsto_integral_of_shrinking_support hprob
    (continuousAt_integrand hm σ (extendedCenters_injective d))
    (Filter.Eventually.of_forall fun _ =>
      (measurable_integrand hm σ).aestronglyMeasurable) hr hsupport

end ClassicalAnalysis.SzegoDiagonals.CapCoefficient
