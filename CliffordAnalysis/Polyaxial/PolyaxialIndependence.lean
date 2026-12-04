/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Linear

/-!
# The polyaxial classes are linearly independent

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`: a finite sum `∑_{(j) ∈ s} h_{(j)} = 0` on `B(0, R)`,
each `h_{(j)}` monogenic on an open set `Ω ⊇ B(0, R)` with Taylor polynomials at `0` kept by
`Π_{(j)}`, has every `h_{(j)} = 0` there — [DSS92, II.2.3.3, p. 237], the components of the
polyaxial expansion being unique.

* `eq_zero_of_sum_eq_zero_of_mem_polyaxialClass` — **the polyaxial classes are linearly
  independent**: the uniqueness of the polyaxial expansion
  (`eq_polyaxialComponent_of_tendstoLocallyUniformlyOn`) for `f = 0`, written as
  `h_{(k)} − h_{(k)}`, with the family extended by `0` off `s`; the partial sums along finite sets
  of indices are `0` as soon as they contain `s`.

The argument is that of `eq_zero_of_sum_eq_zero_of_mem_taylorClass`
(`GeneralizedTaylor/Decomposition.lean`) with the two-block projections. Values are compared
through their coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

section Independence

variable (ha : 0 < a) (hb : 0 < b) {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hB

/-- **The polyaxial classes are linearly independent** ([DSS92, II.2.3.3, p. 237]), `0 < a`,
`0 < b`: if `∑_{(j) ∈ s} h_{(j)} = 0` on `B(0, R)`, each `h_{(j)}` monogenic on `Ω` with Taylor
polynomials kept by `Π_{(j)}`, then every `h_{(k)}`, `(k) ∈ s`, vanishes on `B(0, R)`, in
coordinates — the uniqueness of the polyaxial expansion for `f = 0`. -/
theorem eq_zero_of_sum_eq_zero_of_mem_polyaxialClass {s : Finset (Fin 2 → ℕ)}
    {h : (Fin 2 → ℕ) → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hh : ∀ j ∈ s, CliffordContDiffOn 2 (h j) Ω) (hDh : ∀ j ∈ s, Set.EqOn (smoothDirac (h j)) 0 Ω)
    (hclass : ∀ j ∈ s, ∀ d, polyaxialProjection (twoBlocks a b) j (taylorPolynomial (h j) 0 d) =
      taylorPolynomial (h j) 0 d)
    (hsum : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R,
      ∑ j ∈ s, cliffordCoordinatesL2 (h j) v = 0)
    {k : Fin 2 → ℕ} (hk : k ∈ s) {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 (h k) v = 0 := by
  classical
  have hn : 2 ≤ a + b := by omega
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  -- the zero function, as `h_{(k)} − h_{(k)}`
  set z : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) := fun _ => 0
  have hz : (fun y => h k y - h k y) = z := funext fun _ => sub_self _
  obtain ⟨hzc, hzD⟩ := monogenic_sub hΩ (hh k hk) (hDh k hk) (hh k hk) (hDh k hk)
  rw [hz] at hzc hzD
  have hzT : ∀ d, taylorPolynomial z 0 d = 0 := fun d => by
    rw [← hz, taylorPolynomial_sub hn hΩ (hh k hk) (hDh k hk) (hh k hk) (hDh k hk) h0, sub_self]
  have hzcoord : ∀ w, cliffordCoordinatesL2 z w = 0 := fun w => by
    funext t; simp [z, cliffordCoordinatesL2, cliffordCoordinates]
  -- the family extended by zero
  set h' : (Fin 2 → ℕ) → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) :=
    fun j => if j ∈ s then h j else z
  have hh' : ∀ j, CliffordContDiffOn 2 (h' j) Ω ∧ Set.EqOn (smoothDirac (h' j)) 0 Ω ∧
      ∀ d, polyaxialProjection (twoBlocks a b) j (taylorPolynomial (h' j) 0 d) =
        taylorPolynomial (h' j) 0 d := fun j => by
    by_cases hj : j ∈ s
    · simp only [h', hj, ↓reduceIte]; exact ⟨hh j hj, hDh j hj, hclass j hj⟩
    · simp only [h', hj, ↓reduceIte, hzT, map_zero]; exact ⟨hzc, hzD, fun _ => trivial⟩
  -- the partial sums along finite sets of indices vanish once they contain `s`
  have hconv : TendstoLocallyUniformlyOn
      (fun t : Finset (Fin 2 → ℕ) => fun w => ∑ j ∈ t, cliffordCoordinatesL2 (h' j) w)
      (cliffordCoordinatesL2 z) atTop (ball 0 R) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn
      (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
    filter_upwards [eventually_ge_atTop s] with t hst w hw
    have : ∑ j ∈ t, cliffordCoordinatesL2 (h' j) w = 0 := by
      rw [← Finset.sum_subset hst fun j _ hj => by simp only [h', hj, ↓reduceIte, hzcoord]]
      rw [← hsum w hw]
      exact Finset.sum_congr rfl fun j hj => by simp only [h', hj, ↓reduceIte]
    rw [this, hzcoord, dist_self]
    exact hε
  have := eq_polyaxialComponent_of_tendstoLocallyUniformlyOn ha hb hΩ hzc hzD hB
    (fun j => (hh' j).1) (fun j => (hh' j).2.1) (fun j => (hh' j).2.2) hconv k hv
  simp only [h', hk, ↓reduceIte] at this
  rw [this, cliffordCoordinatesL2_polyaxialComponent]
  simp only [hzT, map_zero]
  funext t
  simp [cliffordCoordinatesL2, cliffordCoordinates]

end Independence

end CliffordAnalysis
