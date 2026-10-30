/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Harnack
public import CliffordAnalysis.Smooth.Local

/-!
# The maximum modulus theorem for monogenic functions

For `u` harmonic with values in `ι → ℝ` on a connected open set, if `|u|² = ∑ᵢ uᵢ²` attains its
maximum at `x₀`, then `u` is constant (`eqOn_of_isMaxOn_sum_sq_of_harmonicOnNhd`): the harmonic
function `w = ⟨u(x₀), u⟩` satisfies `w ≤ (|u(x₀)|² + |u|²)/2 ≤ |u(x₀)|² = w(x₀)`, so by the strong
maximum principle `w ≡ |u(x₀)|²`, and then `|u − u(x₀)|² = |u|² − |u(x₀)|² ≤ 0`.  Applied to the
coordinates of a `C²` function with `D f = 0`, harmonic, this is **the maximum modulus theorem**
[BDS82, 9.9, p. 56] (`eqOn_of_isMaxOn_sum_sq_of_smoothDirac`), with `|f|₀² = ∑_A f_A²`.  On a
bounded open set the same `w`, bounded on the frontier by Cauchy–Schwarz, gives
`|u(x₀)|² = w(x₀) ≤ |u(x₀)| sup_{∂Ω} |u|` by the weak maximum principle
(`sum_sq_le_of_forall_frontier_sum_sq_le`), and so [BDS82, 9.10, p. 57]: the supremum of `|f|₀` over
the closure is attained on the frontier (`sum_sq_le_of_forall_frontier_sum_sq_le_of_smoothDirac`).
Coordinatewise, the weak maximum principle gives uniqueness for the Dirichlet problem for monogenic
functions (`eqOn_closure_of_eqOn_frontier_of_smoothDirac`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The strong maximum principle for `|u|²`**, `n ≥ 2`: a harmonic `u` with values in `ι → ℝ` on a
connected open set whose `∑ᵢ uᵢ²` attains its maximum there is constant. -/
theorem eqOn_of_isMaxOn_sum_sq_of_harmonicOnNhd (hn : 2 ≤ n) {ι : Type*} [Fintype ι]
    {u : 𝔼 → ι → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hu : HarmonicOnNhd u Ω) {x₀ : 𝔼} (hx₀ : x₀ ∈ Ω)
    (hmax : ∀ x ∈ Ω, ∑ i, u x i ^ 2 ≤ ∑ i, u x₀ i ^ 2) : ∀ x ∈ Ω, u x = u x₀ := by
  set L : (ι → ℝ) →L[ℝ] ℝ := ∑ i, u x₀ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  have hL : ∀ y : ι → ℝ, L y = ∑ i, u x₀ i * y i := fun y => by simp [L]
  set w : 𝔼 → ℝ := fun x => L (u x)
  have hw : HarmonicOnNhd w Ω := hu.comp_CLM L
  have hwmax : IsMaxOn w Ω x₀ := fun x hx => by
    simp only [Set.mem_ofPred_eq, w, hL]
    have h2 : ∀ i, 2 * (u x₀ i * u x i) ≤ u x₀ i ^ 2 + u x i ^ 2 := fun i => by
      nlinarith [sq_nonneg (u x₀ i - u x i)]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at this
    have hsq : ∑ i, u x₀ i * u x₀ i = ∑ i, u x₀ i ^ 2 := by simp [sq]
    rw [hsq]
    linarith [hmax x hx]
  intro x hx
  have hwx := eqOn_of_isMaxOn_of_harmonicOnNhd hn hΩ hΩc hw hx₀ hwmax x hx
  simp only [w, hL] at hwx
  have hsum : ∑ i, (u x i - u x₀ i) ^ 2 = 0 := by
    have h1 : ∑ i, (u x i - u x₀ i) ^ 2 =
        ∑ i, u x i ^ 2 - 2 * ∑ i, u x₀ i * u x i + ∑ i, u x₀ i * u x₀ i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsq : ∑ i, u x₀ i * u x₀ i = ∑ i, u x₀ i ^ 2 := by simp [sq]
    rw [h1, hwx, hsq]
    have := hmax x hx
    have h0 : 0 ≤ ∑ i, (u x i - u x₀ i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith [h0, h1, hwx, hsq]
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u x j - u x₀ j)).1 hsum i
    (Finset.mem_univ i)
  nlinarith [sq_nonneg (u x i - u x₀ i)]

/-- **The maximum modulus theorem** [BDS82, 9.9, p. 56], `n ≥ 2`: a `C²` function with `D f = 0`
on a connected open set whose Euclidean norm `|f|₀² = ∑_A f_A²` attains its maximum there is
constant. -/
theorem eqOn_of_isMaxOn_sum_sq_of_smoothDirac (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) {a : EuclideanPoint n} (ha : a ∈ Ω)
    (hmax : ∀ x ∈ Ω, ∑ s, cliffordCoordinates f x s ^ 2 ≤ ∑ s, cliffordCoordinates f a s ^ 2) :
    ∀ x ∈ Ω, f x = f a := by
  set e := euclideanSpaceEquiv n
  have hmem : ∀ x, x ∈ Ω → e.symm x ∈ e ⁻¹' Ω := fun x hx => by
    rw [Set.mem_preimage, e.apply_symm_apply]; exact hx
  have h := eqOn_of_isMaxOn_sum_sq_of_harmonicOnNhd hn (hΩ.preimage e.continuous)
    (e.toHomeomorph.isPreconnected_preimage.2 hΩc) (hf.harmonicOnNhd hΩ hD) (hmem a ha)
    (fun y hy => by simpa [cliffordCoordinatesL2, e] using hmax (e y) hy)
  intro x hx
  have hx' := h (e.symm x) (hmem x hx)
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, ContinuousLinearEquiv.apply_symm_apply,
    e] at hx'
  exact (euclideanCliffordCoordinateEquiv n).injective hx'

/-- **The maximum principle for `|u|²` on bounded sets**, `n ≥ 1`: `u` harmonic with values in `ι → ℝ`
on a bounded open set, continuous on its closure, with `∑ᵢ uᵢ² ≤ M²` on the frontier, satisfies
`∑ᵢ uᵢ² ≤ M²` on the closure.  For `x₀` in the closure, `w = ⟨u(x₀), u⟩` is harmonic with
`|w| ≤ |u(x₀)| |M|` on the frontier (Cauchy–Schwarz), so `|u(x₀)|² = w(x₀) ≤ |u(x₀)| |M|`. -/
theorem sum_sq_le_of_forall_frontier_sum_sq_le (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    {u : 𝔼 → ι → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω) {M : ℝ}
    (hM : ∀ x ∈ frontier Ω, ∑ i, u x i ^ 2 ≤ M ^ 2) {x₀ : 𝔼} (hx₀ : x₀ ∈ closure Ω) :
    ∑ i, u x₀ i ^ 2 ≤ M ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set S := ∑ i, u x₀ i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  set r := Real.sqrt S
  have hr : 0 ≤ r := Real.sqrt_nonneg S
  have hrS : r ^ 2 = S := Real.sq_sqrt hS
  set L : (ι → ℝ) →L[ℝ] ℝ := ∑ i, u x₀ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  have hL : ∀ y : ι → ℝ, L y = ∑ i, u x₀ i * y i := fun y => by simp [L]
  have hw := abs_le_of_forall_frontier_abs_le hΩ hb (u := fun x => L (u x)) (L.continuous.comp_continuousOn hc)
    (hu.comp_CLM L) (M := r * |M|) (fun x hx => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u x₀) (u x)
      have h1 : (∑ i, u x₀ i * u x i) ^ 2 ≤ (r * |M|) ^ 2 := by
        rw [mul_pow, hrS, sq_abs]
        exact hcs.trans (mul_le_mul_of_nonneg_left (hM x hx) hS)
      simpa only [hL, abs_of_nonneg (mul_nonneg hr (abs_nonneg M))] using sq_le_sq.1 h1) hx₀
  simp only [hL] at hw
  have hSw : ∑ i, u x₀ i * u x₀ i = S := by simp [S, sq]
  rw [hSw, abs_of_nonneg hS, ← hrS] at hw
  rw [← hrS, ← sq_abs M]
  nlinarith [abs_nonneg M]

/-- **The maximum modulus theorem on bounded sets** [BDS82, 9.10, p. 57], `n ≥ 2`: for `f` `C²` with
`D f = 0` on a bounded open set, its coordinates continuous on the closure, `|f|₀² ≤ M²` on the
frontier gives `|f|₀² ≤ M²` on the closure. -/
theorem sum_sq_le_of_forall_frontier_sum_sq_le_of_smoothDirac (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : ContinuousOn (cliffordCoordinates f) (closure Ω))
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {M : ℝ}
    (hM : ∀ x ∈ frontier Ω, ∑ s, cliffordCoordinates f x s ^ 2 ≤ M ^ 2) {x : EuclideanPoint n}
    (hx : x ∈ closure Ω) : ∑ s, cliffordCoordinates f x s ^ 2 ≤ M ^ 2 := by
  set e := euclideanSpaceEquiv n
  have hb' : Bornology.IsBounded (e ⁻¹' Ω) := by
    rw [← e.image_symm_eq_preimage]
    exact (ContinuousLinearMap.lipschitzWith (e.symm : EuclideanPoint n →L[ℝ] 𝔼)).isBounded_image hb
  have hcl : closure (e ⁻¹' Ω) = e ⁻¹' closure Ω := (e.preimage_closure Ω).symm
  have hfr : frontier (e ⁻¹' Ω) = e ⁻¹' frontier Ω := (e.toHomeomorph.preimage_frontier Ω).symm
  have h := sum_sq_le_of_forall_frontier_sum_sq_le (by omega) (hΩ.preimage e.continuous) hb'
    (u := cliffordCoordinatesL2 f) (by rw [hcl]; exact hc.comp e.continuous.continuousOn fun y hy => hy)
    (hf.harmonicOnNhd hΩ hD) (M := M) (fun y hy => by
      rw [hfr] at hy
      simpa [cliffordCoordinatesL2] using hM (e y) hy)
    (x₀ := e.symm x) (by rw [hcl, Set.mem_preimage, e.apply_symm_apply]; exact hx)
  simpa [cliffordCoordinatesL2, e] using h

/-- **Uniqueness for the Dirichlet problem for monogenic functions** on bounded open sets, `n ≥ 2`:
two `C²` functions with `D f = 0` on a bounded open `Ω`, coordinates continuous on the closure and
equal on the frontier, are equal on the closure. -/
theorem eqOn_closure_of_eqOn_frontier_of_smoothDirac (hn : 2 ≤ n)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hfc : ContinuousOn (cliffordCoordinates f) (closure Ω))
    (hgc : ContinuousOn (cliffordCoordinates g) (closure Ω)) (hf : CliffordContDiffOn 2 f Ω)
    (hDf : Set.EqOn (smoothDirac f) 0 Ω) (hg : CliffordContDiffOn 2 g Ω)
    (hDg : Set.EqOn (smoothDirac g) 0 Ω) (h : Set.EqOn f g (frontier Ω)) :
    Set.EqOn f g (closure Ω) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set e := euclideanSpaceEquiv n
  have hb' : Bornology.IsBounded (e ⁻¹' Ω) := by
    rw [← e.image_symm_eq_preimage]
    exact (ContinuousLinearMap.lipschitzWith (e.symm : EuclideanPoint n →L[ℝ] 𝔼)).isBounded_image hb
  have hcl : closure (e ⁻¹' Ω) = e ⁻¹' closure Ω := (e.preimage_closure Ω).symm
  have hfr : frontier (e ⁻¹' Ω) = e ⁻¹' frontier Ω := (e.toHomeomorph.preimage_frontier Ω).symm
  intro x hx
  have hs : ∀ s, cliffordCoordinatesL2 f (e.symm x) s = cliffordCoordinatesL2 g (e.symm x) s := by
    intro s
    set p := (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)
    have hfc' : ContinuousOn (fun y => cliffordCoordinatesL2 f y s) (closure (e ⁻¹' Ω)) := by
      rw [hcl]
      exact (continuous_apply s).comp_continuousOn
        (hfc.comp e.continuous.continuousOn fun y hy => hy)
    have hgc' : ContinuousOn (fun y => cliffordCoordinatesL2 g y s) (closure (e ⁻¹' Ω)) := by
      rw [hcl]
      exact (continuous_apply s).comp_continuousOn
        (hgc.comp e.continuous.continuousOn fun y hy => hy)
    have hx' : e.symm x ∈ closure (e ⁻¹' Ω) := by
      rw [hcl, Set.mem_preimage, e.apply_symm_apply]; exact hx
    refine eqOn_closure_of_eqOn_frontier (hΩ.preimage e.continuous) hb' hfc' hgc'
      ((hf.harmonicOnNhd hΩ hDf).comp_CLM p) ((hg.harmonicOnNhd hΩ hDg).comp_CLM p)
      (fun y hy => ?_) hx'
    rw [hfr] at hy
    have hy' : f (euclideanSpaceEquiv n y) = g (euclideanSpaceEquiv n y) := h hy
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, hy']
  have hxy := funext hs
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, ContinuousLinearEquiv.apply_symm_apply,
    e] at hxy
  exact (euclideanCliffordCoordinateEquiv n).injective hxy

end CliffordAnalysis
