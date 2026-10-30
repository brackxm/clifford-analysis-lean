/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.MeanValueConverse
public import CliffordAnalysis.Spherical.Spin.Rotation

/-!
# The Schwarz reflection principle for harmonic functions

Let `ρ` be the reflection of `ℝⁿ` in the hyperplane `v^⊥`, and `Ω` an open set with `ρ Ω ⊆ Ω`.
A function `u` harmonic on `Ω ∩ {⟨v, x⟩ > 0}`, continuous on `Ω ∩ {⟨v, x⟩ ≥ 0}` and vanishing on
`Ω ∩ v^⊥` extends by odd reflection, `ũ(x) = −u(ρ x)` for `⟨v, x⟩ < 0`
(`reflectionExtension`), to a function harmonic on `Ω` (`harmonicOnNhd_reflectionExtension`).

The extension is continuous and has the local mean-value property: off the hyperplane it is `u`
or `−u ∘ ρ`, harmonic there (`harmonicAt_comp_linearIsometryEquiv`); on it, `ũ` vanishes and is odd,
`ũ ∘ ρ = −ũ`, so its sphere means vanish, `σ` being invariant under `ρ`
(`integral_comp_linearIsometrySphereHomeomorph`).  The characterization of harmonic functions by
the local mean-value property (`harmonicOnNhd_of_hasLocalSphereMeanValueOn`) concludes.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The reflection of `ℝⁿ` in the hyperplane `v^⊥`, mathlib's reflection in `(ℝ ∙ v)ᗮ`. -/
def hyperplaneReflection (v : 𝔼) : 𝔼 ≃ₗᵢ[ℝ] 𝔼 := (Submodule.span ℝ {v})ᗮ.reflection

theorem hyperplaneReflection_hyperplaneReflection (v x : 𝔼) :
    hyperplaneReflection v (hyperplaneReflection v x) = x :=
  Submodule.reflection_reflection _ x

theorem inner_hyperplaneReflection (v x : 𝔼) :
    inner ℝ v (hyperplaneReflection v x) = -inner ℝ v x := by
  have h := (hyperplaneReflection v).inner_map_map v (hyperplaneReflection v x)
  have hv : hyperplaneReflection v v = -v :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg v
  rw [hyperplaneReflection_hyperplaneReflection, hv, inner_neg_left] at h
  linarith

theorem hyperplaneReflection_eq_self {v x : 𝔼} (h : inner ℝ v x = 0) :
    hyperplaneReflection v x = x :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h)

/-- The odd reflection of `u` across `v^⊥`: `u` where `⟨v, x⟩ > 0`, `−u(ρ x)` where `⟨v, x⟩ < 0`, and
`0` on the hyperplane. -/
def reflectionExtension (v : 𝔼) (u : 𝔼 → ℝ) : 𝔼 → ℝ := fun x =>
  (if 0 ≤ inner ℝ v x then u x else 0) - (if 0 ≤ inner ℝ v ((hyperplaneReflection v) x) then u ((hyperplaneReflection v) x) else 0)

theorem reflectionExtension_of_pos {v : 𝔼} {u : 𝔼 → ℝ} {x : 𝔼} (h : 0 < inner ℝ v x) :
    reflectionExtension v u x = u x := by
  simp [reflectionExtension, inner_hyperplaneReflection, h.le, not_le.2 h]

theorem reflectionExtension_of_neg {v : 𝔼} {u : 𝔼 → ℝ} {x : 𝔼} (h : inner ℝ v x < 0) :
    reflectionExtension v u x = -u ((hyperplaneReflection v) x) := by
  simp [reflectionExtension, inner_hyperplaneReflection, not_le.2 h, not_lt.2 h.le]

theorem reflectionExtension_of_eq_zero {v : 𝔼} {u : 𝔼 → ℝ} {x : 𝔼} (h : inner ℝ v x = 0) :
    reflectionExtension v u x = 0 := by
  simp [reflectionExtension, hyperplaneReflection_eq_self h]

/-- The extension is odd: `ũ ∘ ρ = −ũ`. -/
theorem reflectionExtension_reflection (v : 𝔼) (u : 𝔼 → ℝ) (x : 𝔼) :
    reflectionExtension v u ((hyperplaneReflection v) x) = -reflectionExtension v u x := by
  simp only [reflectionExtension, hyperplaneReflection_hyperplaneReflection]
  ring

/-- The extension agrees with `u` on the closed half `Ω ∩ {⟨v, x⟩ ≥ 0}` when `u` vanishes on
`Ω ∩ v^⊥`. -/
theorem reflectionExtension_eqOn {v : 𝔼} {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (h0 : ∀ x ∈ Ω, inner ℝ v x = 0 → u x = 0) :
    Set.EqOn (reflectionExtension v u) u (Ω ∩ {x | 0 ≤ inner ℝ v x}) := fun x hx => by
  rcases hx.2.out.lt_or_eq with h | h
  · exact reflectionExtension_of_pos h
  · rw [reflectionExtension_of_eq_zero h.symm, h0 x hx.1 h.symm]

/-- **The Schwarz reflection principle**, `n ≥ 2`: for `Ω` open with `ρ Ω ⊆ Ω`, `ρ` the reflection
in `v^⊥`, a function harmonic on `Ω ∩ {⟨v, x⟩ > 0}`, continuous on `Ω ∩ {⟨v, x⟩ ≥ 0}` and vanishing on
`Ω ∩ v^⊥` has a harmonic extension to `Ω`, its odd reflection. -/
theorem harmonicOnNhd_reflectionExtension (hn : 2 ≤ n) {v : 𝔼} {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hΩρ : ∀ x ∈ Ω, (hyperplaneReflection v) x ∈ Ω)
    (hu : HarmonicOnNhd u (Ω ∩ {x | 0 < inner ℝ v x}))
    (hc : ContinuousOn u (Ω ∩ {x | 0 ≤ inner ℝ v x}))
    (h0 : ∀ x ∈ Ω, inner ℝ v x = 0 → u x = 0) :
    HarmonicOnNhd (reflectionExtension v u) Ω := by
  set ũ := reflectionExtension v u
  set S : Set 𝔼 := Ω ∩ {x | 0 < inner ℝ v x}
  set S' : Set 𝔼 := Ω ∩ {x | inner ℝ v x < 0}
  have hinner : Continuous fun x : 𝔼 => inner ℝ v x := continuous_const.inner continuous_id
  have hSo : IsOpen S := hΩ.inter (isOpen_lt continuous_const hinner)
  have hS'o : IsOpen S' := hΩ.inter (isOpen_lt hinner continuous_const)
  have hρS' : ∀ x ∈ S', (hyperplaneReflection v) x ∈ S := fun x hx =>
    ⟨hΩρ x hx.1, by
      show 0 < inner ℝ v ((hyperplaneReflection v) x)
      rw [inner_hyperplaneReflection]; linarith [hx.2.out]⟩
  -- `ũ = u` on `S`, `ũ = −u ∘ ρ` on `S'`
  have hũS : Set.EqOn ũ u S := fun x hx => reflectionExtension_of_pos hx.2
  have hũS' : Set.EqOn ũ (fun x => -u ((hyperplaneReflection v) x)) S' := fun x hx => reflectionExtension_of_neg hx.2
  have hw : HarmonicOnNhd (u ∘ (hyperplaneReflection v)) S' := fun x hx =>
    harmonicAt_comp_linearIsometryEquiv _ (hu _ (hρS' x hx))
  -- continuity
  have hcont : ContinuousOn ũ Ω := by
    intro x hx
    refine (ContinuousAt.continuousWithinAt ?_)
    rcases lt_trichotomy (inner ℝ v x) 0 with hneg | hzero | hpos
    · have hx' : x ∈ S' := ⟨hx, hneg⟩
      have hcw : ContinuousAt (fun y => -u ((hyperplaneReflection v) y)) x :=
        ((hw x hx').1.continuousAt).neg
      exact hcw.congr (Filter.eventually_of_mem (hS'o.mem_nhds hx') fun y hy => (hũS' hy).symm)
    · -- on the hyperplane: continuity from each closed half-space
      have hΩn : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
      have hux : u x = 0 := h0 x hx hzero
      have hũx : ũ x = 0 := reflectionExtension_of_eq_zero hzero
      have hU : ∀ y ∈ Ω, 0 ≤ inner ℝ v y → ũ y = u y := fun y hy hy0 => by
        rcases hy0.lt_or_eq with h | h
        · exact reflectionExtension_of_pos h
        · show reflectionExtension v u y = u y
          rw [reflectionExtension_of_eq_zero h.symm, h0 y hy h.symm]
      have hU' : ∀ y ∈ Ω, inner ℝ v y ≤ 0 → ũ y = -u ((hyperplaneReflection v) y) := fun y hy hy0 => by
        rcases hy0.lt_or_eq with h | h
        · exact reflectionExtension_of_neg h
        · show reflectionExtension v u y = _
          rw [reflectionExtension_of_eq_zero h, hyperplaneReflection_eq_self h,
            h0 y hy h, neg_zero]
      have h1 : ContinuousWithinAt ũ {y | 0 ≤ inner ℝ v y} x := by
        have hcu : ContinuousWithinAt u (Ω ∩ {y | 0 ≤ inner ℝ v y}) x := hc x ⟨hx, hzero.ge⟩
        rw [Set.inter_comm, continuousWithinAt_inter hΩn] at hcu
        refine hcu.congr_of_eventuallyEq ?_ (hU x hx hzero.ge)
        filter_upwards [nhdsWithin_le_nhds hΩn, self_mem_nhdsWithin] with y hy hy0
        exact hU y hy hy0
      have h2 : ContinuousWithinAt ũ {y | inner ℝ v y ≤ 0} x := by
        have hmaps : Set.MapsTo (hyperplaneReflection v) (Ω ∩ {y | inner ℝ v y ≤ 0}) (Ω ∩ {y | 0 ≤ inner ℝ v y}) :=
          fun y hy => ⟨hΩρ y hy.1, by
            show 0 ≤ inner ℝ v ((hyperplaneReflection v) y)
            rw [inner_hyperplaneReflection]; linarith [hy.2.out]⟩
        have hcu : ContinuousWithinAt (fun y => -u ((hyperplaneReflection v) y)) (Ω ∩ {y | inner ℝ v y ≤ 0}) x := by
          refine ContinuousWithinAt.neg ?_
          refine (hc ((hyperplaneReflection v) x) (hmaps ⟨hx, hzero.le⟩)).comp (hyperplaneReflection v).continuous.continuousWithinAt
            hmaps
        rw [Set.inter_comm, continuousWithinAt_inter hΩn] at hcu
        refine hcu.congr_of_eventuallyEq ?_ (hU' x hx hzero.le)
        filter_upwards [nhdsWithin_le_nhds hΩn, self_mem_nhdsWithin] with y hy hy0
        exact hU' y hy hy0
      have h12 := h1.union h2
      have huniv : {y : 𝔼 | 0 ≤ inner ℝ v y} ∪ {y | inner ℝ v y ≤ 0} = Set.univ :=
        Set.eq_univ_of_forall fun y => le_total 0 (inner ℝ v y)
      rw [huniv, continuousWithinAt_univ] at h12
      exact h12
    · have hx' : x ∈ S := ⟨hx, hpos⟩
      exact (hu x hx').1.continuousAt.congr
        (Filter.eventually_of_mem (hSo.mem_nhds hx') fun y hy => (hũS hy).symm)
  -- the local mean-value property
  have hmv : HasLocalSphereMeanValueOn n ũ Ω := by
    intro y hy
    rcases lt_trichotomy (inner ℝ v y) 0 with hneg | hzero | hpos
    · have hy' : y ∈ S' := ⟨hy, hneg⟩
      obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS'o y hy'
      filter_upwards [((hasSphereMeanValueOn_of_harmonicOnNhd hn hw).hasLocalSphereMeanValueOn
        hS'o) y hy', Ioo_mem_nhdsGT hε] with r hr hrε
      have hφ : ∀ ω : unitSphere n, y + r • (ω : 𝔼) ∈ S' := fun ω =>
        hεS ((closedBall_subset_ball hrε.2) (add_smul_mem_closedBall y hrε.1.le ω))
      rw [hũS' hy', show (fun ω : unitSphere n => ũ (y + r • (ω : 𝔼))) =
        fun ω : unitSphere n => -(u ∘ (hyperplaneReflection v)) (y + r • (ω : 𝔼)) from funext fun ω => hũS' (hφ ω),
        integral_neg, mul_neg]
      exact congrArg Neg.neg hr
    · have hũy : ũ y = 0 := reflectionExtension_of_eq_zero hzero
      refine Eventually.of_forall fun r => ?_
      have hI := integral_comp_linearIsometrySphereHomeomorph (hyperplaneReflection v)
        (fun ω : unitSphere n => ũ (y + r • (ω : 𝔼)))
      have hodd : ∀ ω : unitSphere n, ũ (y + r • ((linearIsometrySphereHomeomorph (hyperplaneReflection v) ω : 𝔼))) =
          -ũ (y + r • (ω : 𝔼)) := fun ω => by
        rw [coe_linearIsometrySphereHomeomorph, ← reflectionExtension_reflection]
        congr 1
        rw [map_add, map_smul, hyperplaneReflection_eq_self hzero]
      simp only [hodd, integral_neg] at hI
      have h0I : ∫ ω, ũ (y + r • (ω : 𝔼)) ∂sphereMeasure n = 0 := by linarith
      rw [hũy, h0I, mul_zero]
    · have hy' : y ∈ S := ⟨hy, hpos⟩
      obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hSo y hy'
      filter_upwards [((hasSphereMeanValueOn_of_harmonicOnNhd hn hu).hasLocalSphereMeanValueOn
        hSo) y hy', Ioo_mem_nhdsGT hε] with r hr hrε
      have hφ : ∀ ω : unitSphere n, y + r • (ω : 𝔼) ∈ S := fun ω =>
        hεS ((closedBall_subset_ball hrε.2) (add_smul_mem_closedBall y hrε.1.le ω))
      rw [hũS hy', show (fun ω : unitSphere n => ũ (y + r • (ω : 𝔼))) =
        fun ω : unitSphere n => u (y + r • (ω : 𝔼)) from funext fun ω => hũS (hφ ω)]
      exact hr
  exact harmonicOnNhd_of_hasLocalSphereMeanValueOn hn hΩ hcont hmv

end CliffordAnalysis
