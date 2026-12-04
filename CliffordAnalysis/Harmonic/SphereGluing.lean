/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.SphereUniqueness

/-!
# Local monogenic extensions across the unit sphere glue to an annulus

The step of the source's proof of its Cauchy–Kowalewski theorem for analytic functions on the unit
sphere [BDS82, 28.4, p. 216] that passes from local to global: the extension is built near each
point `P ∈ S^m` and is "well defined on the whole of `S^m`", the local pieces agreeing by
uniqueness. Here, `n + 1 ≥ 2`:

* `eqOn_ball_inter_ball_of_sphere` — two functions monogenic on the sup-norm balls `B(ω₁, δ)`,
  `B(ω₂, δ)` about points of the sphere with `|ω₁ − ω₂|_∞ < δ`, both equal to `f` on the sphere,
  agree on `B(ω₁, δ) ∩ B(ω₂, δ)`: the intersection is convex, contains `ω₂`, so meets both sides
  of the sphere, and the uniqueness theorem `eqOn_zero_of_eqOn_zero_sphere` applies.
* `exists_smoothMonogenicOnNhd_annulus_of_local` — **local extensions glue**: if every point of
  the unit sphere `S` has an open neighbourhood `W` carrying a monogenic `g` with `g = f` on
  `W ∩ S`, then for some `0 < ε < 1` a function `F` monogenic on the annulus `1 − ε < |x| < 1 + ε`
  is `f` on `S`. A Lebesgue number `δ` of the cover of the compact `S` gives on every ball
  `B(ω, δ)`, `ω ∈ S`, an extension `G_ω`; with `ε ≤ δ/8`, `F(x) = G_{x/|x|}(x)` agrees near each
  `x` of the annulus with `G_{x/|x|}`, by the previous item.

## Deviations from the source

The source does not separate this step: it obtains the extension from the Cauchy–Kowalewski
theorem for the Laplacian, global on `S^m` from the start, and checks monogenicity locally. Here
the gluing is a theorem of its own, for any local extensions; it is used with the Kelvin-pulled
Cauchy–Kowalewski extensions of `CKSmooth/SphereCKExtension.lean`. Balls are those of the sup
norm of `EuclideanPoint (n + 1)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The unit sphere `{|x|² = 1}` of `EuclideanPoint (n + 1)` is compact. -/
theorem isCompact_euclideanNormSq_eq_one :
    IsCompact {x : EuclideanPoint (n + 1) | euclideanNormSq x = 1} := by
  have hc : Continuous fun x : EuclideanPoint (n + 1) => euclideanNormSq x :=
    (contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).continuous
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hc continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanPoint (n + 1))) (r := 1)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := sq_norm_le_euclideanNormSq x
  rw [show euclideanNormSq x = 1 from hx] at h
  nlinarith [norm_nonneg x]

/-- A point inside and a point outside the unit sphere in every open set containing a point of
it: `(1 ± t) ω` for small `t > 0`. -/
theorem exists_inside_outside_of_mem_sphere {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {ω : EuclideanPoint (n + 1)} (hωU : ω ∈ U) (hω : euclideanNormSq ω = 1) :
    ∃ p ∈ U, euclideanNormSq (p - 0) < 1 ^ 2 ∧ ∃ q ∈ U, 1 ^ 2 < euclideanNormSq (q - 0) := by
  have hc : Continuous fun t : ℝ => (1 + t) • ω := by fun_prop
  have hpre : IsOpen ((fun t : ℝ => (1 + t) • ω) ⁻¹' U) := hU.preimage hc
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hpre 0 (by simpa using hωU)
  have hm : ∀ t : ℝ, |t| < η → (1 + t) • ω ∈ U := fun t ht =>
    hball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact ht)
  have hsq : ∀ t : ℝ, euclideanNormSq ((1 + t) • ω - 0) = (1 + t) ^ 2 := fun t => by
    rw [sub_zero, euclideanNormSq_smul, hω, mul_one]
  have hη1 : 0 < min (η / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  refine ⟨(1 + -min (η / 2) (1 / 2)) • ω, hm _ ?_, ?_, (1 + min (η / 2) (1 / 2)) • ω, hm _ ?_, ?_⟩
  · rw [abs_neg, abs_of_pos hη1]; linarith [min_le_left (η / 2) (1 / 2)]
  · rw [hsq]; nlinarith [min_le_right (η / 2) (1 / 2)]
  · rw [abs_of_pos hη1]; linarith [min_le_left (η / 2) (1 / 2)]
  · rw [hsq]; nlinarith

/-- **Two extensions on overlapping balls about the sphere agree on the overlap** [BDS82, 28.4,
p. 216], `n + 1 ≥ 2`: for `ω₁`, `ω₂` on the unit sphere with `|ω₁ − ω₂|_∞ < δ`, functions
monogenic on `B(ω₁, δ)` and `B(ω₂, δ)` and equal to `f` on the sphere agree on the intersection. -/
theorem eqOn_ball_inter_ball_of_sphere (hn : 2 ≤ n + 1)
    {f g₁ g₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {ω₁ ω₂ : EuclideanPoint (n + 1)} {δ : ℝ} (hω₂ : euclideanNormSq ω₂ = 1)
    (h12 : dist ω₂ ω₁ < δ) (hg₁ : SmoothMonogenicOnNhd g₁ (ball ω₁ δ))
    (hg₂ : SmoothMonogenicOnNhd g₂ (ball ω₂ δ))
    (hf₁ : ∀ x ∈ ball ω₁ δ, euclideanNormSq x = 1 → g₁ x = f x)
    (hf₂ : ∀ x ∈ ball ω₂ δ, euclideanNormSq x = 1 → g₂ x = f x) :
    EqOn g₁ g₂ (ball ω₁ δ ∩ ball ω₂ δ) := by
  have hδ : 0 < δ := dist_nonneg.trans_lt h12
  have hU : IsOpen (ball ω₁ δ ∩ ball ω₂ δ) := isOpen_ball.inter isOpen_ball
  have hUc : IsPreconnected (ball ω₁ δ ∩ ball ω₂ δ) :=
    ((convex_ball ω₁ δ).inter (convex_ball ω₂ δ)).isPreconnected
  have hω₂U : ω₂ ∈ ball ω₁ δ ∩ ball ω₂ δ := ⟨h12, mem_ball_self hδ⟩
  have hm : SmoothMonogenicOnNhd (fun x => g₁ x + (-1 : ℝ) • g₂ x) (ball ω₁ δ ∩ ball ω₂ δ) :=
    fun x hx => (hg₁ x hx.1).add ((hg₂ x hx.2).real_smul (-1))
  obtain ⟨p, hpU, hp, q, hqU, hq⟩ := exists_inside_outside_of_mem_sphere hU hω₂U hω₂
  have h0 := eqOn_zero_of_eqOn_zero_sphere hn hU hUc one_pos hm
    (fun x hx hxS => by
      rw [sub_zero, one_pow] at hxS
      simp [hf₁ x hx.1 hxS, hf₂ x hx.2 hxS]) hpU hp hqU hq
  intro x hx
  have h := h0 hx
  simp only [Pi.zero_apply, neg_one_smul] at h
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)

/-- `x/|x|` is on the unit sphere, at Euclidean distance `||x| − 1|` from `x`. -/
theorem euclideanNormSq_normalize {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    euclideanNormSq ((euclideanNorm x)⁻¹ • x) = 1 ∧
      euclideanNorm (x - (euclideanNorm x)⁻¹ • x) = |euclideanNorm x - 1| := by
  have hN := euclideanNorm_pos_of_ne_zero hx
  have hsq := sq_euclideanNorm x
  constructor
  · rw [euclideanNormSq_smul, ← hsq]
    field_simp
  · have he : x - (euclideanNorm x)⁻¹ • x = (1 - (euclideanNorm x)⁻¹) • x := by
      rw [sub_smul, one_smul]
    rw [he, euclideanNorm, euclideanNormSq_smul, ← hsq]
    have : (1 - (euclideanNorm x)⁻¹) ^ 2 * euclideanNorm x ^ 2 = (euclideanNorm x - 1) ^ 2 := by
      field_simp
    rw [this, Real.sqrt_sq_eq_abs]

/-- **Local monogenic extensions across the unit sphere glue to an annulus** [BDS82, 28.4,
p. 216], `n + 1 ≥ 2`: if near every point `ω` of the unit sphere some `g`, monogenic on an open
`W ∋ ω`, equals `f` on `W ∩ S`, then some `F`, monogenic on `1 − ε < |x| < 1 + ε` for some
`0 < ε < 1`, equals `f` on `S`. -/
theorem exists_smoothMonogenicOnNhd_annulus_of_local (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hloc : ∀ ω : EuclideanPoint (n + 1), euclideanNormSq ω = 1 →
      ∃ W : Set (EuclideanPoint (n + 1)), IsOpen W ∧ ω ∈ W ∧
        ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          SmoothMonogenicOnNhd g W ∧ ∀ x ∈ W, euclideanNormSq x = 1 → g x = f x) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd F (euclideanAnnulus 0 (1 - ε) (1 + ε)) ∧
        ∀ x, euclideanNormSq x = 1 → F x = f x := by
  choose! W hWo hωW g hg hgf using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (c := fun i : {x : EuclideanPoint (n + 1) // euclideanNormSq x = 1} => W i)
    isCompact_euclideanNormSq_eq_one (fun i => hWo i i.2)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hωW x hx⟩)
  have : Nonempty {x : EuclideanPoint (n + 1) // euclideanNormSq x = 1} :=
    ⟨⟨Pi.single 0 1, by simpa using euclideanNormSq_smul_single (n := n) 1⟩⟩
  choose! j hj using hleb
  obtain ⟨G, hGdef⟩ : ∃ G : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) →
      EuclideanCliffordAlgebra (n + 1), G = fun ω => g (j ω) := ⟨_, rfl⟩
  have hjS : ∀ ω, euclideanNormSq (j ω : EuclideanPoint (n + 1)) = 1 := fun ω => (j ω).2
  have hGm : ∀ ω, euclideanNormSq ω = 1 → SmoothMonogenicOnNhd (G ω) (ball ω δ) := fun ω hω => by
    rw [hGdef]; exact (hg _ (hjS ω)).mono (hj ω hω)
  have hGf : ∀ ω, euclideanNormSq ω = 1 → ∀ x ∈ ball ω δ, euclideanNormSq x = 1 → G ω x = f x :=
    fun ω hω x hx hxS => by rw [hGdef]; exact hgf _ (hjS ω) x (hj ω hω hx) hxS
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (δ / 8) (1 / 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; exact lt_min (by linarith) (by norm_num)
  have hεδ : ε ≤ δ / 8 := by rw [hεdef]; exact min_le_left _ _
  have hε1 : ε < 1 := by rw [hεdef]; linarith [min_le_right (δ / 8) (1 / 2)]
  -- the normalization `x/|x|` on the annulus
  have hnorm : ∀ x ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) (1 - ε) (1 + ε),
      euclideanNormSq ((euclideanNorm x)⁻¹ • x) = 1 ∧ dist x ((euclideanNorm x)⁻¹ • x) < δ / 8 := by
    intro x hx
    have hx' : 1 - ε < euclideanNorm x ∧ euclideanNorm x < 1 + ε := by
      simpa [euclideanAnnulus] using hx
    have hx0 : x ≠ 0 := fun h => by
      rw [h] at hx'
      have : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by
        simp [euclideanNorm, euclideanNormSq]
      linarith [hx'.1]
    obtain ⟨h1, h2⟩ := euclideanNormSq_normalize hx0
    refine ⟨h1, ?_⟩
    rw [dist_eq_norm]
    refine (norm_le_euclideanNorm _).trans_lt ?_
    rw [h2, abs_lt]
    constructor <;> linarith [hx'.1, hx'.2]
  refine ⟨ε, hε0, hε1, fun x => G ((euclideanNorm x)⁻¹ • x) x, fun x₀ hx₀ => ?_, fun x hx => ?_⟩
  · obtain ⟨hω₀S, hω₀⟩ := hnorm x₀ hx₀
    set ω₀ := (euclideanNorm x₀)⁻¹ • x₀ with hω₀def
    have hx₀B : x₀ ∈ ball ω₀ δ := by
      rw [mem_ball]; linarith [dist_comm x₀ ω₀]
    refine (hGm ω₀ hω₀S x₀ hx₀B).congr_of_eventuallyEq ?_
    have hN : ball x₀ (δ / 4) ∩ euclideanAnnulus 0 (1 - ε) (1 + ε) ∈ 𝓝 x₀ :=
      (isOpen_ball.inter (isOpen_euclideanAnnulus _ _ _)).mem_nhds ⟨mem_ball_self (by linarith),
        hx₀⟩
    filter_upwards [hN] with x hx
    obtain ⟨hωS, hω⟩ := hnorm x hx.2
    have hxx₀ : dist x x₀ < δ / 4 := hx.1
    have hωω₀ : dist ((euclideanNorm x)⁻¹ • x) ω₀ < δ := by
      calc dist ((euclideanNorm x)⁻¹ • x) ω₀
          ≤ dist ((euclideanNorm x)⁻¹ • x) x + dist x x₀ + dist x₀ ω₀ := dist_triangle4 _ _ _ _
        _ < δ := by rw [dist_comm] at hω; linarith
    have hxB : x ∈ ball ω₀ δ ∩ ball ((euclideanNorm x)⁻¹ • x) δ := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball]
        linarith [dist_triangle x x₀ ω₀, dist_comm x₀ ω₀]
      · rw [mem_ball]; linarith
    exact (eqOn_ball_inter_ball_of_sphere hn hωS hωω₀
      (hGm ω₀ hω₀S) (hGm _ hωS) (hGf ω₀ hω₀S) (hGf _ hωS) hxB)
  · have hN1 : euclideanNorm x = 1 := by rw [euclideanNorm, hx, Real.sqrt_one]
    simp only [hN1, inv_one, one_smul]
    exact hGf x hx x (mem_ball_self hδ) hx

end CliffordAnalysis
