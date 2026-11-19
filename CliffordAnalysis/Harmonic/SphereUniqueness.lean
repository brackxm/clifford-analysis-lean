/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Painleve
public import CliffordAnalysis.Harmonic.CauchyBall

/-!
# Uniqueness of the monogenic extension of a function on a sphere

The uniqueness half of the source's Cauchy–Kowalewski theorem for analytic functions on the unit
sphere [BDS82, 28.4, p. 216], and its consequence that a function monogenic in an annulus about
the sphere is the Cauchy–Kowalewski extension of its own trace [BDS82, 28.5, p. 216]: a function
monogenic about a sphere is determined by its values on the sphere; `n + 1 ≥ 2`.

* `eqOn_zero_of_eqOn_zero_sphere` — **a monogenic function vanishing on a sphere vanishes**: on a
  connected open `U` meeting both sides of `|x − c| = r`. The function equal to `f` inside the
  sphere and to `0` outside is continuous on `U`, since `f = 0` on the sphere, and monogenic off
  the sphere, so monogenic on `U` by Painlevé's theorem [BDS82, 28.3]
  (`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_sphere`); it vanishes near a point outside,
  so on `U` by the identity theorem (`eqOn_of_smoothDirac_of_eventuallyEq`), and `f = 0` inside.
  The same with the sides exchanged.
* `isPreconnected_euclideanAnnulus` — an annulus `R₁ < |x − c| < R₂` is connected, `n + 1 ≥ 2`:
  the image of the unit sphere times `]R₁, R₂[` under `(ω, t) ↦ c + t ω`.
* `eqOn_of_sphere_annulus` — **uniqueness of the Cauchy–Kowalewski extension** [BDS82, 28.4,
  p. 216]: two functions monogenic in annuli `R₁ < |x| < R₂`, `R₁' < |x| < R₂'` about the unit
  sphere with the same values on it agree on the common annulus; in particular a function
  monogenic in an annulus about the sphere is the only monogenic extension of its trace there
  [BDS82, 28.5, p. 216].

The source proves uniqueness inside its existence proof, through the Cauchy–Kowalewski theorem for
the Laplacian; here it is Painlevé's theorem across the sphere and the identity theorem. The
existence half of 28.4 is `CKSmooth/SphereCKExtension.lean`, for analyticity read in stereographic
charts, and `AnalyticFunctional/SphereAnalyticRestriction.lean`, for functions analytic at the
points of `S`; the topology of 28.5 is not formalized, and the analytic functionals of 28.6 are
reached only through `AnalyticFunctional/AnalyticFunctionalsSphere.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- One side at a time: for `A`, `B` open and disjoint, `U` open and connected with
`U ∖ S ⊆ A ∪ B` for the sphere `S = {|x − c| = r}`, a function monogenic on `U` vanishing on
`U ∩ S` vanishes on `U ∩ A` as soon as `U` meets `B`. -/
theorem eqOn_zero_of_eqOn_zero_sphere_one_side (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U A B : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) {c : EuclideanPoint (n + 1)} {r : ℝ}
    (hr : 0 < r) (hAB' : ∀ x ∈ U, euclideanNormSq (x - c) ≠ r ^ 2 → x ∈ A ∪ B)
    (hS : ∀ x ∈ U, euclideanNormSq (x - c) = r ^ 2 → x ∉ A)
    (hf : SmoothMonogenicOnNhd f U) (h0 : ∀ x ∈ U, euclideanNormSq (x - c) = r ^ 2 → f x = 0)
    {q : EuclideanPoint (n + 1)} (hqU : q ∈ U) (hqB : q ∈ B) :
    ∀ x ∈ U, x ∈ A → f x = 0 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      g = fun x => if x ∈ A then f x else 0 := ⟨_, rfl⟩
  have hgA : ∀ x ∈ A, g =ᶠ[𝓝 x] f := fun x hx =>
    eventually_of_mem (hA.mem_nhds hx) fun y hy => by rw [hg]; simp [hy]
  have hgB : ∀ x ∈ B, g =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    eventually_of_mem (hB.mem_nhds hx) fun y hy => by
      rw [hg]; simp [Set.disjoint_right.1 hAB hy]
  -- `g` is monogenic off the sphere
  have hgm : SmoothMonogenicOnNhd g (U \ {x | euclideanNormSq (x - c) = r ^ 2}) := by
    intro x hx
    rcases hAB' x hx.1 hx.2 with hxA | hxB
    · exact (hf x hx.1).congr_of_eventuallyEq (hgA x hxA).symm
    · exact smoothMonogenicAt_zero.congr_of_eventuallyEq (hgB x hxB).symm
  -- `g` is continuous on `U`
  have hfc : ∀ x ∈ U, ContinuousAt (cliffordCoordinates f) x := fun x hx =>
    (hf x hx).1.continuousAt
  have hgc : ContinuousOn (cliffordCoordinates g) U := by
    intro x hx
    by_cases hxS : euclideanNormSq (x - c) = r ^ 2
    · have hgx : g x = 0 := by rw [hg]; simp [hS x hx hxS]
      have hfx : cliffordCoordinates f x = 0 := by simp [h0 x hx hxS]
      have hlim := (hfc x hx).tendsto
      rw [hfx] at hlim
      refine ContinuousAt.continuousWithinAt ?_
      show Tendsto (cliffordCoordinates g) (𝓝 x) (𝓝 (cliffordCoordinates g x))
      rw [show cliffordCoordinates g x = 0 by simp [hgx]]
      refine squeeze_zero_norm (fun y => ?_) (tendsto_norm_zero.comp hlim)
      by_cases hy : y ∈ A
      · simp [hg, hy]
      · simp [hg, hy]
    · rcases hAB' x hx hxS with hxA | hxB
      · exact ((hfc x hx).congr (by
          filter_upwards [hgA x hxA] with y hy
          simp [hy])).continuousWithinAt
      · exact (continuousAt_const.congr (by
          filter_upwards [hgB x hxB] with y hy
          simp [hy] : (fun _ => (0 : EuclideanCliffordCoordinates (n + 1))) =ᶠ[𝓝 x]
            cliffordCoordinates g)).continuousWithinAt
  -- Painlevé's theorem across the sphere, then the identity theorem
  have hgU := smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_sphere hn hU hr hgc hgm
  have h0U : SmoothMonogenicOnNhd (fun _ : EuclideanPoint (n + 1) =>
      (0 : EuclideanCliffordAlgebra (n + 1))) U := fun _ _ => smoothMonogenicAt_zero
  rw [smoothMonogenicOnNhd_iff_of_isOpen hU] at hgU h0U
  have heq := eqOn_of_smoothDirac_of_eventuallyEq hn hU hUc (hgU.1.cliffordContDiffOn 2) hgU.2
    (h0U.1.cliffordContDiffOn 2) h0U.2 hqU (hgB q hqB)
  intro x hx hxA
  have h := heq hx
  rw [hg] at h
  simpa [hxA] using h

@[deprecated (since := "2026-11-18")] alias eqOn_zero_of_eqOn_zero_sphere_aux :=
  eqOn_zero_of_eqOn_zero_sphere_one_side

/-- **A monogenic function vanishing on a sphere vanishes** [BDS82, 28.4, p. 216], `n + 1 ≥ 2`:
for `U` open and connected, containing points `p` inside and `q` outside the sphere
`|x − c| = r`, a function monogenic on `U` and zero on `U ∩ {|x − c| = r}` is zero on `U`. -/
theorem eqOn_zero_of_eqOn_zero_sphere (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hUc : IsPreconnected U)
    {c : EuclideanPoint (n + 1)} {r : ℝ} (hr : 0 < r) (hf : SmoothMonogenicOnNhd f U)
    (h0 : ∀ x ∈ U, euclideanNormSq (x - c) = r ^ 2 → f x = 0)
    {p q : EuclideanPoint (n + 1)} (hpU : p ∈ U) (hp : euclideanNormSq (p - c) < r ^ 2)
    (hqU : q ∈ U) (hq : r ^ 2 < euclideanNormSq (q - c)) :
    EqOn f 0 U := by
  have hcont : Continuous fun x : EuclideanPoint (n + 1) => euclideanNormSq (x - c) :=
    (contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).continuous.comp (continuous_id.sub continuous_const)
  have hI : IsOpen {x : EuclideanPoint (n + 1) | euclideanNormSq (x - c) < r ^ 2} :=
    isOpen_lt hcont continuous_const
  have hO : IsOpen {x : EuclideanPoint (n + 1) | r ^ 2 < euclideanNormSq (x - c)} :=
    isOpen_lt continuous_const hcont
  have hIO : Disjoint {x : EuclideanPoint (n + 1) | euclideanNormSq (x - c) < r ^ 2}
      {x | r ^ 2 < euclideanNormSq (x - c)} :=
    Set.disjoint_left.2 fun x (h1 : euclideanNormSq (x - c) < r ^ 2)
      (h2 : r ^ 2 < euclideanNormSq (x - c)) => lt_asymm h1 h2
  have hcover : ∀ x ∈ U, euclideanNormSq (x - c) ≠ r ^ 2 →
      x ∈ {x : EuclideanPoint (n + 1) | euclideanNormSq (x - c) < r ^ 2} ∪
        {x | r ^ 2 < euclideanNormSq (x - c)} := fun x _ hx => lt_or_gt_of_ne hx
  have hin := eqOn_zero_of_eqOn_zero_sphere_one_side hn hU hUc hI hO hIO hr hcover
    (fun x _ hx h => (ne_of_lt h) hx) hf h0 hqU hq
  have hout := eqOn_zero_of_eqOn_zero_sphere_one_side hn hU hUc hO hI hIO.symm hr
    (fun x hxU hx => (hcover x hxU hx).symm) (fun x _ hx h => (ne_of_lt h) hx.symm) hf h0 hpU hp
  intro x hx
  rcases eq_or_ne (euclideanNormSq (x - c)) (r ^ 2) with hxS | hxS
  · exact h0 x hx hxS
  · rcases hcover x hx hxS with h | h
    · exact hin x hx h
    · exact hout x hx h

/-! ## Annuli about the unit sphere -/

/-- An annulus `R₁ < |x − c| < R₂`, `0 ≤ R₁`, is connected, `n + 1 ≥ 2`: the image of the unit
sphere times `]R₁, R₂[` under `(ω, t) ↦ c + t ω`. -/
theorem isPreconnected_euclideanAnnulus (hn : 2 ≤ n + 1) (c : EuclideanPoint (n + 1)) {R₁ R₂ : ℝ}
    (h1 : 0 ≤ R₁) : IsPreconnected (euclideanAnnulus c R₁ R₂) := by
  set e := euclideanSpaceEquiv (n + 1) with he
  set c' := e.symm c with hc'
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  have hT : IsPreconnected ((fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => c' + p.2 • p.1) ''
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×ˢ Ioo R₁ R₂)) :=
    ((isPreconnected_sphere hrank 0 1).prod isPreconnected_Ioo).image _
      (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ =>
        c' + p.2 • p.1).continuousOn
  have hset : (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => c' + p.2 • p.1) ''
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×ˢ Ioo R₁ R₂) =
      e ⁻¹' euclideanAnnulus c R₁ R₂ := by
    ext y
    simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ioo, Prod.exists,
      mem_preimage, euclideanAnnulus, mem_ofPred_eq]
    rw [he, euclideanNorm_euclideanSpaceEquiv_sub, ← he, ← hc']
    constructor
    · rintro ⟨ω, t, ⟨hω, ht1, ht2⟩, rfl⟩
      have : ‖c' + t • ω - c'‖ = t := by
        rw [add_sub_cancel_left, norm_smul, hω, mul_one, Real.norm_of_nonneg (h1.trans ht1.le)]
      rw [this]
      exact ⟨ht1, ht2⟩
    · rintro ⟨hy1, hy2⟩
      have hpos : 0 < ‖y - c'‖ := h1.trans_lt hy1
      refine ⟨‖y - c'‖⁻¹ • (y - c'), ‖y - c'‖, ⟨?_, hy1, hy2⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
  rw [hset] at hT
  have h := hT.image e e.continuous.continuousOn
  rwa [image_preimage_eq _ e.surjective] at h

/-- `|t e₀|² = t²`. -/
theorem euclideanNormSq_smul_single (t : ℝ) :
    euclideanNormSq (t • Pi.single 0 1 : EuclideanPoint (n + 1)) = t ^ 2 := by
  simp [euclideanNormSq, Pi.single_apply]

/-- **Uniqueness of the Cauchy–Kowalewski extension** [BDS82, 28.4, p. 216; 28.5, p. 216],
`n + 1 ≥ 2`: two functions monogenic in annuli `R₁ < |x| < R₂` and `R₁' < |x| < R₂'` about the
unit sphere, `0 ≤ R₁ < 1`, `R₁' < 1 < R₂, R₂'`, which agree on the sphere `|x| = 1` agree on the
common annulus `max R₁ R₁' < |x| < min R₂ R₂'`. -/
theorem eqOn_of_sphere_annulus (hn : 2 ≤ n + 1)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ R₁' R₂' : ℝ}
    (h1 : 0 ≤ R₁) (hR₁ : R₁ < 1) (hR₁' : R₁' < 1) (hR₂ : 1 < R₂)
    (hR₂' : 1 < R₂') (hf : SmoothMonogenicOnNhd f (euclideanAnnulus 0 R₁ R₂))
    (hg : SmoothMonogenicOnNhd g (euclideanAnnulus 0 R₁' R₂'))
    (hfg : ∀ x, euclideanNormSq x = 1 → f x = g x) :
    EqOn f g (euclideanAnnulus 0 (max R₁ R₁') (min R₂ R₂')) := by
  set U := euclideanAnnulus (0 : EuclideanPoint (n + 1)) (max R₁ R₁') (min R₂ R₂')
  have hUf : U ⊆ euclideanAnnulus 0 R₁ R₂ := fun x hx =>
    ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have hUg : U ⊆ euclideanAnnulus 0 R₁' R₂' := fun x hx =>
    ⟨(le_max_right _ _).trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hm : SmoothMonogenicOnNhd (fun x => f x + (-1 : ℝ) • g x) U := fun x hx =>
    (hf x (hUf hx)).add ((hg x (hUg hx)).real_smul (-1))
  -- a point inside and a point outside the sphere
  have hmem : ∀ t : ℝ, max R₁ R₁' < t → t < min R₂ R₂' →
      (t • Pi.single 0 1 : EuclideanPoint (n + 1)) ∈ U := fun t ht1 ht2 => by
    have ht : 0 ≤ t := (h1.trans (le_max_left _ _)).trans ht1.le
    have hnorm : euclideanNorm ((t • Pi.single 0 1 : EuclideanPoint (n + 1)) - 0) = t := by
      rw [sub_zero, euclideanNorm, euclideanNormSq_smul_single, Real.sqrt_sq ht]
    exact ⟨by rw [hnorm]; exact ht1, by rw [hnorm]; exact ht2⟩
  have hmax : max R₁ R₁' < 1 := max_lt hR₁ hR₁'
  have hmin : 1 < min R₂ R₂' := lt_min hR₂ hR₂'
  have hmax0 : 0 ≤ max R₁ R₁' := h1.trans (le_max_left _ _)
  have h0 := eqOn_zero_of_eqOn_zero_sphere hn (isOpen_euclideanAnnulus _ _ _)
    (isPreconnected_euclideanAnnulus hn 0 hmax0) one_pos hm
    (fun x _ hx => by
      rw [sub_zero, one_pow] at hx
      simp [hfg x hx])
    (hmem ((max R₁ R₁' + 1) / 2) (by linarith) (by linarith))
    (by rw [sub_zero, euclideanNormSq_smul_single]; nlinarith)
    (hmem ((1 + min R₂ R₂') / 2) (by linarith) (by linarith))
    (by rw [sub_zero, euclideanNormSq_smul_single]; nlinarith)
  intro x hx
  have h := h0 hx
  simp only [Pi.zero_apply, neg_one_smul] at h
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)

end CliffordAnalysis
