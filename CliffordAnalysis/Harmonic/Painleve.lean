/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.CauchyBox
import CliffordAnalysis.Smooth.SphereReflection

/-!
# Painlevé's theorem for hyperplanes, spheres, Lipschitz graphs and `C¹` hypersurfaces

A function continuous on an open `U` and monogenic off a hyperplane, a sphere, a Lipschitz graph or a `C¹` hypersurface
is monogenic on `U`, `n ≥ 2` — the source's Painlevé theorem for surfaces [BDS82, 28.3]: the case of a coordinate
hyperplane [BDS82, 10.6] (`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_hyperplane`) transported by a reflection
and by the inversion, and the box argument of 10.6 carried over to graphs, which a regular level set locally is.

* `smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_affineHyperplane` — any hyperplane `⟨x, ν⟩ = d`: the reflection
  in `(ν − e₀)^⊥` carries it to `x₀ = d` and preserves monogenicity (`SmoothMonogenicOnNhd.smoothReflection`), and
  reflecting twice is `ι(w)² f = −f`.
* `smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_sphere` — any sphere: near a point `q` of it, the inversion about
  the antipode of `q` carries the sphere to a hyperplane and preserves monogenicity
  (`SmoothMonogenicOnNhd.smoothInversion`), and `I*² = −1` (`smoothInversion_smoothInversion`).
* `smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_lipschitzGraph` — the graph `xₖ = φ(x̂)` of a Lipschitz `φ`, by
  Morera's theorem: the flux through a box is a sum over thin columns (`norm_boxFlux_le_of_columns`), each meeting the
  graph in a slab whose flux is at most the oscillation times the faces (`norm_boxFlux_le_of_norm_sub_le`); a degenerate
  box has no flux (`boxFlux_eq_zero_of_apply_eq`).
* `smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_zeroSet` — a regular level set `{F = 0}`, `F` of class `C¹` with
  `F' ≠ 0` there: locally the graph of a Lipschitz function (`exists_lipschitzWith_graph_of_fderiv_pos`).
* `smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_biUnion_zeroSet` — finitely many regular level sets, one at a
  time.
* `smoothRightMonogenicOnNhd_of_smoothRightMonogenicOnNhd_diff_affineHyperplane`, `…_diff_sphere`,
  `…_diff_lipschitzGraph`, `…_diff_zeroSet`, `…_diff_biUnion_zeroSet` — the same for right monogenic functions, by
  reversion
  (`smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse`).

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Painlevé's theorem across any hyperplane** [BDS82, 10.6, 28.3], `n ≥ 2`: for `ν` a unit vector, `d` real, and
`f` continuous on an open `U` and monogenic on `U ∖ {⟨x, ν⟩ = d}`, `f` is monogenic on `U`. The reflection `R` in
`(ν − e₀)^⊥` has `⟨R x, ν⟩ = x₀`, so `ι(w) f(R ·)` is monogenic off `x₀ = d` and continuous, hence monogenic
(`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_hyperplane`); reflecting back gives `ι(w)² f = −f`. -/
theorem smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_affineHyperplane (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {ν : EuclideanPoint (n + 1)} (hν : ∑ k, ν k ^ 2 = 1) (d : ℝ)
    (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothMonogenicOnNhd f (U \ {x | ∑ k, ν k * x k = d})) :
    SmoothMonogenicOnNhd f U := by
  classical
  obtain ⟨e, hedef⟩ : ∃ e : EuclideanPoint (n + 1), e = fun k => if k = 0 then 1 else 0 := ⟨_, rfl⟩
  have hsume : ∀ x : EuclideanPoint (n + 1), ∑ k, e k * x k = x 0 := fun x => by
    rw [hedef]; simp
  by_cases hνe : ν = e
  · subst hνe
    refine smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_hyperplane hn hU 0 d hf ?_
    simpa only [hsume] using hm
  -- the reflection carrying `⟨x, ν⟩ = d` to `x₀ = d`
  obtain ⟨a, hadef⟩ : ∃ a : EuclideanPoint (n + 1), a = ν - e := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := fun h => hνe (sub_eq_zero.1 (hadef ▸ h))
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = ∑ k, a k ^ 2 := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hsdef]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ha0
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk)))
      (Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ k))
  have hνe1 : ∑ k, ν k * e k = ν 0 := by rw [hedef]; simp
  have hee : ∑ k, e k ^ 2 = 1 := by rw [hedef]; simp
  have hsa : s = 2 - 2 * ν 0 := by
    have h : ∀ k, (ν - e) k ^ 2 = ν k ^ 2 - 2 * (ν k * e k) + e k ^ 2 := fun k => by
      simp only [Pi.sub_apply]; ring
    rw [hsdef, hadef, Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hν, hνe1, hee]
    ring
  have hνa : ∑ k, a k * ν k = s / 2 := by
    have h : ∀ k, (ν - e) k * ν k = ν k ^ 2 - ν k * e k := fun k => by simp only [Pi.sub_apply]; ring
    rw [hsa, hadef, Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib, hν, hνe1]
    ring
  obtain ⟨w, hwdef⟩ : ∃ w : EuclideanPoint (n + 1), w = (Real.sqrt s)⁻¹ • a := ⟨_, rfl⟩
  have hw : ∑ k, w k ^ 2 = 1 := by
    rw [hwdef]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hs.le, ← Finset.mul_sum, ← hsdef]
    exact inv_mul_cancel₀ hs.ne'
  obtain ⟨R, hRdef⟩ : ∃ R : EuclideanPoint (n + 1) →L[ℝ] EuclideanPoint (n + 1),
      R = linearSubstMap (reflectionMatrix w) := ⟨_, rfl⟩
  have hRapply : ∀ x j, R x j = x j - 2 * (∑ k, w k * x k) * w j := fun x j => by
    rw [hRdef, linearSubstMap_apply]
    have h1 : ∀ k, reflectionMatrix w j k * x k = (if j = k then x k else 0) - 2 * w j * (w k * x k) := fun k => by
      simp only [reflectionMatrix]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
    simp only [Finset.mem_univ, ite_true]
    ring
  have hRν : ∀ x, ∑ k, ν k * R x k = x 0 := fun x => by
    simp only [hRapply, mul_sub, Finset.sum_sub_distrib]
    have hw' : ∀ k, w k = (Real.sqrt s)⁻¹ * a k := fun k => by rw [hwdef]; rfl
    have hsq : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = s⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hs.le]
    have hS : ∑ j, w j * x j = (Real.sqrt s)⁻¹ * ∑ j, a j * x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hw' j]; ring
    have hνw : ∑ k, ν k * w k = (Real.sqrt s)⁻¹ * (s / 2) := by
      rw [← hνa, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [hw' k]; ring
    have h2 : ∑ k, ν k * (2 * (∑ j, w j * x j) * w k) = ∑ k, a k * x k := by
      obtain ⟨T, hT⟩ : ∃ T, T = ∑ j, w j * x j := ⟨_, rfl⟩
      rw [← hT]
      have h3 : ∑ k, ν k * (2 * T * w k) = 2 * T * ∑ k, ν k * w k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [h3, hT, hS, hνw]
      calc 2 * ((Real.sqrt s)⁻¹ * ∑ j, a j * x j) * ((Real.sqrt s)⁻¹ * (s / 2))
          = ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) * s * ∑ j, a j * x j := by ring
        _ = ∑ k, a k * x k := by rw [hsq, inv_mul_cancel₀ hs.ne', one_mul]
    rw [h2, ← hsume x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hadef]; simp only [Pi.sub_apply]; ring
  have hRinv : Function.Involutive R := hRdef ▸ linearSubstMap_reflectionMatrix_involutive hw
  -- the reflected function, monogenic off `x₀ = d`
  have hg := hm.smoothReflection hw
  rw [← hRdef] at hg
  have hpre : R ⁻¹' (U \ {x | ∑ k, ν k * x k = d}) = R ⁻¹' U \ {x | x 0 = d} := by
    ext x; simp only [mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, hRν]
  rw [hpre] at hg
  have hgc : ContinuousOn (cliffordCoordinates (smoothReflection w f)) (R ⁻¹' U) := by
    have : cliffordCoordinates (smoothReflection w f) = fun y => cliffordMulCoord (n + 1)
        (euclideanCliffordCoordinateEquiv (n + 1) (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) w))
        (cliffordCoordinates f (R y)) := by
      funext y
      simp only [smoothReflection, cliffordCoordinates_apply, cliffordMulCoord_apply, hRdef]
    rw [this]
    exact (ContinuousLinearMap.continuous _).comp_continuousOn (hf.comp R.continuous.continuousOn fun y hy => hy)
  have hg' := smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_hyperplane hn (hU.preimage R.continuous) 0 d hgc hg
  -- reflecting back
  have hgg := hg'.smoothReflection hw
  rw [← hRdef, ← preimage_comp, show R ∘ R = id from funext hRinv, preimage_id] at hgg
  have hneg : smoothReflection w (smoothReflection w f) = fun x => (-1 : ℝ) • f x := by
    funext x
    simp only [smoothReflection, ← hRdef, hRinv (x)]
    rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_apply', Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    congr 1
    rw [show ∑ k, w k ^ 2 = 1 from hw]
  rw [hneg] at hgg
  intro x hx
  have h := (hgg x hx).real_smul (-1)
  simpa [smul_smul] using h

/-- **Painlevé's theorem across a sphere through the origin**, `n ≥ 2`: for `|c|² = r²`, `r > 0`, `f` continuous on an
open `U` and monogenic on `U ∖ {|x − c|² = r²}` is monogenic at each `q ≠ 0` of `U`. The inversion carries the sphere
minus `0` to the hyperplane `⟨y, c⟩ = 1/2`, since `|x|² = 2⟨x, c⟩` on the sphere; `I* f` is monogenic off it and
continuous, so monogenic (`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_affineHyperplane`), and `I*² f = −f`. -/
theorem smoothMonogenicAt_of_smoothMonogenicOnNhd_diff_sphere_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {c : EuclideanPoint (n + 1)} {r : ℝ} (hr : 0 < r) (hc : euclideanNormSq c = r ^ 2)
    (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothMonogenicOnNhd f (U \ {x | euclideanNormSq (x - c) = r ^ 2})) {q : EuclideanPoint (n + 1)}
    (hqU : q ∈ U) (hq0 : q ≠ 0) : SmoothMonogenicAt f q := by
  -- the sphere goes to a hyperplane
  have hsph : ∀ x : EuclideanPoint (n + 1), x ≠ 0 → euclideanNormSq (x - c) = r ^ 2 →
      ∑ k, (r⁻¹ • c) k * inversionMap x k = (2 * r)⁻¹ := by
    intro x hx hxc
    have hx2 : euclideanNormSq x = 2 * ∑ k, c k * x k := by
      have h : euclideanNormSq (x - c) = euclideanNormSq x - 2 * ∑ k, c k * x k + euclideanNormSq c := by
        simp only [euclideanNormSq, Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum]
        congr 1; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hxc, hc] at h
      linarith
    have hne := euclideanNormSq_ne_zero hx
    simp only [inversionMap, Pi.smul_apply, smul_eq_mul]
    rw [show ∑ k, r⁻¹ * c k * (x k * (euclideanNormSq x)⁻¹) =
        r⁻¹ * (euclideanNormSq x)⁻¹ * ∑ k, c k * x k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
    have hsum : ∑ k, c k * x k = euclideanNormSq x / 2 := by linarith
    rw [hsum]
    field_simp
  have hν : ∑ k, (r⁻¹ • c) k ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [show ∑ k, c k ^ 2 = euclideanNormSq c from rfl, hc, inv_pow, inv_mul_cancel₀ (by positivity)]
  -- the inversion of `f`
  have hinvc : ContinuousOn inversionMap ({0}ᶜ : Set (EuclideanPoint (n + 1))) := fun x hx =>
    (contDiffAt_inversionMap hx).continuousAt.continuousWithinAt
  obtain ⟨V, hVdef⟩ : ∃ V : Set (EuclideanPoint (n + 1)), V = {0}ᶜ ∩ inversionMap ⁻¹' U := ⟨_, rfl⟩
  have hVo : IsOpen V := hVdef ▸ hinvc.isOpen_inter_preimage isOpen_compl_singleton hU
  have hgm : SmoothMonogenicOnNhd (smoothInversion f) (V \ {y | ∑ k, (r⁻¹ • c) k * y k = (2 * r)⁻¹}) := by
    refine (hm.smoothInversion).mono fun y hy => ⟨by rw [hVdef] at hy; exact hy.1.1, ?_⟩
    rw [hVdef] at hy
    refine ⟨hy.1.2, fun hS => hy.2 ?_⟩
    have h := hsph _ (inversionMap_ne_zero hy.1.1) hS
    rwa [inversionMap_inversionMap hy.1.1] at h
  have hgc : ContinuousOn (cliffordCoordinates (smoothInversion f)) V := by
    have : cliffordCoordinates (smoothInversion f) = fun y => cliffordMulCoord (n + 1)
        (cliffordCoordinates (cauchyKernel (n + 1)) y) (cliffordCoordinates f (inversionMap y)) := by
      funext y; simp only [smoothInversion, cliffordCoordinates_apply, cliffordMulCoord_apply]
    rw [this]
    refine ContinuousOn.clm_apply (ContinuousOn.clm_apply continuousOn_const ?_) ?_
    · exact fun y hy => (cliffordSmoothAt_cauchyKernel (by rw [hVdef] at hy; exact hy.1)).continuousAt.continuousWithinAt
    · exact hf.comp (hinvc.mono fun y hy => by rw [hVdef] at hy; exact hy.1) fun y hy => by
        rw [hVdef] at hy; exact hy.2
  have hg := smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_affineHyperplane hn hVo hν _ hgc hgm
  -- inverting back
  have hgg := hg.smoothInversion q ⟨hq0, by
    rw [hVdef]; exact ⟨inversionMap_ne_zero hq0, by rw [mem_preimage, inversionMap_inversionMap hq0]; exact hqU⟩⟩
  have hev : smoothInversion (smoothInversion f) =ᶠ[𝓝 q] fun x => (-1 : ℝ) • f x :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hq0) fun x hx => by
      rw [smoothInversion_smoothInversion hx]; exact (neg_one_smul ℝ _).symm
  have h := (hgg.congr_of_eventuallyEq hev).real_smul (-1)
  simpa [smul_smul] using h

/-- **Painlevé's theorem across a sphere** [BDS82, 28.3], `n ≥ 2`: for `r > 0` and `f` continuous on an open `U` and
monogenic on `U ∖ {|x − c| = r}`, `f` is monogenic on `U`. Near a point `q` of the sphere, translate the antipode
`2c − q` to the origin (`smoothMonogenicAt_of_smoothMonogenicOnNhd_diff_sphere_zero`). -/
theorem smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_sphere (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {c : EuclideanPoint (n + 1)} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothMonogenicOnNhd f (U \ {x | euclideanNormSq (x - c) = r ^ 2})) :
    SmoothMonogenicOnNhd f U := by
  intro q hq
  by_cases hqS : euclideanNormSq (q - c) = r ^ 2
  swap
  · exact hm q ⟨hq, hqS⟩
  -- translate the antipode `u = 2c − q` to the origin
  obtain ⟨u, hudef⟩ : ∃ u : EuclideanPoint (n + 1), u = (2 : ℝ) • c - q := ⟨_, rfl⟩
  have htr : ∀ z : EuclideanPoint (n + 1), u + (1 : ℝ) • z = u + z := fun z => by rw [one_smul]
  obtain ⟨f₀, hf₀def⟩ : ∃ f₀ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      f₀ = fun z => f (u + z) := ⟨_, rfl⟩
  have hU₀ : IsOpen ((fun z => u + z) ⁻¹' U) := hU.preimage (continuous_const.add continuous_id)
  have hf₀c : ContinuousOn (cliffordCoordinates f₀) ((fun z => u + z) ⁻¹' U) := by
    rw [hf₀def]
    exact hf.comp (continuous_const.add continuous_id).continuousOn fun z hz => hz
  have hcu : c - u = q - c := by rw [hudef, two_smul]; abel
  have hc₀ : euclideanNormSq (c - u) = r ^ 2 := by rw [hcu]; exact hqS
  have hm₀ : SmoothMonogenicOnNhd f₀ ((fun z => u + z) ⁻¹' U \ {z | euclideanNormSq (z - (c - u)) = r ^ 2}) := by
    intro z hz
    have h := SmoothMonogenicAt.comp_affine u 1 (x := z) (by
      rw [htr]
      exact hm (u + z) ⟨hz.1, fun h => hz.2 (by
        show euclideanNormSq (z - (c - u)) = r ^ 2
        rw [show z - (c - u) = u + z - c by abel]; exact h)⟩)
    rw [hf₀def]
    simpa only [htr] using h
  have hq₀ : q - u ≠ 0 := by
    intro h
    have h2 : q - u = (2 : ℝ) • (q - c) := by rw [hudef, smul_sub, two_smul, two_smul]; abel
    rw [h2] at h
    have h3 : q - c = 0 := (smul_eq_zero.1 h).resolve_left two_ne_zero
    rw [h3] at hqS
    have : euclideanNormSq (0 : EuclideanPoint (n + 1)) = 0 := by simp [euclideanNormSq]
    rw [this] at hqS
    exact absurd hqS.symm (by positivity)
  have h₀ := smoothMonogenicAt_of_smoothMonogenicOnNhd_diff_sphere_zero hn hU₀ hr hc₀ hf₀c hm₀
    (q := q - u) (by show u + (q - u) ∈ U; rw [add_sub_cancel]; exact hq) hq₀
  -- translating back
  have h := SmoothMonogenicAt.comp_affine (-u) 1 (x := q) (by
    rw [show -u + (1 : ℝ) • q = q - u by rw [one_smul]; abel]; exact h₀)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  rw [hf₀def]; simp only [one_smul]; congr 1; abel

/-! ## Painlevé's theorem off a Lipschitz graph -/

section LipschitzGraph

open MeasureTheory

/-- A box degenerate in one coordinate has zero flux. -/
theorem boxFlux_eq_zero_of_apply_eq {a b : EuclideanPoint (n + 1)} (j : Fin (n + 1)) (h : a j = b j)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)) : boxFlux a b g = 0 := by
  unfold boxFlux
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases eq_or_ne i j with rfl | hij
  · rw [h, sub_self, map_zero]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have hnull : volume (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) = 0 := by
      rw [Real.volume_Icc_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [h])
    rw [setIntegral_measure_zero _ hnull, setIntegral_measure_zero _ hnull, sub_self, map_zero]

/-- **The flux through a box is at most its oscillation times its faces**: if `‖g y − g z‖ ≤ ω` on `[a, b]` and every
side is at most `W`, then `‖∫_{∂[a, b]} dσ g‖ ≤ Λ ω Wⁿ`, `Λ = ∑ᵢ ‖eᵢ ·‖`. -/
theorem norm_boxFlux_le_of_norm_sub_le {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)} (hg : ContinuousOn g (Icc a b))
    {ω W : ℝ} (hW : ∀ l, b l - a l ≤ W) (hω : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, ‖g y - g z‖ ≤ ω) :
    ‖boxFlux a b g‖ ≤ (∑ i : Fin (n + 1), ‖cliffordCoordinateMulι i‖) * (ω * W ^ n) := by
  have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hω a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  have hface : ∀ i : Fin (n + 1), ‖(∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), g (i.insertNth (b i) x)) -
      ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), g (i.insertNth (a i) x)‖ ≤ ω * W ^ n := by
    intro i
    have hle : a ∘ i.succAbove ≤ b ∘ i.succAbove := fun l => hab _
    rw [← integral_sub (integrableOn_face hg i ⟨hab i, le_rfl⟩) (integrableOn_face hg i ⟨le_rfl, hab i⟩)]
    refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun x hx =>
      hω _ (insertNth_mem_Icc i ⟨hab i, le_rfl⟩ hx) _ (insertNth_mem_Icc i ⟨le_rfl, hab i⟩ hx)).trans ?_
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    refine mul_le_mul_of_nonneg_left ?_ hω0
    calc ∏ l, ((b ∘ i.succAbove) l - (a ∘ i.succAbove) l) ≤ ∏ _l : Fin n, W :=
          Finset.prod_le_prod₀ (fun l _ => sub_nonneg.2 (hle l)) fun l _ => hW _
      _ = W ^ n := by simp
  unfold boxFlux
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  gcongr with i
  exact ((cliffordCoordinateMulι i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hface i) (norm_nonneg _))

/-- **Columns suffice**: a bound `‖∫_{∂[a, b]} dσ g‖ ≤ K ∏_{l ≠ k} (bₗ − aₗ)` on the boxes in `[A, B]` whose sides other
than the `k`-th lie in `[δ/2, δ]` holds on every box in `[A, B]` whose sides other than the `k`-th are at least `δ/2`:
split off slices of width `δ/2` (`boxFlux_split`). -/
theorem norm_boxFlux_le_of_columns {A B : EuclideanPoint (n + 1)}
    {g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)} (hg : ContinuousOn g (Icc A B))
    (k : Fin (n + 1)) {δ K : ℝ} (hδ : 0 < δ)
    (hcol : ∀ a b, A ≤ a → a ≤ b → b ≤ B → (∀ l, l ≠ k → δ / 2 ≤ b l - a l ∧ b l - a l ≤ δ) →
      ‖boxFlux a b g‖ ≤ K * ∏ l ∈ Finset.univ.erase k, (b l - a l))
    {a b : EuclideanPoint (n + 1)} (hAa : A ≤ a) (hab : a ≤ b) (hbB : b ≤ B)
    (hw : ∀ l, l ≠ k → δ / 2 ≤ b l - a l) :
    ‖boxFlux a b g‖ ≤ K * ∏ l ∈ Finset.univ.erase k, (b l - a l) := by
  obtain ⟨N, hN⟩ : ∃ N, ∑ l ∈ Finset.univ.erase k, ⌊2 * (b l - a l) / δ⌋₊ ≤ N := ⟨_, le_rfl⟩
  induction N generalizing a b with
  | zero | succ N ih =>
  by_cases hall : ∀ l, l ≠ k → b l - a l ≤ δ
  · exact hcol a b hAa hab hbB fun l hl => ⟨hw l hl, hall l hl⟩
  push Not at hall
  obtain ⟨j, hjk, hj⟩ := hall
  have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩
  have hfj : 2 ≤ ⌊2 * (b j - a j) / δ⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (by linarith) hδ.le), le_div_iff₀ hδ]
    push_cast; linarith
  have hsum : ∀ a' b' : EuclideanPoint (n + 1), (∀ l, l ≠ j → b' l - a' l = b l - a l) →
      (∑ l ∈ Finset.univ.erase k, ⌊2 * (b' l - a' l) / δ⌋₊) + ⌊2 * (b j - a j) / δ⌋₊ =
        ⌊2 * (b' j - a' j) / δ⌋₊ + ∑ l ∈ Finset.univ.erase k, ⌊2 * (b l - a l) / δ⌋₊ := by
    intro a' b' h
    have hr : ∑ l ∈ (Finset.univ.erase k).erase j, ⌊2 * (b' l - a' l) / δ⌋₊ =
        ∑ l ∈ (Finset.univ.erase k).erase j, ⌊2 * (b l - a l) / δ⌋₊ :=
      Finset.sum_congr rfl fun l hl => by rw [h l (Finset.ne_of_mem_erase hl)]
    rw [← Finset.add_sum_erase (Finset.univ.erase k) (fun l => ⌊2 * (b' l - a' l) / δ⌋₊) hjmem,
      ← Finset.add_sum_erase (Finset.univ.erase k) (fun l => ⌊2 * (b l - a l) / δ⌋₊) hjmem, hr]
    ring
  have hprod : ∀ a' b' : EuclideanPoint (n + 1), (∀ l, l ≠ j → b' l - a' l = b l - a l) →
      (∏ l ∈ Finset.univ.erase k, (b' l - a' l)) * (b j - a j) =
        (b' j - a' j) * ∏ l ∈ Finset.univ.erase k, (b l - a l) := by
    intro a' b' h
    have hr : ∏ l ∈ (Finset.univ.erase k).erase j, (b' l - a' l) =
        ∏ l ∈ (Finset.univ.erase k).erase j, (b l - a l) :=
      Finset.prod_congr rfl fun l hl => by rw [h l (Finset.ne_of_mem_erase hl)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase k) (fun l => b' l - a' l) hjmem,
      ← Finset.mul_prod_erase (Finset.univ.erase k) (fun l => b l - a l) hjmem, hr]
    ring
  set c := a j + δ / 2
  have hc₁ : a j ≤ c := by simp only [c]; linarith
  have hc₂ : c ≤ b j := by simp only [c]; linarith
  have hupd₁ : ∀ l, l ≠ j → Function.update b j c l - a l = b l - a l := fun l hl => by
    rw [Function.update_of_ne hl]
  have hupd₂ : ∀ l, l ≠ j → b l - Function.update a j c l = b l - a l := fun l hl => by
    rw [Function.update_of_ne hl]
  have hle₁ : a ≤ Function.update b j c := fun l => by
    rcases eq_or_ne l j with rfl | hl <;> simp [*, hab l]
  have hle₂ : Function.update a j c ≤ b := fun l => by
    rcases eq_or_ne l j with rfl | hl <;> simp [*, hab l]
  have hw₁ : ∀ l, l ≠ k → δ / 2 ≤ Function.update b j c l - a l := fun l hl => by
    rcases eq_or_ne l j with rfl | hlj
    · simp [c]
    · rw [hupd₁ l hlj]; exact hw l hl
  have hw₂ : ∀ l, l ≠ k → δ / 2 ≤ b l - Function.update a j c l := fun l hl => by
    rcases eq_or_ne l j with rfl | hlj
    · simp only [Function.update_self, c]; linarith
    · rw [hupd₂ l hlj]; exact hw l hl
  have hm₁ := hsum a (Function.update b j c) hupd₁
  have hm₂ := hsum (Function.update a j c) b hupd₂
  have hf₁ : ⌊2 * (Function.update b j c j - a j) / δ⌋₊ = 1 := by
    simp only [Function.update_self, c, add_sub_cancel_left]
    rw [show 2 * (δ / 2) / δ = 1 by field_simp, Nat.floor_one]
  have hf₂ : ⌊2 * (b j - Function.update a j c j) / δ⌋₊ = ⌊2 * (b j - a j) / δ⌋₊ - 1 := by
    simp only [Function.update_self, c]
    rw [← Nat.floor_sub_one, show 2 * (b j - (a j + δ / 2)) / δ = 2 * (b j - a j) / δ - 1 by field_simp; ring]
  rw [hf₁] at hm₁
  rw [hf₂] at hm₂
  -- for `N = 0` the splitting coordinate contradicts the count; otherwise split
  first
  | omega
  | rw [boxFlux_split hab (hg.mono (Icc_subset_Icc hAa hbB)) j hc₁ hc₂]
    have hB₁ : Function.update b j c ≤ B := fun l => by
      rcases eq_or_ne l j with rfl | hl
      · simpa using hc₂.trans (hbB l)
      · simpa [hl] using hbB l
    have hA₂ : A ≤ Function.update a j c := fun l => by
      rcases eq_or_ne l j with rfl | hl
      · simpa using (hAa l).trans hc₁
      · simpa [hl] using hAa l
    have h₁ := ih (a := a) (b := Function.update b j c) hAa hle₁ hB₁ hw₁ (by omega)
    have h₂ := ih (a := Function.update a j c) (b := b) hA₂ hle₂ hbB hw₂ (by omega)
    have hp₁ := hprod a (Function.update b j c) hupd₁
    have hp₂ := hprod (Function.update a j c) b hupd₂
    simp only [Function.update_self, c] at hp₁ hp₂
    have hpos : 0 < b j - a j := by linarith
    have hsplitV : ∏ l ∈ Finset.univ.erase k, (Function.update b j c l - a l) +
        ∏ l ∈ Finset.univ.erase k, (b l - Function.update a j c l) = ∏ l ∈ Finset.univ.erase k, (b l - a l) := by
      refine mul_right_cancel₀ hpos.ne' ?_
      rw [add_mul, hp₁, hp₂]; ring
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add h₁ h₂
      _ = _ := by rw [← mul_add, hsplitV]

/-- **Painlevé's theorem off a Lipschitz graph**, `n ≥ 2`: for `φ` Lipschitz on `ℝⁿ` and `f` continuous on an open `U`
and monogenic on `U ∖ {xₖ = φ(x̂)}`, `x̂` the other coordinates, `f` is monogenic on `U` [BDS82, 28.3]; a `C¹`
hypersurface is locally such a graph (`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_zeroSet`). By Morera's theorem
(`smoothMonogenicOnNhd_of_boxFlux_eq_zero`): cut a box into columns of width about `δ`
(`norm_boxFlux_le_of_columns`); in a column the graph lies in a slab of height `2(L + 1)δ`, off which the flux
vanishes, and through which it is at most the oscillation of `f` times `(4(L + 1))ⁿ` times the area of the base
(`norm_boxFlux_le_of_norm_sub_le`). -/
theorem smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_lipschitzGraph (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ} {L : NNReal} (hφ : LipschitzWith L φ)
    (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothMonogenicOnNhd f (U \ {x | x k = φ (x ∘ k.succAbove)})) :
    SmoothMonogenicOnNhd f U := by
  have hΓ : IsClosed {x : EuclideanPoint (n + 1) | x k = φ (x ∘ k.succAbove)} :=
    isClosed_eq (continuous_apply k) (hφ.continuous.comp (continuous_pi fun j => continuous_apply _))
  have hV : IsOpen (U \ {x : EuclideanPoint (n + 1) | x k = φ (x ∘ k.succAbove)}) := hU.sdiff hΓ
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hV).1 hm
  have hoff : ∀ a b, a ≤ b → Icc a b ⊆ U → (∀ x ∈ Icc a b, x k ≠ φ (x ∘ k.succAbove)) →
      boxFlux a b (cliffordCoordinates f) = 0 := fun a b hab hsub hne =>
    boxFlux_eq_zero hab hV (fun x hx => ⟨hsub hx, hne x hx⟩) (hs.cliffordContDiffOn 1) hD
  refine smoothMonogenicOnNhd_of_boxFlux_eq_zero hn hU hf fun a b hab hsub => ?_
  by_cases hdeg : ∃ l, a l = b l
  · obtain ⟨l, hl⟩ := hdeg
    exact boxFlux_eq_zero_of_apply_eq l hl _
  push Not at hdeg
  have hlt : ∀ l, a l < b l := fun l => (hab l).lt_of_ne (hdeg l)
  set g := cliffordCoordinates f with hgdef
  have hg : ContinuousOn g (Icc a b) := hf.mono hsub
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  set Λ := ∑ i : Fin (n + 1), ‖cliffordCoordinateMulι i‖
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set V := ∏ l ∈ Finset.univ.erase k, (b l - a l)
  have hV0 : 0 ≤ V := Finset.prod_nonneg fun l _ => sub_nonneg.2 (hab l)
  have hL : 0 < (L : ℝ) + 1 := by positivity
  set C := (4 * ((L : ℝ) + 1)) ^ n
  have hC : 0 < C := by positivity
  set η := ε / ((Λ + 1) * C * (V + 1))
  have hη : 0 < η := by positivity
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η hη
  -- the width of the columns
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ : ∃ δ₀ > 0, ∀ l, δ₀ ≤ b l - a l :=
    ⟨Finset.univ.inf' Finset.univ_nonempty fun l => b l - a l,
      (Finset.lt_inf'_iff _).2 fun l _ => sub_pos.2 (hlt l), fun l => Finset.inf'_le _ (Finset.mem_univ l)⟩
  set δ := min δ₀ (ρ / (4 * ((L : ℝ) + 1)))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδρ : 2 * ((L : ℝ) + 1) * δ < ρ := by
    have h := min_le_right δ₀ (ρ / (4 * ((L : ℝ) + 1)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  -- the bound on a column
  have hcol : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b →
      (∀ l, l ≠ k → δ / 2 ≤ b' l - a' l ∧ b' l - a' l ≤ δ) →
      ‖boxFlux a' b' g‖ ≤ Λ * η * C * ∏ l ∈ Finset.univ.erase k, (b' l - a' l) := by
    intro a' b' haa' hab' hbb' hw
    have hsub' : Icc a' b' ⊆ Icc a b := Icc_subset_Icc haa' hbb'
    have hg' : ContinuousOn g (Icc a' b') := hg.mono hsub'
    set c := φ (a' ∘ k.succAbove)
    have hφx : ∀ x ∈ Icc a' b', |φ (x ∘ k.succAbove) - c| ≤ L * δ := by
      intro x hx
      rw [← Real.dist_eq]
      refine (hφ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.2)
      refine (dist_pi_le_iff hδ.le).2 fun j => ?_
      have h1 := hx.1 (k.succAbove j)
      have h2 := hx.2 (k.succAbove j)
      have h3 := (hw (k.succAbove j) (Fin.succAbove_ne k j)).2
      simp only [Function.comp_apply, Real.dist_eq]
      rw [abs_le]; constructor <;> linarith
    set s := max (a' k) (min (b' k) (c - (L + 1) * δ))
    set t := min (b' k) (max s (c + (L + 1) * δ))
    have has : a' k ≤ s := le_max_left _ _
    have hsb : s ≤ b' k := max_le (hab' k) (min_le_left _ _)
    have hst : s ≤ t := le_min hsb (le_max_left _ _)
    have htb : t ≤ b' k := min_le_left _ _
    have hts : t - s ≤ 2 * ((L : ℝ) + 1) * δ := by
      have : 0 ≤ 2 * ((L : ℝ) + 1) * δ := by positivity
      rcases max_choice s (c + (L + 1) * δ) with h | h
      · have : t ≤ s := (min_le_right _ _).trans h.le
        nlinarith
      · rcases min_choice (b' k) (c - (L + 1) * δ) with h' | h'
        · have : b' k ≤ s := h' ▸ le_max_right (a' k) _
          linarith
        · have h1 : c - (L + 1) * δ ≤ s := h' ▸ le_max_right (a' k) _
          have h2 : t ≤ c + (L + 1) * δ := (min_le_right _ _).trans h.le
          linarith
    have hupd : ∀ {u v : EuclideanPoint (n + 1)} {r : ℝ}, u ≤ v → u k ≤ r → r ≤ v k →
        u ≤ Function.update v k r ∧ Function.update u k r ≤ v := fun huv h1 h2 =>
      ⟨fun l => by rcases eq_or_ne l k with rfl | hl <;> simp [*, huv l],
       fun l => by rcases eq_or_ne l k with rfl | hl <;> simp [*, huv l]⟩
    have hIcc : ∀ {u v : EuclideanPoint (n + 1)} {r r' : ℝ}, a' k ≤ r → r' ≤ b' k → a' ≤ u → v ≤ b' →
        Icc (Function.update u k r) (Function.update v k r') ⊆ Icc a' b' := fun h1 h2 hu hv x hx =>
      ⟨fun l => le_trans (by rcases eq_or_ne l k with rfl | hl <;> simp [*, hu l]) (hx.1 l),
       fun l => le_trans (hx.2 l) (by rcases eq_or_ne l k with rfl | hl <;> simp [*, hv l])⟩
    have hub : ∀ {r : ℝ}, r ≤ b' k → Function.update b' k r ≤ b' := fun hr l => by
      rcases eq_or_ne l k with rfl | hl <;> simp [*]
    have hla : ∀ {r : ℝ}, a' k ≤ r → a' ≤ Function.update a' k r := fun hr l => by
      rcases eq_or_ne l k with rfl | hl <;> simp [*]
    rw [boxFlux_split hab' hg' k has hsb]
    have hle₁ : Function.update a' k s ≤ b' := (hupd hab' has hsb).2
    rw [boxFlux_split hle₁ (hg'.mono (Icc_subset_Icc (hla has) le_rfl)) k (by simpa using hst) htb,
      Function.update_idem]
    -- below and above the slab
    have hlow : boxFlux a' (Function.update b' k s) g = 0 := by
      rcases max_choice (a' k) (min (b' k) (c - (L + 1) * δ)) with h | h
      · exact boxFlux_eq_zero_of_apply_eq k (by rw [Function.update_self]; exact h.symm) _
      · have hs' : s ≤ c - (L + 1) * δ := (le_of_eq h).trans (min_le_right _ _)
        refine hoff _ _ (hupd hab' has hsb).1
          ((Icc_subset_Icc_right (hub hsb)).trans (hsub'.trans (fun x hx => hsub hx))) fun x hx => ?_
        have hx' : x ∈ Icc a' b' := Icc_subset_Icc_right (hub hsb) hx
        have hxk : x k ≤ s := by simpa using hx.2 k
        have := (abs_le.1 (hφx x hx')).1
        intro he
        nlinarith
    have hup : boxFlux (Function.update a' k t) b' g = 0 := by
      rcases min_choice (b' k) (max s (c + (L + 1) * δ)) with h | h
      · exact boxFlux_eq_zero_of_apply_eq k (by rw [Function.update_self]; exact h) _
      · have ht' : c + (L + 1) * δ ≤ t := (le_max_right _ _).trans (le_of_eq h.symm)
        have hle : a' ≤ Function.update a' k t := hla (has.trans hst)
        refine hoff _ _ (hupd hab' (has.trans hst) htb).2
          ((Icc_subset_Icc_left hle).trans (hsub'.trans (fun x hx => hsub hx))) fun x hx => ?_
        have hx' : x ∈ Icc a' b' := Icc_subset_Icc_left hle hx
        have hxk : t ≤ x k := by simpa using hx.1 k
        have := (abs_le.1 (hφx x hx')).2
        intro he
        nlinarith
    rw [hlow, hup, zero_add, add_zero]
    -- through the slab
    set W := 2 * ((L : ℝ) + 1) * δ
    have hδW : δ ≤ W := by
      have hL0 : (0 : ℝ) ≤ L := L.2
      show δ ≤ 2 * ((L : ℝ) + 1) * δ
      nlinarith
    have hmid := norm_boxFlux_le_of_norm_sub_le (a := Function.update a' k s) (b := Function.update b' k t)
      (fun l => by rcases eq_or_ne l k with rfl | hl <;> simp [*, hab' l])
      (hg'.mono (hIcc has htb le_rfl le_rfl)) (ω := η) (W := W)
      (fun l => by
        rcases eq_or_ne l k with rfl | hl
        · simpa using hts
        · simp only [Function.update_of_ne hl]; exact (hw l hl).2.trans hδW)
      (fun y hy z hz => by
        have hy' := hsub' (hIcc has htb le_rfl le_rfl hy)
        have hz' := hsub' (hIcc has htb le_rfl le_rfl hz)
        rw [← dist_eq_norm]
        refine (hu y hy' z hz' (lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun l => ?_) hδρ)).le
        have h1 := hy.1 l; have h2 := hy.2 l; have h3 := hz.1 l; have h4 := hz.2 l
        rw [Real.dist_eq, abs_le]
        rcases eq_or_ne l k with rfl | hl
        · simp only [Function.update_self] at h1 h2 h3 h4
          constructor <;> linarith
        · simp only [Function.update_of_ne hl] at h1 h2 h3 h4
          have := (hw l hl).2
          constructor <;> linarith)
    refine hmid.trans ?_
    have hbase : (δ / 2) ^ n ≤ ∏ l ∈ Finset.univ.erase k, (b' l - a' l) := by
      calc (δ / 2) ^ n = ∏ _l ∈ Finset.univ.erase k, δ / 2 := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
              Fintype.card_fin, Nat.add_sub_cancel]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun l hl =>
            (hw l (Finset.ne_of_mem_erase hl)).1
    have hWC : W ^ n = C * (δ / 2) ^ n := by
      simp only [W, C]; rw [← mul_pow]; congr 1; ring
    rw [hWC]
    have := mul_le_mul_of_nonneg_left hbase (show 0 ≤ Λ * η * C by positivity)
    nlinarith
  have hfin := norm_boxFlux_le_of_columns hg k hδ hcol le_rfl hab le_rfl
    fun l _ => by linarith [hδ₀le l, min_le_left δ₀ (ρ / (4 * ((L : ℝ) + 1)))]
  refine hfin.trans ?_
  calc Λ * η * C * V ≤ (Λ + 1) * η * C * (V + 1) := by gcongr <;> linarith
    _ = ε := by simp only [η]; field_simp

end LipschitzGraph

/-! ## Painlevé's theorem off a `C¹` hypersurface -/

section Hypersurface

open Metric

/-- **A regular level set is locally a Lipschitz graph**: for `F` of class `C¹` on an open `U`, `F q = 0` and
`∂ₖF(q) > 0`, there are an open `W ∋ q` inside `U` and a Lipschitz `ψ` with `F x = 0 ↔ xₖ = ψ(x̂)` on `W`. The
implicit function: near `q`, `∂ₖF ≥ c > 0`, so `F` increases in `xₖ` and changes sign, and its zero `φ(x̂)` is
`(M/c)`-Lipschitz, `M` bounding `‖F'‖`; McShane's extension (`LipschitzOnWith.extend_real`) makes it global. -/
theorem exists_lipschitzWith_graph_of_fderiv_pos {F : EuclideanPoint (n + 1) → ℝ}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) {q : EuclideanPoint (n + 1)}
    (hq : q ∈ U) (hq0 : F q = 0) (k : Fin (n + 1)) (hk : 0 < fderiv ℝ F q (Pi.single k 1)) :
    ∃ W, IsOpen W ∧ q ∈ W ∧ W ⊆ U ∧ ∃ (L : NNReal) (ψ : (Fin n → ℝ) → ℝ), LipschitzWith L ψ ∧
      ∀ x ∈ W, F x = 0 ↔ x k = ψ (x ∘ k.succAbove) := by
  set e : EuclideanPoint (n + 1) := Pi.single k 1
  have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
  set c := fderiv ℝ F q e / 2
  have hc : 0 < c := by positivity
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU q hq
  obtain ⟨R', hR', hR'c⟩ := Metric.continuousAt_iff.1
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hq)) c hc
  set r := min R R' / 2
  have hr : 0 < r := by positivity
  set S := closedBall q r
  have hr2 : 2 * r = min R R' := by simp only [r]; ring
  have hSR : ∀ x ∈ S, dist x q < R ∧ dist x q < R' := fun x hx => by
    have h := mem_closedBall.1 hx
    constructor <;> linarith [min_le_left R R', min_le_right R R']
  have hSU : S ⊆ U := fun x hx => hRU (mem_ball.2 (hSR x hx).1)
  have hdiff : ∀ x ∈ S, HasFDerivAt F (fderiv ℝ F x) x := fun x hx =>
    ((hF.contDiffAt (hU.mem_nhds (hSU hx))).differentiableAt (by norm_num)).hasFDerivAt
  have hnear : ∀ x ∈ S, ‖fderiv ℝ F x - fderiv ℝ F q‖ < c := fun x hx => by
    rw [← dist_eq_norm]; exact hR'c (hSR x hx).2
  have hpart : ∀ x ∈ S, c ≤ fderiv ℝ F x e := fun x hx => by
    have h1 : |fderiv ℝ F x e - fderiv ℝ F q e| ≤ ‖fderiv ℝ F x - fderiv ℝ F q‖ * ‖e‖ := by
      rw [← Real.norm_eq_abs]; exact (fderiv ℝ F x - fderiv ℝ F q).le_opNorm e
    rw [he, mul_one] at h1
    have h2 := (abs_le.1 h1).1
    have h3 := hnear x hx
    have h4 : fderiv ℝ F q e = 2 * c := by simp only [c]; ring
    linarith
  set M := ‖fderiv ℝ F q‖ + c
  have hcM : c ≤ M := le_add_of_nonneg_left (norm_nonneg _)
  have hM : ∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ M := fun x hx =>
    calc ‖fderiv ℝ F x‖ = ‖fderiv ℝ F q + (fderiv ℝ F x - fderiv ℝ F q)‖ := by rw [add_sub_cancel]
      _ ≤ ‖fderiv ℝ F q‖ + ‖fderiv ℝ F x - fderiv ℝ F q‖ := norm_add_le _ _
      _ ≤ M := by linarith [hnear x hx]
  have hlip : ∀ x ∈ S, ∀ y ∈ S, |F y - F x| ≤ M * dist y x := fun x hx y hy => by
    rw [← Real.norm_eq_abs, dist_eq_norm]
    exact (convex_closedBall q r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hdiff z hz).differentiableAt) hM hx hy
  -- the lines `t ↦ (x̂, t)`
  set qh : Fin n → ℝ := q ∘ k.succAbove
  have hPq : k.insertNth (q k) qh = q := Fin.insertNth_self_removeNth k q
  have hPmem : ∀ (xh : Fin n → ℝ) (t : ℝ), dist xh qh ≤ r → |t - q k| ≤ r → k.insertNth t xh ∈ S := by
    intro xh t hxh ht
    refine mem_closedBall.2 ((dist_pi_le_iff hr.le).2 fun j => ?_)
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨l, rfl⟩
    · simpa [Real.dist_eq] using ht
    · rw [Fin.insertNth_apply_succAbove]; exact (dist_le_pi_dist xh qh l).trans hxh
  have hPdist : ∀ (xh yh : Fin n → ℝ) (t : ℝ),
      dist (k.insertNth t xh : EuclideanPoint (n + 1)) (k.insertNth t yh) ≤ dist xh yh := by
    intro xh yh t
    refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨l, rfl⟩
    · simp
    · simpa using dist_le_pi_dist xh yh l
  have hmono : ∀ xh : Fin n → ℝ, dist xh qh ≤ r → ∀ s t, |s - q k| ≤ r → |t - q k| ≤ r → s ≤ t →
      c * (t - s) ≤ F (k.insertNth t xh) - F (k.insertNth s xh) := by
    intro xh hxh s t hs ht hst
    have hline : ∀ τ : ℝ, k.insertNth τ xh = k.insertNth 0 xh + τ • e := fun τ => by
      funext j
      rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨l, rfl⟩
      · simp [e]
      · simp [e, Fin.succAbove_ne k l]
    have hD : ∀ τ ∈ Icc (q k - r) (q k + r), HasDerivAt (fun τ => F (k.insertNth τ xh))
        (fderiv ℝ F (k.insertNth τ xh) e) τ := fun τ hτ => by
      have hmem := hPmem xh τ hxh (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      have hl : HasDerivAt (fun τ => k.insertNth 0 xh + τ • e) e τ := by
        simpa using ((hasDerivAt_id τ).smul_const e).const_add (k.insertNth 0 xh)
      have hl' : HasDerivAt (fun τ => (k.insertNth τ xh : EuclideanPoint (n + 1))) e τ := by
        rwa [show (fun τ => k.insertNth 0 xh + τ • e) = fun τ => (k.insertNth τ xh : EuclideanPoint (n + 1))
          from funext fun τ => (hline τ).symm] at hl
      exact (hdiff _ hmem).comp_hasDerivAt τ hl'
    refine (convex_Icc (q k - r) (q k + r)).mul_sub_le_image_sub_of_le_deriv
      (fun τ hτ => (hD τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hD τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by
        rw [(hD τ (interior_subset hτ)).deriv]
        exact hpart _ (hPmem xh τ hxh (abs_le.2 ⟨by linarith [(interior_subset hτ : τ ∈ Icc _ _).1],
          by linarith [(interior_subset hτ : τ ∈ Icc _ _).2]⟩)))
      s ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
      t ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩ hst
  -- the zeros
  set ρ := c * r / (2 * M + 1)
  have hM0 : 0 ≤ M := hc.le.trans hcM
  have hρ : 0 < ρ := by positivity
  have hρr : ρ ≤ r := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hMρ : M * ρ < c * r := by
    simp only [ρ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hc hr]
  have hex : ∀ xh : Fin n → ℝ, ∃ t, dist xh qh ≤ ρ → |t - q k| ≤ r ∧ F (k.insertNth t xh) = 0 := by
    intro xh
    by_cases hxh : dist xh qh ≤ ρ
    swap
    · exact ⟨0, fun h => absurd h hxh⟩
    have hxr := hxh.trans hρr
    have hqr : dist qh qh ≤ r := by simp [hr.le]
    have hab : |q k + r - q k| ≤ r := by simp [abs_of_pos hr]
    have hab' : |q k - r - q k| ≤ r := by simp [abs_of_pos hr]
    have h0 : |q k - q k| ≤ r := by simp [hr.le]
    have hup := hmono qh hqr (q k) (q k + r) h0 hab (by linarith)
    have hlo := hmono qh hqr (q k - r) (q k) hab' h0 (by linarith)
    rw [hPq, hq0] at hup hlo
    have hd1 := hlip _ (hPmem qh (q k + r) hqr hab) _ (hPmem xh (q k + r) hxr hab)
    have hd2 := hlip _ (hPmem qh (q k - r) hqr hab') _ (hPmem xh (q k - r) hxr hab')
    have hd3 := (hPdist xh qh (q k + r)).trans hxh
    have hd4 := (hPdist xh qh (q k - r)).trans hxh
    have hpos : 0 ≤ F (k.insertNth (q k + r) xh) := by
      have := (abs_le.1 hd1).1
      nlinarith [mul_le_mul_of_nonneg_left hd3 hM0]
    have hneg : F (k.insertNth (q k - r) xh) ≤ 0 := by
      have := (abs_le.1 hd2).2
      nlinarith [mul_le_mul_of_nonneg_left hd4 hM0]
    have hcont : ContinuousOn (fun τ => F (k.insertNth τ xh)) (Icc (q k - r) (q k + r)) := fun τ hτ =>
      ((hdiff _ (hPmem xh τ hxr (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))).continuousAt.comp
        (f := fun τ => (k.insertNth τ xh : EuclideanPoint (n + 1)))
        (continuous_id.finInsertNth k continuous_const).continuousAt).continuousWithinAt
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (by linarith) hcont ⟨hneg, hpos⟩
    exact ⟨t, fun _ => ⟨abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ht0⟩⟩
  choose φ hφ using hex
  have huniq : ∀ xh : Fin n → ℝ, dist xh qh ≤ ρ → ∀ t, |t - q k| ≤ r → (F (k.insertNth t xh) = 0 ↔ t = φ xh) := by
    intro xh hxh t ht
    obtain ⟨hφr, hφ0⟩ := hφ xh hxh
    have hxr := hxh.trans hρr
    refine ⟨fun h0 => ?_, fun h => h ▸ hφ0⟩
    rcases le_total t (φ xh) with h | h
    · have := hmono xh hxr t (φ xh) ht hφr h
      rw [h0, hφ0] at this
      nlinarith
    · have := hmono xh hxr (φ xh) t hφr ht h
      rw [h0, hφ0] at this
      nlinarith
  -- `φ` is Lipschitz on the base
  have hφlip : LipschitzOnWith (Real.toNNReal (M / c)) φ (closedBall qh ρ) := by
    refine LipschitzOnWith.of_dist_le_mul fun xh hxh yh hyh => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have key : ∀ xh yh, xh ∈ closedBall qh ρ → yh ∈ closedBall qh ρ → φ yh ≤ φ xh →
        c * (φ xh - φ yh) ≤ M * dist xh yh := by
      intro xh yh hx hy hle
      obtain ⟨hxr, hx0⟩ := hφ xh (mem_closedBall.1 hx)
      obtain ⟨hyr, hy0⟩ := hφ yh (mem_closedBall.1 hy)
      have hy' := (mem_closedBall.1 hy).trans hρr
      have hx' := (mem_closedBall.1 hx).trans hρr
      have h1 := hmono yh hy' (φ yh) (φ xh) hyr hxr hle
      rw [hy0] at h1
      have h2 := hlip _ (hPmem xh (φ xh) hx' hxr) _ (hPmem yh (φ xh) hy' hxr)
      rw [hx0, sub_zero] at h2
      have h3 := mul_le_mul_of_nonneg_left ((hPdist yh xh (φ xh)).trans (dist_comm yh xh).le) hM0
      linarith [le_abs_self (F (k.insertNth (φ xh) yh))]
    rw [Real.dist_eq, div_mul_eq_mul_div, le_div_iff₀ hc]
    rcases le_total (φ yh) (φ xh) with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith [key xh yh hxh hyh h]
    · rw [abs_of_nonpos (sub_nonpos.2 h), dist_comm]; linarith [key yh xh hyh hxh h]
  obtain ⟨ψ, hψ, hψφ⟩ := hφlip.extend_real
  -- the neighbourhood
  refine ⟨{x | dist (x ∘ k.succAbove) qh < ρ ∧ |x k - q k| < r}, ?_, ⟨by rw [show q ∘ k.succAbove = qh from rfl, dist_self]; exact hρ, by simpa using hr⟩,
    fun x hx => hSU ?_, _, ψ, hψ, fun x hx => ?_⟩
  · exact (isOpen_lt ((continuous_pi fun j => continuous_apply _).dist continuous_const) continuous_const).inter
      (isOpen_lt ((continuous_apply k).sub continuous_const).abs continuous_const)
  · rw [← Fin.insertNth_self_removeNth k x]
    exact hPmem _ _ (hx.1.le.trans hρr) hx.2.le
  · have hx1 : dist (x ∘ k.succAbove) qh ≤ ρ := hx.1.le
    rw [← hψφ (mem_closedBall.2 hx1), ← huniq _ hx1 _ hx.2.le]
    exact Iff.of_eq (congrArg (fun y => F y = 0) (Fin.insertNth_self_removeNth k x).symm)

/-- **Painlevé's theorem off a `C¹` hypersurface** [BDS82, 28.3], `n ≥ 2`: for `F` of class `C¹` on an open `U` with
`F' ≠ 0` on `{F = 0}`, and `f` continuous on `U` and monogenic on `U ∖ {F = 0}`, `f` is monogenic on `U`. Near a
point of `{F = 0}`, some `∂ₖF` is nonzero, and `{F = 0}` is the graph of a Lipschitz function
(`exists_lipschitzWith_graph_of_fderiv_pos`, for `±F`):
`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_lipschitzGraph`. -/
theorem smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_zeroSet (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {F : EuclideanPoint (n + 1) → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hF0 : ∀ x ∈ U, F x = 0 → fderiv ℝ F x ≠ 0) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothMonogenicOnNhd f (U \ {x | F x = 0})) : SmoothMonogenicOnNhd f U := by
  intro q hq
  by_cases hq0 : F q = 0
  swap
  · exact hm q ⟨hq, hq0⟩
  obtain ⟨k, hk⟩ : ∃ k, fderiv ℝ F q (Pi.single k 1) ≠ 0 := by
    by_contra h
    push Not at h
    refine hF0 q hq hq0 (ContinuousLinearMap.coe_injective (LinearMap.pi_ext fun i x => ?_))
    have hx : (Pi.single i x : EuclideanPoint (n + 1)) = x • Pi.single i 1 := by
      funext j; by_cases hj : j = i <;> simp [hj]
    simp [hx, h i]
  -- reduce to `∂ₖF(q) > 0`
  obtain ⟨G, hG, hGq, hGk, hGz⟩ : ∃ G : EuclideanPoint (n + 1) → ℝ, ContDiffOn ℝ 1 G U ∧ G q = 0 ∧
      0 < fderiv ℝ G q (Pi.single k 1) ∧ ∀ x, G x = 0 ↔ F x = 0 := by
    rcases hk.lt_or_gt with hneg | hpos
    · refine ⟨fun x => -F x, hF.neg, by simp [hq0], ?_, fun x => neg_eq_zero⟩
      have h : fderiv ℝ (fun x => -F x) q (Pi.single k 1) = -fderiv ℝ F q (Pi.single k 1) := by
        rw [fderiv_fun_neg]; rfl
      rw [h]; linarith
    · exact ⟨F, hF, hq0, hpos, fun x => Iff.rfl⟩
  obtain ⟨W, hWo, hqW, hWU, L, ψ, hψ, hiff⟩ := exists_lipschitzWith_graph_of_fderiv_pos hU hG hq hGq k hGk
  refine smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_lipschitzGraph hn hWo k hψ (hf.mono hWU)
    (hm.mono fun x hx => ⟨hWU hx.1, fun h => hx.2 ((hiff x hx.1).1 ((hGz x).2 h))⟩) q hqW

end Hypersurface

/-- **Painlevé's theorem off finitely many `C¹` hypersurfaces**, `n ≥ 2`: for `Fᵢ`, `i ∈ s` finite, of class `C¹` on an
open `U` with `Fᵢ' ≠ 0` on `{Fᵢ = 0}`, and `f` continuous on `U` and monogenic off `⋃ᵢ {Fᵢ = 0}`, `f` is monogenic on
`U` — the hypersurfaces removed one at a time (`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_zeroSet`), each on
`U` minus the next, which is open. -/
theorem smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_biUnion_zeroSet (hn : 2 ≤ n + 1) {ι : Type*}
    (s : Finset ι) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {F : ι → EuclideanPoint (n + 1) → ℝ}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hF : ∀ i ∈ s, ContDiffOn ℝ 1 (F i) U)
    (hF0 : ∀ i ∈ s, ∀ x ∈ U, F i x = 0 → fderiv ℝ (F i) x ≠ 0) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothMonogenicOnNhd f (U \ ⋃ i ∈ s, {x | F i x = 0})) : SmoothMonogenicOnNhd f U := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => simpa using hm
  | insert j s hj ih =>
    have hFj := hF j (Finset.mem_insert_self j s)
    have hV : IsOpen (U \ {x | F j x = 0}) := by
      have h := hFj.continuousOn.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0 : ℝ)))
      convert h using 1
      ext x; simp [and_comm]
    have hmV : SmoothMonogenicOnNhd f (U \ {x | F j x = 0}) :=
      ih hV (fun i hi => (hF i (Finset.mem_insert_of_mem hi)).mono sdiff_subset)
        (fun i hi x hx => hF0 i (Finset.mem_insert_of_mem hi) x hx.1) (hf.mono sdiff_subset)
        (by rwa [Finset.set_biUnion_insert, ← sdiff_sdiff] at hm)
    exact smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_zeroSet hn hU hFj
      (hF0 j (Finset.mem_insert_self j s)) hf hmV

/-! ## Right monogenic functions -/

section Right

/-- `f` continuous on `U` has its reverse continuous on `U`. -/
theorem continuousOn_cliffordCoordinates_smoothReverse {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hf : ContinuousOn (cliffordCoordinates f) U) :
    ContinuousOn (cliffordCoordinates (smoothReverse f)) U := by
  rw [cliffordCoordinates_smoothReverse]
  exact (reverseCoordEquiv (n + 1)).continuous.comp_continuousOn hf

/-- **Painlevé's theorem across any hyperplane, right-handed**, `n ≥ 2`: by reversion
(`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_affineHyperplane`). -/
theorem smoothRightMonogenicOnNhd_of_smoothRightMonogenicOnNhd_diff_affineHyperplane (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {ν : EuclideanPoint (n + 1)} (hν : ∑ k, ν k ^ 2 = 1) (d : ℝ)
    (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothRightMonogenicOnNhd f (U \ {x | ∑ k, ν k * x k = d})) : SmoothRightMonogenicOnNhd f U := by
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse] at hm ⊢
  exact smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_affineHyperplane hn hU hν d
    (continuousOn_cliffordCoordinates_smoothReverse hf) hm

/-- **Painlevé's theorem across a sphere, right-handed**, `n ≥ 2`: by reversion
(`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_sphere`). -/
theorem smoothRightMonogenicOnNhd_of_smoothRightMonogenicOnNhd_diff_sphere (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {c : EuclideanPoint (n + 1)} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothRightMonogenicOnNhd f (U \ {x | euclideanNormSq (x - c) = r ^ 2})) :
    SmoothRightMonogenicOnNhd f U := by
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse] at hm ⊢
  exact smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_sphere hn hU hr
    (continuousOn_cliffordCoordinates_smoothReverse hf) hm

/-- **Painlevé's theorem off a Lipschitz graph, right-handed**, `n ≥ 2`: by reversion
(`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_lipschitzGraph`). -/
theorem smoothRightMonogenicOnNhd_of_smoothRightMonogenicOnNhd_diff_lipschitzGraph (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ} {L : NNReal} (hφ : LipschitzWith L φ)
    (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothRightMonogenicOnNhd f (U \ {x | x k = φ (x ∘ k.succAbove)})) :
    SmoothRightMonogenicOnNhd f U := by
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse] at hm ⊢
  exact smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_lipschitzGraph hn hU k hφ
    (continuousOn_cliffordCoordinates_smoothReverse hf) hm

/-- **Painlevé's theorem off a `C¹` hypersurface, right-handed**, `n ≥ 2`: by reversion
(`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_zeroSet`). -/
theorem smoothRightMonogenicOnNhd_of_smoothRightMonogenicOnNhd_diff_zeroSet (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {F : EuclideanPoint (n + 1) → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hF0 : ∀ x ∈ U, F x = 0 → fderiv ℝ F x ≠ 0) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothRightMonogenicOnNhd f (U \ {x | F x = 0})) : SmoothRightMonogenicOnNhd f U := by
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse] at hm ⊢
  exact smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_zeroSet hn hU hF hF0
    (continuousOn_cliffordCoordinates_smoothReverse hf) hm

/-- **Painlevé's theorem off finitely many `C¹` hypersurfaces, right-handed**, `n ≥ 2`: by reversion
(`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_biUnion_zeroSet`). -/
theorem smoothRightMonogenicOnNhd_of_smoothRightMonogenicOnNhd_diff_biUnion_zeroSet (hn : 2 ≤ n + 1) {ι : Type*}
    (s : Finset ι) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {F : ι → EuclideanPoint (n + 1) → ℝ}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hF : ∀ i ∈ s, ContDiffOn ℝ 1 (F i) U)
    (hF0 : ∀ i ∈ s, ∀ x ∈ U, F i x = 0 → fderiv ℝ (F i) x ≠ 0) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothRightMonogenicOnNhd f (U \ ⋃ i ∈ s, {x | F i x = 0})) : SmoothRightMonogenicOnNhd f U := by
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse] at hm ⊢
  exact smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_biUnion_zeroSet hn s hU hF hF0
    (continuousOn_cliffordCoordinates_smoothReverse hf) hm

end Right

end CliffordAnalysis
