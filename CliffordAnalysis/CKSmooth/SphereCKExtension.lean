/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.SphereGluing
public import CliffordAnalysis.CKSmooth.AnalyticCKExtension
public import CliffordAnalysis.CKSmooth.Identification

/-!
# The Cauchy–Kowalewski extension of an analytic function on the unit sphere

The existence half of the source's Cauchy–Kowalewski theorem for analytic functions on the unit
sphere [BDS82, 28.4, p. 215; 28.5, p. 216]: an analytic function `f` on `S^n ⊆ ℝ^{n+1}` is the
trace of a function monogenic in an annulus `1 − ε < |x| < 1 + ε`; `n ≥ 1`. The uniqueness half
is `Harmonic/SphereUniqueness.lean`.

* `smoothSphereReflection_smoothSphereReflection` — the Kelvin reflection in a sphere squares to
  `−1`: `R_S (R_S f)(x) = −f(x)` for `x ≠ u`, from `I*² = −1`, `J(R² J z) = R^{−2} z` and the
  homogeneity of the Cauchy kernel.
* `sphereReflectionPoint_zero` — the reflection `x ↦ s e₀ + 2 (x − s e₀)/|x − s e₀|²` in the sphere
  of radius `√2` about a pole `s e₀`, `s = ±1`, is the stereographic projection: it maps
  `S ∖ {s e₀}` into the hyperplane `x₀ = 0`.
* `exists_smoothMonogenicOnNhd_sphere_chart` — **one chart**: if the Kelvin reflection of `f`
  about the pole is, on `x₀ = 0`, `ψ(h₁) + ψ(h₂) e₀` with `h₁`, `h₂` real-analytic on `ℝⁿ`, then
  `−R_S G`, `G` the Cauchy–Kowalewski extension of that datum
  (`exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt`, carried to `ℝ^{n+1}` by the
  `e₀` identification `smoothMonogenicOnNhd_ckIdentification_add_iff`), is monogenic on an open
  `W ⊇ S ∖ {s e₀}` and is `f` on `W ∩ S`, since `R_S` preserves monogenicity and squares to `−1`.
* `IsStereographicAnalytic` — `f` is analytic on `S` read in the two stereographic charts with
  the Kelvin weight, as in the previous item, for both poles `±e₀`.
* `exists_smoothMonogenicOnNhd_annulus_of_isStereographicAnalytic` — **the Cauchy–Kowalewski
  extension** [BDS82, 28.4, p. 215]: such an `f` is, on `S`, a function monogenic on
  `1 − ε < |x| < 1 + ε` for some `0 < ε < 1`; the two charts cover `S` and their extensions glue
  (`exists_smoothMonogenicOnNhd_annulus_of_local`).

## Deviations from the source

The source proves 28.4 by the Cauchy–Kowalewski theorem for the Laplacian (with Cauchy data
`f` and `−(1/r) ∂_ω f` on the sphere, its reference [21]) and Lemma 28.2; the library lacks that
theorem, and here the route is the Cauchy–Kowalewski extension from the hyperplane `x₀ = 0`
[BDS82, 14.4], transported to the sphere by the Kelvin reflection in a sphere about a pole
[DSS92, II.1.9.2, p. 201], in two charts, glued by uniqueness.

The source's class `a(S^m; A)`, functions locally analytic on `S^m`, is read here as
`IsStereographicAnalytic`: real-analyticity, in the sense of convergent multiple power series
(`HasMultiPowerSeriesAt`), of the Kelvin-weighted pullbacks `y ↦ 2^{n/2} (y − s e₀)/|y − s e₀|^{n+1}
f(σ_s(y))` along the inverse stereographic projections `σ_s`, `s = ±1`, split into their `Cl_{0,n}`
components by `ψ`. The weight is real-analytic and invertible and `σ_s` is a real-analytic
diffeomorphism of `ℝⁿ` onto `S ∖ {s e₀}`, so this is equivalent to local analyticity on `S`; its
equivalence with analyticity at the points of `S` is
`AnalyticFunctional/SphereAnalyticRestriction.lean`, and with being a trace of a function monogenic
in an annulus `AnalyticFunctional/SphereAnalyticTrace.lean`. The values of `f` off `S` play no role.
The extension is on an annulus `1 − ε < |x| < 1 + ε`, not on the source's `B(0, R₁) ∖ B̄(0, R₂)`
with independent radii; the two are the same up to shrinking.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The reflection in a sphere squares to `−1`** ([DSS92, II.1.9.2, p. 201], from `I*² = −1`):
`R_S (R_S f)(x) = −f(x)` for `x ≠ u`, `R > 0`. -/
theorem smoothSphereReflection_smoothSphereReflection
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {u x : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R) (hx : x ≠ u) :
    smoothSphereReflection u R (smoothSphereReflection u R f) x = -f x := by
  have hz : x - u ≠ 0 := sub_ne_zero.2 hx
  have hR2 : R ^ 2 ≠ 0 := by positivity
  have hpt : u + R ^ 2 • inversionMap (u + R ^ 2 • inversionMap (x - u) - u) = x := by
    rw [add_sub_cancel_left, inversionMap_smul hR2, inversionMap_inversionMap hz, smul_smul,
      mul_inv_cancel₀ hR2, one_smul, add_sub_cancel]
  have hK : cauchyKernel (n + 1) (u + R ^ 2 • inversionMap (x - u) - u) =
      (R ^ 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) • cauchyKernel (n + 1) (inversionMap (x - u)) := by
    rw [add_sub_cancel_left, cauchyKernel_smul (by positivity)]
  have hc : R ^ (n + 1 - 1) * R ^ (n + 1 - 1) * (R ^ 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) = 1 := by
    rw [show (1 - ((n + 1 : ℕ) : ℝ)) = -(n : ℝ) by push_cast; ring, Real.rpow_neg (by positivity),
      Real.rpow_natCast, Nat.add_sub_cancel, ← pow_mul, ← pow_add, ← two_mul]
    exact mul_inv_cancel₀ (by positivity)
  simp only [smoothSphereReflection]
  rw [hpt, hK]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc,
    cauchyKernel_mul_cauchyKernel_inversionMap hz]
  rw [hc, one_smul, neg_one_mul]

/-- Two functions with the same values at the reflected point have the same reflection. -/
theorem smoothSphereReflection_congr_point
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {u x : EuclideanPoint (n + 1)} {R : ℝ}
    (h : f (u + R ^ 2 • inversionMap (x - u)) = g (u + R ^ 2 • inversionMap (x - u))) :
    smoothSphereReflection u R f x = smoothSphereReflection u R g x := by
  simp only [smoothSphereReflection, h]

/-- `|ω − s e₀|² = |ω|² − 2 s ω₀ + s²`. -/
theorem euclideanNormSq_sub_single (ω : EuclideanPoint (n + 1)) (s : ℝ) :
    euclideanNormSq (ω - Pi.single 0 s) = euclideanNormSq ω - 2 * s * ω 0 + s ^ 2 := by
  simp only [euclideanNormSq, Fin.sum_univ_succ, Pi.sub_apply,
    Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte, sub_zero]
  ring

/-- **The stereographic projection from the pole `s e₀`**, `s² = 1`: the reflection
`x ↦ s e₀ + 2 (x − s e₀)/|x − s e₀|²` in the sphere of radius `√2` about the pole maps the unit
sphere minus the pole into the hyperplane `x₀ = 0`. -/
theorem sphereReflectionPoint_zero {s : ℝ} (hs : s ^ 2 = 1) {ω : EuclideanPoint (n + 1)}
    (hω : euclideanNormSq ω = 1) (hωs : ω ≠ Pi.single 0 s) :
    (Pi.single 0 s + Real.sqrt 2 ^ 2 • inversionMap (ω - Pi.single 0 s) :
      EuclideanPoint (n + 1)) 0 = 0 := by
  have hne : euclideanNormSq (ω - Pi.single 0 s) ≠ 0 :=
    euclideanNormSq_ne_zero (sub_ne_zero.2 hωs)
  have hN := euclideanNormSq_sub_single ω s
  rw [hω, hs] at hN
  rw [hN] at hne
  simp only [Pi.add_apply, Pi.smul_apply, inversionMap, hN, Pi.sub_apply, Pi.single_eq_same,
    smul_eq_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show ω 0 - s = -(s / 2) * (1 - 2 * s * ω 0 + 1) by linear_combination (-ω 0) * hs,
    mul_assoc, mul_inv_cancel₀ hne]
  ring

/-- **The Cauchy–Kowalewski extension in one stereographic chart** [BDS82, 28.4, p. 216],
`n ≥ 1`: if the Kelvin reflection of `f` in the sphere of radius `√2` about the pole `s e₀`,
`s² = 1`, is `ψ(h₁) + ψ(h₂) e₀` on the hyperplane `x₀ = 0` with `h₁`, `h₂` real-analytic on `ℝⁿ`,
then a function monogenic on an open `W ⊇ S ∖ {s e₀}` equals `f` on `W ∩ S`: the reflection of the
Cauchy–Kowalewski extension of the datum, with the sign that undoes the square `−1` of the
reflection. -/
theorem exists_smoothMonogenicOnNhd_sphere_chart (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {s : ℝ} (hs : s ^ 2 = 1)
    {h₁ h₂ : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hh₁ : ∀ y, HasMultiPowerSeriesAt h₁ y) (hh₂ : ∀ y, HasMultiPowerSeriesAt h₂ y)
    (hf : ∀ y, smoothSphereReflection (Pi.single 0 s) (Real.sqrt 2) f ((ckPointEquiv n).symm (0, y)) =
      ckIdentification n (h₁ y) + ckIdentification n (h₂ y) * ckE0 n) :
    ∃ W : Set (EuclideanPoint (n + 1)), IsOpen W ∧
      (∀ ω, euclideanNormSq ω = 1 → ω ≠ Pi.single 0 s → ω ∈ W) ∧
      ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd g W ∧ ∀ x ∈ W, euclideanNormSq x = 1 → g x = f x := by
  obtain ⟨U₁, hU₁, hU₁0, F₁, hF₁, hF₁0⟩ :=
    exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt hn (Ω := univ) fun y _ => hh₁ y
  obtain ⟨U₂, hU₂, hU₂0, F₂, hF₂, hF₂0⟩ :=
    exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt hn (Ω := univ) fun y _ => hh₂ y
  obtain ⟨G, hG⟩ : ∃ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      G = fun z => ckIdentification n (F₁ (ckPointEquiv n z)) +
        ckIdentification n (F₂ (ckPointEquiv n z)) * ckE0 n := ⟨_, rfl⟩
  have hV : IsOpen (ckPointEquiv n ⁻¹' (U₁ ∩ U₂)) :=
    (hU₁.inter hU₂).preimage (ckPointEquiv n).continuous
  have hGm : SmoothMonogenicOnNhd G (ckPointEquiv n ⁻¹' (U₁ ∩ U₂)) := by
    rw [hG]
    exact smoothMonogenicOnNhd_ckIdentification_add_iff.2
      ⟨hF₁.mono inter_subset_left, hF₂.mono inter_subset_right⟩
  -- on the hyperplane the extension is the datum
  have hG0 : ∀ z : EuclideanPoint (n + 1), z 0 = 0 → z ∈ ckPointEquiv n ⁻¹' (U₁ ∩ U₂) ∧
      G z = smoothSphereReflection (Pi.single 0 s) (Real.sqrt 2) f z := by
    intro z hz
    have hsplit : ckPointEquiv n z = ((0 : ℝ), Fin.tail z) := by rw [ckPointEquiv_apply, hz]
    have hz' : (ckPointEquiv n).symm ((0 : ℝ), Fin.tail z) = z := by
      rw [← hsplit, ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨show ckPointEquiv n z ∈ U₁ ∩ U₂ from hsplit ▸ ⟨hU₁0 _ (mem_univ _), hU₂0 _ (mem_univ _)⟩,
      ?_⟩
    rw [hG]
    simp only
    rw [hsplit, hF₁0 _ (mem_univ _), hF₂0 _ (mem_univ _), ← hf, hz']
  have hσc : ContinuousOn (fun x : EuclideanPoint (n + 1) =>
      Pi.single 0 s + Real.sqrt 2 ^ 2 • inversionMap (x - Pi.single 0 s)) {Pi.single 0 s}ᶜ := by
    intro x hx
    have h2 : ContinuousAt (inversionMap (n := n + 1)) (x - Pi.single 0 s) :=
      (contDiffAt_inversionMap (sub_ne_zero.2 (mem_compl_singleton_iff.1 hx))).continuousAt
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  refine ⟨_, hσc.isOpen_inter_preimage isOpen_compl_singleton hV,
    fun ω hω hωp => ⟨hωp, (hG0 _ (sphereReflectionPoint_zero hs hω hωp)).1⟩,
    fun x => (-1 : ℝ) • smoothSphereReflection (Pi.single 0 s) (Real.sqrt 2) G x,
    fun x hx => (hGm.smoothSphereReflection x hx).real_smul (-1), fun x hx hxS => ?_⟩
  have hx1 : x ≠ Pi.single 0 s := hx.1
  simp only
  rw [smoothSphereReflection_congr_point (hG0 _ (sphereReflectionPoint_zero hs hxS hx1)).2,
    smoothSphereReflection_smoothSphereReflection (Real.sqrt_pos.2 two_pos) hx1, neg_one_smul,
    neg_neg]

/-- **Analytic on the unit sphere, read in the two stereographic charts** (for [BDS82, 28.4,
p. 215]): for each pole `s e₀`, `s = ±1`, the Kelvin reflection of `f` in the sphere of radius
`√2` about the pole, `2^{n/2} (x − s e₀)/|x − s e₀|^{n+1} f(s e₀ + 2 (x − s e₀)/|x − s e₀|²)`, read
on the hyperplane `x₀ = 0` (the stereographic image of `S ∖ {s e₀}`), is `ψ(h₁) + ψ(h₂) e₀` with
`h₁`, `h₂ : ℝⁿ → Cl_{0,n}` given near every point by convergent multiple power series
(`HasMultiPowerSeriesAt`). -/
def IsStereographicAnalytic (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    Prop :=
  ∀ s : ℝ, s ^ 2 = 1 → ∃ h₁ h₂ : EuclideanPoint n → EuclideanCliffordAlgebra n,
    (∀ y, HasMultiPowerSeriesAt h₁ y) ∧ (∀ y, HasMultiPowerSeriesAt h₂ y) ∧
      ∀ y, smoothSphereReflection (Pi.single 0 s) (Real.sqrt 2) f ((ckPointEquiv n).symm (0, y)) =
        ckIdentification n (h₁ y) + ckIdentification n (h₂ y) * ckE0 n

/-- **The Cauchy–Kowalewski extension of an analytic function on the unit sphere** [BDS82, 28.4,
p. 215; 28.5, p. 216], existence, `n ≥ 1`: a function analytic on `S^n` in the two stereographic
charts is the trace of a function monogenic in an annulus `1 − ε < |x| < 1 + ε`, `0 < ε < 1`.
It is unique on the common annulus by `eqOn_of_sphere_annulus`. -/
theorem exists_smoothMonogenicOnNhd_annulus_of_isStereographicAnalytic (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsStereographicAnalytic f) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd F (euclideanAnnulus 0 (1 - ε) (1 + ε)) ∧
        ∀ x, euclideanNormSq x = 1 → F x = f x := by
  have hchart : ∀ s : ℝ, s ^ 2 = 1 → ∃ W : Set (EuclideanPoint (n + 1)), IsOpen W ∧
      (∀ ω, euclideanNormSq ω = 1 → ω ≠ Pi.single 0 s → ω ∈ W) ∧
      ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd g W ∧ ∀ x ∈ W, euclideanNormSq x = 1 → g x = f x := fun s hs => by
    obtain ⟨h₁, h₂, hh₁, hh₂, hfh⟩ := hf s hs
    exact exists_smoothMonogenicOnNhd_sphere_chart hn hs hh₁ hh₂ hfh
  refine exists_smoothMonogenicOnNhd_annulus_of_local (by omega) fun ω hω => ?_
  by_cases hω1 : ω = Pi.single 0 1
  · obtain ⟨W, hW, hWS, g, hg, hgf⟩ := hchart (-1) (by norm_num)
    refine ⟨W, hW, hWS ω hω fun h => ?_, g, hg, hgf⟩
    have := congrFun (hω1.symm.trans h) 0
    simp only [Pi.single_eq_same] at this
    norm_num at this
  · obtain ⟨W, hW, hWS, g, hg, hgf⟩ := hchart 1 (by norm_num)
    exact ⟨W, hW, hWS ω hω hω1, g, hg, hgf⟩

end CliffordAnalysis
