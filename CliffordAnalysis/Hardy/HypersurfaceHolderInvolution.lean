/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceRotated
public import CliffordAnalysis.Hardy.HypersurfacePrivalov

/-!
# The Hilbert transform of Hölder densities is an involution

For a smooth domain `Ω⁺` of `ℝ^{n+1}`, `n + 1 ≥ 2`, with boundary `∂Ω`, and densities `u` that are
`ν`-Hölder on `∂Ω` (in coordinates):

* **boundary values from unrestricted limits**: a function continuous and bounded in `Ω^±` with
  limits `f(ξ)` at every `ξ ∈ ∂Ω` from `Ω^±`, `f` continuous on `∂Ω`, has the normal boundary
  value `[f] ∈ L²(∂Ω)` (`hasInnerBoundaryValue_of_tendsto`, `hasOuterBoundaryValue_of_tendsto`);
* **the Plemelj–Sokhotzki formulae in `L²(∂Ω)`**: for `0 < ν ≤ 1` the Cauchy integral `C[u]` has
  the normal boundary values `[±½ u + ½ H[u]]`
  (`hasInnerBoundaryValue_hypersurfaceCauchy_of_holderOnWith`,
  `hasOuterBoundaryValue_hypersurfaceCauchy_of_holderOnWith`), so the `L²` Hilbert transform is
  the principal value on Hölder densities: `H[[u]] = [H[u]]`
  (`hypersurfaceHilbertL2_boundaryL2_of_holderOnWith`);
* **`H² = 1` pointwise**: for `0 < ν < 1`, `H[H[u]] = u` on `∂Ω`
  (`hypersurfaceHilbert_hypersurfaceHilbert_of_holderOnWith`), from Privalov's theorem, `H² = 1`
  on `L²(∂Ω)` and lower Ahlfors regularity of the surface measure (continuous functions with the
  same class in `L²(∂Ω)` agree on `∂Ω`, `eqOn_boundary_of_boundaryL2_eq`);
* **removability**: a function monogenic in `Ω⁺` and in `Ω⁻`, vanishing at infinity, with the same
  interior and exterior normal boundary values, vanishes off `∂Ω`
  (`eq_zero_of_hasInnerBoundaryValue_of_hasOuterBoundaryValue`);
* **the rotated versions** for `s ∈ Spin(n + 1)`: `H_s[H_s[u]] = u` on `∂Ω`
  (`rotHilbert_rotHilbert_of_holderOnWith`), the boundary values `[±½ u + ½ H_s[u]]` of `C_s[u]`
  (`hasInnerBoundaryValue_rotCauchy_of_holderOnWith`,
  `hasOuterBoundaryValue_rotCauchy_of_holderOnWith`) and removability for `∂_s`
  (`eq_zero_of_hasInnerBoundaryValue_of_hasOuterBoundaryValue_rot`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped NNReal

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ} {D : SmoothDomain (n + 1)}

local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔠" => cliffordCoordinatesEuclideanEquiv (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1))

/-! ## Boundary values from unrestricted limits -/

section Limits

/-- `‖κ a‖ ≤ ‖𝔠‖ ‖𝔈 a‖`. -/
private theorem norm_κ_le (a : 𝔸) :
    ‖κ a‖ ≤ ‖(𝔠).toContinuousLinearMap‖ * ‖𝔈 a‖ :=
  (𝔠).toContinuousLinearMap.le_opNorm _

/-- Bounds in `𝔈` on `∂Ω` and on a set give bounds in `κ`. -/
private theorem exists_bound_κ {f : 𝔼 → 𝔸} (hf : ContinuousOn (fun ζ => 𝔈 (f ζ)) D.boundary)
    {M : ℝ} : ∃ B : ℝ, (∀ a : 𝔸, ‖𝔈 a‖ ≤ M → ‖κ a‖ ≤ B) ∧ ∀ ζ ∈ D.boundary, ‖κ (f ζ)‖ ≤ B := by
  obtain ⟨M₀, hM₀⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hf
  refine ⟨‖(𝔠).toContinuousLinearMap‖ * max M M₀, fun a ha => ?_, fun ζ hζ => ?_⟩
  · exact (norm_κ_le a).trans
      (mul_le_mul_of_nonneg_left (ha.trans (le_max_left _ _)) (norm_nonneg _))
  · exact (norm_κ_le _).trans
      (mul_le_mul_of_nonneg_left ((hM₀ ζ hζ).trans (le_max_right _ _)) (norm_nonneg _))

/-- **Interior boundary values from unrestricted limits**: if `F` is continuous and bounded in
`Ω⁺` and `F(x) → f(ξ)` as `x → ξ` in `Ω⁺` for every `ξ ∈ ∂Ω`, with `f` continuous on `∂Ω`, then
`F` has the interior normal boundary value `[f]` (all in coordinates). -/
theorem hasInnerBoundaryValue_of_tendsto {F : EuclideanPoint (n + 1) → 𝔸} {f : 𝔼 → 𝔸} {M : ℝ}
    (hF : ContinuousOn (cliffordCoordinates F) (domainInner D))
    (hFM : ∀ x ∈ domainInner D, ‖𝔈 (F x)‖ ≤ M)
    (hf : ContinuousOn (fun ζ => 𝔈 (f ζ)) D.boundary)
    (hlim : ∀ ξ ∈ D.boundary,
      Tendsto (cliffordCoordinates F) (𝓝[domainInner D] (𝔢 ξ)) (𝓝 (𝔈 (f ξ)))) :
    HasInnerBoundaryValue D F (boundaryL2 D f) := by
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  obtain ⟨B, hB, hBf⟩ := exists_bound_κ (M := M) hf
  refine tendsto_boundaryL2_of_tendsto (M := B) (eventually_memLp_innerTrace hF)
    (memLp_of_continuousOn hf) ?_ hBf fun ζ hζ => ?_
  · filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht ζ hζ
    exact hB _ (hFM _ (hoff ζ hζ t ht.1 ht.2).1)
  · have hw : Tendsto (fun t : ℝ => 𝔢 (ζ - t • D.normal ζ)) (𝓝[>] 0)
        (𝓝[domainInner D] (𝔢 ζ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · refine (((𝔢).continuous.tendsto ζ).comp (tendsto_offset (D := D) (-1))).congr
          fun t => ?_
        simp only [Function.comp_apply, neg_one_mul, neg_smul, sub_eq_add_neg]
      · filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
        exact (hoff ζ hζ t ht.1 ht.2).1
    exact ((𝔠).continuous.tendsto _).comp ((hlim ζ hζ).comp hw)

/-- **Exterior boundary values from unrestricted limits**: if `F` is continuous and bounded in
`Ω⁻` and `F(x) → f(ξ)` as `x → ξ` in `Ω⁻` for every `ξ ∈ ∂Ω`, with `f` continuous on `∂Ω`, then
`F` has the exterior normal boundary value `[f]` (all in coordinates). -/
theorem hasOuterBoundaryValue_of_tendsto {F : EuclideanPoint (n + 1) → 𝔸} {f : 𝔼 → 𝔸} {M : ℝ}
    (hF : ContinuousOn (cliffordCoordinates F) (domainOuter D))
    (hFM : ∀ x ∈ domainOuter D, ‖𝔈 (F x)‖ ≤ M)
    (hf : ContinuousOn (fun ζ => 𝔈 (f ζ)) D.boundary)
    (hlim : ∀ ξ ∈ D.boundary,
      Tendsto (cliffordCoordinates F) (𝓝[domainOuter D] (𝔢 ξ)) (𝓝 (𝔈 (f ξ)))) :
    HasOuterBoundaryValue D F (boundaryL2 D f) := by
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  obtain ⟨B, hB, hBf⟩ := exists_bound_κ (M := M) hf
  refine tendsto_boundaryL2_of_tendsto (M := B) (eventually_memLp_outerTrace hF)
    (memLp_of_continuousOn hf) ?_ hBf fun ζ hζ => ?_
  · filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht ζ hζ
    exact hB _ (hFM _ (hoff ζ hζ t ht.1 ht.2).2)
  · have hw : Tendsto (fun t : ℝ => 𝔢 (ζ + t • D.normal ζ)) (𝓝[>] 0)
        (𝓝[domainOuter D] (𝔢 ζ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · refine (((𝔢).continuous.tendsto ζ).comp (tendsto_offset (D := D) 1)).congr
          fun t => ?_
        simp only [Function.comp_apply, one_mul]
      · filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
        exact (hoff ζ hζ t ht.1 ht.2).2
    exact ((𝔠).continuous.tendsto _).comp ((hlim ζ hζ).comp hw)

end Limits

/-! ## The Plemelj–Sokhotzki formulae in `L²(∂Ω)` -/

section Plemelj

variable {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L ν : ℝ≥0}

/-- `±½ u + ½ H[u]` is continuous on `∂Ω` for a `ν`-Hölder `u`. -/
private theorem continuousOn_coord_half (hn : 2 ≤ n + 1) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) (c : ℝ) :
    ContinuousOn (fun ξ => 𝔈 (c • u ξ + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ)) D.boundary := by
  have hcu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary := hu.continuousOn hν
  have hcH := continuousOn_coord_hypersurfaceHilbert_of_holderOnWith D hn hν hν1 hu
  refine ((hcu.const_smul c).add (hcH.const_smul (2 : ℝ)⁻¹)).congr fun ξ _ => ?_
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply]

/-- **The interior Plemelj–Sokhotzki formula in `L²(∂Ω)`**: for `u` `ν`-Hölder on `∂Ω`,
`0 < ν ≤ 1`, the Cauchy integral `C[u]` has the interior normal boundary value `[½ u + ½ H[u]]`. -/
theorem hasInnerBoundaryValue_hypersurfaceCauchy_of_holderOnWith (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    HasInnerBoundaryValue D (hypersurfaceCauchy D u)
      (boundaryL2 D fun ξ => (2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ) := by
  obtain ⟨C, -, hC⟩ := exists_norm_coord_hypersurfaceCauchy_le_of_holderOnWith D hn hν hν1
  obtain ⟨M, hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn (hu.continuousOn hν)
  exact hasInnerBoundaryValue_of_tendsto (M := C * (M + L))
    ((continuousOn_coord_hypersurfaceCauchy_of_holderOnWith D hn hν hu).mono
      fun x hx => notMem_domainBoundary_of_mem_domainInner D hx)
    (fun x hx => hC u L M hu hM x (notMem_domainBoundary_of_mem_domainInner D hx))
    (continuousOn_coord_half hn hν hν1 hu _)
    (fun ξ hξ => tendsto_hypersurfaceCauchy_domainInner_of_holderOnWith D hn hν hν1 hu hξ)

/-- **The exterior Plemelj–Sokhotzki formula in `L²(∂Ω)`**: for `u` `ν`-Hölder on `∂Ω`,
`0 < ν ≤ 1`, the Cauchy integral `C[u]` has the exterior normal boundary value
`[−½ u + ½ H[u]]`. -/
theorem hasOuterBoundaryValue_hypersurfaceCauchy_of_holderOnWith (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    HasOuterBoundaryValue D (hypersurfaceCauchy D u)
      (boundaryL2 D fun ξ => -((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ) := by
  obtain ⟨C, -, hC⟩ := exists_norm_coord_hypersurfaceCauchy_le_of_holderOnWith D hn hν hν1
  obtain ⟨M, hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn (hu.continuousOn hν)
  have hc := continuousOn_coord_half hn hν hν1 hu (-(2 : ℝ)⁻¹)
  simp only [neg_smul] at hc
  exact hasOuterBoundaryValue_of_tendsto (M := C * (M + L))
    ((continuousOn_coord_hypersurfaceCauchy_of_holderOnWith D hn hν hu).mono
      fun x hx => notMem_domainBoundary_of_mem_domainOuter D hx)
    (fun x hx => hC u L M hu hM x (notMem_domainBoundary_of_mem_domainOuter D hx)) hc
    (fun ξ hξ => tendsto_hypersurfaceCauchy_domainOuter_of_holderOnWith D hn hν hν1 hu hξ)

/-- **The `L²` Hilbert transform is the principal value on Hölder densities**: for `u` `ν`-Hölder
on `∂Ω`, `0 < ν ≤ 1`, `H[[u]] = [H[u]]` in `L²(∂Ω)`. -/
theorem hypersurfaceHilbertL2_boundaryL2_of_holderOnWith (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    hypersurfaceHilbertL2 D hn (boundaryL2 D u) = boundaryL2 D (hypersurfaceHilbert D u) := by
  have hcu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary := hu.continuousOn hν
  have hcH := continuousOn_coord_hypersurfaceHilbert_of_holderOnWith D hn hν hν1 hu
  have hmu := memLp_of_continuousOn (D := D) hcu
  have hmH := memLp_of_continuousOn (D := D) hcH
  have hmu' := memLp_of_continuousOn (D := D) (u := fun ξ => (2 : ℝ)⁻¹ • u ξ)
    ((hcu.const_smul (2 : ℝ)⁻¹).congr fun ξ _ => by simp only [map_smul, Pi.smul_apply])
  have hmH' := memLp_of_continuousOn (D := D)
    (u := fun ξ => (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ)
    ((hcH.const_smul (2 : ℝ)⁻¹).congr fun ξ _ => by simp only [map_smul, Pi.smul_apply])
  have h2 := hasInnerBoundaryValue_hypersurfaceCauchyL2 hn (boundaryL2 D u)
  rw [show hypersurfaceCauchyL2 D (boundaryL2 D u) = hypersurfaceCauchy D u from
    funext (hypersurfaceCauchyL2_boundaryL2 hmu)] at h2
  have h := (hasInnerBoundaryValue_hypersurfaceCauchy_of_holderOnWith hn hν hν1 hu).unique h2
  rw [boundaryL2_add hmu' hmH', boundaryL2_smul _ hmu, boundaryL2_smul _ hmH,
    HilbertInvolutionData.cauchyPlus_apply] at h
  change _ = _ • (_ + hypersurfaceHilbertL2 D hn (boundaryL2 D u)) at h
  linear_combination (norm := module) (-2 : ℝ) • h

end Plemelj

/-! ## `H² = 1` on Hölder densities -/

section Involution

/-- **Continuous functions with the same class in `L²(∂Ω)` agree on `∂Ω`**: the surface measure
charges every relative ball of `∂Ω` (lower Ahlfors regularity). -/
theorem eqOn_boundary_of_boundaryL2_eq {f g : 𝔼 → 𝔸}
    (hf : ContinuousOn (fun ζ => 𝔈 (f ζ)) D.boundary)
    (hg : ContinuousOn (fun ζ => 𝔈 (g ζ)) D.boundary) (hfg : boundaryL2 D f = boundaryL2 D g) :
    ∀ ξ ∈ D.boundary, f ξ = g ξ := by
  have hae : ∀ᵐ ζ ∂D.surfaceMeasure, f ζ = g ζ ∧ ζ ∈ D.boundary := by
    filter_upwards [boundaryL2_ae_eq (memLp_of_continuousOn (D := D) hf),
      boundaryL2_ae_eq (memLp_of_continuousOn (D := D) hg), D.ae_mem_boundary] with ζ h1 h2 hζ
    refine ⟨(κ).injective ?_, hζ⟩
    rw [← h1, ← h2, hfg]
  intro ξ hξ
  by_contra hne
  have hne' : 𝔈 (f ξ) - 𝔈 (g ξ) ≠ 0 := sub_ne_zero.2 fun h => hne ((𝔈).injective h)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (((hf.sub hg) ξ hξ).eventually_ne hne')
  obtain ⟨r₀, c, hr₀, hc, hlow⟩ := D.exists_le_surfaceMeasure_ball (Nat.succ_pos n)
  have hr' : 0 < min r r₀ := lt_min hr hr₀
  have hsub : ball ξ (min r r₀) ⊆ {ζ | ¬(f ζ = g ζ ∧ ζ ∈ D.boundary)} := by
    intro ζ hζ ⟨he, hζb⟩
    exact hball ⟨ball_subset_ball (min_le_left _ _) hζ, hζb⟩
      (by simp only [Pi.sub_apply, he, sub_self])
  have h0 : D.surfaceMeasure (ball ξ (min r r₀)) = 0 :=
    measure_mono_null hsub (ae_iff.1 hae)
  have hpos : 0 < c * min r r₀ ^ (n + 1 - 1) := by positivity
  have := hlow ξ hξ _ hr' (min_le_right _ _)
  rw [Measure.real, h0, ENNReal.toReal_zero] at this
  linarith

/-- **The Hilbert transform is an involution on Hölder densities**: for `u` `ν`-Hölder on `∂Ω`,
`0 < ν < 1`, `H[H[u]] = u` on `∂Ω`. -/
theorem hypersurfaceHilbert_hypersurfaceHilbert_of_holderOnWith (hn : 2 ≤ n + 1) {L ν : ℝ≥0}
    (hν : 0 < ν) (hν1 : ν < 1) {u : 𝔼 → 𝔸}
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    ∀ ξ ∈ D.boundary, hypersurfaceHilbert D (hypersurfaceHilbert D u) ξ = u ξ := by
  obtain ⟨C, hC⟩ := exists_holderOnWith_hypersurfaceHilbert D hn hν hν1
  obtain ⟨M, hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn (hu.continuousOn hν)
  have hH := (hC u L M hu hM).1
  have h1 := hypersurfaceHilbertL2_boundaryL2_of_holderOnWith hn hν hν1.le hu
  have h2 := hypersurfaceHilbertL2_boundaryL2_of_holderOnWith hn hν hν1.le hH
  refine eqOn_boundary_of_boundaryL2_eq
    (continuousOn_coord_hypersurfaceHilbert_of_holderOnWith D hn hν hν1.le hH)
    (hu.continuousOn hν) ?_
  rw [← h2, ← h1, hypersurfaceHilbertL2_hypersurfaceHilbertL2]

end Involution

/-! ## Removability -/

section Removability

/-- **Removability across `∂Ω`**: a function monogenic in `Ω⁺` and in `Ω⁻`, vanishing at infinity,
whose interior and exterior normal boundary values coincide, vanishes off `∂Ω` (by Cauchy's
formulae in `H₂(Ω^±)`: `F = C[h] = 0` in `Ω⁺` and `F = −C[h] = 0` in `Ω⁻`). -/
theorem eq_zero_of_hasInnerBoundaryValue_of_hasOuterBoundaryValue
    {F : EuclideanPoint (n + 1) → 𝔸} (hFi : SmoothMonogenicOnNhd F (domainInner D))
    (hFo : SmoothMonogenicOnNhd F (domainOuter D))
    (hFl : Tendsto (cliffordCoordinates F) (cocompact _) (𝓝 0)) {h : HypersurfaceL2 D}
    (hi : HasInnerBoundaryValue D F h) (ho : HasOuterBoundaryValue D F h)
    {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) : F x = 0 := by
  rcases mem_domainInner_or_mem_domainOuter hx with hx | hx
  · rw [hi.eq_hypersurfaceCauchyL2 hFi hx, ho.hypersurfaceCauchyL2_eq_zero hFo hFl hx]
  · rw [ho.eq_neg_hypersurfaceCauchyL2 hFo hFl hx, hi.hypersurfaceCauchyL2_eq_zero hFi hx,
      neg_zero]

end Removability

/-! ## The rotated versions -/

section Rotated

variable {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L ν : ℝ≥0}

/-- **`H_s² = 1` on Hölder densities**: for `u` `ν`-Hölder on `∂Ω`, `0 < ν < 1`,
`H_s[H_s[u]] = u` on `∂Ω`. -/
theorem rotHilbert_rotHilbert_of_holderOnWith (s : 𝕊) (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hν1 : ν < 1) (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    ∀ ξ ∈ D.boundary, rotHilbert D s (rotHilbert D s u) ξ = u ξ := by
  intro ξ hξ
  have h := hypersurfaceHilbert_hypersurfaceHilbert_of_holderOnWith hn hν hν1
    (holderOnWith_spinAd (star s) hu) ξ hξ
  simp only [rotHilbert, spinAd_star_spinAd]
  rw [h, spinAd_spinAd_star]

/-- `C_s[u]` in coordinates is `s (·) s̄` of `C[s̄ u s]`. -/
private theorem cliffordCoordinates_rotCauchy (s : 𝕊) :
    cliffordCoordinates (rotCauchy D s u) = fun x =>
      spinAdCoord s (cliffordCoordinates (hypersurfaceCauchy D fun ζ => spinAd (star s) (u ζ)) x) :=
  funext fun x => by simp only [cliffordCoordinates_apply, rotCauchy_eq, spinAdCoord_apply]

/-- `C_s[u]` is continuous and bounded off `∂Ω` for a `ν`-Hölder `u`. -/
private theorem exists_rotCauchy_bound (s : 𝕊) (hn : 2 ≤ n + 1) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    ContinuousOn (cliffordCoordinates (rotCauchy D s u)) (domainBoundary D)ᶜ ∧
      ∃ B, ∀ x ∉ domainBoundary D, ‖𝔈 (rotCauchy D s u x)‖ ≤ B := by
  have hv := holderOnWith_spinAd (star s) hu
  obtain ⟨C, -, hC⟩ := exists_norm_coord_hypersurfaceCauchy_le_of_holderOnWith D hn hν hν1
  obtain ⟨M, hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn (hv.continuousOn hν)
  have he : ∀ x, 𝔈 (rotCauchy D s u x) = spinAdCoord s
      (cliffordCoordinates (hypersurfaceCauchy D fun ζ => spinAd (star s) (u ζ)) x) :=
    fun x => congrFun (cliffordCoordinates_rotCauchy s) x
  refine ⟨?_, ⟨_, fun x hx => (he x).symm ▸
    ((spinAdCoord s).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC _ _ M hv hM x hx) (norm_nonneg _))⟩⟩
  rw [cliffordCoordinates_rotCauchy]
  exact (spinAdCoord s).continuous.comp_continuousOn
    (continuousOn_coord_hypersurfaceCauchy_of_holderOnWith D hn hν hv)

/-- `H_s[u]` is continuous on `∂Ω` for a `ν`-Hölder `u`. -/
private theorem continuousOn_coord_rotHilbert (s : 𝕊) (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) (c : ℝ) :
    ContinuousOn (fun ξ => 𝔈 (c • u ξ + (2 : ℝ)⁻¹ • rotHilbert D s u ξ)) D.boundary := by
  have hH := (spinAdCoord s).continuous.comp_continuousOn
    (continuousOn_coord_hypersurfaceHilbert_of_holderOnWith D hn hν hν1
      (holderOnWith_spinAd (star s) hu))
  have hcu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary := hu.continuousOn hν
  refine ((hcu.const_smul c).add (hH.const_smul (2 : ℝ)⁻¹)).congr fun ξ _ => ?_
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    spinAdCoord_apply, rotHilbert]

/-- **The interior rotated Plemelj–Sokhotzki formula in `L²(∂Ω)`**: for `u` `ν`-Hölder on `∂Ω`,
`0 < ν ≤ 1`, `C_s[u]` has the interior normal boundary value `[½ u + ½ H_s[u]]`. -/
theorem hasInnerBoundaryValue_rotCauchy_of_holderOnWith (s : 𝕊) (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    HasInnerBoundaryValue D (rotCauchy D s u)
      (boundaryL2 D fun ξ => (2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • rotHilbert D s u ξ) := by
  obtain ⟨hc, B, hB⟩ := exists_rotCauchy_bound s hn hν hν1 hu
  exact hasInnerBoundaryValue_of_tendsto (M := B)
    (hc.mono fun x hx => notMem_domainBoundary_of_mem_domainInner D hx)
    (fun x hx => hB x (notMem_domainBoundary_of_mem_domainInner D hx))
    (continuousOn_coord_rotHilbert s hn hν hν1 hu _)
    (fun ξ hξ => tendsto_rotCauchy_domainInner_of_holderOnWith s hn hν hν1 hu hξ)

/-- **The exterior rotated Plemelj–Sokhotzki formula in `L²(∂Ω)`**: for `u` `ν`-Hölder on `∂Ω`,
`0 < ν ≤ 1`, `C_s[u]` has the exterior normal boundary value `[−½ u + ½ H_s[u]]`. -/
theorem hasOuterBoundaryValue_rotCauchy_of_holderOnWith (s : 𝕊) (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    HasOuterBoundaryValue D (rotCauchy D s u)
      (boundaryL2 D fun ξ => -((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • rotHilbert D s u ξ) := by
  obtain ⟨hc, B, hB⟩ := exists_rotCauchy_bound s hn hν hν1 hu
  have hf := continuousOn_coord_rotHilbert s hn hν hν1 hu (-(2 : ℝ)⁻¹)
  simp only [neg_smul] at hf
  exact hasOuterBoundaryValue_of_tendsto (M := B)
    (hc.mono fun x hx => notMem_domainBoundary_of_mem_domainOuter D hx)
    (fun x hx => hB x (notMem_domainBoundary_of_mem_domainOuter D hx)) hf
    (fun ξ hξ => tendsto_rotCauchy_domainOuter_of_holderOnWith s hn hν hν1 hu hξ)

/-- **Removability across `∂Ω` for `∂_s`**: a function `∂_s`-monogenic in `Ω⁺` and in `Ω⁻` (that
is, `s̄ F s` monogenic), vanishing at infinity, whose interior and exterior normal boundary values
coincide, vanishes off `∂Ω`. -/
theorem eq_zero_of_hasInnerBoundaryValue_of_hasOuterBoundaryValue_rot (s : 𝕊)
    {F : EuclideanPoint (n + 1) → 𝔸}
    (hFi : SmoothMonogenicOnNhd (fun x => spinAd (star s) (F x)) (domainInner D))
    (hFo : SmoothMonogenicOnNhd (fun x => spinAd (star s) (F x)) (domainOuter D))
    (hFl : Tendsto (cliffordCoordinates F) (cocompact _) (𝓝 0)) {h : HypersurfaceL2 D}
    (hi : HasInnerBoundaryValue D F h) (ho : HasOuterBoundaryValue D F h)
    {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) : F x = 0 := by
  have hl : Tendsto (cliffordCoordinates fun x => spinAd (star s) (F x)) (cocompact _) (𝓝 0) := by
    have := ((spinAdCoord (star s)).continuous.tendsto 0).comp hFl
    rw [map_zero] at this
    refine this.congr fun y => ?_
    simp only [Function.comp_apply, cliffordCoordinates_apply, spinAdCoord_apply]
  have h0 := eq_zero_of_hasInnerBoundaryValue_of_hasOuterBoundaryValue hFi hFo hl
    (hi.spinAd (star s)) (ho.spinAd (star s)) hx
  rw [← spinAd_spinAd_star s (F x), h0, map_zero]

end Rotated

end CliffordAnalysis
