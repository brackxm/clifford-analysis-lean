/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialCharacterization
public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentCharacterization

/-!
# Toroidally monogenic functions on a ball: monogenic iff (2.14)

For blocks of size `m_j = 2` and an order `(k)`, a radial sum `∑_σ x^σ ∑_i H_{γ(σ,(k)),i}(r²) P_i`
whose coefficients are smooth off the block axes and radially regular up to them
(`RadialRegular`, `Polyaxial/Block/BlockRadialCharacterization.lean`) is monogenic on the whole ball
`B(0, R)`, block axes included, iff its building blocks `A_{γ,i}(r) = r^{|γ|} H_{γ,i}(r²)` satisfy
the toroidal Laurent equations (2.14) of [DSS92, II.2.4.3, p. 242] at positive radii; and the
radial coefficients of every order of a monogenic function have this regularity, so that a
monogenic function on the ball is described by its toroidal Laurent families.

* `sq_mem_polyRadialDomain_iff`, `mem_ball_of_polyBlockRadiusSq` — the domains.
* `smoothDirac_polyRadialSum_eq_zero_on_ball_iff_toroidalLaurent` — **monogenic on the ball iff
  (2.14)**: for `H_{γ,i}` radially regular on `{s ≥ 0, √(∑_j s_j) < R}` with partial derivatives
  `D_j H_{γ,i}`, and with `H_{γ,i}` differentiable with derivative `(D_j H_{γ,i})_j` where all
  `s_j > 0`, the radial sum is monogenic on `B(0, R)` iff (2.14) holds at all positive radii with
  `√(∑_j ρ_j²) < R`.
* `hasFDerivAt_polySignRadialSeries` — at positive radii the radial coefficients `G̃_{σ,i}` of a
  monogenic `f` have derivative `(D_j G̃_{σ,i})_j`.
* `toroidal_characterization` — **the characterization**: for `f` monogenic near `B(0, R)` and
  every order `(k)`, the family `H_{γ,i} = G̃_{[γ<0],i}` of `f` is radially regular, satisfies
  (2.14) at positive radii, its radial sum is monogenic on `B(0, R)`, and `f` is the sum over
  the orders of these radial sums off the block axes; conversely every radially regular family
  satisfying (2.14) gives a radial sum monogenic on `B(0, R)`.

## Deviations from the source

The source states (2.14) for toroidally monogenic functions and does not discuss the block
axes or a converse. The regularity of the families is `RadialRegular` (continuity and
derivatives along the curves of squared radii, up to the axes) together with differentiability
where all `s_j > 0`; the families are read through a basis `P_i` of `M⁺_{(k)}` at a fixed order
`(k)`. The sum over the orders is stated off the block axes.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- `√(∑_j ρ_j²) < R` for positive `ρ` is `ρ² ∈ polyRadialDomain N R`. -/
theorem sq_mem_polyRadialDomain_iff {R : ℝ} {ρ : Fin N → ℝ} (hρ : ∀ l, 0 < ρ l) :
    (fun l => ρ l ^ 2) ∈ polyRadialDomain N R ↔ Real.sqrt (∑ l, ρ l ^ 2) < R :=
  ⟨fun h => h.2, fun h => ⟨fun l => pow_pos (hρ l) 2, h⟩⟩

/-- `{x : r²(x) ∈ polyRadialDomain N R}` lies in the ball, and `{x : √(∑_j r_j²) < R}` is the
ball. -/
theorem mem_ball_of_polyBlockRadiusSq {R : ℝ} {x : EuclideanPoint (polyDim m)}
    (hx : Real.sqrt (∑ j, polyBlockRadiusSq m x j) < R) :
    x ∈ (euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R := by
  rw [Set.mem_preimage, mem_ball_zero_iff, norm_symm_eq_sqrt_sum_polyBlockRadiusSq]
  exact hx

/-- **Monogenic on the ball iff (2.14)** ([DSS92, II.2.4.3, (2.14), p. 242]): for blocks of size
`m_j = 2`, coefficients `H_{γ,i}` radially regular on `{s ≥ 0, √(∑_j s_j) < R}` with partial
derivatives `D_j H_{γ,i}`, differentiable with derivative `(D_j H_{γ,i})_j` where all `s_j > 0`,
the radial sum `∑_σ x^σ ∑_i H_{γ(σ,(k)),i}(r²) P_i` is monogenic on `B(0, R)`, block axes
included, iff the building blocks `r^{|γ|} H_{γ,i}(r²)` satisfy (2.14) at every `γ(τ, (k))` and
all positive radii with `√(∑_j ρ_j²) < R`. -/
theorem smoothDirac_polyRadialSum_eq_zero_on_ball_iff_toroidalLaurent (hm2 : ∀ j, m j = 2)
    (k : Fin N → ℕ) (H : (Fin N → ℤ) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    (DH : (Fin N → ℤ) → Fin (polySignDim m k) → Fin N → (Fin N → ℝ) → ℝ) {R : ℝ}
    (hreg : ∀ γ i, RadialRegular (H γ i) (DH γ i) {s | Real.sqrt (∑ j, s j) < R})
    (hdiff : ∀ γ i, ∀ s ∈ polyRadialDomain N R,
      HasFDerivAt (H γ i) (radialDerivCLM (DH γ i) s) s) :
    Set.EqOn (smoothDirac (polyRadialSum m k fun σ => H (toroidalIndex σ k))) 0
        ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) ↔
      ∀ τ i, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → Real.sqrt (∑ l, ρ l ^ 2) < R →
        toroidalLaurent (fun γ r => (∏ l, r l ^ (γ l).natAbs) * H γ i (fun l => r l ^ 2))
          (toroidalIndex τ k) ρ = 0 := by
  have hm : ∀ j, 0 < m j := fun j => by rw [hm2 j]; norm_num
  have hpos : ∀ s ∈ polyRadialDomain N R, ∀ j, 0 < s j := fun s hs => hs.1
  have hV : IsOpen (polyRadialDomain N R) := isOpen_polyRadialDomain R
  have hdiffOn : ∀ γ i, DifferentiableOn ℝ (H γ i) (polyRadialDomain N R) := fun γ i s hs =>
    (hdiff γ i s hs).differentiableAt.differentiableWithinAt
  have key := smoothDirac_polyRadialSum_eq_zero_iff_toroidalLaurent hm2 k H hpos hdiffOn hV
  have hsub : polyBlockRadiusSq m ⁻¹' polyRadialDomain N R ⊆
      (euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R := fun x hx =>
    mem_ball_of_polyBlockRadiusSq hx.2
  constructor
  · intro h τ i ρ hρ hρR
    exact key.1 (h.mono hsub) τ i ρ hρ ((sq_mem_polyRadialDomain_iff hρ).2 hρR)
  · intro h
    have hmono := key.2 fun τ i ρ hρ hρV => h τ i ρ hρ ((sq_mem_polyRadialDomain_iff hρ).1 hρV)
    have hL := (smoothDirac_polyRadialSum_eq_zero_iff hm k _ hpos
      (fun σ i => hdiffOn _ i) hV).1 hmono
    have hU : IsOpen {s : Fin N → ℝ | Real.sqrt (∑ j, s j) < R} :=
      isOpen_lt (by fun_prop) continuous_const
    refine (smoothDirac_polyRadialSum_eq_zero_of_radialRegular k _
      (fun σ i => DH (toroidalIndex σ k) i) hU (fun σ i => hreg _ i)
      fun τ i s hs hs0 => ?_).mono fun x hx => ?_
    · rw [← hL τ i s ⟨hs0, hs⟩]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [polyaxialLaurentCoeffOfDeriv, polyaxialLaurentCoeffSmooth,
        (hdiff _ i s ⟨hs0, hs⟩).fderiv]
    · rw [Set.mem_preimage, mem_ball_zero_iff, norm_symm_eq_sqrt_sum_polyBlockRadiusSq] at hx
      exact hx

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **At positive radii the radial coefficients of `f` have derivative `(D_j G̃_{σ,i})_j`**. -/
theorem hasFDerivAt_polySignRadialSeries (σ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) {s : Fin N → ℝ} (hs : s ∈ polyRadialDomain N R) :
    HasFDerivAt (polySignRadialSeries m f σ k i)
      (radialDerivCLM (polySignRadialSeriesDeriv m f σ k i) s) s := by
  have hsd : DifferentiableAt ℝ (polySignRadialCoeff m f σ k i) s :=
    ((contDiffOn_polySignRadialCoeff hm hn hΩ hf hD hB σ k i).contDiffAt
      ((isOpen_polyRadialDomain R).mem_nhds hs)).differentiableAt (by simp)
  have hev : polySignRadialSeries m f σ k i =ᶠ[𝓝 s] polySignRadialCoeff m f σ k i := by
    filter_upwards [(isOpen_polyRadialDomain R).mem_nhds hs] with t ht
    exact polySignRadialSeries_eq_polySignRadialCoeff hm hn hΩ hf hD hB σ k i ht.1 ht.2
  have heq : fderiv ℝ (polySignRadialCoeff m f σ k i) s =
      radialDerivCLM (polySignRadialSeriesDeriv m f σ k i) s := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = ∑ j, v j • (Pi.single j 1 : Fin N → ℝ) := by
      funext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, radialDerivCLM_single,
      polySignRadialSeriesDeriv_eq_fderiv hm hn hΩ hf hD hB σ k i j hs]
  rw [← heq]
  exact hsd.hasFDerivAt.congr_of_eventuallyEq hev

/-- **The toroidal Laurent family of a monogenic function, characterized**
([DSS92, II.2.4.3, (2.14), p. 242]): for blocks of size `m_j = 2`, `f` monogenic near `B(0, R)`
and an order `(k)`, the family `H_{γ,i} = G̃_{[γ<0],i}` of radial coefficients of `f`, with
`D_j H_{γ,i}`,
* is radially regular on `{s ≥ 0, √(∑_j s_j) < R}` and differentiable with derivative
  `(D_j H_{γ,i})_j` where all `s_j > 0`;
* has radial sum `∑_σ x^σ ∑_i H_{γ(σ,(k)),i}(r²) P_i` monogenic on `B(0, R)`, block axes included;
* satisfies (2.14) at all positive radii with `√(∑_j ρ_j²) < R`;
* and `f` is the sum over the orders of these radial sums off the block axes in `B(0, R)`.

Conversely (`smoothDirac_polyRadialSum_eq_zero_on_ball_iff_toroidalLaurent`), every family with
this regularity satisfying (2.14) at positive radii has a radial sum monogenic on `B(0, R)`. -/
theorem toroidal_characterization (hm2 : ∀ j, m j = 2) (k : Fin N → ℕ) :
    (∀ (γ : Fin N → ℤ) i, RadialRegular (polySignRadialSeries m f (fun j => decide (γ j < 0)) k i)
        (polySignRadialSeriesDeriv m f (fun j => decide (γ j < 0)) k i)
        {s | Real.sqrt (∑ j, s j) < R}) ∧
      (∀ (γ : Fin N → ℤ) i, ∀ s ∈ polyRadialDomain N R,
        HasFDerivAt (polySignRadialSeries m f (fun j => decide (γ j < 0)) k i)
          (radialDerivCLM (polySignRadialSeriesDeriv m f (fun j => decide (γ j < 0)) k i) s) s) ∧
      Set.EqOn (smoothDirac (polyRadialSum m k fun σ i =>
          polySignRadialSeries m f (fun j => decide (toroidalIndex σ k j < 0)) k i)) 0
        ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) ∧
      (∀ τ i, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → Real.sqrt (∑ l, ρ l ^ 2) < R →
        toroidalLaurent (fun γ r => (∏ l, r l ^ (γ l).natAbs) *
          polySignRadialSeries m f (fun j => decide (γ j < 0)) k i (fun l => r l ^ 2))
          (toroidalIndex τ k) ρ = 0) ∧
      (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R,
        (∀ j, 0 < polyBlockRadiusSq m (euclideanSpaceEquiv _ v) j) →
        HasSum (fun k' => cliffordCoordinatesL2 (polyRadialSum m k' fun σ i =>
          polySignRadialSeries m f σ k' i) v) (cliffordCoordinatesL2 f v)) := by
  have hsgn : ∀ σ : Fin N → Bool, (fun j => decide (toroidalIndex σ k j < 0)) = σ := fun σ =>
    funext fun j => by simp [toroidalIndex_neg_iff]
  have hreg : ∀ (γ : Fin N → ℤ) i,
      RadialRegular (polySignRadialSeries m f (fun j => decide (γ j < 0)) k i)
      (polySignRadialSeriesDeriv m f (fun j => decide (γ j < 0)) k i)
      {s | Real.sqrt (∑ j, s j) < R} := fun (γ : Fin N → ℤ) i =>
    radialRegular_polySignRadialSeries hm hn hΩ hf hD hB _ k i
  have hdiff : ∀ (γ : Fin N → ℤ) i, ∀ s ∈ polyRadialDomain N R,
      HasFDerivAt (polySignRadialSeries m f (fun j => decide (γ j < 0)) k i)
        (radialDerivCLM (polySignRadialSeriesDeriv m f (fun j => decide (γ j < 0)) k i) s) s :=
    fun (γ : Fin N → ℤ) i s hs => hasFDerivAt_polySignRadialSeries hm hn hΩ hf hD hB _ k i hs
  have hmono : Set.EqOn (smoothDirac (polyRadialSum m k fun σ i =>
      polySignRadialSeries m f (fun j => decide (toroidalIndex σ k j < 0)) k i)) 0
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) := by
    simp only [hsgn]
    exact smoothDirac_polyRadialSum_polySignRadialSeries hm hn hΩ hf hD hB k
  refine ⟨hreg, hdiff, hmono, ?_, fun v hv hpos => ?_⟩
  · exact (smoothDirac_polyRadialSum_eq_zero_on_ball_iff_toroidalLaurent hm2 k
      (fun (γ : Fin N → ℤ) i => polySignRadialSeries m f (fun j => decide (γ j < 0)) k i)
      (fun (γ : Fin N → ℤ) i => polySignRadialSeriesDeriv m f (fun j => decide (γ j < 0)) k i)
      hreg hdiff).1 hmono
  · refine (hasSum_polyRadialSum_polySignRadialCoeff hm hn hΩ hf hD hB hv hpos).congr_fun
      fun k' => ?_
    have hx : Real.sqrt (∑ j, polyBlockRadiusSq m (euclideanSpaceEquiv _ v) j) < R := by
      rw [← norm_symm_eq_sqrt_sum_polyBlockRadiusSq, ContinuousLinearEquiv.symm_apply_apply]
      exact mem_ball_zero_iff.1 hv
    simp only [cliffordCoordinatesL2, cliffordCoordinates, polyRadialSum,
      polySignRadialSeries_eq_polySignRadialCoeff hm hn hΩ hf hD hB _ k' _ hpos hx]

end Expansion

end CliffordAnalysis
