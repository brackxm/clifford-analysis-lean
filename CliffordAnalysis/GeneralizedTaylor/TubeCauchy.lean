/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.TubeDivergence
public import CliffordAnalysis.FunctionTheory.CK.CKPrimitive
public import CliffordAnalysis.CKSmooth.Exponential
public import CliffordAnalysis.GeneralizedTaylor.LaurentSeriesCK

/-!
# Cauchy's theorem on tubes about the axis, in the `(x₀, x)` model

[DSS92, II.5.4, proof of Theorem 5.4.2, p. 276; II.0.2.2, Cauchy's theorem, p. 146], `q = 1`:
for `g` right monogenic and `f` left monogenic for `∂₀ + D` (values in `Cl_{0,n+1}`, `x ∈ ℝ^{n+1}`),
the flux `∫_{∂V} g dσ f` through the boundary of a tube `V = (c, d) × B_ρ` about the axis — the
sphere bundle with `dσ = ρⁿ ξ dΣ dx₀`, the source's `ρ^{p−1} ξ dΣ dy`, and the two end caps with
`dσ = ±1` — is

`ckTubeFlux g f c d ρ = ∫_c^d ρⁿ ∫_{Sⁿ} g(t, ρω) ω f(t, ρω) dσ dt`
`  + ∫_{B_ρ} ((g f)(d, ·) − (g f)(c, ·))`

(`ckTubeFlux`, through the field `v ↦ g v f` of `mulFieldBilin`), and:

* `ckTubeField`, `ckTubeTime`, `ckTubeChart` (`continuous_ckTubeChart`, `contDiff_ckTubeChart`),
  `contDiffOn_ckTubeField`, `contDiffOn_ckTubeTime` — the field and the cap density, of class `C¹`
  where `g`, `f` are.
* `ballDiv_ckTubeField_add_tubeTDeriv` — **the field is divergence free**:
  `div_x (g v f) + ∂₀ (g f) = (g (∂₀ + D_r)) f + g ((∂₀ + D) f) = 0`.
* `ckTubeFlux_eq_zero` — **Cauchy's theorem on solid tubes** inside the domain.
* `ckTubeFlux_eq_of_shell` — **independence of the radius** when only the shell
  `[c, d] × {ρ₁ ≤ |x| ≤ ρ₂}` lies in the domain (the axis may be excluded).
* `ckTubeFlux_eq_of_cylinder_right`, `ckTubeFlux_eq_of_cylinder_left` — **independence of the end
  caps** as they move inside the domain.
* `ckTubeFlux_eq_of_lt` — **the source's situation**: `f` monogenic off `L × {0}`, `L ⊂ ℝ`
  closed, and `g` on an open `Ω` containing the closed tube `[c, d] × B̄_{ρ₂}`, `c, d ∉ L`: the
  fluxes through the tubes of radii `0 < ρ₁ < ρ₂` agree, so `⟨L_k(f), φ⟩ = ∫_{∂V_n} ψ dσ f` does
  not depend on `n` once `V_n ⊂ Ω`; `tendsto_ckTubeLateral` — **the caps are negligible**: the
  flux through the sphere bundle alone tends to `∫_{∂V} g dσ f` as `ρ → 0+`.

## Deviations from the source

The source's `ℝ^m = ℝ^p × ℝ^q` with `q = 1` is the `(x₀, x)` model with `x₀` the axis and
`p = n + 1`; the boundary integral is written out as the sphere-bundle and cap integrals, in
coordinates, and Cauchy's theorem on the tube is deduced slice by slice
(`ClassicalAnalysis/Sphere/TubeDivergence.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)

/-- The field `v ↦ g(t, x) v f(t, x)` of the sphere bundle, in the coordinates of
`EuclideanSpace`. -/
def ckTubeField (g f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
  mulFieldBilin n (ckCoordinates g (p.1, euclideanSpaceEquiv (n + 1) p.2))
    (ckCoordinates f (p.1, euclideanSpaceEquiv (n + 1) p.2))

/-- The cap density `g(t, x) f(t, x)`, in coordinates. -/
def ckTubeTime (g f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) : EuclideanCliffordCoordinates (n + 1) :=
  cliffordMulCoord (n + 1) (ckCoordinates g (p.1, euclideanSpaceEquiv (n + 1) p.2))
    (ckCoordinates f (p.1, euclideanSpaceEquiv (n + 1) p.2))

/-- **The flux `∫_{∂V} g dσ f` through the boundary of `V = (c, d) × B_ρ`**, in coordinates. -/
def ckTubeFlux (g f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (c d ρ : ℝ) : EuclideanCliffordCoordinates (n + 1) :=
  tubeFlux (ckTubeField g f) (ckTubeTime g f) c d ρ

/-- The map `(t, y) ↦ (t, 𝔢 y)`. -/
def ckTubeChart (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    ℝ × EuclideanPoint (n + 1) :=
  (p.1, euclideanSpaceEquiv (n + 1) p.2)

theorem continuous_ckTubeChart : Continuous (ckTubeChart n) :=
  continuous_fst.prodMk ((euclideanSpaceEquiv (n + 1)).continuous.comp continuous_snd)

theorem contDiff_ckTubeChart : ContDiff ℝ 1 (ckTubeChart n) :=
  contDiff_fst.prodMk ((euclideanSpaceEquiv (n + 1)).contDiff.comp contDiff_snd)

section Domain

variable {g f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
  {W : Set (ℝ × EuclideanPoint (n + 1))}

theorem contDiffOn_ckTubeField (hg : ContDiffOn ℝ 1 (ckCoordinates g) W)
    (hf : ContDiffOn ℝ 1 (ckCoordinates f) W) :
    ContDiffOn ℝ 1 (ckTubeField g f) (ckTubeChart n ⁻¹' W) := by
  have hG := hg.comp contDiff_ckTubeChart.contDiffOn (Set.mapsTo_preimage _ _)
  have hF := hf.comp contDiff_ckTubeChart.contDiffOn (Set.mapsTo_preimage _ _)
  exact (mulFieldBilin n).isBoundedBilinearMap.contDiff.comp_contDiffOn (hG.prodMk hF)

theorem contDiffOn_ckTubeTime (hg : ContDiffOn ℝ 1 (ckCoordinates g) W)
    (hf : ContDiffOn ℝ 1 (ckCoordinates f) W) :
    ContDiffOn ℝ 1 (ckTubeTime g f) (ckTubeChart n ⁻¹' W) := by
  have hG := hg.comp contDiff_ckTubeChart.contDiffOn (Set.mapsTo_preimage _ _)
  have hF := hf.comp contDiff_ckTubeChart.contDiffOn (Set.mapsTo_preimage _ _)
  exact ((cliffordMulCoord (n + 1)).contDiff.comp_contDiffOn hG).clm_apply hF

/-- **The field `(g v f, g f)` is divergence free** where `g (∂₀ + D_r) = 0` and
`(∂₀ + D) f = 0`: `div_x (g v f) + ∂₀ (g f) = (g (∂₀ + D_r)) f + g ((∂₀ + D) f)`. -/
theorem ballDiv_ckTubeField_add_tubeTDeriv (hW : IsOpen W)
    (hg : ContDiffOn ℝ 1 (ckCoordinates g) W) (hf : ContDiffOn ℝ 1 (ckCoordinates f) W)
    (hgD : ∀ p ∈ W, smoothCKRightDirac g p = 0) (hfD : ∀ p ∈ W, smoothCKDirac f p = 0)
    {p : ℝ × 𝔼} (hp : ckTubeChart n p ∈ W) :
    ballDiv (fun y => ckTubeField g f (p.1, y)) p.2 + tubeTDeriv (ckTubeTime g f) p = 0 := by
  obtain ⟨t, y⟩ := p
  have hGd : DifferentiableAt ℝ (ckCoordinates g) (t, 𝔢 y) :=
    (hg.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
  have hFd : DifferentiableAt ℝ (ckCoordinates f) (t, 𝔢 y) :=
    (hf.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
  have hsl : DifferentiableAt ℝ (fun x : EuclideanPoint (n + 1) => (t, x)) (𝔢 y) :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hgs : DifferentiableAt ℝ (cliffordCoordinates fun x => g (t, x)) (𝔢 y) := hGd.comp _ hsl
  have hfs : DifferentiableAt ℝ (cliffordCoordinates fun x => f (t, x)) (𝔢 y) := hFd.comp _ hsl
  have hdiv := ballDiv_mulFieldBilin (g := fun x => g (t, x)) (f := fun x => f (t, x)) hgs hfs
  have hl : HasDerivAt (fun s : ℝ => (s, 𝔢 y)) ((1 : ℝ), (0 : EuclideanPoint (n + 1))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
  have e1 : HasDerivAt (fun s => ckCoordinates g (s, 𝔢 y))
      (𝔈 (smoothCKTimeDerivative g (t, 𝔢 y))) t := by
    rw [euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hGd]
    exact hGd.hasFDerivAt.comp_hasDerivAt t hl
  have e2 : HasDerivAt (fun s => ckCoordinates f (s, 𝔢 y))
      (𝔈 (smoothCKTimeDerivative f (t, 𝔢 y))) t := by
    rw [euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hFd]
    exact hFd.hasFDerivAt.comp_hasDerivAt t hl
  have e3 := ContinuousLinearMap.hasDerivAt_of_bilinear (B := 𝕄) (fun _ => e1) (fun _ => e2)
  have hT : tubeTDeriv (ckTubeTime g f) (t, y) =
      𝕄 (ckCoordinates g (t, 𝔢 y)) (𝔈 (smoothCKTimeDerivative f (t, 𝔢 y))) +
        𝕄 (𝔈 (smoothCKTimeDerivative g (t, 𝔢 y))) (ckCoordinates f (t, 𝔢 y)) :=
    e3.deriv
  have h0g := hgD _ hp
  have h0f := hfD _ hp
  simp only [ckTubeChart] at h0g h0f
  rw [smoothCKRightDirac] at h0g
  rw [smoothCKDirac, smoothCKSpatialDirac] at h0f
  rw [hT]
  change ballDiv (fun y => mulFieldBilin n (cliffordCoordinates (fun x => g (t, x)) (𝔢 y))
    (cliffordCoordinates (fun x => f (t, x)) (𝔢 y))) y + _ = 0
  rw [hdiv]
  simp only [ckCoordinates, cliffordCoordinates_apply, cliffordMulCoord_apply, ← map_add]
  rw [show smoothRightDirac (fun x => g (t, x)) (𝔢 y) * f (t, 𝔢 y) +
      g (t, 𝔢 y) * smoothDirac (fun x => f (t, x)) (𝔢 y) +
      (g (t, 𝔢 y) * smoothCKTimeDerivative f (t, 𝔢 y) +
        smoothCKTimeDerivative g (t, 𝔢 y) * f (t, 𝔢 y)) =
      (smoothCKTimeDerivative g (t, 𝔢 y) + smoothRightDirac (fun x => g (t, x)) (𝔢 y)) *
          f (t, 𝔢 y) +
        g (t, 𝔢 y) * (smoothCKTimeDerivative f (t, 𝔢 y) +
          smoothDirac (fun x => f (t, x)) (𝔢 y)) by noncomm_ring,
    h0g, h0f, zero_mul, mul_zero, add_zero, map_zero]

variable (hW : IsOpen W) (hg : ContDiffOn ℝ 1 (ckCoordinates g) W)
  (hf : ContDiffOn ℝ 1 (ckCoordinates f) W)
  (hgD : ∀ p ∈ W, smoothCKRightDirac g p = 0) (hfD : ∀ p ∈ W, smoothCKDirac f p = 0)
include hW hg hf hgD hfD

/-- **Cauchy's theorem on solid tubes**: `∫_{∂V} g dσ f = 0` for the closed tube
`[a, b] × B̄_ρ` inside the domain. -/
theorem ckTubeFlux_eq_zero {a b ρ : ℝ} (hab : a ≤ b) (hρ : 0 < ρ)
    (hsub : Icc a b ×ˢ closedBall (0 : 𝔼) ρ ⊆ ckTubeChart n ⁻¹' W) :
    ckTubeFlux g f a b ρ = 0 :=
  tubeFlux_eq_zero (Nat.succ_pos n) (hW.preimage continuous_ckTubeChart)
    (contDiffOn_ckTubeField hg hf) (contDiffOn_ckTubeTime hg hf)
    (fun _ hp => ballDiv_ckTubeField_add_tubeTDeriv hW hg hf hgD hfD hp) hab hρ hsub

/-- **The flux does not depend on the radius** when the shell `[c, d] × {ρ₁ ≤ |x| ≤ ρ₂}` lies in
the domain and the caps are integrable. -/
theorem ckTubeFlux_eq_of_shell {c d ρ₁ ρ₂ : ℝ} (hcd : c ≤ d) (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂)
    (hsub : Icc c d ×ˢ {x : 𝔼 | ‖x‖ ∈ Icc ρ₁ ρ₂} ⊆ ckTubeChart n ⁻¹' W)
    (hcap : IntegrableOn (fun x => ckTubeTime g f (d, x) - ckTubeTime g f (c, x))
      (ball (0 : 𝔼) ρ₂)) :
    ckTubeFlux g f c d ρ₂ = ckTubeFlux g f c d ρ₁ :=
  tubeFlux_eq_of_shell (Nat.succ_pos n) (hW.preimage continuous_ckTubeChart)
    (contDiffOn_ckTubeField hg hf) (contDiffOn_ckTubeTime hg hf)
    (fun _ hp => ballDiv_ckTubeField_add_tubeTDeriv hW hg hf hgD hfD hp) hcd h1 h12 hsub hcap

/-- **The far end cap can move** inside the domain. -/
theorem ckTubeFlux_eq_of_cylinder_right {c d₁ d₂ ρ : ℝ} (hcd : c ≤ d₁) (hd : d₁ ≤ d₂)
    (hρ : 0 < ρ) (hcyl : Icc d₁ d₂ ×ˢ closedBall (0 : 𝔼) ρ ⊆ ckTubeChart n ⁻¹' W)
    (hlat : ∀ t ∈ Icc c d₂, ∀ ω : unitSphere (n + 1), ckTubeChart n (t, ρ • (ω : 𝔼)) ∈ W)
    (hc : IntegrableOn (fun x => ckTubeTime g f (c, x)) (ball (0 : 𝔼) ρ)) :
    ckTubeFlux g f c d₂ ρ = ckTubeFlux g f c d₁ ρ :=
  tubeFlux_eq_of_cylinder_right (Nat.succ_pos n) (hW.preimage continuous_ckTubeChart)
    (contDiffOn_ckTubeField hg hf) (contDiffOn_ckTubeTime hg hf)
    (fun _ hp => ballDiv_ckTubeField_add_tubeTDeriv hW hg hf hgD hfD hp) hcd hd hρ hcyl hlat hc

/-- **The near end cap can move** inside the domain. -/
theorem ckTubeFlux_eq_of_cylinder_left {c₁ c₂ d ρ : ℝ} (hc : c₁ ≤ c₂) (hcd : c₂ ≤ d)
    (hρ : 0 < ρ) (hcyl : Icc c₁ c₂ ×ˢ closedBall (0 : 𝔼) ρ ⊆ ckTubeChart n ⁻¹' W)
    (hlat : ∀ t ∈ Icc c₁ d, ∀ ω : unitSphere (n + 1), ckTubeChart n (t, ρ • (ω : 𝔼)) ∈ W)
    (hd : IntegrableOn (fun x => ckTubeTime g f (d, x)) (ball (0 : 𝔼) ρ)) :
    ckTubeFlux g f c₁ d ρ = ckTubeFlux g f c₂ d ρ :=
  tubeFlux_eq_of_cylinder_left (Nat.succ_pos n) (hW.preimage continuous_ckTubeChart)
    (contDiffOn_ckTubeField hg hf) (contDiffOn_ckTubeTime hg hf)
    (fun _ hp => ballDiv_ckTubeField_add_tubeTDeriv hW hg hf hgD hfD hp) hc hcd hρ hcyl hlat hd

end Domain

/-- **The source's situation** [DSS92, II.5.4, proof of Theorem 5.4.2, p. 276]: for `f` left
monogenic of class `C¹` off `L × {0}`, `L ⊂ ℝ` closed, `g` right monogenic of class `C¹` on an open
`Ω` containing the closed tube `[c, d] × B̄_{ρ₂}`, and `c, d ∉ L`, the fluxes `∫_{∂V} g dσ f`
through the tubes `(c, d) × B_ρ` of radii `0 < ρ₁ < ρ₂` agree. -/
theorem ckTubeFlux_eq_of_lt {g f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {L : Set ℝ} (hL : IsClosed L) {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 (ckCoordinates g) Ω) (hgD : ∀ p ∈ Ω, smoothCKRightDirac g p = 0)
    (hf : ContDiffOn ℝ 1 (ckCoordinates f) (ckAxisComplement (n + 1) L))
    (hfD : ∀ p ∈ ckAxisComplement (n + 1) L, smoothCKDirac f p = 0)
    {c d ρ₁ ρ₂ : ℝ} (hcd : c ≤ d) (hc : c ∉ L) (hd : d ∉ L) (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂)
    (hsub : Icc c d ×ˢ closedBall (0 : 𝔼) ρ₂ ⊆ ckTubeChart n ⁻¹' Ω) :
    ckTubeFlux g f c d ρ₂ = ckTubeFlux g f c d ρ₁ := by
  have hA : IsOpen (ckAxisComplement (n + 1) L) := by
    have : ckAxisComplement (n + 1) L = {p | p.2 ≠ 0} ∪ {p | p.1 ∈ Lᶜ} := rfl
    rw [this]
    exact (isOpen_ne_fun continuous_snd continuous_const).union
      (hL.isOpen_compl.preimage continuous_fst)
  set W := Ω ∩ ckAxisComplement (n + 1) L
  have hW : IsOpen W := hΩ.inter hA
  have hcl : ∀ s, s = c ∨ s = d → ∀ x ∈ closedBall (0 : 𝔼) ρ₂, ckTubeChart n (s, x) ∈ W :=
    fun s hs x hx => ⟨hsub ⟨by rcases hs with rfl | rfl <;> constructor <;> linarith, hx⟩,
      Or.inr (by rcases hs with rfl | rfl <;> assumption)⟩
  refine ckTubeFlux_eq_of_shell hW (hg.mono inter_subset_left) (hf.mono inter_subset_right)
    (fun p hp => hgD p hp.1) (fun p hp => hfD p hp.2) hcd h1 h12 (fun p hp => ⟨?_, ?_⟩) ?_
  · exact hsub ⟨hp.1, mem_closedBall_zero_iff.2 hp.2.2⟩
  · left
    show euclideanSpaceEquiv (n + 1) p.2 ≠ 0
    intro h0
    have : p.2 = 0 := (euclideanSpaceEquiv (n + 1)).injective (by rw [h0, map_zero])
    have h2 := hp.2.1
    rw [this, norm_zero] at h2
    linarith
  · have hcont : ∀ s, s = c ∨ s = d → ContinuousOn (fun x => ckTubeTime g f (s, x))
        (closedBall (0 : 𝔼) ρ₂) := fun s hs =>
      (contDiffOn_ckTubeTime (hg.mono inter_subset_left)
        (hf.mono inter_subset_right)).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun x hx => hcl s hs x hx
    exact (((hcont d (Or.inr rfl)).sub (hcont c (Or.inl rfl))).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

/-- **Only the sphere bundle survives** [DSS92, II.5.4, proof of Theorem 5.4.2, p. 276]: under
the hypotheses of `ckTubeFlux_eq_of_lt`, as `ρ → 0+` the flux through the sphere bundle
`∫_c^d ρⁿ ∫ g(t, ρω) ω f(t, ρω) dσ dt` tends to the flux `∫_{∂V} g dσ f` through the boundary of
the tube `(c, d) × B_{ρ₀}`: the caps are negligible. -/
theorem tendsto_ckTubeLateral {g f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {L : Set ℝ} (hL : IsClosed L) {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 (ckCoordinates g) Ω) (hgD : ∀ p ∈ Ω, smoothCKRightDirac g p = 0)
    (hf : ContDiffOn ℝ 1 (ckCoordinates f) (ckAxisComplement (n + 1) L))
    (hfD : ∀ p ∈ ckAxisComplement (n + 1) L, smoothCKDirac f p = 0)
    {c d ρ₀ : ℝ} (hcd : c ≤ d) (hc : c ∉ L) (hd : d ∉ L) (hρ₀ : 0 < ρ₀)
    (hsub : Icc c d ×ˢ closedBall (0 : 𝔼) ρ₀ ⊆ ckTubeChart n ⁻¹' Ω) :
    Tendsto (fun ρ => ∫ t in c..d, sphereFlux (fun x => ckTubeField g f (t, x)) ρ) (𝓝[>] 0)
      (𝓝 (ckTubeFlux g f c d ρ₀)) := by
  have hA : IsOpen (ckAxisComplement (n + 1) L) := by
    have : ckAxisComplement (n + 1) L = {p | p.2 ≠ 0} ∪ {p | p.1 ∈ Lᶜ} := rfl
    rw [this]
    exact (isOpen_ne_fun continuous_snd continuous_const).union
      (hL.isOpen_compl.preimage continuous_fst)
  have hcl : ∀ s, s = c ∨ s = d → ∀ x ∈ closedBall (0 : 𝔼) ρ₀,
      ckTubeChart n (s, x) ∈ Ω ∩ ckAxisComplement (n + 1) L :=
    fun s hs x hx => ⟨hsub ⟨by rcases hs with rfl | rfl <;> constructor <;> linarith, hx⟩,
      Or.inr (by rcases hs with rfl | rfl <;> assumption)⟩
  have hcont : ∀ s, s = c ∨ s = d → ContinuousOn (fun x => ckTubeTime g f (s, x))
      (closedBall (0 : 𝔼) ρ₀) := fun s hs =>
    (contDiffOn_ckTubeTime (hg.mono inter_subset_left)
      (hf.mono inter_subset_right)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun x hx => hcl s hs x hx
  have hcap := tendsto_setIntegral_ball_zero (Nat.succ_pos n) hρ₀
    ((hcont d (Or.inr rfl)).sub (hcont c (Or.inl rfl)))
  have h := (tendsto_const_nhds (x := ckTubeFlux g f c d ρ₀)).sub hcap
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ
  have e := ckTubeFlux_eq_of_lt hL hΩ hg hgD hf hfD hcd hc hd hρ.1 hρ.2 hsub
  rw [e, ckTubeFlux, tubeFlux]
  simp only [Pi.sub_apply, add_sub_cancel_right]

end CliffordAnalysis
