/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.FueterQuaternion

/-!
# Harmonic functions of `(x₀, x)` and the axially harmonic functions

[DG26, Definition 2.18, p. 8]. The smooth CK model (`Axial/Basic.lean`) has the Laplacian
`Δ_{m+1} = ∂₀² + Δ_x` as `smoothCKLaplacian`; a Clifford-valued function is **harmonic on a
neighbourhood of `Ω`** when it is `C^∞` there and `Δ_{m+1} F = 0` (`SmoothCKHarmonicOnNhd`), the
counterpart of `SmoothCKMonogenicOnNhd`. On an open set this is mathlib's harmonicity of the
coordinates read on `ℝ^{m+1}` (`smoothCKHarmonicOnNhd_iff_harmonicOnNhd`), so harmonic functions are
analytic, closed under sums, constant multiples on either side and the reflection
`(x₀, x) ↦ (x₀, −x)` (`SmoothCKHarmonicOnNhd.comp_reflect`), and monogenic functions are harmonic
(`SmoothCKMonogenicOnNhd.smoothCKHarmonicOnNhd`).

The source's axially harmonic functions are `α(x₀, |x|) + ω β(x₀, |x|)` with `α` even and `β` odd
in `|x|`, in the kernel of `Δ_{m+1}`; written with the basis `e_S` on the right they are
`∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S` with real `a_S`, `b_S`, as in
`CKSmooth/AxialUniquenessClifford.lean`. Such a function is determined by its two initial
functions on the axis, `F(x₀, 0) = ∑_S a_S(x₀, 0) e_S` and `−(1/m) ∂_x F(x₀, 0) = ∑_S b_S(x₀, 0) e_S`
(`eqOn_zero_of_sum_smoothAxial_harmonic`), the uniqueness half of [DG26, Theorem 3.1, p. 9]:
`Δ(a + x b) = L_m a + x L_{m+2} b` (`smoothCKLaplacian_smoothAxial_eq_axialRadialLaplacian`), and in
`r` with `r² = s` the equation `L_ν a = 0` reads `r(∂ₜ²α + ∂_r²α) + (ν − 1)∂_rα = 0` for
`α(t, r) = a(t, r²)`; differentiated `j` times at `r = 0` it gives
`(ν − 1 + j) ∂_r^{j+1} α = −j ∂ₜ² ∂_r^{j−1} α`, so every `r`-derivative vanishes on the axis, and
along a ray the analytic function vanishes, as in `CKSmooth/AxialUniquenessDegree.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set InnerProductSpace Laplacian
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Harmonicity in `ℝ^{n+1}` -/

/-- A Clifford-valued function on `ℝ^{n+1}` is **harmonic at `p`** when its coordinates are `C^∞`
at `p` and `Δ_{n+1} F = (∂₀² + Δ) F` vanishes at `p`. -/
def SmoothCKHarmonicAt (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) : Prop :=
  ContDiffAt ℝ ∞ (ckCoordinates F) p ∧ smoothCKLaplacian F p = 0

/-- A Clifford-valued function on `ℝ^{n+1}` is **harmonic on a neighbourhood of `Ω`** when it is
harmonic at every point of `Ω`. -/
def SmoothCKHarmonicOnNhd (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ∀ p ∈ Ω, SmoothCKHarmonicAt F p

theorem SmoothCKHarmonicOnNhd.mono {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω Ω' : Set (ℝ × EuclideanPoint n)} (hF : SmoothCKHarmonicOnNhd F Ω) (h : Ω' ⊆ Ω) :
    SmoothCKHarmonicOnNhd F Ω' :=
  fun p hp => hF p (h hp)

/-- `Δ_{n+1}` in coordinates is mathlib's Laplacian of the coordinates read on `ℝ^{n+1}`. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKLaplacian_eq_laplacian
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : ContDiffAt ℝ 2 (ckCoordinates F) p) :
    𝔈 (smoothCKLaplacian F p) =
      Δ (ckCoordinates F ∘ ckSpaceEquiv n) ((ckSpaceEquiv n).symm p) := by
  rw [laplacian_comp_ckSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply]
  exact euclideanCliffordCoordinateEquiv_smoothCKLaplacian hF

/-- **Harmonicity in the CK model is mathlib's harmonicity of the coordinates** on `ℝ^{n+1}`, on an
open set, `n ≥ 1`. -/
theorem smoothCKHarmonicOnNhd_iff_harmonicOnNhd (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) :
    SmoothCKHarmonicOnNhd F Ω ↔
      HarmonicOnNhd (ckCoordinates F ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω) := by
  set e := ckSpaceEquiv n
  have hΩ' : IsOpen (e ⁻¹' Ω) := hΩ.preimage e.continuous
  constructor
  · intro h y hy
    refine ⟨((h _ hy).1.comp y e.contDiff.contDiffAt).of_le (by norm_cast), ?_⟩
    filter_upwards [hΩ'.mem_nhds hy] with z hz
    have h2 := euclideanCliffordCoordinateEquiv_smoothCKLaplacian_eq_laplacian
      ((h _ hz).1.of_le (by norm_cast))
    rw [ContinuousLinearEquiv.symm_apply_apply, (h _ hz).2, map_zero] at h2
    exact h2.symm
  · intro h p hp
    have hy : e.symm p ∈ e ⁻¹' Ω := by simpa using hp
    have hA := analyticOnNhd_of_harmonicOnNhd_pi (by omega) hΩ' h
    refine ⟨?_, ?_⟩
    · have h1 : ContDiffAt ℝ ∞ (ckCoordinates F ∘ e) (e.symm p) :=
        (hA _ hy).contDiffAt
      have h2 := h1.comp p e.symm.contDiff.contDiffAt
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      simp
    · have h2 := euclideanCliffordCoordinateEquiv_smoothCKLaplacian_eq_laplacian
        ((((hA _ hy).contDiffAt (n := 2)).comp p e.symm.contDiff.contDiffAt).congr_of_eventuallyEq
          (Eventually.of_forall fun q => by simp) : ContDiffAt ℝ 2 (ckCoordinates F) p)
      rw [(h _ hy).2.self_of_nhds] at h2
      exact (𝔈).injective (by simpa using h2)

/-- **Monogenic functions are harmonic** in `ℝ^{n+1}`, on an open set. -/
theorem SmoothCKMonogenicOnNhd.smoothCKHarmonicOnNhd
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) : SmoothCKHarmonicOnNhd F Ω := by
  have hH := harmonicOnNhd_ckCoordinates_comp hΩ hF
  intro p hp
  refine ⟨(hF p hp).1, ?_⟩
  have hy : (ckSpaceEquiv n).symm p ∈ ckSpaceEquiv n ⁻¹' Ω := by simpa using hp
  have h2 := euclideanCliffordCoordinateEquiv_smoothCKLaplacian_eq_laplacian
    ((hF p hp).1.of_le (by norm_cast))
  rw [(hH _ hy).2.self_of_nhds] at h2
  exact (𝔈).injective (by simpa using h2)

/-- **Harmonic functions are analytic**, in coordinates on `ℝ^{n+1}`, `n ≥ 1`. -/
theorem SmoothCKHarmonicOnNhd.analyticOnNhd (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKHarmonicOnNhd F Ω) :
    AnalyticOnNhd ℝ (ckCoordinates F ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω) :=
  analyticOnNhd_of_harmonicOnNhd_pi (by omega) (hΩ.preimage (ckSpaceEquiv n).continuous)
    ((smoothCKHarmonicOnNhd_iff_harmonicOnNhd hn hΩ).1 hF)

/-- **Harmonic functions are analytic** on `ℝ × ℝⁿ` itself, in coordinates, `n ≥ 1`. -/
theorem SmoothCKHarmonicOnNhd.analyticOnNhd_ckCoordinates (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKHarmonicOnNhd F Ω) :
    AnalyticOnNhd ℝ (ckCoordinates F) Ω := by
  intro p hp
  have hA := hF.analyticOnNhd hn hΩ ((ckSpaceEquiv n).symm p) (by simpa using hp)
  have h := hA.comp (((ckSpaceEquiv n).symm :
    (ℝ × EuclideanPoint n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).analyticAt p)
  refine h.congr (Eventually.of_forall fun q => ?_)
  simp

/-- Harmonicity on an open set depends only on the values there. -/
theorem SmoothCKHarmonicOnNhd.congr {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKHarmonicOnNhd F Ω)
    (h : EqOn F G Ω) : SmoothCKHarmonicOnNhd G Ω := by
  intro p hp
  have hev : F =ᶠ[𝓝 p] G := Filter.eventually_of_mem (hΩ.mem_nhds hp) h
  have hevc : ckCoordinates F =ᶠ[𝓝 p] ckCoordinates G := hev.mono fun q hq => by
    simp [ckCoordinates, hq]
  exact ⟨(hF p hp).1.congr_of_eventuallyEq hevc.symm,
    by rw [← smoothCKLaplacian_congr_of_eventuallyEq hev]; exact (hF p hp).2⟩

section Closure

variable {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}

/-- Right multiplication by a constant, in coordinates. -/
def coordMulRight (c : EuclideanCliffordAlgebra n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ
    LinearMap.mulRight ℝ c ∘ₗ (𝔈).symm.toLinearMap)

theorem coordMulRight_apply (c : EuclideanCliffordAlgebra n) (w : EuclideanCliffordCoordinates n) :
    coordMulRight c w = 𝔈 ((𝔈).symm w * c) := rfl

theorem SmoothCKHarmonicOnNhd.add (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hF : SmoothCKHarmonicOnNhd F Ω)
    (hG : SmoothCKHarmonicOnNhd G Ω) : SmoothCKHarmonicOnNhd (fun p => F p + G p) Ω := by
  rw [smoothCKHarmonicOnNhd_iff_harmonicOnNhd hn hΩ] at hF hG ⊢
  have h := hF.add hG
  refine fun y hy => (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 (h y hy)
  simp [ckCoordinates]

theorem SmoothCKHarmonicOnNhd.sub (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hF : SmoothCKHarmonicOnNhd F Ω)
    (hG : SmoothCKHarmonicOnNhd G Ω) : SmoothCKHarmonicOnNhd (fun p => F p - G p) Ω := by
  rw [smoothCKHarmonicOnNhd_iff_harmonicOnNhd hn hΩ] at hF hG ⊢
  have h := hF.sub hG
  refine fun y hy => (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 (h y hy)
  simp [ckCoordinates]

theorem SmoothCKHarmonicOnNhd.const_smul (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    (hF : SmoothCKHarmonicOnNhd F Ω) (c : ℝ) : SmoothCKHarmonicOnNhd (fun p => c • F p) Ω := by
  rw [smoothCKHarmonicOnNhd_iff_harmonicOnNhd hn hΩ] at hF ⊢
  have h := hF.const_smul (c := c)
  refine fun y hy => (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 (h y hy)
  simp [ckCoordinates]

/-- Right multiplication by a Clifford constant keeps harmonicity. -/
theorem SmoothCKHarmonicOnNhd.mul_const (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    (hF : SmoothCKHarmonicOnNhd F Ω) (c : EuclideanCliffordAlgebra n) :
    SmoothCKHarmonicOnNhd (fun p => F p * c) Ω := by
  rw [smoothCKHarmonicOnNhd_iff_harmonicOnNhd hn hΩ] at hF ⊢
  have h := hF.comp_CLM (coordMulRight c)
  refine fun y hy => (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 (h y hy)
  simp [ckCoordinates, coordMulRight_apply]

theorem smoothCKHarmonicOnNhd_finset_sum (hn : 1 ≤ n) (hΩ : IsOpen Ω) {ι : Type*} (s : Finset ι)
    {F : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ s, SmoothCKHarmonicOnNhd (F i) Ω) :
    SmoothCKHarmonicOnNhd (fun p => ∑ i ∈ s, F i p) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [smoothCKHarmonicOnNhd_iff_harmonicOnNhd hn hΩ]
    intro y _
    refine (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1
      (harmonicAt_const (0 : EuclideanCliffordCoordinates n) (x := y))
    simp [ckCoordinates]
  | insert i s hi ih =>
    have h := (hF i (Finset.mem_insert_self _ _)).add hn hΩ
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
    refine h.congr hΩ fun p _ => ?_
    simp [Finset.sum_insert hi]

/-- **The spatial reflection** `(x₀, x) ↦ (x₀, −x)` on `ℝ^{n+1}`, a linear isometry. -/
def spatialReflection (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin (n + 1) =>
    if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

private theorem ckSpaceEquiv_spatialReflection (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ckSpaceEquiv n (spatialReflection n y) = ((ckSpaceEquiv n y).1, -(ckSpaceEquiv n y).2) := by
  ext j
  · simp [spatialReflection]
  · simp [spatialReflection, Fin.succ_ne_zero]

/-- **Harmonicity is invariant under `(x₀, x) ↦ (x₀, −x)`**, `n ≥ 1`. -/
theorem SmoothCKHarmonicOnNhd.comp_reflect (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    (hF : SmoothCKHarmonicOnNhd F Ω) :
    SmoothCKHarmonicOnNhd (fun p => F (p.1, -p.2)) ((fun p => (p.1, -p.2)) ⁻¹' Ω) := by
  have hc : Continuous fun p : ℝ × EuclideanPoint n => (p.1, -p.2) :=
    continuous_fst.prodMk continuous_snd.neg
  rw [smoothCKHarmonicOnNhd_iff_harmonicOnNhd hn hΩ] at hF
  rw [smoothCKHarmonicOnNhd_iff_harmonicOnNhd hn (hΩ.preimage hc)]
  intro y hy
  have hy' : spatialReflection n y ∈ ckSpaceEquiv n ⁻¹' Ω := by
    rw [Set.mem_preimage, ckSpaceEquiv_spatialReflection]
    exact hy
  have h := harmonicAt_comp_linearIsometryEquiv (spatialReflection n) (hF _ hy')
  refine (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 h
  simp only [Function.comp_apply, ckCoordinates, ckSpaceEquiv_spatialReflection]

end Closure

end CliffordAnalysis
