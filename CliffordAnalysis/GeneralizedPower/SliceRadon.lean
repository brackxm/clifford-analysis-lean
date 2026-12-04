/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.SliceFueterSce
public import CliffordAnalysis.GeneralizedPower.PlaneWaveGlobal

/-!
# The dual Radon transform of slice monogenic functions

[DDG23, §5, pp. 14–15]. The dual Radon transform `Ř[f](x₀ + x) = ∫_{S^{n−1}} f(x₀ + ⟨x, ω⟩ ω) dσ(ω)`
(`sliceRadon`, Definition 5.1, unnormalized) bridges slice and axial monogenic functions:

* `contDiffOn_ckCoordinates_of_isSliceMonogenicOn` — slice monogenic functions are smooth on `Ω_D`;
* `smoothCKDirac_planeWave_of_isSliceMonogenicOn` — each plane wave `x ↦ f(x₀ + ⟨x, ω⟩ ω)` of a
  slice monogenic `f` is monogenic, `∂₀` and `D` acting as `∂ᵤ` and `ω ∂ᵥ` on the slice `ℂ_ω`;
* `smoothCKMonogenicOnNhd_sliceRadon`, `smoothCKMonogenicOnNhd_sliceRadon_ball` — **`Ř` maps slice
  monogenic functions to monogenic functions** (p. 14, which cites its [5]), on balls over discs
  about real points in particular;
* `sliceRadon_sliceExtension_eq_generalizedCKAnalytic` — **`GCK = Ř ∘ S`** ((5.1), p. 15) near the
  axis, through the plane wave decomposition of Theorem 5.2
  (`integral_planeWave_holomorphic_eq_generalizedCKAnalytic`);
* `hasSum_sliceExtension`, `hasSum_of_isSliceMonogenicOn` — **`S = exp(x ∂₀)`** ((2.6), p. 6): a
  slice monogenic `f` is `∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/j!` for `|x| < R` when `D` contains the disc of radius `R`
  about `x₀`, `f₀ = f|_ℝ`, through `∂ʲ [Re F|_ℝ] = Re F⁽ʲ⁾` (`iteratedDeriv_re_ofReal`,
  `GeneralizedPower/GeneralizedCKMonomialPlaneWave.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Slice monogenic functions are smooth -/

/-- **Slice monogenic functions are smooth** on the axially symmetric slice domain `Ω_D`: each is
`∑_A S_C[F_A] e_A` there, and each `S_C[F_A]` is the smooth axial function of `F_A`. -/
theorem contDiffOn_ckCoordinates_of_isSliceMonogenicOn {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (η₀ : unitSphere n) :
    ContDiffOn ℝ ∞ (ckCoordinates f) (axialSliceDomain D) := by
  have heq := eqOn_smoothCKLaplacian_iterate_sum_sliceComponent hD hc hsymm hx₀ hf η₀ 0
  simp only [Function.iterate_zero, id] at heq
  have hG : ∀ A, ContDiffOn ℝ ∞ (ckCoordinates (smoothAxial n (holA (sliceComponent f η₀ A))
      (holB (sliceComponent f η₀ A)))) (axialSliceDomain D) := fun A => by
    rw [axialSliceDomain_eq_axialDomain hsymm]
    exact contDiffOn_ckCoordinates_smoothCKLaplacian_iterate_holomorphic hD
      (differentiableOn_sliceComponent hsymm hf η₀ A) 0
  have hsum : ContDiffOn ℝ ∞ (fun q => ∑ A, cliffordCoordMulRight (euclideanCliffordBasis n A)
      (ckCoordinates (smoothAxial n (holA (sliceComponent f η₀ A))
        (holB (sliceComponent f η₀ A))) q)) (axialSliceDomain D) :=
    ContDiffOn.sum fun A _ => (cliffordCoordMulRight _).contDiff.comp_contDiffOn (hG A)
  refine hsum.congr fun q hq => ?_
  simp only [ckCoordinates, heq hq, map_sum, cliffordCoordMulRight_eq,
    LinearEquiv.symm_apply_apply]

/-! ## Plane waves of slice monogenic functions -/

/-- The plane wave `x₀ + ⟨x, ω⟩ ω` is the point `u + vω` of the slice `ℂ_ω`, `u + iv = x₀ + i⟨x, ω⟩`. -/
theorem slicePoint_planeWave (η : unitSphere n) (q : ℝ × EuclideanPoint n) :
    slicePoint η ((q.1 : ℂ) + (q.2 ⬝ᵥ spherePoint η : ℝ) * I) =
      (q.1, (q.2 ⬝ᵥ spherePoint η) • spherePoint η) := by
  simp [slicePoint]

/-- `∑ⱼ ωⱼ eⱼ c = ω c` in coordinates. -/
theorem sum_smul_cliffordCoordinateMulι (η : unitSphere n) (e : EuclideanCliffordCoordinates n) :
    ∑ j, spherePoint η j • cliffordCoordinateMulι j e = cliffordCoordMulLeft (sliceUnit η) e := by
  have hv : spherePoint η = ∑ j, spherePoint η j • standardBasisVector j := by
    funext i
    simp [standardBasisVector, Pi.single_apply, Finset.sum_apply]
  rw [cliffordCoordMulLeft_eq, sliceUnit]
  conv_rhs => rw [hv]
  rw [map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show cliffordCoordinateMulι j e = 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n)
    (standardBasisVector j) * (𝔈).symm e) from rfl, map_smul, smul_mul_assoc, map_smul]

/-- The slice coordinate `x₀ + i⟨x, ω⟩` of the plane wave, a real-linear map `ℝ × ℝⁿ → ℂ`. -/
def planeWaveSliceCoord (η : unitSphere n) : ℝ × EuclideanPoint n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n)) +
    (Complex.ofRealCLM.smulRight I).comp (LinearMap.toContinuousLinearMap
      ((Fintype.linearCombination ℝ fun j => spherePoint η j).comp
        (LinearMap.snd ℝ ℝ (EuclideanPoint n))))

theorem planeWaveSliceCoord_apply (η : unitSphere n) (q : ℝ × EuclideanPoint n) :
    planeWaveSliceCoord η q = (q.1 : ℂ) + (q.2 ⬝ᵥ spherePoint η : ℝ) * I := by
  simp [planeWaveSliceCoord, Fintype.linearCombination_apply, dotProduct, Finset.mul_sum, mul_comm]

/-- **Plane waves of a slice monogenic function are monogenic**: for `f` slice monogenic on `Ω`
and a unit vector `ω`, `(∂₀ + D) f(x₀ + ⟨x, ω⟩ ω) = 0` wherever `x₀ + ⟨x, ω⟩ ω ∈ Ω`, since
`∂₀` and `D` act there as `∂ᵤ` and `ω ∂ᵥ`. -/
theorem smoothCKDirac_planeWave_of_isSliceMonogenicOn
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hf : IsSliceMonogenicOn f Ω) (η : unitSphere n) {p : ℝ × EuclideanPoint n}
    (hp : (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η) ∈ Ω) :
    smoothCKDirac (fun q => f (q.1, (q.2 ⬝ᵥ spherePoint η) • spherePoint η)) p = 0 := by
  set ψc := planeWaveSliceCoord η
  set g := sliceCoord f η
  have hφp : slicePoint η (ψc p) ∈ Ω := by
    rw [planeWaveSliceCoord_apply, slicePoint_planeWave]; exact hp
  have hcr := hf η (ψc p) hφp
  have hck : ckCoordinates (fun q => f (q.1, (q.2 ⬝ᵥ spherePoint η) • spherePoint η)) = g ∘ ψc := by
    funext q
    simp only [ckCoordinates, Function.comp_apply, g, sliceCoord, ψc, planeWaveSliceCoord_apply,
      slicePoint_planeWave]
  have hd : HasFDerivAt (ckCoordinates fun q => f (q.1, (q.2 ⬝ᵥ spherePoint η) • spherePoint η))
      ((fderiv ℝ g (ψc p)).comp ψc) p := by
    rw [hck]; exact hcr.1.hasFDerivAt.comp p ψc.hasFDerivAt
  apply (𝔈).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hd.differentiableAt, hd.fderiv, map_zero]
  have h1 : ψc ((1 : ℝ), (0 : EuclideanPoint n)) = 1 := by
    rw [planeWaveSliceCoord_apply]; simp
  have hj : ∀ j, ψc ((0 : ℝ), standardBasisVector j) = spherePoint η j • I := fun j => by
    rw [planeWaveSliceCoord_apply]
    simp [standardBasisVector, dotProduct, Pi.single_apply, Complex.real_smul]
  simp only [ContinuousLinearMap.comp_apply, h1, hj, map_smul]
  rw [sum_smul_cliffordCoordinateMulι]
  exact hcr.2

/-! ## The dual Radon transform -/

/-- **The dual Radon transform** `Ř[f](x₀ + x) = ∫_{S^{n−1}} f(x₀ + ⟨x, ω⟩ ω) dσ(ω)` [DDG23,
Definition 5.1, p. 14], without the source's normalization `σ⁻¹`, in coordinates. -/
def sliceRadon (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (∫ η, 𝔈 (f (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η)) ∂sphereMeasure n)

/-- `(q, v) ↦ (q₀, ⟨q, v⟩ v)` is smooth. -/
theorem contDiff_planeWaveMap :
    ContDiff ℝ ∞ fun x : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      ((x.1.1, (x.1.2 ⬝ᵥ x.2) • x.2) : ℝ × EuclideanPoint n) := by
  have hdot : ContDiff ℝ ∞ fun x : (ℝ × EuclideanPoint n) × EuclideanPoint n => x.1.2 ⬝ᵥ x.2 := by
    simp only [dotProduct]
    exact ContDiff.sum fun i _ => ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_fst.snd).mul
      ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd)
  exact contDiff_fst.fst.prodMk (hdot.smul contDiff_snd)

/-- **The dual Radon transform maps slice monogenic functions to monogenic functions** [DDG23,
p. 14, citing its [5]]: for `f` slice monogenic on `Ω_D` and `U` open with all plane-wave
points `x₀ + ⟨x, ω⟩ ω`, `x₀ + x ∈ U`, in `Ω_D`, `Ř[f]` is monogenic on `U`. -/
theorem smoothCKMonogenicOnNhd_sliceRadon {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (η₀ : unitSphere n)
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U)
    (hUD : ∀ p ∈ U, ∀ η : unitSphere n,
      (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η) ∈ axialSliceDomain D) :
    SmoothCKMonogenicOnNhd (sliceRadon f) U := by
  set W : Set ((ℝ × EuclideanPoint n) × EuclideanPoint n) :=
    {x | ((x.1.1, (x.1.2 ⬝ᵥ x.2) • x.2) : ℝ × EuclideanPoint n) ∈ axialSliceDomain D}
  have hW : IsOpen W :=
    (isOpen_axialSliceDomain hD hsymm).preimage contDiff_planeWaveMap.continuous
  have hK : ContDiffOn ℝ ∞ (fun x : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      𝔈 (f (x.1.1, (x.1.2 ⬝ᵥ x.2) • x.2))) W :=
    (contDiffOn_ckCoordinates_of_isSliceMonogenicOn hD hc hsymm hx₀ hf η₀).comp
      contDiff_planeWaveMap.contDiffOn fun x hx => hx
  have h := smoothCKMonogenicOnNhd_integral_param (μ := sphereMeasure n) hW hK
    continuous_spherePoint (c := fun _ => (1 : ℝ)) continuous_const hU (fun p hp η => hUD p hp η)
    (fun η p hp => by
      simp only [LinearEquiv.symm_apply_apply]
      exact smoothCKDirac_planeWave_of_isSliceMonogenicOn hf η (hUD p hp η))
  simp only [one_smul] at h
  exact h

/-- **`Ř` on balls**: for `f` slice monogenic on the ball `(x₀ − c)² + |x|² < R²`, `c` real, the
axially symmetric slice domain over the disc `|z − c| < R`, `Ř[f]` is monogenic on the ball. -/
theorem smoothCKMonogenicOnNhd_sliceRadon_ball {c R : ℝ} (hR : 0 < R)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain (Metric.ball (c : ℂ) R))) (η₀ : unitSphere n) :
    SmoothCKMonogenicOnNhd (sliceRadon f) (axialSliceDomain (Metric.ball (c : ℂ) R)) := by
  have hsymm : ∀ z ∈ Metric.ball (c : ℂ) R, conj z ∈ Metric.ball (c : ℂ) R := fun z hz => by
    rw [Metric.mem_ball, Complex.dist_eq] at hz ⊢
    rwa [← Complex.conj_ofReal, ← map_sub, Complex.norm_conj]
  have hc : (c : ℂ) ∈ Metric.ball (c : ℂ) R := Metric.mem_ball_self hR
  have hmem : ∀ (a b : ℝ), (a : ℂ) + (b : ℂ) * I ∈ Metric.ball (c : ℂ) R ↔
      (a - c) ^ 2 + b ^ 2 < R ^ 2 := fun a b => mem_ball_ofReal_add_mul_I_iff hR
  refine smoothCKMonogenicOnNhd_sliceRadon Metric.isOpen_ball
    (convex_ball _ _).isPreconnected hsymm hc hf η₀ (isOpen_axialSliceDomain Metric.isOpen_ball hsymm)
    fun p hp η => ?_
  have hp' : (p.1 - c) ^ 2 + euclideanNorm p.2 ^ 2 < R ^ 2 := (hmem _ _).1 hp
  show (p.1 : ℂ) + (euclideanNorm ((p.2 ⬝ᵥ spherePoint η) • spherePoint η) : ℂ) * I ∈
    Metric.ball (c : ℂ) R
  rw [hmem, euclideanNorm_smul_spherePoint, sq_abs]
  have h1 := abs_dotProduct_spherePoint_le p.2 η
  have h2 : (p.2 ⬝ᵥ spherePoint η) ^ 2 ≤ euclideanNorm p.2 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

/-! ## `Ř ∘ S = σ GCK` -/

/-- `ψ_ω(w) = a + bω` and the plane-wave homomorphism `a + bi ↦ a − bω` differ by conjugation. -/
theorem sliceHom_eq_planeWaveHom_conj (η : unitSphere n) (w : ℂ) :
    sliceHom η w = planeWaveHom η (conj w) := by
  rw [sliceHom_apply, planeWaveHom_apply, Complex.conj_re, Complex.conj_im, neg_smul, sub_neg_eq_add]
  rfl

/-- **`Ř ∘ S = σ(S^{n−1}) GCK`** [DDG23, Theorem 5.2 and (5.1), pp. 14–15], `n ≥ 1`: for `F` intrinsic
holomorphic on the disc of radius `R` about a real `t₀`,
`Ř[S_C[F]] = σ(S^{n−1}) GCK[F|_ℝ]` on `|x₀ − t₀| + |x| < R`, in coordinates. -/
theorem sliceRadon_sliceExtension_eq_generalizedCKAnalytic (hn : n ≠ 0) {F : ℂ → ℂ} {t₀ R : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball (t₀ : ℂ) R))
    (hF : ∀ z ∈ Metric.ball (t₀ : ℂ) R, F (conj z) = conj (F z))
    {p : ℝ × EuclideanPoint n} (hp : |p.1 - t₀| + euclideanNorm p.2 < R) :
    𝔈 (sliceRadon (sliceExtension F) p) =
      (sphereMeasure n).real Set.univ • 𝔈 (generalizedCKAnalytic (fun s : ℝ => (F s).re • 𝔈 1) p) := by
  have hR : 0 < R := lt_of_le_of_lt (add_nonneg (abs_nonneg _) (euclideanNorm_nonneg _)) hp
  have hre : ∀ k, (iteratedDeriv k F t₀).im = 0 := fun k =>
    im_iteratedDeriv_eq_zero_of_intrinsic Metric.isOpen_ball hf hF k (Metric.mem_ball_self hR)
  rw [← integral_planeWave_holomorphic_eq_generalizedCKAnalytic hn hf hre hp, sliceRadon,
    LinearEquiv.apply_symm_apply]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  set z : ℂ := (p.1 : ℂ) + (p.2 ⬝ᵥ spherePoint η : ℝ) * I
  have hz : z ∈ Metric.ball (t₀ : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt (lt_of_le_of_lt ?_ hp)
    simp only [z, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
      Complex.add_im, Complex.mul_im, zero_add, sub_zero]
    linarith [abs_dotProduct_spherePoint_le p.2 η]
  have hconj : conj z = (p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I := by
    apply Complex.ext <;> simp [z]
  simp only
  rw [← slicePoint_planeWave, sliceExtension_slicePoint hF η hz, sliceHom_eq_planeWaveHom_conj,
    ← hF z hz, hconj]

/-! ## `S = exp(x ∂₀)`: the series of a slice monogenic function in `x` -/

/-- **`S_C[F](x₀ + x) = ∑ⱼ xʲ F⁽ʲ⁾(x₀)/j!`** [DDG23, (2.3), (2.6), p. 6]: for `F` intrinsic
holomorphic on the disc of radius `R` about `x₀` and `|x| < R`, in coordinates. -/
theorem hasSum_sliceExtension {F : ℂ → ℂ} {p : ℝ × EuclideanPoint n} {R : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball (p.1 : ℂ) R))
    (hF : ∀ z ∈ Metric.ball (p.1 : ℂ) R, F (conj z) = conj (F z)) (hp : euclideanNorm p.2 < R)
    (η₀ : unitSphere n) :
    HasSum (fun j => 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ j *
        algebraMap ℝ _ ((j.factorial : ℝ)⁻¹ * (iteratedDeriv j F p.1).re)))
      (𝔈 (sliceExtension F p)) := by
  obtain ⟨η, hη⟩ := exists_slicePoint_eq_of_unitSphere η₀ p
  set z : ℂ := (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I
  have hz : z ∈ Metric.ball (p.1 : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq]
    simpa [z, abs_of_nonneg (euclideanNorm_nonneg p.2)] using hp
  have e1 := sliceExtension_slicePoint hF η hz
  rw [hη] at e1
  have hre : ∀ j, (iteratedDeriv j F p.1).im = 0 := fun j =>
    im_iteratedDeriv_eq_zero_of_intrinsic Metric.isOpen_ball hf hF j (Metric.mem_ball_self
      (lt_of_le_of_lt (euclideanNorm_nonneg _) hp))
  have hw : sliceHom η (z - p.1) = CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 := by
    have h1 := paravector_slicePoint η z
    rw [hη, paravector] at h1
    have hc0 : sliceHom η (p.1 : ℂ) = algebraMap ℝ _ p.1 := (sliceHom η).commutes p.1
    rw [map_sub, ← h1, hc0, add_sub_cancel_left]
  have h := (Complex.hasSum_taylorSeries_on_ball hf hz).mapL (sliceHomCLM η)
  rw [sliceHomCLM_apply, ← e1] at h
  convert h using 1
  funext j
  have hc : ∀ b : ℝ, sliceHom η (b : ℂ) = algebraMap ℝ _ b := fun b => (sliceHom η).commutes b
  rw [sliceHomCLM_apply, taylorTerm_eq_of_im_eq_zero (hre j)]
  congr 1
  rw [map_mul (sliceHom η), map_pow (sliceHom η), hw, hc]

/-- **A slice monogenic function is its series in `x` about each axis point** [DDG23, (2.6),
Theorem 2.6, p. 6], `S = exp(x ∂₀)`: for `f` slice monogenic on `Ω_D` with `D` containing the disc
of radius `R` about `x₀`, `f(x₀ + x) = ∑ⱼ xʲ cⱼ` for `|x| < R`, the coordinates of `cⱼ` being
`f₀⁽ʲ⁾(x₀)/j!` for those of `f₀ = f|_ℝ`. -/
theorem hasSum_of_isSliceMonogenicOn {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (η₀ : unitSphere n) {p : ℝ × EuclideanPoint n}
    {R : ℝ} (hR : Metric.ball (p.1 : ℂ) R ⊆ D) (hp : euclideanNorm p.2 < R) :
    ∃ c : ℕ → EuclideanCliffordAlgebra n,
      (∀ j A, 𝔈 (c j) A =
        (j.factorial : ℝ)⁻¹ * iteratedDeriv j (fun t : ℝ => 𝔈 (f (t, 0)) A) p.1) ∧
      HasSum (fun j => 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ j * c j)) (𝔈 (f p)) := by
  set F : Finset (Fin n) → ℂ → ℂ := fun A => sliceComponent f η₀ A
  set b := euclideanCliffordBasis n
  have hFd : ∀ A, DifferentiableOn ℂ (F A) D := fun A => differentiableOn_sliceComponent hsymm hf η₀ A
  have hRpos : 0 < R := lt_of_le_of_lt (euclideanNorm_nonneg _) hp
  have hp1 : (p.1 : ℂ) ∈ D := hR (Metric.mem_ball_self hRpos)
  have hpD : p ∈ axialSliceDomain D := by
    refine hR ?_
    rw [Metric.mem_ball, Complex.dist_eq]
    simpa [abs_of_nonneg (euclideanNorm_nonneg p.2)] using hp
  set c : ℕ → EuclideanCliffordAlgebra n := fun j => ∑ A,
    algebraMap ℝ _ ((j.factorial : ℝ)⁻¹ * (iteratedDeriv j (F A) p.1).re) * b A
  refine ⟨c, fun j A => ?_, ?_⟩
  · -- the coefficients through the axis values `f(t, 0) = ∑_A Re F_A(t) e_A`
    have hO : IsOpen {y : ℝ | (y : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
    have hax : ∀ t : ℝ, (t : ℂ) ∈ D → 𝔈 (f (t, 0)) A = (F A t).re := by
      intro t ht
      have htD : ((t, (0 : EuclideanPoint n)) : ℝ × EuclideanPoint n) ∈ axialSliceDomain D := by
        simpa [axialSliceDomain, euclideanNorm, euclideanNormSq] using ht
      rw [eq_sum_sliceExtension_sliceComponent hD hc hsymm hx₀ hf η₀ htD]
      simp only [sliceExtension_ofReal, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [euclideanCliffordCoordinateEquiv_sum_smul_basis]
    have hev : (fun t : ℝ => 𝔈 (f (t, 0)) A) =ᶠ[𝓝 p.1] fun t : ℝ => (F A t).re :=
      Filter.eventually_of_mem (hO.mem_nhds hp1) fun t ht => hax t ht
    rw [hev.iteratedDeriv_eq, iteratedDeriv_re_ofReal hD (hFd A) j hp1]
    have hco : 𝔈 (c j) = fun A => (j.factorial : ℝ)⁻¹ * (iteratedDeriv j (F A) p.1).re := by
      rw [← euclideanCliffordCoordinateEquiv_sum_smul_basis
        (fun A => (j.factorial : ℝ)⁻¹ * (iteratedDeriv j (F A) p.1).re)]
      simp only [c, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rfl
    rw [hco]
  · -- sum the series of the components
    have hsum : ∀ A, HasSum (fun j => 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ j *
        (algebraMap ℝ _ ((j.factorial : ℝ)⁻¹ * (iteratedDeriv j (F A) p.1).re) * b A)))
        (𝔈 (sliceExtension (F A) p * b A)) := fun A => by
      have h := (hasSum_sliceExtension ((hFd A).mono hR) (fun z _ => sliceComponent_conj f η₀ A z)
        hp η₀).mapL (cliffordCoordMulRight (b A))
      simp only [cliffordCoordMulRight_eq, LinearEquiv.symm_apply_apply] at h
      simpa only [mul_assoc] using h
    have htot := hasSum_sum (s := Finset.univ) fun A _ => hsum A
    rw [eq_sum_sliceExtension_sliceComponent hD hc hsymm hx₀ hf η₀ hpD, map_sum]
    convert htot using 1
    funext j
    simp only [c, Finset.mul_sum, map_sum]

end CliffordAnalysis
