/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicFourier
public import CliffordAnalysis.Spherical.SphericalHarmonicPrincipalValue
public import CliffordAnalysis.Spherical.CauchyKernel

/-!
# Fourier symbols of the principal value kernels `Pv Ω(ω)/r^m`

[BDeS04c], [BDeS04cb] (F. Brackx and H. De Schepper, *Convolution kernels in Clifford analysis*).
For a kernel `Ω` on the unit sphere of `ℝ^m` that is a finite sum of spherical harmonics `wₐ` of
degrees `qₐ ≥ 1`, the principal value `Pv Ω(ω)/r^m` extends to a tempered distribution `K` whose
Fourier transform is the function `σ(ξ/|ξ|)`, `σ = ∑ₐ i^{−qₐ}π^{m/2}Γ(qₐ/2)/Γ((m + qₐ)/2) wₐ`
(`HasPrincipalValueFourier`, `hasPrincipalValueFourier_sum`): Horváth's formula
(`hasPrincipalValueFourier_harmonic`), with `K = ∑ₐ Γ(qₐ/2)/π^{qₐ/2} T*_{−m−qₐ,wₐ}` built on the
entire family of `ClassicalAnalysis/Fourier/SolidHarmonicFourier.lean`:

* `solidHarmonicTStar_neg_testSchwartz` — `T*_{−m−q,w} = π^{q/2}/Γ(q/2) ⟨Fp r₊^{−1}, M_w[φ]⟩` on test
  functions, the removable point of the finite part, its residue `φ(0)∫_{S^{m−1}} w` vanishing
  (`integral_sphere_eq_zero_of_harmonic`); with `tendsto_setIntegral_weight_div_rpow_neg` it is the
  principal value;
* `solidHarmonicTStar_neg_fourier` — `⟨T*_{−m−q,w}, 𝓕ψ⟩ = i^{−q}π^{(m+q)/2}/Γ((m+q)/2) ∫ w(ξ/|ξ|)ψ`;
* `hessianTrace_dual_eq` — `Δℓ(f) = ℓ(Δf)` for a smooth Clifford-valued `f`, so that the
  coordinates of `P_p`, `ωP_p(ω)ω` are read off `Δ(xP_px) = 2(m − 2)P_p`;
  `hessianTrace_normSq_mul` — `Δ(r²g) = (2m + 4p)g` for a harmonic `g` homogeneous of degree `p`;
* **[BDeS04cb, §5]**: `IsVectorMonogenicHomogeneous.hasPrincipalValueFourier_T`, `…_U`, `…_V`,
  `…_W` — the symbols of `Pv P_p(ω)/r^m`, `Pv ωP_p(ω)/r^m`, `Pv P_p(ω)ω/r^m` and
  `Pv ωP_p(ω)ω/r^m`, the last through `xP_px = H_{p+2} + (m − 2)/(m + 2p) r²P_p`;
  `hasPrincipalValueFourier_harmonic` — Horváth's `Pv S_k(ω)/r^m`; `…_Z` — Proposition 5.2,
  `Pv ωS_{p+1}(ω)/r^m`, through `xS_{p+1} = (xS_{p+1} − r²P_p/(m + 2p)) + r²P_p/(m + 2p)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝐠" => euclideanCliffordGenerator
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Laplacians of coordinates -/

/-- `∑ₖ Pₖbₖ` is smooth when its coordinates are. -/
theorem cliffordSmooth_sum_smul {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    (hP : ∀ k, ContDiff ℝ ∞ (P k)) (b : ι → EuclideanCliffordAlgebra m) :
    CliffordSmooth fun x => ∑ k, P k x • b k := by
  unfold CliffordSmooth
  simp only [map_sum, map_smul]
  exact ContDiff.sum fun k _ => (hP k).smul contDiff_const

/-- **`Δℓ(f) = ℓ(Δf)`**: the Laplacian of a coordinate `ℓ ∘ f` of a smooth Clifford-valued `f` is
the coordinate of its Laplacian. -/
theorem hessianTrace_dual_eq {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (x : EuclideanPoint m) :
    hessianTrace (fun y => ℓ (f y)) x = ℓ (smoothLaplacian f x) := by
  set L : EuclideanCliffordCoordinates m →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (ℓ ∘ₗ (euclideanCliffordCoordinateEquiv m).symm.toLinearMap)
  have hG : ContDiff ℝ ∞ (cliffordCoordinatesL2 f) := hf.contDiff_cliffordCoordinatesL2
  have hfun : (fun y => ℓ (f y)) = L ∘ cliffordCoordinates f := by
    funext y; simp [L, cliffordCoordinates]
  have hw : ContDiff ℝ ∞ (fun y => ℓ (f y)) := by
    rw [hfun]; exact L.contDiff.comp hf
  have hcomp : (fun y => ℓ (f y)) ∘ euclideanSpaceEquiv m = L ∘ cliffordCoordinatesL2 f := by
    funext y; simp [L, cliffordCoordinatesL2, cliffordCoordinates]
  have h := laplacian_comp_euclideanSpaceEquiv_eq_hessianTrace (hw.of_le (by simp))
    ((euclideanSpaceEquiv m).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply, hcomp,
    (hG.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left] at h
  rw [← h]
  simp [L, smoothLaplacian]

/-- A solid harmonic on `EuclideanSpace ℝ (Fin m)` is harmonic on `EuclideanPoint m`. -/
theorem hessianTrace_eq_zero_of_isSolidHarmonic {q : ℕ} {w : EuclideanPoint m → ℝ}
    (hw : ContDiff ℝ ∞ w) (hQ : IsSolidHarmonic q (w ∘ euclideanSpaceEquiv m)) :
    hessianTrace w = 0 := by
  funext x
  have h := laplacian_comp_euclideanSpaceEquiv_eq_hessianTrace (hw.of_le (by simp))
    ((euclideanSpaceEquiv m).symm x)
  rw [hQ.harmonic, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- **`Δ(r²g) = (2m + 4p)g`** for `g` smooth, harmonic, with Euler's identity `∑ⱼ xⱼ∂ⱼg = pg`. -/
theorem hessianTrace_normSq_mul {g : EuclideanPoint m → ℝ} (hg : ContDiff ℝ ∞ g)
    (hΔ : hessianTrace g = 0) {p : ℕ} (hE : ∀ x, ∑ j, x j * coordDeriv j g x = p * g x) :
    hessianTrace (fun x => euclideanNormSq x * g x) =
      fun x => (2 * (m : ℝ) + 4 * p) * g x := by
  have hc : ∀ k, ContDiff ℝ ∞ fun y : EuclideanPoint m => y k * g y := fun k =>
    (contDiff_apply ℝ (fun _ => ℝ) k).mul hg
  have hfun : (fun x => euclideanNormSq x * g x) = fun x => ∑ k, x k * (x k * g x) := by
    funext x
    rw [euclideanNormSq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hfun, hessianTrace_sum _ fun k _ => (contDiff_apply ℝ (fun _ => ℝ) k).mul (hc k)]
  funext x
  simp only [hessianTrace_coord_mul (hc _), hessianTrace_coord_mul hg, hΔ, Pi.zero_apply,
    coordDeriv_coord_mul hg, ↓reduceIte, mul_zero, zero_add]
  rw [show ∑ k, (x k * (2 * coordDeriv k g x) + 2 * (1 * g x + x k * coordDeriv k g x)) =
      4 * ∑ k, x k * coordDeriv k g x + 2 * ∑ _k : Fin m, g x by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring, hE x]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## The weighted finite part of a finite sum -/

theorem weightedFinitePart_sum {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (e : ℕ) (ν : ℝ) {ι : Type*} (s : Finset ι)
    {w : ι → EuclideanPoint m → ℝ} (hw : ∀ a, Continuous (w a)) :
    weightedFinitePart m e ν (fun y => ∑ a ∈ s, w a y) φ =
      ∑ a ∈ s, weightedFinitePart m e ν (w a) φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := weightedFinitePart_smul hφ hcs e ν 0 (w := fun _ => (0 : ℝ)) continuous_const
    rw [zero_mul, zero_smul] at h
    simp only [Finset.sum_empty]
    exact h
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show (fun y => w a y + ∑ x ∈ s, w x y) = w a + fun y => ∑ x ∈ s, w x y from rfl,
      weightedFinitePart_add hφ hcs e ν (hw a) (continuous_finsetSum _ fun i _ => hw i), ih]

/-- `λ ↦ T*_{λ,p}` is entire, on each Schwartz function, in each coordinate `bₖ`. -/
theorem IsCliffordMonogenicHomogeneous.differentiable_sphericalTStarCoord {p : ℕ} {ι : Type*}
    [Fintype ι] {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (hm : 0 < m) (k : ι)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Differentiable ℂ (fun s => sphericalTStarCoord m p P k s φ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  exact (hP.isSolidHarmonic_coord hb k).differentiable_solidHarmonicTStar φ

/-! ## `T*_{−m−q,w}` at the principal value -/

/-- `w(ξ/|ξ|)ψ(ξ)` is integrable for `w` continuous and `ψ` a Schwartz function. -/
theorem integrable_sphereWeight_mul_schwartz {w : EuclideanPoint m → ℝ} (hw : Continuous w)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Integrable fun ξ : EuclideanSpace ℝ (Fin m) =>
      (w (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) : ℂ) * ψ ξ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).exists_bound_of_continuousOn
    ((hw.comp (euclideanSpaceEquiv m).continuous).continuousOn)
  refine ψ.integrable.bdd_mul (c := C) ?_ (Eventually.of_forall fun ξ => ?_)
  · exact (Complex.continuous_ofReal.measurable.comp ((hw.comp
      (euclideanSpaceEquiv m).continuous).measurable.comp
        (measurable_norm.inv.smul measurable_id))).aestronglyMeasurable
  · have hξ : ‖ξ‖⁻¹ • ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
      rcases eq_or_ne ξ 0 with rfl | h
      · simp
      · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
    simpa [Complex.norm_real] using hC _ hξ

variable {q : ℕ} {w : EuclideanPoint m → ℝ}

/-- **`T*_{−m−q,w}` on a test function is the principal value**: for `w` a solid harmonic of degree
`q ≥ 1`, `T*_{−m−q,w} = π^{q/2}/Γ(q/2) ⟨Fp r₊^{−1}, M_w[φ]⟩`, the removable point of the finite
part. -/
theorem solidHarmonicTStar_neg_testSchwartz (hm : 0 < m) (hq : 1 ≤ q) (hw : ContDiff ℝ ∞ w)
    (hh : ∀ (t : ℝ) x, w (t • x) = t ^ q * w x)
    (hQ : IsSolidHarmonic q (w ∘ euclideanSpaceEquiv m)) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (w ∘ euclideanSpaceEquiv m) q
        (-(m : ℂ) - q) (testSchwartz hφ hcs) =
      ((Real.pi ^ ((q : ℝ) / 2) / Real.Gamma ((q : ℝ) / 2) *
        weightedFinitePart m 0 (-1) w φ : ℝ) : ℂ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hGs := contDiff_pow_mul_sphereIntegralRadialWeight hw.continuous hφ 0
  have hGc := hasCompactSupport_pow_mul_sphereIntegralRadialWeight w hcs 0
  have hk : iteratedDeriv 0 (fun r => r ^ 0 * sphereIntegralRadialWeight m w φ r) 0 = 0 := by
    rw [iteratedDeriv_zero]
    simp only [pow_zero, one_mul]
    rw [sphereIntegralRadialWeight_zero, integral_sphere_eq_zero_of_harmonic hw hh
      (hessianTrace_eq_zero_of_isSolidHarmonic hw hQ) hq, zero_mul]
  have h0 : (-(m : ℂ) - q) + ((m : ℂ) - 1 + q - ((0 : ℕ) : ℂ)) = -((1 : ℕ) : ℂ) := by
    push_cast; ring
  have hval := eq_mul_pseudofunction_of_removable
    (F := fun z => solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (w ∘ euclideanSpaceEquiv m) q z
      (testSchwartz hφ hcs))
    (c := fun z => radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * q))
    (s₀ := -(m : ℂ) - q) (a := (m : ℂ) - 1 + q - ((0 : ℕ) : ℂ))
    ((hQ.differentiable_solidHarmonicTStar _).continuous.continuousAt)
    ((differentiable_radialNormalizer.comp (differentiable_id.add_const _)).continuous.continuousAt)
    hGs hGc hk (by rw [h0]; push_cast; ring) (by
      filter_upwards [eventually_add_ne_neg_natCast_sub_one h0] with z hz
      refine ⟨fun k' h => hz k' (by linear_combination h), ?_⟩
      rw [solidHarmonicTStar_testSchwartz_eq_weightedFinitePartCont hφ hcs hm (Nat.zero_le q)
        hw.continuous hh hQ (fun n h => hz n h)]
      rfl)
  simp only at hval
  rw [hval, show (-(m : ℂ) - q + 2 * q) = ((q - m : ℝ) : ℂ) by push_cast; ring,
    radialNormalizer_ofReal, finrank_euclideanSpace_fin,
    show ((q : ℝ) - m + m) / 2 = (q : ℝ) / 2 by ring, weightedFinitePart,
    show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, finitePartPow_neg_natCast one_pos]
  push_cast
  ring

/-- **`⟨T*_{−m−q,w}, 𝓕ψ⟩ = i^{−q} π^{(m+q)/2}/Γ((m+q)/2) ∫ w(ξ/|ξ|)ψ(ξ) dξ`**, the Fourier branch of
`T*` at the principal value. -/
theorem solidHarmonicTStar_neg_fourier (hm : 0 < m) (hq : 1 ≤ q)
    (hh : ∀ (t : ℝ) x, w (t • x) = t ^ q * w x)
    (hQ : IsSolidHarmonic q (w ∘ euclideanSpaceEquiv m)) (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (w ∘ euclideanSpaceEquiv m) q
        (-(m : ℂ) - q) (𝓕 ψ) =
      (-Complex.I) ^ q * ((Real.pi ^ (((m : ℝ) + q) / 2) / Real.Gamma (((m : ℝ) + q) / 2) : ℝ) : ℂ) *
        ∫ ξ, (w (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) : ℂ) * ψ ξ := by
  have hd : (0 : ℝ) < m := by exact_mod_cast hm
  rw [solidHarmonicTStar_apply_of_le (by simp), FourierTransform.fourierInv_fourier_eq,
    finrank_euclideanSpace_fin, show -(-(m : ℂ) - q) - m = ((q : ℝ) : ℂ) by push_cast; ring,
    radialNormalizer_ofReal, finrank_euclideanSpace_fin,
    show ((q : ℝ) + m) / 2 = ((m : ℝ) + q) / 2 by ring,
    show ((q : ℝ) : ℂ) - 2 * q = -(q : ℂ) by push_cast; ring,
    hQ.solidWeightFunctional_apply (by simp; linarith)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Function.comp_apply]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hw0 : w 0 = 0 := by
      have := hh 0 0
      rwa [zero_smul, zero_pow (by omega), zero_mul] at this
    simp [hw0]
  · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hc : (‖ξ‖ : ℂ) ^ (-(q : ℂ)) = ((‖ξ‖⁻¹ ^ q : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, Complex.cpow_natCast]
      push_cast
      rw [inv_pow]
    rw [map_smul, hh, hc]
    push_cast
    ring

/-! ## Principal value kernels and their Fourier symbols -/

variable (m) in
/-- **`F[Pv Ω(ω)/r^m] = σ(ξ/|ξ|)`**: the principal value `Pv Ω(ω)/r^m`,
`φ ↦ lim_{ε→0⁺} ∫_{|x|>ε} Ω(x/|x|)φ(x)/|x|^m dx` on real test functions, extends to a tempered
distribution `K` (unique, test functions being dense in `𝓢`) whose Fourier transform is the
function `σ(ξ/|ξ|)`: `⟨K, 𝓕ψ⟩ = ∫ σ(ξ/|ξ|)ψ(ξ) dξ`. -/
def HasPrincipalValueFourier (Ω : EuclideanPoint m → ℝ) (σ : EuclideanPoint m → ℂ) : Prop :=
  ∃ K : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
    (∀ (φ : EuclideanPoint m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
      Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
          euclideanNorm y ^ (-(m : ℝ)) * (Ω ((euclideanNorm y)⁻¹ • y) * φ y) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (K (testSchwartz hφ hcs)))) ∧
    ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
      K (𝓕 ψ) = ∫ ξ, σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ψ ξ

variable (m) in
/-- Horváth's constant `i^{−q}π^{m/2}Γ(q/2)/Γ((m + q)/2)`. -/
def horvathConst (q : ℕ) : ℂ :=
  (-Complex.I) ^ q *
    ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((q : ℝ) / 2) / Real.Gamma (((m : ℝ) + q) / 2) : ℝ) : ℂ)

theorem euclideanNorm_inv_smul {y : EuclideanPoint m} (hy : 0 < euclideanNorm y) :
    euclideanNorm ((euclideanNorm y)⁻¹ • y) = 1 := by
  rw [euclideanNorm_smul, abs_inv, abs_of_pos hy, inv_mul_cancel₀ hy.ne']

theorem euclideanNorm_euclideanSpaceEquiv_inv_smul {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    euclideanNorm (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) = 1 := by
  rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]

/-- **The Fourier symbol of a sum of spherical harmonics** (Horváth): if `Ω = ∑ₐ wₐ` on the sphere,
`wₐ` solid harmonics of degrees `qₐ ≥ 1`, then `F[Pv Ω(ω)/r^m] = ∑ₐ i^{−qₐ}π^{m/2}Γ(qₐ/2)/Γ((m + qₐ)/2)
wₐ(ξ/|ξ|)`. -/
theorem hasPrincipalValueFourier_sum (hm : 0 < m) {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : ∀ a, 1 ≤ q a) (w : ι → EuclideanPoint m → ℝ) (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (hh : ∀ a (t : ℝ) x, w a (t • x) = t ^ q a * w a x)
    (hQ : ∀ a, IsSolidHarmonic (q a) (w a ∘ euclideanSpaceEquiv m)) {Ω : EuclideanPoint m → ℝ}
    (hΩ : ∀ x, euclideanNorm x = 1 → Ω x = ∑ a, w a x) {σ : EuclideanPoint m → ℂ}
    (hσ : ∀ x, euclideanNorm x = 1 → σ x = ∑ a, horvathConst m (q a) * w a x) :
    HasPrincipalValueFourier m Ω σ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  set c : ι → ℝ := fun a => Real.Gamma ((q a : ℝ) / 2) / Real.pi ^ ((q a : ℝ) / 2)
  have hcN : ∀ a, c a * (Real.pi ^ ((q a : ℝ) / 2) / Real.Gamma ((q a : ℝ) / 2)) = 1 := fun a => by
    have hG : 0 < Real.Gamma ((q a : ℝ) / 2) :=
      Real.Gamma_pos_of_pos (by have := hq a; positivity)
    have hp : 0 < Real.pi ^ ((q a : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    simp only [c]; field_simp
  refine ⟨∑ a, ((c a : ℝ) : ℂ) • solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
    (w a ∘ euclideanSpaceEquiv m) (q a) (-(m : ℂ) - q a), fun φ hφ hcs => ?_, fun ψ => ?_⟩
  · -- the principal value of `∑ₐ wₐ`
    set W : EuclideanPoint m → ℝ := fun y => ∑ a, w a y
    have hWc : Continuous W := continuous_finsetSum _ fun a _ => (hw a).continuous
    have h0 : sphereIntegralRadialWeight m W φ 0 = 0 := by
      rw [sphereIntegralRadialWeight_zero]
      simp only [W]
      rw [integral_finsetSum (μ := sphereMeasure m) Finset.univ
        (f := fun a (u : unitSphere m) => w a (euclideanSpaceEquiv m u))
        fun a _ => integrable_sphereMeasure_of_continuous
          ((hw a).continuous.comp ((euclideanSpaceEquiv m).continuous.comp continuous_subtype_val))]
      simp only [integral_sphere_eq_zero_of_harmonic (hw _) (hh _)
        (hessianTrace_eq_zero_of_isSolidHarmonic (hw _) (hQ _)) (hq _), Finset.sum_const_zero,
        zero_mul]
    have hPv := tendsto_setIntegral_weight_div_rpow_neg hm hWc hφ hcs h0
    have hK : (∑ a, ((c a : ℝ) : ℂ) • solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
        (w a ∘ euclideanSpaceEquiv m) (q a) (-(m : ℂ) - q a)) (testSchwartz hφ hcs) =
        ((weightedFinitePart m 0 (-1) W φ : ℝ) : ℂ) := by
      rw [weightedFinitePart_sum hφ hcs 0 (-1) Finset.univ fun a => (hw a).continuous]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [solidHarmonicTStar_neg_testSchwartz hm (hq a) (hw a) (hh a) (hQ a) hφ hcs,
        ← Complex.ofReal_mul, ← mul_assoc, hcN, one_mul]
    rw [hK]
    refine ((Complex.continuous_ofReal.tendsto _).comp hPv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply]
    congr 1
    refine setIntegral_congr_fun (measurableSet_lt measurable_const
      continuous_euclideanNorm.measurable) fun y hy => ?_
    simp only [mem_ofPred_eq] at hy
    simp only [W, hΩ _ (euclideanNorm_inv_smul (lt_trans hε hy))]
  · -- the Fourier side
    simp only [sum_apply, smul_apply, smul_eq_mul]
    have hcongr : ∫ ξ, σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ψ ξ =
        ∫ ξ, ∑ a, horvathConst m (q a) * ((w a (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) : ℂ) * ψ ξ) := by
      refine integral_congr_ae ?_
      have hae : ∀ᵐ ξ : EuclideanSpace ℝ (Fin m), ξ ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hae] with ξ hξ
      rw [hσ _ (euclideanNorm_euclideanSpaceEquiv_inv_smul hξ), Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hcongr]
    · rw [integral_finsetSum _ fun a _ =>
        (integrable_sphereWeight_mul_schwartz (hw a).continuous ψ).const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [solidHarmonicTStar_neg_fourier hm (hq a) (hh a) (hQ a), integral_const_mul, horvathConst]
      have hG : 0 < Real.Gamma ((q a : ℝ) / 2) :=
        Real.Gamma_pos_of_pos (by have := hq a; positivity)
      have hp : (0 : ℝ) < Real.pi := Real.pi_pos
      have e : c a * (Real.pi ^ (((m : ℝ) + q a) / 2) / Real.Gamma (((m : ℝ) + q a) / 2)) =
          Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((q a : ℝ) / 2) /
            Real.Gamma (((m : ℝ) + q a) / 2) := by
        simp only [c]
        rw [show ((m : ℝ) + q a) / 2 = (m : ℝ) / 2 + (q a : ℝ) / 2 by ring,
          Real.rpow_add hp]
        have : 0 < Real.pi ^ ((q a : ℝ) / 2) := Real.rpow_pos_of_pos hp _
        field_simp
      rw [← e, Complex.ofReal_mul]
      ring

/-- **Horváth's formula** [Horváth, 1953], [BDeS04cb, §1]: for a spherical harmonic `S_k` of degree
`k ≥ 1`, `F[Pv S_k(ω)/r^m] = i^{−k}π^{m/2}Γ(k/2)/Γ((m + k)/2) S_k(ξ/|ξ|)`. -/
theorem hasPrincipalValueFourier_harmonic (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k)
    {S : EuclideanPoint m → ℝ} (hS : ContDiff ℝ ∞ S) (hh : ∀ (t : ℝ) x, S (t • x) = t ^ k * S x)
    (hΔ : hessianTrace S = 0) :
    HasPrincipalValueFourier m S fun x => (-Complex.I) ^ k *
      ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) / Real.Gamma (((m : ℝ) + k) / 2) : ℝ) :
        ℂ) * S x :=
  hasPrincipalValueFourier_sum hm (ι := Unit) (fun _ => k) (fun _ => hk) (fun _ => S) (fun _ => hS)
    (fun _ => hh) (fun _ => isSolidHarmonic_comp hS hh hΔ) (fun x _ => by simp)
    (fun x _ => by simp [horvathConst])

/-! ## [BDeS04cb, §5]: the symbols of the Clifford principal value kernels -/

/-- **Euler's identity** `∑ⱼ xⱼ∂ⱼg = pg` for a differentiable `g` homogeneous of degree `p`. -/
theorem euler_of_homogeneous {p : ℕ} {g : EuclideanPoint m → ℝ} (hg : Differentiable ℝ g)
    (hh : ∀ (t : ℝ) x, g (t • x) = t ^ p * g x) (x : EuclideanPoint m) :
    ∑ j, x j * coordDeriv j g x = p * g x := by
  have hfun : (fun t : ℝ => g (t • x)) = fun t => t ^ p * g x := funext fun t => hh t x
  have h1 : HasDerivAt (fun t : ℝ => g (t • x)) (fderiv ℝ g x x) 1 := by
    have := (hg ((1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).smul_const x)
    simp only [one_smul, id] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => t ^ p * g x) (p * g x) 1 := by
    simpa using (hasDerivAt_pow p (1 : ℝ)).mul_const (g x)
  rw [hfun] at h1
  rw [← h1.unique h2, fderiv_apply_eq_sum_coordDeriv]

/-- `Δf = −∂²f` pointwise, for a smooth Clifford-valued `f`. -/
theorem smoothLaplacian_apply_eq {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    smoothLaplacian f x = -smoothDirac (smoothDirac f) x := by
  rw [smoothDirac_sq hf]; simp

/-- `xa = ∑ᵢₖ xᵢaₖ eᵢbₖ` for `a = ∑ₖ aₖbₖ`. -/
theorem ι_mul_sum_smul_generator {ι : Type*} [Fintype ι] (x : Fin m → ℝ) (a : ι → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) :
    ιₘ x * ∑ k, a k • b k = ∑ i, ∑ k, (x i * a k) • (𝐠 i * b k) := by
  rw [ι_eq_sum_smul_generator, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_smul_comm]
  rfl

/-- `ax = ∑ᵢₖ xᵢaₖ bₖeᵢ` for `a = ∑ₖ aₖbₖ`. -/
theorem sum_smul_generator_mul_ι {ι : Type*} [Fintype ι] (x : Fin m → ℝ) (a : ι → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) :
    (∑ k, a k • b k) * ιₘ x = ∑ i, ∑ k, (x i * a k) • (b k * 𝐠 i) := by
  rw [ι_eq_sum_smul_generator, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_smul_comm, mul_comm (a k)]
  rfl

theorem euclideanNormSq_eq_one {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    euclideanNormSq x = 1 := by
  rw [← sq_euclideanNorm, hx, one_pow]

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

theorem cliffordSmooth_vector : CliffordSmooth fun x => ∑ k, P k x • 𝐠 k :=
  cliffordSmooth_sum_smul hP.contDiff 𝐠

/-- `ℓ(P_p)` is smooth, homogeneous of degree `p` and harmonic. -/
theorem dual_vector (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ContDiff ℝ ∞ (fun x => ℓ (∑ k, P k x • 𝐠 k)) ∧
      (∀ (t : ℝ) x, ℓ (∑ k, P k (t • x) • 𝐠 k) = t ^ p * ℓ (∑ k, P k x • 𝐠 k)) ∧
      hessianTrace (fun x => ℓ (∑ k, P k x • 𝐠 k)) = 0 := by
  refine ⟨?_, fun t x => ?_, ?_⟩
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact ContDiff.sum fun k _ => (hP.contDiff k).mul contDiff_const
  · simp only [map_sum, map_smul, smul_eq_mul, hP.homogeneous, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · funext x
    rw [hessianTrace_dual_eq hP.cliffordSmooth_vector, smoothLaplacian_apply_eq
      hP.cliffordSmooth_vector, (hP.neg_smoothDirac_smoothDirac_eq_zero
        sum_euclideanCliffordGenerator_sandwich x).1, map_zero]
    rfl

/-- **[BDeS04cb, §5], p. 2181**: `F[T_{−m−p,p}] = F[Pv P_p(ω)/r^m] =
i^{−p}π^{m/2}Γ(p/2)/Γ((m + p)/2) P_p(ξ/|ξ|)`, `p ≥ 1`, read through every functional `ℓ`. -/
theorem hasPrincipalValueFourier_T (hm : 0 < m) (hp : 1 ≤ p)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (∑ k, P k x • 𝐠 k)) fun x => (-Complex.I) ^ p *
      ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) / Real.Gamma (((m : ℝ) + p) / 2) : ℝ) :
        ℂ) * ℓ (∑ k, P k x • 𝐠 k) := by
  obtain ⟨h1, h2, h3⟩ := hP.dual_vector ℓ
  exact hasPrincipalValueFourier_harmonic hm hp h1 h2 h3

omit hP in
theorem _root_.CliffordAnalysis.horvathConst_add_one (p : ℕ) :
    horvathConst m (p + 1) = (-Complex.I) ^ (p + 1) * ((Real.pi ^ ((m : ℝ) / 2) *
      Real.Gamma (((p : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) := by
  simp only [horvathConst, Nat.cast_add, Nat.cast_one, add_assoc]

/-- **[BDeS04cb, §5], p. 2181**: `F[U_{−m−p,p}] = F[Pv ωP_p(ω)/r^m] =
i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) ηP_p(η)`, `η = ξ/|ξ|`, read through every `ℓ`. -/
theorem hasPrincipalValueFourier_U (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (ιₘ x * ∑ k, P k x • 𝐠 k)) fun x =>
      (-Complex.I) ^ (p + 1) * ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) * ℓ (ιₘ x * ∑ k, P k x • 𝐠 k) := by
  have hw : ∀ x, ℓ (ιₘ x * ∑ k, P k x • 𝐠 k) = weightU P 𝐠 ℓ x := fun x => by
    rw [weightU, ι_mul_sum_smul_generator]
  have hc : ContDiff ℝ ∞ (weightU P 𝐠 ℓ) := by
    rw [IsCliffordMonogenicHomogeneous.weightU_eq]; exact hP.contDiff_coordWeight _
  have hh : ∀ (t : ℝ) x, weightU P 𝐠 ℓ (t • x) = t ^ (p + 1) * weightU P 𝐠 ℓ x := fun t x => by
    rw [IsCliffordMonogenicHomogeneous.weightU_eq]; exact hP.coordWeight_homogeneous _ t x
  exact hasPrincipalValueFourier_sum hm (ι := Unit) (fun _ => p + 1) (fun _ => by omega)
    (fun _ => weightU P 𝐠 ℓ) (fun _ => hc) (fun _ => hh)
    (fun _ => hP.isSolidHarmonic_weightU linearIndependent_euclideanCliffordGenerator ℓ)
    (fun x _ => by simp [hw]) (fun x _ => by simp [hw, horvathConst_add_one])

/-- **[BDeS04cb, §5], p. 2181**: `F[V_{−m−p,p}] = F[Pv P_p(ω)ω/r^m] =
i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) P_p(η)η`, read through every `ℓ`. -/
theorem hasPrincipalValueFourier_V (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ ((∑ k, P k x • 𝐠 k) * ιₘ x)) fun x =>
      (-Complex.I) ^ (p + 1) * ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) * ℓ ((∑ k, P k x • 𝐠 k) * ιₘ x) := by
  have hw : ∀ x, ℓ ((∑ k, P k x • 𝐠 k) * ιₘ x) = weightV P 𝐠 ℓ x := fun x => by
    rw [weightV, sum_smul_generator_mul_ι]
  have hc : ContDiff ℝ ∞ (weightV P 𝐠 ℓ) := by
    rw [IsCliffordMonogenicHomogeneous.weightV_eq]; exact hP.contDiff_coordWeight _
  have hh : ∀ (t : ℝ) x, weightV P 𝐠 ℓ (t • x) = t ^ (p + 1) * weightV P 𝐠 ℓ x := fun t x => by
    rw [IsCliffordMonogenicHomogeneous.weightV_eq]; exact hP.coordWeight_homogeneous _ t x
  exact hasPrincipalValueFourier_sum hm (ι := Unit) (fun _ => p + 1) (fun _ => by omega)
    (fun _ => weightV P 𝐠 ℓ) (fun _ => hc) (fun _ => hh)
    (fun _ => hP.isSolidHarmonic_weightV linearIndependent_euclideanCliffordGenerator ℓ)
    (fun x _ => by simp [hw]) (fun x _ => by simp [hw, horvathConst_add_one])

theorem cliffordSmooth_sandwich :
    CliffordSmooth fun x => ιₘ x * (∑ k, P k x • 𝐠 k) * ιₘ x :=
  CliffordSmooth.mul (CliffordSmooth.mul cliffordSmooth_ι hP.cliffordSmooth_vector)
    cliffordSmooth_ι

/-- **`Δℓ(xP_px) = 2(m − 2)ℓ(P_p)`**, the coordinates of [BDS04, §7]'s `Δ(xP_px) = 2(m − 2)P_p`. -/
theorem hessianTrace_dual_sandwich (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (x : EuclideanPoint m) :
    hessianTrace (fun y => ℓ (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y)) x =
      2 * ((m : ℝ) - 2) * ℓ (∑ k, P k x • 𝐠 k) := by
  rw [hessianTrace_dual_eq hP.cliffordSmooth_sandwich, smoothLaplacian_apply_eq
    hP.cliffordSmooth_sandwich, hP.neg_smoothDirac_smoothDirac_position_mul_mul_position
      sum_euclideanCliffordGenerator_sandwich x, map_smul, smul_eq_mul]

theorem sum_smul_generator_homogeneous (t : ℝ) (x : EuclideanPoint m) :
    ∑ k, P k (t • x) • 𝐠 k = t ^ p • ∑ k, P k x • 𝐠 k := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [hP.homogeneous, mul_smul]

theorem sandwich_homogeneous (t : ℝ) (x : EuclideanPoint m) :
    ιₘ (t • x) * (∑ k, P k (t • x) • 𝐠 k) * ιₘ (t • x) =
      t ^ (p + 2) • (ιₘ x * (∑ k, P k x • 𝐠 k) * ιₘ x) := by
  rw [map_smul, hP.sum_smul_generator_homogeneous]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- The harmonic part `ℓ(xP_px) − (m − 2)/(m + 2p) r²ℓ(P_p)` of `ℓ(xP_px)`, homogeneous of degree
`p + 2`, for every `p`. -/
theorem sandwich_harmonicPart (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    let H := fun x => ℓ (ιₘ x * (∑ k, P k x • 𝐠 k) * ιₘ x) +
      (-(((m : ℝ) - 2) / ((m : ℝ) + 2 * p))) * (euclideanNormSq x * ℓ (∑ k, P k x • 𝐠 k))
    ContDiff ℝ ∞ H ∧ (∀ (t : ℝ) x, H (t • x) = t ^ (p + 2) * H x) ∧ hessianTrace H = 0 := by
  intro H
  obtain ⟨h1, h2, h3⟩ := hP.dual_vector ℓ
  have hs : ContDiff ℝ ∞ (fun x => ℓ (ιₘ x * (∑ k, P k x • 𝐠 k) * ιₘ x)) := by
    have := hP.cliffordSmooth_sandwich
    unfold CliffordSmooth at this
    set L : EuclideanCliffordCoordinates m →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      (ℓ ∘ₗ (euclideanCliffordCoordinateEquiv m).symm.toLinearMap)
    have hfun : (fun x => ℓ (ιₘ x * (∑ k, P k x • 𝐠 k) * ιₘ x)) =
        L ∘ fun x => euclideanCliffordCoordinateEquiv m (ιₘ x * (∑ k, P k x • 𝐠 k) * ιₘ x) := by
      funext x; simp [L]
    rw [hfun]; exact L.contDiff.comp this
  have hn : ContDiff ℝ ∞ (fun x => euclideanNormSq x * ℓ (∑ k, P k x • 𝐠 k)) :=
    contDiff_euclideanNormSq.mul h1
  refine ⟨hs.add (contDiff_const.mul hn), fun t x => ?_, ?_⟩
  · simp only [H]
    rw [hP.sandwich_homogeneous, map_smul, euclideanNormSq_smul, h2, smul_eq_mul]
    ring
  · funext x
    have hE : ∀ y, ∑ j, y j * coordDeriv j (fun x => ℓ (∑ k, P k x • 𝐠 k)) y =
        p * ℓ (∑ k, P k y • 𝐠 k) :=
      euler_of_homogeneous (h1.differentiable (by simp)) h2
    rw [hessianTrace_add_const_mul hs hn]
    simp only [hessianTrace_normSq_mul h1 h3 hE, Pi.zero_apply]
    rw [hessianTrace_dual_sandwich hP ℓ]
    have hm2 : ((m : ℝ) + 2 * p) ≠ 0 := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    field_simp
    ring

/-- **[BDeS04cb, §5], p. 2181**: `F[W_{−m−p,p}] = F[Pv ωP_p(ω)ω/r^m] =
i^{−p}π^{m/2}Γ(p/2)/((m + p)Γ((m + p)/2)) (−pηP_p(η)η + (m − 2)P_p(η))`, `p ≥ 1`, read through every
`ℓ`, through `ℓ(ωP_pω) = H(ω) + (m − 2)/(m + 2p) ℓ(P_p(ω))` with `H` harmonic of degree `p + 2`. -/
theorem hasPrincipalValueFourier_W (hm : 0 < m) (hp : 1 ≤ p)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (ιₘ x * (∑ k, P k x • 𝐠 k) * ιₘ x)) fun x =>
      (-Complex.I) ^ p * ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (ιₘ x * (∑ k, P k x • 𝐠 k) * ιₘ x) + ((m : ℝ) - 2) • ∑ k, P k x • 𝐠 k) := by
  obtain ⟨h1, h2, h3⟩ := hP.dual_vector ℓ
  obtain ⟨g1, g2, g3⟩ := hP.sandwich_harmonicPart hm ℓ
  set c : ℝ := ((m : ℝ) - 2) / ((m : ℝ) + 2 * p)
  refine hasPrincipalValueFourier_sum hm (ι := Bool) (fun b => if b then p + 2 else p)
    (fun b => by cases b <;> simp; omega)
    (fun b => if b then (fun x => ℓ (ιₘ x * (∑ k, P k x • 𝐠 k) * ιₘ x) +
      (-c) * (euclideanNormSq x * ℓ (∑ k, P k x • 𝐠 k))) else fun x => c * ℓ (∑ k, P k x • 𝐠 k))
    (fun b => by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | exact contDiff_const.mul h1 | exact g1)
    (fun b t x => by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [h2]; ring
      · exact g2 t x)
    (fun b => by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact isSolidHarmonic_comp (contDiff_const.mul h1) (fun t x => by rw [h2]; ring)
          (by rw [hessianTrace_const_mul h1, h3]; funext y; simp)
      · exact isSolidHarmonic_comp g1 g2 g3) (fun x hx => ?_) (fun x hx => ?_)
  · simp [euclideanNormSq_eq_one hx]
  · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, horvathConst,
      euclideanNormSq_eq_one hx, one_mul, map_add, map_smul, smul_eq_mul]
    have hp2 : (p : ℝ) / 2 ≠ 0 := by positivity
    have hmp : ((m : ℝ) + p) / 2 ≠ 0 := by positivity
    have hΓ1 : Real.Gamma (((p + 2 : ℕ) : ℝ) / 2) = (p : ℝ) / 2 * Real.Gamma ((p : ℝ) / 2) := by
      rw [show ((p + 2 : ℕ) : ℝ) / 2 = (p : ℝ) / 2 + 1 by push_cast; ring, Real.Gamma_add_one hp2]
    have hΓ2 : Real.Gamma (((m : ℝ) + ((p + 2 : ℕ) : ℝ)) / 2) =
        ((m : ℝ) + p) / 2 * Real.Gamma (((m : ℝ) + p) / 2) := by
      rw [show ((m : ℝ) + ((p + 2 : ℕ) : ℝ)) / 2 = ((m : ℝ) + p) / 2 + 1 by push_cast; ring,
        Real.Gamma_add_one hmp]
    rw [hΓ1, hΓ2]
    have hG : 0 < Real.Gamma (((m : ℝ) + p) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hGp : 0 < Real.Gamma ((p : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hm2 : ((m : ℝ) + 2 * p) ≠ 0 := by positivity
    have hmp' : ((m : ℝ) + p) ≠ 0 := by positivity
    rw [pow_add, show (-Complex.I) ^ 2 = -1 by rw [neg_sq, Complex.I_sq]]
    simp only [c]
    set G1 := Real.Gamma ((p : ℝ) / 2)
    set G2 := Real.Gamma (((m : ℝ) + p) / 2)
    have hG1 : (G1 : ℂ) ≠ 0 := by exact_mod_cast hGp.ne'
    have hG2 : (G2 : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
    have hmpC : ((m : ℂ) + p) ≠ 0 := by exact_mod_cast hmp'
    have hm2C : ((m : ℂ) + 2 * p) ≠ 0 := by exact_mod_cast hm2
    have hm2C' : ((p : ℂ) * 2 + m) ≠ 0 := by rw [add_comm, mul_comm]; exact hm2C
    have hinv : ((p : ℂ) * 2 + m)⁻¹ * ((p : ℂ) * 2 + m) = 1 := inv_mul_cancel₀ hm2C'
    push_cast
    field_simp
    linear_combination (-((m : ℂ) - 2) * (ℓ (∑ k, P k x • 𝐠 k) : ℂ)) * hinv

end IsVectorMonogenicHomogeneous

/-- **[BDeS04cb, Proposition 5.2], p. 2181**: for `P_p = ∂S_{p+1}`, `S_{p+1}` harmonic and homogeneous
of degree `p + 1`, `p ≥ 1`, `F[Z_{−m−p−1,p+1}] = F[Pv ωS_{p+1}(ω)/r^m] =
i^{−p}π^{m/2}Γ(p/2)/((m + p)Γ((m + p)/2)) (−pηS_{p+1}(η) + P_p(η))`, read through every `ℓ`, through
`xⱼS_{p+1} = (xⱼS_{p+1} − r²∂ⱼS_{p+1}/(m + 2p)) + r²∂ⱼS_{p+1}/(m + 2p)`. -/
theorem IsVectorMonogenicHomogeneous.hasPrincipalValueFourier_Z {p : ℕ}
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P) (hm : 0 < m)
    (hp : 1 ≤ p) {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ∞ S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    (hSΔ : hessianTrace S = 0) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (∑ j, (x j * S x) • 𝐠 j)) fun x =>
      (-Complex.I) ^ p * ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (∑ j, (x j * S x) • 𝐠 j) + ∑ k, P k x • 𝐠 k) := by
  set c : ℝ := 1 / ((m : ℝ) + 2 * p)
  have hm2 : ((m : ℝ) + 2 * p) ≠ 0 := by positivity
  have hPj : ∀ j, ContDiff ℝ ∞ (P j) := hP.contDiff
  have hPh : ∀ j (t : ℝ) x, P j (t • x) = t ^ p * P j x := hP.homogeneous
  have hPΔ : ∀ j, hessianTrace (P j) = 0 :=
    hP.hessianTrace_eq_zero linearIndependent_euclideanCliffordGenerator
  have hxS : ∀ j, ContDiff ℝ ∞ (fun x : EuclideanPoint m => x j * S x) := fun j =>
    (contDiff_apply ℝ (fun _ => ℝ) j).mul hSs
  -- the harmonic parts `xⱼS − c r²Pⱼ` and the parts `c Pⱼ`
  have hH : ∀ j, hessianTrace (fun x => x j * S x + (-c) * (euclideanNormSq x * P j x)) = 0 :=
    fun j => by
      funext x
      rw [hessianTrace_add_const_mul (hxS j) (contDiff_euclideanNormSq.mul (hPj j)),
        hessianTrace_coord_mul hSs, hessianTrace_normSq_mul (hPj j) (hPΔ j)
          (euler_of_homogeneous ((hPj j).differentiable (by simp)) (hPh j)), hSΔ, ← hS j]
      simp only [Pi.zero_apply, c]
      field_simp
      ring
  refine hasPrincipalValueFourier_sum hm (ι := Bool × Fin m)
    (fun b => if b.1 then p + 2 else p) (fun b => by rcases b with ⟨_ | _, j⟩ <;> simp; omega)
    (fun b => if b.1 then (fun x => ℓ (𝐠 b.2) * (x b.2 * S x + (-c) * (euclideanNormSq x * P b.2 x)))
      else fun x => ℓ (𝐠 b.2) * (c * P b.2 x))
    (fun b => by
      rcases b with ⟨_ | _, j⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact contDiff_const.mul (contDiff_const.mul (hPj j))
      · exact contDiff_const.mul ((hxS j).add (contDiff_const.mul
          (contDiff_euclideanNormSq.mul (hPj j)))))
    (fun b t x => by
      rcases b with ⟨_ | _, j⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [hPh]; ring
      · simp only [Pi.smul_apply, smul_eq_mul, hSh, hPh, euclideanNormSq_smul]; ring)
    (fun b => by
      rcases b with ⟨_ | _, j⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine isSolidHarmonic_comp (contDiff_const.mul (contDiff_const.mul (hPj j)))
          (fun t x => by rw [hPh]; ring) ?_
        rw [hessianTrace_const_mul (contDiff_const.mul (hPj j)),
          hessianTrace_const_mul (hPj j), hPΔ j]
        funext x; simp
      · refine isSolidHarmonic_comp (contDiff_const.mul ((hxS j).add (contDiff_const.mul
          (contDiff_euclideanNormSq.mul (hPj j))))) (fun t x => by
            simp only [Pi.smul_apply, smul_eq_mul, hSh, hPh, euclideanNormSq_smul]; ring) ?_
        rw [hessianTrace_const_mul ((hxS j).add (contDiff_const.mul
          (contDiff_euclideanNormSq.mul (hPj j)))), hH j]
        funext x; simp) (fun x hx => ?_) (fun x hx => ?_)
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      euclideanNormSq_eq_one hx, map_sum, map_smul, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      horvathConst, euclideanNormSq_eq_one hx, one_mul, map_add, map_smul, map_sum, smul_eq_mul]
    have hp2 : (p : ℝ) / 2 ≠ 0 := by positivity
    have hmp : ((m : ℝ) + p) / 2 ≠ 0 := by positivity
    have hΓ1 : Real.Gamma (((p + 2 : ℕ) : ℝ) / 2) = (p : ℝ) / 2 * Real.Gamma ((p : ℝ) / 2) := by
      rw [show ((p + 2 : ℕ) : ℝ) / 2 = (p : ℝ) / 2 + 1 by push_cast; ring, Real.Gamma_add_one hp2]
    have hΓ2 : Real.Gamma (((m : ℝ) + ((p + 2 : ℕ) : ℝ)) / 2) =
        ((m : ℝ) + p) / 2 * Real.Gamma (((m : ℝ) + p) / 2) := by
      rw [show ((m : ℝ) + ((p + 2 : ℕ) : ℝ)) / 2 = ((m : ℝ) + p) / 2 + 1 by push_cast; ring,
        Real.Gamma_add_one hmp]
    rw [hΓ1, hΓ2]
    have hG : 0 < Real.Gamma (((m : ℝ) + p) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hGp : 0 < Real.Gamma ((p : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hmp' : ((m : ℝ) + p) ≠ 0 := by positivity
    rw [pow_add, show (-Complex.I) ^ 2 = -1 by rw [neg_sq, Complex.I_sq]]
    simp only [c]
    set G1 := Real.Gamma ((p : ℝ) / 2)
    set G2 := Real.Gamma (((m : ℝ) + p) / 2)
    have hG1 : (G1 : ℂ) ≠ 0 := by exact_mod_cast hGp.ne'
    have hG2 : (G2 : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
    have hmpC : ((m : ℂ) + p) ≠ 0 := by exact_mod_cast hmp'
    have hm2C : ((m : ℂ) + 2 * p) ≠ 0 := by exact_mod_cast hm2
    have hm2C' : ((p : ℂ) * 2 + m) ≠ 0 := by rw [add_comm, mul_comm]; exact hm2C
    push_cast
    have hsum : ∀ (X Y : Fin m → ℂ) (K : ℂ),
        K * (-(p : ℂ) * ∑ j, X j + ∑ j, Y j) = ∑ j, K * (-(p : ℂ) * X j + Y j) := fun X Y K => by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have hinv : ((p : ℂ) * 2 + m)⁻¹ * ((p : ℂ) * 2 + m) = 1 := inv_mul_cancel₀ hm2C'
    rw [hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    linear_combination (-(ℓ (𝐠 j) : ℂ) * (P j x : ℂ)) * hinv

end CliffordAnalysis
