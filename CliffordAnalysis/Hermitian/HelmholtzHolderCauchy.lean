/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HelmholtzWeakSingularity
public import CliffordAnalysis.Hermitian.HolderMatrixCauchy
public import ClassicalAnalysis.Calculus.ParametricSmoothWeighted
public import ClassicalAnalysis.SmoothDomain.WeaklySingularContinuity

/-!
# The Helmholtz Hermitean Cauchy integral of Hölder densities

[ABBDeSS12b, §4, Proposition 5] for continuous and `ν`-Hölder densities on a smooth domain `Γ⁺` of
`ℝ^{2n}` (the paper's `n` written `n + 1`), for the outgoing kernel `𝓔_K` of
`Hermitian/HelmholtzOutgoingPompeiu.lean`, `k ≠ 0`.

* **Null solutions.** For `ℂ_{2n}`-valued densities `g₁`, `g₂` with continuous parts on `∂Γ`, the
  Helmholtz Hermitean Cauchy integral `C^K_Γ[G₁₂]` is a null solution of `𝒟^𝒦` off `∂Γ`, for every
  profile with the singular specification (`isHelmholtzHMonogenicAt_helmMatrixCauchyOf`) and for
  the outgoing kernel (`isHelmholtzHMonogenicAt_helmMatrixCauchyOut`, through
  `C^K_Γ = (1 − i)C^{re}_Γ + iC^{re+im}_Γ`, `helmMatrixCauchyOut_eq_comb`). The scalar boundary
  integral `∫_{∂Γ} K_μ(Y − ζ) a(ζ) dσ(ζ)` of the kernel of `D + μ` (`eigenBoundary`) is differentiated
  under the integral sign (`ClassicalAnalysis.hasFDerivAt_integral_clm_apply_of_contDiffOn_one`), and
  `D K_μ = −μ K_μ` off the origin gives `(D + μ) ∫_{∂Γ} K_μ(· − ζ) a(ζ) dσ(ζ) = 0`
  (`eigenBoundary_spec`); the first row of `C^K_Γ[G₁₂]` is `½c(A + B, −A + B)` with
  `A = ∫ E'_k(ζ − ·) ν (g₁ − g₂) dσ`, `B = ∫ E'|_k(ζ − ·) ν| (g₁ + g₂) dσ`
  (`helmMatrixCauchyOf_eq`), `(∂_X + k)A = 0` and `(∂_{X|} + k)B = 0` (`helmBoundaryC_spec`,
  `helmBoundaryCJ_spec`).
* **Smoothness off `∂Γ`.** The kernel of `D + μ` is `C^∞` off the origin
  (`contDiffOn_cliffordCoordinates_eigenKernel`), so `∫_{∂Γ} K_μ(Y − ζ) a(ζ) dσ(ζ)` is `C^∞` off `∂Γ`
  (`contDiffOn_eigenBoundary`, through `ClassicalAnalysis.contDiffOn_integral_clm_apply`), and so are
  both parts of both entries of `C^K_Γ[G₁₂]` for continuous densities
  (`partsSmoothOn_helmMatrixCauchyOf`, `partsSmoothOn_helmMatrixCauchyOut`).
* **The weakly singular part** `W[G₁₂] = ∫_{∂Γ} −(𝓔_K − 𝓔)(Y − Z) dΣ G₁₂` (`helmWeakOut`, kernel
  `helmWeakKernel`): both entries of its kernel are `O(|X|^{2−2n})` (`exists_cnorm_helmWeakKernel_le`,
  with `𝓔*_K − 𝓔†` by its parts, `helmKernelStarOut_sub_hermKernelDagger`, sizes measured by
  `cnorm`), so `W[G₁₂]` is continuous on `ℝ^{2n}`, across `∂Γ`
  (`helmWeakOut_spec`, from `ClassicalAnalysis.SmoothDomain.integrable_and_continuous_integral_of_weaklySingular`),
  and `C^K_Γ = C_Γ + W` off `∂Γ` (`helmMatrixCauchyOut_eq_add`), for `n ≥ 2` (the library's `n ≥ 1`).
* **Proposition 5 for `ν`-Hölder densities**: `C^K_Γ[G₁₂] → P^±_K[G₁₂] = P^±[G₁₂] + W[G₁₂]` from
  `Γ^±`, unrestricted approach (`helmCauchyPlusOut`, `helmCauchyMinusOut`,
  `tendstoC_helmMatrixCauchyOut_domainInner`, `tendstoC_helmMatrixCauchyOut_domainOuter`), the jump
  `P⁺_K − P⁻_K = c G₁₂` (`helmCauchyPlusOut_sub_helmCauchyMinusOut`), and on the unit sphere for
  `G₁₂ ∈ C^{0,ν}(S)` (`tendstoC_helmMatrixCauchyOut_sphereHolder`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct NNReal ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔠" => EuclideanCliffordCoordinates (n + 1 + n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1 + n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1))
local notation "σₕ" => MeasureTheory.Measure.real (sphereMeasure (n + 1 + n + 1)) univ

/-! ## The Dirac operator in coordinates -/

section Coordinates

/-- `∂_X` read off the derivative `L` of the coordinates, `Σᵢ eᵢ (L eᵢ)`, in coordinates. -/
private def diracCoordL : (𝔼 →L[ℝ] 𝔠) →L[ℝ] 𝔠 :=
  ∑ i : Fin (n + 1 + n + 1), (𝕄 (𝔈 (ι (standardBasisVector i)))).comp
    (ContinuousLinearMap.apply ℝ 𝔠 (Pi.single i 1))

private theorem diracCoordL_apply (L : 𝔼 →L[ℝ] 𝔠) :
    diracCoordL L = ∑ i, 𝕄 (𝔈 (ι (standardBasisVector i))) (L (Pi.single i 1)) := by
  simp [diracCoordL]

private theorem coord_smoothDirac_eq {f : 𝔼 → ℛ} {L : 𝔼 →L[ℝ] 𝔠} {x : 𝔼}
    (h : HasFDerivAt (cliffordCoordinates f) L x) : 𝔈 (smoothDirac f x) = diracCoordL L := by
  rw [diracCoordL_apply, smoothDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_eq_fderiv i h.differentiableAt, smul_eq_mul]
  change 𝔈 (_ * (𝔈).symm (fderiv ℝ (cliffordCoordinates f) x _)) = _
  rw [h.fderiv, ← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply]

private theorem diracCoordL_comp_mul (L : 𝔼 →L[ℝ] 𝔠) (w : 𝔠) :
    diracCoordL (((𝕄).flip w).comp L) = 𝕄 (diracCoordL L) w := by
  rw [diracCoordL_apply, diracCoordL_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ← cliffordMulCoord_assoc]

end Coordinates

/-! ## The boundary integral of the kernel of `D + μ` -/

section Scalar

variable (D : SmoothDomain (n + 1 + n + 1))

/-- **The boundary integral** `∫_{∂Γ} K_μ(Y − ζ) a(ζ) dσ(ζ)` of the kernel `K_μ` of `D + μ`
(`eigenKernel`). -/
def eigenBoundary (μ : ℝ) (g g' : ℝ → ℝ) (a : 𝔼₂ → ℛ) (Y : 𝔼) : ℛ :=
  (𝔈).symm (∫ ζ, 𝔈 (eigenKernel μ g g' (Y - 𝔢 ζ) * a ζ) ∂D.surfaceMeasure)

variable {D}

/-- **`(D + μ) ∫_{∂Γ} K_μ(· − ζ) a(ζ) dσ(ζ) = 0` off `∂Γ`**, for `a` continuous on `∂Γ`: the kernel is
differentiated under the integral sign and `D K_μ = −μ K_μ` off the origin. -/
theorem eigenBoundary_spec {μ : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧
      HasDerivAt g' (-(((n + 1 + n : ℕ) : ℝ) / r) * g' r - μ ^ 2 * g r) r)
    {a : 𝔼₂ → ℛ} (ha : ContinuousOn (fun ζ => 𝔈 (a ζ)) D.boundary) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    DifferentiableAt ℝ (cliffordCoordinates (eigenBoundary D μ g g' a)) Y ∧
      smoothDirac (eigenBoundary D μ g g' a) Y + μ • eigenBoundary D μ g g' a Y = 0 := by
  set E : 𝔼 → 𝔠 := cliffordCoordinates (eigenKernel (n := n + 1 + n) μ g g') with hEdef
  set K : 𝔼 × 𝔼₂ → 𝔠 := fun q => E (q.1 - 𝔢 q.2) with hKdef
  set W : Set (𝔼 × 𝔼₂) := {q | q.1 - 𝔢 q.2 ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun (by fun_prop) continuous_const
  have hE : ContDiffOn ℝ 1 E {y | y ≠ 0} := cliffordContDiffOn_eigenKernel_ne hd
  have hφ : ContDiff ℝ 1 (fun q : 𝔼 × 𝔼₂ => q.1 - 𝔢 q.2) :=
    contDiff_fst.sub ((𝔢).contDiff.comp contDiff_snd)
  have hK : ContDiffOn ℝ 1 K W := hE.comp hφ.contDiffOn fun q hq => hq
  set w : 𝔼₂ → 𝔠 := D.boundary.indicator fun ζ => 𝔈 (a ζ) with hwdef
  have hw : Integrable w D.surfaceMeasure :=
    (integrable_indicator_iff D.isClosed_boundary.measurableSet).2
      (ha.integrableOn_compact D.isCompact_boundary)
  have hwS : ∀ ζ ∉ D.boundary, w ζ = 0 := fun ζ hζ => indicator_of_notMem hζ _
  have hU : IsOpen (domainBoundary D)ᶜ := (isClosed_domainBoundary D).isOpen_compl
  have hUW : ∀ x ∈ (domainBoundary D)ᶜ, ∀ ζ ∈ D.boundary, (x, ζ) ∈ W := fun x hx ζ hζ h =>
    hx (by
      have h' : x = 𝔢 ζ := sub_eq_zero.1 h
      rw [h']; exact (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)
  have hFe : cliffordCoordinates (eigenBoundary D μ g g' a) =
      fun x => ∫ ζ, 𝕄 (K (x, ζ)) (w ζ) ∂D.surfaceMeasure := funext fun x => by
    rw [cliffordCoordinates_apply, eigenBoundary, LinearEquiv.apply_symm_apply]
    refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    simp only [hKdef, hEdef, hwdef, indicator_of_mem hζ, cliffordCoordinates_apply,
      cliffordMulCoord_apply]
  obtain ⟨hint, hD⟩ := hasFDerivAt_integral_clm_apply_of_contDiffOn_one hW hK
    D.isCompact_boundary hw hwS 𝕄 hU hUW hY
  rw [← hFe] at hD
  refine ⟨hD.differentiableAt, (𝔈).injective ?_⟩
  have hpt : ∀ ζ, diracCoordL (((𝕄).flip (w ζ)).comp ((fderiv ℝ K (Y, ζ)).comp
      (ContinuousLinearMap.inl ℝ 𝔼 𝔼₂))) = (-μ) • 𝕄 (K (Y, ζ)) (w ζ) := fun ζ => by
    rw [diracCoordL_comp_mul]
    by_cases hζ : ζ ∈ D.boundary
    · have hz : Y - 𝔢 ζ ≠ 0 := hUW Y hY ζ hζ
      have hEd : DifferentiableAt ℝ E (Y - 𝔢 ζ) :=
        (hE.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
      have hφd : HasFDerivAt (fun q : 𝔼 × 𝔼₂ => q.1 - 𝔢 q.2)
          (ContinuousLinearMap.fst ℝ 𝔼 𝔼₂ - (𝔢 : 𝔼₂ →L[ℝ] 𝔼).comp
            (ContinuousLinearMap.snd ℝ 𝔼 𝔼₂)) (Y, ζ) :=
        hasFDerivAt_fst.sub ((𝔢 : 𝔼₂ →L[ℝ] 𝔼).hasFDerivAt.comp (Y, ζ) hasFDerivAt_snd)
      have hKd : HasFDerivAt K ((fderiv ℝ E (Y - 𝔢 ζ)).comp
          (ContinuousLinearMap.fst ℝ 𝔼 𝔼₂ - (𝔢 : 𝔼₂ →L[ℝ] 𝔼).comp
            (ContinuousLinearMap.snd ℝ 𝔼 𝔼₂))) (Y, ζ) :=
        HasFDerivAt.comp (x := (Y, ζ)) (g := E) (f := fun q : 𝔼 × 𝔼₂ => q.1 - 𝔢 q.2)
          hEd.hasFDerivAt hφd
      have hcomp : (fderiv ℝ K (Y, ζ)).comp (ContinuousLinearMap.inl ℝ 𝔼 𝔼₂) =
          fderiv ℝ E (Y - 𝔢 ζ) := by
        rw [hKd.fderiv]; ext v; simp
      have hr := hd (euclideanNorm (Y - 𝔢 ζ)) (euclideanNorm_pos_of_ne_zero hz)
      have hDE := smoothDirac_eigenKernel hz hr.1 hr.2 hEd
      rw [hcomp, ← coord_smoothDirac_eq hEd.hasFDerivAt, hDE, map_neg, map_smul, neg_smul,
        map_neg, map_smul, neg_apply, smul_apply]
      rfl
    · simp [hwS ζ hζ]
  rw [map_add, map_zero, map_smul, coord_smoothDirac_eq hD,
    ← ContinuousLinearMap.integral_comp_comm _ hint]
  simp only [hpt, integral_smul, ← cliffordCoordinates_apply, hFe]
  rw [neg_smul, neg_add_cancel]

end Scalar

/-! ## The parts of `C^K_Γ` -/

section Parts

variable {D : SmoothDomain (n + 1 + n + 1)} {k : ℝ} {p : (ℝ → ℝ) × (ℝ → ℝ)}

variable (D k p) in
/-- **`∫_{∂Γ} E'_k(ζ − Y) b(ζ) dσ(ζ)`** for a `ℂ_{2n}`-valued density `b`. -/
def helmBoundaryC (b : 𝔼₂ → 𝔸) (Y : 𝔼) : 𝔸 :=
  hIntegral D fun ζ => (1 : ℂ) ⊗ₜ helmFundReflOf n k p (𝔢 ζ - Y) * b ζ

variable (D k p) in
/-- **`∫_{∂Γ} E'|_k(ζ − Y) b(ζ) dσ(ζ)`**, `E'|_k = s_J E'_k s̄_J`. -/
def helmBoundaryCJ (b : 𝔼₂ → 𝔸) (Y : 𝔼) : 𝔸 :=
  hIntegral D fun ζ => (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) * b ζ

private theorem helmFundReflOf_eq (Y : 𝔼) (ζ : 𝔼₂) :
    helmFundReflOf n k p (𝔢 ζ - Y) = (-σₕ⁻¹) • eigenKernel k p.1 p.2 (Y - 𝔢 ζ) := by
  rw [helmFundReflOf, show 𝔢 ζ - Y = -(Y - 𝔢 ζ) by abel, eigenKernel_neg, neg_neg, smul_neg,
    neg_smul]

/-- The real part of `∫_{∂Γ} E'_k(ζ − ·) b dσ` is the scalar boundary integral of `−σ⁻¹ Re b`. -/
private theorem reF_helmBoundaryC (b : 𝔼₂ → 𝔸) :
    reF (helmBoundaryC D k p b) = eigenBoundary D k p.1 p.2 fun ζ => (-σₕ⁻¹) • complexifyRe (b ζ) := by
  funext Y
  simp only [reF, helmBoundaryC, hIntegral, complexifyRe_cplx, eigenBoundary]
  congr 2; funext ζ
  rw [one_tmul_mul_eq_cplx, complexifyRe_cplx, helmFundReflOf_eq, smul_mul_assoc, mul_smul_comm]

private theorem imF_helmBoundaryC (b : 𝔼₂ → 𝔸) :
    imF (helmBoundaryC D k p b) = eigenBoundary D k p.1 p.2 fun ζ => (-σₕ⁻¹) • complexifyIm (b ζ) := by
  funext Y
  simp only [imF, helmBoundaryC, hIntegral, complexifyIm_cplx, eigenBoundary]
  congr 2; funext ζ
  rw [one_tmul_mul_eq_cplx, complexifyIm_cplx, helmFundReflOf_eq, smul_mul_assoc, mul_smul_comm]

private theorem spinAd_eigenBoundary (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1)))
    (a : 𝔼₂ → ℛ) (Y : 𝔼) :
    spinAd s (eigenBoundary D k p.1 p.2 a Y) =
      (𝔈).symm (∫ ζ, 𝔈 (spinAd s (eigenKernel k p.1 p.2 (Y - 𝔢 ζ)) * spinAd s (a ζ))
        ∂D.surfaceMeasure) := by
  apply (𝔈).injective
  rw [eigenBoundary, LinearEquiv.apply_symm_apply, ← spinAdCoord_apply,
    LinearEquiv.apply_symm_apply, ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [spinAdCoord_apply, spinAd_mul]

private theorem reF_helmBoundaryCJ (b : 𝔼₂ → 𝔸) :
    reF (helmBoundaryCJ D k p b) = fun Y => spinAd (sJSpin n) (eigenBoundary D k p.1 p.2
      (fun ζ => (-σₕ⁻¹) • spinAd (star (sJSpin n)) (complexifyRe (b ζ))) Y) := by
  funext Y
  rw [spinAd_eigenBoundary]
  simp only [reF, helmBoundaryCJ, hIntegral, complexifyRe_cplx]
  congr 2; funext ζ
  rw [one_tmul_mul_eq_cplx, complexifyRe_cplx, helmFundReflOf_eq, map_smul, map_smul,
    spinAd_spinAd_star, smul_mul_assoc, mul_smul_comm]

private theorem imF_helmBoundaryCJ (b : 𝔼₂ → 𝔸) :
    imF (helmBoundaryCJ D k p b) = fun Y => spinAd (sJSpin n) (eigenBoundary D k p.1 p.2
      (fun ζ => (-σₕ⁻¹) • spinAd (star (sJSpin n)) (complexifyIm (b ζ))) Y) := by
  funext Y
  rw [spinAd_eigenBoundary]
  simp only [imF, helmBoundaryCJ, hIntegral, complexifyIm_cplx]
  congr 2; funext ζ
  rw [one_tmul_mul_eq_cplx, complexifyIm_cplx, helmFundReflOf_eq, map_smul, map_smul,
    spinAd_spinAd_star, smul_mul_assoc, mul_smul_comm]

private theorem ofReal_smul_eq_cplx (r : ℝ) (x : 𝔸) :
    (r : ℂ) • x = cplx (r • complexifyRe x) (r • complexifyIm x) := by
  conv_lhs => rw [eq_cplx x]
  rw [smul_cplx]; simp

/-- **`(∂_X + k) ∫_{∂Γ} E'_k(ζ − ·) b dσ = 0` off `∂Γ`**, for `b` continuous on `∂Γ`. -/
theorem helmBoundaryC_spec (hp : IsHelmProfile n k p) {b : 𝔼₂ → 𝔸} (hb : CCont D.boundary b)
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    PartsDifferentiableAt (helmBoundaryC D k p b) Y ∧
      cDirac (helmBoundaryC D k p b) Y + (k : ℂ) • helmBoundaryC D k p b Y = 0 := by
  have c₁ : ContinuousOn (fun ζ => 𝔈 ((-σₕ⁻¹) • complexifyRe (b ζ))) D.boundary :=
    (hb.1.const_smul (-σₕ⁻¹)).congr fun ζ _ => by simp [reF]
  have c₂ : ContinuousOn (fun ζ => 𝔈 ((-σₕ⁻¹) • complexifyIm (b ζ))) D.boundary :=
    (hb.2.const_smul (-σₕ⁻¹)).congr fun ζ _ => by simp [imF]
  obtain ⟨d₁, e₁⟩ := eigenBoundary_spec hp.1 c₁ hY
  obtain ⟨d₂, e₂⟩ := eigenBoundary_spec hp.1 c₂ hY
  have eR := reF_helmBoundaryC (D := D) (k := k) (p := p) b
  have eI := imF_helmBoundaryC (D := D) (k := k) (p := p) b
  refine ⟨⟨eR ▸ d₁, eI ▸ d₂⟩, ?_⟩
  rw [cDirac, eR, eI, ofReal_smul_eq_cplx, cplx_add_cplx, cplx_eq_zero_iff]
  constructor
  · rw [show complexifyRe (helmBoundaryC D k p b Y) = reF (helmBoundaryC D k p b) Y from rfl,
      eR]; exact e₁
  · rw [show complexifyIm (helmBoundaryC D k p b Y) = imF (helmBoundaryC D k p b) Y from rfl,
      eI]; exact e₂

private theorem rotDirac_spinAd_eigenBoundary (hp : IsHelmProfile n k p) {a : 𝔼₂ → ℛ}
    (ha : ContinuousOn (fun ζ => 𝔈 (a ζ)) D.boundary) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    DifferentiableAt ℝ (cliffordCoordinates fun Y => spinAd (sJSpin n)
        (eigenBoundary D k p.1 p.2 a Y)) Y ∧
      rotDirac (sJSpin n) (fun Y => spinAd (sJSpin n) (eigenBoundary D k p.1 p.2 a Y)) Y +
        k • spinAd (sJSpin n) (eigenBoundary D k p.1 p.2 a Y) = 0 := by
  obtain ⟨d, e⟩ := eigenBoundary_spec hp.1 ha hY
  refine ⟨?_, ?_⟩
  · rw [cliffordCoordinates_spinAd]
    exact (spinAdCoord _).differentiableAt.comp Y d
  · have hf : (fun y => spinAd (star (sJSpin n)) (spinAd (sJSpin n)
        (eigenBoundary D k p.1 p.2 a y))) = eigenBoundary D k p.1 p.2 a :=
      funext fun y => spinAd_star_spinAd _ _
    rw [rotDirac, hf, ← map_smul, ← map_add, e, map_zero]

/-- **`(∂_{X|} + k) ∫_{∂Γ} E'|_k(ζ − ·) b dσ = 0` off `∂Γ`**, for `b` continuous on `∂Γ`. -/
theorem helmBoundaryCJ_spec (hp : IsHelmProfile n k p) {b : 𝔼₂ → 𝔸} (hb : CCont D.boundary b)
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    PartsDifferentiableAt (helmBoundaryCJ D k p b) Y ∧
      cDiracJ (helmBoundaryCJ D k p b) Y + (k : ℂ) • helmBoundaryCJ D k p b Y = 0 := by
  have c₁ : ContinuousOn (fun ζ => 𝔈 ((-σₕ⁻¹) • spinAd (star (sJSpin n)) (complexifyRe (b ζ))))
      D.boundary :=
    ((continuousOn_coord_spinAd (star (sJSpin n)) hb.1).const_smul (-σₕ⁻¹)).congr fun ζ _ => by simp [reF]
  have c₂ : ContinuousOn (fun ζ => 𝔈 ((-σₕ⁻¹) • spinAd (star (sJSpin n)) (complexifyIm (b ζ))))
      D.boundary :=
    ((continuousOn_coord_spinAd (star (sJSpin n)) hb.2).const_smul (-σₕ⁻¹)).congr fun ζ _ => by simp [imF]
  obtain ⟨d₁, e₁⟩ := rotDirac_spinAd_eigenBoundary hp c₁ hY
  obtain ⟨d₂, e₂⟩ := rotDirac_spinAd_eigenBoundary hp c₂ hY
  have eR := reF_helmBoundaryCJ (D := D) (k := k) (p := p) b
  have eI := imF_helmBoundaryCJ (D := D) (k := k) (p := p) b
  refine ⟨⟨eR ▸ d₁, eI ▸ d₂⟩, ?_⟩
  rw [cDiracJ, eR, eI, ofReal_smul_eq_cplx, cplx_add_cplx, cplx_eq_zero_iff]
  constructor
  · rw [show complexifyRe (helmBoundaryCJ D k p b Y) = reF (helmBoundaryCJ D k p b) Y from rfl,
      eR]; exact e₁
  · rw [show complexifyIm (helmBoundaryCJ D k p b Y) = imF (helmBoundaryCJ D k p b) Y from rfl,
      eI]; exact e₂

end Parts

/-! ## Null solutions of `𝒟^𝒦` -/

section NullSolutions

variable {D : SmoothDomain (n + 1 + n + 1)} {k : ℝ} {p : (ℝ → ℝ) × (ℝ → ℝ)}

private theorem cCont_tmul_helmFundRefl (hp : IsHelmProfile n k p) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) {b : 𝔼₂ → 𝔸} (hb : CCont D.boundary b) :
    CCont D.boundary (fun ζ => (1 : ℂ) ⊗ₜ helmFundReflOf n k p (𝔢 ζ - Y) * b ζ) ∧
      CCont D.boundary
        (fun ζ => (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) * b ζ) :=
  ⟨(CCont.real (continuousOn_coord_helmFundRefl_trace D k hp hY)).mul hb,
    (CCont.real (continuousOn_coord_spinAd _
      (continuousOn_coord_helmFundRefl_trace D k hp hY))).mul hb⟩

private theorem cCont_normal_mul {g : 𝔼₂ → 𝔸} (hg : CCont D.boundary g) :
    CCont D.boundary (fun ζ => (1 : ℂ) ⊗ₜ cliffordNormal D ζ * g ζ) ∧
      CCont D.boundary (fun ζ => (1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ * g ζ) :=
  ⟨(CCont.real (continuousOn_coord_cliffordNormal D)).mul hg,
    (CCont.real (continuousOn_coord_spinAd _ (continuousOn_coord_cliffordNormal D))).mul hg⟩

variable (D) in
/-- The densities `ν (g₁ − g₂)` and `ν| (g₁ + g₂)` of the two parts of `C^K_Γ[G₁₂]`. -/
def helmDensities (g₁ g₂ : 𝔼₂ → 𝔸) : (𝔼₂ → 𝔸) × (𝔼₂ → 𝔸) :=
  (fun ζ => (1 : ℂ) ⊗ₜ cliffordNormal D ζ * (g₁ ζ - g₂ ζ),
    fun ζ => (1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ * (g₁ ζ + g₂ ζ))

private theorem helmMatrixIntegrand_parts (Y : 𝔼) (ζ : 𝔼₂) (a b : 𝔸) :
    circMul (circMul (-helmKernelOf n k p (Y - 𝔢 ζ), -helmKernelStarOf n k p (Y - 𝔢 ζ))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (a, b) =
      ((hermConst n / 2) • ((1 : ℂ) ⊗ₜ helmFundReflOf n k p (𝔢 ζ - Y) *
          ((1 : ℂ) ⊗ₜ cliffordNormal D ζ * (a - b)) +
        (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) *
          ((1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ * (a + b))),
       (hermConst n / 2) • (-((1 : ℂ) ⊗ₜ helmFundReflOf n k p (𝔢 ζ - Y) *
          ((1 : ℂ) ⊗ₜ cliffordNormal D ζ * (a - b))) +
        (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) *
          ((1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ * (a + b)))) := by
  rw [helmMatrixIntegrand_eq]
  simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_sub, mul_add]

/-- **The first row of `C^K_Γ[G₁₂]` through its parts**: off `∂Γ`, for continuous densities,
`C^K_Γ[G₁₂] = ½c (A + B, −A + B)` with `A = ∫ E'_k(ζ − ·) ν (g₁ − g₂) dσ` and
`B = ∫ E'|_k(ζ − ·) ν| (g₁ + g₂) dσ`. -/
theorem helmMatrixCauchyOf_eq (hp : IsHelmProfile n k p) {g₁ g₂ : 𝔼₂ → 𝔸}
    (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    helmMatrixCauchyOf n D k p g₁ g₂ Y =
      ((hermConst n / 2) • (helmBoundaryC D k p (helmDensities D g₁ g₂).1 Y +
          helmBoundaryCJ D k p (helmDensities D g₁ g₂).2 Y),
        (hermConst n / 2) • (-helmBoundaryC D k p (helmDensities D g₁ g₂).1 Y +
          helmBoundaryCJ D k p (helmDensities D g₁ g₂).2 Y)) := by
  have hA := (cCont_tmul_helmFundRefl hp hY (cCont_normal_mul (hg₁.sub hg₂)).1).1.cInt_surface
  have hB := (cCont_tmul_helmFundRefl hp hY (cCont_normal_mul (hg₁.add hg₂)).2).2.cInt_surface
  simp only [helmMatrixCauchyOf, helmMatrixIntegrand_parts, helmBoundaryC, helmBoundaryCJ,
    helmDensities, hIntegral_eq_cInt]
  rw [cInt_smul _ (hA.add hB), cInt_add hA hB, cInt_smul _ (hA.neg.add hB), cInt_add hA.neg hB,
    cInt_neg]

private theorem smoothDirac_congr' {f g : 𝔼 → ℛ} {Y : 𝔼} (h : f =ᶠ[𝓝 Y] g) :
    smoothDirac f Y = smoothDirac g Y := by
  simp only [smoothDirac]
  exact Finset.sum_congr rfl fun i _ => by rw [smoothPartial_congr_of_eventuallyEq i h]

theorem cDirac_congr {F G : 𝔼 → 𝔸} {Y : 𝔼} (h : F =ᶠ[𝓝 Y] G) :
    cDirac F Y = cDirac G Y ∧ cDiracJ F Y = cDiracJ G Y ∧
      (PartsDifferentiableAt F Y ↔ PartsDifferentiableAt G Y) := by
  have h₁ : reF F =ᶠ[𝓝 Y] reF G := h.fun_comp complexifyRe
  have h₂ : imF F =ᶠ[𝓝 Y] imF G := h.fun_comp complexifyIm
  have hr : ∀ {f g : 𝔼 → ℛ}, f =ᶠ[𝓝 Y] g → rotDirac (sJSpin n) f Y = rotDirac (sJSpin n) g Y :=
    fun {f g} hfg => by
      simp only [rotDirac]
      rw [smoothDirac_congr' (f := fun y => spinAd (star (sJSpin n)) (f y))
        (g := fun y => spinAd (star (sJSpin n)) (g y)) (hfg.mono fun y hy => congrArg _ hy)]
  refine ⟨by simp only [cDirac, smoothDirac_congr' h₁, smoothDirac_congr' h₂],
    by simp only [cDiracJ, hr h₁, hr h₂], ?_⟩
  have c₁ : cliffordCoordinates (reF F) =ᶠ[𝓝 Y] cliffordCoordinates (reF G) :=
    h₁.fun_comp (𝔈)
  have c₂ : cliffordCoordinates (imF F) =ᶠ[𝓝 Y] cliffordCoordinates (imF G) :=
    h₂.fun_comp (𝔈)
  simp only [PartsDifferentiableAt, c₁.differentiableAt_iff, c₂.differentiableAt_iff]

/-- **[ABBDeSS12b, §4]: `C^K_Γ[G₁₂]` is a null solution of `𝒟^𝒦` off `∂Γ`**, for every profile with
the singular specification and continuous densities, in the form of the system
`(∂_X + k)(g₁ − g₂) = 0 = (∂_{X|} + k)(g₁ + g₂)` for its first row, whose parts are differentiable. -/
private theorem helmMatrixCauchyOf_spec (hp : IsHelmProfile n k p) {g₁ g₂ : 𝔼₂ → 𝔸}
    (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    PartsDifferentiableAt (fun Y => (helmMatrixCauchyOf n D k p g₁ g₂ Y).1) Y ∧
      PartsDifferentiableAt (fun Y => (helmMatrixCauchyOf n D k p g₁ g₂ Y).2) Y ∧
      (cDirac (fun Y => (helmMatrixCauchyOf n D k p g₁ g₂ Y).1) Y +
          (k : ℂ) • (helmMatrixCauchyOf n D k p g₁ g₂ Y).1) -
        (cDirac (fun Y => (helmMatrixCauchyOf n D k p g₁ g₂ Y).2) Y +
          (k : ℂ) • (helmMatrixCauchyOf n D k p g₁ g₂ Y).2) = 0 ∧
      (cDiracJ (fun Y => (helmMatrixCauchyOf n D k p g₁ g₂ Y).1) Y +
          (k : ℂ) • (helmMatrixCauchyOf n D k p g₁ g₂ Y).1) +
        (cDiracJ (fun Y => (helmMatrixCauchyOf n D k p g₁ g₂ Y).2) Y +
          (k : ℂ) • (helmMatrixCauchyOf n D k p g₁ g₂ Y).2) = 0 := by
  set A := helmBoundaryC D k p (helmDensities D g₁ g₂).1
  set B := helmBoundaryCJ D k p (helmDensities D g₁ g₂).2
  set c := hermConst n / 2
  have hev : ∀ᶠ y in 𝓝 Y, helmMatrixCauchyOf n D k p g₁ g₂ y =
      (c • (A y + B y), c • (-A y + B y)) := by
    filter_upwards [(isClosed_domainBoundary D).isOpen_compl.mem_nhds hY] with y hy
    exact helmMatrixCauchyOf_eq hp hg₁ hg₂ hy
  have h₁ : (fun y => (helmMatrixCauchyOf n D k p g₁ g₂ y).1) =ᶠ[𝓝 Y]
      fun y => c • A y + c • B y := hev.mono fun y hy => by simp only [hy, smul_add]
  have h₂ : (fun y => (helmMatrixCauchyOf n D k p g₁ g₂ y).2) =ᶠ[𝓝 Y]
      fun y => (-c) • A y + c • B y := hev.mono fun y hy => by
    simp only [hy, smul_add, smul_neg, neg_smul]
  obtain ⟨dA, eA⟩ : PartsDifferentiableAt A Y ∧ cDirac A Y + (k : ℂ) • A Y = 0 :=
    helmBoundaryC_spec hp (cCont_normal_mul (hg₁.sub hg₂)).1 hY
  obtain ⟨dB, eB⟩ : PartsDifferentiableAt B Y ∧ cDiracJ B Y + (k : ℂ) • B Y = 0 :=
    helmBoundaryCJ_spec hp (cCont_normal_mul (hg₁.add hg₂)).2 hY
  obtain ⟨k₁, j₁, p₁⟩ := cDirac_congr h₁
  obtain ⟨k₂, j₂, p₂⟩ := cDirac_congr h₂
  have v₁ : (helmMatrixCauchyOf n D k p g₁ g₂ Y).1 = c • A Y + c • B Y := h₁.eq_of_nhds
  have v₂ : (helmMatrixCauchyOf n D k p g₁ g₂ Y).2 = (-c) • A Y + c • B Y := h₂.eq_of_nhds
  refine ⟨p₁.2 (dA.smul_add dB c c), p₂.2 (dA.smul_add dB (-c) c), ?_, ?_⟩
  · rw [k₁, k₂, v₁, v₂, cDirac_smul_add (F := A) (G := B) dA dB,
      cDirac_smul_add (F := A) (G := B) dA dB]
    linear_combination (norm := module) (2 * c) • eA
  · rw [j₁, j₂, v₁, v₂, cDiracJ_smul_add (F := A) (G := B) dA dB,
      cDiracJ_smul_add (F := A) (G := B) dA dB]
    linear_combination (norm := module) (2 * c) • eB

/-- **[ABBDeSS12b, §4]: `C^K_Γ[G₁₂]` is Helmholtz H-monogenic off `∂Γ`**, for every profile with the
singular specification and continuous densities. -/
theorem isHelmholtzHMonogenicAt_helmMatrixCauchyOf (hp : IsHelmProfile n k p) {g₁ g₂ : 𝔼₂ → 𝔸}
    (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    IsHelmholtzHMonogenicAt k (fun Y => (helmMatrixCauchyOf n D k p g₁ g₂ Y).1)
      (fun Y => (helmMatrixCauchyOf n D k p g₁ g₂ Y).2) Y := by
  obtain ⟨-, -, h₁, h₂⟩ := helmMatrixCauchyOf_spec hp hg₁ hg₂ hY
  exact (isHelmholtzHMonogenicAt_iff _ _ _ _).2 ⟨h₁, h₂⟩

private theorem cInt_helmMatrixIntegrand (hp : IsHelmProfile n k p) {g₁ g₂ : 𝔼₂ → 𝔸}
    (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    CInt D.surfaceMeasure (fun ζ => (circMul (circMul (-helmKernelOf n k p (Y - 𝔢 ζ),
      -helmKernelStarOf n k p (Y - 𝔢 ζ)) (hermSurface D ζ, -hermSurfaceDagger D ζ))
        (g₁ ζ, g₂ ζ)).1) ∧
    CInt D.surfaceMeasure (fun ζ => (circMul (circMul (-helmKernelOf n k p (Y - 𝔢 ζ),
      -helmKernelStarOf n k p (Y - 𝔢 ζ)) (hermSurface D ζ, -hermSurfaceDagger D ζ))
        (g₁ ζ, g₂ ζ)).2) := by
  have hA := (cCont_tmul_helmFundRefl hp hY (cCont_normal_mul (hg₁.sub hg₂)).1).1.cInt_surface
  have hB := (cCont_tmul_helmFundRefl hp hY (cCont_normal_mul (hg₁.add hg₂)).2).2.cInt_surface
  simp only [helmMatrixIntegrand_parts]
  exact ⟨(hA.add hB).smul _, (hA.neg.add hB).smul _⟩

/-- **The outgoing `C^K_Γ` as a combination**: `C^K_Γ = (1 − i) C^{re}_Γ + i C^{re+im}_Γ` off `∂Γ`, for
continuous densities, `k ≠ 0`. -/
theorem helmMatrixCauchyOut_eq_comb (hk : k ≠ 0) {g₁ g₂ : 𝔼₂ → 𝔸}
    (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    helmMatrixCauchyOut n D k g₁ g₂ Y =
      (1 - Complex.I) • helmMatrixCauchyOf n D k (helmProfileRe n k) g₁ g₂ Y +
        Complex.I • helmMatrixCauchyOf n D k (helmProfileReIm n k) g₁ g₂ Y := by
  obtain ⟨a₁, a₂⟩ := cInt_helmMatrixIntegrand (isHelmProfile_helmProfileRe (n := n) hk) hg₁ hg₂ hY
  obtain ⟨b₁, b₂⟩ := cInt_helmMatrixIntegrand (isHelmProfile_helmProfileReIm (n := n) hk) hg₁ hg₂ hY
  have hK : ∀ x : 𝔼, ((-helmKernelOut n k x, -helmKernelStarOut n k x) : 𝔸 × 𝔸) =
      (1 - Complex.I) • (-helmKernelOf n k (helmProfileRe n k) x,
          -helmKernelStarOf n k (helmProfileRe n k) x) +
        Complex.I • (-helmKernelOf n k (helmProfileReIm n k) x,
          -helmKernelStarOf n k (helmProfileReIm n k) x) := fun x => by
    rw [helmKernelOut, helmKernelStarOut, helmKernelOf_im, helmKernelStarOf_im]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_mk, Prod.mk_add_mk] <;> module
  simp only [helmMatrixCauchyOut, helmMatrixCauchyOf, hK, circMul_smul_add, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hIntegral_eq_cInt]
  rw [cInt_add (a₁.smul _) (b₁.smul _), cInt_smul _ a₁, cInt_smul _ b₁,
    cInt_add (a₂.smul _) (b₂.smul _), cInt_smul _ a₂, cInt_smul _ b₂]
  rfl

/-- **[ABBDeSS12b, §4]: the outgoing `C^K_Γ[G₁₂]` is Helmholtz H-monogenic off `∂Γ`**, for continuous
(in particular `ν`-Hölder) densities, `k ≠ 0`. -/
theorem isHelmholtzHMonogenicAt_helmMatrixCauchyOut (hk : k ≠ 0) {g₁ g₂ : 𝔼₂ → 𝔸}
    (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    IsHelmholtzHMonogenicAt k (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).1)
      (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).2) Y := by
  set F := helmMatrixCauchyOf n D k (helmProfileRe n k) g₁ g₂
  set G := helmMatrixCauchyOf n D k (helmProfileReIm n k) g₁ g₂
  obtain ⟨dF₁, dF₂, eF₁, eF₂⟩ :=
    helmMatrixCauchyOf_spec (isHelmProfile_helmProfileRe (n := n) hk) hg₁ hg₂ hY
  obtain ⟨dG₁, dG₂, eG₁, eG₂⟩ :=
    helmMatrixCauchyOf_spec (isHelmProfile_helmProfileReIm (n := n) hk) hg₁ hg₂ hY
  have hev : ∀ᶠ y in 𝓝 Y, helmMatrixCauchyOut n D k g₁ g₂ y =
      (1 - Complex.I) • F y + Complex.I • G y := by
    filter_upwards [(isClosed_domainBoundary D).isOpen_compl.mem_nhds hY] with y hy
    exact helmMatrixCauchyOut_eq_comb hk hg₁ hg₂ hy
  have h₁ : (fun y => (helmMatrixCauchyOut n D k g₁ g₂ y).1) =ᶠ[𝓝 Y]
      fun y => (1 - Complex.I) • (F y).1 + Complex.I • (G y).1 :=
    hev.mono fun y hy => by simp only [hy, Prod.fst_add, Prod.smul_fst]
  have h₂ : (fun y => (helmMatrixCauchyOut n D k g₁ g₂ y).2) =ᶠ[𝓝 Y]
      fun y => (1 - Complex.I) • (F y).2 + Complex.I • (G y).2 :=
    hev.mono fun y hy => by simp only [hy, Prod.snd_add, Prod.smul_snd]
  obtain ⟨k₁, j₁, -⟩ := cDirac_congr h₁
  obtain ⟨k₂, j₂, -⟩ := cDirac_congr h₂
  have v₁ := h₁.eq_of_nhds
  have v₂ := h₂.eq_of_nhds
  refine (isHelmholtzHMonogenicAt_iff _ _ _ _).2 ⟨?_, ?_⟩
  · rw [k₁, k₂, v₁, v₂, cDirac_smul_add (F := fun y => (F y).1) (G := fun y => (G y).1) dF₁ dG₁,
      cDirac_smul_add (F := fun y => (F y).2) (G := fun y => (G y).2) dF₂ dG₂]
    linear_combination (norm := module) (1 - Complex.I) • eF₁ + Complex.I • eG₁
  · rw [j₁, j₂, v₁, v₂, cDiracJ_smul_add (F := fun y => (F y).1) (G := fun y => (G y).1) dF₁ dG₁,
      cDiracJ_smul_add (F := fun y => (F y).2) (G := fun y => (G y).2) dF₂ dG₂]
    linear_combination (norm := module) (1 - Complex.I) • eF₂ + Complex.I • eG₂

end NullSolutions

/-! ## Smoothness off `∂Γ` -/

section Smooth

variable {D : SmoothDomain (n + 1 + n + 1)} {k : ℝ} {p : (ℝ → ℝ) × (ℝ → ℝ)}

/-- **The scalar boundary integral of the kernel of `D + μ` is `C^∞` off `∂Γ`**, for `a` continuous
on `∂Γ`: the kernel is `C^∞` off the origin (`contDiffOn_cliffordCoordinates_eigenKernel`) and is
differentiated under the integral sign to every order (`contDiffOn_integral_clm_apply`). -/
theorem contDiffOn_eigenBoundary {μ : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧
      HasDerivAt g' (-(((n + 1 + n : ℕ) : ℝ) / r) * g' r - μ ^ 2 * g r) r)
    {a : 𝔼₂ → ℛ} (ha : ContinuousOn (fun ζ => 𝔈 (a ζ)) D.boundary) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (eigenBoundary D μ g g' a)) (domainBoundary D)ᶜ := by
  set E : 𝔼 → 𝔠 := cliffordCoordinates (eigenKernel (n := n + 1 + n) μ g g') with hEdef
  set K : 𝔼 × 𝔼₂ → 𝔠 := fun q => E (q.1 - 𝔢 q.2) with hKdef
  set W : Set (𝔼 × 𝔼₂) := {q | q.1 - 𝔢 q.2 ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun (by fun_prop) continuous_const
  have hE : ContDiffOn ℝ ∞ E {y | y ≠ 0} := contDiffOn_cliffordCoordinates_eigenKernel hd
  have hφ : ContDiff ℝ ∞ (fun q : 𝔼 × 𝔼₂ => q.1 - 𝔢 q.2) :=
    contDiff_fst.sub ((𝔢).contDiff.comp contDiff_snd)
  have hK : ContDiffOn ℝ ∞ K W := hE.comp hφ.contDiffOn fun q hq => hq
  set w : 𝔼₂ → 𝔠 := D.boundary.indicator fun ζ => 𝔈 (a ζ) with hwdef
  have hw : Integrable w D.surfaceMeasure :=
    (integrable_indicator_iff D.isClosed_boundary.measurableSet).2
      (ha.integrableOn_compact D.isCompact_boundary)
  have hwS : ∀ ζ ∉ D.boundary, w ζ = 0 := fun ζ hζ => indicator_of_notMem hζ _
  have hU : IsOpen (domainBoundary D)ᶜ := (isClosed_domainBoundary D).isOpen_compl
  have hUW : ∀ x ∈ (domainBoundary D)ᶜ, ∀ ζ ∈ D.boundary, (x, ζ) ∈ W := fun x hx ζ hζ h =>
    hx (by
      have h' : x = 𝔢 ζ := sub_eq_zero.1 h
      rw [h']; exact (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)
  have hFe : cliffordCoordinates (eigenBoundary D μ g g' a) =
      fun x => ∫ ζ, 𝕄 (K (x, ζ)) (w ζ) ∂D.surfaceMeasure := funext fun x => by
    rw [cliffordCoordinates_apply, eigenBoundary, LinearEquiv.apply_symm_apply]
    refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    simp only [hKdef, hEdef, hwdef, indicator_of_mem hζ, cliffordCoordinates_apply,
      cliffordMulCoord_apply]
  rw [hFe]
  exact contDiffOn_integral_clm_apply hW hK D.isCompact_boundary hw hwS 𝕄 hU hUW

private theorem partsSmoothOn_iff {F : 𝔼 → 𝔸} {U : Set 𝔼} :
    PartsSmoothOn F U ↔ ContDiffOn ℝ ∞ (fun y => 𝔈 (complexifyRe (F y))) U ∧
      ContDiffOn ℝ ∞ (fun y => 𝔈 (complexifyIm (F y))) U := Iff.rfl

theorem PartsSmoothOn.congr {F G : 𝔼 → 𝔸} {U : Set 𝔼} (hG : PartsSmoothOn G U)
    (h : ∀ y ∈ U, F y = G y) : PartsSmoothOn F U :=
  partsSmoothOn_iff.2 ⟨(partsSmoothOn_iff.1 hG).1.congr fun y hy => by rw [h y hy],
    (partsSmoothOn_iff.1 hG).2.congr fun y hy => by rw [h y hy]⟩

theorem PartsSmoothOn.add {F G : 𝔼 → 𝔸} {U : Set 𝔼} (hF : PartsSmoothOn F U)
    (hG : PartsSmoothOn G U) : PartsSmoothOn (fun y => F y + G y) U := by
  obtain ⟨f₁, f₂⟩ := partsSmoothOn_iff.1 hF
  obtain ⟨g₁, g₂⟩ := partsSmoothOn_iff.1 hG
  exact partsSmoothOn_iff.2 ⟨(f₁.add g₁).congr fun y _ => by simp only [map_add],
    (f₂.add g₂).congr fun y _ => by simp only [map_add]⟩

theorem PartsSmoothOn.const_smul {F : 𝔼 → 𝔸} {U : Set 𝔼} (hF : PartsSmoothOn F U) (z : ℂ) :
    PartsSmoothOn (fun y => z • F y) U := by
  obtain ⟨f₁, f₂⟩ := partsSmoothOn_iff.1 hF
  exact partsSmoothOn_iff.2 ⟨((f₁.const_smul z.re).sub (f₂.const_smul z.im)).congr fun y _ => by
      simp only [complexifyRe_smul, map_sub, map_smul],
    ((f₁.const_smul z.im).add (f₂.const_smul z.re)).congr fun y _ => by
      simp only [complexifyIm_smul, map_add, map_smul]; exact add_comm _ _⟩

theorem PartsSmoothOn.neg {F : 𝔼 → 𝔸} {U : Set 𝔼} (hF : PartsSmoothOn F U) :
    PartsSmoothOn (fun y => -F y) U :=
  (hF.const_smul (-1)).congr fun y _ => by rw [neg_one_smul]

private theorem partsSmoothOn_helmBoundaryC (hp : IsHelmProfile n k p) {b : 𝔼₂ → 𝔸}
    (hb : CCont D.boundary b) : PartsSmoothOn (helmBoundaryC D k p b) (domainBoundary D)ᶜ := by
  have c₁ : ContinuousOn (fun ζ => 𝔈 ((-σₕ⁻¹) • complexifyRe (b ζ))) D.boundary :=
    (hb.1.const_smul (-σₕ⁻¹)).congr fun ζ _ => by simp [reF]
  have c₂ : ContinuousOn (fun ζ => 𝔈 ((-σₕ⁻¹) • complexifyIm (b ζ))) D.boundary :=
    (hb.2.const_smul (-σₕ⁻¹)).congr fun ζ _ => by simp [imF]
  exact ⟨reF_helmBoundaryC (D := D) (k := k) (p := p) b ▸ contDiffOn_eigenBoundary hp.1 c₁,
    imF_helmBoundaryC (D := D) (k := k) (p := p) b ▸ contDiffOn_eigenBoundary hp.1 c₂⟩

private theorem partsSmoothOn_helmBoundaryCJ (hp : IsHelmProfile n k p) {b : 𝔼₂ → 𝔸}
    (hb : CCont D.boundary b) : PartsSmoothOn (helmBoundaryCJ D k p b) (domainBoundary D)ᶜ := by
  have c₁ : ContinuousOn (fun ζ => 𝔈 ((-σₕ⁻¹) • spinAd (star (sJSpin n)) (complexifyRe (b ζ))))
      D.boundary :=
    ((continuousOn_coord_spinAd (star (sJSpin n)) hb.1).const_smul (-σₕ⁻¹)).congr fun ζ _ => by
      simp [reF]
  have c₂ : ContinuousOn (fun ζ => 𝔈 ((-σₕ⁻¹) • spinAd (star (sJSpin n)) (complexifyIm (b ζ))))
      D.boundary :=
    ((continuousOn_coord_spinAd (star (sJSpin n)) hb.2).const_smul (-σₕ⁻¹)).congr fun ζ _ => by
      simp [imF]
  refine ⟨?_, ?_⟩
  · rw [reF_helmBoundaryCJ]
    show ContDiffOn ℝ ∞ (cliffordCoordinates _) _
    rw [cliffordCoordinates_spinAd]
    exact (spinAdCoord _).contDiff.comp_contDiffOn (contDiffOn_eigenBoundary hp.1 c₁)
  · rw [imF_helmBoundaryCJ]
    show ContDiffOn ℝ ∞ (cliffordCoordinates _) _
    rw [cliffordCoordinates_spinAd]
    exact (spinAdCoord _).contDiff.comp_contDiffOn (contDiffOn_eigenBoundary hp.1 c₂)

/-- **`C^K_Γ[G₁₂]` is `C^∞` off `∂Γ`**, for every profile with the singular specification and
densities with continuous parts on `∂Γ`: both entries of the first row, both parts. -/
theorem partsSmoothOn_helmMatrixCauchyOf (hp : IsHelmProfile n k p) {g₁ g₂ : 𝔼₂ → 𝔸}
    (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) :
    PartsSmoothOn (fun Y => (helmMatrixCauchyOf n D k p g₁ g₂ Y).1) (domainBoundary D)ᶜ ∧
      PartsSmoothOn (fun Y => (helmMatrixCauchyOf n D k p g₁ g₂ Y).2) (domainBoundary D)ᶜ := by
  have hA := partsSmoothOn_helmBoundaryC hp (cCont_normal_mul (hg₁.sub hg₂)).1
  have hB := partsSmoothOn_helmBoundaryCJ hp (cCont_normal_mul (hg₁.add hg₂)).2
  exact ⟨((hA.add hB).const_smul (hermConst n / 2)).congr fun Y hY => by
      rw [helmMatrixCauchyOf_eq hp hg₁ hg₂ hY]; rfl,
    ((hA.neg.add hB).const_smul (hermConst n / 2)).congr fun Y hY => by
      rw [helmMatrixCauchyOf_eq hp hg₁ hg₂ hY]; rfl⟩

/-- **The outgoing `C^K_Γ[G₁₂]` is `C^∞` off `∂Γ`**, for densities with continuous parts on `∂Γ`,
`k ≠ 0`: both entries of the first row, both parts. -/
theorem partsSmoothOn_helmMatrixCauchyOut (hk : k ≠ 0) {g₁ g₂ : 𝔼₂ → 𝔸}
    (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) :
    PartsSmoothOn (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).1) (domainBoundary D)ᶜ ∧
      PartsSmoothOn (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).2) (domainBoundary D)ᶜ := by
  obtain ⟨F₁, F₂⟩ := partsSmoothOn_helmMatrixCauchyOf (isHelmProfile_helmProfileRe (n := n) hk) hg₁ hg₂
  obtain ⟨G₁, G₂⟩ :=
    partsSmoothOn_helmMatrixCauchyOf (isHelmProfile_helmProfileReIm (n := n) hk) hg₁ hg₂
  exact ⟨((F₁.const_smul (1 - Complex.I)).add (G₁.const_smul Complex.I)).congr fun Y hY => by
      rw [helmMatrixCauchyOut_eq_comb hk hg₁ hg₂ hY]; rfl,
    ((F₂.const_smul (1 - Complex.I)).add (G₂.const_smul Complex.I)).congr fun Y hY => by
      rw [helmMatrixCauchyOut_eq_comb hk hg₁ hg₂ hY]; rfl⟩

end Smooth

/-! ## The weakly singular part `W` -/

section Weak

/-- The size `‖Re a‖ + ‖Im a‖` of `a ∈ ℂ_{2n}`, in coordinates. -/
def cnorm (a : 𝔸) : ℝ := ‖𝔈 (complexifyRe a)‖ + ‖𝔈 (complexifyIm a)‖

theorem cnorm_nonneg (a : 𝔸) : 0 ≤ cnorm a := by unfold cnorm; positivity

theorem cnorm_add_le (a b : 𝔸) : cnorm (a + b) ≤ cnorm a + cnorm b := by
  unfold cnorm
  simp only [map_add]
  linarith [norm_add_le (𝔈 (complexifyRe a)) (𝔈 (complexifyRe b)),
    norm_add_le (𝔈 (complexifyIm a)) (𝔈 (complexifyIm b))]

theorem cnorm_neg (a : 𝔸) : cnorm (-a) = cnorm a := by
  simp only [cnorm, map_neg, norm_neg]

theorem cnorm_cplx (A B : ℛ) : cnorm (cplx A B) = ‖𝔈 A‖ + ‖𝔈 B‖ := by
  simp only [cnorm, complexifyRe_cplx, complexifyIm_cplx]

private theorem cnorm_mul_le (a b : 𝔸) : cnorm (a * b) ≤ ‖𝕄‖ * (cnorm a * cnorm b) := by
  rw [eq_cplx a, eq_cplx b, cplx_mul, cnorm_cplx, cnorm_cplx, cnorm_cplx]
  set ra := complexifyRe a; set ia := complexifyIm a
  set rb := complexifyRe b; set ib := complexifyIm b
  have m₁ := norm_euclideanCliffordCoordinateEquiv_mul_le ra rb
  have m₂ := norm_euclideanCliffordCoordinateEquiv_mul_le ia ib
  have m₃ := norm_euclideanCliffordCoordinateEquiv_mul_le ra ib
  have m₄ := norm_euclideanCliffordCoordinateEquiv_mul_le ia rb
  have s₁ : ‖𝔈 (ra * rb - ia * ib)‖ ≤ ‖𝔈 (ra * rb)‖ + ‖𝔈 (ia * ib)‖ := by
    rw [map_sub]; exact norm_sub_le _ _
  have s₂ : ‖𝔈 (ra * ib + ia * rb)‖ ≤ ‖𝔈 (ra * ib)‖ + ‖𝔈 (ia * rb)‖ := by
    rw [map_add]; exact norm_add_le _ _
  nlinarith

/-- The size of a row of a product of three circulant matrices. -/
theorem cnorm_circMul_le (a s g : 𝔸 × 𝔸) :
    cnorm (circMul (circMul a s) g).1 ≤
        ‖𝕄‖ ^ 2 * ((cnorm a.1 + cnorm a.2) * (cnorm s.1 + cnorm s.2) * (cnorm g.1 + cnorm g.2)) ∧
      cnorm (circMul (circMul a s) g).2 ≤
        ‖𝕄‖ ^ 2 * ((cnorm a.1 + cnorm a.2) * (cnorm s.1 + cnorm s.2) * (cnorm g.1 + cnorm g.2)) := by
  have hM := norm_nonneg 𝕄
  have p : ∀ x y z w : 𝔸, cnorm (x * y + z * w) ≤
      ‖𝕄‖ * (cnorm x * cnorm y + cnorm z * cnorm w) := fun x y z w => by
    have := cnorm_add_le (x * y) (z * w)
    have := cnorm_mul_le x y
    have := cnorm_mul_le z w
    nlinarith
  have na₁ := cnorm_nonneg a.1; have na₂ := cnorm_nonneg a.2
  have ns₁ := cnorm_nonneg s.1; have ns₂ := cnorm_nonneg s.2
  have ng₁ := cnorm_nonneg g.1; have ng₂ := cnorm_nonneg g.2
  have i₁ : cnorm (a.1 * s.1 + a.2 * s.2) ≤ ‖𝕄‖ * ((cnorm a.1 + cnorm a.2) * (cnorm s.1 + cnorm s.2)) :=
    (p _ _ _ _).trans (mul_le_mul_of_nonneg_left (by nlinarith) hM)
  have i₂ : cnorm (a.1 * s.2 + a.2 * s.1) ≤ ‖𝕄‖ * ((cnorm a.1 + cnorm a.2) * (cnorm s.1 + cnorm s.2)) :=
    (p _ _ _ _).trans (mul_le_mul_of_nonneg_left (by nlinarith) hM)
  have j₁ := cnorm_nonneg (a.1 * s.1 + a.2 * s.2)
  have j₂ := cnorm_nonneg (a.1 * s.2 + a.2 * s.1)
  simp only [circMul]
  constructor
  · refine (p _ _ _ _).trans ?_
    have := mul_le_mul_of_nonneg_right i₁ ng₁
    have := mul_le_mul_of_nonneg_right i₂ ng₂
    nlinarith
  · refine (p _ _ _ _).trans ?_
    have := mul_le_mul_of_nonneg_right i₁ ng₂
    have := mul_le_mul_of_nonneg_right i₂ ng₁
    nlinarith

/-- A density with continuous parts is bounded on `∂Γ` in the size `cnorm`. -/
theorem exists_cnorm_le_of_cCont {D : SmoothDomain (n + 1 + n + 1)} {F : 𝔼₂ → 𝔸}
    (hF : CCont D.boundary F) : ∃ B, ∀ ζ ∈ D.boundary, cnorm (F ζ) ≤ B := by
  obtain ⟨B₁, h₁⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hF.1
  obtain ⟨B₂, h₂⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hF.2
  exact ⟨B₁ + B₂, fun ζ hζ => add_le_add (h₁ ζ hζ) (h₂ ζ hζ)⟩

/-- `CCont` is preserved by composition with a continuous map. -/
theorem CCont.comp' {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {F : β → 𝔸}
    {T : Set β} (hF : CCont T F) {f : α → β} {S : Set α} (hf : ContinuousOn f S)
    (hST : MapsTo f S T) : CCont S (fun a => F (f a)) :=
  ⟨hF.1.comp hf hST, hF.2.comp hf hST⟩

/-- **`𝓔*_K − 𝓔†` by its parts**: `𝓔*_K − 𝓔† = cplx((E_re − E) + J E_im, E_im − J(E_re − E))`. -/
theorem helmKernelStarOut_sub_hermKernelDagger (k : ℝ) (x : 𝔼) :
    helmKernelStarOut n k x - hermKernelDagger x =
      cplx ((helmFundOf n k (helmProfileRe n k) x - fundamentalSolution _ x) +
          spinAd (sJSpin n) (helmFundOf n k (helmProfileIm n k) x))
        (helmFundOf n k (helmProfileIm n k) x -
          spinAd (sJSpin n) (helmFundOf n k (helmProfileRe n k) x - fundamentalSolution _ x)) := by
  simp only [helmKernelStarOut, helmKernelStarOf, hermKernelDagger, rotFundamentalSolution, cplx,
    map_sub, TensorProduct.tmul_sub, TensorProduct.tmul_add, smul_sub, smul_smul,
    Complex.I_mul_I, neg_one_smul]
  abel

variable (n) in
/-- **The kernel of the weakly singular part** `−(𝓔_K − 𝓔)`, `−(𝓔*_K − 𝓔†)`, `k ≠ 0`. -/
def helmWeakKernel (k : ℝ) (x : 𝔼) : 𝔸 × 𝔸 :=
  (-(helmKernelOut n k x - hermKernel x), -(helmKernelStarOut n k x - hermKernelDagger x))

/-- **The weak singularity of both entries**: `O(|X|^{2−2n})` near the origin, `n ≥ 2` (the library's
`n ≥ 1`). -/
theorem exists_cnorm_helmWeakKernel_le (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ x : 𝔼, x ≠ 0 → euclideanNorm x ≤ 1 →
      cnorm (helmWeakKernel n k x).1 + cnorm (helmWeakKernel n k x).2 ≤
        C * (euclideanNorm x ^ (2 * n))⁻¹ := by
  obtain ⟨C₁, h₁⟩ := exists_norm_helmFundOf_sub_le hn (isHelmProfile_helmProfileRe (n := n) hk)
  obtain ⟨C₂, h₂⟩ := exists_norm_helmFundOf_im_le (n := n) hn hk
  set S := ‖(spinAdCoord (sJSpin n)).toContinuousLinearMap‖
  have hJ : ∀ a : ℛ, ‖𝔈 (spinAd (sJSpin n) a)‖ ≤ S * ‖𝔈 a‖ := fun a => by
    rw [← spinAdCoord_apply]; exact (spinAdCoord (sJSpin n)).toContinuousLinearMap.le_opNorm _
  have hS : 0 ≤ S := norm_nonneg _
  refine ⟨2 * (1 + S) * (|C₁| + |C₂|), by positivity, fun x hx hx1 => ?_⟩
  set t := (euclideanNorm x ^ (2 * n))⁻¹
  have ht : 0 ≤ t := by positivity
  set a₁ := helmFundOf n k (helmProfileRe n k) x - fundamentalSolution _ x
  set a₂ := helmFundOf n k (helmProfileIm n k) x
  have b₁ : ‖𝔈 a₁‖ ≤ |C₁| * t := (h₁ x hx hx1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht)
  have b₂ : ‖𝔈 a₂‖ ≤ |C₂| * t := (h₂ x hx hx1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht)
  have c₁ := hJ a₁
  have c₂ := hJ a₂
  have n₁ : ‖𝔈 (-a₁ + spinAd (sJSpin n) a₂)‖ ≤ ‖𝔈 a₁‖ + S * ‖𝔈 a₂‖ := by
    rw [map_add, map_neg]; exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
  have n₂ : ‖𝔈 (-spinAd (sJSpin n) a₁ - a₂)‖ ≤ S * ‖𝔈 a₁‖ + ‖𝔈 a₂‖ := by
    rw [map_sub, map_neg]; exact (norm_sub_le _ _).trans (by rw [norm_neg]; linarith)
  have n₃ : ‖𝔈 (a₁ + spinAd (sJSpin n) a₂)‖ ≤ ‖𝔈 a₁‖ + S * ‖𝔈 a₂‖ := by
    rw [map_add]; exact (norm_add_le _ _).trans (by linarith)
  have n₄ : ‖𝔈 (a₂ - spinAd (sJSpin n) a₁)‖ ≤ ‖𝔈 a₂‖ + S * ‖𝔈 a₁‖ := by
    rw [map_sub]; exact (norm_sub_le _ _).trans (by linarith)
  simp only [helmWeakKernel, cnorm_neg, helmKernelOut_sub_hermKernel,
    helmKernelStarOut_sub_hermKernelDagger, cnorm_cplx]
  have e₁ : 0 ≤ ‖𝔈 a₁‖ := norm_nonneg _
  have e₂ : 0 ≤ ‖𝔈 a₂‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left b₁ hS, mul_le_mul_of_nonneg_left b₂ hS,
    mul_nonneg hS (mul_nonneg (abs_nonneg C₁) ht), mul_nonneg hS (mul_nonneg (abs_nonneg C₂) ht),
    mul_nonneg (abs_nonneg C₁) ht, mul_nonneg (abs_nonneg C₂) ht]

private theorem continuousOn_coord_helmFundOf {k : ℝ} {p : (ℝ → ℝ) × (ℝ → ℝ)}
    (hp : IsHelmProfile n k p) :
    ContinuousOn (fun x => 𝔈 (helmFundOf n k p x)) {x | x ≠ 0} := by
  have h := (cliffordContDiffOn_eigenKernel_ne (n := n + 1 + n) (μ := k) hp.1).continuousOn
  refine ((continuous_const_smul σₕ⁻¹).comp_continuousOn h).congr fun x _ => ?_
  simp [helmFundOf, cliffordCoordinates_apply, map_smul]

private theorem cCont_kernel_of {E : 𝔼 → ℛ} (hE : ContinuousOn (fun x => 𝔈 (E x)) {x | x ≠ 0}) :
    CCont {x : 𝔼 | x ≠ 0} (fun x => -((1 : ℂ) ⊗ₜ E x +
      Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (E x)))) ∧
    CCont {x : 𝔼 | x ≠ 0} (fun x => (1 : ℂ) ⊗ₜ E x -
      Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (E x))) :=
  ⟨((CCont.real hE).add ((CCont.real (continuousOn_coord_spinAd _ hE)).smul _)).neg,
    (CCont.real hE).sub ((CCont.real (continuousOn_coord_spinAd _ hE)).smul _)⟩

/-- **The kernel of `W` is continuous off the origin.** -/
private theorem cCont_helmWeakKernel {k : ℝ} (hk : k ≠ 0) :
    CCont {x : 𝔼 | x ≠ 0} (fun x => (helmWeakKernel n k x).1) ∧
      CCont {x : 𝔼 | x ≠ 0} (fun x => (helmWeakKernel n k x).2) := by
  have hR := cCont_kernel_of (continuousOn_coord_helmFundOf
    (isHelmProfile_helmProfileRe (n := n) hk))
  have hRI := cCont_kernel_of (continuousOn_coord_helmFundOf
    (isHelmProfile_helmProfileReIm (n := n) hk))
  have hE : ContinuousOn (fun x => 𝔈 (fundamentalSolution (n + 1 + n + 1) x)) {x : 𝔼 | x ≠ 0} :=
    continuousOn_compl_zero_cliffordCoordinates_fundamentalSolution.mono fun x hx => hx
  have h0 := cCont_kernel_of hE
  refine ⟨(((hR.1.smul (1 - Complex.I)).add (hRI.1.smul Complex.I)).sub h0.1).neg.congr
      fun x _ => ?_,
    (((hR.2.smul (1 - Complex.I)).add (hRI.2.smul Complex.I)).sub h0.2).neg.congr fun x _ => ?_⟩
  · simp only [helmWeakKernel, helmKernelOut, helmKernelOf_im, hermKernel, rotFundamentalSolution]
    simp only [helmKernelOf]
    module
  · simp only [helmWeakKernel, helmKernelStarOut, helmKernelStarOf_im, hermKernelDagger,
      rotFundamentalSolution]
    simp only [helmKernelStarOf]
    module

/-- **The outgoing kernels `−𝓔_K`, `−𝓔*_K` have continuous parts off the origin**, `k ≠ 0`. -/
theorem cCont_neg_helmKernelOut {k : ℝ} (hk : k ≠ 0) :
    CCont {x : 𝔼 | x ≠ 0} (fun x => -helmKernelOut n k x) ∧
      CCont {x : 𝔼 | x ≠ 0} (fun x => -helmKernelStarOut n k x) := by
  have hR := cCont_kernel_of (continuousOn_coord_helmFundOf
    (isHelmProfile_helmProfileRe (n := n) hk))
  have hRI := cCont_kernel_of (continuousOn_coord_helmFundOf
    (isHelmProfile_helmProfileReIm (n := n) hk))
  refine ⟨((hR.1.smul (1 - Complex.I)).add (hRI.1.smul Complex.I)).neg.congr fun x _ => ?_,
    ((hR.2.smul (1 - Complex.I)).add (hRI.2.smul Complex.I)).neg.congr fun x _ => ?_⟩
  · simp only [helmKernelOut, helmKernelOf_im]
    simp only [helmKernelOf]
    module
  · simp only [helmKernelStarOut, helmKernelStarOf_im]
    simp only [helmKernelStarOf]
    module

/-- Both entries `dΣ`, `−dΣ†` of the Hermitean surface element have continuous parts on `∂Γ`. -/
theorem cCont_hermSurface_pair (D : SmoothDomain (n + 1 + n + 1)) :
    CCont D.boundary (hermSurface D) ∧ CCont D.boundary (fun ζ => -hermSurfaceDagger D ζ) := by
  have hν := continuousOn_coord_cliffordNormal D
  have hνJ := continuousOn_coord_spinAd (sJSpin n) hν
  exact ⟨((CCont.real hν).sub ((CCont.real hνJ).smul _)).smul _,
    (((CCont.real hν).add ((CCont.real hνJ).smul _)).smul _).neg⟩

/-- Weakly singular `ℂ_{2n}`-valued integrals over `∂Γ` are integrable and continuous. -/
private theorem cInt_and_cCont_of_weak {D : SmoothDomain (n + 1 + n + 1)} {Φ : 𝔼 → 𝔼₂ → 𝔸}
    (hΦc : CCont {q : 𝔼₂ × 𝔼₂ | q.1 ≠ q.2 ∧ q.2 ∈ D.boundary} (fun q => Φ (𝔢 q.1) q.2))
    {C : ℝ} (hΦb : ∀ x ζ, ζ ∈ D.boundary → x ≠ ζ → ‖x - ζ‖ ≤ 1 →
      cnorm (Φ (𝔢 x) ζ) ≤ C * ‖x - ζ‖ ^ (-((2 * n : ℕ) : ℝ))) :
    (∀ Y, CInt D.surfaceMeasure (Φ Y)) ∧ CCont univ (fun Y => hIntegral D (Φ Y)) := by
  have hα : ((2 * n : ℕ) : ℝ) < ((n + 1 + n + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hm : 2 ≤ n + 1 + n + 1 := by omega
  obtain ⟨i₁, c₁⟩ := D.integrable_and_continuous_integral_of_weaklySingular hm
    (F := fun x ζ => 𝔈 (complexifyRe (Φ (𝔢 x) ζ))) hΦc.1 (Nat.cast_nonneg _) hα
    fun x ζ hζ hne h1 => (le_add_of_nonneg_right (norm_nonneg _)).trans (hΦb x ζ hζ hne h1)
  obtain ⟨i₂, c₂⟩ := D.integrable_and_continuous_integral_of_weaklySingular hm
    (F := fun x ζ => 𝔈 (complexifyIm (Φ (𝔢 x) ζ))) hΦc.2 (Nat.cast_nonneg _) hα
    fun x ζ hζ hne h1 => (le_add_of_nonneg_left (norm_nonneg _)).trans (hΦb x ζ hζ hne h1)
  refine ⟨fun Y => ?_, ?_, ?_⟩
  · have e : Y = 𝔢 ((𝔢).symm Y) := ((𝔢).apply_symm_apply Y).symm
    rw [e]; exact ⟨i₁ _, i₂ _⟩
  · refine ((c₁.comp (𝔢).symm.continuous).continuousOn).congr fun Y _ => ?_
    simp only [Function.comp_apply, reF, hIntegral, complexifyRe_cplx,
      LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  · refine ((c₂.comp (𝔢).symm.continuous).continuousOn).congr fun Y _ => ?_
    simp only [Function.comp_apply, imF, hIntegral, complexifyIm_cplx,
      LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

variable (n) in
/-- **The weakly singular part** `W[G₁₂](Y) = ∫_{∂Γ} −(𝓔_K − 𝓔)(Y − Z) dΣ G₁₂(X)` of the outgoing
Helmholtz Cauchy integral, by its first row; defined for every `Y`, on `∂Γ` too. -/
def helmWeakOut (D : SmoothDomain (n + 1 + n + 1)) (k : ℝ) (g₁ g₂ : 𝔼₂ → 𝔸) (Y : 𝔼) : 𝔸 × 𝔸 :=
  (hIntegral D fun ζ => (circMul (circMul (helmWeakKernel n k (Y - 𝔢 ζ))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).1,
    hIntegral D fun ζ => (circMul (circMul (helmWeakKernel n k (Y - 𝔢 ζ))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).2)

/-- **`W[G₁₂]` is continuous on `ℝ^{2n}`**, across `∂Γ`, with integrable integrands, for continuous
densities, `n ≥ 2` (the library's `n ≥ 1`), `k ≠ 0`: its kernel is `O(|X|^{2−2n})`. -/
theorem helmWeakOut_spec (hn : 1 ≤ n) {D : SmoothDomain (n + 1 + n + 1)} {k : ℝ} (hk : k ≠ 0)
    {g₁ g₂ : 𝔼₂ → 𝔸} (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) :
    (∀ Y, CInt D.surfaceMeasure (fun ζ => (circMul (circMul (helmWeakKernel n k (Y - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).1) ∧
      CInt D.surfaceMeasure (fun ζ => (circMul (circMul (helmWeakKernel n k (Y - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).2)) ∧
      CCont univ (fun Y => (helmWeakOut n D k g₁ g₂ Y).1) ∧
      CCont univ (fun Y => (helmWeakOut n D k g₁ g₂ Y).2) := by
  obtain ⟨CK, hCK0, hCK⟩ := exists_cnorm_helmWeakKernel_le hn hk
  obtain ⟨B₁, hB₁⟩ := exists_cnorm_le_of_cCont (cCont_hermSurface_pair D).1
  obtain ⟨B₂, hB₂⟩ := exists_cnorm_le_of_cCont (cCont_hermSurface_pair D).2
  obtain ⟨G₁, hG₁⟩ := exists_cnorm_le_of_cCont hg₁
  obtain ⟨G₂, hG₂⟩ := exists_cnorm_le_of_cCont hg₂
  obtain ⟨hK₁, hK₂⟩ := cCont_helmWeakKernel (n := n) hk
  set S : Set (𝔼₂ × 𝔼₂) := {q | q.1 ≠ q.2 ∧ q.2 ∈ D.boundary}
  have hmap : MapsTo (fun q : 𝔼₂ × 𝔼₂ => 𝔢 q.1 - 𝔢 q.2) S {x | x ≠ 0} := fun q hq h =>
    hq.1 ((𝔢).injective (sub_eq_zero.1 h))
  have hc : ContinuousOn (fun q : 𝔼₂ × 𝔼₂ => 𝔢 q.1 - 𝔢 q.2) S := by fun_prop
  have hsnd : MapsTo (fun q : 𝔼₂ × 𝔼₂ => q.2) S D.boundary := fun q hq => hq.2
  have k₁ := hK₁.comp' hc hmap
  have k₂ := hK₂.comp' hc hmap
  have s₁ := (cCont_hermSurface_pair D).1.comp' continuous_snd.continuousOn hsnd
  have s₂ := (cCont_hermSurface_pair D).2.comp' continuous_snd.continuousOn hsnd
  have t₁ := hg₁.comp' continuous_snd.continuousOn hsnd
  have t₂ := hg₂.comp' continuous_snd.continuousOn hsnd
  have hb : ∀ x ζ, ζ ∈ D.boundary → x ≠ ζ → ‖x - ζ‖ ≤ 1 →
      cnorm (circMul (circMul (helmWeakKernel n k (𝔢 x - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).1 ≤
          ‖𝕄‖ ^ 2 * (CK * ((B₁ + B₂) * (G₁ + G₂))) * ‖x - ζ‖ ^ (-((2 * n : ℕ) : ℝ)) ∧
      cnorm (circMul (circMul (helmWeakKernel n k (𝔢 x - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).2 ≤
          ‖𝕄‖ ^ 2 * (CK * ((B₁ + B₂) * (G₁ + G₂))) * ‖x - ζ‖ ^ (-((2 * n : ℕ) : ℝ)) := by
    intro x ζ hζ hne h1
    have hx : 𝔢 x - 𝔢 ζ ≠ 0 := fun h => hne ((𝔢).injective (sub_eq_zero.1 h))
    have hnorm : euclideanNorm (𝔢 x - 𝔢 ζ) = ‖x - ζ‖ := by
      rw [← map_sub, euclideanNorm_euclideanSpaceEquiv]
    have hK := hCK _ hx (hnorm ▸ h1)
    rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg _)] at hK
    obtain ⟨r₁, r₂⟩ := cnorm_circMul_le (helmWeakKernel n k (𝔢 x - 𝔢 ζ))
      (hermSurface D ζ, -hermSurfaceDagger D ζ) (g₁ ζ, g₂ ζ)
    have hsB : cnorm (hermSurface D ζ) + cnorm (-hermSurfaceDagger D ζ) ≤ B₁ + B₂ :=
      add_le_add (hB₁ ζ hζ) (hB₂ ζ hζ)
    have hgB : cnorm (g₁ ζ) + cnorm (g₂ ζ) ≤ G₁ + G₂ := add_le_add (hG₁ ζ hζ) (hG₂ ζ hζ)
    have n₁ := cnorm_nonneg (hermSurface D ζ)
    have n₂ := cnorm_nonneg (-hermSurfaceDagger D ζ)
    have n₃ := cnorm_nonneg (g₁ ζ)
    have n₄ := cnorm_nonneg (g₂ ζ)
    have hM : 0 ≤ ‖𝕄‖ ^ 2 := by positivity
    have hsg : (cnorm (hermSurface D ζ) + cnorm (-hermSurfaceDagger D ζ)) *
        (cnorm (g₁ ζ) + cnorm (g₂ ζ)) ≤ (B₁ + B₂) * (G₁ + G₂) :=
      mul_le_mul hsB hgB (by positivity) ((add_nonneg n₁ n₂).trans hsB)
    have key : (cnorm (helmWeakKernel n k (𝔢 x - 𝔢 ζ)).1 +
        cnorm (helmWeakKernel n k (𝔢 x - 𝔢 ζ)).2) *
          (cnorm (hermSurface D ζ) + cnorm (-hermSurfaceDagger D ζ)) *
          (cnorm (g₁ ζ) + cnorm (g₂ ζ)) ≤
        CK * ((B₁ + B₂) * (G₁ + G₂)) * ‖x - ζ‖ ^ (-((2 * n : ℕ) : ℝ)) := by
      rw [mul_assoc]
      calc _ ≤ CK * ‖x - ζ‖ ^ (-((2 * n : ℕ) : ℝ)) * ((B₁ + B₂) * (G₁ + G₂)) :=
            mul_le_mul hK hsg (by positivity) (by positivity)
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left key hM
    exact ⟨r₁.trans (by simpa only [mul_assoc] using this),
      r₂.trans (by simpa only [mul_assoc] using this)⟩
  have hS1 : CCont S (fun q => (circMul (circMul (helmWeakKernel n k (𝔢 q.1 - 𝔢 q.2))
      (hermSurface D q.2, -hermSurfaceDagger D q.2)) (g₁ q.2, g₂ q.2)).1) := by
    simp only [circMul]
    exact (((k₁.mul s₁).add (k₂.mul s₂)).mul t₁).add (((k₁.mul s₂).add (k₂.mul s₁)).mul t₂)
  have hS2 : CCont S (fun q => (circMul (circMul (helmWeakKernel n k (𝔢 q.1 - 𝔢 q.2))
      (hermSurface D q.2, -hermSurfaceDagger D q.2)) (g₁ q.2, g₂ q.2)).2) := by
    simp only [circMul]
    exact (((k₁.mul s₁).add (k₂.mul s₂)).mul t₂).add (((k₁.mul s₂).add (k₂.mul s₁)).mul t₁)
  obtain ⟨i₁, c₁⟩ := cInt_and_cCont_of_weak (D := D) (Φ := fun Y ζ => (circMul (circMul
    (helmWeakKernel n k (Y - 𝔢 ζ)) (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).1)
    hS1 fun x ζ hζ hne h1 => (hb x ζ hζ hne h1).1
  obtain ⟨i₂, c₂⟩ := cInt_and_cCont_of_weak (D := D) (Φ := fun Y ζ => (circMul (circMul
    (helmWeakKernel n k (Y - 𝔢 ζ)) (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).2)
    hS2 fun x ζ hζ hne h1 => (hb x ζ hζ hne h1).2
  exact ⟨fun Y => ⟨i₁ Y, i₂ Y⟩, c₁, c₂⟩

end Weak

/-! ## The boundary values of `C^K_Γ` -/

section BoundaryValues

variable {D : SmoothDomain (n + 1 + n + 1)} {k : ℝ}

private theorem hermKernel_neg' (x : 𝔼) :
    hermKernel (-x) = -hermKernel x ∧ hermKernelDagger (-x) = -hermKernelDagger x := by
  simp only [hermKernel, hermKernelDagger, rotFundamentalSolution, fundamentalSolution_neg,
    map_neg, TensorProduct.tmul_neg, smul_neg]
  constructor <;> abel

/-- The product of circulant matrices is additive in the left factor. -/
private theorem circMul_add_left (a b z : 𝔸 × 𝔸) :
    circMul (a + b) z = circMul a z + circMul b z := by
  simp only [circMul, Prod.fst_add, Prod.snd_add, add_mul, Prod.mk_add_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> abel

/-- The integrand of `C^K_Γ` is that of `C_Γ` plus that of `W`. -/
private theorem helmIntegrandOut_eq (Y : 𝔼) (ζ : 𝔼₂) (s z : 𝔸 × 𝔸) :
    circMul (circMul (-helmKernelOut n k (Y - 𝔢 ζ), -helmKernelStarOut n k (Y - 𝔢 ζ)) s) z =
      circMul (circMul (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y)) s) z +
        circMul (circMul (helmWeakKernel n k (Y - 𝔢 ζ)) s) z := by
  have e : 𝔢 ζ - Y = -(Y - 𝔢 ζ) := by abel
  have hp : ((-helmKernelOut n k (Y - 𝔢 ζ), -helmKernelStarOut n k (Y - 𝔢 ζ)) : 𝔸 × 𝔸) =
      (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y)) + helmWeakKernel n k (Y - 𝔢 ζ) := by
    rw [e, (hermKernel_neg' _).1, (hermKernel_neg' _).2, helmWeakKernel]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.mk_add_mk] <;> abel
  rw [hp, circMul_add_left, circMul_add_left]

private theorem cCont_hermIntegrand {Y : 𝔼} (hY : Y ∉ domainBoundary D) {g₁ g₂ : 𝔼₂ → 𝔸}
    (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) :
    CInt D.surfaceMeasure (fun ζ => (circMul (circMul (hermKernel (𝔢 ζ - Y),
      hermKernelDagger (𝔢 ζ - Y)) (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).1) ∧
    CInt D.surfaceMeasure (fun ζ => (circMul (circMul (hermKernel (𝔢 ζ - Y),
      hermKernelDagger (𝔢 ζ - Y)) (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).2) := by
  have hE : ContinuousOn (fun x => 𝔈 (fundamentalSolution (n + 1 + n + 1) x)) {x : 𝔼 | x ≠ 0} :=
    continuousOn_compl_zero_cliffordCoordinates_fundamentalSolution.mono fun x hx => hx
  have hmap : MapsTo (fun ζ : 𝔼₂ => 𝔢 ζ - Y) D.boundary {x | x ≠ 0} := fun ζ hζ h =>
    hY (by rw [← sub_eq_zero.1 h]; exact (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)
  have hc : ContinuousOn (fun ζ : 𝔼₂ => 𝔢 ζ - Y) D.boundary := by fun_prop
  have k₁ : CCont D.boundary (fun ζ => hermKernel (𝔢 ζ - Y)) :=
    ((cCont_kernel_of hE).1.comp' hc hmap).congr fun ζ _ => by
      simp only [hermKernel, rotFundamentalSolution]
  have k₂ : CCont D.boundary (fun ζ => hermKernelDagger (𝔢 ζ - Y)) :=
    ((cCont_kernel_of hE).2.comp' hc hmap).congr fun ζ _ => by
      simp only [hermKernelDagger, rotFundamentalSolution]
  obtain ⟨s₁, s₂⟩ := cCont_hermSurface_pair D
  simp only [circMul]
  exact ⟨((((k₁.mul s₁).add (k₂.mul s₂)).mul hg₁).add
      (((k₁.mul s₂).add (k₂.mul s₁)).mul hg₂)).cInt_surface,
    ((((k₁.mul s₁).add (k₂.mul s₂)).mul hg₂).add
      (((k₁.mul s₂).add (k₂.mul s₁)).mul hg₁)).cInt_surface⟩

/-- **`C^K_Γ = C_Γ + W` off `∂Γ`**, for continuous densities, `n ≥ 2` (the library's `n ≥ 1`),
`k ≠ 0`. -/
theorem helmMatrixCauchyOut_eq_add (hn : 1 ≤ n) (hk : k ≠ 0) {g₁ g₂ : 𝔼₂ → 𝔸}
    (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    helmMatrixCauchyOut n D k g₁ g₂ Y = matrixCauchy D g₁ g₂ Y + helmWeakOut n D k g₁ g₂ Y := by
  obtain ⟨hW, -, -⟩ := helmWeakOut_spec hn hk hg₁ hg₂
  obtain ⟨hC₁, hC₂⟩ := cCont_hermIntegrand hY hg₁ hg₂
  simp only [helmMatrixCauchyOut, matrixCauchy, helmWeakOut, helmIntegrandOut_eq, Prod.fst_add,
    Prod.snd_add, hIntegral_eq_cInt]
  rw [cInt_add hC₁ (hW Y).1, cInt_add hC₂ (hW Y).2]
  rfl

/-- `circMul a (b + z c) = circMul a b + z circMul a c`. -/
theorem circMul_add_smul_right (a b c : 𝔸 × 𝔸) (z : ℂ) :
    circMul a (b + z • c) = circMul a b + z • circMul a c := by
  simp only [circMul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, mul_add,
    mul_smul_comm, Prod.smul_mk, Prod.mk_add_mk, smul_add]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> abel

/-- **`C_Γ` is complex-linear in continuous densities** off `∂Γ`, through the integrability of its
integrands. -/
theorem matrixCauchy_add_smul {g₁ g₂ h₁ h₂ : 𝔼₂ → 𝔸} (hg₁ : CCont D.boundary g₁)
    (hg₂ : CCont D.boundary g₂) (hh₁ : CCont D.boundary h₁) (hh₂ : CCont D.boundary h₂) (z : ℂ)
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    matrixCauchy D (fun ζ => g₁ ζ + z • h₁ ζ) (fun ζ => g₂ ζ + z • h₂ ζ) Y =
      matrixCauchy D g₁ g₂ Y + z • matrixCauchy D h₁ h₂ Y := by
  obtain ⟨a₁, a₂⟩ := cCont_hermIntegrand hY hg₁ hg₂
  obtain ⟨b₁, b₂⟩ := cCont_hermIntegrand hY hh₁ hh₂
  have e : ∀ ζ, circMul (circMul (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ + z • h₁ ζ, g₂ ζ + z • h₂ ζ) =
      circMul (circMul (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ) +
      z • circMul (circMul (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (h₁ ζ, h₂ ζ) := fun ζ => by
    rw [← circMul_add_smul_right]; rfl
  simp only [matrixCauchy, e, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    hIntegral_eq_cInt]
  rw [cInt_add a₁ (b₁.smul z), cInt_smul z b₁, cInt_add a₂ (b₂.smul z), cInt_smul z b₂]
  rfl

private theorem tendstoC_of_cCont_univ {F : 𝔼 → 𝔸} (hF : CCont univ F) (Y₀ : 𝔼) (S : Set 𝔼) :
    TendstoC F (𝓝[S] Y₀) (F Y₀) :=
  ⟨((continuousOn_univ.1 hF.1).tendsto Y₀).mono_left nhdsWithin_le_nhds,
    ((continuousOn_univ.1 hF.2).tendsto Y₀).mono_left nhdsWithin_le_nhds⟩

variable (n) in
/-- **The interior boundary value** `P⁺_K[G₁₂] = P⁺[G₁₂] + W[G₁₂]` of the outgoing `C^K_Γ`. -/
def helmCauchyPlusOut (D : SmoothDomain (n + 1 + n + 1)) (k : ℝ) (g₁ g₂ : 𝔼₂ → 𝔸) (ξ : 𝔼₂) :
    𝔸 × 𝔸 :=
  matCauchyPlus D g₁ g₂ ξ + helmWeakOut n D k g₁ g₂ (𝔢 ξ)

variable (n) in
/-- **The exterior boundary value** `P⁻_K[G₁₂] = P⁻[G₁₂] + W[G₁₂]` of the outgoing `C^K_Γ`. -/
def helmCauchyMinusOut (D : SmoothDomain (n + 1 + n + 1)) (k : ℝ) (g₁ g₂ : 𝔼₂ → 𝔸) (ξ : 𝔼₂) :
    𝔸 × 𝔸 :=
  matCauchyMinus D g₁ g₂ ξ + helmWeakOut n D k g₁ g₂ (𝔢 ξ)

/-- **The jump** `P⁺_K[G₁₂] − P⁻_K[G₁₂] = c G₁₂`, `c = (−1)^{n(n+1)/2}(2i)ⁿ`, of the formulas. -/
theorem helmCauchyPlusOut_sub_helmCauchyMinusOut (g₁ g₂ : 𝔼₂ → 𝔸) (ξ : 𝔼₂) :
    helmCauchyPlusOut n D k g₁ g₂ ξ - helmCauchyMinusOut n D k g₁ g₂ ξ =
      (hermConst n • g₁ ξ, hermConst n • g₂ ξ) := by
  rw [helmCauchyPlusOut, helmCauchyMinusOut, add_sub_add_right_eq_sub,
    matCauchyPlus_sub_matCauchyMinus]

private theorem IsHolderPair.cCont {L ν : NNReal} {g₁ g₂ : 𝔼₂ → 𝔸}
    (h : IsHolderPair D L ν g₁ g₂) (hν : 0 < ν) :
    CCont D.boundary g₁ ∧ CCont D.boundary g₂ :=
  ⟨⟨h.re₁.continuousOn hν, h.im₁.continuousOn hν⟩, ⟨h.re₂.continuousOn hν, h.im₂.continuousOn hν⟩⟩

/-- **[ABBDeSS12b, Proposition 5], `Γ⁺`, for `ν`-Hölder densities**: the outgoing `C^K_Γ[G₁₂]`
tends to `P⁺_K[G₁₂] = P⁺[G₁₂] + W[G₁₂]` as `Y → ξ ∈ ∂Γ` in `Γ⁺`, unrestricted approach, `n ≥ 2`
(the library's `n ≥ 1`), `k ≠ 0`. -/
theorem tendstoC_helmMatrixCauchyOut_domainInner (hn : 1 ≤ n) (hk : k ≠ 0) {L ν : NNReal}
    (hν : 0 < ν) (hν1 : ν ≤ 1) {g₁ g₂ : 𝔼₂ → 𝔸} (h : IsHolderPair D L ν g₁ g₂) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    TendstoC (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).1) (𝓝[domainInner D] (𝔢 ξ))
        (helmCauchyPlusOut n D k g₁ g₂ ξ).1 ∧
      TendstoC (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).2) (𝓝[domainInner D] (𝔢 ξ))
        (helmCauchyPlusOut n D k g₁ g₂ ξ).2 := by
  obtain ⟨hg₁, hg₂⟩ := h.cCont hν
  obtain ⟨-, c₁, c₂⟩ := helmWeakOut_spec hn hk hg₁ hg₂
  obtain ⟨hA₁, hA₂⟩ := tendstoC_matrixCauchy_domainInner hν hν1 h hξ
  have hev : ∀ᶠ Y in 𝓝[domainInner D] (𝔢 ξ),
      matrixCauchy D g₁ g₂ Y + helmWeakOut n D k g₁ g₂ Y = helmMatrixCauchyOut n D k g₁ g₂ Y := by
    filter_upwards [self_mem_nhdsWithin] with Y hY
    exact (helmMatrixCauchyOut_eq_add hn hk hg₁ hg₂
      (notMem_domainBoundary_of_mem_domainInner D hY)).symm
  exact ⟨(hA₁.add (tendstoC_of_cCont_univ c₁ _ _)).congr' (hev.mono fun Y hY => by simp only [← hY, Prod.fst_add]),
    (hA₂.add (tendstoC_of_cCont_univ c₂ _ _)).congr' (hev.mono fun Y hY => by simp only [← hY, Prod.snd_add])⟩

/-- **[ABBDeSS12b, Proposition 5], `Γ⁻`, for `ν`-Hölder densities**: `C^K_Γ[G₁₂] → P⁻_K[G₁₂]` as
`Y → ξ ∈ ∂Γ` in `Γ⁻`. -/
theorem tendstoC_helmMatrixCauchyOut_domainOuter (hn : 1 ≤ n) (hk : k ≠ 0) {L ν : NNReal}
    (hν : 0 < ν) (hν1 : ν ≤ 1) {g₁ g₂ : 𝔼₂ → 𝔸} (h : IsHolderPair D L ν g₁ g₂) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    TendstoC (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).1) (𝓝[domainOuter D] (𝔢 ξ))
        (helmCauchyMinusOut n D k g₁ g₂ ξ).1 ∧
      TendstoC (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).2) (𝓝[domainOuter D] (𝔢 ξ))
        (helmCauchyMinusOut n D k g₁ g₂ ξ).2 := by
  obtain ⟨hg₁, hg₂⟩ := h.cCont hν
  obtain ⟨-, c₁, c₂⟩ := helmWeakOut_spec hn hk hg₁ hg₂
  obtain ⟨hA₁, hA₂⟩ := tendstoC_matrixCauchy_domainOuter hν hν1 h hξ
  have hev : ∀ᶠ Y in 𝓝[domainOuter D] (𝔢 ξ),
      matrixCauchy D g₁ g₂ Y + helmWeakOut n D k g₁ g₂ Y = helmMatrixCauchyOut n D k g₁ g₂ Y := by
    filter_upwards [self_mem_nhdsWithin] with Y hY
    exact (helmMatrixCauchyOut_eq_add hn hk hg₁ hg₂
      (notMem_domainBoundary_of_mem_domainOuter D hY)).symm
  exact ⟨(hA₁.add (tendstoC_of_cCont_univ c₁ _ _)).congr' (hev.mono fun Y hY => by simp only [← hY, Prod.fst_add]),
    (hA₂.add (tendstoC_of_cCont_univ c₂ _ _)).congr' (hev.mono fun Y hY => by simp only [← hY, Prod.snd_add])⟩

/-- **[ABBDeSS12b, Proposition 5] on the unit sphere for `G₁₂ ∈ C^{0,ν}(S)`**, `0 < ν ≤ 1`, `n ≥ 2`
(the library's `n ≥ 1`), `k ≠ 0`: the outgoing `C^K_Γ[G₁₂]` is a null solution of `𝒟^𝒦` off `S`,
tends to `P^±_K[G₁₂] = P^±[G₁₂] + W[G₁₂]` from inside and outside the ball, and
`P⁺_K − P⁻_K = cG₁₂` on `S`. -/
theorem tendstoC_helmMatrixCauchyOut_sphereHolder (hn : 1 ≤ n) (hk : k ≠ 0) {ν : NNReal}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (f : SphereHolder n ν) (U : Metric.sphere (0 : 𝔼₂) 1) :
    (∀ Y ∉ domainBoundary (unitBallDomain (n + 1 + n + 1)),
      IsHelmholtzHMonogenicAt k
        (fun Y => (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).1)
        (fun Y => (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).2)
        Y) ∧
    (TendstoC (fun Y =>
        (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).1)
        (𝓝[domainInner (unitBallDomain _)] (𝔢 U))
        (helmCauchyPlusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U).1 ∧
      TendstoC (fun Y =>
        (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).2)
        (𝓝[domainInner (unitBallDomain _)] (𝔢 U))
        (helmCauchyPlusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U).2) ∧
    (TendstoC (fun Y =>
        (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).1)
        (𝓝[domainOuter (unitBallDomain _)] (𝔢 U))
        (helmCauchyMinusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U).1 ∧
      TendstoC (fun Y =>
        (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).2)
        (𝓝[domainOuter (unitBallDomain _)] (𝔢 U))
        (helmCauchyMinusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U).2) ∧
    helmCauchyPlusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U -
        helmCauchyMinusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U =
      (hermConst n • (SphereHolder.row f U).1, hermConst n • (SphereHolder.row f U).2) := by
  obtain ⟨L, hL⟩ := exists_isHolderPair_sphereRow f
  obtain ⟨hg₁, hg₂⟩ := hL.cCont hν
  have hU : (U : 𝔼₂) ∈ (unitBallDomain (n + 1 + n + 1)).boundary := by
    rw [boundary_unitBallDomain]; exact U.2
  refine ⟨fun Y hY => isHelmholtzHMonogenicAt_helmMatrixCauchyOut hk hg₁ hg₂ hY,
    tendstoC_helmMatrixCauchyOut_domainInner hn hk hν hν1 hL hU,
    tendstoC_helmMatrixCauchyOut_domainOuter hn hk hν hν1 hL hU, ?_⟩
  rw [helmCauchyPlusOut_sub_helmCauchyMinusOut]
  simp only [sphereRow, sphereExtend_coe]

end BoundaryValues

end CliffordAnalysis
