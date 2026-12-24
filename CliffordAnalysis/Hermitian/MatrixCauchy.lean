/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.MatrixHilbertTransform

/-!
# The Hermitean matrix Cauchy integral

[BDKDeS08, §§4–5] (recalling F. Brackx, B. De Knock, H. De Schepper, D. Peña Peña, F. Sommen,
*On Cauchy and Martinelli–Bochner integral formulae in Hermitean Clifford analysis*). On a smooth
domain `Γ⁺` of `ℝ^{2n}`:

* the **Hermitean Cauchy kernel** `𝓔 = −(E + iE|)`, `𝓔† = E − iE|` (`hermKernel`,
  `hermKernelDagger`), the **Hermitean surface elements** `dσ_Z = c (ν − iν|) dS`,
  `dσ_{Z†} = c (ν + iν|) dS` with `c = −¼(−1)^{n(n+1)/2}(2i)ⁿ` (`hermSurface`,
  `hermSurfaceDagger`, `hermConst`), and the circulant matrices `𝓔 = [[𝓔, 𝓔†], [𝓔†, 𝓔]]`,
  `dΣ = [[dσ_Z, −dσ_{Z†}], [−dσ_{Z†}, dσ_Z]]` (`circMul` multiplies circulant matrices);
* the **Hermitean Cauchy integral** `C[G₁₂](Y) = ∫_{∂Γ} 𝓔(Z − V) dΣ G₁₂` of a circulant matrix of
  `ℂ_{2n}`-valued densities (`matrixCauchy`, on `L²` classes `matrixCauchyL2`); the integral of a
  `ℂ_{2n}`-valued function is taken on its real and imaginary parts (`hIntegral`);
* **(4.4)**: `C[G₁₂] = ½(−1)^{n(n+1)/2}(2i)ⁿ [[C[g₁ − g₂] + C|[g₁ + g₂], −C[g₁ − g₂] + C|[g₁ + g₂]], …]`
  (`matrixCauchyL2_eq`), the pointwise identity of the kernels being `hermKernel_entry`;
* **Theorem 4.1** (`matrixCauchy_of_isHMonogenic_inner`, `matrixCauchy_of_isHMonogenic_outer`):
  for `G₁₂` H-monogenic and `C¹` near `closure Γ⁺`, the integral is `(−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`
  in `Γ⁺` and `O` in `Γ⁻`;
* **Proposition 5.1** (`hasInnerBoundaryValue_matrixCauchyL2`,
  `hasOuterBoundaryValue_matrixCauchyL2`): the boundary values
  `C^±[G₁₂] = (−1)^{n(n+1)/2}(2i)ⁿ (±½ G₁₂ + ½ 𝐇[G₁₂])`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)

/-! ## Circulant products and the kernel identity -/

/-- **The product of circulant matrices** `[[a₁, a₂], [a₂, a₁]] [[b₁, b₂], [b₂, b₁]]`, on first rows. -/
def circMul {R : Type*} [Ring R] (a b : R × R) : R × R := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- **The constant** `(−1)^{n(n+1)/2}(2i)ⁿ` of the Hermitean Cauchy formula, the paper's `n`
being `n + 1`. -/
def hermConst (n : ℕ) : ℂ := (-1) ^ ((n + 1) * (n + 2) / 2) * (2 * Complex.I) ^ (n + 1)

theorem hermConst_ne_zero {n : ℕ} : hermConst n ≠ 0 := by
  rw [hermConst]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by simp))

/-- **The pointwise identity behind (4.4)**: in any complex algebra, with `𝓔 = −(e + ij)`,
`𝓔† = e − ij`, `dσ = c(ν − iν')`, `dσ† = c(ν + iν')`, the first row of
`[[𝓔, 𝓔†], [𝓔†, 𝓔]] [[dσ, −dσ†], [−dσ†, dσ]] [[x, y], [y, x]]` is
`−2c (eν (x − y) + jν' (x + y), −eν (x − y) + jν' (x + y))`. -/
theorem hermKernel_entry {R : Type*} [Ring R] [Algebra ℂ R] (e j ν ν' x y : R) (c : ℂ) :
    circMul (circMul (-(e + Complex.I • j), e - Complex.I • j)
      (c • (ν - Complex.I • ν'), -(c • (ν + Complex.I • ν')))) (x, y) =
      ((-2 * c) • (e * ν * (x - y) + j * ν' * (x + y)),
        (-2 * c) • (-(e * ν * (x - y)) + j * ν' * (x + y))) := by
  simp only [circMul, Prod.mk.injEq, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, neg_mul, mul_neg, smul_add, smul_sub, smul_neg, smul_smul, neg_add, neg_sub,
    neg_neg, mul_assoc]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-! ## `ℂ_{2n}`-valued integrals and the Hermitean Cauchy integral -/

variable (D : SmoothDomain (n + 1 + n + 1))

/-- **The integral of a `ℂ_{2n}`-valued function**, on its real and imaginary parts. -/
def hIntegral (F : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) : 𝔸 :=
  cplx ((𝔈).symm (∫ ζ, 𝔈 (reF F ζ) ∂D.surfaceMeasure))
    ((𝔈).symm (∫ ζ, 𝔈 (imF F ζ) ∂D.surfaceMeasure))

variable {D} in
/-- **The `ℂ_{2n}`-valued boundary integral only sees a.e. values.** -/
theorem hIntegral_congr_ae {F G : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸}
    (h : F =ᵐ[D.surfaceMeasure] G) : hIntegral D F = hIntegral D G := by
  unfold hIntegral
  congr 2 <;> refine integral_congr_ae (h.mono fun ζ hζ => ?_) <;> simp only [reF, imF, hζ]

/-- **The Hermitean Cauchy kernel** `𝓔(X) = −(E(X) + i E|(X))`. -/
def hermKernel (x : 𝔼) : 𝔸 :=
  -((1 : ℂ) ⊗ₜ fundamentalSolution _ x + Complex.I • ((1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) x))

/-- **`𝓔†(X) = E(X) − i E|(X)`**. -/
def hermKernelDagger (x : 𝔼) : 𝔸 :=
  (1 : ℂ) ⊗ₜ fundamentalSolution _ x - Complex.I • ((1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) x)

/-- **The Hermitean surface element** `dσ_Z = −¼(−1)^{n(n+1)/2}(2i)ⁿ (ν − iν|) dS`. -/
def hermSurface (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) : 𝔸 :=
  (-(1 / 4 : ℂ) * hermConst n) •
    ((1 : ℂ) ⊗ₜ cliffordNormal D ζ - Complex.I • ((1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ))

/-- **`dσ_{Z†} = −¼(−1)^{n(n+1)/2}(2i)ⁿ (ν + iν|) dS`**. -/
def hermSurfaceDagger (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) : 𝔸 :=
  (-(1 / 4 : ℂ) * hermConst n) •
    ((1 : ℂ) ⊗ₜ cliffordNormal D ζ + Complex.I • ((1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ))

/-- **The Hermitean Cauchy integral** `C[G₁₂](Y) = ∫_{∂Γ} 𝓔(Z − V) dΣ(Z, Z†) G₁₂(X)` of the
circulant matrix `[[g₁, g₂], [g₂, g₁]]` of `ℂ_{2n}`-valued densities, by its first row. -/
def matrixCauchy (g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) (Y : 𝔼) : 𝔸 × 𝔸 :=
  (hIntegral D fun ζ => (circMul (circMul (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).1,
    hIntegral D fun ζ => (circMul (circMul (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).2)

variable {D}

/-- The representative `ζ ↦ Re g(ζ) + i Im g(ζ)` of a class of `L²(∂Γ; ℂ_{2n})`. -/
def hermRep (g : HermL2 D) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) : 𝔸 :=
  cplx ((κ).symm ((pairOf g).1 ζ)) ((κ).symm ((pairOf g).2 ζ))

variable (D) in
/-- The Hermitean Cauchy integral of a circulant matrix of `L²` classes. -/
def matrixCauchyL2 (G : HermMatL2 D) (Y : 𝔼) : 𝔸 × 𝔸 :=
  matrixCauchy D (hermRep (pairOf G).1) (hermRep (pairOf G).2) Y

/-- `C` on `L²(∂Γ; ℂ_{2n})`, on both parts. -/
def cCauchyL2 (g : HermL2 D) (Y : 𝔼) : 𝔸 :=
  cplx (hypersurfaceCauchyL2 D (pairOf g).1 Y) (hypersurfaceCauchyL2 D (pairOf g).2 Y)

/-- `C|` on `L²(∂Γ; ℂ_{2n})`, on both parts. -/
def cTwistedCauchyL2 (g : HermL2 D) (Y : 𝔼) : 𝔸 :=
  cplx (rotCauchyL2 D (sJSpin n) (pairOf g).1 Y) (rotCauchyL2 D (sJSpin n) (pairOf g).2 Y)

/-! ## (4.4): the Hermitean Cauchy integral through `C` and `C|` -/

private theorem integral_comb {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a b σ : ℝ) {f₁ f₂ g₁ g₂ h₁ h₂ k₁ k₂ : α → E}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (hh₁ : Integrable h₁ μ) (hh₂ : Integrable h₂ μ) (hk₁ : Integrable k₁ μ) (hk₂ : Integrable k₂ μ) :
    ∫ x, (a • (σ • (f₁ x - f₂ x) + (g₁ x + g₂ x)) + b • (σ • (h₁ x - h₂ x) + (k₁ x + k₂ x))) ∂μ =
      a • (σ • (∫ x, f₁ x ∂μ - ∫ x, f₂ x ∂μ) + (∫ x, g₁ x ∂μ + ∫ x, g₂ x ∂μ)) +
        b • (σ • (∫ x, h₁ x ∂μ - ∫ x, h₂ x ∂μ) + (∫ x, k₁ x ∂μ + ∫ x, k₂ x ∂μ)) := by
  have s₁ : Integrable (fun x => σ • (f₁ x - f₂ x)) μ := (hf₁.sub hf₂).smul σ
  have s₂ : Integrable (fun x => σ • (h₁ x - h₂ x)) μ := (hh₁.sub hh₂).smul σ
  have i₁ : Integrable (fun x => σ • (f₁ x - f₂ x) + (g₁ x + g₂ x)) μ := s₁.add (hg₁.add hg₂)
  have i₂ : Integrable (fun x => σ • (h₁ x - h₂ x) + (k₁ x + k₂ x)) μ := s₂.add (hk₁.add hk₂)
  rw [integral_add (f := fun x => a • (σ • (f₁ x - f₂ x) + (g₁ x + g₂ x)))
    (g := fun x => b • (σ • (h₁ x - h₂ x) + (k₁ x + k₂ x))) (i₁.smul a) (i₂.smul b), integral_smul,
    integral_smul, integral_add (f := fun x => σ • (f₁ x - f₂ x)) (g := fun x => g₁ x + g₂ x) s₁
      (hg₁.add hg₂),
    integral_add (f := fun x => σ • (h₁ x - h₂ x)) (g := fun x => k₁ x + k₂ x) s₂ (hk₁.add hk₂),
    integral_smul, integral_smul, integral_sub hf₁ hf₂, integral_sub hh₁ hh₂, integral_add hg₁ hg₂,
    integral_add hk₁ hk₂]

variable (D) in
/-- The coordinates of `ζ ↦ E(ζ − Y) ν(ζ) f(ζ)`. -/
private def cauchyIntegrand (Y : 𝔼) (f : HypersurfaceL2 D) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    EuclideanCliffordCoordinates (n + 1 + n + 1) :=
  𝔈 (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ * (κ).symm (f ζ))

variable (D) in
/-- The coordinates of `ζ ↦ E|(ζ − Y) ν|(ζ) f(ζ)`. -/
private def twistedCauchyIntegrand (Y : 𝔼) (f : HypersurfaceL2 D)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) : EuclideanCliffordCoordinates (n + 1 + n + 1) :=
  𝔈 (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ * (κ).symm (f ζ))

private theorem integrable_cauchyIntegrand {Y : 𝔼} (hY : Y ∉ domainBoundary D) (f : HypersurfaceL2 D) :
    Integrable (cauchyIntegrand D Y f) D.surfaceMeasure := by
  have h := integrable_clm_apply_of_memLp (aestronglyMeasurable_cauchyKernelOp D Y)
    (exists_norm_cauchyKernelOp_le D hY).choose_spec (Lp.memLp f)
  refine h.congr (Eventually.of_forall fun ζ => ?_)
  simp only [cauchyKernelOp, leftMulL2_apply, cauchyIntegrand, hypersurfaceCauchyKernel,
    cliffordVectorCoord_apply, cliffordMulCoord_apply, ← coord_cliffordEuclideanCoord_symm,
    cliffordNormal]

private theorem integral_cauchyIntegrand (Y : 𝔼) (f : HypersurfaceL2 D) :
    ∫ ζ, cauchyIntegrand D Y f ζ ∂D.surfaceMeasure = 𝔈 (hypersurfaceCauchyL2 D f Y) := by
  rw [hypersurfaceCauchyL2, hypersurfaceCauchy, LinearEquiv.apply_symm_apply]
  rfl

private theorem integral_twistedCauchyIntegrand (Y : 𝔼) (f : HypersurfaceL2 D) :
    ∫ ζ, twistedCauchyIntegrand D Y f ζ ∂D.surfaceMeasure =
      𝔈 (rotCauchyL2 D (sJSpin n) f Y) := by
  rw [rotCauchyL2, rotCauchy, LinearEquiv.apply_symm_apply]
  rfl

private theorem integrable_twistedCauchyIntegrand {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    (f : HypersurfaceL2 D) : Integrable (twistedCauchyIntegrand D Y f) D.surfaceMeasure := by
  have h := (spinAdCoord (sJSpin n)).toContinuousLinearMap.integrable_comp
    (integrable_cauchyIntegrand hY (spinAdL2 D (star (sJSpin n)) f))
  refine h.congr ?_
  filter_upwards [spinAdL2_ae_eq (star (sJSpin n)) f] with ζ hζ
  simp only [ContinuousLinearEquiv.coe_coe, cauchyIntegrand,
    twistedCauchyIntegrand, hζ, LinearEquiv.symm_apply_apply, spinAdCoord_apply, rotKernel_eq]

private theorem reF_hermIntegrand (g₁ g₂ : HermL2 D) (Y : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) (σ : ℝ) :
    𝔈 (complexifyRe ((hermConst n / 2) • ((σ : ℂ) • ((1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) *
      cliffordNormal D ζ) * (hermRep g₁ ζ - hermRep g₂ ζ)) +
      (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ) *
        (hermRep g₁ ζ + hermRep g₂ ζ)))) =
      (hermConst n / 2).re • (σ • (cauchyIntegrand D Y (pairOf g₁).1 ζ -
        cauchyIntegrand D Y (pairOf g₂).1 ζ) + (twistedCauchyIntegrand D Y (pairOf g₁).1 ζ +
          twistedCauchyIntegrand D Y (pairOf g₂).1 ζ)) +
      (-(hermConst n / 2).im) • (σ • (cauchyIntegrand D Y (pairOf g₁).2 ζ -
        cauchyIntegrand D Y (pairOf g₂).2 ζ) + (twistedCauchyIntegrand D Y (pairOf g₁).2 ζ +
          twistedCauchyIntegrand D Y (pairOf g₂).2 ζ)) := by
  have hc : ((σ : ℂ)) = (σ : ℝ) • (1 : ℂ) := by simp
  simp only [complexifyRe_smul, map_add, complexifyRe_one_tmul_mul, complexifyIm_one_tmul_mul,
    hermRep, cplx_sub_cplx, cplx_add_cplx, complexifyRe_cplx, complexifyIm_cplx, hc, smul_assoc,
    one_smul, map_smul, map_sub, cauchyIntegrand, twistedCauchyIntegrand, mul_sub, mul_add]
  module

private theorem imF_hermIntegrand (g₁ g₂ : HermL2 D) (Y : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) (σ : ℝ) :
    𝔈 (complexifyIm ((hermConst n / 2) • ((σ : ℂ) • ((1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) *
      cliffordNormal D ζ) * (hermRep g₁ ζ - hermRep g₂ ζ)) +
      (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ) *
        (hermRep g₁ ζ + hermRep g₂ ζ)))) =
      (hermConst n / 2).re • (σ • (cauchyIntegrand D Y (pairOf g₁).2 ζ -
        cauchyIntegrand D Y (pairOf g₂).2 ζ) + (twistedCauchyIntegrand D Y (pairOf g₁).2 ζ +
          twistedCauchyIntegrand D Y (pairOf g₂).2 ζ)) +
      (hermConst n / 2).im • (σ • (cauchyIntegrand D Y (pairOf g₁).1 ζ -
        cauchyIntegrand D Y (pairOf g₂).1 ζ) + (twistedCauchyIntegrand D Y (pairOf g₁).1 ζ +
          twistedCauchyIntegrand D Y (pairOf g₂).1 ζ)) := by
  have hc : ((σ : ℂ)) = (σ : ℝ) • (1 : ℂ) := by simp
  simp only [complexifyIm_smul, map_add, complexifyRe_one_tmul_mul, complexifyIm_one_tmul_mul,
    hermRep, cplx_sub_cplx, cplx_add_cplx, complexifyRe_cplx, complexifyIm_cplx, hc, smul_assoc,
    one_smul, map_smul, map_sub, cauchyIntegrand, twistedCauchyIntegrand, mul_sub, mul_add]

private theorem rotCauchyL2_add {Y : 𝔼} (hY : Y ∉ domainBoundary D) (f g : HypersurfaceL2 D) :
    rotCauchyL2 D (sJSpin n) (f + g) Y = rotCauchyL2 D (sJSpin n) f Y + rotCauchyL2 D (sJSpin n) g Y := by
  rw [rotCauchyL2_eq, rotCauchyL2_eq, rotCauchyL2_eq, map_add, hypersurfaceCauchyL2_add D hY, map_add]

theorem matrixIntegrand_eq (G : HermMatL2 D) (Y : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    circMul (circMul (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (hermRep (pairOf G).1 ζ, hermRep (pairOf G).2 ζ) =
      ((hermConst n / 2) • (((1 : ℝ) : ℂ) • ((1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) *
          cliffordNormal D ζ) * (hermRep (pairOf G).1 ζ - hermRep (pairOf G).2 ζ)) +
        (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ) *
          (hermRep (pairOf G).1 ζ + hermRep (pairOf G).2 ζ)),
       (hermConst n / 2) • (((-1 : ℝ) : ℂ) • ((1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) *
          cliffordNormal D ζ) * (hermRep (pairOf G).1 ζ - hermRep (pairOf G).2 ζ)) +
        (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ) *
          (hermRep (pairOf G).1 ζ + hermRep (pairOf G).2 ζ))) := by
  rw [hermKernel, hermKernelDagger, hermSurface, hermSurfaceDagger, hermKernel_entry]
  have hc : (-2 * (-(1 / 4 : ℂ) * hermConst n)) = hermConst n / 2 := by ring
  rw [hc, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul]

/-- **[BDKDeS08, (4.4)]**: `C[G₁₂] = ½(−1)^{n(n+1)/2}(2i)ⁿ
[[C[g₁ − g₂] + C|[g₁ + g₂], −C[g₁ − g₂] + C|[g₁ + g₂]], …]` off `∂Γ`. -/
theorem matrixCauchyL2_eq (G : HermMatL2 D) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    matrixCauchyL2 D G Y =
      ((hermConst n / 2) • (cCauchyL2 ((pairOf G).1 - (pairOf G).2) Y +
          cTwistedCauchyL2 ((pairOf G).1 + (pairOf G).2) Y),
        (hermConst n / 2) • (-cCauchyL2 ((pairOf G).1 - (pairOf G).2) Y +
          cTwistedCauchyL2 ((pairOf G).1 + (pairOf G).2) Y)) := by
  have hC := integrable_cauchyIntegrand hY
  have hT := integrable_twistedCauchyIntegrand hY
  have hsub : ∀ f g : HypersurfaceL2 D, 𝔈 (hypersurfaceCauchyL2 D (f - g) Y) =
      𝔈 (hypersurfaceCauchyL2 D f Y) - 𝔈 (hypersurfaceCauchyL2 D g Y) := fun f g => by
    rw [hypersurfaceCauchyL2_sub D hY, map_sub]
  have hadd : ∀ f g : HypersurfaceL2 D, 𝔈 (rotCauchyL2 D (sJSpin n) (f + g) Y) =
      𝔈 (rotCauchyL2 D (sJSpin n) f Y) + 𝔈 (rotCauchyL2 D (sJSpin n) g Y) := fun f g => by
    rw [rotCauchyL2_add hY, map_add]
  simp only [matrixCauchyL2, matrixCauchy, matrixIntegrand_eq]
  refine Prod.ext (complexify_ext ?_ ?_) (complexify_ext ?_ ?_) <;>
    refine (𝔈).injective ?_ <;>
    simp only [hIntegral, complexifyRe_cplx, complexifyIm_cplx, LinearEquiv.apply_symm_apply, reF,
      imF, reF_hermIntegrand, imF_hermIntegrand] <;>
    rw [integral_comb _ _ _ (hC _) (hC _) (hT _) (hT _) (hC _) (hC _) (hT _) (hT _)] <;>
    simp only [integral_cauchyIntegrand, integral_twistedCauchyIntegrand, cCauchyL2,
      cTwistedCauchyL2, complexifyRe_smul, complexifyIm_smul, map_add, map_neg, complexifyRe_cplx,
      complexifyIm_cplx, map_sub, map_smul, pairOf, WithLp.ofLp_sub, WithLp.ofLp_add, Prod.fst_sub,
      Prod.snd_sub, Prod.fst_add, Prod.snd_add, hsub, hadd] <;>
    module

/-! ## Proposition 5.1: the boundary values -/

private theorem HasOuterBoundaryValue.add_of_continuousOn' {F G : 𝔼 → ℛ} {g₁ g₂ : HypersurfaceL2 D}
    (hF : ContinuousOn (cliffordCoordinates F) (domainOuter D))
    (hG : ContinuousOn (cliffordCoordinates G) (domainOuter D))
    (h₁ : HasOuterBoundaryValue D F g₁) (h₂ : HasOuterBoundaryValue D G g₂) :
    HasOuterBoundaryValue D (F + G) (g₁ + g₂) := by
  refine (h₁.add h₂).congr' ?_
  filter_upwards [eventually_memLp_outerTrace hF, eventually_memLp_outerTrace hG] with t ht1 ht2
  rw [← boundaryL2_add ht1 ht2]
  rfl

private theorem HasOuterBoundaryValue.const_smul_of_continuousOn' {F : 𝔼 → ℛ} {g : HypersurfaceL2 D}
    (hF : ContinuousOn (cliffordCoordinates F) (domainOuter D))
    (h : HasOuterBoundaryValue D F g) (c : ℝ) : HasOuterBoundaryValue D (c • F) (c • g) := by
  refine (h.const_smul c).congr' ?_
  filter_upwards [eventually_memLp_outerTrace hF] with t ht
  rw [← boundaryL2_smul c ht]
  rfl

private theorem continuousOn_comb {S : Set 𝔼} {F₁ F₂ : 𝔼 → ℛ} (h₁ : ContinuousOn (cliffordCoordinates F₁) S)
    (h₂ : ContinuousOn (cliffordCoordinates F₂) S) (a : ℝ) :
    ContinuousOn (cliffordCoordinates (a • (F₁ + F₂))) S := by
  have e : cliffordCoordinates (a • (F₁ + F₂)) =
      fun y => a • (cliffordCoordinates F₁ y + cliffordCoordinates F₂ y) := funext fun y => by
    simp [cliffordCoordinates_apply]
  rw [e]
  exact (h₁.add h₂).const_smul a

private theorem continuousOn_rotCauchyL2 (S : Set 𝔼) (hS : S ⊆ (domainBoundary D)ᶜ) (f : HypersurfaceL2 D) :
    ContinuousOn (cliffordCoordinates (rotCauchyL2 D (sJSpin n) f)) S := by
  have e : cliffordCoordinates (rotCauchyL2 D (sJSpin n) f) = fun y => spinAdCoord (sJSpin n)
      (cliffordCoordinates (hypersurfaceCauchyL2 D (spinAdL2 D (star (sJSpin n)) f)) y) :=
    funext fun y => by rw [cliffordCoordinates_apply, cliffordCoordinates_apply, spinAdCoord_apply,
      rotCauchyL2_eq]
  rw [e]
  have h := ((smoothMonogenicOnNhd_iff_of_isOpen (isClosed_domainBoundary D).isOpen_compl).1
    (smoothMonogenicOnNhd_hypersurfaceCauchyL2 D two_le_dim (spinAdL2 D (star (sJSpin n)) f))).1
  exact (spinAdCoord (sJSpin n)).continuous.comp_continuousOn (h.continuousOn.mono hS)

private theorem continuousOn_cauchyL2 (S : Set 𝔼) (hS : S ⊆ (domainBoundary D)ᶜ) (f : HypersurfaceL2 D) :
    ContinuousOn (cliffordCoordinates (hypersurfaceCauchyL2 D f)) S :=
  ((smoothMonogenicOnNhd_iff_of_isOpen (isClosed_domainBoundary D).isOpen_compl).1
    (smoothMonogenicOnNhd_hypersurfaceCauchyL2 D two_le_dim f)).1.continuousOn.mono hS

private theorem cliffordCoordinates_add_pi (F G : 𝔼 → ℛ) :
    cliffordCoordinates (F + G) = cliffordCoordinates F + cliffordCoordinates G :=
  funext fun y => by simp [cliffordCoordinates_apply]

theorem bv_comb_inner (a b σ : ℝ) (x₁ x₂ y₁ y₂ : HypersurfaceL2 D) :
    HasInnerBoundaryValue D
      (a • (σ • hypersurfaceCauchyL2 D x₁ + rotCauchyL2 D (sJSpin n) y₁) +
        b • (σ • hypersurfaceCauchyL2 D x₂ + rotCauchyL2 D (sJSpin n) y₂))
      (a • (σ • (hypersurfaceHilbertData D two_le_dim).cauchyPlus x₁ +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyPlus y₁) +
        b • (σ • (hypersurfaceHilbertData D two_le_dim).cauchyPlus x₂ +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyPlus y₂)) := by
  have hS : domainInner D ⊆ (domainBoundary D)ᶜ := fun Y hY =>
    notMem_domainBoundary_of_mem_domainInner D hY
  have cC := fun x => continuousOn_cauchyL2 (domainInner D) hS x
  have cT := fun y => continuousOn_rotCauchyL2 (domainInner D) hS y
  have cσ : ∀ x, ContinuousOn (cliffordCoordinates (σ • hypersurfaceCauchyL2 D x)) (domainInner D) :=
    fun x => by
      have e : cliffordCoordinates (σ • hypersurfaceCauchyL2 D x) =
          σ • cliffordCoordinates (hypersurfaceCauchyL2 D x) :=
        funext fun y => by simp [cliffordCoordinates_apply]
      rw [e]; exact (cC x).const_smul σ
  have b₁ := HasInnerBoundaryValue.add_of_continuousOn (cσ x₁) (cT y₁)
    (HasInnerBoundaryValue.const_smul_of_continuousOn (cC x₁)
      (hasInnerBoundaryValue_hypersurfaceCauchyL2 two_le_dim x₁) σ)
    (hasInnerBoundaryValue_rotCauchyL2 (sJSpin n) two_le_dim y₁)
  have b₂ := HasInnerBoundaryValue.add_of_continuousOn (cσ x₂) (cT y₂)
    (HasInnerBoundaryValue.const_smul_of_continuousOn (cC x₂)
      (hasInnerBoundaryValue_hypersurfaceCauchyL2 two_le_dim x₂) σ)
    (hasInnerBoundaryValue_rotCauchyL2 (sJSpin n) two_le_dim y₂)
  have c₁ : ContinuousOn (cliffordCoordinates (σ • hypersurfaceCauchyL2 D x₁ +
      rotCauchyL2 D (sJSpin n) y₁)) (domainInner D) := by
    rw [cliffordCoordinates_add_pi]; exact (cσ x₁).add (cT y₁)
  have c₂ : ContinuousOn (cliffordCoordinates (σ • hypersurfaceCauchyL2 D x₂ +
      rotCauchyL2 D (sJSpin n) y₂)) (domainInner D) := by
    rw [cliffordCoordinates_add_pi]; exact (cσ x₂).add (cT y₂)
  have ca : ∀ (c : ℝ) {F : 𝔼 → ℛ}, ContinuousOn (cliffordCoordinates F) (domainInner D) →
      ContinuousOn (cliffordCoordinates (c • F)) (domainInner D) := fun c F hF => by
    have e : cliffordCoordinates (c • F) = c • cliffordCoordinates F :=
      funext fun y => by simp [cliffordCoordinates_apply]
    rw [e]; exact hF.const_smul c
  exact HasInnerBoundaryValue.add_of_continuousOn (ca a c₁) (ca b c₂)
    (HasInnerBoundaryValue.const_smul_of_continuousOn c₁ b₁ a)
    (HasInnerBoundaryValue.const_smul_of_continuousOn c₂ b₂ b)

private theorem bv_comb_outer (a b σ : ℝ) (x₁ x₂ y₁ y₂ : HypersurfaceL2 D) :
    HasOuterBoundaryValue D
      (a • (σ • hypersurfaceCauchyL2 D x₁ + rotCauchyL2 D (sJSpin n) y₁) +
        b • (σ • hypersurfaceCauchyL2 D x₂ + rotCauchyL2 D (sJSpin n) y₂))
      (a • (σ • (hypersurfaceHilbertData D two_le_dim).cauchyMinus x₁ +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyMinus y₁) +
        b • (σ • (hypersurfaceHilbertData D two_le_dim).cauchyMinus x₂ +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyMinus y₂)) := by
  have hS : domainOuter D ⊆ (domainBoundary D)ᶜ := fun Y hY =>
    notMem_domainBoundary_of_mem_domainOuter D hY
  have cC := fun x => continuousOn_cauchyL2 (domainOuter D) hS x
  have cT := fun y => continuousOn_rotCauchyL2 (domainOuter D) hS y
  have cσ : ∀ x, ContinuousOn (cliffordCoordinates (σ • hypersurfaceCauchyL2 D x)) (domainOuter D) :=
    fun x => by
      have e : cliffordCoordinates (σ • hypersurfaceCauchyL2 D x) =
          σ • cliffordCoordinates (hypersurfaceCauchyL2 D x) :=
        funext fun y => by simp [cliffordCoordinates_apply]
      rw [e]; exact (cC x).const_smul σ
  have b₁ := HasOuterBoundaryValue.add_of_continuousOn' (cσ x₁) (cT y₁)
    (HasOuterBoundaryValue.const_smul_of_continuousOn' (cC x₁)
      (hasOuterBoundaryValue_hypersurfaceCauchyL2 two_le_dim x₁) σ)
    (hasOuterBoundaryValue_rotCauchyL2 (sJSpin n) two_le_dim y₁)
  have b₂ := HasOuterBoundaryValue.add_of_continuousOn' (cσ x₂) (cT y₂)
    (HasOuterBoundaryValue.const_smul_of_continuousOn' (cC x₂)
      (hasOuterBoundaryValue_hypersurfaceCauchyL2 two_le_dim x₂) σ)
    (hasOuterBoundaryValue_rotCauchyL2 (sJSpin n) two_le_dim y₂)
  have c₁ : ContinuousOn (cliffordCoordinates (σ • hypersurfaceCauchyL2 D x₁ +
      rotCauchyL2 D (sJSpin n) y₁)) (domainOuter D) := by
    rw [cliffordCoordinates_add_pi]; exact (cσ x₁).add (cT y₁)
  have c₂ : ContinuousOn (cliffordCoordinates (σ • hypersurfaceCauchyL2 D x₂ +
      rotCauchyL2 D (sJSpin n) y₂)) (domainOuter D) := by
    rw [cliffordCoordinates_add_pi]; exact (cσ x₂).add (cT y₂)
  have ca : ∀ (c : ℝ) {F : 𝔼 → ℛ}, ContinuousOn (cliffordCoordinates F) (domainOuter D) →
      ContinuousOn (cliffordCoordinates (c • F)) (domainOuter D) := fun c F hF => by
    have e : cliffordCoordinates (c • F) = c • cliffordCoordinates F :=
      funext fun y => by simp [cliffordCoordinates_apply]
    rw [e]; exact hF.const_smul c
  exact HasOuterBoundaryValue.add_of_continuousOn' (ca a c₁) (ca b c₂)
    (HasOuterBoundaryValue.const_smul_of_continuousOn' c₁ b₁ a)
    (HasOuterBoundaryValue.const_smul_of_continuousOn' c₂ b₂ b)

private theorem matrixCauchyL2_parts (G : HermMatL2 D) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    reF (fun Y => (matrixCauchyL2 D G Y).1) Y = ((hermConst n / 2).re •
        ((1 : ℝ) • hypersurfaceCauchyL2 D (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          rotCauchyL2 D (sJSpin n) (pairOf ((pairOf G).1 + (pairOf G).2)).1) +
      (-(hermConst n / 2).im) •
        ((1 : ℝ) • hypersurfaceCauchyL2 D (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          rotCauchyL2 D (sJSpin n) (pairOf ((pairOf G).1 + (pairOf G).2)).2)) Y ∧
    imF (fun Y => (matrixCauchyL2 D G Y).1) Y = ((hermConst n / 2).re •
        ((1 : ℝ) • hypersurfaceCauchyL2 D (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          rotCauchyL2 D (sJSpin n) (pairOf ((pairOf G).1 + (pairOf G).2)).2) +
      (hermConst n / 2).im •
        ((1 : ℝ) • hypersurfaceCauchyL2 D (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          rotCauchyL2 D (sJSpin n) (pairOf ((pairOf G).1 + (pairOf G).2)).1)) Y ∧
    reF (fun Y => (matrixCauchyL2 D G Y).2) Y = ((hermConst n / 2).re •
        ((-1 : ℝ) • hypersurfaceCauchyL2 D (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          rotCauchyL2 D (sJSpin n) (pairOf ((pairOf G).1 + (pairOf G).2)).1) +
      (-(hermConst n / 2).im) •
        ((-1 : ℝ) • hypersurfaceCauchyL2 D (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          rotCauchyL2 D (sJSpin n) (pairOf ((pairOf G).1 + (pairOf G).2)).2)) Y ∧
    imF (fun Y => (matrixCauchyL2 D G Y).2) Y = ((hermConst n / 2).re •
        ((-1 : ℝ) • hypersurfaceCauchyL2 D (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          rotCauchyL2 D (sJSpin n) (pairOf ((pairOf G).1 + (pairOf G).2)).2) +
      (hermConst n / 2).im •
        ((-1 : ℝ) • hypersurfaceCauchyL2 D (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          rotCauchyL2 D (sJSpin n) (pairOf ((pairOf G).1 + (pairOf G).2)).1)) Y := by
  simp only [reF, imF, matrixCauchyL2_eq G hY, complexifyRe_smul, complexifyIm_smul, map_add,
    map_neg, cCauchyL2, cTwistedCauchyL2, complexifyRe_cplx, complexifyIm_cplx, Pi.add_apply,
    Pi.smul_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

private theorem hsmul_half_value_plus_one (G : HermMatL2 D) :
    hsmul (hermConst n) ((1 / 2 : ℝ) • ((pairOf G).1 + (pairOf ((matrixHilbertData D).H G)).1)) =
      WithLp.toLp 2
        ((hermConst n / 2).re • ((1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyPlus (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyPlus (pairOf ((pairOf G).1 + (pairOf G).2)).1) +
        (-(hermConst n / 2).im) • ((1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyPlus (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyPlus (pairOf ((pairOf G).1 + (pairOf G).2)).2),
        (hermConst n / 2).re • ((1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyPlus (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyPlus (pairOf ((pairOf G).1 + (pairOf G).2)).2) +
        (hermConst n / 2).im • ((1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyPlus (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyPlus (pairOf ((pairOf G).1 + (pairOf G).2)).1)) := by
  refine circL_ext (Prod.ext ?_ ?_) <;>
    simp only [hsmul, WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      matrixHilbertData, HilbertInvolutionData.circ_H, circL_apply, circApply, hermHilbertData,
      hermTwistedHilbertData, HilbertInvolutionData.cauchyPlus_apply, Complex.div_ofNat_re,
      Complex.div_ofNat_im, ContinuousLinearMap.coe_coe, map_sub, map_add] <;>
    module

private theorem hsmul_half_value_plus_two (G : HermMatL2 D) :
    hsmul (hermConst n) ((1 / 2 : ℝ) • ((pairOf G).2 + (pairOf ((matrixHilbertData D).H G)).2)) =
      WithLp.toLp 2
        ((hermConst n / 2).re • ((-1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyPlus (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyPlus (pairOf ((pairOf G).1 + (pairOf G).2)).1) +
        (-(hermConst n / 2).im) • ((-1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyPlus (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyPlus (pairOf ((pairOf G).1 + (pairOf G).2)).2),
        (hermConst n / 2).re • ((-1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyPlus (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyPlus (pairOf ((pairOf G).1 + (pairOf G).2)).2) +
        (hermConst n / 2).im • ((-1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyPlus (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyPlus (pairOf ((pairOf G).1 + (pairOf G).2)).1)) := by
  refine circL_ext (Prod.ext ?_ ?_) <;>
    simp only [hsmul, WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      matrixHilbertData, HilbertInvolutionData.circ_H, circL_apply, circApply, hermHilbertData,
      hermTwistedHilbertData, HilbertInvolutionData.cauchyPlus_apply, Complex.div_ofNat_re,
      Complex.div_ofNat_im, ContinuousLinearMap.coe_coe, map_sub, map_add, WithLp.ofLp_neg, Prod.fst_neg,
      Prod.snd_neg] <;>
    module

private theorem hsmul_half_value_minus_one (G : HermMatL2 D) :
    hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).1 + (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).1) =
      WithLp.toLp 2
        ((hermConst n / 2).re • ((1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyMinus (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyMinus (pairOf ((pairOf G).1 + (pairOf G).2)).1) +
        (-(hermConst n / 2).im) • ((1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyMinus (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyMinus (pairOf ((pairOf G).1 + (pairOf G).2)).2),
        (hermConst n / 2).re • ((1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyMinus (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyMinus (pairOf ((pairOf G).1 + (pairOf G).2)).2) +
        (hermConst n / 2).im • ((1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyMinus (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyMinus (pairOf ((pairOf G).1 + (pairOf G).2)).1)) := by
  refine circL_ext (Prod.ext ?_ ?_) <;>
    simp only [hsmul, WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      matrixHilbertData, HilbertInvolutionData.circ_H, circL_apply, circApply, hermHilbertData,
      hermTwistedHilbertData, HilbertInvolutionData.cauchyMinus_apply, Complex.div_ofNat_re,
      Complex.div_ofNat_im, ContinuousLinearMap.coe_coe, map_sub, map_add] <;>
    module

private theorem hsmul_half_value_minus_two (G : HermMatL2 D) :
    hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).2 + (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).2) =
      WithLp.toLp 2
        ((hermConst n / 2).re • ((-1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyMinus (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyMinus (pairOf ((pairOf G).1 + (pairOf G).2)).1) +
        (-(hermConst n / 2).im) • ((-1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyMinus (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyMinus (pairOf ((pairOf G).1 + (pairOf G).2)).2),
        (hermConst n / 2).re • ((-1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyMinus (pairOf ((pairOf G).1 - (pairOf G).2)).2 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyMinus (pairOf ((pairOf G).1 + (pairOf G).2)).2) +
        (hermConst n / 2).im • ((-1 : ℝ) •
            (hypersurfaceHilbertData D two_le_dim).cauchyMinus (pairOf ((pairOf G).1 - (pairOf G).2)).1 +
          (rotHilbertData D (sJSpin n) two_le_dim).cauchyMinus (pairOf ((pairOf G).1 + (pairOf G).2)).1)) := by
  refine circL_ext (Prod.ext ?_ ?_) <;>
    simp only [hsmul, WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      matrixHilbertData, HilbertInvolutionData.circ_H, circL_apply, circApply, hermHilbertData,
      hermTwistedHilbertData, HilbertInvolutionData.cauchyMinus_apply, Complex.div_ofNat_re,
      Complex.div_ofNat_im, ContinuousLinearMap.coe_coe, map_sub, map_add, WithLp.ofLp_neg, Prod.fst_neg,
      Prod.snd_neg] <;>
    module


/-- **[BDKDeS08, Proposition 5.1], from `Γ⁺`**: the boundary value of `C[G₁₂]` is
`(−1)^{n(n+1)/2}(2i)ⁿ (½ G₁₂ + ½ 𝐇[G₁₂])`. -/
theorem hasInnerBoundaryValue_matrixCauchyL2 (G : HermMatL2 D) :
    HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 D G Y).1)
        (hsmul (hermConst n) ((1 / 2 : ℝ) • ((pairOf G).1 + (pairOf ((matrixHilbertData D).H G)).1))) ∧
      HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 D G Y).2)
        (hsmul (hermConst n) ((1 / 2 : ℝ) • ((pairOf G).2 + (pairOf ((matrixHilbertData D).H G)).2))) := by
  have hp := fun Y (hY : Y ∈ domainInner D) =>
    matrixCauchyL2_parts G (notMem_domainBoundary_of_mem_domainInner D hY)
  rw [hsmul_half_value_plus_one, hsmul_half_value_plus_two]
  exact ⟨⟨(bv_comb_inner _ _ _ _ _ _ _).congr fun Y hY => (hp Y hY).1.symm,
      (bv_comb_inner _ _ _ _ _ _ _).congr fun Y hY => (hp Y hY).2.1.symm⟩,
    ⟨(bv_comb_inner _ _ _ _ _ _ _).congr fun Y hY => (hp Y hY).2.2.1.symm,
      (bv_comb_inner _ _ _ _ _ _ _).congr fun Y hY => (hp Y hY).2.2.2.symm⟩⟩

/-- **[BDKDeS08, Proposition 5.1], from `Γ⁻`**: the boundary value of `C[G₁₂]` is
`(−1)^{n(n+1)/2}(2i)ⁿ (−½ G₁₂ + ½ 𝐇[G₁₂])`. -/
theorem hasOuterBoundaryValue_matrixCauchyL2 (G : HermMatL2 D) :
    (HasOuterBoundaryValue D (reF fun Y => (matrixCauchyL2 D G Y).1)
        (pairOf (hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).1 +
          (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).1))).1 ∧
      HasOuterBoundaryValue D (imF fun Y => (matrixCauchyL2 D G Y).1)
        (pairOf (hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).1 +
          (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).1))).2) ∧
    (HasOuterBoundaryValue D (reF fun Y => (matrixCauchyL2 D G Y).2)
        (pairOf (hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).2 +
          (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).2))).1 ∧
      HasOuterBoundaryValue D (imF fun Y => (matrixCauchyL2 D G Y).2)
        (pairOf (hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).2 +
          (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).2))).2) := by
  have hp := fun Y (hY : Y ∈ domainOuter D) =>
    matrixCauchyL2_parts G (notMem_domainBoundary_of_mem_domainOuter D hY)
  rw [hsmul_half_value_minus_one, hsmul_half_value_minus_two]
  exact ⟨⟨(bv_comb_outer _ _ _ _ _ _ _).congr fun Y hY => (hp Y hY).1.symm,
      (bv_comb_outer _ _ _ _ _ _ _).congr fun Y hY => (hp Y hY).2.1.symm⟩,
    ⟨(bv_comb_outer _ _ _ _ _ _ _).congr fun Y hY => (hp Y hY).2.2.1.symm,
      (bv_comb_outer _ _ _ _ _ _ _).congr fun Y hY => (hp Y hY).2.2.2.symm⟩⟩

/-! ## Theorem 4.1 and Corollary 4.1 -/

variable (D) in
/-- The class in `L²(∂Γ; ℂ_{2n})` of the boundary values of a `ℂ_{2n}`-valued function. -/
def hermBoundary (g : 𝔼 → 𝔸) : HermL2 D :=
  WithLp.toLp 2 (boundaryL2 D (fun ζ => reF g (𝔢 ζ)), boundaryL2 D (fun ζ => imF g (𝔢 ζ)))

variable (D) in
/-- The circulant matrix of the boundary values of `g₁`, `g₂`. -/
def hermBoundaryMat (g₁ g₂ : 𝔼 → 𝔸) : HermMatL2 D :=
  WithLp.toLp 2 (hermBoundary D g₁, hermBoundary D g₂)

private theorem memLp_trace {f : 𝔼 → ℛ} {U : Set 𝔼} (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) : MemLp (fun ζ => κ (f (𝔢 ζ))) 2 D.surfaceMeasure := by
  refine memLp_of_continuousOn ?_
  have h := hf.continuousOn.comp (𝔢).continuous.continuousOn fun ζ hζ =>
    hsub (domainBoundary_subset_closure_domainInner D
      ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ))
  simpa [Function.comp_def, cliffordCoordinates_apply] using h

private theorem cliffordContDiffOn_sub {f g : 𝔼 → ℛ} {U : Set 𝔼} (hf : CliffordContDiffOn 1 f U)
    (hg : CliffordContDiffOn 1 g U) : CliffordContDiffOn 1 (fun y => f y - g y) U := by
  unfold CliffordContDiffOn at *
  have e : cliffordCoordinates (fun y => f y - g y) =
      fun y => cliffordCoordinates f y - cliffordCoordinates g y :=
    funext fun y => by simp [cliffordCoordinates_apply]
  rw [e]; exact hf.sub hg

private theorem cliffordContDiffOn_add {f g : 𝔼 → ℛ} {U : Set 𝔼} (hf : CliffordContDiffOn 1 f U)
    (hg : CliffordContDiffOn 1 g U) : CliffordContDiffOn 1 (fun y => f y + g y) U := by
  unfold CliffordContDiffOn at *
  have e : cliffordCoordinates (fun y => f y + g y) =
      fun y => cliffordCoordinates f y + cliffordCoordinates g y :=
    funext fun y => by simp [cliffordCoordinates_apply]
  rw [e]; exact hf.add hg

theorem cliffordContDiffOn_spinAd (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1)))
    {f : 𝔼 → ℛ} {U : Set 𝔼} (hf : CliffordContDiffOn 1 f U) :
    CliffordContDiffOn 1 (fun y => spinAd s (f y)) U := by
  unfold CliffordContDiffOn at *
  rw [cliffordCoordinates_spinAd]
  exact (spinAdCoord s).contDiff.comp_contDiffOn hf

theorem rotCauchyL2_boundaryL2 {u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ}
    (hu : MemLp (fun ζ => κ (u ζ)) 2 D.surfaceMeasure) (Y : 𝔼) :
    rotCauchyL2 D (sJSpin n) (boundaryL2 D u) Y = rotCauchy D (sJSpin n) u Y := by
  unfold rotCauchyL2 rotCauchy
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [boundaryL2_ae_eq hu] with ζ hζ
  rw [hζ, LinearEquiv.symm_apply_apply]

/-- The hypotheses of Theorem 4.1: `g₁`, `g₂` of class `C¹` on an open `U ⊇ closure Γ⁺` and
`[[g₁, g₂], [g₂, g₁]]` H-monogenic in `Γ⁺`. -/
structure HMonogenicData (g₁ g₂ : 𝔼 → 𝔸) (U : Set 𝔼) : Prop where
  isOpen : IsOpen U
  subset : closure (domainInner D) ⊆ U
  re₁ : CliffordContDiffOn 1 (reF g₁) U
  im₁ : CliffordContDiffOn 1 (imF g₁) U
  re₂ : CliffordContDiffOn 1 (reF g₂) U
  im₂ : CliffordContDiffOn 1 (imF g₂) U
  hmon : ∀ x ∈ domainInner D, IsHMonogenicAt g₁ g₂ x

theorem HMonogenicData.system {g₁ g₂ : 𝔼 → 𝔸} {U : Set 𝔼} (h : HMonogenicData (D := D) g₁ g₂ U)
    {x : 𝔼} (hx : x ∈ domainInner D) :
    cDirac (g₁ - g₂) x = 0 ∧ cDiracJ (g₁ + g₂) x = 0 := by
  have hxU : x ∈ U := h.subset (subset_closure hx)
  have hd : ∀ {f : 𝔼 → ℛ}, CliffordContDiffOn 1 f U → DifferentiableAt ℝ (cliffordCoordinates f) x :=
    fun hf => (hf.differentiableOn (by norm_num) x hxU).differentiableAt (h.isOpen.mem_nhds hxU)
  exact (isHMonogenicAt_iff ⟨hd h.re₁, hd h.im₁⟩ ⟨hd h.re₂, hd h.im₂⟩).1 (h.hmon x hx)

open Classical in
theorem HMonogenicData.cauchy_parts {g₁ g₂ : 𝔼 → 𝔸} {U : Set 𝔼} (h : HMonogenicData (D := D) g₁ g₂ U)
    {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) :
    cCauchyL2 ((pairOf (hermBoundaryMat D g₁ g₂)).1 - (pairOf (hermBoundaryMat D g₁ g₂)).2) Y =
        (if Y ∈ domainInner D then cplx (reF g₁ Y - reF g₂ Y) (imF g₁ Y - imF g₂ Y) else 0) ∧
      cTwistedCauchyL2 ((pairOf (hermBoundaryMat D g₁ g₂)).1 + (pairOf (hermBoundaryMat D g₁ g₂)).2) Y =
        (if Y ∈ domainInner D then cplx (reF g₁ Y + reF g₂ Y) (imF g₁ Y + imF g₂ Y) else 0) := by
  have m := fun {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) => memLp_trace h.subset hf
  have hsys := fun x (hx : x ∈ domainInner D) => h.system hx
  have dU : ∀ x ∈ domainInner D, smoothDirac (fun y => reF g₁ y - reF g₂ y) x = 0 ∧
      smoothDirac (fun y => imF g₁ y - imF g₂ y) x = 0 := fun x hx => by
    have := (hsys x hx).1
    rw [cDirac, cplx_eq_zero_iff, reF_sub, imF_sub] at this
    exact this
  have dW : ∀ x ∈ domainInner D, rotDirac (sJSpin n) (fun y => reF g₁ y + reF g₂ y) x = 0 ∧
      rotDirac (sJSpin n) (fun y => imF g₁ y + imF g₂ y) x = 0 := fun x hx => by
    have := (hsys x hx).2
    rw [cDiracJ, cplx_eq_zero_iff, reF_add, imF_add] at this
    exact this
  have eC : ∀ {f g : 𝔼 → ℛ}, CliffordContDiffOn 1 f U → CliffordContDiffOn 1 g U →
      (∀ x ∈ domainInner D, smoothDirac (fun y => f y - g y) x = 0) →
      hypersurfaceCauchyL2 D (boundaryL2 D (fun ζ => f (𝔢 ζ)) - boundaryL2 D (fun ζ => g (𝔢 ζ))) Y =
        if Y ∈ domainInner D then f Y - g Y else 0 := fun {f g} hf hg hD => by
    rw [← boundaryL2_sub (m hf) (m hg), hypersurfaceCauchyL2_boundaryL2 (m (cliffordContDiffOn_sub hf hg))]
    split_ifs with hYi
    · exact hypersurfaceCauchy_of_mem_domainInner D hYi (f := fun y => f y - g y) h.isOpen
        h.subset (cliffordContDiffOn_sub hf hg) fun x hx => hD x hx
    · exact hypersurfaceCauchy_of_mem_domainOuter D (hY.resolve_left hYi)
        (f := fun y => f y - g y) h.isOpen h.subset (cliffordContDiffOn_sub hf hg)
        fun x hx => hD x hx
  have eT : ∀ {f g : 𝔼 → ℛ}, CliffordContDiffOn 1 f U → CliffordContDiffOn 1 g U →
      (∀ x ∈ domainInner D, rotDirac (sJSpin n) (fun y => f y + g y) x = 0) →
      rotCauchyL2 D (sJSpin n) (boundaryL2 D (fun ζ => f (𝔢 ζ)) + boundaryL2 D (fun ζ => g (𝔢 ζ))) Y =
        if Y ∈ domainInner D then f Y + g Y else 0 := fun {f g} hf hg hD => by
    rw [← boundaryL2_add (m hf) (m hg), rotCauchyL2_boundaryL2 (m (cliffordContDiffOn_add hf hg))]
    split_ifs with hYi
    · exact rotCauchy_of_mem_domainInner (sJSpin n) hYi (f := fun y => f y + g y) h.isOpen
        h.subset (cliffordContDiffOn_spinAd _ (cliffordContDiffOn_add hf hg)) fun x hx => hD x hx
    · exact rotCauchy_of_mem_domainOuter (sJSpin n) (hY.resolve_left hYi)
        (f := fun y => f y + g y) h.isOpen h.subset
        (cliffordContDiffOn_spinAd _ (cliffordContDiffOn_add hf hg)) fun x hx => hD x hx
  have c1 := eC h.re₁ h.re₂ fun x hx => (dU x hx).1
  have c2 := eC h.im₁ h.im₂ fun x hx => (dU x hx).2
  have t1 := eT h.re₁ h.re₂ fun x hx => (dW x hx).1
  have t2 := eT h.im₁ h.im₂ fun x hx => (dW x hx).2
  simp only [cCauchyL2, cTwistedCauchyL2, hermBoundaryMat, hermBoundary, pairOf, WithLp.ofLp_toLp,
    WithLp.ofLp_sub, WithLp.ofLp_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at c1 c2 t1 t2 ⊢
  rw [c1, c2, t1, t2]
  split_ifs <;> simp [cplx]

open Classical in
/-- **[BDKDeS08, Theorem 4.1]**: for `G₁₂` H-monogenic and `C¹` near `closure Γ⁺`,
`∫_{∂Γ} 𝓔(Z − V) dΣ G₁₂ = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)` in `Γ⁺`. -/
theorem matrixCauchy_of_hMonogenic_inner {g₁ g₂ : 𝔼 → 𝔸} {U : Set 𝔼}
    (h : HMonogenicData (D := D) g₁ g₂ U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    matrixCauchyL2 D (hermBoundaryMat D g₁ g₂) Y = (hermConst n • g₁ Y, hermConst n • g₂ Y) := by
  obtain ⟨c1, c2⟩ := h.cauchy_parts (Or.inl hY)
  rw [matrixCauchyL2_eq _ (notMem_domainBoundary_of_mem_domainInner D hY), c1, c2]
  simp only [hY, ↓reduceIte]
  refine Prod.ext (complexify_ext ?_ ?_) (complexify_ext ?_ ?_) <;>
    simp only [complexifyRe_smul, complexifyIm_smul, map_add, map_neg, complexifyRe_cplx,
      complexifyIm_cplx, Complex.div_ofNat_re, Complex.div_ofNat_im, reF, imF] <;>
    module

open Classical in
/-- **[BDKDeS08, Theorem 4.1]**: the same integral vanishes in `Γ⁻`. -/
theorem matrixCauchy_of_hMonogenic_outer {g₁ g₂ : 𝔼 → 𝔸} {U : Set 𝔼}
    (h : HMonogenicData (D := D) g₁ g₂ U) {Y : 𝔼} (hY : Y ∈ domainOuter D) :
    matrixCauchyL2 D (hermBoundaryMat D g₁ g₂) Y = 0 := by
  have hYi : Y ∉ domainInner D := fun h' => by
    have h1 : D.ρ ((𝔢).symm Y) < 0 := h'
    have h2 : 0 < D.ρ ((𝔢).symm Y) := hY
    linarith
  obtain ⟨c1, c2⟩ := h.cauchy_parts (Or.inr hY)
  rw [matrixCauchyL2_eq _ (notMem_domainBoundary_of_mem_domainOuter D hY), c1, c2]
  simp [hYi]

/-- For `g₂ = 0` the hypotheses of Theorem 4.1 are those of Corollary 4.1: `g` of class `C¹` near
`closure Γ⁺` and h-monogenic in `Γ⁺` (`∂_X g = 0 = ∂_{X|} g`). -/
theorem HMonogenicData.of_hMonogenic {g : 𝔼 → 𝔸} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) (hre : CliffordContDiffOn 1 (reF g) U)
    (him : CliffordContDiffOn 1 (imF g) U)
    (hg : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    HMonogenicData (D := D) g 0 U := by
  have e1 : cliffordCoordinates (reF (0 : 𝔼 → 𝔸)) = fun _ => 0 :=
    funext fun y => by simp [reF, cliffordCoordinates_apply]
  have e2 : cliffordCoordinates (imF (0 : 𝔼 → 𝔸)) = fun _ => 0 :=
    funext fun y => by simp [imF, cliffordCoordinates_apply]
  have z1 : CliffordContDiffOn 1 (reF (0 : 𝔼 → 𝔸)) U := by
    unfold CliffordContDiffOn; rw [e1]; exact contDiffOn_const
  have z2 : CliffordContDiffOn 1 (imF (0 : 𝔼 → 𝔸)) U := by
    unfold CliffordContDiffOn; rw [e2]; exact contDiffOn_const
  refine ⟨hU, hsub, hre, him, z1, z2, fun x hx => ?_⟩
  have hxU : x ∈ U := hsub (subset_closure hx)
  have hd : ∀ {f : 𝔼 → ℛ}, CliffordContDiffOn 1 f U → DifferentiableAt ℝ (cliffordCoordinates f) x :=
    fun hf => (hf.differentiableOn (by norm_num) x hxU).differentiableAt (hU.mem_nhds hxU)
  rw [isHMonogenicAt_iff ⟨hd hre, hd him⟩ ⟨hd z1, hd z2⟩, sub_zero, add_zero]
  exact hg x hx

/-! ## The recalled identities of §§2–4 -/

/-- **h-monogenicity through `∂_Z`, `∂_{Z†}`** [BDKDeS08, §2, p. 5]: `∂_X g = 0 = ∂_{X|} g` iff
`∂_Z g = 0 = ∂_{Z†} g`, at every point. -/
theorem cDirac_eq_zero_and_iff (g : 𝔼 → 𝔸) (x : 𝔼) :
    (cDirac g x = 0 ∧ cDiracJ g x = 0) ↔ (hDiracZ g x = 0 ∧ hDiracZDagger g x = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    simp [hDiracZ, hDiracZDagger, h1, h2]
  · rintro ⟨h1, h2⟩
    have e1 : cDirac g x = (-2 : ℂ) • hDiracZ g x + (2 : ℂ) • hDiracZDagger g x := by
      simp only [hDiracZ, hDiracZDagger]; module
    have e2 : cDiracJ g x = (-2 * Complex.I) • (hDiracZ g x + hDiracZDagger g x) := by
      simp only [hDiracZ, hDiracZDagger, smul_add, smul_sub, smul_smul]
      match_scalars <;> first | ring1 | (ring_nf; simp [Complex.I_sq])
    simp [e1, e2, h1, h2]

/-- **`G₀ = [[g, 0], [0, g]]` is H-monogenic iff `g` is h-monogenic** [BDKDeS08, §4, p. 9]. -/
theorem isHMonogenicAt_zero_iff {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x) :
    IsHMonogenicAt g 0 x ↔ cDirac g x = 0 ∧ cDiracJ g x = 0 := by
  have h0 : PartsDifferentiableAt (0 : 𝔼 → 𝔸) x := by
    have e1 : cliffordCoordinates (reF (0 : 𝔼 → 𝔸)) = fun _ => 0 :=
      funext fun y => by simp [reF, cliffordCoordinates_apply]
    have e2 : cliffordCoordinates (imF (0 : 𝔼 → 𝔸)) = fun _ => 0 :=
      funext fun y => by simp [imF, cliffordCoordinates_apply]
    exact ⟨by rw [e1]; exact differentiableAt_const _, by rw [e2]; exact differentiableAt_const _⟩
  rw [isHMonogenicAt_iff hg h0, sub_zero, add_zero]

theorem tendsto_rotFundamentalSolution_cocompact
    (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1))) :
    Tendsto (cliffordCoordinates (rotFundamentalSolution s)) (cocompact _) (𝓝 0) := by
  have h := ((spinAdCoord s).continuous.tendsto 0).comp
    (tendsto_cliffordCoordinates_fundamentalSolution_cocompact (n := n + 1 + n + 1) (by omega))
  rw [map_zero] at h
  refine h.congr fun x => ?_
  simp [rotFundamentalSolution, cliffordCoordinates_apply, spinAdCoord_apply]

/-- **(4.1)**: `𝓔(Z) → 0` and `𝓔†(Z) → 0` as `|Z| → ∞`, on both parts. -/
theorem tendsto_hermKernel_cocompact :
    Tendsto (cliffordCoordinates (reF (hermKernel (n := n)))) (cocompact _) (𝓝 0) ∧
      Tendsto (cliffordCoordinates (imF (hermKernel (n := n)))) (cocompact _) (𝓝 0) ∧
      Tendsto (cliffordCoordinates (reF (hermKernelDagger (n := n)))) (cocompact _) (𝓝 0) ∧
      Tendsto (cliffordCoordinates (imF (hermKernelDagger (n := n)))) (cocompact _) (𝓝 0) := by
  have hE := tendsto_cliffordCoordinates_fundamentalSolution_cocompact (n := n + 1 + n + 1)
    (by omega)
  have hJ := tendsto_rotFundamentalSolution_cocompact (sJSpin n)
  have e1 : cliffordCoordinates (reF (hermKernel (n := n))) =
      fun x => -cliffordCoordinates (fundamentalSolution _) x :=
    funext fun x => by simp [reF, hermKernel, cliffordCoordinates_apply, complexifyRe_tmul]
  have e2 : cliffordCoordinates (imF (hermKernel (n := n))) =
      fun x => -cliffordCoordinates (rotFundamentalSolution (sJSpin n)) x :=
    funext fun x => by simp [imF, hermKernel, cliffordCoordinates_apply, complexifyIm_tmul]
  have e3 : cliffordCoordinates (reF (hermKernelDagger (n := n))) =
      fun x => cliffordCoordinates (fundamentalSolution _) x :=
    funext fun x => by simp [reF, hermKernelDagger, cliffordCoordinates_apply, complexifyRe_tmul]
  have e4 : cliffordCoordinates (imF (hermKernelDagger (n := n))) =
      fun x => -cliffordCoordinates (rotFundamentalSolution (sJSpin n)) x :=
    funext fun x => by simp [imF, hermKernelDagger, cliffordCoordinates_apply, complexifyIm_tmul]
  rw [e1, e2, e3, e4]
  exact ⟨by simpa using hE.neg, by simpa using hJ.neg, hE, by simpa using hJ.neg⟩

end CliffordAnalysis
