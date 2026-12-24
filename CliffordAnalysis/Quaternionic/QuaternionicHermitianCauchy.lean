/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianBoundaryDerivative
public import CliffordAnalysis.Quaternionic.QuaternionicSpin

/-!
# The quaternionic and `osp(4|2)` Cauchy integral formulae

[BDeSLS20, §§5–7] (pp. 17–26), on top of the Hermitean Cauchy integral formulae of [BDKDeSPS09]
(`Hermitian/HermitianStokes.lean`, `Hermitian/MatrixCauchy.lean`). On a smooth domain `D` of
`ℝ^{2n}` (dimension `n + 1 + n + 1`, the paper's `n` being `n + 1`), for `ℂ_{2n}`-valued functions
(`𝔸 = ℂ ⊗ ℝ_{0,2n}`, on their real and imaginary parts):

* **the conjugation transfer**, for an arbitrary spin element `t`: `φ_t(a + ib) = t a t̄ + i t b t̄`
  (`cSpinAd`, multiplicative, complex-linear, commuting with the boundary integral:
  `hIntegral_cSpinAd`, `hIntegral_cSpinAd_mul_mul`); the `t`-twisted objects are defined as the
  rotated ones, `𝓔^J = −(E_t + iE_{t s_J})`, `𝓔^{†J}`, `dσ_z^J`, `dσ_z^{†J}`
  (`hermKernelT`, `hermKernelDaggerT`, `hermSurfaceT`, `hermSurfaceDaggerT`), `∂_J`, `∂_{J𝒥}`
  (`cDiracT`, `cDiracTJ`, the Dirac operator rotated by `t` and by `t s_J`, `cRotDirac`),
  `∂_z^J = −¼(∂_J − i∂_{J𝒥})`, `∂_z^{†J} = ¼(∂_J + i∂_{J𝒥})` (`hDiracZT`, `hDiracZDaggerT`), and each
  is `φ_t` of its Hermitean counterpart (`hermKernelT_eq`, …, `hDiracZT_eq`); hence the J-Cauchy
  integral is the conjugate of the Hermitean one (`matrixCauchyT_eq`), a pair is J-H-monogenic iff
  its `φ_t⁻¹`-conjugate is H-monogenic (`isHMonogenicAtT_iff`), and [BDKDeSPS09, Theorems 4.4,
  4.5] hold for the J-objects (`matrixCauchyT_eq_of_isHMonogenicAtT`,
  `matrixCauchyT_eq_of_hMonogenicT`);
* **Definition 1** (`IsQuatMonogenicAt`) and its complex form (p. 18, `isQuatMonogenicAt_iff`);
  **Definition 2** (`IsQuatMatMonogenicAt`) and the remark on `G₀ = diag(g, 0, g, 0)`
  (`isQuatMatMonogenicAt_diag_iff`); **Proposition 6** (`quatMatrixCauchy_eq`, with `O` in `Γ⁻`);
  **Corollary 1**, (28) and (30) (`quatCauchy_hermitean`), (29) and (31) (`quatCauchy_twisted`);
* **the paper's `J_{4p}`** (p. 17): for `p = q + 1` (`n = q + 1 + q`, `n + 1 = p + p`), the spin
  element `s_J` of [BDeSELS14] (`paperJSpin`) has `t X t̄ = J_{4p}[X]` (`spinAd_paperJSpin_ι`), the
  library's `𝒥` is `−I_{4p}` (`spinAd_sJSpin_ι`), `J` anticommutes with `I`
  (`quaternionicJMap_mul_complexI`) and `t s_J` realizes `−K_{4p}` (`paperJSpin_mul_sJSpin_ι`), so
  Definition 1 for `paperJSpin` is the printed system `{∂F = 0, ∂_I F = 0, ∂_J F = 0, ∂_K F = 0}`;
* **§7**: `P = Σₖ 𝔣_{2k}𝔣_{2k−1}` (`ospP`, pairing `(2k − 1, 2k) ↦ (cIdx k, dIdx k)`), the Euler-like
  operator `𝓔 = Σₖ z_{2k−1}∂_{z̄_{2k}} − z_{2k}∂_{z̄_{2k−1}}` on `ℂ_{4p}`-valued functions (`ospE`, with
  `∂_{z̄ⱼ}` on both parts, `cDzbar`) and on complex functions (`ospEScalar`); **Definition 3**
  (`IsOspMonogenicAt`); **Theorem 1**, (32), (33) (`ospCauchy_hermitean`, `ospCauchy_twisted`) and
  (36), (37) (`ospCauchy_euler_hermitean`, `ospCauchy_euler_twisted`): `𝓔` applied to (32), (33),
  differentiated under the integral sign (`hasFDerivAt_hIntegral_smul`, through the coordinates
  `cCoordEquiv` and the general `ospE_cauchyRep_eq_zero`); **Remark 4**: the four kernels
  (`ospE_hermKernel_sub`, `ospE_hermKernelDagger_sub`, `ospE_hermKernelT_sub`,
  `ospE_hermKernelDaggerT_sub`), with the radial factor
  `𝓔_Y[2/(a_{4p}ρ^{4p})] = (4p/(a_{4p}ρ^{4p+2})) Σₖ (z_{2k−1}v_{2k} − z_{2k}v_{2k−1})` (`ospRadial`), as
  printed;
* **Example 2 is false as printed** (`example2_printed`): for `p = 1`, `V = z₂ ∈ Ker 𝓔` (holomorphic)
  and `f = 𝔣₁† I ∈ 𝕊¹₁` (`P f = 0`, `ospP_mul_example2Spinor`), `H = V f` is not quaternionic
  monogenic, `∂_z(z₂ 𝔣₁† I) = 𝔣₂† 𝔣₁† I ≠ 0` (`hDiracZ_smul_const`, `dzC_zC`); what holds for every
  `p` is that `V f` is in `Ker P` and `Ker 𝓔`, so it is `osp(4|2)`-monogenic iff quaternionic
  monogenic (`isOspMonogenicAt_smul_const_iff`).

**Departures (library normalizations).** The paper's `dσ_z`, `dσ_{z†}` are the library's
`hermSurface`, `−hermSurfaceDagger` (constant multiples of the printed forms), so the constant
`1/(−4)^p = 1/(−2i)^{2p}` becomes `1/hermConst`, i.e. the formulae read `∫ … = hermConst • g`; the
library's Witt basis is the negative of the paper's (`𝔣 = −f`) and `𝒥 = −I`, which leaves the
printed forms of `z`, `z^J`, `P`, `𝓔` and of the kernels unchanged; the twisted objects are defined
for an arbitrary spin element `t` (any orthogonal structure in the image of `Spin`), the paper's
`J_{4p}` being `paperJSpin`; (36), (37) and Remark 4 have `𝓔` acting in the interior point `Y`
(the paper's `X`, hermitian variable `z`), the boundary point `ζ` (the paper's `Y`, `v`) fixed;
Remark 4's last two kernels are stated as `φ_t` of the hermitian vectors (`J[v − z] = v^J − z^J` as
printed, and `φ_t(z^J)`, printed `−z`). The identities (34), (35) (`ospCauchy_split`) are the
split identities of Corollary 1, their `J`-half being `φ_t` of the Hermitean one by
`hIntegral_cSpinAd_mul_mul`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct

namespace CliffordAnalysis

/-! ## The conjugation `φ_t = id ⊗ (a ↦ t a t̄)` of `ℂ_{2n}` -/

section Transfer

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))

/-- `(st) a (st)‾ = s (t a t̄) s̄`. -/
private theorem spinAd_mul_spin (s t : 𝕊) (a : ℛ) : spinAd (s * t) a = spinAd s (spinAd t a) := by
  simp only [spinAd_apply, Submonoid.coe_mul, star_mul, mul_assoc]

/-- **The conjugation `φ_t(a + ib) = t a t̄ + i t b t̄`** of `ℂ_{2n}` by a spin element `t`, acting on
the real and imaginary parts. -/
def cSpinAd (t : 𝕊) (x : 𝔸) : 𝔸 :=
  cplx (spinAd t (complexifyRe x)) (spinAd t (complexifyIm x))

/-- `Re φ_t(x) = t (Re x) t̄`. -/
@[simp] theorem complexifyRe_cSpinAd (t : 𝕊) (x : 𝔸) :
    complexifyRe (cSpinAd t x) = spinAd t (complexifyRe x) := complexifyRe_cplx _ _

/-- `Im φ_t(x) = t (Im x) t̄`. -/
@[simp] theorem complexifyIm_cSpinAd (t : 𝕊) (x : 𝔸) :
    complexifyIm (cSpinAd t x) = spinAd t (complexifyIm x) := complexifyIm_cplx _ _

/-- `φ_t(a + ib) = t a t̄ + i t b t̄`. -/
private theorem cSpinAd_cplx (t : 𝕊) (a b : ℛ) : cSpinAd t (cplx a b) = cplx (spinAd t a) (spinAd t b) := by
  simp [cSpinAd]

/-- `φ_t(1 ⊗ a) = 1 ⊗ t a t̄`. -/
@[simp] theorem cSpinAd_one_tmul (t : 𝕊) (a : ℛ) :
    cSpinAd t ((1 : ℂ) ⊗ₜ a) = (1 : ℂ) ⊗ₜ spinAd t a := by
  refine complexify_ext ?_ ?_ <;> simp

/-- `φ_t` is additive. -/
@[simp] theorem cSpinAd_add (t : 𝕊) (x y : 𝔸) : cSpinAd t (x + y) = cSpinAd t x + cSpinAd t y := by
  refine complexify_ext ?_ ?_ <;> simp

/-- `φ_t` commutes with subtraction. -/
@[simp] theorem cSpinAd_sub (t : 𝕊) (x y : 𝔸) : cSpinAd t (x - y) = cSpinAd t x - cSpinAd t y := by
  refine complexify_ext ?_ ?_ <;> simp

/-- `φ_t` commutes with negation. -/
@[simp] theorem cSpinAd_neg (t : 𝕊) (x : 𝔸) : cSpinAd t (-x) = -cSpinAd t x := by
  refine complexify_ext ?_ ?_ <;> simp

/-- `φ_t(0) = 0`. -/
@[simp] theorem cSpinAd_zero (t : 𝕊) : cSpinAd t (0 : 𝔸) = 0 := by
  refine complexify_ext ?_ ?_ <;> simp

/-- `φ_t` is complex-linear. -/
@[simp] theorem cSpinAd_smul (t : 𝕊) (z : ℂ) (x : 𝔸) : cSpinAd t (z • x) = z • cSpinAd t x := by
  refine complexify_ext ?_ ?_ <;> simp [complexifyRe_smul, complexifyIm_smul]

/-- `φ_t` is multiplicative. -/
@[simp] theorem cSpinAd_mul (t : 𝕊) (x y : 𝔸) : cSpinAd t (x * y) = cSpinAd t x * cSpinAd t y := by
  conv_lhs => rw [eq_cplx x, eq_cplx y, cplx_mul]
  rw [cSpinAd, cSpinAd, cSpinAd, cplx_mul, complexifyRe_cplx, complexifyIm_cplx]
  simp only [map_sub, map_add, spinAd_mul]

/-- `φ_t̄ ∘ φ_t = id`. -/
@[simp] theorem cSpinAd_star_cSpinAd (t : 𝕊) (x : 𝔸) : cSpinAd (star t) (cSpinAd t x) = x := by
  refine complexify_ext ?_ ?_ <;> simp [spinAd_star_spinAd]

/-- `φ_t ∘ φ_t̄ = id`. -/
@[simp] theorem cSpinAd_cSpinAd_star (t : 𝕊) (x : 𝔸) : cSpinAd t (cSpinAd (star t) x) = x := by
  refine complexify_ext ?_ ?_ <;> simp [spinAd_spinAd_star]

/-- `φ_t` is injective. -/
private theorem cSpinAd_injective (t : 𝕊) : Function.Injective (cSpinAd t) := fun x y h => by
  rw [← cSpinAd_star_cSpinAd t x, h, cSpinAd_star_cSpinAd]

/-- `φ_t(x) = 0` iff `x = 0`. -/
@[simp] theorem cSpinAd_eq_zero_iff (t : 𝕊) {x : 𝔸} : cSpinAd t x = 0 ↔ x = 0 :=
  ⟨fun h => cSpinAd_injective t (by rw [h, cSpinAd_zero]), fun h => by rw [h, cSpinAd_zero]⟩

/-- `φ_{st} = φ_s ∘ φ_t`. -/
private theorem cSpinAd_mul_spin (s t : 𝕊) (x : 𝔸) : cSpinAd (s * t) x = cSpinAd s (cSpinAd t x) := by
  refine complexify_ext ?_ ?_ <;> simp [spinAd_mul_spin]

/-- The real part of `φ_t ∘ F`. -/
private theorem reF_cSpinAd (t : 𝕊) (F : 𝔼 → 𝔸) :
    reF (fun y => cSpinAd t (F y)) = fun y => spinAd t (reF F y) := by
  funext y; simp [reF]

/-- The imaginary part of `φ_t ∘ F`. -/
private theorem imF_cSpinAd (t : 𝕊) (F : 𝔼 → 𝔸) :
    imF (fun y => cSpinAd t (F y)) = fun y => spinAd t (imF F y) := by
  funext y; simp [imF]

private theorem symm_spinAdCoord (t : 𝕊) (v : EuclideanCliffordCoordinates (n + 1 + n + 1)) :
    (𝔈).symm (spinAdCoord t v) = spinAd t ((𝔈).symm v) := by
  have h := spinAdCoord_apply t ((𝔈).symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, LinearEquiv.symm_apply_apply]

/-- **The `ℂ_{2n}`-valued integral commutes with `φ_t`.** -/
theorem hIntegral_cSpinAd (D : SmoothDomain (n + 1 + n + 1)) (t : 𝕊)
    (F : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) :
    hIntegral D (fun ζ => cSpinAd t (F ζ)) = cSpinAd t (hIntegral D F) := by
  have hre : (fun ζ => 𝔈 (reF (fun ζ => cSpinAd t (F ζ)) ζ)) = fun ζ => spinAdCoord t (𝔈 (reF F ζ)) :=
    funext fun ζ => by simp [reF, spinAdCoord_apply]
  have him : (fun ζ => 𝔈 (imF (fun ζ => cSpinAd t (F ζ)) ζ)) = fun ζ => spinAdCoord t (𝔈 (imF F ζ)) :=
    funext fun ζ => by simp [imF, spinAdCoord_apply]
  rw [hIntegral, hIntegral, hre, him, (spinAdCoord t).integral_comp_comm,
    (spinAdCoord t).integral_comp_comm, symm_spinAdCoord, symm_spinAdCoord, cSpinAd_cplx]

/-- **(35) as a conjugate**: an integral of `φ_t(a) φ_t(b) g` is `φ_t` of the integral of
`a b φ_t⁻¹(g)`. -/
theorem hIntegral_cSpinAd_mul_mul (D : SmoothDomain (n + 1 + n + 1)) (t : 𝕊)
    (a b g : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) :
    hIntegral D (fun ζ => cSpinAd t (a ζ) * cSpinAd t (b ζ) * g ζ) =
      cSpinAd t (hIntegral D fun ζ => a ζ * b ζ * cSpinAd (star t) (g ζ)) := by
  rw [← hIntegral_cSpinAd]
  congr 1; funext ζ
  rw [cSpinAd_mul, cSpinAd_mul, cSpinAd_cSpinAd_star]

/-! ## The Dirac operators rotated by a spin element -/

/-- **`∂_s` on `ℂ_{2n}`-valued functions**: the Dirac operator rotated by `s`, on both parts. -/
def cRotDirac (s : 𝕊) (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  cplx (rotDirac s (reF F) x) (rotDirac s (imF F) x)

/-- `∂_{X|}` is the Dirac operator rotated by `s_J`. -/
private theorem cDiracJ_eq_cRotDirac (F : 𝔼 → 𝔸) (x : 𝔼) : cDiracJ F x = cRotDirac (sJSpin n) F x := rfl

/-- `∂_t F = φ_t(∂_X φ_t⁻¹F)`. -/
private theorem cRotDirac_eq (t : 𝕊) (F : 𝔼 → 𝔸) (x : 𝔼) :
    cRotDirac t F x = cSpinAd t (cDirac (fun y => cSpinAd (star t) (F y)) x) := by
  rw [cRotDirac, cDirac, cSpinAd_cplx, reF_cSpinAd, imF_cSpinAd]
  rfl

/-- `∂_{ts} F = φ_t(∂_s φ_t⁻¹F)`. -/
private theorem cRotDirac_mul (t s : 𝕊) (F : 𝔼 → 𝔸) (x : 𝔼) :
    cRotDirac (t * s) F x = cSpinAd t (cRotDirac s (fun y => cSpinAd (star t) (F y)) x) := by
  rw [cRotDirac, cRotDirac, cSpinAd_cplx, reF_cSpinAd, imF_cSpinAd]
  simp only [rotDirac, spinAd_mul_spin, star_mul]

/-- **`∂_J`**, the Dirac operator rotated by a spin element `t` (for the paper's `t`, `J[∂]`). -/
def cDiracT (t : 𝕊) (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 := cRotDirac t F x

/-- **`∂_{J𝒥}`**, the Dirac operator rotated by `t s_J` (for the paper's `t`, `−K[∂]`). -/
def cDiracTJ (t : 𝕊) (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 := cRotDirac (t * sJSpin n) F x

/-- **`∂_z^J = −¼(∂_J − i∂_{J𝒥})`**. -/
def hDiracZT (t : 𝕊) (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  (-(1 / 4 : ℂ)) • (cDiracT t F x - Complex.I • cDiracTJ t F x)

/-- **`∂_z^{†J} = ¼(∂_J + i∂_{J𝒥})`**. -/
def hDiracZDaggerT (t : 𝕊) (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  (1 / 4 : ℂ) • (cDiracT t F x + Complex.I • cDiracTJ t F x)

/-- **`∂_J = φ_t ∂_X φ_t⁻¹`**. -/
private theorem cDiracT_eq (t : 𝕊) (F : 𝔼 → 𝔸) (x : 𝔼) :
    cDiracT t F x = cSpinAd t (cDirac (fun y => cSpinAd (star t) (F y)) x) := cRotDirac_eq t F x

/-- **`∂_{J𝒥} = φ_t ∂_{X|} φ_t⁻¹`**. -/
private theorem cDiracTJ_eq (t : 𝕊) (F : 𝔼 → 𝔸) (x : 𝔼) :
    cDiracTJ t F x = cSpinAd t (cDiracJ (fun y => cSpinAd (star t) (F y)) x) := cRotDirac_mul _ _ F x

/-- **`∂_z^J = φ_t ∂_Z φ_t⁻¹`**. -/
theorem hDiracZT_eq (t : 𝕊) (F : 𝔼 → 𝔸) (x : 𝔼) :
    hDiracZT t F x = cSpinAd t (hDiracZ (fun y => cSpinAd (star t) (F y)) x) := by
  rw [hDiracZT, hDiracZ, cDiracT_eq, cDiracTJ_eq, cSpinAd_smul, cSpinAd_sub, cSpinAd_smul]

/-- **`∂_z^{†J} = φ_t ∂_{Z†} φ_t⁻¹`**. -/
private theorem hDiracZDaggerT_eq (t : 𝕊) (F : 𝔼 → 𝔸) (x : 𝔼) :
    hDiracZDaggerT t F x = cSpinAd t (hDiracZDagger (fun y => cSpinAd (star t) (F y)) x) := by
  rw [hDiracZDaggerT, hDiracZDagger, cDiracT_eq, cDiracTJ_eq, cSpinAd_smul, cSpinAd_add,
    cSpinAd_smul]

/-- **J-H-monogenicity** of the circulant matrix `[[g₃, g₄], [g₄, g₃]]`: `∂_z^J g₃ + ∂_z^{†J} g₄ = 0`
and `∂_z^{†J} g₃ + ∂_z^J g₄ = 0`, the lower block of `D_{(z, z^J)} G = O` [BDeSLS20, (26)]. -/
def IsHMonogenicAtT (t : 𝕊) (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) : Prop :=
  hDiracZT t g₁ x + hDiracZDaggerT t g₂ x = 0 ∧ hDiracZDaggerT t g₁ x + hDiracZT t g₂ x = 0

/-- **A pair is J-H-monogenic iff its `φ_t⁻¹`-conjugate is H-monogenic.** -/
theorem isHMonogenicAtT_iff (t : 𝕊) (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAtT t g₁ g₂ x ↔
      IsHMonogenicAt (fun y => cSpinAd (star t) (g₁ y)) (fun y => cSpinAd (star t) (g₂ y)) x := by
  simp only [IsHMonogenicAtT, IsHMonogenicAt, hDiracZT_eq, hDiracZDaggerT_eq, ← cSpinAd_add,
    cSpinAd_eq_zero_iff]

/-! ## The twisted kernels and surface elements -/

/-- **`𝓔^J(X) = −(E_t(X) + i E_{t s_J}(X))`**, the paper's `−E_J + iE_K` [BDeSLS20, p. 19]. -/
def hermKernelT (t : 𝕊) (x : 𝔼) : 𝔸 :=
  -((1 : ℂ) ⊗ₜ rotFundamentalSolution t x +
    Complex.I • ((1 : ℂ) ⊗ₜ rotFundamentalSolution (t * sJSpin n) x))

/-- **`𝓔^{†J}(X) = E_t(X) − i E_{t s_J}(X)`**. -/
def hermKernelDaggerT (t : 𝕊) (x : 𝔼) : 𝔸 :=
  (1 : ℂ) ⊗ₜ rotFundamentalSolution t x -
    Complex.I • ((1 : ℂ) ⊗ₜ rotFundamentalSolution (t * sJSpin n) x)

/-- **`dσ_z^J = −¼(−1)^{n(n+1)/2}(2i)ⁿ (ν_t − iν_{t s_J}) dS`**. -/
def hermSurfaceT (D : SmoothDomain (n + 1 + n + 1)) (t : 𝕊)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) : 𝔸 :=
  (-(1 / 4 : ℂ) * hermConst n) •
    ((1 : ℂ) ⊗ₜ rotNormal D t ζ - Complex.I • ((1 : ℂ) ⊗ₜ rotNormal D (t * sJSpin n) ζ))

/-- **`dσ_z^{†J} = −¼(−1)^{n(n+1)/2}(2i)ⁿ (ν_t + iν_{t s_J}) dS`**. -/
def hermSurfaceDaggerT (D : SmoothDomain (n + 1 + n + 1)) (t : 𝕊)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) : 𝔸 :=
  (-(1 / 4 : ℂ) * hermConst n) •
    ((1 : ℂ) ⊗ₜ rotNormal D t ζ + Complex.I • ((1 : ℂ) ⊗ₜ rotNormal D (t * sJSpin n) ζ))

private theorem rotFundamentalSolution_mul (t s : 𝕊) (x : 𝔼) :
    rotFundamentalSolution (t * s) x = spinAd t (rotFundamentalSolution s x) := by
  rw [rotFundamentalSolution, rotFundamentalSolution, spinAd_mul_spin]

private theorem rotNormal_mul (D : SmoothDomain (n + 1 + n + 1)) (t s : 𝕊)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    rotNormal D (t * s) ζ = spinAd t (rotNormal D s ζ) := by
  rw [rotNormal, rotNormal, spinAd_mul_spin]

/-- **`𝓔^J = φ_t(𝓔)`**. -/
theorem hermKernelT_eq (t : 𝕊) (x : 𝔼) : hermKernelT t x = cSpinAd t (hermKernel x) := by
  rw [hermKernelT, hermKernel, rotFundamentalSolution_mul]
  simp only [cSpinAd_neg, cSpinAd_add, cSpinAd_smul, cSpinAd_one_tmul]
  rfl

/-- **`𝓔^{†J} = φ_t(𝓔†)`**. -/
private theorem hermKernelDaggerT_eq (t : 𝕊) (x : 𝔼) :
    hermKernelDaggerT t x = cSpinAd t (hermKernelDagger x) := by
  rw [hermKernelDaggerT, hermKernelDagger, rotFundamentalSolution_mul]
  simp only [cSpinAd_sub, cSpinAd_smul, cSpinAd_one_tmul]
  rfl

/-- **`dσ_z^J = φ_t(dσ_Z)`**. -/
private theorem hermSurfaceT_eq (D : SmoothDomain (n + 1 + n + 1)) (t : 𝕊)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurfaceT D t ζ = cSpinAd t (hermSurface D ζ) := by
  rw [hermSurfaceT, hermSurface, rotNormal_mul]
  simp only [cSpinAd_sub, cSpinAd_smul, cSpinAd_one_tmul]
  rfl

/-- **`dσ_z^{†J} = φ_t(dσ_{Z†})`**. -/
private theorem hermSurfaceDaggerT_eq (D : SmoothDomain (n + 1 + n + 1)) (t : 𝕊)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurfaceDaggerT D t ζ = cSpinAd t (hermSurfaceDagger D ζ) := by
  rw [hermSurfaceDaggerT, hermSurfaceDagger, rotNormal_mul]
  simp only [cSpinAd_add, cSpinAd_smul, cSpinAd_one_tmul]
  rfl

/-! ## The J-Cauchy integral formulae -/

/-- **The J-Hermitean Cauchy integral** `∫_{∂Γ} 𝓔^J(Z − V) dΣ^J G₃₄` of `[[g₃, g₄], [g₄, g₃]]`, by its
first row, `dΣ^J = [[dσ_z^J, −dσ_z^{†J}], [−dσ_z^{†J}, dσ_z^J]]`. -/
def matrixCauchyT (D : SmoothDomain (n + 1 + n + 1)) (t : 𝕊)
    (g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) (Y : 𝔼) : 𝔸 × 𝔸 :=
  (hIntegral D fun ζ => (circMul (circMul (hermKernelT t (𝔢 ζ - Y), hermKernelDaggerT t (𝔢 ζ - Y))
      (hermSurfaceT D t ζ, -hermSurfaceDaggerT D t ζ)) (g₁ ζ, g₂ ζ)).1,
    hIntegral D fun ζ => (circMul (circMul (hermKernelT t (𝔢 ζ - Y), hermKernelDaggerT t (𝔢 ζ - Y))
      (hermSurfaceT D t ζ, -hermSurfaceDaggerT D t ζ)) (g₁ ζ, g₂ ζ)).2)

/-- **The J-Hermitean Cauchy integral is the `φ_t`-conjugate of the Hermitean one.** -/
theorem matrixCauchyT_eq (D : SmoothDomain (n + 1 + n + 1)) (t : 𝕊)
    (g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) (Y : 𝔼) :
    matrixCauchyT D t g₁ g₂ Y =
      Prod.map (cSpinAd t) (cSpinAd t)
        (matrixCauchy D (fun ζ => cSpinAd (star t) (g₁ ζ)) (fun ζ => cSpinAd (star t) (g₂ ζ)) Y) := by
  simp only [matrixCauchyT, matrixCauchy, Prod.map, ← hIntegral_cSpinAd, circMul, hermKernelT_eq,
    hermKernelDaggerT_eq, hermSurfaceT_eq, hermSurfaceDaggerT_eq, cSpinAd_add, cSpinAd_mul,
    cSpinAd_neg, cSpinAd_cSpinAd_star]

variable {D : SmoothDomain (n + 1 + n + 1)} {U : Set (EuclideanPoint (n + 1 + n + 1))}

/-- `φ_t⁻¹` keeps both parts `C¹`. -/
theorem PartsContDiffOn.cSpinAd {F : 𝔼 → 𝔸} (hF : PartsContDiffOn F U) (t : 𝕊) :
    PartsContDiffOn (fun y => cSpinAd t (F y)) U :=
  ⟨by rw [reF_cSpinAd]; exact cliffordContDiffOn_spinAd t hF.re,
    by rw [imF_cSpinAd]; exact cliffordContDiffOn_spinAd t hF.im⟩

open Classical in
/-- **[BDKDeSPS09, Theorem 4.4] for the J-objects**: for `G₃₄` J-H-monogenic in `Γ⁺` and of class
`C¹` near `closure Γ⁺`, `∫_{∂Γ} 𝓔^J(Z − V) dΣ^J G₃₄ = (−1)^{n(n+1)/2}(2i)ⁿ G₃₄(Y)` in `Γ⁺` and `O`
in `Γ⁻`, for every spin element `t`. -/
theorem matrixCauchyT_eq_of_isHMonogenicAtT (t : 𝕊) {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U)
    (hmon : ∀ x ∈ domainInner D, IsHMonogenicAtT t g₁ g₂ x) :
    matrixCauchyT D t (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      if Y ∈ domainInner D then (hermConst n • g₁ Y, hermConst n • g₂ Y) else 0 := by
  rw [matrixCauchyT_eq, matrixCauchy_eq_of_isHMonogenicAt hY hU hsub (hg₁.cSpinAd (star t))
    (hg₂.cSpinAd (star t)) fun x hx => (isHMonogenicAtT_iff t g₁ g₂ x).1 (hmon x hx)]
  split_ifs
  · simp
  · simp [Prod.map]

open Classical in
/-- **[BDKDeSPS09, Theorem 4.5] for the J-objects**: for `g` with `∂_J g = 0 = ∂_{J𝒥} g` in `Γ⁺`,
of class `C¹` near `closure Γ⁺`, `∫_{∂Γ} 𝓔^J(Z − V) dΣ^J diag(g, g) = (−1)^{n(n+1)/2}(2i)ⁿ diag(g, g)`
in `Γ⁺` and `O` in `Γ⁻`. -/
theorem matrixCauchyT_eq_of_hMonogenicT (t : 𝕊) {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDiracT t g x = 0 ∧ cDiracTJ t g x = 0) :
    matrixCauchyT D t (fun ζ => g (𝔢 ζ)) (fun _ => 0) Y =
      if Y ∈ domainInner D then (hermConst n • g Y, 0) else 0 := by
  have h := matrixCauchy_eq_of_hMonogenic hY hU hsub (hg.cSpinAd (star t)) fun x hx => by
    have h1 := (hmon x hx).1
    have h2 := (hmon x hx).2
    rw [cDiracT_eq, cSpinAd_eq_zero_iff] at h1
    rw [cDiracTJ_eq, cSpinAd_eq_zero_iff] at h2
    exact ⟨h1, h2⟩
  rw [matrixCauchyT_eq]
  simp only [cSpinAd_zero]
  rw [h]
  split_ifs
  · simp
  · simp [Prod.map]

/-! ## Quaternionic monogenicity (Definitions 1 and 2) -/

/-- **[BDeSLS20, Definition 1]: quaternionic monogenicity** at `x` for the structure realized by `t`:
`∂g = 0`, `∂_{𝒥}g = 0`, `∂_J g = 0`, `∂_{J𝒥}g = 0` (for the paper's `t`, `𝒥 = −I` and `J𝒥 = −K`,
`paperJSpin_mul_sJSpin_ι`, so this is the printed system `{∂F = 0, ∂_I F = 0, ∂_J F = 0, ∂_K F = 0}`). -/
def IsQuatMonogenicAt (t : 𝕊) (g : 𝔼 → 𝔸) (x : 𝔼) : Prop :=
  cDirac g x = 0 ∧ cDiracJ g x = 0 ∧ cDiracT t g x = 0 ∧ cDiracTJ t g x = 0

/-- `∂_J g = 0 = ∂_{J𝒥} g` iff `∂_z^J g = 0 = ∂_z^{†J} g`. -/
private theorem cDiracT_eq_zero_and_iff (t : 𝕊) (g : 𝔼 → 𝔸) (x : 𝔼) :
    (cDiracT t g x = 0 ∧ cDiracTJ t g x = 0) ↔ (hDiracZT t g x = 0 ∧ hDiracZDaggerT t g x = 0) := by
  have h := cDirac_eq_zero_and_iff (fun y => cSpinAd (star t) (g y)) x
  rw [cDiracT_eq, cDiracTJ_eq, hDiracZT_eq, hDiracZDaggerT_eq, cSpinAd_eq_zero_iff,
    cSpinAd_eq_zero_iff, cSpinAd_eq_zero_iff, cSpinAd_eq_zero_iff]
  exact h

/-- **[BDeSLS20, p. 18]: the complex form of Definition 1**: `g` is quaternionic monogenic iff
`∂_z g = 0`, `∂_{z†} g = 0`, `∂_z^J g = 0`, `∂_z^{†J} g = 0`. -/
theorem isQuatMonogenicAt_iff (t : 𝕊) (g : 𝔼 → 𝔸) (x : 𝔼) :
    IsQuatMonogenicAt t g x ↔ hDiracZ g x = 0 ∧ hDiracZDagger g x = 0 ∧ hDiracZT t g x = 0 ∧
      hDiracZDaggerT t g x = 0 := by
  rw [IsQuatMonogenicAt, ← and_assoc, cDirac_eq_zero_and_iff, cDiracT_eq_zero_and_iff]
  exact and_assoc

/-- **[BDeSLS20, Definition 2]: matricial quaternionic monogenicity** of the block diagonal matrix
`G = diag([[g₁, g₂], [g₂, g₁]], [[g₃, g₄], [g₄, g₃]])`: `D_{(z, z^J)} G = O`, i.e. the upper block is
H-monogenic and the lower block J-H-monogenic. -/
def IsQuatMatMonogenicAt (t : 𝕊) (g₁ g₂ g₃ g₄ : 𝔼 → 𝔸) (x : 𝔼) : Prop :=
  IsHMonogenicAt g₁ g₂ x ∧ IsHMonogenicAtT t g₃ g₄ x

private theorem hDiracZ_zero (x : 𝔼) : hDiracZ (0 : 𝔼 → 𝔸) x = 0 := by
  simp [hDiracZ, cDirac_zero, cDiracJ_zero]

private theorem hDiracZDagger_zero (x : 𝔼) : hDiracZDagger (0 : 𝔼 → 𝔸) x = 0 := by
  simp [hDiracZDagger, cDirac_zero, cDiracJ_zero]

private theorem cSpinAd_comp_zero (t : 𝕊) : (fun y => cSpinAd t ((0 : 𝔼 → 𝔸) y)) = 0 :=
  funext fun _ => by simp

private theorem hDiracZT_zero (t : 𝕊) (x : 𝔼) : hDiracZT t (0 : 𝔼 → 𝔸) x = 0 := by
  rw [hDiracZT_eq, cSpinAd_comp_zero, hDiracZ_zero, cSpinAd_zero]

private theorem hDiracZDaggerT_zero (t : 𝕊) (x : 𝔼) : hDiracZDaggerT t (0 : 𝔼 → 𝔸) x = 0 := by
  rw [hDiracZDaggerT_eq, cSpinAd_comp_zero, hDiracZDagger_zero, cSpinAd_zero]

/-- **[BDeSLS20, p. 21]**: for `G₀ = diag(g, 0, g, 0)` (`g₁ = g = g₃`, `g₂ = 0 = g₄`), quaternionic
monogenicity of `G₀` is quaternionic monogenicity of `g`. -/
theorem isQuatMatMonogenicAt_diag_iff (t : 𝕊) (g : 𝔼 → 𝔸) (x : 𝔼) :
    IsQuatMatMonogenicAt t g 0 g 0 x ↔ IsQuatMonogenicAt t g x := by
  rw [isQuatMonogenicAt_iff, IsQuatMatMonogenicAt, IsHMonogenicAt, IsHMonogenicAtT, hDiracZ_zero,
    hDiracZDagger_zero, hDiracZT_zero, hDiracZDaggerT_zero]
  simp only [add_zero, and_assoc]

/-! ## Proposition 6 and Corollary 1 -/

/-- **The quaternionic matrix Cauchy integral** `∫_{∂D} 𝐄(v − z) dΣ_{(v, v^J)} G` of
`G = diag(G₁₂, G₃₄)` [BDeSLS20, Proposition 6], by the first rows of its two blocks. -/
def quatMatrixCauchy (D : SmoothDomain (n + 1 + n + 1)) (t : 𝕊)
    (g₁ g₂ g₃ g₄ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) (Y : 𝔼) : (𝔸 × 𝔸) × (𝔸 × 𝔸) :=
  (matrixCauchy D g₁ g₂ Y, matrixCauchyT D t g₃ g₄ Y)

open Classical in
/-- **[BDeSLS20, Proposition 6]**: for `G` quaternionic monogenic in `Γ⁺` and of class `C¹` near
`closure Γ⁺`, `∫_{∂D} 𝐄(v − z) dΣ_{(v, v^J)} G = (−1)^{n(n+1)/2}(2i)ⁿ G(X)` in `Γ⁺` (the paper's
`(−4)^p G(X)` with its normalization of `dσ`), and `O` in `Γ⁻`. -/
theorem quatMatrixCauchy_eq (t : 𝕊) {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ g₃ g₄ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) (hg₃ : PartsContDiffOn g₃ U)
    (hg₄ : PartsContDiffOn g₄ U) (hmon : ∀ x ∈ domainInner D, IsQuatMatMonogenicAt t g₁ g₂ g₃ g₄ x) :
    quatMatrixCauchy D t (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) (fun ζ => g₃ (𝔢 ζ))
        (fun ζ => g₄ (𝔢 ζ)) Y =
      if Y ∈ domainInner D then
        ((hermConst n • g₁ Y, hermConst n • g₂ Y), (hermConst n • g₃ Y, hermConst n • g₄ Y))
      else 0 := by
  rw [quatMatrixCauchy, matrixCauchy_eq_of_isHMonogenicAt hY hU hsub hg₁ hg₂ fun x hx => (hmon x hx).1,
    matrixCauchyT_eq_of_isHMonogenicAtT t hY hU hsub hg₃ hg₄ fun x hx => (hmon x hx).2]
  split_ifs <;> rfl

/-- **[BDeSLS20, (28) and (30)]**: for `g` quaternionic monogenic in `Γ⁺` (indeed h-monogenic
suffices) and `C¹` near `closure Γ⁺`, for `Y ∈ Γ⁺`,
`∫_{∂D} (𝓔(Z − V) dσ_Z − 𝓔†(Z − V) dσ_{Z†}) g = (−1)^{n(n+1)/2}(2i)ⁿ g(Y)` and
`∫_{∂D} (𝓔†(Z − V) dσ_Z − 𝓔(Z − V) dσ_{Z†}) g = 0` (the paper's `dσ_{z†}` is `−dσ_{Z†}`). -/
theorem quatCauchy_hermitean (t : 𝕊) {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, IsQuatMonogenicAt t g x) :
    hIntegral D (fun ζ => (hermKernel (𝔢 ζ - Y) * hermSurface D ζ -
        hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ) * g (𝔢 ζ)) = hermConst n • g Y ∧
      hIntegral D (fun ζ => (hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ -
        hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ) * g (𝔢 ζ)) = 0 := by
  have h := matrixCauchy_eq_of_hMonogenic (Or.inl hY) hU hsub hg fun x hx =>
    ⟨(hmon x hx).1, (hmon x hx).2.1⟩
  simp only [hY, ↓reduceIte, matrixCauchy, Prod.mk.injEq] at h
  refine ⟨Eq.trans ?_ h.1, Eq.trans ?_ h.2⟩ <;>
  · congr 1; funext ζ
    simp only [circMul, mul_zero, add_zero, zero_add, mul_neg_tmul, sub_mul, add_mul, neg_mul_tmul]
    abel

/-- **[BDeSLS20, (29) and (31)]**: the J-analogues of (28) and (30),
`∫_{∂D} (𝓔^J dσ_z^J − 𝓔^{†J} dσ_z^{†J}) g = (−1)^{n(n+1)/2}(2i)ⁿ g(Y)`,
`∫_{∂D} (𝓔^{†J} dσ_z^J − 𝓔^J dσ_z^{†J}) g = 0`, `Y ∈ Γ⁺`. -/
theorem quatCauchy_twisted (t : 𝕊) {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, IsQuatMonogenicAt t g x) :
    hIntegral D (fun ζ => (hermKernelT t (𝔢 ζ - Y) * hermSurfaceT D t ζ -
        hermKernelDaggerT t (𝔢 ζ - Y) * hermSurfaceDaggerT D t ζ) * g (𝔢 ζ)) = hermConst n • g Y ∧
      hIntegral D (fun ζ => (hermKernelDaggerT t (𝔢 ζ - Y) * hermSurfaceT D t ζ -
        hermKernelT t (𝔢 ζ - Y) * hermSurfaceDaggerT D t ζ) * g (𝔢 ζ)) = 0 := by
  have h := matrixCauchyT_eq_of_hMonogenicT t (Or.inl hY) hU hsub hg fun x hx =>
    ⟨(hmon x hx).2.2.1, (hmon x hx).2.2.2⟩
  simp only [hY, ↓reduceIte, matrixCauchyT, Prod.mk.injEq] at h
  refine ⟨Eq.trans ?_ h.1, Eq.trans ?_ h.2⟩ <;>
  · congr 1; funext ζ
    simp only [circMul, mul_zero, add_zero, zero_add, mul_neg_tmul, sub_mul, add_mul, neg_mul_tmul]
    abel

/-- **[BDeSLS20, Theorem 1, (34)] and the first identity of its proof**: for `g` quaternionic
monogenic in `Γ⁺` (indeed h-monogenic suffices: these are (16) and (15)) and `C¹` near
`closure Γ⁺`, `∫_{∂D} 𝓔†(Z − V) dσ_Z g = 0` and `∫_{∂D} 𝓔(Z − V) dσ_{Z†} g = 0`, `Y ∈ Γ⁺ ∪ Γ⁻`. -/
theorem quatCauchy_hermitean_split (t : 𝕊) {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, IsQuatMonogenicAt t g x) :
    hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) = 0 ∧
      hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) = 0 :=
  (hIntegral_hermKernel_hermSurfaceDagger_eq_zero_and hY hU hsub hg fun x hx =>
    ⟨(hmon x hx).1, (hmon x hx).2.1⟩).symm

/-- **[BDeSLS20, Theorem 1, (35)] and the second identity of its proof**: for `g` quaternionic
monogenic in `Γ⁺` and `C¹` near `closure Γ⁺`, `∫_{∂D} 𝓔^J(Z − V) dσ_z^{†J} g = 0` and
`∫_{∂D} 𝓔^{†J}(Z − V) dσ_z^J g = 0`, `Y ∈ Γ⁺ ∪ Γ⁻`: (15) and (16) for the `φ_t⁻¹`-conjugate of `g`,
which is h-monogenic, transported by `φ_t`. -/
theorem quatCauchy_twisted_split (t : 𝕊) {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, IsQuatMonogenicAt t g x) :
    hIntegral D (fun ζ => hermKernelT t (𝔢 ζ - Y) * hermSurfaceDaggerT D t ζ * g (𝔢 ζ)) = 0 ∧
      hIntegral D (fun ζ => hermKernelDaggerT t (𝔢 ζ - Y) * hermSurfaceT D t ζ * g (𝔢 ζ)) = 0 := by
  have h := hIntegral_hermKernel_hermSurfaceDagger_eq_zero_and hY hU hsub (hg.cSpinAd (star t))
    fun x hx => by
      have h1 := (hmon x hx).2.2.1; have h2 := (hmon x hx).2.2.2
      rw [cDiracT_eq, cSpinAd_eq_zero_iff] at h1
      rw [cDiracTJ_eq, cSpinAd_eq_zero_iff] at h2
      exact ⟨h1, h2⟩
  beta_reduce at h
  simp only [hermKernelT_eq, hermKernelDaggerT_eq, hermSurfaceT_eq, hermSurfaceDaggerT_eq,
    hIntegral_cSpinAd_mul_mul, h.1, h.2, cSpinAd_zero, and_self]

end Transfer

/-! ## The paper's `J_{4p}` -/

section PaperJ

/-- `𝒥[X] = −I[X]` for the library's `cliffordJ` on `Cl_{0,m+m}`. -/
private theorem cliffordJ_ι_eq (m : ℕ) (v : Fin (m + m) → ℝ) :
    cliffordJ m (CliffordAlgebra.ι (euclideanQuadraticForm (m + m)) v) =
      CliffordAlgebra.ι (euclideanQuadraticForm (m + m)) (-(complexI m v)) := by
  refine map_ι_eq_of_generator (N := m + m) (cliffordJ m).toLinearMap (-complexI m)
    (fun a => ?_) v
  refine Fin.addCases (fun k => ?_) (fun k => ?_) a
  · rw [AlgHom.toLinearMap_apply, cliffordJ_generator_castAdd, LinearMap.neg_apply,
      complexI_single_castAdd, map_neg]; rfl
  · rw [AlgHom.toLinearMap_apply, cliffordJ_generator_natAdd, LinearMap.neg_apply,
      complexI_single_natAdd, neg_neg]; rfl

/-- **`𝒥 = −I` on vectors**: `s_J X s̄_J = −I[X]`, the library's complex structure being the
opposite of the paper's `I_{4p}` (`complexI`). -/
theorem spinAd_sJSpin_ι {n : ℕ} (v : EuclideanPoint (n + 1 + n + 1)) :
    spinAd (sJSpin n) (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) v) =
      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) (-(complexI (n + 1) v)) := by
  rw [spinAd_sJSpin]
  exact cliffordJ_ι_eq (n + 1) v

/-- **`J_{4p}` anticommutes with `I_{4p}`** ([BDeSLS20, p. 17]; with `K = J ∘ I`). -/
theorem quaternionicJMap_mul_complexI (p : ℕ) :
    quaternionicJMap p * complexI (p + p) = -(complexI (p + p) * quaternionicJMap p) := by
  refine (Pi.basisFun ℝ (Fin ((p + p) + (p + p)))).ext fun a => ?_
  simp only [Pi.basisFun_apply, mul_apply_eq_comp, LinearMap.neg_apply]
  refine Fin.addCases (fun k => Fin.addCases (fun j => ?_) (fun j => ?_) k)
    (fun k => Fin.addCases (fun j => ?_) (fun j => ?_) k) a
  · rw [complexI_single_castAdd, quaternionicJ_single_yc, quaternionicJ_single_xc,
      complexI_single_castAdd]
  · rw [complexI_single_castAdd, quaternionicJ_single_yd, quaternionicJ_single_xd, map_neg,
      complexI_single_castAdd, neg_neg]
  · rw [complexI_single_natAdd, map_neg, quaternionicJ_single_xc, quaternionicJ_single_yc, map_neg,
      complexI_single_natAdd, neg_neg]
  · rw [complexI_single_natAdd, map_neg, quaternionicJ_single_xd, quaternionicJ_single_yd,
      complexI_single_natAdd]

variable (q : ℕ)

/-- `s_J` of [BDeSELS14, (3)] in `Spin(4p)`, `p = q + 1`, in the dimension `(p + p) + (p + p)`. -/
def paperJSpinQ : spinGroup (euclideanQuadraticForm (q + 1 + (q + 1) + (q + 1 + (q + 1)))) :=
  ⟨sQJ (q + 1), sQJ_mem_spinGroup⟩

/-- **The spin element of the paper's `J_{4p}`** [BDeSLS20, p. 17], `p = q + 1`, in the Hermitean
setting of real dimension `4p` (the library's `n + 1 = p + p`, `n = q + 1 + q`): the element `s_J` of
[BDeSELS14, (3)] (`sQJ`), with `s_J X s̄_J = J_{4p}[X]` (`spinAd_paperJSpin_ι`). -/
def paperJSpin : spinGroup (euclideanQuadraticForm (q + 1 + q + 1 + (q + 1 + q) + 1)) :=
  paperJSpinQ q

variable {q}

/-- **`t X t̄ = J_{4p}[X]`** for the paper's `t`. -/
theorem spinAd_paperJSpin_ι (v : EuclideanPoint (q + 1 + q + 1 + (q + 1 + q) + 1)) :
    spinAd (paperJSpin q)
        (CliffordAlgebra.ι (euclideanQuadraticForm (q + 1 + q + 1 + (q + 1 + q) + 1)) v) =
      CliffordAlgebra.ι (euclideanQuadraticForm (q + 1 + q + 1 + (q + 1 + q) + 1))
        (quaternionicJMap (q + 1) v) := by
  rw [spinAd_apply]
  exact sQJ_mul_ι_mul_star (p := q + 1) v

/-- **`t s_J` realizes `−K_{4p}`**: `(t s_J) X (t s_J)‾ = −K_{4p}[X]`, `K = J ∘ I`. -/
theorem paperJSpin_mul_sJSpin_ι (v : EuclideanPoint (q + 1 + q + 1 + (q + 1 + q) + 1)) :
    spinAd (paperJSpin q * sJSpin (q + 1 + q))
        (CliffordAlgebra.ι (euclideanQuadraticForm (q + 1 + q + 1 + (q + 1 + q) + 1)) v) =
      CliffordAlgebra.ι (euclideanQuadraticForm (q + 1 + q + 1 + (q + 1 + q) + 1))
        (-(quaternionicKMap (q + 1) v)) := by
  rw [spinAd_mul_spin, spinAd_sJSpin_ι, map_neg, map_neg, spinAd_paperJSpin_ι, map_neg]
  rfl

end PaperJ


section SpinCont

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)

/-- `φ_t` keeps continuity. -/
theorem CCont.cSpinAd {α : Type*} [TopologicalSpace α] {S : Set α} {F : α → 𝔸} (h : CCont S F)
    (t : spinGroup (euclideanQuadraticForm (n + 1 + n + 1))) :
    CCont S (fun a => cSpinAd t (F a)) := by
  refine ⟨?_, ?_⟩
  · simp only [reF, complexifyRe_cSpinAd]; exact continuousOn_coord_spinAd t h.1
  · simp only [imF, complexifyIm_cSpinAd]; exact continuousOn_coord_spinAd t h.2

end SpinCont

/-! ## The `osp(4|2)`-monogenic framework (§7) -/

section Osp

variable {q : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (q + 1 + q + 1 + (q + 1 + q) + 1)
local notation "𝔼" => EuclideanPoint (q + 1 + q + 1 + (q + 1 + q) + 1)
local notation "𝔢" => euclideanSpaceEquiv (q + 1 + q + 1 + (q + 1 + q) + 1)
local notation "𝔖" => complexEucGens (q + 1 + q + 1 + (q + 1 + q + 1))

variable (q) in
/-- The complex index `2k − 1` of the pairing `(2k − 1, 2k)` of [BDeSLS20, §7]: `c_k = castAdd k`. -/
def cIdx (k : Fin (q + 1)) : Fin (q + 1 + q + 1) := Fin.castAdd (q + 1) k

variable (q) in
/-- The complex index `2k`: `d_k = natAdd k`. -/
def dIdx (k : Fin (q + 1)) : Fin (q + 1 + q + 1) := Fin.natAdd (q + 1) k

variable (q) in
/-- **`P = 𝔣₂𝔣₁ + ⋯ + 𝔣_{2p}𝔣_{2p−1}`** [BDeSLS20, p. 23] (`sympP` of [BDeSELS14]; the same
expression in the library's Witt basis `𝔣 = −f`). -/
def ospP : 𝔸 := ∑ k, (𝔖).witt (dIdx q k) * (𝔖).witt (cIdx q k)

/-- **`𝓔 = Σₖ z_{2k−1}∂_{z̄_{2k}} − z_{2k}∂_{z̄_{2k−1}}`** [BDeSLS20, p. 23] on `ℂ_{4p}`-valued
functions. -/
def ospE (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  ∑ k, (zC _ (cIdx q k) x • cDzbar F x (dIdx q k) - zC _ (dIdx q k) x • cDzbar F x (cIdx q k))

/-- `𝓔` on complex functions. -/
def ospEScalar (V : 𝔼 → ℂ) (x : 𝔼) : ℂ :=
  ∑ k, (zC _ (cIdx q k) x * dzbar _ V x (dIdx q k) - zC _ (dIdx q k) x * dzbar _ V x (cIdx q k))

/-- **[BDeSLS20, Definition 3]: `osp(4|2)`-monogenicity** at `x`: `g` is in the kernel of `∂_z`,
`∂_{z†}`, `∂_z^J`, `∂_z^{†J}` (quaternionic monogenicity for the paper's `J_{4p}`), of `P` and of
`𝓔`. -/
def IsOspMonogenicAt (g : 𝔼 → 𝔸) (x : 𝔼) : Prop :=
  IsQuatMonogenicAt (paperJSpin q) g x ∧ ospP q * g x = 0 ∧ ospE g x = 0

/-- `𝓔(V A) = (𝓔V) A` for a complex function `V` and a constant `A`. -/
private theorem ospE_smul_const {V : 𝔼 → ℂ} {x : 𝔼} (hV : DifferentiableAt ℝ V x) (A : 𝔸) :
    ospE (fun y => V y • A) x = ospEScalar V x • A := by
  simp only [ospE, ospEScalar, cDzbar_smul_const hV, Finset.sum_smul, sub_smul, smul_smul]

/-- **[BDeSLS20, Example 2], the part that holds**: for `P f = 0` and `𝓔V = 0` at `x`, `H = V f`
is `osp(4|2)`-monogenic at `x` iff it is quaternionic monogenic there ("in `Ker P` (trivially) and
in `Ker 𝓔` due to the choice of `V`"). -/
theorem isOspMonogenicAt_smul_const_iff {V : 𝔼 → ℂ} {x : 𝔼} (hV : DifferentiableAt ℝ V x)
    (hE : ospEScalar V x = 0) {f : 𝔸} (hP : ospP q * f = 0) :
    IsOspMonogenicAt (fun y => V y • f) x ↔ IsQuatMonogenicAt (paperJSpin q) (fun y => V y • f) x := by
  rw [IsOspMonogenicAt, ospE_smul_const hV, hE, zero_smul, mul_smul_comm, hP, smul_zero]
  simp only [and_true]

variable {D : SmoothDomain (q + 1 + q + 1 + (q + 1 + q) + 1)}
  {U : Set (EuclideanPoint (q + 1 + q + 1 + (q + 1 + q) + 1))}

/-- **[BDeSLS20, Theorem 1, (32)]**: for `g` `osp(4|2)`-monogenic in `Γ⁺` and `C¹` near
`closure Γ⁺`, `∫_{∂D} (𝓔(Z − V) dσ_Z − 𝓔†(Z − V) dσ_{Z†}) g = (−1)^{n(n+1)/2}(2i)ⁿ g(Y)`,
`Y ∈ Γ⁺` (the paper's `1/(−2i)^{2p}`, with its normalization of `dσ`). -/
theorem ospCauchy_hermitean {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, IsOspMonogenicAt g x) :
    hIntegral D (fun ζ => (hermKernel (𝔢 ζ - Y) * hermSurface D ζ -
        hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ) * g (𝔢 ζ)) =
      hermConst (q + 1 + q) • g Y :=
  (quatCauchy_hermitean (paperJSpin q) hY hU hsub hg fun x hx => (hmon x hx).1).1

/-- **[BDeSLS20, Theorem 1, (33)]**: the `J`-representation
`∫_{∂D} (𝓔^J(Z − V) dσ_z^J − 𝓔^{†J}(Z − V) dσ_z^{†J}) g = (−1)^{n(n+1)/2}(2i)ⁿ g(Y)`, `Y ∈ Γ⁺`. -/
theorem ospCauchy_twisted {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, IsOspMonogenicAt g x) :
    hIntegral D (fun ζ => (hermKernelT (paperJSpin q) (𝔢 ζ - Y) * hermSurfaceT D (paperJSpin q) ζ -
        hermKernelDaggerT (paperJSpin q) (𝔢 ζ - Y) * hermSurfaceDaggerT D (paperJSpin q) ζ) *
          g (𝔢 ζ)) = hermConst (q + 1 + q) • g Y :=
  (quatCauchy_twisted (paperJSpin q) hY hU hsub hg fun x hx => (hmon x hx).1).1

/-! ### `𝓔` under the integral sign: (36) and (37) -/

local notation "𝔠" => EuclideanCliffordCoordinates (q + 1 + q + 1 + (q + 1 + q) + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (q + 1 + q + 1 + (q + 1 + q) + 1))

/-- `∂_{z̄ⱼ}` acting on a derivative `L` (coordinates). -/
def dzbarΛ (j : Fin (q + 1 + q + 1)) : (𝔼 →L[ℝ] 𝔠 × 𝔠) →L[ℝ] 𝔠 × 𝔠 :=
  (cSmulL (q + 1 + q) (1 / 2 : ℂ)).comp
      (ContinuousLinearMap.apply ℝ (𝔠 × 𝔠) (standardBasisVector (Fin.castAdd (q + 1 + q + 1) j))) +
    (cSmulL (q + 1 + q) (Complex.I / 2)).comp
      (ContinuousLinearMap.apply ℝ (𝔠 × 𝔠) (standardBasisVector (Fin.natAdd (q + 1 + q + 1) j)))

variable (q) in
/-- **`𝓔` acting on a derivative** `L` of the coordinates, at the point `x`. -/
def ospΛ (x : 𝔼) : (𝔼 →L[ℝ] 𝔠 × 𝔠) →L[ℝ] 𝔠 × 𝔠 :=
  ∑ k, ((cSmulL (q + 1 + q) (zC _ (cIdx q k) x)).comp (dzbarΛ (dIdx q k)) -
    (cSmulL (q + 1 + q) (zC _ (dIdx q k) x)).comp (dzbarΛ (cIdx q k)))

/-- **`𝓔` acting on the derivative `ℓ` of a complex function** at `x`. -/
def ospEsc (x : 𝔼) (ℓ : 𝔼 →L[ℝ] ℂ) : ℂ :=
  ∑ k, (zC _ (cIdx q k) x * ((1 / 2 : ℂ) *
      (ℓ (standardBasisVector (Fin.castAdd (q + 1 + q + 1) (dIdx q k))) +
        Complex.I * ℓ (standardBasisVector (Fin.natAdd (q + 1 + q + 1) (dIdx q k))))) -
    zC _ (dIdx q k) x * ((1 / 2 : ℂ) *
      (ℓ (standardBasisVector (Fin.castAdd (q + 1 + q + 1) (cIdx q k))) +
        Complex.I * ℓ (standardBasisVector (Fin.natAdd (q + 1 + q + 1) (cIdx q k))))))

/-- `𝓔V` through the derivative of `V`. -/
private theorem ospEScalar_eq (V : 𝔼 → ℂ) (x : 𝔼) : ospEScalar V x = ospEsc x (fderiv ℝ V x) := rfl

/-- `𝓔F` through the derivative of the coordinates of `F`. -/
private theorem ospE_eq_of_hasFDerivAt {F : 𝔼 → 𝔸} {x : 𝔼} {L : 𝔼 →L[ℝ] 𝔠 × 𝔠}
    (h : HasFDerivAt (fun y => cCoordEquiv (q + 1 + q) (F y)) L x) :
    ospE F x = (cCoordEquiv (q + 1 + q)).symm (ospΛ q x L) := by
  simp only [ospE, cDzbar, cPartial_of_hasFDerivAt h, ospΛ, dzbarΛ, sum_apply,
    sub_apply, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.apply_apply, map_sum, map_sub, map_add, cCoordEquiv_symm_cSmulL]
  refine Finset.sum_congr rfl fun k _ => ?_
  module

private theorem ospΛ_flip_comp (x : 𝔼) (ℓ : 𝔼 →L[ℝ] ℂ) (w : 𝔠 × 𝔠) :
    ospΛ q x (((cSmulL (q + 1 + q)).flip w).comp ℓ) = cSmulL (q + 1 + q) (ospEsc x ℓ) w := by
  apply (cCoordEquiv (q + 1 + q)).symm.injective
  simp only [ospΛ, dzbarΛ, ospEsc, sum_apply, sub_apply,
    ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply, map_sum, map_sub, map_add, cCoordEquiv_symm_cSmulL]
  refine Finset.sum_congr rfl fun k _ => ?_
  module

private theorem ospΛ_cSmulL (x : 𝔼) (c : ℂ) (L : 𝔼 →L[ℝ] 𝔠 × 𝔠) :
    ospΛ q x ((cSmulL (q + 1 + q) c).comp L) = cSmulL (q + 1 + q) c (ospΛ q x L) := by
  apply (cCoordEquiv (q + 1 + q)).symm.injective
  simp only [ospΛ, dzbarΛ, sum_apply, sub_apply,
    ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.apply_apply,
    map_sum, map_sub, map_add, cCoordEquiv_symm_cSmulL]
  refine Finset.sum_congr rfl fun k _ => ?_
  module

/-- **`𝓔(Σᵢ Vᵢ Aᵢ) = Σᵢ (𝓔Vᵢ) Aᵢ`** for complex functions `Vᵢ` and constants `Aᵢ`. -/
private theorem ospE_sum_smul_const {ι : Type*} [Fintype ι] {V : ι → 𝔼 → ℂ} {x : 𝔼}
    (hV : ∀ i, DifferentiableAt ℝ (V i) x) (A : ι → 𝔸) :
    ospE (fun y => ∑ i, V i y • A i) x = ∑ i, ospEScalar (V i) x • A i := by
  have h : HasFDerivAt (fun y => cCoordEquiv (q + 1 + q) (∑ i, V i y • A i))
      (∑ i, ((cSmulL (q + 1 + q)).flip (cCoordEquiv (q + 1 + q) (A i))).comp (fderiv ℝ (V i) x)) x := by
    simp only [map_sum, cCoordEquiv_smul]
    exact HasFDerivAt.fun_sum fun i _ =>
      ((cSmulL (q + 1 + q)).flip (cCoordEquiv (q + 1 + q) (A i))).hasFDerivAt.comp x (hV i).hasFDerivAt
  rw [ospE_eq_of_hasFDerivAt h, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ospΛ_flip_comp, cCoordEquiv_symm_cSmulL, LinearEquiv.symm_apply_apply, ospEScalar_eq]


/-- **Applying `𝓔` to a Cauchy-type representation**: if `c g(Y) = ∫_{∂D} Σᵢ φᵢ(ζ − Y) Cᵢ(ζ) dσ`
on `Γ⁺`, with `φᵢ` of class `C¹` off the origin and `Cᵢ` continuous on `∂D`, and `𝓔g(Y) = 0`, then
`∫_{∂D} Σᵢ 𝓔_Y[φᵢ(ζ − Y)] Cᵢ(ζ) dσ = 0` — differentiation under the integral sign. -/
theorem ospE_cauchyRep_eq_zero {ι : Type*} [Fintype ι] {φ : ι → 𝔼 → ℂ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) {x | x ≠ 0}) {C : ι → 𝔼₂ → 𝔸}
    (hC : ∀ i, ContinuousOn (fun ζ => cCoordEquiv (q + 1 + q) (C i ζ)) D.boundary)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (c : ℂ) (hrep : ∀ Y' ∈ domainInner D, hIntegral D (fun ζ => ∑ i, φ i (𝔢 ζ - Y') • C i ζ) = c • g Y')
    {Y : 𝔼} (hY : Y ∈ domainInner D) (hE : ospE g Y = 0) :
    hIntegral D (fun ζ => ∑ i, ospEScalar (fun Y' => φ i (𝔢 ζ - Y')) Y • C i ζ) = 0 := by
  have hYb : Y ∉ domainBoundary D := notMem_domainBoundary_of_mem_domainInner D hY
  have hU' : IsOpen (domainBoundary D)ᶜ := (isClosed_domainBoundary D).isOpen_compl
  choose hint hD using fun i => hasFDerivAt_hIntegral_smul D (hφ i) (hC i) hYb
  set Lζ : ι → 𝔼₂ → (𝔼 →L[ℝ] 𝔠 × 𝔠) := fun i ζ =>
    ((cSmulL (q + 1 + q)).flip (D.boundary.indicator (fun ζ => cCoordEquiv (q + 1 + q) (C i ζ)) ζ)).comp
      (fderiv ℝ (fun Y' => φ i (𝔢 ζ - Y')) Y) with hLζ
  have hΦ : HasFDerivAt (fun Y' => cCoordEquiv (q + 1 + q) (hIntegral D fun ζ => ∑ i, φ i (𝔢 ζ - Y') • C i ζ))
      (∑ i, ∫ ζ, Lζ i ζ ∂D.surfaceMeasure) Y := by
    refine (HasFDerivAt.fun_sum fun i _ => hD i).congr_of_eventuallyEq ?_
    filter_upwards [hU'.mem_nhds hYb] with Y' hY'
    have hi := fun i => integrable_cCoordEquiv_smul D (hφ i).continuousOn (hC i) hY'
    rw [cCoordEquiv_hIntegral D (by simp only [map_sum]; exact integrable_finsetSum _ fun i _ => hi i)]
    simp only [map_sum]
    rw [integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_congr rfl fun i _ => (cCoordEquiv_hIntegral D (hi i)).symm
  have hg' := hg.hasFDerivAt hU (hsub (subset_closure hY))
  have hcg : HasFDerivAt (fun Y' => cCoordEquiv (q + 1 + q) (c • g Y'))
      ((cSmulL (q + 1 + q) c).comp (fderiv ℝ (fun y => cCoordEquiv (q + 1 + q) (g y)) Y)) Y := by
    simp only [cCoordEquiv_smul]
    exact (cSmulL (q + 1 + q) c).hasFDerivAt.comp Y hg'
  have hev : (fun Y' => cCoordEquiv (q + 1 + q) (hIntegral D fun ζ => ∑ i, φ i (𝔢 ζ - Y') • C i ζ)) =ᶠ[𝓝 Y]
      fun Y' => cCoordEquiv (q + 1 + q) (c • g Y') := by
    filter_upwards [(isOpen_domainInner D).mem_nhds hY] with Y' hY'
    rw [hrep Y' hY']
  have hL := (hcg.congr_of_eventuallyEq hev).unique hΦ
  have hg0 : ospΛ q Y (fderiv ℝ (fun y => cCoordEquiv (q + 1 + q) (g y)) Y) = 0 := by
    have h := ospE_eq_of_hasFDerivAt hg'
    rw [hE] at h
    have h' := congrArg (cCoordEquiv (q + 1 + q)) h
    rwa [map_zero, LinearEquiv.apply_symm_apply, eq_comm] at h'
  have h0 : ospΛ q Y (∑ i, ∫ ζ, Lζ i ζ ∂D.surfaceMeasure) = 0 := by
    rw [← hL, ospΛ_cSmulL, hg0, map_zero]
  have hpt : ∀ i, (fun ζ => ospΛ q Y (Lζ i ζ)) =ᵐ[D.surfaceMeasure]
      fun ζ => cCoordEquiv (q + 1 + q) (ospEScalar (fun Y' => φ i (𝔢 ζ - Y')) Y • C i ζ) := fun i => by
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    simp only [hLζ, indicator_of_mem hζ]
    rw [ospΛ_flip_comp, cCoordEquiv_smul, ospEScalar_eq]
  have hint2 : ∀ i, Integrable
      (fun ζ => cCoordEquiv (q + 1 + q) (ospEScalar (fun Y' => φ i (𝔢 ζ - Y')) Y • C i ζ)) D.surfaceMeasure :=
    fun i => ((ospΛ q Y).integrable_comp (hint i)).congr (hpt i)
  apply (cCoordEquiv (q + 1 + q)).injective
  rw [map_zero, cCoordEquiv_hIntegral D (by
    simp only [map_sum]; exact integrable_finsetSum _ fun i _ => hint2 i)]
  simp only [map_sum]
  rw [integral_finsetSum _ fun i _ => hint2 i, ← h0, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (ospΛ q Y).integral_comp_comm (hint i)]
  exact integral_congr_ae (hpt i).symm


private theorem sum_shape {m : ℕ} (a a' : Fin m → ℂ) (A A' : Fin m → 𝔸) (S S' G : 𝔸) :
    ((∑ j, a j • A j) * S - (∑ j, a' j • A' j) * S') * G =
      ∑ j, a j • (A j * S * G) + ∑ j, a' j • ((-1 : ℂ) • (A' j * S' * G)) := by
  simp only [sub_mul, Finset.sum_mul, smul_mul_assoc]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  module

/-- The general form of (36), (37): kernels `K = Σⱼ κⱼ Aⱼ`, `K' = Σⱼ κ'ⱼ A'ⱼ` with
`κⱼ = 2zⱼ/(a_{4p}|X|^{4p})`, `κ'ⱼ = 2zⱼᶜ/(a_{4p}|X|^{4p})`. -/
private theorem ospCauchy_euler_aux {A A' : Fin (q + 1 + q + 1) → 𝔸} {S S' : 𝔼₂ → 𝔸}
    (hS : CCont D.boundary S) (hS' : CCont D.boundary S') {K K' : 𝔼 → 𝔸}
    (hK : ∀ x, K x = ∑ j, (hermRadial x * zC _ j x) • A j)
    (hK' : ∀ x, K' x = ∑ j, (hermRadial x * zbarC _ j x) • A' j)
    {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hE : ospE g Y = 0) (c : ℂ)
    (hrep : ∀ Y' ∈ domainInner D,
      hIntegral D (fun ζ => (K (𝔢 ζ - Y') * S ζ - K' (𝔢 ζ - Y') * S' ζ) * g (𝔢 ζ)) = c • g Y') :
    hIntegral D (fun ζ => (ospE (fun Y' => K (𝔢 ζ - Y')) Y * S ζ -
      ospE (fun Y' => K' (𝔢 ζ - Y')) Y * S' ζ) * g (𝔢 ζ)) = 0 := by
  let φ : Fin (q + 1 + q + 1) ⊕ Fin (q + 1 + q + 1) → 𝔼 → ℂ := fun i x =>
    Sum.elim (fun j => hermRadial x * zC _ j x) (fun j => hermRadial x * zbarC _ j x) i
  let C : Fin (q + 1 + q + 1) ⊕ Fin (q + 1 + q + 1) → 𝔼₂ → 𝔸 := fun i ζ =>
    Sum.elim (fun j => A j * S ζ * g (𝔢 ζ)) (fun j => (-1 : ℂ) • (A' j * S' ζ * g (𝔢 ζ))) i
  have hφ : ∀ i, ContDiffOn ℝ 1 (φ i) {x | x ≠ 0} := by
    rintro (j | j)
    · exact contDiffOn_hermRadial_mul (contDiff_zC j)
    · exact contDiffOn_hermRadial_mul (contDiff_zbarC j)
  have hgt := hg.cCont_trace hsub
  have hC : ∀ i, ContinuousOn (fun ζ => cCoordEquiv (q + 1 + q) (C i ζ)) D.boundary := by
    rintro (j | j)
    · exact (((cCont_const (A j)).mul hS).mul hgt).cCoordEquiv
    · exact ((((cCont_const (A' j)).mul hS').mul hgt).smul (-1 : ℂ)).cCoordEquiv
  have hsum : ∀ (x : 𝔼) (ζ : 𝔼₂),
      (K x * S ζ - K' x * S' ζ) * g (𝔢 ζ) = ∑ i, φ i x • C i ζ := fun x ζ => by
    rw [Fintype.sum_sum_type, hK, hK']
    exact sum_shape _ _ _ _ _ _ _
  have h := ospE_cauchyRep_eq_zero hφ hC hU hsub hg c (fun Y' hY' => by
    rw [← hrep Y' hY']; congr 1; funext ζ; rw [hsum]) hY hE
  rw [← h]
  refine hIntegral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  have hne := sub_ne_zero_of_mem_boundary D (notMem_domainBoundary_of_mem_domainInner D hY) hζ
  have hd : ∀ i, DifferentiableAt ℝ (fun Y' => φ i (𝔢 ζ - Y')) Y := fun i =>
    (((hφ i).differentiableOn one_ne_zero).differentiableAt (isOpen_ne.mem_nhds hne)).comp Y
      ((differentiableAt_const _).sub differentiableAt_id)
  have e1 : (fun Y' => K (𝔢 ζ - Y')) = fun Y' => ∑ j, φ (Sum.inl j) (𝔢 ζ - Y') • A j :=
    funext fun _ => hK _
  have e2 : (fun Y' => K' (𝔢 ζ - Y')) = fun Y' => ∑ j, φ (Sum.inr j) (𝔢 ζ - Y') • A' j :=
    funext fun _ => hK' _
  rw [e1, e2, ospE_sum_smul_const (fun j => hd (Sum.inl j)),
    ospE_sum_smul_const (fun j => hd (Sum.inr j)), Fintype.sum_sum_type]
  exact sum_shape _ _ _ _ _ _ _

private theorem hermKernel_eq_sum (x : 𝔼) :
    hermKernel x = ∑ j, (hermRadial x * zC _ j x) • (𝔖).witt j := by
  rw [hermKernel_eq, hermZ_eq_sum, Finset.smul_sum]
  simp only [smul_smul]
  rfl

private theorem hermKernelDagger_eq_sum (x : 𝔼) :
    hermKernelDagger x = ∑ j, (hermRadial x * zbarC _ j x) • (𝔖).wittDagger j := by
  rw [hermKernelDagger_eq, hermZDagger_eq_sum, Finset.smul_sum]
  simp only [smul_smul]
  rfl

private theorem cSpinAd_sum (t : spinGroup (euclideanQuadraticForm (q + 1 + q + 1 + (q + 1 + q) + 1)))
    {ι : Type*} (s : Finset ι) (f : ι → 𝔸) : cSpinAd t (∑ i ∈ s, f i) = ∑ i ∈ s, cSpinAd t (f i) :=
  map_sum (AddMonoidHom.mk' (cSpinAd t) (cSpinAd_add t)) f s

/-- **[BDeSLS20, Theorem 1, (36)]**: for `g` `osp(4|2)`-monogenic in `Γ⁺` and `C¹` near
`closure Γ⁺`, `∫_{∂D} (𝓔_Y[𝓔(Z − V)] dσ_Z − 𝓔_Y[𝓔†(Z − V)] dσ_{Z†}) g = 0`, `Y ∈ Γ⁺`, `𝓔_Y` acting
on the kernels as functions of the interior point (the paper's `X`): `𝓔` applied to (32), `𝓔g = 0`,
differentiated under the integral sign. -/
theorem ospCauchy_euler_hermitean {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, IsOspMonogenicAt g x) :
    hIntegral D (fun ζ => (ospE (fun Y' => hermKernel (𝔢 ζ - Y')) Y * hermSurface D ζ -
      ospE (fun Y' => hermKernelDagger (𝔢 ζ - Y')) Y * hermSurfaceDagger D ζ) * g (𝔢 ζ)) = 0 :=
  ospCauchy_euler_aux cCont_hermSurface cCont_hermSurfaceDagger hermKernel_eq_sum
    hermKernelDagger_eq_sum hY hU hsub hg (hmon Y hY).2.2 _
    fun _ hY' => ospCauchy_hermitean hY' hU hsub hg hmon

/-- **[BDeSLS20, Theorem 1, (37)]**: the `J`-analogue,
`∫_{∂D} (𝓔_Y[𝓔^J(Z − V)] dσ_z^J − 𝓔_Y[𝓔^{†J}(Z − V)] dσ_z^{†J}) g = 0`, `Y ∈ Γ⁺`. -/
theorem ospCauchy_euler_twisted {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, IsOspMonogenicAt g x) :
    hIntegral D (fun ζ => (ospE (fun Y' => hermKernelT (paperJSpin q) (𝔢 ζ - Y')) Y *
        hermSurfaceT D (paperJSpin q) ζ -
      ospE (fun Y' => hermKernelDaggerT (paperJSpin q) (𝔢 ζ - Y')) Y *
        hermSurfaceDaggerT D (paperJSpin q) ζ) * g (𝔢 ζ)) = 0 := by
  refine ospCauchy_euler_aux (A := fun j => cSpinAd (paperJSpin q) ((𝔖).witt j))
    (A' := fun j => cSpinAd (paperJSpin q) ((𝔖).wittDagger j))
    ((cCont_hermSurface (D := D)).cSpinAd (paperJSpin q) |>.congr fun ζ _ =>
      (hermSurfaceT_eq D _ ζ).symm)
    ((cCont_hermSurfaceDagger (D := D)).cSpinAd (paperJSpin q) |>.congr fun ζ _ =>
      (hermSurfaceDaggerT_eq D _ ζ).symm)
    (fun x => ?_) (fun x => ?_) hY hU hsub hg (hmon Y hY).2.2 _
    fun _ hY' => ospCauchy_twisted hY' hU hsub hg hmon
  · rw [hermKernelT_eq, hermKernel_eq_sum, cSpinAd_sum]
    simp only [cSpinAd_smul]
  · rw [hermKernelDaggerT_eq, hermKernelDagger_eq_sum, cSpinAd_sum]
    simp only [cSpinAd_smul]

/-- **[BDeSLS20, Theorem 1, (34)–(35)]**: for `g` `osp(4|2)`-monogenic in `Γ⁺`,
`∫_{∂D} 𝓔† dσ_z g = 0` and `∫_{∂D} 𝓔^J dσ_z^{†J} g = 0`, `Y ∈ Γ⁺`. -/
theorem ospCauchy_split {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, IsOspMonogenicAt g x) :
    hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) = 0 ∧
      hIntegral D (fun ζ => hermKernelT (paperJSpin q) (𝔢 ζ - Y) *
        hermSurfaceDaggerT D (paperJSpin q) ζ * g (𝔢 ζ)) = 0 :=
  ⟨(quatCauchy_hermitean_split _ (Or.inl hY) hU hsub hg fun x hx => (hmon x hx).1).1,
    (quatCauchy_twisted_split _ (Or.inl hY) hU hsub hg fun x hx => (hmon x hx).1).1⟩

/-! ### Remark 4: the kernels of (36) and (37) -/

set_option quotPrecheck false in
local notation "σₛ" => (sphereMeasure (q + 1 + q + 1 + (q + 1 + q) + 1)).real univ

private theorem hermRadial_eq_fun : (hermRadial : 𝔼 → ℂ) = fun x =>
    (((2 / σₛ) * (euclideanNorm x ^ (q + 1 + q + 1 + (q + 1 + q) + 1))⁻¹ : ℝ) : ℂ) := by
  funext x
  rw [hermRadial]
  congr 1
  ring

private theorem hasFDerivAt_hermRadial {x : 𝔼} (hx : x ≠ 0) :
    HasFDerivAt (fun y : 𝔼 => (((2 / σₛ) *
      (euclideanNorm y ^ (q + 1 + q + 1 + (q + 1 + q) + 1))⁻¹ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((2 / σₛ) •
        ((-(((q + 1 + q + 1 + (q + 1 + q) + 1 : ℕ) : ℝ) *
          euclideanNorm x ^ (q + 1 + q + 1 + (q + 1 + q) + 1 - 1)) /
          (euclideanNorm x ^ (q + 1 + q + 1 + (q + 1 + q) + 1)) ^ 2) •
          ((1 / (2 * euclideanNorm x)) • ∑ i, (2 • x i ^ (2 - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1 + q + 1 + (q + 1 + q) + 1) => ℝ)
              i)))) x := by
  have hs : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  exact Complex.ofRealCLM.hasFDerivAt.comp x
    ((((hasDerivAt_pow _ (euclideanNorm x)).inv (pow_ne_zero _ hs.ne')).comp_hasFDerivAt x
      (hasFDerivAt_euclideanNorm hx)).const_mul (2 / σₛ))

/-- `∂_{z̄ₖ}` of the radial factor `2/(a_{4p}|X|^{4p})` at `x ≠ 0`:
`−(4p/(a_{4p}|X|^{4p+2})) zₖ`. -/
private theorem dzbar_hermRadial {x : 𝔼} (hx : x ≠ 0) (k : Fin (q + 1 + q + 1)) :
    dzbar _ hermRadial x k = -((((q + 1 + q + 1 + (q + 1 + q) + 1 : ℕ) : ℝ) /
      (σₛ * euclideanNorm x ^ (q + 1 + q + 1 + (q + 1 + q) + 1 + 2)) : ℝ) : ℂ) * zC _ k x := by
  have hs : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  have hσ : σₛ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  rw [hermRadial_eq_fun, dzbar, (hasFDerivAt_hermRadial hx).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, standardBasisVector, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.ofRealCLM_apply,
    zC, add_tsub_cancel_right, nsmul_eq_mul, Nat.cast_ofNat]
  have hs' : (euclideanNorm x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hσ' : (σₛ : ℂ) ≠ 0 := by exact_mod_cast hσ
  push_cast
  field_simp
  ring

private theorem zC_sub (j : Fin (q + 1 + q + 1)) (x y : 𝔼) : zC _ j (x - y) = zC _ j x - zC _ j y := by
  simp only [zC, Pi.sub_apply]; push_cast; ring

variable (q) in
/-- **The radial factor of Remark 4**: `𝓔_Y[2/(a_{4p}|V − Y|^{4p})] =
(4p/(a_{4p}ρ^{4p+2})) Σₖ (z_{2k−1}v_{2k} − z_{2k}v_{2k−1})`, `ρ = |V − Y|`, `4p` being the real
dimension. -/
def ospRadial (v Y : 𝔼) : ℂ :=
  ((((q + 1 + q + 1 + (q + 1 + q) + 1 : ℕ) : ℝ) /
      (σₛ * euclideanNorm (v - Y) ^ (q + 1 + q + 1 + (q + 1 + q) + 1 + 2)) : ℝ) : ℂ) *
    ∑ k, (zC _ (cIdx q k) Y * zC _ (dIdx q k) v - zC _ (dIdx q k) Y * zC _ (cIdx q k) v)

private theorem ospEScalar_hermRadial_sub {v Y : 𝔼} (h : v ≠ Y) :
    ospEScalar (fun Y' => hermRadial (v - Y')) Y = ospRadial q v Y := by
  have hx : v - Y ≠ 0 := sub_ne_zero.2 h
  simp only [ospEScalar, dzbar_comp_const_sub (differentiableAt_hermRadial hx),
    dzbar_hermRadial hx, zC_sub, ospRadial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The Leibniz rule for `𝓔`.** -/
private theorem ospEScalar_mul {f g : 𝔼 → ℂ} {x : 𝔼} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    ospEScalar (fun y => f y * g y) x = ospEScalar f x * g x + f x * ospEScalar g x := by
  simp only [ospEScalar, dzbar_mul hf hg, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem ospEScalar_zC_sub (j : Fin (q + 1 + q + 1)) (v Y : 𝔼) :
    ospEScalar (fun Y' => zC _ j (v - Y')) Y = 0 := by
  simp [ospEScalar, dzbar_comp_const_sub ((differentiable_zC j).differentiableAt), dzbar_zC]

private theorem sum_ospEScalar_zbarC_sub (v Y : 𝔼) :
    ∑ j, ospEScalar (fun Y' => zbarC _ j (v - Y')) Y • (𝔖).wittDagger j =
      ∑ k, (zC _ (dIdx q k) Y • (𝔖).wittDagger (cIdx q k) -
        zC _ (cIdx q k) Y • (𝔖).wittDagger (dIdx q k)) := by
  have hd : ∀ j, Differentiable ℝ (zbarC (q + 1 + q) j) := fun j =>
    (contDiff_zbarC j).differentiable one_ne_zero
  simp only [ospEScalar, dzbar_comp_const_sub ((hd _).differentiableAt), dzbar_zbarC,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_neg, mul_ite, mul_one, mul_zero, sub_smul, neg_smul, ite_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  abel

private theorem differentiableAt_kernel_coeff {ψ : 𝔼 → ℂ} (hψ : ContDiff ℝ 1 ψ) {v Y : 𝔼}
    (h : v ≠ Y) : DifferentiableAt ℝ (fun Y' => hermRadial (v - Y') * ψ (v - Y')) Y :=
  (((contDiffOn_hermRadial_mul hψ).differentiableOn one_ne_zero).differentiableAt
    (isOpen_ne.mem_nhds (sub_ne_zero.2 h))).comp Y ((differentiableAt_const _).sub differentiableAt_id)

private theorem differentiableAt_zC_sub (j : Fin (q + 1 + q + 1)) (v Y : 𝔼) :
    DifferentiableAt ℝ (fun Y' => zC (q + 1 + q) j (v - Y')) Y :=
  (differentiable_zC j).differentiableAt.comp Y ((differentiableAt_const _).sub differentiableAt_id)

private theorem differentiableAt_radial_sub {v Y : 𝔼} (h : v ≠ Y) :
    DifferentiableAt ℝ (fun Y' => hermRadial (v - Y')) Y :=
  (differentiableAt_hermRadial (sub_ne_zero.2 h)).comp Y
    ((differentiableAt_const _).sub differentiableAt_id)

/-- **[BDeSLS20, Remark 4], first kernel**: `𝓔_Y 𝓔(V − Y) = 𝓔_Y[2/(a_{4p}ρ^{4p})] Z(V − Y)`,
i.e. `(4p/(a_{4p}ρ^{4p+2})) Σₖ (z_{2k−1}v_{2k} − z_{2k}v_{2k−1}) (v − z)` as printed. -/
theorem ospE_hermKernel_sub {v Y : 𝔼} (h : v ≠ Y) :
    ospE (fun Y' => hermKernel (v - Y')) Y = ospRadial q v Y • hermZ (v - Y) := by
  have e : (fun Y' => hermKernel (v - Y')) =
      fun Y' => ∑ j, (hermRadial (v - Y') * zC _ j (v - Y')) • (𝔖).witt j :=
    funext fun _ => hermKernel_eq_sum _
  rw [e, ospE_sum_smul_const (fun j => differentiableAt_kernel_coeff (contDiff_zC j) h),
    hermZ_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ospEScalar_mul (differentiableAt_radial_sub h) (differentiableAt_zC_sub j v Y),
    ospEScalar_hermRadial_sub h, ospEScalar_zC_sub, mul_zero, add_zero, smul_smul]

/-- **[BDeSLS20, Remark 4], second kernel**: `𝓔_Y 𝓔†(V − Y) =
𝓔_Y[2/(a_{4p}ρ^{4p})] Z†(V − Y) + (2/(a_{4p}ρ^{4p})) z^J`, `z^J = Σₖ (z_{2k}𝔣†_{2k−1} − z_{2k−1}𝔣†_{2k})`
(the printed form, in the library's Witt basis). -/
theorem ospE_hermKernelDagger_sub {v Y : 𝔼} (h : v ≠ Y) :
    ospE (fun Y' => hermKernelDagger (v - Y')) Y = ospRadial q v Y • hermZDagger (v - Y) +
      hermRadial (v - Y) • ∑ k, (zC _ (dIdx q k) Y • (𝔖).wittDagger (cIdx q k) -
        zC _ (cIdx q k) Y • (𝔖).wittDagger (dIdx q k)) := by
  have e : (fun Y' => hermKernelDagger (v - Y')) =
      fun Y' => ∑ j, (hermRadial (v - Y') * zbarC _ j (v - Y')) • (𝔖).wittDagger j :=
    funext fun _ => hermKernelDagger_eq_sum _
  have hzb : ∀ j, DifferentiableAt ℝ (fun Y' => zbarC (q + 1 + q) j (v - Y')) Y := fun j =>
    ((contDiff_zbarC j).differentiable one_ne_zero).differentiableAt.comp Y
      ((differentiableAt_const _).sub differentiableAt_id)
  rw [e, ospE_sum_smul_const (fun j => differentiableAt_kernel_coeff (contDiff_zbarC j) h),
    hermZDagger_eq_sum, ← sum_ospEScalar_zbarC_sub, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ospEScalar_mul (differentiableAt_radial_sub h) (hzb j), ospEScalar_hermRadial_sub h, add_smul,
    smul_smul, smul_smul]

/-- **[BDeSLS20, Remark 4], third kernel**, for any spin element `t`:
`𝓔_Y 𝓔^J(V − Y) = 𝓔_Y[2/(a_{4p}ρ^{4p})] φ_t(Z(V − Y))` (for the paper's `t`, `φ_t(Z) = J[Z] = Z^J`,
the printed `v^J − z^J`). -/
theorem ospE_hermKernelT_sub (t : spinGroup (euclideanQuadraticForm (q + 1 + q + 1 + (q + 1 + q) + 1)))
    {v Y : 𝔼} (h : v ≠ Y) :
    ospE (fun Y' => hermKernelT t (v - Y')) Y = ospRadial q v Y • cSpinAd t (hermZ (v - Y)) := by
  have e : (fun Y' => hermKernelT t (v - Y')) =
      fun Y' => ∑ j, (hermRadial (v - Y') * zC _ j (v - Y')) • cSpinAd t ((𝔖).witt j) :=
    funext fun _ => by
      rw [hermKernelT_eq, hermKernel_eq_sum, cSpinAd_sum]; simp only [cSpinAd_smul]
  have e' : ospE (fun Y' => hermKernel (v - Y')) Y =
      ∑ j, ospEScalar (fun Y' => hermRadial (v - Y') * zC _ j (v - Y')) Y • (𝔖).witt j := by
    rw [show (fun Y' => hermKernel (v - Y')) =
        fun Y' => ∑ j, (hermRadial (v - Y') * zC _ j (v - Y')) • (𝔖).witt j from
      funext fun _ => hermKernel_eq_sum _]
    exact ospE_sum_smul_const (fun j => differentiableAt_kernel_coeff (contDiff_zC j) h) _
  rw [e, ospE_sum_smul_const (fun j => differentiableAt_kernel_coeff (contDiff_zC j) h),
    ← cSpinAd_smul, ← ospE_hermKernel_sub h, e', cSpinAd_sum]
  simp only [cSpinAd_smul]

/-- **[BDeSLS20, Remark 4], fourth kernel**, for any spin element `t`:
`𝓔_Y 𝓔^{†J}(V − Y) = 𝓔_Y[2/(a_{4p}ρ^{4p})] φ_t(Z†(V − Y)) + (2/(a_{4p}ρ^{4p})) φ_t(z^J)`. -/
theorem ospE_hermKernelDaggerT_sub
    (t : spinGroup (euclideanQuadraticForm (q + 1 + q + 1 + (q + 1 + q) + 1))) {v Y : 𝔼}
    (h : v ≠ Y) :
    ospE (fun Y' => hermKernelDaggerT t (v - Y')) Y =
      ospRadial q v Y • cSpinAd t (hermZDagger (v - Y)) +
        hermRadial (v - Y) • cSpinAd t (∑ k, (zC _ (dIdx q k) Y • (𝔖).wittDagger (cIdx q k) -
          zC _ (cIdx q k) Y • (𝔖).wittDagger (dIdx q k))) := by
  have e : (fun Y' => hermKernelDaggerT t (v - Y')) =
      fun Y' => ∑ j, (hermRadial (v - Y') * zbarC _ j (v - Y')) • cSpinAd t ((𝔖).wittDagger j) :=
    funext fun _ => by
      rw [hermKernelDaggerT_eq, hermKernelDagger_eq_sum, cSpinAd_sum]; simp only [cSpinAd_smul]
  have e' : ospE (fun Y' => hermKernelDagger (v - Y')) Y =
      ∑ j, ospEScalar (fun Y' => hermRadial (v - Y') * zbarC _ j (v - Y')) Y • (𝔖).wittDagger j := by
    rw [show (fun Y' => hermKernelDagger (v - Y')) =
        fun Y' => ∑ j, (hermRadial (v - Y') * zbarC _ j (v - Y')) • (𝔖).wittDagger j from
      funext fun _ => hermKernelDagger_eq_sum _]
    exact ospE_sum_smul_const (fun j => differentiableAt_kernel_coeff (contDiff_zbarC j) h) _
  rw [e, ospE_sum_smul_const (fun j => differentiableAt_kernel_coeff (contDiff_zbarC j) h),
    ← cSpinAd_smul, ← cSpinAd_smul, ← cSpinAd_add, ← ospE_hermKernelDagger_sub h, e', cSpinAd_sum]
  simp only [cSpinAd_smul]

end Osp

/-! ## Example 2 for `p = 1` -/

section Example2

local notation "𝔸₁" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (0 + 1 + 0 + 1 + (0 + 1 + 0) + 1)
local notation "𝔼₁" => EuclideanPoint (0 + 1 + 0 + 1 + (0 + 1 + 0) + 1)
local notation "𝔖₁" => complexEucGens (0 + 1 + 0 + 1 + (0 + 1 + 0 + 1))

/-- The spinor `f = 𝔣₁† I` of `𝕊¹ = 𝕊¹₁` (`p = 1`). -/
def example2Spinor : 𝔸₁ := (𝔖₁).wittDagger (cIdx 0 0) * (𝔖₁).hermIdem

/-- `P f = 0`. -/
theorem ospP_mul_example2Spinor : ospP 0 * example2Spinor = 0 := by
  rw [ospP, Fin.sum_univ_one, example2Spinor, mul_assoc, CliffordGens.witt_mul_wittDagger_mul_hermIdem]
  simp [CliffordGens.witt_mul_hermIdem]

private theorem wittDagger_mul_example2Spinor :
    (𝔖₁).wittDagger (dIdx 0 0) * example2Spinor ≠ 0 := by
  have h := topSpinor_ne_zero (n := 0 + 1 + 0)
  rw [topSpinor] at h
  intro h0
  apply h
  have e : (List.ofFn (𝔖₁).wittDagger).prod =
      (𝔖₁).wittDagger (cIdx 0 0) * (𝔖₁).wittDagger (dIdx 0 0) := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    rfl
  rw [e]
  calc (𝔖₁).wittDagger (cIdx 0 0) * (𝔖₁).wittDagger (dIdx 0 0) * (𝔖₁).hermIdem
      = ((𝔖₁).wittDagger (cIdx 0 0) * (𝔖₁).wittDagger (dIdx 0 0) +
          (𝔖₁).wittDagger (dIdx 0 0) * (𝔖₁).wittDagger (cIdx 0 0)) * (𝔖₁).hermIdem -
        (𝔖₁).wittDagger (dIdx 0 0) * ((𝔖₁).wittDagger (cIdx 0 0) * (𝔖₁).hermIdem) := by
        rw [add_mul, mul_assoc ((𝔖₁).wittDagger (dIdx 0 0)), add_sub_cancel_right]
    _ = 0 := by
        rw [(𝔖₁).wittDagger_anticomm, zero_mul, ← example2Spinor, h0, sub_zero]

/-- **[BDeSLS20, Example 2] is false as printed**: for `p = 1` the scalar polynomial `V = z₂` is in
`Ker 𝓔`, `f = 𝔣₁† I ∈ 𝕊¹₁` (`P f = 0`), yet `H = V f` is not quaternionic monogenic (nor
h-monogenic): `∂_z(z₂ 𝔣₁† I) = 𝔣₂† 𝔣₁† I ≠ 0`. Stated for every `f ∈ 𝕊¹ = span{𝔣₁† I, 𝔣₂† I}`
with `P f = 0` and every smooth `V ∈ Ker 𝓔`. -/
theorem example2_printed :
    ¬ ∀ V : 𝔼₁ → ℂ, ContDiff ℝ ⊤ V → (∀ x, ospEScalar V x = 0) →
      ∀ f : 𝔸₁, (∃ a b : ℂ, f = a • ((𝔖₁).wittDagger (cIdx 0 0) * (𝔖₁).hermIdem) +
          b • ((𝔖₁).wittDagger (dIdx 0 0) * (𝔖₁).hermIdem)) → ospP 0 * f = 0 →
        ∀ x, IsQuatMonogenicAt (n := 0 + 1 + 0) (paperJSpin 0) (fun y => V y • f) x := by
  intro h
  have hV : ContDiff ℝ ⊤ (zC (0 + 1 + 0) (dIdx 0 0)) := by
    rw [zC_eq_zCL]; exact (zCL _).contDiff
  have hE : ∀ x, ospEScalar (zC (0 + 1 + 0) (dIdx 0 0)) x = 0 := fun x => by
    simp [ospEScalar, dzbar_zC]
  have hq := h _ hV hE example2Spinor ⟨1, 0, by simp [example2Spinor]⟩
    ospP_mul_example2Spinor 0
  rw [isQuatMonogenicAt_iff, hDiracZ_smul_const (differentiable_zC _ _)] at hq
  apply wittDagger_mul_example2Spinor
  have := hq.1
  simpa only [dzC_zC, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using this

/-- **[BDeSLS20, §7, p. 24], the literal reading of "trivially `∂_{z†} f^r_r = ∂_{z†}^J f^r_r = 0`"
fails**: for `p = 1`, `f = z̄₁ 𝔣₁† I` takes values in `𝕊¹₁ = Ker P` and satisfies
`∂_z f = 0 = ∂_z^J f`, yet `∂_{z†} f = I ≠ 0`, so `f` is not quaternionic monogenic: for a
`Ker P`-valued function, quaternionic monogenicity is not the system `{∂_z f = 0, ∂_z^J f = 0}`. -/
theorem kerP_quatMonogenic_counterexample (x : 𝔼₁) :
    ospP 0 * (zbarC (0 + 1 + 0) (cIdx 0 0) x • example2Spinor) = 0 ∧
      hDiracZ (n := 0 + 1 + 0) (fun y => zbarC (0 + 1 + 0) (cIdx 0 0) y • example2Spinor) x = 0 ∧
      hDiracZT (n := 0 + 1 + 0) (paperJSpin 0) (fun y => zbarC (0 + 1 + 0) (cIdx 0 0) y • example2Spinor) x = 0 ∧
      ¬ IsQuatMonogenicAt (n := 0 + 1 + 0) (paperJSpin 0)
        (fun y => zbarC (0 + 1 + 0) (cIdx 0 0) y • example2Spinor) x := by
  have hd : DifferentiableAt ℝ (zbarC (0 + 1 + 0) (cIdx 0 0)) x :=
    (contDiff_zbarC (n := 0 + 1 + 0) (cIdx 0 0)).differentiable one_ne_zero x
  refine ⟨by rw [mul_smul_comm, ospP_mul_example2Spinor, smul_zero], ?_, ?_, fun hq => ?_⟩
  · rw [hDiracZ_smul_const (n := 0 + 1 + 0) hd]
    simp only [dzC_zbarC, zero_smul, Finset.sum_const_zero]
  · rw [hDiracZT_eq]
    simp only [cSpinAd_smul]
    rw [hDiracZ_smul_const (n := 0 + 1 + 0) hd]
    simp only [dzC_zbarC, zero_smul, Finset.sum_const_zero, cSpinAd_zero]
  · rw [isQuatMonogenicAt_iff, hDiracZDagger_smul_const (n := 0 + 1 + 0) hd] at hq
    have h := hq.2.1
    simp only [dzbar_zbarC, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, example2Spinor, CliffordGens.witt_mul_wittDagger_mul_hermIdem] at h
    exact hermIdem_ne_zero (n := 0 + 1 + 0 + 1) h

end Example2

end CliffordAnalysis
