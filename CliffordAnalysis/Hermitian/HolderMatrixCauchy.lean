/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.SphereHolderAlgebra
public import CliffordAnalysis.Hardy.SphereHolderPlemelj

/-!
# The Hermitean Cauchy integral of Hölder densities: null solutions, boundary values, jump

[ABBDeSS12b, Theorem 3] for `ν`-Hölder densities, `0 < ν ≤ 1`, on a smooth domain `Γ⁺` of
`ℝ^{2n}` (the paper's `n` written `n + 1`), from [BDKDeS08, (4.4), Proposition 5.1] and the
Plemelj–Sokhotzki formulae for Hölder densities (`Hardy/HypersurfacePlemelj.lean`,
`Hardy/HypersurfaceRotated.lean`). For `ℂ_{2n}`-valued densities `g₁`, `g₂` on `∂Γ` whose real and
imaginary parts are `ν`-Hölder in coordinates:

* `C`, `C|`, `H`, `H|` on `ℂ_{2n}`-valued densities, on both parts (`cplxCauchy`, `cplxTwistedCauchy`,
  `cplxHilbert`, `cplxTwistedHilbert`), and convergence of `ℂ_{2n}`-valued functions on the coordinates
  of both parts (`TendstoC`);
* the Hermitean Cauchy integral `C_Γ[G₁₂]` (`matrixCauchy`) is the `L²` one of the classes of
  `g₁`, `g₂` (`matrixCauchyL2_hermMatOf`), hence **H-monogenic in `Γ^±`**
  (`isHMonogenicAt_matrixCauchy`), and off `∂Γ`
  `C_Γ[G₁₂] = ½c [[C[g₁ − g₂] + C|[g₁ + g₂], −C[g₁ − g₂] + C|[g₁ + g₂]], …]` pointwise
  (`matrixCauchy_eq`, (4.4));
* **the boundary values**: `C_Γ[G₁₂] → P^±[G₁₂]` from `Γ^±`, unrestricted approach
  (`tendstoC_matrixCauchy_domainInner`, `tendstoC_matrixCauchy_domainOuter`), with
  `P^±[G₁₂] = ½c [[±½(g₁ − g₂) + ½H[g₁ − g₂] + ½(g₁ + g₂) + ½H|[g₁ + g₂], …]]`
  (`matCauchyPlus`, `matCauchyMinus`), and **the jump** `P⁺ − P⁻ = c G₁₂`
  (`matCauchyPlus_sub_matCauchyMinus`), `c = (−1)^{n(n+1)/2}(2i)ⁿ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct NNReal

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)

/-! ## Convergence of `ℂ_{2n}`-valued functions -/

section TendstoC

/-- **Convergence of a `ℂ_{2n}`-valued function**, on the coordinates of its real and imaginary
parts. -/
def TendstoC {α : Type*} (F : α → 𝔸) (l : Filter α) (v : 𝔸) : Prop :=
  Tendsto (fun Y => 𝔈 (complexifyRe (F Y))) l (𝓝 (𝔈 (complexifyRe v))) ∧
    Tendsto (fun Y => 𝔈 (complexifyIm (F Y))) l (𝓝 (𝔈 (complexifyIm v)))

variable {α : Type*} {l : Filter α}

theorem TendstoC.add {F G : α → 𝔸} {v w : 𝔸} (hF : TendstoC F l v) (hG : TendstoC G l w) :
    TendstoC (fun Y => F Y + G Y) l (v + w) :=
  ⟨by simpa only [map_add] using hF.1.add hG.1, by simpa only [map_add] using hF.2.add hG.2⟩

theorem TendstoC.neg {F : α → 𝔸} {v : 𝔸} (hF : TendstoC F l v) : TendstoC (fun Y => -F Y) l (-v) :=
  ⟨by simpa only [map_neg] using hF.1.neg, by simpa only [map_neg] using hF.2.neg⟩

theorem TendstoC.const_smul {F : α → 𝔸} {v : 𝔸} (hF : TendstoC F l v) (c : ℂ) :
    TendstoC (fun Y => c • F Y) l (c • v) := by
  have e₁ : ∀ x : 𝔸, 𝔈 (complexifyRe (c • x)) =
      c.re • 𝔈 (complexifyRe x) - c.im • 𝔈 (complexifyIm x) := fun x => by
    rw [complexifyRe_smul, map_sub, map_smul, map_smul]
  have e₂ : ∀ x : 𝔸, 𝔈 (complexifyIm (c • x)) =
      c.im • 𝔈 (complexifyRe x) + c.re • 𝔈 (complexifyIm x) := fun x => by
    rw [complexifyIm_smul, map_add, map_smul, map_smul]; exact add_comm _ _
  refine ⟨?_, ?_⟩
  · simp only [e₁]
    exact (hF.1.const_smul c.re).sub (hF.2.const_smul c.im)
  · simp only [e₂]
    exact (hF.1.const_smul c.im).add (hF.2.const_smul c.re)

theorem TendstoC.congr' {F F' : α → 𝔸} {v : 𝔸} (hF : TendstoC F l v) (h : F =ᶠ[l] F') :
    TendstoC F' l v :=
  ⟨hF.1.congr' (h.mono fun Y hY => by simp only [hY]),
    hF.2.congr' (h.mono fun Y hY => by simp only [hY])⟩

/-- Convergence of `cplx A B` from the convergence of the coordinates of `A` and `B`. -/
theorem tendstoC_cplx {A B : α → ℛ} {a b : ℛ} (hA : Tendsto (fun Y => 𝔈 (A Y)) l (𝓝 (𝔈 a)))
    (hB : Tendsto (fun Y => 𝔈 (B Y)) l (𝓝 (𝔈 b))) :
    TendstoC (fun Y => cplx (A Y) (B Y)) l (cplx a b) := by
  simpa only [TendstoC, complexifyRe_cplx, complexifyIm_cplx] using ⟨hA, hB⟩

end TendstoC

/-! ## `C`, `C|`, `H`, `H|` on `ℂ_{2n}`-valued densities -/

section Densities

variable (D : SmoothDomain (n + 1 + n + 1))

/-- `C` on `ℂ_{2n}`-valued densities, on both parts. -/
def cplxCauchy (g : 𝔼₂ → 𝔸) (Y : 𝔼) : 𝔸 :=
  cplx (hypersurfaceCauchy D (reF g) Y) (hypersurfaceCauchy D (imF g) Y)

/-- `C|` on `ℂ_{2n}`-valued densities, on both parts. -/
def cplxTwistedCauchy (g : 𝔼₂ → 𝔸) (Y : 𝔼) : 𝔸 :=
  cplx (rotCauchy D (sJSpin n) (reF g) Y) (rotCauchy D (sJSpin n) (imF g) Y)

/-- `H` on `ℂ_{2n}`-valued densities, on both parts. -/
def cplxHilbert (g : 𝔼₂ → 𝔸) (ξ : 𝔼₂) : 𝔸 :=
  cplx (hypersurfaceHilbert D (reF g) ξ) (hypersurfaceHilbert D (imF g) ξ)

/-- `H|` on `ℂ_{2n}`-valued densities, on both parts. -/
def cplxTwistedHilbert (g : 𝔼₂ → 𝔸) (ξ : 𝔼₂) : 𝔸 :=
  cplx (rotHilbert D (sJSpin n) (reF g) ξ) (rotHilbert D (sJSpin n) (imF g) ξ)

/-- **The interior boundary value** `P⁺[G₁₂]` of the Hermitean Cauchy integral, by its first row:
`½c (½(g₁ − g₂) + ½H[g₁ − g₂] + ½(g₁ + g₂) + ½H|[g₁ + g₂], −(½(g₁ − g₂) + ½H[g₁ − g₂]) + ½(g₁ + g₂)
+ ½H|[g₁ + g₂])`. -/
def matCauchyPlus (g₁ g₂ : 𝔼₂ → 𝔸) (ξ : 𝔼₂) : 𝔸 × 𝔸 :=
  ((hermConst n / 2) • ((2 : ℂ)⁻¹ • ((g₁ ξ - g₂ ξ) + cplxHilbert D (fun ζ => g₁ ζ - g₂ ζ) ξ) +
      (2 : ℂ)⁻¹ • ((g₁ ξ + g₂ ξ) + cplxTwistedHilbert D (fun ζ => g₁ ζ + g₂ ζ) ξ)),
    (hermConst n / 2) • (-((2 : ℂ)⁻¹ • ((g₁ ξ - g₂ ξ) + cplxHilbert D (fun ζ => g₁ ζ - g₂ ζ) ξ)) +
      (2 : ℂ)⁻¹ • ((g₁ ξ + g₂ ξ) + cplxTwistedHilbert D (fun ζ => g₁ ζ + g₂ ζ) ξ)))

/-- **The exterior boundary value** `P⁻[G₁₂]`: as `P⁺[G₁₂]` with `−½(g₁ ∓ g₂)` for `½(g₁ ∓ g₂)`. -/
def matCauchyMinus (g₁ g₂ : 𝔼₂ → 𝔸) (ξ : 𝔼₂) : 𝔸 × 𝔸 :=
  ((hermConst n / 2) • ((2 : ℂ)⁻¹ • (-(g₁ ξ - g₂ ξ) + cplxHilbert D (fun ζ => g₁ ζ - g₂ ζ) ξ) +
      (2 : ℂ)⁻¹ • (-(g₁ ξ + g₂ ξ) + cplxTwistedHilbert D (fun ζ => g₁ ζ + g₂ ζ) ξ)),
    (hermConst n / 2) • (-((2 : ℂ)⁻¹ • (-(g₁ ξ - g₂ ξ) + cplxHilbert D (fun ζ => g₁ ζ - g₂ ζ) ξ)) +
      (2 : ℂ)⁻¹ • (-(g₁ ξ + g₂ ξ) + cplxTwistedHilbert D (fun ζ => g₁ ζ + g₂ ζ) ξ)))

/-- **The jump** `P⁺[G₁₂] − P⁻[G₁₂] = c G₁₂`, `c = (−1)^{n(n+1)/2}(2i)ⁿ`, of the formulas. -/
theorem matCauchyPlus_sub_matCauchyMinus (g₁ g₂ : 𝔼₂ → 𝔸) (ξ : 𝔼₂) :
    matCauchyPlus D g₁ g₂ ξ - matCauchyMinus D g₁ g₂ ξ =
      (hermConst n • g₁ ξ, hermConst n • g₂ ξ) := by
  simp only [matCauchyPlus, matCauchyMinus, Prod.mk_sub_mk, ← smul_sub]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

/-- The circulant matrix of the `L²` classes of the parts of `g₁`, `g₂`. -/
def hermMatOf (g₁ g₂ : 𝔼₂ → 𝔸) : HermMatL2 D :=
  WithLp.toLp 2 (WithLp.toLp 2 (boundaryL2 D (reF g₁), boundaryL2 D (imF g₁)),
    WithLp.toLp 2 (boundaryL2 D (reF g₂), boundaryL2 D (imF g₂)))

variable {D}

private theorem cplx_boundaryL2_ae {g : 𝔼₂ → 𝔸}
    (hre : ContinuousOn (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (him : ContinuousOn (fun ζ => 𝔈 (imF g ζ)) D.boundary) :
    ∀ᵐ ζ ∂D.surfaceMeasure,
      cplx ((κ).symm (boundaryL2 D (reF g) ζ)) ((κ).symm (boundaryL2 D (imF g) ζ)) = g ζ := by
  filter_upwards [boundaryL2_ae_eq (memLp_of_continuousOn hre),
    boundaryL2_ae_eq (memLp_of_continuousOn him)] with ζ h1 h2
  rw [h1, h2, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact cplx_re_im (g ζ)

/-- **The Hermitean Cauchy integral of continuous densities is the `L²` one** of their classes. -/
theorem matrixCauchyL2_hermMatOf {g₁ g₂ : 𝔼₂ → 𝔸}
    (h₁r : ContinuousOn (fun ζ => 𝔈 (reF g₁ ζ)) D.boundary)
    (h₁i : ContinuousOn (fun ζ => 𝔈 (imF g₁ ζ)) D.boundary)
    (h₂r : ContinuousOn (fun ζ => 𝔈 (reF g₂ ζ)) D.boundary)
    (h₂i : ContinuousOn (fun ζ => 𝔈 (imF g₂ ζ)) D.boundary) :
    matrixCauchyL2 D (hermMatOf D g₁ g₂) = matrixCauchy D g₁ g₂ := by
  funext Y
  have e₁ := cplx_boundaryL2_ae h₁r h₁i
  have e₂ := cplx_boundaryL2_ae h₂r h₂i
  refine Prod.ext (hIntegral_congr_ae ?_) (hIntegral_congr_ae ?_) <;>
    filter_upwards [e₁, e₂] with ζ h₁ h₂ <;>
    simp only [hermRep, hermMatOf, pairOf, h₁, h₂]

/-- **H-monogenicity** [BDKDeS08, §4]: the Hermitean Cauchy integral of continuous densities is
H-monogenic off `∂Γ`. -/
theorem isHMonogenicAt_matrixCauchy {g₁ g₂ : 𝔼₂ → 𝔸}
    (h₁r : ContinuousOn (fun ζ => 𝔈 (reF g₁ ζ)) D.boundary)
    (h₁i : ContinuousOn (fun ζ => 𝔈 (imF g₁ ζ)) D.boundary)
    (h₂r : ContinuousOn (fun ζ => 𝔈 (reF g₂ ζ)) D.boundary)
    (h₂i : ContinuousOn (fun ζ => 𝔈 (imF g₂ ζ)) D.boundary) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    IsHMonogenicAt (fun Y => (matrixCauchy D g₁ g₂ Y).1)
      (fun Y => (matrixCauchy D g₁ g₂ Y).2) Y := by
  rw [← matrixCauchyL2_hermMatOf h₁r h₁i h₂r h₂i]
  exact isHMonogenicAt_matrixCauchyL2 _ hY

private theorem continuousOn_reF_sub {g₁ g₂ : 𝔼₂ → 𝔸}
    (h₁ : ContinuousOn (fun ζ => 𝔈 (reF g₁ ζ)) D.boundary)
    (h₂ : ContinuousOn (fun ζ => 𝔈 (reF g₂ ζ)) D.boundary) :
    ContinuousOn (fun ζ => 𝔈 (reF (fun ζ => g₁ ζ - g₂ ζ) ζ)) D.boundary :=
  (h₁.sub h₂).congr fun ζ _ => by simp only [reF, map_sub, Pi.sub_apply]

/-- **[BDKDeS08, (4.4)] pointwise**: off `∂Γ`, for continuous densities,
`C_Γ[G₁₂] = ½c [[C[g₁ − g₂] + C|[g₁ + g₂], −C[g₁ − g₂] + C|[g₁ + g₂]], …]`. -/
theorem matrixCauchy_eq {g₁ g₂ : 𝔼₂ → 𝔸}
    (h₁r : ContinuousOn (fun ζ => 𝔈 (reF g₁ ζ)) D.boundary)
    (h₁i : ContinuousOn (fun ζ => 𝔈 (imF g₁ ζ)) D.boundary)
    (h₂r : ContinuousOn (fun ζ => 𝔈 (reF g₂ ζ)) D.boundary)
    (h₂i : ContinuousOn (fun ζ => 𝔈 (imF g₂ ζ)) D.boundary) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    matrixCauchy D g₁ g₂ Y =
      ((hermConst n / 2) • (cplxCauchy D (fun ζ => g₁ ζ - g₂ ζ) Y +
          cplxTwistedCauchy D (fun ζ => g₁ ζ + g₂ ζ) Y),
        (hermConst n / 2) • (-cplxCauchy D (fun ζ => g₁ ζ - g₂ ζ) Y +
          cplxTwistedCauchy D (fun ζ => g₁ ζ + g₂ ζ) Y)) := by
  have m₁r := memLp_of_continuousOn h₁r
  have m₁i := memLp_of_continuousOn h₁i
  have m₂r := memLp_of_continuousOn h₂r
  have m₂i := memLp_of_continuousOn h₂i
  have hsr : boundaryL2 D (reF g₁) - boundaryL2 D (reF g₂) =
      boundaryL2 D (reF fun ζ => g₁ ζ - g₂ ζ) := by
    rw [← boundaryL2_sub m₁r m₂r]
    congr 1; funext ζ; exact (map_sub _ _ _).symm
  have hsi : boundaryL2 D (imF g₁) - boundaryL2 D (imF g₂) =
      boundaryL2 D (imF fun ζ => g₁ ζ - g₂ ζ) := by
    rw [← boundaryL2_sub m₁i m₂i]
    congr 1; funext ζ; exact (map_sub _ _ _).symm
  have har : boundaryL2 D (reF g₁) + boundaryL2 D (reF g₂) =
      boundaryL2 D (reF fun ζ => g₁ ζ + g₂ ζ) := by
    rw [← boundaryL2_add m₁r m₂r]
    congr 1; funext ζ; exact (map_add _ _ _).symm
  have hai : boundaryL2 D (imF g₁) + boundaryL2 D (imF g₂) =
      boundaryL2 D (imF fun ζ => g₁ ζ + g₂ ζ) := by
    rw [← boundaryL2_add m₁i m₂i]
    congr 1; funext ζ; exact (map_add _ _ _).symm
  have msr := memLp_of_continuousOn (D := D) (u := reF fun ζ => g₁ ζ - g₂ ζ) (by
    exact (h₁r.sub h₂r).congr fun ζ _ => by simp only [reF, map_sub, Pi.sub_apply])
  have msi := memLp_of_continuousOn (D := D) (u := imF fun ζ => g₁ ζ - g₂ ζ) (by
    exact (h₁i.sub h₂i).congr fun ζ _ => by simp only [imF, map_sub, Pi.sub_apply])
  have mar := memLp_of_continuousOn (D := D) (u := reF fun ζ => g₁ ζ + g₂ ζ) (by
    exact (h₁r.add h₂r).congr fun ζ _ => by simp only [reF, map_add, Pi.add_apply])
  have mai := memLp_of_continuousOn (D := D) (u := imF fun ζ => g₁ ζ + g₂ ζ) (by
    exact (h₁i.add h₂i).congr fun ζ _ => by simp only [imF, map_add, Pi.add_apply])
  rw [← matrixCauchyL2_hermMatOf h₁r h₁i h₂r h₂i, matrixCauchyL2_eq _ hY]
  simp only [cCauchyL2, cTwistedCauchyL2, hermMatOf, pairOf, WithLp.ofLp_sub, WithLp.ofLp_add,
    WithLp.ofLp_toLp, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, hsr, hsi, har, hai,
    hypersurfaceCauchyL2_boundaryL2 msr, hypersurfaceCauchyL2_boundaryL2 msi,
    rotCauchyL2_boundaryL2 mar, rotCauchyL2_boundaryL2 mai, cplxCauchy, cplxTwistedCauchy]

end Densities

/-! ## The boundary values for Hölder densities -/

section BoundaryValues

variable {D : SmoothDomain (n + 1 + n + 1)} {L ν : ℝ≥0}

private theorem two_inv_smul_add_cplx (x : 𝔸) (A B : ℛ) :
    (2 : ℂ)⁻¹ • (x + cplx A B) =
      cplx ((2 : ℝ)⁻¹ • complexifyRe x + (2 : ℝ)⁻¹ • A)
        ((2 : ℝ)⁻¹ • complexifyIm x + (2 : ℝ)⁻¹ • B) := by
  refine complexify_ext ?_ ?_ <;>
    simp only [complexifyRe_smul, complexifyIm_smul, map_add, complexifyRe_cplx,
      complexifyIm_cplx] <;>
    norm_num

private theorem two_inv_smul_neg_add_cplx (x : 𝔸) (A B : ℛ) :
    (2 : ℂ)⁻¹ • (-x + cplx A B) =
      cplx (-((2 : ℝ)⁻¹ • complexifyRe x) + (2 : ℝ)⁻¹ • A)
        (-((2 : ℝ)⁻¹ • complexifyIm x) + (2 : ℝ)⁻¹ • B) := by
  refine complexify_ext ?_ ?_ <;>
    simp only [complexifyRe_smul, complexifyIm_smul, map_add, map_neg, complexifyRe_cplx,
      complexifyIm_cplx] <;>
    norm_num

theorem holderOnWith_add' {u v : 𝔼₂ → EuclideanCliffordCoordinates (n + 1 + n + 1)}
    {S : Set 𝔼₂} {L₁ L₂ : ℝ≥0} (hu : HolderOnWith L₁ ν u S) (hv : HolderOnWith L₂ ν v S) :
    HolderOnWith (L₁ + L₂) ν (fun ζ => u ζ + v ζ) S := by
  intro x hx y hy
  simp only [ENNReal.coe_add]
  grw [edist_add_add_le, hu x hx y hy, hv x hx y hy]
  rw [add_mul]

theorem holderOnWith_sub' {u v : 𝔼₂ → EuclideanCliffordCoordinates (n + 1 + n + 1)}
    {S : Set 𝔼₂} {L₁ L₂ : ℝ≥0} (hu : HolderOnWith L₁ ν u S) (hv : HolderOnWith L₂ ν v S) :
    HolderOnWith (L₁ + L₂) ν (fun ζ => u ζ - v ζ) S := by
  have hv' : HolderOnWith L₂ ν (fun ζ => -v ζ) S := fun x hx y hy => by
    rw [edist_neg_neg]; exact hv x hx y hy
  simpa only [sub_eq_add_neg] using holderOnWith_add' hu hv'

/-- `C[g] → ½g(ξ) + ½H[g](ξ)` from `Γ⁺` for a `ν`-Hölder `ℂ_{2n}`-valued density. -/
private theorem tendstoC_cplxCauchy_domainInner (hν : 0 < ν) (hν1 : ν ≤ 1) {g : 𝔼₂ → 𝔸}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    TendstoC (cplxCauchy D g) (𝓝[domainInner D] (𝔢 ξ)) ((2 : ℂ)⁻¹ • (g ξ + cplxHilbert D g ξ)) := by
  rw [cplxHilbert, two_inv_smul_add_cplx]
  exact tendstoC_cplx
    (tendsto_hypersurfaceCauchy_domainInner_of_holderOnWith D (by omega) hν hν1 hr hξ)
    (tendsto_hypersurfaceCauchy_domainInner_of_holderOnWith D (by omega) hν hν1 hi hξ)

/-- `C[g] → −½g(ξ) + ½H[g](ξ)` from `Γ⁻` for a `ν`-Hölder `ℂ_{2n}`-valued density. -/
private theorem tendstoC_cplxCauchy_domainOuter (hν : 0 < ν) (hν1 : ν ≤ 1) {g : 𝔼₂ → 𝔸}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    TendstoC (cplxCauchy D g) (𝓝[domainOuter D] (𝔢 ξ)) ((2 : ℂ)⁻¹ • (-g ξ + cplxHilbert D g ξ)) := by
  rw [cplxHilbert, two_inv_smul_neg_add_cplx]
  exact tendstoC_cplx
    (tendsto_hypersurfaceCauchy_domainOuter_of_holderOnWith D (by omega) hν hν1 hr hξ)
    (tendsto_hypersurfaceCauchy_domainOuter_of_holderOnWith D (by omega) hν hν1 hi hξ)

/-- `C|[g] → ½g(ξ) + ½H|[g](ξ)` from `Γ⁺` for a `ν`-Hölder `ℂ_{2n}`-valued density. -/
private theorem tendstoC_cplxTwistedCauchy_domainInner (hν : 0 < ν) (hν1 : ν ≤ 1) {g : 𝔼₂ → 𝔸}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    TendstoC (cplxTwistedCauchy D g) (𝓝[domainInner D] (𝔢 ξ))
      ((2 : ℂ)⁻¹ • (g ξ + cplxTwistedHilbert D g ξ)) := by
  rw [cplxTwistedHilbert, two_inv_smul_add_cplx]
  exact tendstoC_cplx
    (tendsto_rotCauchy_domainInner_of_holderOnWith (sJSpin n) (by omega) hν hν1 hr hξ)
    (tendsto_rotCauchy_domainInner_of_holderOnWith (sJSpin n) (by omega) hν hν1 hi hξ)

/-- `C|[g] → −½g(ξ) + ½H|[g](ξ)` from `Γ⁻` for a `ν`-Hölder `ℂ_{2n}`-valued density. -/
private theorem tendstoC_cplxTwistedCauchy_domainOuter (hν : 0 < ν) (hν1 : ν ≤ 1) {g : 𝔼₂ → 𝔸}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    TendstoC (cplxTwistedCauchy D g) (𝓝[domainOuter D] (𝔢 ξ))
      ((2 : ℂ)⁻¹ • (-g ξ + cplxTwistedHilbert D g ξ)) := by
  rw [cplxTwistedHilbert, two_inv_smul_neg_add_cplx]
  exact tendstoC_cplx
    (tendsto_rotCauchy_domainOuter_of_holderOnWith (sJSpin n) (by omega) hν hν1 hr hξ)
    (tendsto_rotCauchy_domainOuter_of_holderOnWith (sJSpin n) (by omega) hν hν1 hi hξ)

/-- The hypotheses of the boundary-value theorems: the real and imaginary parts of `g₁`, `g₂`
`ν`-Hölder on `∂Γ` in coordinates. -/
structure IsHolderPair (D : SmoothDomain (n + 1 + n + 1)) (L ν : ℝ≥0) (g₁ g₂ : 𝔼₂ → 𝔸) :
    Prop where
  re₁ : HolderOnWith L ν (fun ζ => 𝔈 (reF g₁ ζ)) D.boundary
  im₁ : HolderOnWith L ν (fun ζ => 𝔈 (imF g₁ ζ)) D.boundary
  re₂ : HolderOnWith L ν (fun ζ => 𝔈 (reF g₂ ζ)) D.boundary
  im₂ : HolderOnWith L ν (fun ζ => 𝔈 (imF g₂ ζ)) D.boundary

private theorem IsHolderPair.sub {g₁ g₂ : 𝔼₂ → 𝔸} (h : IsHolderPair D L ν g₁ g₂) :
    HolderOnWith (L + L) ν (fun ζ => 𝔈 (reF (fun ζ => g₁ ζ - g₂ ζ) ζ)) D.boundary ∧
      HolderOnWith (L + L) ν (fun ζ => 𝔈 (imF (fun ζ => g₁ ζ - g₂ ζ) ζ)) D.boundary := by
  simp only [reF, imF, map_sub]
  exact ⟨holderOnWith_sub' h.re₁ h.re₂, holderOnWith_sub' h.im₁ h.im₂⟩

private theorem IsHolderPair.add {g₁ g₂ : 𝔼₂ → 𝔸} (h : IsHolderPair D L ν g₁ g₂) :
    HolderOnWith (L + L) ν (fun ζ => 𝔈 (reF (fun ζ => g₁ ζ + g₂ ζ) ζ)) D.boundary ∧
      HolderOnWith (L + L) ν (fun ζ => 𝔈 (imF (fun ζ => g₁ ζ + g₂ ζ) ζ)) D.boundary := by
  simp only [reF, imF, map_add]
  exact ⟨holderOnWith_add' h.re₁ h.re₂, holderOnWith_add' h.im₁ h.im₂⟩

private theorem IsHolderPair.continuousOn {g₁ g₂ : 𝔼₂ → 𝔸} (h : IsHolderPair D L ν g₁ g₂)
    (hν : 0 < ν) :
    ContinuousOn (fun ζ => 𝔈 (reF g₁ ζ)) D.boundary ∧
      ContinuousOn (fun ζ => 𝔈 (imF g₁ ζ)) D.boundary ∧
      ContinuousOn (fun ζ => 𝔈 (reF g₂ ζ)) D.boundary ∧
      ContinuousOn (fun ζ => 𝔈 (imF g₂ ζ)) D.boundary :=
  ⟨h.re₁.continuousOn hν, h.im₁.continuousOn hν, h.re₂.continuousOn hν, h.im₂.continuousOn hν⟩

private theorem eventually_matrixCauchy_eq {g₁ g₂ : 𝔼₂ → 𝔸} (h : IsHolderPair D L ν g₁ g₂)
    (hν : 0 < ν)
    {S : Set 𝔼} (hS : S ⊆ (domainBoundary D)ᶜ) (ξ : 𝔼₂) :
    ∀ᶠ Y in 𝓝[S] (𝔢 ξ), matrixCauchy D g₁ g₂ Y =
      ((hermConst n / 2) • (cplxCauchy D (fun ζ => g₁ ζ - g₂ ζ) Y +
          cplxTwistedCauchy D (fun ζ => g₁ ζ + g₂ ζ) Y),
        (hermConst n / 2) • (-cplxCauchy D (fun ζ => g₁ ζ - g₂ ζ) Y +
          cplxTwistedCauchy D (fun ζ => g₁ ζ + g₂ ζ) Y)) := by
  obtain ⟨c₁, c₂, c₃, c₄⟩ := h.continuousOn hν
  filter_upwards [self_mem_nhdsWithin] with Y hY
  exact matrixCauchy_eq c₁ c₂ c₃ c₄ (hS hY)

/-- **[ABBDeSS12b, Theorem 3], `Γ⁺`, for `ν`-Hölder densities**: the Hermitean Cauchy integral
`C_Γ[G₁₂]` tends to `P⁺[G₁₂]` as `Y → ξ ∈ ∂Γ` in `Γ⁺`, unrestricted approach, on the coordinates of
the real and imaginary parts of both entries. -/
theorem tendstoC_matrixCauchy_domainInner {g₁ g₂ : 𝔼₂ → 𝔸} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (h : IsHolderPair D L ν g₁ g₂) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    TendstoC (fun Y => (matrixCauchy D g₁ g₂ Y).1) (𝓝[domainInner D] (𝔢 ξ))
        (matCauchyPlus D g₁ g₂ ξ).1 ∧
      TendstoC (fun Y => (matrixCauchy D g₁ g₂ Y).2) (𝓝[domainInner D] (𝔢 ξ))
        (matCauchyPlus D g₁ g₂ ξ).2 := by
  have hA := tendstoC_cplxCauchy_domainInner hν hν1 h.sub.1 h.sub.2 hξ
  have hB := tendstoC_cplxTwistedCauchy_domainInner hν hν1 h.add.1 h.add.2 hξ
  have hev := eventually_matrixCauchy_eq h hν
    (fun Y hY => notMem_domainBoundary_of_mem_domainInner D hY) ξ
  exact ⟨((hA.add hB).const_smul _).congr' (hev.mono fun Y hY => by simp only [hY]),
    ((hA.neg.add hB).const_smul _).congr' (hev.mono fun Y hY => by simp only [hY])⟩

/-- **[ABBDeSS12b, Theorem 3], `Γ⁻`, for `ν`-Hölder densities**: `C_Γ[G₁₂] → P⁻[G₁₂]` as
`Y → ξ ∈ ∂Γ` in `Γ⁻`. -/
theorem tendstoC_matrixCauchy_domainOuter {g₁ g₂ : 𝔼₂ → 𝔸} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (h : IsHolderPair D L ν g₁ g₂) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    TendstoC (fun Y => (matrixCauchy D g₁ g₂ Y).1) (𝓝[domainOuter D] (𝔢 ξ))
        (matCauchyMinus D g₁ g₂ ξ).1 ∧
      TendstoC (fun Y => (matrixCauchy D g₁ g₂ Y).2) (𝓝[domainOuter D] (𝔢 ξ))
        (matCauchyMinus D g₁ g₂ ξ).2 := by
  have hA := tendstoC_cplxCauchy_domainOuter hν hν1 h.sub.1 h.sub.2 hξ
  have hB := tendstoC_cplxTwistedCauchy_domainOuter hν hν1 h.add.1 h.add.2 hξ
  have hev := eventually_matrixCauchy_eq h hν
    (fun Y hY => notMem_domainBoundary_of_mem_domainOuter D hY) ξ
  exact ⟨((hA.add hB).const_smul _).congr' (hev.mono fun Y hY => by simp only [hY]),
    ((hA.neg.add hB).const_smul _).congr' (hev.mono fun Y hY => by simp only [hY])⟩

end BoundaryValues

/-! ## On the unit sphere: `C^{0,ν}(S)` -/

section Sphere

variable {ν : ℝ≥0}

local notation "𝕎" => EuclideanSpace ℝ (Finset (Fin (n + 1 + n + 1)))

private theorem norm_coord_re_le_hAbs (a : 𝔸) : ‖𝔈 (complexifyRe a)‖ ≤ hAbs a := by
  have h1 : ‖(WithLp.toLp 2 (𝔈 (complexifyRe a)) : 𝕎)‖ ≤ hAbs a :=
    WithLp.norm_fst_le (x := hCoord n a)
  refine le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) h1
  simpa using PiLp.norm_apply_le (WithLp.toLp 2 (𝔈 (complexifyRe a)) : 𝕎) i

private theorem norm_coord_im_le_hAbs (a : 𝔸) : ‖𝔈 (complexifyIm a)‖ ≤ hAbs a := by
  have h1 : ‖(WithLp.toLp 2 (𝔈 (complexifyIm a)) : 𝕎)‖ ≤ hAbs a :=
    WithLp.norm_snd_le (x := hCoord n a)
  refine le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) h1
  simpa using PiLp.norm_apply_le (WithLp.toLp 2 (𝔈 (complexifyIm a)) : 𝕎) i

private theorem circRow_sub (x y : CircVal (n + 1 + n + 1)) :
    circRow (x - y) = circRow x - circRow y := by
  simp only [circRow, Prod.fst_sub, Prod.snd_sub, map_sub, Prod.mk_sub_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

private theorem norm_equiv_circRow_le (x : CircVal (n + 1 + n + 1)) :
    ‖CliffordOpAlg.equiv _ (circRow x).1‖ ≤ ‖x‖ ∧ ‖CliffordOpAlg.equiv _ (circRow x).2‖ ≤ ‖x‖ := by
  have h1 := norm_fst_le x
  have h2 := norm_snd_le x
  simp only [circRow, map_smul, map_add, map_sub, AlgEquiv.apply_symm_apply]
  constructor
  · calc ‖(1 / 2 : ℂ) • (x.1 + x.2)‖ = (1 / 2) * ‖x.1 + x.2‖ := by
          rw [norm_smul]; norm_num
      _ ≤ (1 / 2) * (‖x.1‖ + ‖x.2‖) := by gcongr; exact norm_add_le _ _
      _ ≤ ‖x‖ := by linarith
  · calc ‖(1 / 2 : ℂ) • (x.1 - x.2)‖ = (1 / 2) * ‖x.1 - x.2‖ := by
          rw [norm_smul]; norm_num
      _ ≤ (1 / 2) * (‖x.1‖ + ‖x.2‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖x‖ := by linarith

/-- The parts of the first row of a circulant matrix are bounded by its norm, in coordinates. -/
private theorem exists_norm_coord_circRow_le : ∃ K : ℝ≥0, ∀ x : CircVal (n + 1 + n + 1),
    ‖𝔈 (complexifyRe (circRow x).1)‖ ≤ K * ‖x‖ ∧ ‖𝔈 (complexifyIm (circRow x).1)‖ ≤ K * ‖x‖ ∧
      ‖𝔈 (complexifyRe (circRow x).2)‖ ≤ K * ‖x‖ ∧ ‖𝔈 (complexifyIm (circRow x).2)‖ ≤ K * ‖x‖ := by
  obtain ⟨C, hC⟩ := exists_hAbs_le_norm (n := n)
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := norm_equiv_circRow_le x
  have k : ∀ a : 𝔸, ‖CliffordOpAlg.equiv _ a‖ ≤ ‖x‖ → hAbs a ≤ max C 0 * ‖x‖ := fun a ha =>
    (hC a).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ha (le_max_right _ _)))
  exact ⟨(norm_coord_re_le_hAbs _).trans (k _ h1), (norm_coord_im_le_hAbs _).trans (k _ h1),
    (norm_coord_re_le_hAbs _).trans (k _ h2), (norm_coord_im_le_hAbs _).trans (k _ h2)⟩

private theorem holderWith_comp_of_norm_le {X : Type*} [MetricSpace X] {C K : ℝ≥0}
    {F : X → CircVal (n + 1 + n + 1)} (hF : HolderWith C ν F)
    {Φ : CircVal (n + 1 + n + 1) → EuclideanCliffordCoordinates (n + 1 + n + 1)}
    (hΦ : ∀ x y, Φ x - Φ y = Φ (x - y)) (hK : ∀ x, ‖Φ x‖ ≤ K * ‖x‖) :
    HolderWith (K * C) ν fun U => Φ (F U) := by
  rw [holderWith_iff_dist_le] at hF ⊢
  intro U V
  rw [dist_eq_norm, hΦ, NNReal.coe_mul, mul_assoc]
  exact (hK _).trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hF U V) K.2)

private theorem holderOnWith_reF_sphereExtend {L : ℝ≥0} {φ : Metric.sphere (0 : 𝔼₂) 1 → 𝔸}
    (h : HolderWith L ν fun U => 𝔈 (complexifyRe (φ U))) :
    HolderOnWith L ν (fun ζ => 𝔈 (reF (sphereExtend φ) ζ))
      (unitBallDomain (n + 1 + n + 1)).boundary :=
  holderOnWith_sphereExtend (g := fun a => 𝔈 (complexifyRe a)) h

private theorem holderOnWith_imF_sphereExtend {L : ℝ≥0} {φ : Metric.sphere (0 : 𝔼₂) 1 → 𝔸}
    (h : HolderWith L ν fun U => 𝔈 (complexifyIm (φ U))) :
    HolderOnWith L ν (fun ζ => 𝔈 (imF (sphereExtend φ) ζ))
      (unitBallDomain (n + 1 + n + 1)).boundary :=
  holderOnWith_sphereExtend (g := fun a => 𝔈 (complexifyIm a)) h

/-- The first row of `G₁₂ ∈ C^{0,ν}(S)` as densities on `ℝ^{2n}`, extended by `0` off `S`. -/
def sphereRow (f : SphereHolder n ν) : (𝔼₂ → 𝔸) × (𝔼₂ → 𝔸) :=
  (sphereExtend fun U => (SphereHolder.row f U).1, sphereExtend fun U => (SphereHolder.row f U).2)

/-- **The first row of `G₁₂ ∈ C^{0,ν}(S)` has `ν`-Hölder parts on `∂B`.** -/
theorem exists_isHolderPair_sphereRow (f : SphereHolder n ν) :
    ∃ L, IsHolderPair (unitBallDomain (n + 1 + n + 1)) L ν (sphereRow f).1 (sphereRow f).2 := by
  obtain ⟨K, hK⟩ := exists_norm_coord_circRow_le (n := n)
  obtain ⟨C, hC⟩ := f.memHolder
  have hF : HolderWith C ν fun U => (f U : CircVal (n + 1 + n + 1)) := hC
  have row : ∀ U, SphereHolder.row f U = circRow (f U) := fun _ => rfl
  have e₁ := holderWith_comp_of_norm_le hF (Φ := fun x => 𝔈 (complexifyRe (circRow x).1))
    (fun x y => by simp only [circRow_sub, Prod.fst_sub, map_sub]) fun x => (hK x).1
  have e₂ := holderWith_comp_of_norm_le hF (Φ := fun x => 𝔈 (complexifyIm (circRow x).1))
    (fun x y => by simp only [circRow_sub, Prod.fst_sub, map_sub]) fun x => (hK x).2.1
  have e₃ := holderWith_comp_of_norm_le hF (Φ := fun x => 𝔈 (complexifyRe (circRow x).2))
    (fun x y => by simp only [circRow_sub, Prod.snd_sub, map_sub]) fun x => (hK x).2.2.1
  have e₄ := holderWith_comp_of_norm_le hF (Φ := fun x => 𝔈 (complexifyIm (circRow x).2))
    (fun x y => by simp only [circRow_sub, Prod.snd_sub, map_sub]) fun x => (hK x).2.2.2
  simp only [← row] at e₁ e₂ e₃ e₄
  refine ⟨K * C, ?_, ?_, ?_, ?_⟩ <;> simp only [sphereRow]
  exacts [holderOnWith_reF_sphereExtend e₁, holderOnWith_imF_sphereExtend e₂,
    holderOnWith_reF_sphereExtend e₃, holderOnWith_imF_sphereExtend e₄]

/-- **The first row of `G₁₂ ∈ C^{0,ν}(S)` quantitatively**: its parts are `ν`-Hölder on `∂B` with
constant `K‖G₁₂‖` and bounded there by `K‖G₁₂‖`, `K` depending only on `n`. -/
theorem exists_isHolderPair_sphereRow_le : ∃ K : ℝ≥0, ∀ f : SphereHolder n ν,
    IsHolderPair (unitBallDomain (n + 1 + n + 1)) (K * ‖f‖₊) ν (sphereRow f).1 (sphereRow f).2 ∧
    ∀ ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary,
      ‖𝔈 (reF (sphereRow f).1 ζ)‖ ≤ K * ‖f‖ ∧ ‖𝔈 (imF (sphereRow f).1 ζ)‖ ≤ K * ‖f‖ ∧
      ‖𝔈 (reF (sphereRow f).2 ζ)‖ ≤ K * ‖f‖ ∧ ‖𝔈 (imF (sphereRow f).2 ζ)‖ ≤ K * ‖f‖ := by
  obtain ⟨K, hK⟩ := exists_norm_coord_circRow_le (n := n)
  refine ⟨K, fun f => ⟨?_, fun ζ hζ => ?_⟩⟩
  · have hF : HolderWith ‖f‖₊ ν fun U => (f U : CircVal (n + 1 + n + 1)) :=
      holderWith_iff_dist_le.2 fun x y => by
        rw [coe_nnNorm]; exact f.dist_apply_le x y
    have row : ∀ U, SphereHolder.row f U = circRow (f U) := fun _ => rfl
    have e₁ := holderWith_comp_of_norm_le hF (Φ := fun x => 𝔈 (complexifyRe (circRow x).1))
      (fun x y => by simp only [circRow_sub, Prod.fst_sub, map_sub]) fun x => (hK x).1
    have e₂ := holderWith_comp_of_norm_le hF (Φ := fun x => 𝔈 (complexifyIm (circRow x).1))
      (fun x y => by simp only [circRow_sub, Prod.fst_sub, map_sub]) fun x => (hK x).2.1
    have e₃ := holderWith_comp_of_norm_le hF (Φ := fun x => 𝔈 (complexifyRe (circRow x).2))
      (fun x y => by simp only [circRow_sub, Prod.snd_sub, map_sub]) fun x => (hK x).2.2.1
    have e₄ := holderWith_comp_of_norm_le hF (Φ := fun x => 𝔈 (complexifyIm (circRow x).2))
      (fun x y => by simp only [circRow_sub, Prod.snd_sub, map_sub]) fun x => (hK x).2.2.2
    simp only [← row] at e₁ e₂ e₃ e₄
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sphereRow]
    exacts [holderOnWith_reF_sphereExtend e₁, holderOnWith_imF_sphereExtend e₂,
      holderOnWith_reF_sphereExtend e₃, holderOnWith_imF_sphereExtend e₄]
  · rw [boundary_unitBallDomain] at hζ
    have hf := f.norm_apply_le ⟨ζ, hζ⟩
    have k := hK (f ⟨ζ, hζ⟩)
    have hK0 : (0 : ℝ) ≤ K := K.2
    have b : ∀ a : ℝ, a ≤ K * ‖f ⟨ζ, hζ⟩‖ → a ≤ K * ‖f‖ := fun a ha =>
      ha.trans (mul_le_mul_of_nonneg_left hf hK0)
    simp only [sphereRow, reF, imF, sphereExtend_of_mem _ hζ]
    exact ⟨b _ k.1, b _ k.2.1, b _ k.2.2.1, b _ k.2.2.2⟩

/-- **[ABBDeSS12b, Theorem 3] on the unit sphere for `G₁₂ ∈ C^{0,ν}(S)`**, `0 < ν ≤ 1`: the
Hermitean Cauchy integral tends to `P^±[G₁₂]` from inside and outside the ball, and
`P⁺ − P⁻ = cG₁₂` on `S`. -/
theorem tendstoC_matrixCauchy_sphereHolder (hν : 0 < ν) (hν1 : ν ≤ 1) (f : SphereHolder n ν)
    (U : Metric.sphere (0 : 𝔼₂) 1) :
    (TendstoC (fun Y => (matrixCauchy (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 Y).1)
        (𝓝[domainInner (unitBallDomain _)] (𝔢 U))
        (matCauchyPlus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U).1 ∧
      TendstoC (fun Y => (matrixCauchy (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 Y).2)
        (𝓝[domainInner (unitBallDomain _)] (𝔢 U))
        (matCauchyPlus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U).2) ∧
    (TendstoC (fun Y => (matrixCauchy (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 Y).1)
        (𝓝[domainOuter (unitBallDomain _)] (𝔢 U))
        (matCauchyMinus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U).1 ∧
      TendstoC (fun Y => (matrixCauchy (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 Y).2)
        (𝓝[domainOuter (unitBallDomain _)] (𝔢 U))
        (matCauchyMinus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U).2) ∧
    matCauchyPlus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U -
        matCauchyMinus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U =
      (hermConst n • (SphereHolder.row f U).1, hermConst n • (SphereHolder.row f U).2) := by
  obtain ⟨L, hL⟩ := exists_isHolderPair_sphereRow f
  have hU : (U : 𝔼₂) ∈ (unitBallDomain (n + 1 + n + 1)).boundary := by
    rw [boundary_unitBallDomain]; exact U.2
  refine ⟨tendstoC_matrixCauchy_domainInner hν hν1 hL hU,
    tendstoC_matrixCauchy_domainOuter hν hν1 hL hU, ?_⟩
  rw [matCauchyPlus_sub_matCauchyMinus]
  simp only [sphereRow, sphereExtend_coe]

end Sphere

end CliffordAnalysis
