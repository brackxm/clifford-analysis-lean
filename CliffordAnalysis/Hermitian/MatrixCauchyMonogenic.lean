/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.MatrixCauchy
public import CliffordAnalysis.AnalyticFunctional.SphericalTransformDirac
public import CliffordAnalysis.FunctionTheory.MetricAngularDirac
public import CliffordAnalysis.Hermitian.SurfaceForms

/-!
# H-monogenicity of the Hermitean Cauchy kernel and of the Hermitean Cauchy integral

[BDKDeS08, §4, pp. 8–11]. On `ℝ^{2n}` (dimension `n + 1 + n + 1`):

* `hermKernel_eq`, `hermKernelDagger_eq` — the closed forms `𝓔 = 2Z/(a_{2n}|Z|^{2n})`,
  `𝓔† = 2Z†/(a_{2n}|Z|^{2n})`, with `Z = ½(X + iX|)`, `Z† = −½(X − iX|)` (`hermZ`, `hermZDagger`)
  and `|Z| = |X|`;
* `isHMonogenicAt_hermKernel` — `𝓔 = [[𝓔, 𝓔†], [𝓔†, 𝓔]]` is H-monogenic off the origin;
* `isHMonogenicAt_matrixCauchyL2` — the Hermitean Cauchy integral `C[G₁₂]` is H-monogenic in
  `Γ^±`, by (4.4);
* `hypersurfaceCauchy_eq_rotCauchy_of_hilbert_eq` — if `H[u] = H|[u]` on `∂Γ` (`u` Lipschitz), then
  `C[u] = C|[u]` in `Γ^±`: their difference is harmonic, tends to `0` at the boundary by the
  Plemelj–Sokhotzki formulae and at infinity, so vanishes by the maximum principle
  (`ClassicalAnalysis.eq_zero_of_tendsto_frontier`); hence `C[u]` is h-monogenic there;
* `isHMonogenicAt_star_iff_of_scalar` — for complex-valued `g`, `[[g, g†], [g†, g]]` is
  H-monogenic iff `g` is h-monogenic; for `ℂ_{2n}`-valued `g` neither implies the other:
  `g = x₁ − y₁e₁e_{n+1}` is h-monogenic with `[[g, g†], [g†, g]]` nowhere H-monogenic
  (`daggerExampleH_hMonogenic`, `not_isHMonogenicAt_daggerExampleH`), and for `n ≥ 2`
  `g = i(x₁e_{n+1} − x₂e_{n+2}) = g†` gives an H-monogenic matrix with `∂_X g ≠ 0`
  (`isHMonogenicAt_daggerExampleHH`);
* `hermSurface_eq_evalNormal`, `hermSurfaceDagger_eq_evalNormal` — the surface elements `dσ_Z`,
  `dσ_{Z†}` of the Cauchy integral are the forms `Σⱼ 𝔣ⱼ† dẑⱼ`, `Σⱼ 𝔣ⱼ dẑⱼᶜ`
  (`Hermitian/SurfaceForms.lean`) read on `∂Γ` at the outward normal.

The twisted Dirac operator is `∂_{X|} = Σⱼ 𝒥[eⱼ] ∂ⱼ` (`rotDirac_sJSpin_eq_sum`), and
`∂_X(y_k a + y_l b) = e_k a + e_l b` (`smoothDirac_twoTerm`, `rotDirac_twoTerm`).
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
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1))

/-! ## The closed forms of `𝓔` and `𝓔†` -/

/-- **The Hermitean vector variable** `Z = ½(1 + iJ)[X] = ½(X + iX|)`. -/
def hermZ (x : 𝔼) : 𝔸 :=
  (1 / 2 : ℂ) • ((1 : ℂ) ⊗ₜ ι x + Complex.I • ((1 : ℂ) ⊗ₜ cliffordJ (n + 1) (ι x)))

/-- **`Z† = −½(1 − iJ)[X] = −½(X − iX|)`**. -/
def hermZDagger (x : 𝔼) : 𝔸 :=
  (-(1 / 2) : ℂ) • ((1 : ℂ) ⊗ₜ ι x - Complex.I • ((1 : ℂ) ⊗ₜ cliffordJ (n + 1) (ι x)))

/-- The scalar `−1/(a_{2n}|X|^{2n})` of `E(X) = −X/(a_{2n}|X|^{2n})`. -/
private theorem fundamentalSolution_eq_smul_ι' (x : 𝔼) :
    fundamentalSolution (n + 1 + n + 1) x =
      (-((sphereMeasure (n + 1 + n + 1)).real univ)⁻¹ * (euclideanNorm x ^ (n + 1 + n + 1))⁻¹) •
        ι x :=
  fundamentalSolution_eq_smul_ι (n := n + 1 + n) x

/-- **[BDKDeS08, §4, p. 8]**: `𝓔(X) = 2Z/(a_{2n}|Z|^{2n})`, with `|Z| = |X|`. -/
theorem hermKernel_eq (x : 𝔼) :
    hermKernel x = ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ *
      euclideanNorm x ^ (n + 1 + n + 1)) : ℝ) : ℂ) • hermZ x := by
  rw [hermKernel, rotFundamentalSolution, spinAd_sJSpin, fundamentalSolution_eq_smul_ι', map_smul,
    hermZ, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  set r := -((sphereMeasure (n + 1 + n + 1)).real univ)⁻¹ * (euclideanNorm x ^ (n + 1 + n + 1))⁻¹
  rw [show ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ *
      euclideanNorm x ^ (n + 1 + n + 1)) : ℝ) : ℂ) = ((-2 * r : ℝ) : ℂ) by
    simp only [r]; push_cast; ring]
  module

/-- **[BDKDeS08, §4, p. 8]**: `𝓔†(X) = 2Z†/(a_{2n}|Z|^{2n})`. -/
theorem hermKernelDagger_eq (x : 𝔼) :
    hermKernelDagger x = ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ *
      euclideanNorm x ^ (n + 1 + n + 1)) : ℝ) : ℂ) • hermZDagger x := by
  rw [hermKernelDagger, rotFundamentalSolution, spinAd_sJSpin, fundamentalSolution_eq_smul_ι',
    map_smul, hermZDagger, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  set r := -((sphereMeasure (n + 1 + n + 1)).real univ)⁻¹ * (euclideanNorm x ^ (n + 1 + n + 1))⁻¹
  rw [show ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ *
      euclideanNorm x ^ (n + 1 + n + 1)) : ℝ) : ℂ) = ((-2 * r : ℝ) : ℂ) by
    simp only [r]; push_cast; ring]
  module

/-! ## `∂_{X|}` as a sum, and `ℂ`-linearity of `∂_X`, `∂_{X|}` -/

/-- **`∂_{X|} = Σⱼ 𝒥[eⱼ] ∂ⱼ`** [BDKDeS08, §2, p. 5] on a function differentiable at `x`: the
rotation by `s_J` of `∂_X` moves `s_J` onto the generators. -/
theorem rotDirac_sJSpin_eq_sum {f : 𝔼 → ℛ} {x : 𝔼}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    rotDirac (sJSpin n) f x =
      ∑ i, cliffordJ (n + 1) (ι (standardBasisVector i)) * smoothPartial i f x := by
  rw [rotDirac, smoothDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_linearMap_apply i (spinAd (star (sJSpin n))) hf, smul_eq_mul, spinAd_mul,
    spinAd_spinAd_star, spinAd_sJSpin]

/-- `∂_X` of `−f`. -/
theorem smoothDirac_neg_apply' (f : 𝔼 → ℛ) (x : 𝔼) :
    smoothDirac (fun y => -f y) x = -smoothDirac f x := by
  rw [smoothDirac_fun_neg]; rfl

/-- `∂_{X|}` of `−f`. -/
private theorem rotDirac_neg_apply (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1))) (f : 𝔼 → ℛ)
    (x : 𝔼) : rotDirac s (fun y => -f y) x = -rotDirac s f x := by
  simp only [rotDirac, map_neg, smoothDirac_neg_apply']

/-- `∂_{X|}` of a function rotated by `s`: `s ∂[f] s̄`. -/
private theorem rotDirac_spinAd (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1))) (f : 𝔼 → ℛ)
    (x : 𝔼) : rotDirac s (fun y => spinAd s (f y)) x = spinAd s (smoothDirac f x) := by
  simp only [rotDirac, spinAd_star_spinAd]

/-! ## `𝓔` is H-monogenic off the origin -/

/-- **A sufficient condition for H-monogenicity**: `∂_X g₁ = ∂_X g₂` and `∂_{X|} g₁ = −∂_{X|} g₂`
make `[[g₁, g₂], [g₂, g₁]]` H-monogenic. -/
private theorem isHMonogenicAt_of_cDirac_eq {g₁ g₂ : 𝔼 → 𝔸} {x : 𝔼} (h₁ : cDirac g₁ x = cDirac g₂ x)
    (h₂ : cDiracJ g₁ x = -cDiracJ g₂ x) : IsHMonogenicAt g₁ g₂ x := by
  refine ⟨?_, ?_⟩ <;> simp only [hDiracZ, hDiracZDagger, h₁, h₂] <;> module

private theorem hermKernel_eq_cplx (x : 𝔼) :
    hermKernel x = cplx (-fundamentalSolution _ x) (-rotFundamentalSolution (sJSpin n) x) := by
  rw [hermKernel, cplx, TensorProduct.tmul_neg, TensorProduct.tmul_neg, smul_neg, neg_add]

private theorem hermKernelDagger_eq_cplx (x : 𝔼) :
    hermKernelDagger x = cplx (fundamentalSolution _ x) (-rotFundamentalSolution (sJSpin n) x) := by
  rw [hermKernelDagger, cplx, TensorProduct.tmul_neg, smul_neg, sub_eq_add_neg]

/-- **[BDKDeS08, §4, p. 9]**: `𝓔 = [[𝓔, 𝓔†], [𝓔†, 𝓔]]` is H-monogenic in `ℝ^{2n} ∖ {0}`. -/
theorem isHMonogenicAt_hermKernel {x : 𝔼} (hx : x ≠ 0) :
    IsHMonogenicAt hermKernel hermKernelDagger x := by
  have hE : smoothDirac (fundamentalSolution (n + 1 + n + 1)) x = 0 :=
    (smoothMonogenicOnNhd_fundamentalSolution x hx).2
  have hre1 : reF (hermKernel (n := n)) = fun y => -fundamentalSolution _ y :=
    funext fun y => by rw [reF, hermKernel_eq_cplx, complexifyRe_cplx]
  have him1 : imF (hermKernel (n := n)) = fun y => -rotFundamentalSolution (sJSpin n) y :=
    funext fun y => by rw [imF, hermKernel_eq_cplx, complexifyIm_cplx]
  have hre2 : reF (hermKernelDagger (n := n)) = fundamentalSolution _ :=
    funext fun y => by rw [reF, hermKernelDagger_eq_cplx, complexifyRe_cplx]
  have him2 : imF (hermKernelDagger (n := n)) = fun y => -rotFundamentalSolution (sJSpin n) y :=
    funext fun y => by rw [imF, hermKernelDagger_eq_cplx, complexifyIm_cplx]
  refine isHMonogenicAt_of_cDirac_eq ?_ ?_
  · rw [cDirac, cDirac, hre1, him1, hre2, him2, smoothDirac_neg_apply', hE, neg_zero]
  · rw [cDiracJ, cDiracJ, hre1, him1, hre2, him2, rotDirac_neg_apply, rotDirac_neg_apply,
      show rotFundamentalSolution (sJSpin n) = fun y => spinAd (sJSpin n) (fundamentalSolution _ y)
        from rfl, rotDirac_spinAd, hE, map_zero, neg_zero, neg_cplx, neg_zero]

/-! ## `C[G₁₂]` is H-monogenic in `Γ^±` -/

/-- `∂_X(a V₁ + b V₂) = 0` for `∂_X`-monogenic `V₁`, `V₂` differentiable at `x`. -/
private theorem smoothDirac_comb_eq_zero {V₁ V₂ : 𝔼 → ℛ} {x : 𝔼}
    (h₁ : DifferentiableAt ℝ (cliffordCoordinates V₁) x)
    (h₂ : DifferentiableAt ℝ (cliffordCoordinates V₂) x) (e₁ : smoothDirac V₁ x = 0)
    (e₂ : smoothDirac V₂ x = 0) (a b : ℝ) : smoothDirac (fun y => a • V₁ y + b • V₂ y) x = 0 := by
  have d₁ : DifferentiableAt ℝ (cliffordCoordinates fun y => a • V₁ y) x := by
    rw [show (cliffordCoordinates fun y => a • V₁ y) = fun y => a • cliffordCoordinates V₁ y from
      funext fun y => by simp [cliffordCoordinates_apply]]
    exact h₁.const_smul a
  have d₂ : DifferentiableAt ℝ (cliffordCoordinates fun y => b • V₂ y) x := by
    rw [show (cliffordCoordinates fun y => b • V₂ y) = fun y => b • cliffordCoordinates V₂ y from
      funext fun y => by simp [cliffordCoordinates_apply]]
    exact h₂.const_smul b
  rw [smoothDirac_add_apply d₁ d₂, smoothDirac_const_smul_apply h₁, smoothDirac_const_smul_apply h₂,
    e₁, e₂, smul_zero, smul_zero, add_zero]

/-- The parts of `c (U₁ + i U₂)`. -/
private theorem reF_smul_cplx (c : ℂ) (U₁ U₂ : 𝔼 → ℛ) :
    reF (fun y => c • cplx (U₁ y) (U₂ y)) = fun y => c.re • U₁ y + (-c.im) • U₂ y :=
  funext fun y => by rw [reF, complexifyRe_smul, complexifyRe_cplx, complexifyIm_cplx, neg_smul,
    sub_eq_add_neg]

private theorem imF_smul_cplx (c : ℂ) (U₁ U₂ : 𝔼 → ℛ) :
    imF (fun y => c • cplx (U₁ y) (U₂ y)) = fun y => c.im • U₁ y + c.re • U₂ y :=
  funext fun y => by
    rw [imF, complexifyIm_smul, complexifyIm_cplx, complexifyRe_cplx]; exact add_comm _ _

/-- **`∂_X F = 0`** for `F = c (U₁ + i U₂)` near `x` with `U₁`, `U₂` `∂_X`-monogenic at `x`. -/
private theorem cDirac_eq_zero_of_eventuallyEq {F : 𝔼 → 𝔸} {U₁ U₂ : 𝔼 → ℛ} {x : 𝔼} {c : ℂ}
    (hF : F =ᶠ[𝓝 x] fun y => c • cplx (U₁ y) (U₂ y))
    (h₁ : DifferentiableAt ℝ (cliffordCoordinates U₁) x)
    (h₂ : DifferentiableAt ℝ (cliffordCoordinates U₂) x) (e₁ : smoothDirac U₁ x = 0)
    (e₂ : smoothDirac U₂ x = 0) : cDirac F x = 0 := by
  have hre : reF F =ᶠ[𝓝 x] fun y => c.re • U₁ y + (-c.im) • U₂ y := by
    rw [← reF_smul_cplx]; exact hF.mono fun y hy => by simp only [reF, hy]
  have him : imF F =ᶠ[𝓝 x] fun y => c.im • U₁ y + c.re • U₂ y := by
    rw [← imF_smul_cplx]; exact hF.mono fun y hy => by simp only [imF, hy]
  rw [cDirac, smoothDirac_congr_of_eventuallyEq hre, smoothDirac_congr_of_eventuallyEq him,
    smoothDirac_comb_eq_zero h₁ h₂ e₁ e₂, smoothDirac_comb_eq_zero h₁ h₂ e₁ e₂, cplx_eq_zero_iff]
  exact ⟨rfl, rfl⟩

/-- **`∂_{X|} F = 0`** for `F = c (U₁ + i U₂)` near `x` with `s̄_J Uᵢ s_J` `∂_X`-monogenic at `x`. -/
private theorem cDiracJ_eq_zero_of_eventuallyEq {F : 𝔼 → 𝔸} {U₁ U₂ : 𝔼 → ℛ} {x : 𝔼} {c : ℂ}
    (hF : F =ᶠ[𝓝 x] fun y => c • cplx (U₁ y) (U₂ y))
    (h₁ : DifferentiableAt ℝ (cliffordCoordinates fun y => spinAd (star (sJSpin n)) (U₁ y)) x)
    (h₂ : DifferentiableAt ℝ (cliffordCoordinates fun y => spinAd (star (sJSpin n)) (U₂ y)) x)
    (e₁ : smoothDirac (fun y => spinAd (star (sJSpin n)) (U₁ y)) x = 0)
    (e₂ : smoothDirac (fun y => spinAd (star (sJSpin n)) (U₂ y)) x = 0) : cDiracJ F x = 0 := by
  have hre : (fun y => spinAd (star (sJSpin n)) (reF F y)) =ᶠ[𝓝 x] fun y =>
      c.re • spinAd (star (sJSpin n)) (U₁ y) + (-c.im) • spinAd (star (sJSpin n)) (U₂ y) := by
    refine hF.mono fun y hy => ?_
    simp only [reF, hy]
    rw [complexifyRe_smul, complexifyRe_cplx, complexifyIm_cplx, map_sub, map_smul, map_smul,
      neg_smul, sub_eq_add_neg]
  have him : (fun y => spinAd (star (sJSpin n)) (imF F y)) =ᶠ[𝓝 x] fun y =>
      c.im • spinAd (star (sJSpin n)) (U₁ y) + c.re • spinAd (star (sJSpin n)) (U₂ y) := by
    refine hF.mono fun y hy => ?_
    simp only [imF, hy]
    rw [complexifyIm_smul, complexifyIm_cplx, complexifyRe_cplx, map_add, map_smul, map_smul]
    exact add_comm _ _
  rw [cDiracJ, rotDirac, rotDirac, smoothDirac_congr_of_eventuallyEq hre,
    smoothDirac_congr_of_eventuallyEq him, smoothDirac_comb_eq_zero h₁ h₂ e₁ e₂,
    smoothDirac_comb_eq_zero h₁ h₂ e₁ e₂, map_zero, cplx_eq_zero_iff]
  exact ⟨rfl, rfl⟩

/-- The parts of `F = c (U₁ + i U₂)` near `x` are differentiable at `x` with `U₁`, `U₂`. -/
private theorem partsDifferentiableAt_of_eventuallyEq {F : 𝔼 → 𝔸} {U₁ U₂ : 𝔼 → ℛ} {x : 𝔼} {c : ℂ}
    (hF : F =ᶠ[𝓝 x] fun y => c • cplx (U₁ y) (U₂ y))
    (h₁ : DifferentiableAt ℝ (cliffordCoordinates U₁) x)
    (h₂ : DifferentiableAt ℝ (cliffordCoordinates U₂) x) : PartsDifferentiableAt F x := by
  have hc : ∀ (a b : ℝ), DifferentiableAt ℝ (cliffordCoordinates fun y => a • U₁ y + b • U₂ y) x :=
    fun a b => by
      rw [show (cliffordCoordinates fun y => a • U₁ y + b • U₂ y) =
        fun y => a • cliffordCoordinates U₁ y + b • cliffordCoordinates U₂ y from
          funext fun y => by simp [cliffordCoordinates_apply]]
      exact (h₁.const_smul a).add (h₂.const_smul b)
  refine ⟨(hc c.re (-c.im)).congr_of_eventuallyEq ?_, (hc c.im c.re).congr_of_eventuallyEq ?_⟩
  · refine hF.mono fun y hy => ?_
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply]
    exact congrArg _ (by rw [reF, hy]; exact congrFun (reF_smul_cplx c U₁ U₂) y)
  · refine hF.mono fun y hy => ?_
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply]
    exact congrArg _ (by rw [imF, hy]; exact congrFun (imF_smul_cplx c U₁ U₂) y)

variable {D : SmoothDomain (n + 1 + n + 1)}

/-- `C[f]` is differentiable and `∂_X`-monogenic off `∂Γ`. -/
private theorem hypersurfaceCauchyL2_monogenicAt (f : HypersurfaceL2 D) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    DifferentiableAt ℝ (cliffordCoordinates (hypersurfaceCauchyL2 D f)) Y ∧
      smoothDirac (hypersurfaceCauchyL2 D f) Y = 0 :=
  let h := smoothMonogenicOnNhd_hypersurfaceCauchyL2 D two_le_dim f Y hY
  ⟨h.1.differentiableAt (by simp), h.2⟩

/-- `s̄_J C|[f] s_J = C[s̄_J f s_J]`. -/
private theorem spinAd_star_rotCauchyL2 (f : HypersurfaceL2 D) :
    (fun y => spinAd (star (sJSpin n)) (rotCauchyL2 D (sJSpin n) f y)) =
      hypersurfaceCauchyL2 D (spinAdL2 D (star (sJSpin n)) f) :=
  funext fun y => by rw [rotCauchyL2_eq, spinAd_star_spinAd]

/-- `C|[f]` is differentiable off `∂Γ`. -/
private theorem differentiableAt_rotCauchyL2 (f : HypersurfaceL2 D) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    DifferentiableAt ℝ (cliffordCoordinates (rotCauchyL2 D (sJSpin n) f)) Y := by
  have h := (hypersurfaceCauchyL2_monogenicAt (spinAdL2 D (star (sJSpin n)) f) hY).1
  rw [← spinAd_star_rotCauchyL2, cliffordCoordinates_spinAd] at h
  have := (spinAdCoord (sJSpin n)).differentiableAt.comp Y h
  rw [show (cliffordCoordinates (rotCauchyL2 D (sJSpin n) f)) =
    (spinAdCoord (sJSpin n)) ∘ fun y => spinAdCoord (star (sJSpin n))
      (cliffordCoordinates (rotCauchyL2 D (sJSpin n) f) y) from funext fun y => by
        simp only [Function.comp_apply, cliffordCoordinates_apply, spinAdCoord_apply,
          spinAd_spinAd_star]]
  exact this

/-- **[BDKDeS08, §4, p. 11]**: the Hermitean Cauchy integral `C[G₁₂]` is H-monogenic in `Γ^±`,
`D_{(V,V†)} C[G₁₂] = O`: by (4.4), `C[G₁₂]₁ − C[G₁₂]₂ = (−1)^{n(n+1)/2}(2i)ⁿ C[g₁ − g₂]` and
`C[G₁₂]₁ + C[G₁₂]₂ = (−1)^{n(n+1)/2}(2i)ⁿ C|[g₁ + g₂]` near `Y`. -/
theorem isHMonogenicAt_matrixCauchyL2 (G : HermMatL2 D) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    IsHMonogenicAt (fun Y => (matrixCauchyL2 D G Y).1) (fun Y => (matrixCauchyL2 D G Y).2) Y := by
  set a := (pairOf G).1 - (pairOf G).2
  set b := (pairOf G).1 + (pairOf G).2
  set c := hermConst n / 2
  set A₁ := hypersurfaceCauchyL2 D (pairOf a).1
  set A₂ := hypersurfaceCauchyL2 D (pairOf a).2
  set B₁ := rotCauchyL2 D (sJSpin n) (pairOf b).1
  set B₂ := rotCauchyL2 D (sJSpin n) (pairOf b).2
  have hev : ∀ᶠ y in 𝓝 Y, y ∉ domainBoundary D :=
    (isClosed_domainBoundary D).isOpen_compl.mem_nhds hY
  have hA₁ := hypersurfaceCauchyL2_monogenicAt (pairOf a).1 hY
  have hA₂ := hypersurfaceCauchyL2_monogenicAt (pairOf a).2 hY
  have hB₁ := differentiableAt_rotCauchyL2 (pairOf b).1 hY
  have hB₂ := differentiableAt_rotCauchyL2 (pairOf b).2 hY
  have e₁ : (fun Y => (matrixCauchyL2 D G Y).1) =ᶠ[𝓝 Y]
      fun y => c • cplx (A₁ y + B₁ y) (A₂ y + B₂ y) := hev.mono fun y hy => by
    show (matrixCauchyL2 D G y).1 = _
    rw [matrixCauchyL2_eq G hy, cCauchyL2, cTwistedCauchyL2, cplx_add_cplx]
  have e₂ : (fun Y => (matrixCauchyL2 D G Y).2) =ᶠ[𝓝 Y]
      fun y => c • cplx (-A₁ y + B₁ y) (-A₂ y + B₂ y) := hev.mono fun y hy => by
    show (matrixCauchyL2 D G y).2 = _
    rw [matrixCauchyL2_eq G hy]
    simp only [cCauchyL2, cTwistedCauchyL2, neg_cplx, cplx_add_cplx]
    rfl
  have dadd : ∀ {U V : 𝔼 → ℛ}, DifferentiableAt ℝ (cliffordCoordinates U) Y →
      DifferentiableAt ℝ (cliffordCoordinates V) Y →
      DifferentiableAt ℝ (cliffordCoordinates fun y => U y + V y) Y := fun {U V} hU hV => by
    rw [cliffordCoordinates_add]; exact hU.add hV
  have dnadd : ∀ {U V : 𝔼 → ℛ}, DifferentiableAt ℝ (cliffordCoordinates U) Y →
      DifferentiableAt ℝ (cliffordCoordinates V) Y →
      DifferentiableAt ℝ (cliffordCoordinates fun y => -U y + V y) Y := fun {U V} hU hV => by
    rw [cliffordCoordinates_add (fun y => -U y), cliffordCoordinates_neg]; exact hU.neg.add hV
  have p₁ : PartsDifferentiableAt (fun Y => (matrixCauchyL2 D G Y).1) Y :=
    partsDifferentiableAt_of_eventuallyEq e₁ (dadd hA₁.1 hB₁) (dadd hA₂.1 hB₂)
  have p₂ : PartsDifferentiableAt (fun Y => (matrixCauchyL2 D G Y).2) Y :=
    partsDifferentiableAt_of_eventuallyEq e₂ (dnadd hA₁.1 hB₁) (dnadd hA₂.1 hB₂)
  refine (isHMonogenicAt_iff p₁ p₂).2 ⟨?_, ?_⟩
  · refine cDirac_eq_zero_of_eventuallyEq (c := hermConst n) (U₁ := A₁) (U₂ := A₂)
      ((e₁.sub e₂).mono fun y hy => ?_) hA₁.1 hA₂.1 hA₁.2 hA₂.2
    simp only [Pi.sub_apply] at hy ⊢
    rw [hy, ← smul_sub, cplx_sub_cplx, show A₁ y + B₁ y - (-A₁ y + B₁ y) = A₁ y + A₁ y by abel,
      show A₂ y + B₂ y - (-A₂ y + B₂ y) = A₂ y + A₂ y by abel, ← cplx_add_cplx, ← two_smul ℂ,
      smul_smul]
    congr 1; simp only [c]; ring
  · have h₁ := (hypersurfaceCauchyL2_monogenicAt (spinAdL2 D (star (sJSpin n)) (pairOf b).1) hY)
    have h₂ := (hypersurfaceCauchyL2_monogenicAt (spinAdL2 D (star (sJSpin n)) (pairOf b).2) hY)
    rw [← spinAd_star_rotCauchyL2] at h₁ h₂
    refine cDiracJ_eq_zero_of_eventuallyEq (c := hermConst n) (U₁ := B₁) (U₂ := B₂)
      ((e₁.add e₂).mono fun y hy => ?_) h₁.1 h₂.1 h₁.2 h₂.2
    simp only [Pi.add_apply] at hy ⊢
    rw [hy, ← smul_add, cplx_add_cplx, show A₁ y + B₁ y + (-A₁ y + B₁ y) = B₁ y + B₁ y by abel,
      show A₂ y + B₂ y + (-A₂ y + B₂ y) = B₂ y + B₂ y by abel, ← cplx_add_cplx, ← two_smul ℂ,
      smul_smul]
    congr 1; simp only [c]; ring

/-! ## The case `H[g] = H|[g]` (p. 8) -/

section HilbertEq

variable (D)

/-- `x ↦ 𝔢 x` maps `𝓝[Ω] ξ` into `𝓝[𝔢 Ω] (𝔢 ξ)`. -/
private theorem tendsto_euclideanSpaceEquiv_nhdsWithin {Ω : Set (EuclideanSpace ℝ (Fin (n + 1 + n + 1)))}
    (ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    Tendsto 𝔢 (𝓝[Ω] ξ) (𝓝[(𝔢).symm ⁻¹' Ω] (𝔢 ξ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((𝔢).continuous.tendsto ξ |>.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)

/-- **[BDKDeS08, §4, p. 8]**: for a Lipschitz density `u` with `H[u] = H|[u]` on `∂Γ`, the Cauchy
integrals coincide, `C[u] = C|[u]` in `Γ^±`: their difference is harmonic, tends to `0` at `∂Γ`
(`C^±[u] = C|^±[u]` by (3.2)–(3.3)) and at infinity, so vanishes by the maximum principle. -/
theorem hypersurfaceCauchy_eq_rotCauchy_of_hilbert_eq {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ} (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    (hH : ∀ ξ ∈ D.boundary, hypersurfaceHilbert D u ξ = rotHilbert D (sJSpin n) u ξ) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) : hypersurfaceCauchy D u Y = rotCauchy D (sJSpin n) u Y := by
  set s := sJSpin n
  have hu' := lipschitzOnWith_spinAd (star s) hu
  have hM := smoothMonogenicOnNhd_hypersurfaceCauchy D two_le_dim
    (D.integrable_of_continuousOn hu.continuousOn)
  have hM' := smoothMonogenicOnNhd_hypersurfaceCauchy D two_le_dim
    (D.integrable_of_continuousOn hu'.continuousOn)
  have hrot : cliffordCoordinates (rotCauchy D s u) = fun x => spinAdCoord s
      (cliffordCoordinates (hypersurfaceCauchy D fun ζ => spinAd (star s) (u ζ)) x) :=
    funext fun x => by rw [cliffordCoordinates_apply, cliffordCoordinates_apply, rotCauchy_eq,
      spinAdCoord_apply]
  have hO := (isClosed_domainBoundary D).isOpen_compl
  set w : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → EuclideanCliffordCoordinates (n + 1 + n + 1) :=
    fun y => cliffordCoordinates (hypersurfaceCauchy D u) (𝔢 y) -
      cliffordCoordinates (rotCauchy D s u) (𝔢 y)
  have hharm : ∀ y, 𝔢 y ∉ domainBoundary D → InnerProductSpace.HarmonicAt w y := fun y hy => by
    have h1 := hM.harmonicAt hO hy
    have h2 := (hM'.harmonicAt hO hy).comp_CLM (spinAdCoord s).toContinuousLinearMap
    convert h1.sub h2 using 1
    funext y'
    simp only [w, hrot, cliffordCoordinatesL2, Pi.sub_apply, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  have hzero : ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1 + n + 1)))), IsOpen Ω →
      frontier Ω = D.boundary → (∀ y ∈ Ω, 𝔢 y ∉ domainBoundary D) →
      (∀ ξ ∈ D.boundary, Tendsto w (𝓝[Ω] ξ) (𝓝 0)) → ∀ y ∈ Ω, w y = 0 := by
    intro Ω hΩ hfr hΩb hlim y hy
    funext S
    refine ClassicalAnalysis.eq_zero_of_tendsto_frontier hΩ (u := fun y => w y S)
      (fun y hy => (hharm y (hΩb y hy)).comp_CLM (ContinuousLinearMap.proj S)) (fun ξ hξ => ?_)
      ?_ hy
    · rw [hfr] at hξ
      exact ((continuous_apply S).tendsto 0).comp (hlim ξ hξ)
    · have hc1 := tendsto_hypersurfaceCauchy_cocompact D two_le_dim
        (D.integrable_of_continuousOn hu.continuousOn)
      have hc2 := ((spinAdCoord s).continuous.tendsto 0).comp
        (tendsto_hypersurfaceCauchy_cocompact D two_le_dim
          (D.integrable_of_continuousOn hu'.continuousOn))
      rw [map_zero] at hc2
      have he : Tendsto 𝔢 (cocompact _) (cocompact _) :=
        ((𝔢).toHomeomorph.map_cocompact).le
      have h12 := (hc1.comp he).sub (hc2.comp he)
      rw [sub_zero] at h12
      have := (((continuous_apply S).tendsto 0).comp h12).mono_left
        (inf_le_left (b := 𝓟 Ω))
      refine this.congr fun y => ?_
      simp only [w, hrot, Function.comp_apply, Pi.sub_apply]
  have hlimit : ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1 + n + 1)))) (a : ℝ),
      (∀ ξ ∈ D.boundary, Tendsto (cliffordCoordinates (hypersurfaceCauchy D u))
        (𝓝[(𝔢).symm ⁻¹' Ω] (𝔢 ξ)) (𝓝 (𝔈 (a • u ξ + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ)))) →
      (∀ ξ ∈ D.boundary, Tendsto (cliffordCoordinates (rotCauchy D s u))
        (𝓝[(𝔢).symm ⁻¹' Ω] (𝔢 ξ)) (𝓝 (𝔈 (a • u ξ + (2 : ℝ)⁻¹ • rotHilbert D s u ξ)))) →
      ∀ ξ ∈ D.boundary, Tendsto w (𝓝[Ω] ξ) (𝓝 0) := fun Ω a h1 h2 ξ hξ => by
    have := ((h1 ξ hξ).sub (h2 ξ hξ)).comp (tendsto_euclideanSpaceEquiv_nhdsWithin ξ)
    rwa [hH ξ hξ, sub_self] at this
  have hin : ∀ y ∈ D.inner, w y = 0 := hzero D.inner D.isOpen_inner D.frontier_inner
    (fun y hy => notMem_domainBoundary_of_mem_domainInner D (by simpa [domainInner] using hy))
    (hlimit D.inner (2 : ℝ)⁻¹ (fun ξ hξ => tendsto_hypersurfaceCauchy_domainInner D two_le_dim hu hξ)
      (fun ξ hξ => tendsto_rotCauchy_domainInner s two_le_dim hu hξ))
  have hout : ∀ y ∈ D.outer, w y = 0 := hzero D.outer D.isOpen_outer D.frontier_outer
    (fun y hy => notMem_domainBoundary_of_mem_domainOuter D (by simpa [domainOuter] using hy))
    (hlimit D.outer (-(2 : ℝ)⁻¹) (fun ξ hξ => by
        rw [neg_smul]; exact tendsto_hypersurfaceCauchy_domainOuter D two_le_dim hu hξ)
      (fun ξ hξ => by rw [neg_smul]; exact tendsto_rotCauchy_domainOuter s two_le_dim hu hξ))
  have hw : w ((𝔢).symm Y) = 0 := by
    rcases mem_domainInner_or_mem_domainOuter (n := n + 1 + n) hY with h | h
    · exact hin _ h
    · exact hout _ h
  simp only [w, ContinuousLinearEquiv.apply_symm_apply, sub_eq_zero, cliffordCoordinates_apply]
    at hw
  exact (𝔈).injective hw

/-- **[BDKDeS08, §4, p. 8]**: in the case `H[u] = H|[u]`, the Cauchy integral `C[u]` is
h-monogenic in `Γ^±`: `∂_X C[u] = 0 = ∂_{X|} C[u]`. -/
theorem hMonogenic_hypersurfaceCauchy_of_hilbert_eq {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ} (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    (hH : ∀ ξ ∈ D.boundary, hypersurfaceHilbert D u ξ = rotHilbert D (sJSpin n) u ξ) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    smoothDirac (hypersurfaceCauchy D u) Y = 0 ∧
      rotDirac (sJSpin n) (hypersurfaceCauchy D u) Y = 0 := by
  have hu' := lipschitzOnWith_spinAd (star (sJSpin n)) hu
  refine ⟨(smoothMonogenicOnNhd_hypersurfaceCauchy D two_le_dim
    (D.integrable_of_continuousOn hu.continuousOn) Y hY).2, ?_⟩
  have hev : (fun y => spinAd (star (sJSpin n)) (hypersurfaceCauchy D u y)) =ᶠ[𝓝 Y]
      hypersurfaceCauchy D fun ζ => spinAd (star (sJSpin n)) (u ζ) :=
    Filter.eventually_of_mem ((isClosed_domainBoundary D).isOpen_compl.mem_nhds hY) fun y hy => by
      beta_reduce
      rw [hypersurfaceCauchy_eq_rotCauchy_of_hilbert_eq D hu hH hy, rotCauchy_eq,
        spinAd_star_spinAd]
  rw [rotDirac, smoothDirac_congr_of_eventuallyEq hev, (smoothMonogenicOnNhd_hypersurfaceCauchy D
    two_le_dim (D.integrable_of_continuousOn hu'.continuousOn) Y hY).2, map_zero]

end HilbertEq

/-! ## The case `g₂ = g†` (p. 9) -/

section Dagger

/-- `Σᵢ cᵢ (eᵢ)ₖ a = cₖ a`: the sum against a coordinate of the basis vectors. -/
private theorem sum_mul_standardBasisVector_apply_smul (c : Fin (n + 1 + n + 1) → ℛ) (k : Fin _) (a : ℛ) :
    ∑ i, c i * ((standardBasisVector i : 𝔼) k • a) = c k * a := by
  rw [Finset.sum_eq_single k (fun i _ hi => by
    simp [standardBasisVector, Ne.symm hi]) (by simp)]
  simp [standardBasisVector]

/-- The linear function `y ↦ y_k a + y_l b`. -/
def twoTerm (k l : Fin (n + 1 + n + 1)) (a b : ℛ) : 𝔼 →ₗ[ℝ] ℛ :=
  (LinearMap.proj k).smulRight a + (LinearMap.proj l).smulRight b

private theorem twoTerm_apply (k l : Fin (n + 1 + n + 1)) (a b : ℛ) (y : 𝔼) :
    twoTerm k l a b y = y k • a + y l • b := rfl

/-- **`∂_X(y_k a + y_l b) = e_k a + e_l b`**. -/
private theorem smoothDirac_twoTerm (k l : Fin (n + 1 + n + 1)) (a b : ℛ) (x : 𝔼) :
    smoothDirac (fun y => twoTerm k l a b y) x =
      ι (standardBasisVector k) * a + ι (standardBasisVector l) * b := by
  simp only [smoothDirac, smoothPartial_linearMap]
  simp only [twoTerm_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_standardBasisVector_apply_smul (fun i => ι (standardBasisVector i)),
    sum_mul_standardBasisVector_apply_smul (fun i => ι (standardBasisVector i))]

/-- **`∂_{X|}(y_k a + y_l b) = 𝒥[e_k] a + 𝒥[e_l] b`**. -/
private theorem rotDirac_twoTerm (k l : Fin (n + 1 + n + 1)) (a b : ℛ) (x : 𝔼) :
    rotDirac (sJSpin n) (fun y => twoTerm k l a b y) x =
      cliffordJ (n + 1) (ι (standardBasisVector k)) * a +
        cliffordJ (n + 1) (ι (standardBasisVector l)) * b := by
  rw [rotDirac_sJSpin_eq_sum (differentiableAt_cliffordCoordinates_linearMap _ x)]
  simp only [smoothPartial_linearMap]
  simp only [twoTerm_apply, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_standardBasisVector_apply_smul (fun i => cliffordJ (n + 1) (ι (standardBasisVector i))),
    sum_mul_standardBasisVector_apply_smul (fun i => cliffordJ (n + 1) (ι (standardBasisVector i)))]

/-- `𝒥[e_j] = −e_{n+j}`. -/
private theorem cliffordJ_ι_castAdd (j : Fin (n + 1)) :
    cliffordJ (n + 1) (ι (standardBasisVector (Fin.castAdd (n + 1) j))) =
      -ι (standardBasisVector (Fin.natAdd (n + 1) j)) := by
  have := CliffordAlgebra.map_apply_ι (jIsometry (n + 1))
    (standardBasisVector (Fin.castAdd (n + 1) j))
  rw [jIsometry_apply, standardBasisVector_castAdd_jVec, map_neg] at this
  exact this

/-- `𝒥[e_{n+j}] = e_j`. -/
private theorem cliffordJ_ι_natAdd (j : Fin (n + 1)) :
    cliffordJ (n + 1) (ι (standardBasisVector (Fin.natAdd (n + 1) j))) =
      ι (standardBasisVector (Fin.castAdd (n + 1) j)) := by
  have := CliffordAlgebra.map_apply_ι (jIsometry (n + 1))
    (standardBasisVector (Fin.natAdd (n + 1) j))
  rw [jIsometry_apply, standardBasisVector_natAdd_jVec] at this
  exact this

/-- `(a + ib)† = ā − i b̄`. -/
private theorem complexCliffordConj_cplx (a b : ℛ) :
    complexCliffordConj _ (cplx a b) = cplx (cliffordConj a) (-cliffordConj b) := by
  rw [cplx, cplx, map_add, complexCliffordConj_complex_smul, complexCliffordConj_tmul,
    complexCliffordConj_tmul, map_one, Complex.conj_I, TensorProduct.tmul_neg, smul_neg, neg_smul]

/-- H-monogenicity read off the values of `∂_X`, `∂_{X|}`. -/
private theorem isHMonogenicAt_iff_of_values {g₁ g₂ : 𝔼 → 𝔸} {x : 𝔼} :
    IsHMonogenicAt g₁ g₂ x ↔
      cDirac g₁ x - Complex.I • cDiracJ g₁ x - (cDirac g₂ x + Complex.I • cDiracJ g₂ x) = 0 ∧
        cDirac g₁ x + Complex.I • cDiracJ g₁ x - (cDirac g₂ x - Complex.I • cDiracJ g₂ x) = 0 := by
  rw [IsHMonogenicAt, hDiracZ, hDiracZDagger, hDiracZ, hDiracZDagger]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [show cDirac g₁ x - Complex.I • cDiracJ g₁ x - (cDirac g₂ x + Complex.I • cDiracJ g₂ x) =
        (-4 : ℂ) • ((-(1 / 4 : ℂ)) • (cDirac g₁ x - Complex.I • cDiracJ g₁ x) +
          (1 / 4 : ℂ) • (cDirac g₂ x + Complex.I • cDiracJ g₂ x)) by module, h1, smul_zero]
    · rw [show cDirac g₁ x + Complex.I • cDiracJ g₁ x - (cDirac g₂ x - Complex.I • cDiracJ g₂ x) =
        (4 : ℂ) • ((1 / 4 : ℂ) • (cDirac g₁ x + Complex.I • cDiracJ g₁ x) +
          (-(1 / 4 : ℂ)) • (cDirac g₂ x - Complex.I • cDiracJ g₂ x)) by module, h2, smul_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [show (-(1 / 4 : ℂ)) • (cDirac g₁ x - Complex.I • cDiracJ g₁ x) +
          (1 / 4 : ℂ) • (cDirac g₂ x + Complex.I • cDiracJ g₂ x) = (-(1 / 4 : ℂ)) •
          (cDirac g₁ x - Complex.I • cDiracJ g₁ x - (cDirac g₂ x + Complex.I • cDiracJ g₂ x)) by
        module, h1, smul_zero]
    · rw [show (1 / 4 : ℂ) • (cDirac g₁ x + Complex.I • cDiracJ g₁ x) +
          (-(1 / 4 : ℂ)) • (cDirac g₂ x - Complex.I • cDiracJ g₂ x) = (1 / 4 : ℂ) •
          (cDirac g₁ x + Complex.I • cDiracJ g₁ x - (cDirac g₂ x - Complex.I • cDiracJ g₂ x)) by
        module, h2, smul_zero]

/-- `rotDirac` of a scalar function `y ↦ r(y) 1` is `s_J ∂[r 1] s̄_J`, i.e. `∂_{X|}` and `∂_X`
agree up to the rotation on scalar functions. -/
private theorem rotDirac_scalar (r : 𝔼 → ℝ) (x : 𝔼) :
    rotDirac (sJSpin n) (fun y => r y • (1 : ℛ)) x =
      spinAd (sJSpin n) (smoothDirac (fun y => r y • (1 : ℛ)) x) := by
  simp only [rotDirac, map_smul, spinAd_one]

private theorem spinAd_eq_zero_iff (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1))) {a : ℛ} :
    spinAd s a = 0 ↔ a = 0 :=
  ⟨fun h => by rw [← spinAd_star_spinAd s a, h, map_zero], fun h => by rw [h, map_zero]⟩

/-- **[BDKDeS08, §4, p. 9]**: for a complex-valued `g`, the matrix `[[g, g†], [g†, g]]` is
H-monogenic iff `g` is h-monogenic. -/
theorem isHMonogenicAt_star_iff_of_scalar {g : 𝔼 → 𝔸} {c : 𝔼 → ℂ}
    (hc : ∀ y, g y = c y • (1 : 𝔸)) {x : 𝔼} :
    IsHMonogenicAt g (fun y => complexCliffordConj _ (g y)) x ↔
      cDirac g x = 0 ∧ cDiracJ g x = 0 := by
  set R : 𝔼 → ℛ := fun y => (c y).re • (1 : ℛ)
  set I' : 𝔼 → ℛ := fun y => (c y).im • (1 : ℛ)
  have hre : reF g = R := funext fun y => by
    simp only [reF, hc y, complexifyRe_smul, Algebra.TensorProduct.one_def, complexifyRe_tmul,
      complexifyIm_tmul, Complex.one_re, Complex.one_im, one_smul, zero_smul, smul_zero, sub_zero,
      R]
  have him : imF g = I' := funext fun y => by
    simp only [imF, hc y, complexifyIm_smul, Algebra.TensorProduct.one_def, complexifyRe_tmul,
      complexifyIm_tmul, Complex.one_re, Complex.one_im, one_smul, zero_smul, smul_zero, zero_add,
      I']
  have hre' : reF (fun y => complexCliffordConj _ (g y)) = R := funext fun y => by
    rw [reF, ← cplx_re_im (g y), complexCliffordConj_cplx, complexifyRe_cplx, ← reF, hre]
    simp only [R, map_smul, cliffordConj_one]
  have him' : imF (fun y => complexCliffordConj _ (g y)) = fun y => -I' y := funext fun y => by
    rw [imF, ← cplx_re_im (g y), complexCliffordConj_cplx, complexifyIm_cplx, ← imF, him]
    simp only [I', map_smul, cliffordConj_one]
  have hJR := rotDirac_scalar (fun y => (c y).re) x
  have hJI := rotDirac_scalar (fun y => (c y).im) x
  have hJI' : rotDirac (sJSpin n) (fun y => -I' y) x =
      -spinAd (sJSpin n) (smoothDirac I' x) := by rw [rotDirac_neg_apply]; exact congrArg _ hJI
  rw [isHMonogenicAt_iff_of_values, cDirac, cDirac, cDiracJ, cDiracJ, hre, him, hre', him',
    smoothDirac_neg_apply', show rotDirac (sJSpin n) R x = _ from hJR,
    show rotDirac (sJSpin n) I' x = _ from hJI, hJI']
  set a := smoothDirac R x
  set b := smoothDirac I' x
  set a' := spinAd (sJSpin n) a
  set b' := spinAd (sJSpin n) b
  have e1 : cplx a b - Complex.I • cplx a' b' - (cplx a (-b) + Complex.I • cplx a' (-b')) =
      cplx 0 ((2 : ℝ) • b - (2 : ℝ) • a') := by
    simp only [cplx, smul_add, smul_smul, Complex.I_mul_I, TensorProduct.tmul_neg, smul_neg,
      TensorProduct.tmul_sub, TensorProduct.tmul_zero, smul_sub, TensorProduct.tmul_smul]
    module
  have e2 : cplx a b + Complex.I • cplx a' b' - (cplx a (-b) - Complex.I • cplx a' (-b')) =
      cplx 0 ((2 : ℝ) • b + (2 : ℝ) • a') := by
    simp only [cplx, smul_add, smul_smul, Complex.I_mul_I, TensorProduct.tmul_neg, smul_neg,
      TensorProduct.tmul_add, TensorProduct.tmul_zero, TensorProduct.tmul_smul]
    module
  rw [e1, e2, cplx_eq_zero_iff, cplx_eq_zero_iff, cplx_eq_zero_iff, cplx_eq_zero_iff]
  constructor
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
    have h4 : (4 : ℝ) • b = 0 := by
      rw [show (4 : ℝ) • b = ((2 : ℝ) • b - (2 : ℝ) • a') + ((2 : ℝ) • b + (2 : ℝ) • a') by module,
        h1, h2, add_zero]
    have hb' : b = 0 := (smul_eq_zero.1 h4).resolve_left (by norm_num)
    have h4' : (4 : ℝ) • a' = 0 := by
      rw [show (4 : ℝ) • a' = ((2 : ℝ) • b + (2 : ℝ) • a') - ((2 : ℝ) • b - (2 : ℝ) • a') by module,
        h1, h2, sub_zero]
    have ha : a' = 0 := (smul_eq_zero.1 h4').resolve_left (by norm_num)
    exact ⟨⟨(spinAd_eq_zero_iff _).1 ha, hb'⟩, ha, by simp [b', hb']⟩
  · rintro ⟨⟨-, hb⟩, ha, -⟩
    simp [hb, ha]

/-! ### The counterexamples -/

/-- `q (p q) = p` for anticommuting square roots of `−1`. -/
private theorem mul_mul_self_of_anticomm {R : Type*} [Ring R] {p q : R} (hq : q * q = -1)
    (h : p * q = -(q * p)) : q * (p * q) = p := by
  rw [← mul_assoc, show q * p = -(p * q) by rw [h, neg_neg], neg_mul, mul_assoc, hq]; simp

/-- `p q ≠ r t` for four pairwise anticommuting square roots of `−1`. -/
private theorem mul_ne_mul_of_anticomm {R : Type*} [Ring R] [Algebra ℝ R] [Nontrivial R] {p q r t : R}
    (hp : p * p = -1) (hq : q * q = -1) (hpr : p * r = -(r * p)) (hpt : p * t = -(t * p))
    (hpq : p * q = -(q * p)) : p * q ≠ r * t := by
  intro h
  have hc : p * (r * t) = (r * t) * p := by
    rw [← mul_assoc, hpr, neg_mul, mul_assoc, hpt, mul_neg, neg_neg, mul_assoc]
  have ha : p * (p * q) = -((p * q) * p) := by
    rw [mul_assoc p q p, show q * p = -(p * q) by rw [hpq, neg_neg], mul_neg, neg_neg]
  rw [h] at ha
  have h2 : (2 : ℝ) • (p * (r * t)) = 0 := by rw [two_smul]; nth_rw 2 [ha]; rw [hc, add_neg_cancel]
  have h0 : p * (p * q) = 0 := by
    rw [h]; exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [← mul_assoc, hp, neg_one_mul, neg_eq_zero] at h0
  have := hq
  rw [h0, zero_mul] at this
  exact one_ne_zero (neg_eq_zero.1 this.symm)

variable (n) in
/-- The index of `xⱼ` in `(x₁, …, xₙ, y₁, …, yₙ)`. -/
abbrev xIdx (j : Fin (n + 1)) : Fin (n + 1 + n + 1) := Fin.castAdd (n + 1) j

variable (n) in
/-- The index of `yⱼ`. -/
abbrev yIdx (j : Fin (n + 1)) : Fin (n + 1 + n + 1) := Fin.natAdd (n + 1) j

local notation "eX" j => ι (standardBasisVector (xIdx n j))
local notation "eY" j => ι (standardBasisVector (yIdx n j))

private theorem ι_sq (i : Fin (n + 1 + n + 1)) : ι (standardBasisVector i) * ι (standardBasisVector i) = -1 :=
  euclideanCliffordGenerator_sq i

private theorem ι_anticomm {i k : Fin (n + 1 + n + 1)} (h : i ≠ k) :
    ι (standardBasisVector i) * ι (standardBasisVector k) =
      -(ι (standardBasisVector k) * ι (standardBasisVector i)) :=
  ι_standardBasisVector_mul_comm h

variable (n) in
/-- **The first example**: `g = x₁ − y₁ e₁e_{n+1}`, real-valued. -/
def daggerExampleH : 𝔼 → 𝔸 :=
  fun y => cplx (twoTerm (xIdx n 0) (yIdx n 0) 1
    (-((eX 0) * (eY 0))) y) 0

/-- **[BDKDeS08, §4, p. 9]**: `g = x₁ − y₁ e₁e_{n+1}` is h-monogenic in `ℝ^{2n}`. -/
theorem daggerExampleH_hMonogenic (x : 𝔼) :
    cDirac (daggerExampleH n) x = 0 ∧ cDiracJ (daggerExampleH n) x = 0 := by
  have hne : xIdx n 0 ≠ yIdx n 0 := (CliffordGens.natAdd_ne_castAdd 0 0).symm
  have hre : reF (daggerExampleH n) = fun y => twoTerm (xIdx n 0)
      (yIdx n 0) 1 (-((eX 0) * (eY 0))) y := reF_cplx_fun _ _
  have him : imF (daggerExampleH n) = fun _ => 0 := imF_cplx_fun _ _
  rw [cDirac, cDiracJ, hre, him, smoothDirac_twoTerm, rotDirac_twoTerm, cliffordJ_ι_castAdd,
    cliffordJ_ι_natAdd]
  have h0 : smoothDirac (fun _ : 𝔼 => (0 : ℛ)) x = 0 := by
    rw [show (fun _ : 𝔼 => (0 : ℛ)) = 0 from rfl, smoothDirac_zero]; rfl
  have h0' : rotDirac (sJSpin n) (fun _ : 𝔼 => (0 : ℛ)) x = 0 := by
    simp only [rotDirac, map_zero, h0]
  have k1 : (eY 0) * ((eX 0) * (eY 0)) = eX 0 := mul_mul_self_of_anticomm (ι_sq _) (ι_anticomm hne)
  have k2 : (eX 0) * ((eX 0) * (eY 0)) = -(eY 0) := by rw [← mul_assoc, ι_sq, neg_one_mul]
  rw [h0, h0']
  simp only [mul_one, mul_neg, k1, k2, neg_neg, add_neg_cancel, neg_add_cancel, cplx_eq_zero_iff,
    and_self]

/-- **[BDKDeS08, §4, p. 9]**: for `g = x₁ − y₁ e₁e_{n+1}`, h-monogenic, the matrix
`[[g, g†], [g†, g]]` is nowhere H-monogenic: h-monogenicity does not imply H-monogenicity. -/
theorem not_isHMonogenicAt_daggerExampleH (x : 𝔼) :
    ¬IsHMonogenicAt (daggerExampleH n) (fun y => complexCliffordConj _ (daggerExampleH n y)) x := by
  have hne : xIdx n 0 ≠ yIdx n 0 := (CliffordGens.natAdd_ne_castAdd 0 0).symm
  have hdag : (fun y => complexCliffordConj _ (daggerExampleH n y)) = fun y =>
      cplx (twoTerm (xIdx n 0) (yIdx n 0) 1 ((eX 0) * (eY 0)) y) 0 :=
    funext fun y => by
      rw [daggerExampleH, complexCliffordConj_cplx, map_zero, neg_zero, twoTerm_apply,
        twoTerm_apply, map_add, map_smul, map_smul, cliffordConj_one, map_neg, cliffordConj_mul,
        cliffordConj_ι, cliffordConj_ι, neg_mul_neg, ι_anticomm hne.symm, neg_neg]
  have h := daggerExampleH_hMonogenic (n := n) x
  intro hH
  rw [isHMonogenicAt_iff_of_values, h.1, h.2, hdag, cDirac, cDiracJ, reF_cplx_fun, imF_cplx_fun,
    smoothDirac_twoTerm, rotDirac_twoTerm, cliffordJ_ι_castAdd, cliffordJ_ι_natAdd] at hH
  have hr := congrArg complexifyRe hH.1
  have h0 : smoothDirac (fun _ : 𝔼 => (0 : ℛ)) x = 0 := by
    rw [show (fun _ : 𝔼 => (0 : ℛ)) = 0 from rfl, smoothDirac_zero]; rfl
  have h0' : rotDirac (sJSpin n) (fun _ : 𝔼 => (0 : ℛ)) x = 0 := by
    simp only [rotDirac, map_zero, h0]
  rw [h0, h0', smul_zero, sub_zero, zero_sub, map_neg, map_add, complexifyRe_cplx,
    complexifyRe_smul, complexifyRe_cplx, complexifyIm_cplx, map_zero] at hr
  simp only [Complex.I_re, Complex.I_im, zero_smul, one_smul, sub_zero, add_zero,
    neg_eq_zero, mul_one] at hr
  have k1 : (eY 0) * ((eX 0) * (eY 0)) = eX 0 := mul_mul_self_of_anticomm (ι_sq _) (ι_anticomm hne)
  simp only [k1] at hr
  rw [← two_smul ℝ] at hr
  have h1 := congrArg (fun z => z * ι (standardBasisVector (xIdx n 0)))
    ((smul_eq_zero.1 hr).resolve_left two_ne_zero)
  simp only [ι_sq, zero_mul, neg_eq_zero] at h1
  exact one_ne_zero h1

variable (n) in
/-- **The second example**: `g = i(x₁ e_{n+1} − x₂ e_{n+2})`, the paper's `n ≥ 2`. -/
def daggerExampleHH : 𝔼 → 𝔸 :=
  fun y => cplx 0 (twoTerm (xIdx n 0) (xIdx n 1) (eY 0) (-(eY 1)) y)

/-- `g = i(x₁ e_{n+1} − x₂ e_{n+2})` is self-adjoint, `g† = g`. -/
private theorem complexCliffordConj_daggerExampleHH :
    (fun y => complexCliffordConj _ (daggerExampleHH n y)) = daggerExampleHH n :=
  funext fun y => by
    rw [daggerExampleHH, complexCliffordConj_cplx, map_zero, twoTerm_apply, map_add, map_smul,
      map_smul, map_neg, cliffordConj_ι, cliffordConj_ι, neg_add, smul_neg, smul_neg, neg_neg,
      neg_neg]

/-- **[BDKDeS08, §4, p. 9]**: for `g = i(x₁ e_{n+1} − x₂ e_{n+2})` (`n ≥ 2`), the matrix
`[[g, g†], [g†, g]]` is H-monogenic in `ℝ^{2n}`, while `g` is nowhere h-monogenic (`∂_X g ≠ 0`):
H-monogenicity does not imply h-monogenicity. -/
theorem isHMonogenicAt_daggerExampleHH (hn : 1 ≤ n) (x : 𝔼) :
    IsHMonogenicAt (daggerExampleHH n) (fun y => complexCliffordConj _ (daggerExampleHH n y)) x ∧
      cDirac (daggerExampleHH n) x ≠ 0 := by
  have h01 : (0 : Fin (n + 1)) ≠ 1 := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_one'] at this
    have : 1 % (n + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  have hx01 : xIdx n 0 ≠ xIdx n 1 := fun h => h01 (Fin.castAdd_injective _ _ h)
  have hre : reF (daggerExampleHH n) = fun _ => 0 := reF_cplx_fun _ _
  have him : imF (daggerExampleHH n) = fun y => twoTerm (xIdx n 0) (xIdx n 1) (eY 0) (-(eY 1)) y :=
    imF_cplx_fun _ _
  have h0 : smoothDirac (fun _ : 𝔼 => (0 : ℛ)) x = 0 := by
    rw [show (fun _ : 𝔼 => (0 : ℛ)) = 0 from rfl, smoothDirac_zero]; rfl
  have h0' : rotDirac (sJSpin n) (fun _ : 𝔼 => (0 : ℛ)) x = 0 := by
    simp only [rotDirac, map_zero, h0]
  have hJ : cDiracJ (daggerExampleHH n) x = 0 := by
    rw [cDiracJ, hre, him, h0', rotDirac_twoTerm, cliffordJ_ι_castAdd, cliffordJ_ι_castAdd]
    simp only [neg_mul, mul_neg, neg_neg, ι_sq, cplx_eq_zero_iff, true_and]
    exact add_neg_cancel 1
  refine ⟨?_, ?_⟩
  · rw [complexCliffordConj_daggerExampleHH, isHMonogenicAt_iff_of_values, hJ]
    simp
  · rw [cDirac, hre, him, h0, smoothDirac_twoTerm, ne_eq, cplx_eq_zero_iff, not_and_or]
    refine Or.inr fun h => mul_ne_mul_of_anticomm (ι_sq (xIdx n 0)) (ι_sq (yIdx n 0))
      (ι_anticomm hx01) (ι_anticomm (CliffordGens.natAdd_ne_castAdd 1 0).symm)
      (ι_anticomm (CliffordGens.natAdd_ne_castAdd 0 0).symm) ?_
    rw [mul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
    exact h

end Dagger

/-! ## The surface elements as differential forms -/

/-- **[BDKDeS08, §4, p. 10]**: the surface element `dσ_Z` of the Cauchy integral is the form
`dσ_Z = Σⱼ 𝔣ⱼ† dẑⱼ` read on `∂Γ` at the outward normal. -/
theorem hermSurface_eq_evalNormal (D : SmoothDomain (n + 1 + n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurface D ζ = evalNormal (surfZ (N := n + 1)) (𝔢 (D.normal ζ)) := by
  rw [evalNormal_surfZ, hermSurface, rotNormal, spinAd_sJSpin, cliffordNormal]
  rfl

/-- **[BDKDeS08, §4, p. 10]**: `dσ_{Z†} = Σⱼ 𝔣ⱼ dẑⱼᶜ` read on `∂Γ`. -/
theorem hermSurfaceDagger_eq_evalNormal (D : SmoothDomain (n + 1 + n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurfaceDagger D ζ = evalNormal (surfZDagger (N := n + 1)) (𝔢 (D.normal ζ)) := by
  rw [evalNormal_surfZDagger, hermSurfaceDagger, rotNormal, spinAd_sJSpin, cliffordNormal]
  rfl

end CliffordAnalysis
