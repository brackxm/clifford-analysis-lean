/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.TwistedStokes
public import CliffordAnalysis.Spherical.Spin.SpinSurjective
public import ClassicalAnalysis.Calculus.ParametricSmoothWeighted
public import CliffordAnalysis.Hardy.HypersurfaceHolderInvolution

/-!
# Twisted Cauchy integrals on a smooth hypersurface

[ABBDeSS13, §§3–4]. For real matrices `M`, `N` on `ℝ^{n+1}` and a smooth domain `Γ⁺` with boundary
`∂Γ`, the twisted Cauchy integral `C_{M,N}[u](Y) = ∫_{∂Γ} E_M(X − Y) ν_N(X) u(X) dS(X)`
(`twistCauchy`), for `M = M_r`, `N = M_s` the paper's `C_{r,s}`:

* **the spin lift**: an orthogonal `P` of determinant `1` is `v ↦ s v s̄` for some `s ∈ Spin(n+1)`
  (`exists_spinAd_eq_twistVec`); then `E_P`, `ν_P`, `∂_P` are the rotated `E_s`, `ν_s`, `∂_s` of
  `Hardy/HypersurfaceRotated.lean` (`twistFund_eq_rotFundamentalSolution`,
  `twistNormal_eq_rotNormal`, `twistDirac_eq_rotDirac`) and `C_{P,P} = C_s`
  (`twistCauchy_eq_rotCauchy`);
* `C_{M,N}[u] = C_{M,M}[−ν_M ν_N u]` for `MᵀM = 1`, as `ν_M² = −1` on `∂Γ`
  (`twistCauchy_eq_twistCauchy_self`);
* **differentiation under the integral** off `∂Γ` (`smoothPartial_twistCauchy`): `C_{M,N}[u]` is
  `C^∞` there (`contDiffOn_coord_twistCauchy`) and
  `∂_K C_{M,N}[u](Y) = −∫ (∂_K E_M)(X − Y) ν_N u dS`; hence **[ABBDeSS13, Lemma 1]**:
  `∂_M C_{M,N}[u] = 0` for `MᵀM = 1` (`twistDirac_twistCauchy_self`) and
  `∂_K C_{M,N}[u] + ∂_M C_{K,N}[u] = 0` for `KᵀM + MᵀK = 0` (`twistDirac_twistCauchy_add`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric ClassicalAnalysis
open scoped NNReal ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔼" => EuclideanPoint (n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "𝕄at" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1))

/-! ## The spin lift of an orthogonal matrix of determinant `1` -/

section SpinLift

/-- **The spin lift**: an orthogonal matrix `P` of determinant `1` is the rotation `v ↦ s v s̄` of
some `s ∈ Spin(n + 1)`: `s ι(v) s̄ = ι(P v) = X_P(v)`. -/
theorem exists_spinAd_eq_twistVec {P : 𝕄at} (hP : P.transpose * P = 1) (hdet : P.det = 1) :
    ∃ s : 𝕊, ∀ v : Fin (n + 1) → ℝ, spinAd s (ι v) = twistVec P v := by
  have hmem : P.transpose ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using hP
  obtain ⟨s, hs⟩ := exists_spinOrthogonal_eq ⟨_, hmem⟩ (by simpa [Matrix.det_transpose] using hdet)
  refine ⟨s, fun v => ?_⟩
  have hS : ∀ j i, spinMatrix s j i = P i j := fun j i => by
    have := congrArg (fun A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ =>
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j i) hs
    simpa [spinOrthogonal] using this
  have hgen : ∀ j, spinAd s (ι (standardBasisVector j)) = twistGen P j := fun j => by
    rw [spinAd_apply, show star (s : 𝔸) = ((star s : 𝕊) : 𝔸) from rfl, ← spinMatrix_spec, twistGen,
      ι_eq_sum_smul_generator (fun a => P a j)]
    simp only [hS]
  rw [ι_eq_sum_smul_generator v, map_sum, twistVec_eq_sum]
  simp only [map_smul, hgen]

private theorem spinAd_twistGen_one {P : 𝕄at} {s : 𝕊}
    (hs : ∀ v : Fin (n + 1) → ℝ, spinAd s (ι v) = twistVec P v) (b : Fin (n + 1)) : spinAd s (twistGen 1 b) = twistGen P b := by
  rw [twistGen, hs, twistVec, twistGen]
  congr 1
  funext a
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- `E_P = s E s̄` for the spin lift `s` of `P`. -/
theorem twistFund_eq_rotFundamentalSolution {P : 𝕄at} {s : 𝕊}
    (hs : ∀ v : Fin (n + 1) → ℝ, spinAd s (ι v) = twistVec P v) (x : 𝔼) :
    twistFund P x = rotFundamentalSolution s x := by
  rw [rotFundamentalSolution, ← twistFund_one, twistFund, twistFund, map_sum]
  simp only [map_smul, spinAd_twistGen_one hs]

/-- `ν_P = s ν s̄` for the spin lift `s` of `P`. -/
theorem twistNormal_eq_rotNormal {P : 𝕄at} {s : 𝕊}
    (hs : ∀ v : Fin (n + 1) → ℝ, spinAd s (ι v) = twistVec P v) (D : SmoothDomain (n + 1)) (ζ : 𝔼₂) :
    twistNormal D P ζ = rotNormal D s ζ := by
  rw [rotNormal, cliffordNormal, hs, twistNormal]

/-- `∂_P f = s ∂[s̄ f s] s̄ = ∂_s f` where `f` is differentiable, for the spin lift `s` of `P`. -/
theorem twistDirac_eq_rotDirac {P : 𝕄at} {s : 𝕊}
    (hs : ∀ v : Fin (n + 1) → ℝ, spinAd s (ι v) = twistVec P v) {f : 𝔼 → 𝔸} {x : 𝔼}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    twistDirac P f x = rotDirac s f x := by
  rw [rotDirac, smoothDirac, map_sum, twistDirac]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smoothPartial_comp_linearMap_apply b (spinAd (star s)) hf, smul_eq_mul, spinAd_mul,
    spinAd_spinAd_star, hs]
  congr 1
  rw [twistGen, twistVec]
  congr 1
  funext a
  simp [Matrix.mulVec, dotProduct, standardBasisVector, Pi.single_apply]

end SpinLift

/-! ## The twisted Cauchy integral -/

section TwistCauchy

variable (D : SmoothDomain (n + 1))

/-- **The twisted Cauchy integral** `C_{M,N}[u](Y) = ∫_{∂Γ} E_M(X − Y) ν_N(X) u(X) dS(X)`
[ABBDeSS13, (6)]. -/
def twistCauchy (M N : 𝕄at) (u : 𝔼₂ → 𝔸) (Y : 𝔼) : 𝔸 :=
  (𝔈).symm (∫ ζ, 𝔈 (twistFund M (𝔢 ζ - Y) * twistNormal D N ζ * u ζ) ∂D.surfaceMeasure)

/-- **The truncated twisted Cauchy integral** over `|X − U| > ε`. -/
def twistCauchyTrunc (M N : 𝕄at) (u : 𝔼₂ → 𝔸) (ξ : 𝔼₂) (ε : ℝ) : 𝔸 :=
  (𝔈).symm (∫ ζ in {ζ | ε < ‖ζ - ξ‖},
    𝔈 (twistFund M (𝔢 ζ - 𝔢 ξ) * twistNormal D N ζ * u ζ) ∂D.surfaceMeasure)

/-- The density `−ν_M ν_N u` of `C_{M,N}[u] = C_{M,M}[−ν_M ν_N u]`. -/
def twistDensity (M N : 𝕄at) (u : 𝔼₂ → 𝔸) (ζ : 𝔼₂) : 𝔸 :=
  -(twistNormal D M ζ * twistNormal D N ζ * u ζ)

/-- **The twisted Hilbert transform** `H_{M,N}[u](U) = 2 p.v. ∫_{∂Γ} E_M(X − U) ν_N(X) u(X) dS(X)`
[ABBDeSS13, p. 12], in subtracted form: with `w = −ν_M ν_N u`,
`H_{M,N}[u](U) = w(U) + 2 ∫ E_M(X − U) ν_M(X) (w(X) − w(U)) dS(X)`
(`tendsto_two_smul_twistCauchyTrunc`). -/
def twistHilbert (M N : 𝕄at) (u : 𝔼₂ → 𝔸) (ξ : 𝔼₂) : 𝔸 :=
  twistDensity D M N u ξ + (2 : ℝ) • (𝔈).symm (∫ ζ, 𝔈 (twistFund M (𝔢 ζ - 𝔢 ξ) *
    twistNormal D M ζ * (twistDensity D M N u ζ - twistDensity D M N u ξ)) ∂D.surfaceMeasure)

variable {D}

/-- `ν_M² = −1` on `∂Γ` for `MᵀM = 1`. -/
private theorem twistNormal_mul_self {M : 𝕄at} (hM : M.transpose * M = 1) {ζ : 𝔼₂}
    (hζ : ζ ∈ D.boundary) : twistNormal D M ζ * twistNormal D M ζ = -1 := by
  have h1 : euclideanNormSq (𝔢 (D.normal ζ)) = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (D.normal ζ)
    rw [D.norm_normal_of_mem_boundary hζ] at h
    simpa [euclideanNormSq, euclideanSpaceEquiv] using h.symm
  rw [twistNormal, twistVec_mul_self hM, h1, map_neg, map_one]

/-- `w = u` on `∂Γ` for `N = M`, `MᵀM = 1`. -/
theorem twistDensity_self {M : 𝕄at} (hM : M.transpose * M = 1) (u : 𝔼₂ → 𝔸) {ζ : 𝔼₂}
    (hζ : ζ ∈ D.boundary) : twistDensity D M M u ζ = u ζ := by
  rw [twistDensity, twistNormal_mul_self hM hζ, neg_one_mul, neg_neg]

private theorem twist_integrand_eq {M : 𝕄at} (hM : M.transpose * M = 1) (N : 𝕄at)
    (u : 𝔼₂ → 𝔸) {ζ : 𝔼₂} (hζ : ζ ∈ D.boundary) (z : 𝔼) :
    twistFund M z * twistNormal D M ζ * twistDensity D M N u ζ =
      twistFund M z * twistNormal D N ζ * u ζ := by
  have h := twistNormal_mul_self (D := D) hM hζ
  have e : twistFund M z * twistNormal D M ζ *
      -(twistNormal D M ζ * twistNormal D N ζ * u ζ) = -(twistFund M z *
        (twistNormal D M ζ * twistNormal D M ζ) * twistNormal D N ζ * u ζ) := by noncomm_ring
  rw [twistDensity, e, h]
  noncomm_ring

/-- **`C_{M,N}[u] = C_{M,M}[−ν_M ν_N u]`** for `MᵀM = 1` [ABBDeSS13, proof of Lemma 2]. -/
theorem twistCauchy_eq_twistCauchy_self {M : 𝕄at} (hM : M.transpose * M = 1) (N : 𝕄at)
    (u : 𝔼₂ → 𝔸) (Y : 𝔼) :
    twistCauchy D M N u Y = twistCauchy D M M (twistDensity D M N u) Y := by
  simp only [twistCauchy]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  rw [twist_integrand_eq hM N u hζ]

private theorem twistCauchyTrunc_eq_self {M : 𝕄at} (hM : M.transpose * M = 1) (N : 𝕄at)
    (u : 𝔼₂ → 𝔸) (ξ : 𝔼₂) (ε : ℝ) :
    twistCauchyTrunc D M N u ξ ε = twistCauchyTrunc D M M (twistDensity D M N u) ξ ε := by
  simp only [twistCauchyTrunc]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae D.ae_mem_boundary] with ζ hζ
  rw [twist_integrand_eq hM N u hζ]

end TwistCauchy

/-! ## Hölder densities -/

section Holder

/-- A product `B(f, g)` of a bounded Lipschitz `f` and a bounded `ν`-Hölder `g` on a bounded set is
`ν`-Hölder, `ν ≤ 1`. -/
private theorem holderOnWith_bilin {X V W Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : V →L[ℝ] W →L[ℝ] Y) {f : X → V} {g : X → W}
    {s : Set X} {Lf Lg ν : ℝ≥0} {Mf Mg R : ℝ} (hν1 : ν ≤ 1) (hf : LipschitzOnWith Lf f s)
    (hg : HolderOnWith Lg ν g s) (hfM : ∀ x ∈ s, ‖f x‖ ≤ Mf) (hgM : ∀ x ∈ s, ‖g x‖ ≤ Mg)
    (hR : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ R) :
    HolderOnWith (Real.toNNReal (‖B‖ * (Lf * |R| ^ (1 - (ν : ℝ)) * |Mg| + |Mf| * Lg))) ν
      (fun x => B (f x) (g x)) s := by
  refine holderOnWith_of_dist_le fun x hx y hy => ?_
  rw [dist_eq_norm]
  have hsplit : B (f x) (g x) - B (f y) (g y) = B (f x - f y) (g x) + B (f y) (g x - g y) := by
    simp only [map_sub, sub_apply]
    abel
  have hd : 0 ≤ dist x y := dist_nonneg
  have hdR : dist x y ≤ |R| ^ (1 - (ν : ℝ)) * dist x y ^ (ν : ℝ) := by
    rcases hd.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc dist x y = dist x y ^ (1 - (ν : ℝ)) * dist x y ^ (ν : ℝ) := by
            rw [← Real.rpow_add hpos]; simp
        _ ≤ |R| ^ (1 - (ν : ℝ)) * dist x y ^ (ν : ℝ) := by
            gcongr
            · have : (ν : ℝ) ≤ 1 := by exact_mod_cast hν1
              linarith
            · exact (hR x hx y hy).trans (le_abs_self R)
  have h1 : ‖f x - f y‖ ≤ Lf * dist x y := by rw [← dist_eq_norm]; exact hf.dist_le_mul x hx y hy
  have h2 : ‖g x - g y‖ ≤ Lg * dist x y ^ (ν : ℝ) := by
    rw [← dist_eq_norm]; exact hg.dist_le hx hy
  have h3 : ‖g x‖ ≤ |Mg| := (hgM x hx).trans (le_abs_self _)
  have h4 : ‖f y‖ ≤ |Mf| := (hfM y hy).trans (le_abs_self _)
  rw [hsplit, Real.coe_toNNReal _ (by positivity)]
  refine (norm_add_le _ _).trans ?_
  have e1 : ‖B (f x - f y) (g x)‖ ≤ ‖B‖ * (Lf * dist x y) * |Mg| :=
    (B.le_opNorm₂ _ _).trans (by gcongr)
  have e2 : ‖B (f y) (g x - g y)‖ ≤ ‖B‖ * |Mf| * (Lg * dist x y ^ (ν : ℝ)) :=
    (B.le_opNorm₂ _ _).trans (by gcongr)
  have hB : 0 ≤ ‖B‖ := norm_nonneg B
  have hLf : (0 : ℝ) ≤ Lf := Lf.2
  have e3 : ‖B‖ * (Lf * dist x y) * |Mg| ≤
      ‖B‖ * (Lf * (|R| ^ (1 - (ν : ℝ)) * dist x y ^ (ν : ℝ))) * |Mg| := by gcongr
  nlinarith [e1, e2, e3]

variable {D : SmoothDomain (n + 1)}

private theorem exists_lipschitzOnWith_coord_twistNormal (M : 𝕄at) :
    ∃ L, LipschitzOnWith L (fun ζ => 𝔈 (twistNormal D M ζ)) D.boundary := by
  obtain ⟨L, -, hL⟩ := D.exists_normal_lipschitz
  have hν : LipschitzOnWith (Real.toNNReal L) D.normal D.boundary :=
    LipschitzOnWith.of_dist_le_mul fun ξ hξ ζ hζ => by
      rw [dist_eq_norm, dist_eq_norm]
      exact (hL ξ hξ ζ hζ).trans (by gcongr; exact Real.le_coe_toNNReal _)
  set T : 𝔼₂ →L[ℝ] EuclideanCliffordCoordinates (n + 1) := (cliffordVectorCoord (n + 1)).comp
    ((LinearMap.toContinuousLinearMap (Matrix.toLin' M)).comp (𝔢).toContinuousLinearMap)
  have e : (fun ζ => 𝔈 (twistNormal D M ζ)) = T ∘ D.normal := funext fun ζ => by
    simp [T, twistNormal, twistVec, cliffordVectorCoord_apply]
  rw [e]
  exact ⟨_, T.lipschitzWith.comp_lipschitzOnWith hν⟩

/-- **`−ν_M ν_N u` is `ν`-Hölder** on `∂Γ` with `u`, `ν ≤ 1`. -/
theorem exists_holderOnWith_twistDensity (M N : 𝕄at) {u : 𝔼₂ → 𝔸} {L ν : ℝ≥0} (hν : 0 < ν)
    (hν1 : ν ≤ 1)
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    ∃ L', HolderOnWith L' ν (fun ζ => 𝔈 (twistDensity D M N u ζ)) D.boundary := by
  obtain ⟨LM, hLM⟩ := exists_lipschitzOnWith_coord_twistNormal (D := D) M
  obtain ⟨LN, hLN⟩ := exists_lipschitzOnWith_coord_twistNormal (D := D) N
  obtain ⟨CM, hCM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn
    (continuousOn_coord_twistNormal (D := D) M)
  obtain ⟨CN, hCN⟩ := D.isCompact_boundary.exists_bound_of_continuousOn
    (continuousOn_coord_twistNormal (D := D) N)
  obtain ⟨LP, hLP⟩ := exists_lipschitzOnWith_bilin (𝕄) hLM hLN hCM hCN
  have hPc : ContinuousOn (fun ζ => 𝕄 (𝔈 (twistNormal D M ζ)) (𝔈 (twistNormal D N ζ)))
      D.boundary := hLP.continuousOn
  obtain ⟨CP, hCP⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hPc
  obtain ⟨Cu, hCu⟩ := D.isCompact_boundary.exists_bound_of_continuousOn (hu.continuousOn hν)
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 D.isCompact_boundary.isBounded
  have hL₁ := holderOnWith_bilin (𝕄) hν1 hLP hu hCP hCu hR
  refine ⟨_, holderOnWith_of_dist_le
    (C := Real.toNNReal (‖𝕄‖ * (LP * |R| ^ (1 - (ν : ℝ)) * |Cu| + |CP| * L)))
    fun x hx y hy => ?_⟩
  have e : ∀ ζ, 𝔈 (twistDensity D M N u ζ) =
      -𝕄 (𝕄 (𝔈 (twistNormal D M ζ)) (𝔈 (twistNormal D N ζ))) (𝔈 (u ζ)) := fun ζ => by
    rw [twistDensity, map_neg, cliffordMulCoord_apply, cliffordMulCoord_apply]
  rw [e, e, dist_neg_neg]
  exact hL₁.dist_le hx hy

end Holder

/-! ## Differentiation under the integral and [ABBDeSS13, Lemma 1] -/

section Derivative

variable {D : SmoothDomain (n + 1)}

private theorem mulCoord_assoc (x y z : EuclideanCliffordCoordinates (n + 1)) :
    𝕄 x (𝕄 y z) = 𝕄 (𝕄 x y) z := by
  obtain ⟨a, rfl⟩ := (𝔈).surjective x
  obtain ⟨b, rfl⟩ := (𝔈).surjective y
  obtain ⟨c, rfl⟩ := (𝔈).surjective z
  simp only [cliffordMulCoord_apply, mul_assoc]

/-- The coordinates of `E_M` are smooth off the origin. -/
private theorem contDiffOn_coord_twistFund (M : 𝕄at) :
    ContDiffOn ℝ ∞ (fun z : 𝔼 => 𝔈 (twistFund M z)) {0}ᶜ := by
  refine ((twistFundCLM M).contDiff.comp_contDiffOn
    (contDiffOn_fundamentalSolution (n := n))).congr fun z _ => ?_
  simp [cliffordCoordinates_twistFund, cliffordCoordinates_apply]

/-- `∂_K E_M` in coordinates through the derivative of the coordinates of `E_M`. -/
private theorem coord_twistDirac_twistFund (K M : 𝕄at) {z : 𝔼} (hz : z ≠ 0) :
    𝔈 (twistDirac K (twistFund M) z) =
      ∑ b, 𝕄 (𝔈 (twistGen K b)) (fderiv ℝ (fun z : 𝔼 => 𝔈 (twistFund M z)) z
        (standardBasisVector b)) := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates (twistFund M)) z := by
    have h := ((contDiffOn_coord_twistFund M).contDiffAt (isOpen_compl_singleton.mem_nhds hz))
      |>.differentiableAt (by simp)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => cliffordCoordinates_apply _ _)
  rw [twistDirac, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← cliffordMulCoord_apply, ← cliffordCoordinates_apply,
    cliffordCoordinates_smoothPartial_apply b _ z hd]
  rfl

private theorem continuousOn_coord_twistDirac_twistFund (K M : 𝕄at) :
    ContinuousOn (fun z : 𝔼 => 𝔈 (twistDirac K (twistFund M) z)) {0}ᶜ := by
  have hc := (contDiffOn_coord_twistFund M).continuousOn_fderiv_of_isOpen isOpen_compl_singleton
    (by simp)
  refine (continuousOn_finsetSum Finset.univ fun b _ =>
    ((𝕄 (𝔈 (twistGen K b))).continuous.comp_continuousOn
      (hc.clm_apply (continuousOn_const (c := standardBasisVector b))))).congr fun z hz => ?_
  simp only [Function.comp_apply]
  rw [coord_twistDirac_twistFund K M hz]

/-- The kernel `(Y, X) ↦ 𝔈 E_M(X − Y)`. -/
private def twistKer (M : 𝕄at) (p : 𝔼 × 𝔼₂) : EuclideanCliffordCoordinates (n + 1) :=
  𝔈 (twistFund M (𝔢 p.2 - p.1))

variable (D) in
/-- The weight `𝔈(ν_N u)` on `∂Γ`, `0` off it. -/
private def twistWt (N : 𝕄at) (u : 𝔼₂ → 𝔸) : 𝔼₂ → EuclideanCliffordCoordinates (n + 1) :=
  D.boundary.indicator fun ζ => 𝔈 (twistNormal D N ζ * u ζ)

private theorem isOpen_twistW : IsOpen {p : 𝔼 × 𝔼₂ | 𝔢 p.2 - p.1 ≠ 0} :=
  isOpen_ne_fun (by fun_prop) continuous_const

private theorem contDiffOn_twistKer (M : 𝕄at) :
    ContDiffOn ℝ ∞ (twistKer M) {p : 𝔼 × 𝔼₂ | 𝔢 p.2 - p.1 ≠ 0} :=
  (contDiffOn_coord_twistFund M).comp
    (by fun_prop : ContDiff ℝ ∞ fun p : 𝔼 × 𝔼₂ => 𝔢 p.2 - p.1).contDiffOn fun _ hp => hp

private theorem integrable_twistWt (N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) :
    Integrable (twistWt D N u) D.surfaceMeasure := by
  have hc : ContinuousOn (fun ζ => 𝔈 (twistNormal D N ζ * u ζ)) D.boundary := by
    refine ((𝕄).continuous₂.comp_continuousOn
      ((continuousOn_coord_twistNormal (D := D) N).prodMk hu)).congr fun ζ _ => ?_
    simp [cliffordMulCoord_apply]
  exact (D.integrable_of_continuousOn hc).indicator D.isClosed_boundary.measurableSet

private theorem mem_twistW {Y : 𝔼} (hY : Y ∉ domainBoundary D) {ζ : 𝔼₂}
    (hζ : ζ ∈ D.boundary) : 𝔢 ζ - Y ≠ 0 := fun h => hY (by
  rw [show Y = 𝔢 ζ from (sub_eq_zero.1 h).symm]
  exact (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)

private theorem coord_twistCauchy (M N : 𝕄at) (u : 𝔼₂ → 𝔸) :
    cliffordCoordinates (twistCauchy D M N u) =
      fun Y => ∫ ζ, 𝕄 (twistKer M (Y, ζ)) (twistWt D N u ζ) ∂D.surfaceMeasure := by
  funext Y
  rw [cliffordCoordinates_apply, twistCauchy, LinearEquiv.apply_symm_apply]
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  simp only [twistKer, twistWt, indicator_of_mem hζ, cliffordMulCoord_apply, mul_assoc]

/-- **`C_{M,N}[u]` is smooth off `∂Γ`**, for `u` continuous on `∂Γ`. -/
theorem contDiffOn_coord_twistCauchy (M N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (twistCauchy D M N u)) (domainBoundary D)ᶜ := by
  rw [coord_twistCauchy]
  exact contDiffOn_integral_clm_apply isOpen_twistW (contDiffOn_twistKer M) D.isCompact_boundary
    (integrable_twistWt N hu) (fun ζ hζ => indicator_of_notMem hζ _) (𝕄)
    (isClosed_domainBoundary D).isOpen_compl fun _ hY _ hζ => mem_twistW hY hζ

private theorem fderiv_twistKer (M : 𝕄at) {Y : 𝔼} {ζ : 𝔼₂} (hz : 𝔢 ζ - Y ≠ 0) (v : 𝔼) :
    fderiv ℝ (twistKer M) (Y, ζ) (v, 0) =
      -fderiv ℝ (fun z : 𝔼 => 𝔈 (twistFund M z)) (𝔢 ζ - Y) v := by
  have hG : HasFDerivAt (fun z : 𝔼 => 𝔈 (twistFund M z))
      (fderiv ℝ (fun z : 𝔼 => 𝔈 (twistFund M z)) (𝔢 ζ - Y)) (𝔢 ζ - Y) :=
    (((contDiffOn_coord_twistFund M).contDiffAt (isOpen_compl_singleton.mem_nhds hz))
      |>.differentiableAt (by simp)).hasFDerivAt
  set L : 𝔼 × 𝔼₂ →L[ℝ] 𝔼 :=
    (𝔢).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ 𝔼 𝔼₂) -
      ContinuousLinearMap.fst ℝ 𝔼 𝔼₂
  have hL : HasFDerivAt (fun p : 𝔼 × 𝔼₂ => 𝔢 p.2 - p.1) L (Y, ζ) := L.hasFDerivAt
  have h := (hG.comp (Y, ζ) hL).fderiv
  rw [show twistKer M = (fun z : 𝔼 => 𝔈 (twistFund M z)) ∘ fun p : 𝔼 × 𝔼₂ => 𝔢 p.2 - p.1
    from rfl, h]
  simp [L]

/-- **`∂_K C_{M,N}[u]`** off `∂Γ`: `∂_K C_{M,N}[u](Y) = −∫ (∂_K E_M)(X − Y) ν_N(X) u(X) dS(X)`,
for `u` continuous on `∂Γ`. -/
theorem coord_twistDirac_twistCauchy (K M N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    𝔈 (twistDirac K (twistCauchy D M N u) Y) = -∫ ζ, 𝔈 (twistDirac K (twistFund M) (𝔢 ζ - Y) *
      twistNormal D N ζ * u ζ) ∂D.surfaceMeasure := by
  have hU := (isClosed_domainBoundary D).isOpen_compl
  obtain ⟨hint, hD⟩ := hasFDerivAt_integral_clm_apply isOpen_twistW (contDiffOn_twistKer M)
    D.isCompact_boundary (integrable_twistWt N hu) (fun ζ hζ => indicator_of_notMem hζ _) (𝕄)
    hU (fun _ hY _ hζ => mem_twistW hY hζ) hY
  rw [← coord_twistCauchy] at hD
  set Φ : (𝔼 →L[ℝ] EuclideanCliffordCoordinates (n + 1)) →L[ℝ]
      EuclideanCliffordCoordinates (n + 1) :=
    ∑ b, (𝕄 (𝔈 (twistGen K b))).comp (ContinuousLinearMap.apply ℝ _ (standardBasisVector b))
  have hΦ : 𝔈 (twistDirac K (twistCauchy D M N u) Y) = Φ (fderiv ℝ
      (cliffordCoordinates (twistCauchy D M N u)) Y) := by
    rw [twistDirac, map_sum]
    simp only [Φ, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← cliffordMulCoord_apply, ← cliffordCoordinates_apply,
      cliffordCoordinates_smoothPartial_apply b _ Y hD.differentiableAt]
  rw [hΦ, hD.fderiv, ← Φ.integral_comp_comm hint, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  have hz : 𝔢 ζ - Y ≠ 0 := mem_twistW hY hζ
  simp only [Φ, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.inl_apply, fderiv_twistKer M hz, twistWt, indicator_of_mem hζ]
  have e : -𝔈 (twistDirac K (twistFund M) (𝔢 ζ - Y) * twistNormal D N ζ * u ζ) =
      -𝕄 (𝔈 (twistDirac K (twistFund M) (𝔢 ζ - Y))) (𝔈 (twistNormal D N ζ * u ζ)) := by
    rw [mul_assoc, cliffordMulCoord_apply]
  rw [e, coord_twistDirac_twistFund K M hz, map_sum, sum_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_neg, neg_apply, map_neg, mulCoord_assoc]

/-- **[ABBDeSS13, Lemma 1 (i)]**: `∂_M C_{M,N}[u] = 0` off `∂Γ` for `MᵀM = 1`. -/
theorem twistDirac_twistCauchy_self {M : 𝕄at} (hM : M.transpose * M = 1) (N : 𝕄at)
    {u : 𝔼₂ → 𝔸} (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) : twistDirac M (twistCauchy D M N u) Y = 0 := by
  apply (𝔈).injective
  rw [coord_twistDirac_twistCauchy M M N hu hY, map_zero, neg_eq_zero]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  rw [twistDirac_twistFund_self hM (mem_twistW hY hζ), zero_mul, zero_mul, map_zero]

private theorem integrable_twistDirac_kernel (K M N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    Integrable (fun ζ => 𝔈 (twistDirac K (twistFund M) (𝔢 ζ - Y) * twistNormal D N ζ * u ζ))
      D.surfaceMeasure := by
  have hk : ContinuousOn (fun ζ : 𝔼₂ => 𝔈 (twistDirac K (twistFund M) (𝔢 ζ - Y)))
      D.boundary :=
    (continuousOn_coord_twistDirac_twistFund K M).comp (by fun_prop)
      fun ζ hζ => mem_twistW hY hζ
  refine (integrable_bilinear_surfaceMeasure D (𝕄) hk (integrable_twistWt N hu)).congr ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  simp only [twistWt, indicator_of_mem hζ, cliffordMulCoord_apply, mul_assoc]

/-- **[ABBDeSS13, Lemma 1 (ii)]**: `∂_K C_{M,N}[u] + ∂_M C_{K,N}[u] = 0` off `∂Γ` for
`MᵀK + KᵀM = 0`. -/
theorem twistDirac_twistCauchy_add {K M : 𝕄at} (h : M.transpose * K + K.transpose * M = 0)
    (N : 𝕄at) {u : 𝔼₂ → 𝔸} (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    twistDirac K (twistCauchy D M N u) Y + twistDirac M (twistCauchy D K N u) Y = 0 := by
  apply (𝔈).injective
  rw [map_add, coord_twistDirac_twistCauchy K M N hu hY,
    coord_twistDirac_twistCauchy M K N hu hY, ← neg_add,
    ← integral_add (integrable_twistDirac_kernel K M N hu hY)
      (integrable_twistDirac_kernel M K N hu hY), map_zero, neg_eq_zero]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  rw [← map_add, ← add_mul, ← add_mul, twistDirac_twistFund_add h (mem_twistW hY hζ), zero_mul,
    zero_mul, map_zero]

end Derivative

/-! ## Boundary values, principal values and the Hilbert transform -/

section Rotated

variable {D : SmoothDomain (n + 1)} {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {s : spinGroup (euclideanQuadraticForm (n + 1))}

private theorem spinAd_symm_integral (F : 𝔼₂ → 𝔸) (μ : Measure 𝔼₂) :
    spinAd s ((𝔈).symm (∫ ζ, 𝔈 (F ζ) ∂μ)) = (𝔈).symm (∫ ζ, 𝔈 (spinAd s (F ζ)) ∂μ) := by
  apply (𝔈).injective
  rw [LinearEquiv.apply_symm_apply, ← spinAdCoord_apply, LinearEquiv.apply_symm_apply,
    ← (spinAdCoord s).integral_comp_comm]
  simp only [spinAdCoord_apply]

/-- `C_{P,P} = C_s` for the spin lift `s` of `P`. -/
theorem twistCauchy_eq_rotCauchy (hs : ∀ v : Fin (n + 1) → ℝ, spinAd s (ι v) = twistVec P v)
    (u : 𝔼₂ → 𝔸) (Y : 𝔼) : twistCauchy D P P u Y = rotCauchy D s u Y := by
  simp only [twistCauchy, rotCauchy, twistFund_eq_rotFundamentalSolution hs,
    twistNormal_eq_rotNormal hs]

/-- `C_{P,N}[u] = s C[s̄ w s] s̄`, `w = −ν_P ν_N u`, for the spin lift `s` of `P`. -/
private theorem twistCauchy_eq_spinAd (hs : ∀ v : Fin (n + 1) → ℝ, spinAd s (ι v) = twistVec P v)
    (hP : P.transpose * P = 1) (N : 𝕄at) (u : 𝔼₂ → 𝔸) (Y : 𝔼) :
    twistCauchy D P N u Y = spinAd s (hypersurfaceCauchy D
      (fun ζ => spinAd (star s) (twistDensity D P N u ζ)) Y) := by
  rw [twistCauchy_eq_twistCauchy_self hP, twistCauchy_eq_rotCauchy hs, rotCauchy_eq]

private theorem twistCauchyTrunc_eq_spinAd
    (hs : ∀ v : Fin (n + 1) → ℝ, spinAd s (ι v) = twistVec P v) (hP : P.transpose * P = 1)
    (N : 𝕄at) (u : 𝔼₂ → 𝔸) (ξ : 𝔼₂) (ε : ℝ) :
    twistCauchyTrunc D P N u ξ ε = spinAd s (hypersurfaceCauchyTrunc D
      (fun ζ => spinAd (star s) (twistDensity D P N u ζ)) ξ ε) := by
  rw [twistCauchyTrunc_eq_self hP, hypersurfaceCauchyTrunc, spinAd_symm_integral, twistCauchyTrunc]
  simp only [← rotKernel_eq, twistFund_eq_rotFundamentalSolution hs, twistNormal_eq_rotNormal hs]

/-- `H_{P,N}[u] = H_s[w] = s H[s̄ w s] s̄`, `w = −ν_P ν_N u`, for the spin lift `s` of `P`. -/
theorem twistHilbert_eq_rotHilbert (hs : ∀ v : Fin (n + 1) → ℝ, spinAd s (ι v) = twistVec P v)
    (N : 𝕄at) (u : 𝔼₂ → 𝔸) (ξ : 𝔼₂) :
    twistHilbert D P N u ξ = rotHilbert D s (twistDensity D P N u) ξ := by
  rw [rotHilbert, hypersurfaceHilbert, map_add, spinAd_spinAd_star, map_smul, spinAd_symm_integral,
    twistHilbert]
  simp only [← map_sub, ← rotKernel_eq, twistFund_eq_rotFundamentalSolution hs,
    twistNormal_eq_rotNormal hs]

variable (hs : ∀ v : Fin (n + 1) → ℝ,
    spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) v) = twistVec P v)
  (hP : P.transpose * P = 1) (hn : 2 ≤ n + 1) {ν L : ℝ≥0} (hν : 0 < ν)
include hs hP hn hν

omit hs hP hn in
private theorem holderOnWith_spinAd_twistDensity (hν1 : ν ≤ 1) (N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    ∃ L', HolderOnWith L' ν (fun ζ => 𝔈 (spinAd (star s) (twistDensity D P N u ζ))) D.boundary := by
  obtain ⟨L', hL'⟩ := exists_holderOnWith_twistDensity (D := D) P N hν hν1 hu
  exact ⟨_, holderOnWith_spinAd (star s) hL'⟩

/-- **The principal value** [ABBDeSS13, Lemma 2]: for a `ν`-Hölder density,
`2 ∫_{|X − U| > ε} E_P(X − U) ν_N(X) u(X) dS(X) → H_{P,N}[u](U)`, `U ∈ ∂Γ`. -/
theorem tendsto_two_smul_twistCauchyTrunc (hν1 : ν ≤ 1) (N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 : ℝ) • 𝔈 (twistCauchyTrunc D P N u ξ ε)) (𝓝[>] 0)
      (𝓝 (𝔈 (twistHilbert D P N u ξ))) := by
  obtain ⟨L', hL'⟩ := holderOnWith_spinAd_twistDensity hν hν1 N hu
  have h := ((spinAdCoord s).continuous.tendsto _).comp
    (tendsto_two_smul_hypersurfaceCauchyTrunc_of_holderOnWith D hn hν hν1 hL' hξ)
  rw [twistHilbert_eq_rotHilbert hs, rotHilbert, ← spinAdCoord_apply]
  refine h.congr fun ε => ?_
  simp only [Function.comp_apply, map_smul, spinAdCoord_apply, twistCauchyTrunc_eq_spinAd hs hP]

/-- **The Plemelj–Sokhotski formula from inside** [ABBDeSS13, Lemma 2]: for a `ν`-Hölder density,
`C_{P,N}[u](Y) → −½ ν_P ν_N u(U) + ½ H_{P,N}[u](U)` as `Y → U ∈ ∂Γ` in `Γ⁺`. -/
theorem tendsto_twistCauchy_domainInner (hν1 : ν ≤ 1) (N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (twistCauchy D P N u)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (𝔈 ((2 : ℝ)⁻¹ • twistDensity D P N u ξ + (2 : ℝ)⁻¹ • twistHilbert D P N u ξ))) := by
  obtain ⟨L', hL'⟩ := exists_holderOnWith_twistDensity (D := D) P N hν hν1 hu
  have h := tendsto_rotCauchy_domainInner_of_holderOnWith s hn hν hν1 hL' hξ
  rw [twistHilbert_eq_rotHilbert hs]
  refine h.congr fun Y => ?_
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply, twistCauchy_eq_twistCauchy_self hP,
    twistCauchy_eq_rotCauchy hs]

/-- **The Plemelj–Sokhotski formula from outside** [ABBDeSS13, Lemma 2]:
`C_{P,N}[u](Y) → ½ ν_P ν_N u(U) + ½ H_{P,N}[u](U)` as `Y → U ∈ ∂Γ` in `Γ⁻`. -/
theorem tendsto_twistCauchy_domainOuter (hν1 : ν ≤ 1) (N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (twistCauchy D P N u)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (𝔈 (-((2 : ℝ)⁻¹ • twistDensity D P N u ξ) + (2 : ℝ)⁻¹ • twistHilbert D P N u ξ))) := by
  obtain ⟨L', hL'⟩ := exists_holderOnWith_twistDensity (D := D) P N hν hν1 hu
  have h := tendsto_rotCauchy_domainOuter_of_holderOnWith s hn hν hν1 hL' hξ
  rw [twistHilbert_eq_rotHilbert hs]
  refine h.congr fun Y => ?_
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply, twistCauchy_eq_twistCauchy_self hP,
    twistCauchy_eq_rotCauchy hs]

/-- **The interior normal boundary value in `L²(∂Γ)`** of `C_{P,N}[u]`, `u` `ν`-Hölder. -/
theorem hasInnerBoundaryValue_twistCauchy (hν1 : ν ≤ 1) (N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    HasInnerBoundaryValue D (twistCauchy D P N u) (boundaryL2 D fun ξ =>
      (2 : ℝ)⁻¹ • twistDensity D P N u ξ + (2 : ℝ)⁻¹ • twistHilbert D P N u ξ) := by
  obtain ⟨L', hL'⟩ := exists_holderOnWith_twistDensity (D := D) P N hν hν1 hu
  have h := hasInnerBoundaryValue_rotCauchy_of_holderOnWith s hn hν hν1 hL'
  have e : twistCauchy D P N u = rotCauchy D s (twistDensity D P N u) := funext fun Y => by
    rw [twistCauchy_eq_twistCauchy_self hP, twistCauchy_eq_rotCauchy hs]
  simp only [e, twistHilbert_eq_rotHilbert hs]
  exact h

/-- **The exterior normal boundary value in `L²(∂Γ)`** of `C_{P,N}[u]`, `u` `ν`-Hölder. -/
theorem hasOuterBoundaryValue_twistCauchy (hν1 : ν ≤ 1) (N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    HasOuterBoundaryValue D (twistCauchy D P N u) (boundaryL2 D fun ξ =>
      -((2 : ℝ)⁻¹ • twistDensity D P N u ξ) + (2 : ℝ)⁻¹ • twistHilbert D P N u ξ) := by
  obtain ⟨L', hL'⟩ := exists_holderOnWith_twistDensity (D := D) P N hν hν1 hu
  have h := hasOuterBoundaryValue_rotCauchy_of_holderOnWith s hn hν hν1 hL'
  have e : twistCauchy D P N u = rotCauchy D s (twistDensity D P N u) := funext fun Y => by
    rw [twistCauchy_eq_twistCauchy_self hP, twistCauchy_eq_rotCauchy hs]
  simp only [e, twistHilbert_eq_rotHilbert hs]
  exact h

omit hν in
/-- **`C_{P,N}[u]` vanishes at infinity**, for `u` continuous on `∂Γ`. -/
theorem tendsto_twistCauchy_cocompact (N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) :
    Tendsto (cliffordCoordinates (twistCauchy D P N u)) (cocompact _) (𝓝 0) := by
  have hw : ContinuousOn (fun ζ => 𝔈 (spinAd (star s) (twistDensity D P N u ζ))) D.boundary := by
    have hc : ContinuousOn (fun ζ => 𝔈 (twistDensity D P N u ζ)) D.boundary := by
      have e : ∀ ζ, 𝔈 (twistDensity D P N u ζ) =
          -𝕄 (𝕄 (𝔈 (twistNormal D P ζ)) (𝔈 (twistNormal D N ζ))) (𝔈 (u ζ)) := fun ζ => by
        rw [twistDensity, map_neg, cliffordMulCoord_apply, cliffordMulCoord_apply]
      have h1 : ContinuousOn (fun ζ => 𝕄 (𝔈 (twistNormal D P ζ))) D.boundary :=
        (𝕄).continuous.comp_continuousOn (continuousOn_coord_twistNormal D P)
      have h2 := (𝕄).continuous.comp_continuousOn
        (h1.clm_apply (continuousOn_coord_twistNormal (D := D) N))
      exact ((h2.clm_apply hu).neg).congr fun ζ _ => e ζ
    refine ((spinAdCoord (star s)).continuous.comp_continuousOn hc).congr fun ζ _ => ?_
    simp [spinAdCoord_apply]
  have h := ((spinAdCoord s).continuous.tendsto 0).comp
    (tendsto_hypersurfaceCauchy_cocompact D hn (D.integrable_of_continuousOn hw))
  rw [map_zero] at h
  refine h.congr fun Y => ?_
  simp only [Function.comp_apply, cliffordCoordinates_apply, twistCauchy_eq_spinAd hs hP,
    spinAdCoord_apply]

end Rotated

/-! ## Linearity, the involution and monogenicity -/

section Involution

variable {D : SmoothDomain (n + 1)} {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {s : spinGroup (euclideanQuadraticForm (n + 1))}

/-- `H_s[u](U)` depends only on the values of `u` on `∂Γ`. -/
private theorem rotHilbert_congr {u v : 𝔼₂ → 𝔸} (h : ∀ ζ ∈ D.boundary, u ζ = v ζ) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) : rotHilbert D s u ξ = rotHilbert D s v ξ := by
  rw [rotHilbert, rotHilbert, hypersurfaceHilbert, hypersurfaceHilbert, h ξ hξ]
  congr 4
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  rw [h ζ hζ]

/-- `w = −ν_P ν_N u` is additive in `u`. -/
private theorem twistDensity_add (M N : 𝕄at) (u v : 𝔼₂ → 𝔸) (ζ : 𝔼₂) :
    twistDensity D M N (fun ζ => u ζ + v ζ) ζ = twistDensity D M N u ζ + twistDensity D M N v ζ := by
  simp only [twistDensity, mul_add, neg_add]

/-- `w = −ν_P ν_N u` is real homogeneous in `u`. -/
private theorem twistDensity_smul (M N : 𝕄at) (c : ℝ) (u : 𝔼₂ → 𝔸) (ζ : 𝔼₂) :
    twistDensity D M N (fun ζ => c • u ζ) ζ = c • twistDensity D M N u ζ := by
  simp only [twistDensity, mul_smul_comm, smul_neg]

variable (hs : ∀ v : Fin (n + 1) → ℝ,
    spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) v) = twistVec P v)
  (hP : P.transpose * P = 1) (hn : 2 ≤ n + 1) {ν : ℝ≥0} (hν : 0 < ν)
include hs hP hn hν

omit hP in
/-- **`H_{P,N}` is additive on `ν`-Hölder densities**, on `∂Γ`. -/
theorem twistHilbert_add (hν1 : ν ≤ 1) (N : 𝕄at) {u v : 𝔼₂ → 𝔸} {L₁ L₂ : ℝ≥0}
    (hu : HolderOnWith L₁ ν (fun ζ => 𝔈 (u ζ)) D.boundary)
    (hv : HolderOnWith L₂ ν (fun ζ => 𝔈 (v ζ)) D.boundary) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    twistHilbert D P N (fun ζ => u ζ + v ζ) ξ = twistHilbert D P N u ξ + twistHilbert D P N v ξ := by
  obtain ⟨L₁', h₁⟩ := exists_holderOnWith_twistDensity (D := D) P N hν hν1 hu
  obtain ⟨L₂', h₂⟩ := exists_holderOnWith_twistDensity (D := D) P N hν hν1 hv
  simp only [twistHilbert_eq_rotHilbert hs, rotHilbert, twistDensity_add, map_add]
  rw [hypersurfaceHilbert_add_of_holderOnWith D hn hν hν1 (holderOnWith_spinAd (star s) h₁)
    (holderOnWith_spinAd (star s) h₂) hξ, map_add]

omit hs hP hn hν in
/-- **`H_{P,N}` is real homogeneous.** -/
theorem twistHilbert_smul (N : 𝕄at) (c : ℝ) (u : 𝔼₂ → 𝔸) (ξ : 𝔼₂) :
    twistHilbert D P N (fun ζ => c • u ζ) ξ = c • twistHilbert D P N u ξ := by
  simp only [twistHilbert, twistDensity_smul, ← smul_sub, map_smul, mul_smul_comm,
    integral_smul, smul_add]
  rw [smul_comm c (2 : ℝ)]

/-- **`H_{P,P}` is an involution** on `ν`-Hölder densities, `0 < ν < 1`: `H_{P,P}² = I` on `∂Γ`. -/
theorem twistHilbert_twistHilbert (hν1 : ν < 1) {u : 𝔼₂ → 𝔸} {L : ℝ≥0}
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    twistHilbert D P P (twistHilbert D P P u) ξ = u ξ := by
  have e : ∀ {v : 𝔼₂ → 𝔸} {η : 𝔼₂}, η ∈ D.boundary →
      twistHilbert D P P v η = rotHilbert D s v η := fun {v η} hη => by
    rw [twistHilbert_eq_rotHilbert hs]
    exact rotHilbert_congr (fun ζ hζ => twistDensity_self hP v hζ) hη
  rw [e hξ, rotHilbert_congr (fun ζ hζ => e hζ) hξ]
  exact rotHilbert_rotHilbert_of_holderOnWith s hn hν hν1 hu ξ hξ

end Involution

section Monogenic

variable {D : SmoothDomain (n + 1)} {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {s : spinGroup (euclideanQuadraticForm (n + 1))}

/-- **`∂_P`-monogenic functions are rotated monogenic ones**: if `F` is smooth on an open `Ω` with
`∂_P F = 0` there, `s̄ F s` is monogenic on `Ω`, `s` the spin lift of `P`. -/
theorem smoothMonogenicOnNhd_spinAd_of_twistDirac
    (hs : ∀ v : Fin (n + 1) → ℝ,
      spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) v) = twistVec P v)
    {F : 𝔼 → 𝔸} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ (cliffordCoordinates F) Ω)
    (hD : ∀ x ∈ Ω, twistDirac P F x = 0) :
    SmoothMonogenicOnNhd (fun x => spinAd (star s) (F x)) Ω := by
  rw [smoothMonogenicOnNhd_iff_of_isOpen hΩ]
  have hc : CliffordSmoothOn (fun x => spinAd (star s) (F x)) Ω := by
    have h := (spinAdCoord (star s)).contDiff.comp_contDiffOn hF
    refine h.congr fun x _ => ?_
    simp [cliffordCoordinates_apply, spinAdCoord_apply]
  refine ⟨hc, fun x hx => ?_⟩
  have hd : DifferentiableAt ℝ (cliffordCoordinates F) x :=
    (hF.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have h := twistDirac_eq_rotDirac hs hd
  rw [hD x hx, rotDirac] at h
  have := congrArg (spinAd (star s)) h
  rwa [spinAd_star_spinAd, map_zero, eq_comm] at this

end Monogenic

/-! ## Linearity in the matrices -/

section MatrixLinear

variable {D : SmoothDomain (n + 1)}

theorem twistGen_add (M M' : 𝕄at) (b : Fin (n + 1)) :
    twistGen (M + M') b = twistGen M b + twistGen M' b := by
  rw [twistGen, twistGen, twistGen, ← map_add]
  rfl

theorem twistGen_smul (c : ℝ) (M : 𝕄at) (b : Fin (n + 1)) :
    twistGen (c • M) b = c • twistGen M b := by
  rw [twistGen, twistGen, ← map_smul]
  rfl

private theorem twistFund_add (M M' : 𝕄at) (z : 𝔼) :
    twistFund (M + M') z = twistFund M z + twistFund M' z := by
  simp only [twistFund, twistGen_add, smul_add, Finset.sum_add_distrib]

private theorem twistFund_smul (c : ℝ) (M : 𝕄at) (z : 𝔼) :
    twistFund (c • M) z = c • twistFund M z := by
  simp only [twistFund, twistGen_smul, Finset.smul_sum, smul_comm c]

private theorem twistNormal_add (M M' : 𝕄at) (ζ : 𝔼₂) :
    twistNormal D (M + M') ζ = twistNormal D M ζ + twistNormal D M' ζ := by
  simp only [twistNormal, twistVec, Matrix.add_mulVec, map_add]

private theorem twistNormal_smul (c : ℝ) (M : 𝕄at) (ζ : 𝔼₂) :
    twistNormal D (c • M) ζ = c • twistNormal D M ζ := by
  simp only [twistNormal, twistVec, Matrix.smul_mulVec, map_smul]

private theorem integrable_twistCauchy_integrand (M N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    Integrable (fun ζ => 𝔈 (twistFund M (𝔢 ζ - Y) * twistNormal D N ζ * u ζ))
      D.surfaceMeasure := by
  have hk : ContinuousOn (fun ζ : 𝔼₂ => 𝔈 (twistFund M (𝔢 ζ - Y))) D.boundary :=
    (contDiffOn_coord_twistFund M).continuousOn.comp (by fun_prop) fun ζ hζ => mem_twistW hY hζ
  refine (integrable_bilinear_surfaceMeasure D (𝕄) hk (integrable_twistWt N hu)).congr ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  simp only [twistWt, indicator_of_mem hζ, cliffordMulCoord_apply, mul_assoc]

/-- `C_{M+M',N} = C_{M,N} + C_{M',N}` off `∂Γ`. -/
theorem twistCauchy_add_left (M M' N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    twistCauchy D (M + M') N u Y = twistCauchy D M N u Y + twistCauchy D M' N u Y := by
  simp only [twistCauchy, twistFund_add, add_mul, map_add]
  rw [integral_add (integrable_twistCauchy_integrand M N hu hY)
    (integrable_twistCauchy_integrand M' N hu hY), map_add]

/-- `C_{M,N+N'} = C_{M,N} + C_{M,N'}` off `∂Γ`. -/
theorem twistCauchy_add_right (M N N' : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    twistCauchy D M (N + N') u Y = twistCauchy D M N u Y + twistCauchy D M N' u Y := by
  simp only [twistCauchy, twistNormal_add, mul_add, add_mul, map_add]
  rw [integral_add (integrable_twistCauchy_integrand M N hu hY)
    (integrable_twistCauchy_integrand M N' hu hY), map_add]

/-- `C_{cM,N} = c C_{M,N}`. -/
theorem twistCauchy_smul_left (c : ℝ) (M N : 𝕄at) (u : 𝔼₂ → 𝔸) (Y : 𝔼) :
    twistCauchy D (c • M) N u Y = c • twistCauchy D M N u Y := by
  simp only [twistCauchy, twistFund_smul, smul_mul_assoc, map_smul, integral_smul]

/-- `C_{M,cN} = c C_{M,N}`. -/
theorem twistCauchy_smul_right (c : ℝ) (M N : 𝕄at) (u : 𝔼₂ → 𝔸) (Y : 𝔼) :
    twistCauchy D M (c • N) u Y = c • twistCauchy D M N u Y := by
  simp only [twistCauchy, twistNormal_smul, mul_smul_comm, smul_mul_assoc, map_smul,
    integral_smul]

end MatrixLinear

/-! ## Privalov's theorem for the twisted Hilbert transforms -/

section Privalov

variable {D : SmoothDomain (n + 1)}

/-- **`u ↦ −ν_M ν_N u` is bounded on `C^{0,ν}(∂Γ)`**: a density `ν`-Hölder with constant `L` and
bounded by `M₀` goes to one `ν`-Hölder with constant `K(M₀ + L)` and bounded by `K M₀`. -/
private theorem exists_holderBound_twistDensity (M N : 𝕄at) {ν : ℝ≥0} (hν1 : ν ≤ 1) :
    ∃ K : ℝ≥0, ∀ (u : 𝔼₂ → 𝔸) (L : ℝ≥0) (M₀ : ℝ), 0 ≤ M₀ →
      HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary → (∀ ζ ∈ D.boundary, ‖𝔈 (u ζ)‖ ≤ M₀) →
      HolderOnWith (K * (M₀.toNNReal + L)) ν (fun ζ => 𝔈 (twistDensity D M N u ζ)) D.boundary ∧
        ∀ ζ ∈ D.boundary, ‖𝔈 (twistDensity D M N u ζ)‖ ≤ K * M₀ := by
  obtain ⟨LM, hLM⟩ := exists_lipschitzOnWith_coord_twistNormal (D := D) M
  obtain ⟨LN, hLN⟩ := exists_lipschitzOnWith_coord_twistNormal (D := D) N
  obtain ⟨CM, hCM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn
    (continuousOn_coord_twistNormal (D := D) M)
  obtain ⟨CN, hCN⟩ := D.isCompact_boundary.exists_bound_of_continuousOn
    (continuousOn_coord_twistNormal (D := D) N)
  obtain ⟨LP, hLP⟩ := exists_lipschitzOnWith_bilin (𝕄) hLM hLN hCM hCN
  obtain ⟨CP, hCP⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hLP.continuousOn
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 D.isCompact_boundary.isBounded
  set R' := |R| ^ (1 - (ν : ℝ))
  have hR' : 0 ≤ R' := by positivity
  have hB : 0 ≤ ‖𝕄‖ := norm_nonneg (𝕄)
  have hLP0 : (0 : ℝ) ≤ LP := LP.2
  refine ⟨Real.toNNReal (‖𝕄‖ * (LP * R' + |CP|)), fun u L M₀ hM₀ hu huM => ⟨?_, fun ζ hζ => ?_⟩⟩
  · have hL₁ := holderOnWith_bilin (𝕄) hν1 hLP hu hCP huM hR
    refine (holderOnWith_of_dist_le (C := Real.toNNReal (‖𝕄‖ * (LP * R' * |M₀| + |CP| * L)))
      fun x hx y hy => ?_).mono_const ?_
    · have e : ∀ ζ, 𝔈 (twistDensity D M N u ζ) =
          -𝕄 (𝕄 (𝔈 (twistNormal D M ζ)) (𝔈 (twistNormal D N ζ))) (𝔈 (u ζ)) := fun ζ => by
        rw [twistDensity, map_neg, cliffordMulCoord_apply, cliffordMulCoord_apply]
      rw [e, e, dist_neg_neg]
      exact hL₁.dist_le hx hy
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_mul,
        Real.coe_toNNReal _ (by positivity), NNReal.coe_add, Real.coe_toNNReal _ hM₀,
        abs_of_nonneg hM₀]
      have hL : (0 : ℝ) ≤ L := L.2
      have := abs_nonneg CP
      nlinarith [mul_nonneg hB (mul_nonneg (mul_nonneg hLP0 hR') hL),
        mul_nonneg hB (mul_nonneg this hM₀)]
  · rw [twistDensity, map_neg, norm_neg, ← cliffordMulCoord_apply, ← cliffordMulCoord_apply,
      Real.coe_toNNReal _ (by positivity)]
    refine (((𝕄).le_opNorm₂ _ _)).trans ?_
    have h1 := (hCP ζ hζ).trans (le_abs_self CP)
    have h2 := huM ζ hζ
    calc ‖𝕄‖ * ‖𝕄 (𝔈 (twistNormal D M ζ)) (𝔈 (twistNormal D N ζ))‖ * ‖𝔈 (u ζ)‖
        ≤ ‖𝕄‖ * |CP| * M₀ := by gcongr
      _ ≤ ‖𝕄‖ * (LP * R' + |CP|) * M₀ := by gcongr; nlinarith [mul_nonneg hLP0 hR']

/-- **Privalov's theorem for `H_{P,N}`** [ABBDeSS13, proof of Theorem 4 (i)], `0 < ν < 1`, `s`
the spin lift of `P`: a density `ν`-Hölder with constant `L` and bounded by `M₀` on `∂Γ` goes to
one `ν`-Hölder with constant `C(M₀ + L)` and bounded by `C(M₀ + L)`. -/
theorem exists_holderBound_twistHilbert {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {s : spinGroup (euclideanQuadraticForm (n + 1))}
    (hs : ∀ v : Fin (n + 1) → ℝ,
      spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) v) = twistVec P v)
    (hn : 2 ≤ n + 1) (N : 𝕄at) {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ C : ℝ≥0, ∀ (u : 𝔼₂ → 𝔸) (L : ℝ≥0) (M₀ : ℝ), 0 ≤ M₀ →
      HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary → (∀ ζ ∈ D.boundary, ‖𝔈 (u ζ)‖ ≤ M₀) →
      HolderOnWith (C * (M₀.toNNReal + L)) ν (fun ξ => 𝔈 (twistHilbert D P N u ξ)) D.boundary ∧
        ∀ ξ ∈ D.boundary, ‖𝔈 (twistHilbert D P N u ξ)‖ ≤ C * (M₀ + L) := by
  obtain ⟨K, hK⟩ := exists_holderBound_twistDensity (D := D) P N hν1.le
  obtain ⟨C₀, hC₀⟩ := exists_holderOnWith_hypersurfaceHilbert D hn hν hν1
  set Φ₁ := (spinAdCoord (star s)).toContinuousLinearMap
  set Φ₂ := (spinAdCoord s).toContinuousLinearMap
  refine ⟨‖Φ₂‖₊ * ‖Φ₁‖₊ * K * (1 + C₀), fun u L M₀ hM₀ hu huM => ?_⟩
  obtain ⟨hw, hwM⟩ := hK u L M₀ hM₀ hu huM
  set L₀ : ℝ≥0 := K * (M₀.toNNReal + L)
  have hw' : HolderOnWith (‖Φ₁‖₊ * L₀) ν
      (fun ζ => 𝔈 (spinAd (star s) (twistDensity D P N u ζ))) D.boundary :=
    holderOnWith_of_dist_le fun x hx y hy => by
      rw [dist_eq_norm, ← spinAdCoord_apply, ← spinAdCoord_apply, ← map_sub, NNReal.coe_mul,
        coe_nnNorm, mul_assoc]
      exact (Φ₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (by rw [← dist_eq_norm]; exact hw.dist_le hx hy) (norm_nonneg _))
  have hwM' : ∀ ζ ∈ D.boundary, ‖𝔈 (spinAd (star s) (twistDensity D P N u ζ))‖ ≤
      ‖Φ₁‖ * (K * M₀) := fun ζ hζ => by
    rw [← spinAdCoord_apply]
    exact (Φ₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hwM ζ hζ) (norm_nonneg _))
  obtain ⟨h1, h2⟩ := hC₀ _ _ _ hw' hwM'
  have e : ∀ ξ, 𝔈 (twistHilbert D P N u ξ) = Φ₂ (𝔈 (hypersurfaceHilbert D
      (fun ζ => spinAd (star s) (twistDensity D P N u ζ)) ξ)) := fun ξ => by
    simp only [twistHilbert_eq_rotHilbert hs, rotHilbert, Φ₂, ContinuousLinearEquiv.coe_coe,
      spinAdCoord_apply]
  simp only [e]
  have hC0 : (0 : ℝ) ≤ C₀ := C₀.2
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hL : (0 : ℝ) ≤ L := L.2
  have n₁ : 0 ≤ ‖Φ₁‖ := norm_nonneg _
  have n₂ : 0 ≤ ‖Φ₂‖ := norm_nonneg _
  refine ⟨holderOnWith_of_dist_le fun x hx y hy => ?_, fun ξ hξ => ?_⟩
  · rw [dist_eq_norm, ← map_sub]
    refine (Φ₂.le_opNorm _).trans ?_
    rw [← dist_eq_norm]
    have h3 := h1.dist_le hx hy
    have hd : 0 ≤ dist x y ^ (ν : ℝ) := by positivity
    simp only [L₀, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnNorm,
      Real.coe_toNNReal _ hM₀] at h3 ⊢
    calc ‖Φ₂‖ * dist _ _ ≤ ‖Φ₂‖ * (C₀ * (‖Φ₁‖ * (K * (M₀ + L))) * dist x y ^ (ν : ℝ)) := by
          gcongr
      _ ≤ ‖Φ₂‖ * ‖Φ₁‖ * K * (1 + C₀) * (M₀ + L) * dist x y ^ (ν : ℝ) := by
          have : 0 ≤ ‖Φ₂‖ * ‖Φ₁‖ * K * (M₀ + L) * dist x y ^ (ν : ℝ) := by positivity
          nlinarith
  · have h3 := h2 ξ hξ
    have h4 := Φ₂.le_opNorm (𝔈 (hypersurfaceHilbert D
      (fun ζ => spinAd (star s) (twistDensity D P N u ζ)) ξ))
    simp only [L₀, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnNorm,
      Real.coe_toNNReal _ hM₀] at h3 ⊢
    calc _ ≤ ‖Φ₂‖ * (‖Φ₁‖ * (K * M₀) + C₀ * (‖Φ₁‖ * (K * (M₀ + L)))) :=
          h4.trans (mul_le_mul_of_nonneg_left h3 n₂)
      _ ≤ ‖Φ₂‖ * ‖Φ₁‖ * K * (1 + C₀) * (M₀ + L) := by
          have : 0 ≤ ‖Φ₂‖ * ‖Φ₁‖ * K := by positivity
          nlinarith [mul_nonneg this hL, mul_nonneg (mul_nonneg this hC0) hM₀,
            mul_nonneg (mul_nonneg this hC0) hL, mul_nonneg this hM₀]

end Privalov

end CliffordAnalysis
