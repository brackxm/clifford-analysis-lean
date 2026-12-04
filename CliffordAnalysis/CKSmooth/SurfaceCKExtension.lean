/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.CauchyKowalevskiLinear
public import ClassicalAnalysis.SmoothDomain.AnalyticHypersurface
public import CliffordAnalysis.CKSmooth.Classical
public import CliffordAnalysis.CKSmooth.GeneralizedCKExtension
public import CliffordAnalysis.Smooth.ParavectorInverse
public import CliffordAnalysis.Spherical.CauchyKernel

/-!
# The Cauchy–Kowalewski extension from an analytic surface

[BDS84, §7, Theorem 4, pp. 64–65]. Let `S ⊆ ℝ^{n+1} = ℝ × ℝⁿ` be an analytic surface with unit
normal `N` (`IsAnalyticSurface`) and `g` an `A`-valued function analytic on `S`
(`IsSurfaceAnalytic`, in the coordinates of `A = Cl_{0,n}`). Then `g` has a unique left
monogenic extension `f` (`(∂₀ + D) f = 0`, `SmoothCKMonogenicOnNhd`) to a maximal normal open
neighbourhood of `S` (`IsNormalNhd`, [BDS84, Definition 5]).

**The operator in a chart.** Near `p ∈ S = {φ = 0}` the chart `Ψ(x) = (L(x − p), φ(x))`
(`exists_straightening`) makes `S` the hyperplane `t = 0`. For `f = u ∘ Ψ` (in coordinates),
`(∂₀ + D) f(x) = ∑ₖ cₖ ∂_{yₖ} u + a(x) ∂_t u` (`ckDiracOfDeriv_comp_chart`), with the constant
paravectors `cₖ` (`ckChartCoeff`) and the paravector `a(x) = ∂₀φ + ∑ⱼ eⱼ ∂ⱼφ` (`ckGradCl`), whose
conjugate gives `ā a = |∇φ|²` (`ckGradClConj_mul_ckGradCl`). So `f` is monogenic exactly when
`∂_t u = ∑ₖ Aₖ ∂_{yₖ} u` with `Aₖ = −|∇φ|⁻² ā cₖ` acting by left multiplication
(`ckChartOp`, `ckDiracOfDeriv_comp_chart_eq_zero_iff`): a first-order linear system with analytic
coefficients, to which the Cauchy–Kowalewski theorem applies (`cauchyKowalevski_linear`).

* `smoothCKDirac_eq_ckDiracOfDeriv` — `(∂₀ + D) F(x)` read off the derivative of the
  coordinates of `F` at `x`.
* `exists_local_surfaceCKExtension` — **local existence**: near each point of `S`, `g` has a
  monogenic extension.
* `eventuallyEq_of_eqOn_surface` — **local uniqueness**: two monogenic functions near a point of
  `S` which agree on `S` agree near the point (`cauchyKowalevski_linear_germ_unique`).
* `eqOn_of_isNormalNhd` — **uniqueness** on every normal neighbourhood, by analytic continuation
  along the normal segments.
* `exists_isNormalNhd_surfaceCKExtension` — **existence** on a normal neighbourhood: the local
  extensions glued along the normal segments of a tubular neighbourhood.
* `surfaceCKExtension` — **[BDS84, Theorem 4]**: the extension on a maximal normal
  neighbourhood, by Zorn's lemma over the normal neighbourhoods carrying an extension, whose
  chains have their union as upper bound (`isNormalNhd_sUnion_of_isChain`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "𝕄" => cliffordMulCoord n

/-! ## The operator `∂₀ + D` read off a derivative -/

/-- `(∂₀ + D)` applied to a derivative `D` of the coordinates:
`D(e₀) + ∑ⱼ eⱼ D(eⱼ)`, back in `A`. -/
def ckDiracOfDeriv (D : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (D (1, 0)) + ∑ j, ιₙ (Pi.single j 1) * (𝔈).symm (D (0, Pi.single j 1))

/-- **`(∂₀ + D) F(x)` from the derivative of the coordinates of `F` at `x`.** -/
theorem smoothCKDirac_eq_ckDiracOfDeriv {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) x) :
    smoothCKDirac F x = ckDiracOfDeriv (fderiv ℝ (ckCoordinates F) x) := by
  set G := ckCoordinates F
  have hG := hF.hasFDerivAt
  have ht : (fun s => deriv (fun t : ℝ => 𝔈 (F (t, x.2)) s) x.1) = fderiv ℝ G x (1, 0) := by
    funext s
    have hline : HasDerivAt (fun t : ℝ => (t, x.2)) ((1 : ℝ), (0 : EuclideanPoint n)) x.1 :=
      (hasDerivAt_id x.1).prodMk (hasDerivAt_const _ _)
    have h1 : HasFDerivAt G (fderiv ℝ G x) (x.1, x.2) := by simpa using hG
    have h2 := (h1.comp_hasDerivAt x.1 hline)
    have h3 := ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Finset (Fin n) => ℝ) s).hasFDerivAt).comp_hasDerivAt x.1 h2
    exact h3.deriv
  have hs : ∀ j : Fin n, smoothPartial j (fun y => F (x.1, y)) x.2 =
      (𝔈).symm (fderiv ℝ G x (0, Pi.single j 1)) := by
    intro j
    have hline : HasFDerivAt (fun y : EuclideanPoint n => (x.1, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)) x.2 :=
      (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
    have h1 : HasFDerivAt G (fderiv ℝ G x) (x.1, x.2) := by simpa using hG
    have h2 := h1.comp x.2 hline
    rw [smoothPartial_eq_fderiv j h2.differentiableAt]
    rw [show (fun y => 𝔈 (F (x.1, y))) = G ∘ Prod.mk x.1 from rfl, h2.fderiv]
    rfl
  rw [smoothCKDirac, smoothCKTimeDerivative, smoothCKSpatialDirac, smoothDirac, ht,
    ckDiracOfDeriv]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs j, standardBasisVector, smul_eq_mul]

/-! ## The operator in a straightening chart -/

/-- The paravector `a(x) = ∂₀φ + ∑ⱼ eⱼ ∂ⱼφ` of the gradient of `φ`. -/
def ckGradCl (φ : ℝ × EuclideanPoint n → ℝ) (x : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (ckCoordGradient φ x).1 • (1 : EuclideanCliffordAlgebra n) + ιₙ (ckCoordGradient φ x).2

/-- Its conjugate `ā(x) = ∂₀φ − ∑ⱼ eⱼ ∂ⱼφ`. -/
def ckGradClConj (φ : ℝ × EuclideanPoint n → ℝ) (x : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (ckCoordGradient φ x).1 • (1 : EuclideanCliffordAlgebra n) - ιₙ (ckCoordGradient φ x).2

theorem ckGradCl_mul_ckGradClConj (φ : ℝ × EuclideanPoint n → ℝ) (x : ℝ × EuclideanPoint n) :
    ckGradCl φ x * ckGradClConj φ x =
      ckEuclidNormSq (ckCoordGradient φ x) • (1 : EuclideanCliffordAlgebra n) :=
  paravector_mul_conj _ _

theorem ckGradClConj_mul_ckGradCl (φ : ℝ × EuclideanPoint n → ℝ) (x : ℝ × EuclideanPoint n) :
    ckGradClConj φ x * ckGradCl φ x =
      ckEuclidNormSq (ckCoordGradient φ x) • (1 : EuclideanCliffordAlgebra n) :=
  paravector_conj_mul _ _

/-- The constant paravector `cₖ = L(e₀)ₖ + ∑ⱼ eⱼ L(eⱼ)ₖ` of the chart's spatial derivatives. -/
def ckChartCoeff (L : ℝ × EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    EuclideanCliffordAlgebra n :=
  (L (1, 0)) k • (1 : EuclideanCliffordAlgebra n) +
    ∑ j, (L (0, Pi.single j 1)) k • ιₙ (Pi.single j 1)

/-- The coefficient `Aₖ(x) = −|∇φ(x)|⁻² ā(x) cₖ`, acting by left multiplication in coordinates. -/
def ckChartOp (φ : ℝ × EuclideanPoint n → ℝ) (L : ℝ × EuclideanPoint n →L[ℝ]
    EuclideanSpace ℝ (Fin n)) (k : Fin n) (x : ℝ × EuclideanPoint n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  𝕄 (𝔈 ((-(ckEuclidNormSq (ckCoordGradient φ x))⁻¹) • (ckGradClConj φ x * ckChartCoeff L k)))

theorem ckChartOp_apply (φ : ℝ × EuclideanPoint n → ℝ)
    (L : ℝ × EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (x : ℝ × EuclideanPoint n) (v : EuclideanCliffordCoordinates n) :
    ckChartOp φ L k x v = 𝔈 ((-(ckEuclidNormSq (ckCoordGradient φ x))⁻¹) •
      (ckGradClConj φ x * ckChartCoeff L k) * (𝔈).symm v) := by
  simp [ckChartOp, cliffordMulCoord]

/-- `ι` of a vector in the coordinate basis. -/
theorem ι_eq_sum_single (w : EuclideanPoint n) : ιₙ w = ∑ j, w j • ιₙ (Pi.single j 1) := by
  conv_lhs => rw [show w = ∑ j, w j • (Pi.single j 1 : EuclideanPoint n) by
    funext i; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  simp only [map_smul]

/-- **`∂₀ + D` in the chart**: for `f = u ∘ Ψ`, `Ψ' = (L, Dφ(x))`,
`(∂₀ + D) f = ∑ₖ cₖ ∂_{yₖ} u + a(x) ∂_t u`. -/
theorem ckDiracOfDeriv_comp_chart (φ : ℝ × EuclideanPoint n → ℝ)
    (L : ℝ × EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n)) (x : ℝ × EuclideanPoint n)
    (D : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanCliffordCoordinates n) :
    ckDiracOfDeriv (D.comp (L.prod (fderiv ℝ φ x))) =
      ∑ k, ckChartCoeff L k * (𝔈).symm (D (EuclideanSpace.single k 1, 0)) +
        ckGradCl φ x * (𝔈).symm (D (0, 1)) := by
  have hsplit : ∀ v : ℝ × EuclideanPoint n, D (L v, fderiv ℝ φ x v) =
      ∑ k, (L v) k • D (EuclideanSpace.single k 1, 0) + fderiv ℝ φ x v • D (0, 1) := by
    intro v
    rw [← clm_apply_prod_zero_eq_sum, ← map_smul, ← map_add, Prod.smul_mk, smul_zero,
      smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add]
  simp only [ckDiracOfDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    hsplit, map_add, map_sum, map_smul]
  rw [ckGradCl, ι_eq_sum_single (ckCoordGradient φ x).2]
  simp only [ckChartCoeff, ckCoordGradient, add_mul, smul_mul_assoc, one_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_smul_comm, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j k => (L (0, Pi.single j 1)) k •
    (ιₙ (Pi.single j 1) * (𝔈).symm (D (EuclideanSpace.single k 1, 0))))]
  abel

/-- **Monogenic in the chart iff the linear system**: `(∂₀ + D) f(x) = 0` iff
`∂_t u = ∑ₖ Aₖ(x) ∂_{yₖ} u`, where `Dφ(x) ≠ 0`. -/
theorem ckDiracOfDeriv_comp_chart_eq_zero_iff (φ : ℝ × EuclideanPoint n → ℝ)
    (L : ℝ × EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n)) {x : ℝ × EuclideanPoint n}
    (hx : fderiv ℝ φ x ≠ 0)
    (D : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanCliffordCoordinates n) :
    ckDiracOfDeriv (D.comp (L.prod (fderiv ℝ φ x))) = 0 ↔
      D (0, 1) = ∑ k, ckChartOp φ L k x (D (EuclideanSpace.single k 1, 0)) := by
  rw [ckDiracOfDeriv_comp_chart]
  set σ := ∑ k, ckChartCoeff L k * (𝔈).symm (D (EuclideanSpace.single k 1, 0))
  set T := (𝔈).symm (D (0, 1))
  set c := ckEuclidNormSq (ckCoordGradient φ x)
  have hc : c ≠ 0 := (ckEuclidNormSq_ckCoordGradient_pos hx).ne'
  have hrhs : ∑ k, ckChartOp φ L k x (D (EuclideanSpace.single k 1, 0)) =
      𝔈 ((-c⁻¹) • (ckGradClConj φ x * σ)) := by
    simp only [ckChartOp_apply, ← map_sum]
    congr 1
    simp only [σ, c, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_assoc]
  rw [hrhs, show D (0, 1) = 𝔈 T by simp [T]]
  rw [(𝔈).injective.eq_iff]
  constructor
  · intro h
    have h' : σ = -(ckGradCl φ x * T) := eq_neg_of_add_eq_zero_left h
    rw [h', mul_neg, ← mul_assoc, ckGradClConj_mul_ckGradCl, smul_mul_assoc, one_mul, smul_neg,
      neg_smul, neg_neg, smul_smul, show ckEuclidNormSq (ckCoordGradient φ x) = c from rfl,
      inv_mul_cancel₀ hc, one_smul]
  · intro h
    rw [h, mul_smul_comm, ← mul_assoc, ckGradCl_mul_ckGradClConj, smul_mul_assoc, one_mul,
      smul_smul, show ckEuclidNormSq (ckCoordGradient φ x) = c from rfl, neg_mul,
      inv_mul_cancel₀ hc, neg_one_smul, add_neg_cancel]


/-- **`∂₀ + D` in a straightening chart.** If the coordinates of `F` are `u ∘ Ψ` near `x`,
`Ψ(y) = (L(y − p), φ(y))`, then `(∂₀ + D) F(x) = 0` iff `∂_t u = ∑ₖ Aₖ(x) ∂_{yₖ} u` at `Ψ(x)`. -/
theorem smoothCKDirac_chart_eq_zero_iff {φ : ℝ × EuclideanPoint n → ℝ}
    {L : ℝ × EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n)} {p x : ℝ × EuclideanPoint n}
    (hφx : DifferentiableAt ℝ φ x) (hdφx : fderiv ℝ φ x ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanCliffordCoordinates n}
    (hu : DifferentiableAt ℝ u (L (x - p), φ x))
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hFu : ckCoordinates F =ᶠ[𝓝 x] fun y => u (L (y - p), φ y)) :
    smoothCKDirac F x = 0 ↔ fderiv ℝ u (L (x - p), φ x) (0, 1) =
      ∑ k, ckChartOp φ L k x (fderiv ℝ u (L (x - p), φ x) (EuclideanSpace.single k 1, 0)) := by
  have hΨ : HasFDerivAt (fun y => (L (y - p), φ y)) (L.prod (fderiv ℝ φ x)) x := by
    have h1 : HasFDerivAt (fun y => L (y - p)) L x := by
      have h := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
      simpa [Function.comp_def] using h
    exact h1.prodMk hφx.hasFDerivAt
  have hcomp := hu.hasFDerivAt.comp x hΨ
  have hd : DifferentiableAt ℝ (ckCoordinates F) x :=
    hcomp.differentiableAt.congr_of_eventuallyEq hFu
  rw [smoothCKDirac_eq_ckDiracOfDeriv hd, hFu.fderiv_eq]
  rw [show (fun y => u (L (y - p), φ y)) = u ∘ fun y => (L (y - p), φ y) from rfl, hcomp.fderiv]
  exact ckDiracOfDeriv_comp_chart_eq_zero_iff φ L hdφx _

/-- The coefficients of the chart are analytic where `φ` is analytic with `Dφ ≠ 0`. -/
theorem analyticAt_ckChartOp {φ : ℝ × EuclideanPoint n → ℝ}
    (L : ℝ × EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n)) (k : Fin n)
    {x₀ : ℝ × EuclideanPoint n} (hφ : AnalyticAt ℝ φ x₀) (hdφ : fderiv ℝ φ x₀ ≠ 0) :
    AnalyticAt ℝ (ckChartOp φ L k) x₀ := by
  have hg : ∀ v, AnalyticAt ℝ (fun x => fderiv ℝ φ x v) x₀ := fun v =>
    ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hφ.fderiv
  have hc : AnalyticAt ℝ (fun x => ckEuclidNormSq (ckCoordGradient φ x)) x₀ := by
    unfold ckEuclidNormSq ckCoordGradient
    exact ((hg _).pow 2).add (Finset.analyticAt_fun_sum _ fun j _ => (hg _).pow 2)
  have hcinv : AnalyticAt ℝ (fun x => -(ckEuclidNormSq (ckCoordGradient φ x))⁻¹) x₀ :=
    (hc.inv (ckEuclidNormSq_ckCoordGradient_pos hdφ).ne').neg
  have hexp : ∀ x, 𝔈 ((-(ckEuclidNormSq (ckCoordGradient φ x))⁻¹) •
      (ckGradClConj φ x * ckChartCoeff L k)) =
      (-(ckEuclidNormSq (ckCoordGradient φ x))⁻¹) • (fderiv ℝ φ x (1, 0) • 𝔈 (ckChartCoeff L k) -
        ∑ j, fderiv ℝ φ x (0, Pi.single j 1) • 𝔈 (ιₙ (Pi.single j 1) * ckChartCoeff L k)) := by
    intro x
    rw [ckGradClConj, ι_eq_sum_single (ckCoordGradient φ x).2]
    simp only [ckCoordGradient, sub_mul, smul_mul_assoc, one_mul, Finset.sum_mul, map_smul,
      map_sub, map_sum]
  have h : AnalyticAt ℝ (fun x => 𝔈 ((-(ckEuclidNormSq (ckCoordGradient φ x))⁻¹) •
      (ckGradClConj φ x * ckChartCoeff L k))) x₀ := by
    simp only [hexp]
    exact hcinv.smul (((hg _).smul analyticAt_const).sub
      (Finset.analyticAt_fun_sum _ fun j _ => (hg _).smul analyticAt_const))
  exact ((𝕄).analyticAt _).comp h

/-! ## Local existence and uniqueness -/

variable {S : Set (ℝ × EuclideanPoint n)} {N : ℝ × EuclideanPoint n → ℝ × EuclideanPoint n}

/-- **Local existence**: near each point of an analytic surface `S`, a function analytic on `S`
has a monogenic extension. The chart `Ψ` turns `(∂₀ + D) f = 0` into the linear system
`∂_t u = ∑ₖ Aₖ ∂_{yₖ} u` with analytic coefficients, solved by Cauchy–Kowalevski with the data
`g ∘ Ψ⁻¹(·, 0)`. -/
theorem exists_local_surfaceCKExtension (hS : IsAnalyticSurface S N)
    {g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : IsSurfaceAnalytic S (ckCoordinates g)) {p : ℝ × EuclideanPoint n} (hp : p ∈ S) :
    ∃ W : Set (ℝ × EuclideanPoint n), IsOpen W ∧ p ∈ W ∧
      ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd F W ∧ ∀ x ∈ W ∩ S, F x = g x := by
  obtain ⟨U, hU, hpU, φ, hφ, hdφ, hSU, -⟩ := hS p hp
  have hzero : ∀ x, x ∈ S ∩ U ↔ x ∈ U ∧ φ x = 0 := fun x => by rw [hSU]; rfl
  have hφp : φ p = 0 := ((hzero p).1 ⟨hp, hpU⟩).2
  obtain ⟨G, hGa, hGg⟩ := hg p hp
  obtain ⟨Vg, hVg, hVgo, hpVg⟩ := _root_.eventually_nhds_iff.1 hGg
  obtain ⟨L, M, -, R, hpR, hRU, hR, -, -, hRs⟩ :=
    exists_straightening (hφ p hpU) (hdφ p hpU) finrank_ckSpace hU hpU
  have hRp : R p = 0 := by rw [hR, sub_self, map_zero, hφp]; rfl
  have h0t : (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∈ R.target := hRp ▸ R.map_source hpR
  have hR0 : R.symm 0 = p := by rw [← hRp, R.left_inv hpR]
  set A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ →
      EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    fun k z => ckChartOp φ L k (R.symm z)
  have hA : ∀ k, AnalyticAt ℝ (A k) 0 := fun k => by
    have hA0 : AnalyticAt ℝ (ckChartOp φ L k) (R.symm 0) := by
      rw [hR0]
      exact analyticAt_ckChartOp L k (hφ p hpU) (hdφ p hpU)
    exact AnalyticAt.comp (g := ckChartOp φ L k) hA0 (hRs 0 h0t)
  set u₀ : EuclideanSpace ℝ (Fin n) → EuclideanCliffordCoordinates n :=
    fun y => G (R.symm (y, 0))
  have hu₀ : AnalyticAt ℝ u₀ 0 := by
    have h1 : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin n) => R.symm (y, 0)) 0 :=
      AnalyticAt.comp (g := R.symm) (f := fun y : EuclideanSpace ℝ (Fin n) => (y, (0 : ℝ)))
        (hRs 0 h0t) (analyticAt_id.prod analyticAt_const)
    have hG0 : AnalyticAt ℝ G (R.symm ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ))) := by
      rw [show R.symm ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) = p from hR0]
      exact hGa
    exact AnalyticAt.comp (g := G) hG0 h1
  obtain ⟨U', hU', h0U', u, hu, huD, huP⟩ := cauchyKowalevski_linear A u₀ hA hu₀
  set W := (R.source ∩ R ⁻¹' U') ∩ Vg
  have hWo : IsOpen W := (R.continuousOn.isOpen_inter_preimage R.open_source hU').inter hVgo
  refine ⟨W, hWo, ⟨⟨hpR, by rw [mem_preimage, hRp]; exact h0U'⟩, hpVg⟩,
    fun x => (𝔈).symm (u (R x)), fun x hx => ?_, fun x hx => ?_⟩
  · have hxR : x ∈ R.source := hx.1.1
    have hxU : x ∈ U := hRU hxR
    have hRx : R x = (L (x - p), φ x) := hR x
    have hcoord : ckCoordinates (fun x => (𝔈).symm (u (R x))) = fun y => u (L (y - p), φ y) := by
      funext y; simp [ckCoordinates, hR]
    have hΨa : AnalyticAt ℝ (fun y => (L (y - p), φ y)) x :=
      ((L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)).prod (hφ x hxU)
    have hua : AnalyticAt ℝ u (L (x - p), φ x) := by rw [← hRx]; exact hu _ hx.1.2
    have hcd : ContDiffAt ℝ ∞ (fun y => u (L (y - p), φ y)) x :=
      (AnalyticAt.comp (g := u) (f := fun y => (L (y - p), φ y)) hua hΨa).contDiffAt
    refine ⟨by rw [hcoord]; exact hcd, ?_⟩
    rw [smoothCKDirac_chart_eq_zero_iff (hφ x hxU).differentiableAt (hdφ x hxU)
      hua.differentiableAt (by rw [hcoord])]
    have h := huP (R x) hx.1.2
    rw [hRx] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [A]
    rw [← hRx, R.left_inv hxR]
  · have hxR : x ∈ R.source := hx.1.1.1
    have hxU : x ∈ U := hRU hxR
    have hφx : φ x = 0 := ((hzero x).1 ⟨hx.2, hxU⟩).2
    have hRx : R x = (L (x - p), 0) := by rw [hR, hφx]
    have hmem : (L (x - p), (0 : ℝ)) ∈ U' := by rw [← hRx]; exact hx.1.1.2
    apply (𝔈).injective
    rw [LinearEquiv.apply_symm_apply, hRx, huD _ hmem]
    simp only [u₀]
    rw [← hRx, R.left_inv hxR]
    exact (hVg x hx.1.2 hx.2).symm

/-- **Local uniqueness**: two functions monogenic on an open `W ∋ p`, `p ∈ S`, which agree on
`W ∩ S`, agree near `p`: in the chart they are two analytic solutions of the linear system with
the same data (`cauchyKowalevski_linear_germ_unique`). -/
theorem eventuallyEq_of_eqOn_surface (hn : n ≠ 0) (hS : IsAnalyticSurface S N)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ S) {W : Set (ℝ × EuclideanPoint n)} (hW : IsOpen W)
    (hpW : p ∈ W) {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF₁ : SmoothCKMonogenicOnNhd F₁ W) (hF₂ : SmoothCKMonogenicOnNhd F₂ W)
    (h : ∀ x ∈ W ∩ S, F₁ x = F₂ x) : F₁ =ᶠ[𝓝 p] F₂ := by
  obtain ⟨U, hU, hpU, φ, hφ, hdφ, hSU, -⟩ := hS p hp
  have hzero : ∀ x, x ∈ S ∩ U ↔ x ∈ U ∧ φ x = 0 := fun x => by rw [hSU]; rfl
  have hφp : φ p = 0 := ((hzero p).1 ⟨hp, hpU⟩).2
  obtain ⟨L, M, -, R, hpR, hRU, hR, -, -, hRs⟩ :=
    exists_straightening (hφ p hpU) (hdφ p hpU) finrank_ckSpace hU hpU
  have hRp : R p = 0 := by rw [hR, sub_self, map_zero, hφp]; rfl
  have h0t : (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∈ R.target := hRp ▸ R.map_source hpR
  have hR0 : R.symm 0 = p := by rw [← hRp, R.left_inv hpR]
  set A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ →
      EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    fun k z => ckChartOp φ L k (R.symm z)
  have hA : ∀ k, AnalyticAt ℝ (A k) 0 := fun k => by
    have hA0 : AnalyticAt ℝ (ckChartOp φ L k) (R.symm 0) := by
      rw [hR0]
      exact analyticAt_ckChartOp L k (hφ p hpU) (hdφ p hpU)
    exact AnalyticAt.comp (g := ckChartOp φ L k) hA0 (hRs 0 h0t)
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  have hev0 : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ), z ∈ R.target ∧ R.symm z ∈ W :=
    Filter.Eventually.and (R.open_target.mem_nhds h0t)
      ((R.continuousAt_symm h0t).preimage_mem_nhds (by rw [hR0]; exact hW.mem_nhds hpW))
  -- the solutions in the chart
  have hsol : ∀ {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n},
      SmoothCKMonogenicOnNhd F W →
      AnalyticAt ℝ (fun z => ckCoordinates F (R.symm z)) 0 ∧
      ∀ᶠ z in 𝓝 0, fderiv ℝ (fun z => ckCoordinates F (R.symm z)) z (0, 1) =
        ∑ k, A k z (fderiv ℝ (fun z => ckCoordinates F (R.symm z)) z
          (EuclideanSpace.single k 1, 0)) := by
    intro F hF
    have ha : ∀ z, z ∈ R.target → R.symm z ∈ W →
        AnalyticAt ℝ (fun z => ckCoordinates F (R.symm z)) z := fun z hz hzW =>
      AnalyticAt.comp (g := ckCoordinates F) (analyticOnNhd_ckCoordinates hn1 hW hF _ hzW)
        (hRs z hz)
    refine ⟨ha 0 h0t (by rw [hR0]; exact hpW), ?_⟩
    filter_upwards [hev0] with z ⟨hz, hzW⟩
    have hxR : R.symm z ∈ R.source := R.map_target hz
    have hxU : R.symm z ∈ U := hRU hxR
    have hRx' : (L (R.symm z - p), φ (R.symm z)) = z := by rw [← hR]; exact R.right_inv hz
    have hFu : ckCoordinates F =ᶠ[𝓝 (R.symm z)] fun y =>
        (fun z => ckCoordinates F (R.symm z)) (L (y - p), φ y) := by
      filter_upwards [R.open_source.mem_nhds hxR] with y hy
      rw [← hR, R.left_inv hy]
    have hiff := smoothCKDirac_chart_eq_zero_iff (hφ _ hxU).differentiableAt (hdφ _ hxU)
      (by rw [hRx']; exact (ha z hz hzW).differentiableAt) hFu
    rw [hRx'] at hiff
    exact hiff.1 (hF _ hzW).2
  obtain ⟨h₁a, h₁P⟩ := hsol hF₁
  obtain ⟨h₂a, h₂P⟩ := hsol hF₂
  have hD : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ckCoordinates F₁ (R.symm (y, 0)) = ckCoordinates F₂ (R.symm (y, 0)) := by
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => (y, (0 : ℝ))) 0 := by fun_prop
    have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
        (y, (0 : ℝ)) ∈ R.target ∧ R.symm (y, 0) ∈ W :=
      hcont.eventually hev0
    filter_upwards [hev] with y ⟨hy, hyW⟩
    have hxR : R.symm (y, 0) ∈ R.source := R.map_target hy
    have hφ0 : φ (R.symm (y, 0)) = 0 := by
      have := congrArg Prod.snd (R.right_inv hy)
      rwa [hR] at this
    have hS' : R.symm (y, 0) ∈ S := ((hzero _).2 ⟨hRU hxR, hφ0⟩).1
    simp only [ckCoordinates, h _ ⟨hyW, hS'⟩]
  have hu := cauchyKowalevski_linear_germ_unique A hA h₁a h₂a h₁P h₂P hD
  have hRc : ∀ᶠ x in 𝓝 p, x ∈ R.source ∧
      ckCoordinates F₁ (R.symm (R x)) = ckCoordinates F₂ (R.symm (R x)) :=
    Filter.Eventually.and (R.open_source.mem_nhds hpR)
      ((R.continuousAt hpR).eventually (by rw [hRp]; exact hu))
  filter_upwards [hRc] with x ⟨hx, hx'⟩
  rw [R.left_inv hx] at hx'
  exact (𝔈).injective hx'

/-! ## Uniqueness and existence on normal neighbourhoods -/

/-- **Uniqueness on a normal neighbourhood**: two monogenic extensions of the same function on `S`
agree on every normal neighbourhood, by analytic continuation along the normal segments. -/
theorem eqOn_of_isNormalNhd (hn : n ≠ 0) (hS : IsAnalyticSurface S N)
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsNormalNhd S N Ω)
    {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF₁ : SmoothCKMonogenicOnNhd F₁ Ω) (hF₂ : SmoothCKMonogenicOnNhd F₂ Ω)
    (h : ∀ p ∈ S, F₁ p = F₂ p) : EqOn F₁ F₂ Ω := by
  obtain ⟨π, ν, hw⟩ := hΩ
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  have hc := hw.eqOn_of_analyticOnNhd (analyticOnNhd_ckCoordinates hn1 hw.isOpen hF₁)
    (analyticOnNhd_ckCoordinates hn1 hw.isOpen hF₂) fun p hp => by
      have h' := eventuallyEq_of_eqOn_surface hn hS hp hw.isOpen (hw.subset hp) hF₁ hF₂
        fun x hx => h x hx.2
      exact h'.mono fun y hy => by simp only [ckCoordinates, hy]
  exact fun x hx => (𝔈).injective (hc hx)

/-- **Existence on a normal neighbourhood**: the local extensions, glued along the normal segments
of a tubular neighbourhood, form a monogenic extension on a normal neighbourhood of `S`. -/
theorem exists_isNormalNhd_surfaceCKExtension (hn : n ≠ 0) (hS : IsAnalyticSurface S N)
    {g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : IsSurfaceAnalytic S (ckCoordinates g)) :
    ∃ Ω, IsNormalNhd S N Ω ∧ ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ S, F p = g p := by
  classical
  obtain ⟨T, π, ν, hT⟩ := hS.exists_isNormalNhd
  have hloc := fun q : S => exists_local_surfaceCKExtension hS hg q.2
  choose W hW hqW F hF hFg using hloc
  have hΩ := hT.restrict hW fun p hp => ⟨⟨p, hp⟩, hqW _⟩
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  -- two local extensions agree along a common normal segment
  have key : ∀ x ∈ T, ∀ i j, segment ℝ (π x) x ⊆ W i → segment ℝ (π x) x ⊆ W j →
      F i x = F j x := by
    intro x hx i j hi hj
    have hij : segment ℝ (π x) x ⊆ W i ∩ W j := subset_inter hi hj
    have hWij : IsOpen (W i ∩ W j) := (hW i).inter (hW j)
    have hFi : SmoothCKMonogenicOnNhd (F i) (W i ∩ W j) := fun y hy => hF i y hy.1
    have hFj : SmoothCKMonogenicOnNhd (F j) (W i ∩ W j) := fun y hy => hF j y hy.2
    have hπx : π x ∈ W i ∩ W j := hij (left_mem_segment ℝ _ _)
    have hev := eventuallyEq_of_eqOn_surface hn hS (hT.foot_mem hx) hWij hπx hFi hFj
      fun y hy => (hFg i y ⟨hy.1.1, hy.2⟩).trans (hFg j y ⟨hy.1.2, hy.2⟩).symm
    have hc := eq_of_analyticOnNhd_of_segment_subset hWij
      (analyticOnNhd_ckCoordinates hn1 hWij hFi) (analyticOnNhd_ckCoordinates hn1 hWij hFj) hij
      (hev.mono fun y hy => by simp only [ckCoordinates, hy])
    exact (𝔈).injective hc
  set Fg : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun x =>
    if h : ∃ i, segment ℝ (π x) x ⊆ W i then F h.choose x else g x
  have hFg_eq : ∀ x ∈ T, ∀ i, segment ℝ (π x) x ⊆ W i → Fg x = F i x := by
    intro x hx i hi
    have hex : ∃ i, segment ℝ (π x) x ⊆ W i := ⟨i, hi⟩
    simp only [Fg, hex, ↓reduceDIte]
    exact key x hx _ _ hex.choose_spec hi
  refine ⟨_, ⟨π, ν, hΩ⟩, Fg, fun x hx => ?_, fun p hp => ?_⟩
  · obtain ⟨hxT, i, hi⟩ := hx
    have hev : ∀ᶠ y in 𝓝 x, Fg y = F i y := by
      filter_upwards [hT.isOpen.mem_nhds hxT, hT.eventually_segment_subset hxT (hW i) hi]
        with y hyT hy
      exact hFg_eq y hyT i hy
    exact (hF i x (hi (right_mem_segment ℝ _ _))).congr_of_eventuallyEq (Filter.EventuallyEq.symm hev)
  · obtain ⟨-, i, hi⟩ := hΩ.subset hp
    have hpT : p ∈ T := hT.subset hp
    rw [hFg_eq p hpT i hi]
    have hπp : π p = p := (hT.foot_of_mem hp).1
    have hpW : p ∈ W i := hi (by rw [hπp]; exact left_mem_segment ℝ _ _)
    exact hFg i p ⟨hpW, hp⟩

/-- **The Cauchy–Kowalewski extension from an analytic surface** [BDS84, Theorem 4, p. 65]: a
function `g` analytic on an analytic surface `S` has a monogenic extension on a normal
neighbourhood `Ω` of `S`, unique there, and `Ω` is maximal among the normal neighbourhoods
carrying a monogenic extension of `g`. -/
theorem surfaceCKExtension (hn : n ≠ 0) (hS : IsAnalyticSurface S N)
    {g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : IsSurfaceAnalytic S (ckCoordinates g)) :
    ∃ Ω, IsNormalNhd S N Ω ∧
      (∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ S, F p = g p) ∧
      (∀ F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd F₁ Ω → SmoothCKMonogenicOnNhd F₂ Ω →
        (∀ p ∈ S, F₁ p = g p) → (∀ p ∈ S, F₂ p = g p) → EqOn F₁ F₂ Ω) ∧
      ∀ Ω', IsNormalNhd S N Ω' → Ω ⊆ Ω' →
        (∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
          SmoothCKMonogenicOnNhd F Ω' ∧ ∀ p ∈ S, F p = g p) → Ω' = Ω := by
  classical
  set 𝒮 : Set (Set (ℝ × EuclideanPoint n)) := {Ω | IsNormalNhd S N Ω ∧
    ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ S, F p = g p}
  have huniq : ∀ Ω, IsNormalNhd S N Ω → ∀ F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd F₁ Ω → SmoothCKMonogenicOnNhd F₂ Ω →
      (∀ p ∈ S, F₁ p = g p) → (∀ p ∈ S, F₂ p = g p) → EqOn F₁ F₂ Ω :=
    fun Ω hΩ F₁ F₂ h₁ h₂ hg₁ hg₂ =>
      eqOn_of_isNormalNhd hn hS hΩ h₁ h₂ fun p hp => (hg₁ p hp).trans (hg₂ p hp).symm
  obtain ⟨Ω₀, hΩ₀⟩ := exists_isNormalNhd_surfaceCKExtension hn hS hg
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝒮, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    choose! Fc hFc hFcg using fun Ω (hΩ : Ω ∈ c) => (hc hΩ).2
    have hopen : ∀ Ω ∈ c, IsOpen Ω := fun Ω hΩ => by
      obtain ⟨π, ν, hw⟩ := (hc hΩ).1
      exact hw.isOpen
    -- the extensions on the members of the chain agree
    have hcompat : ∀ Ω ∈ c, ∀ Ω' ∈ c, ∀ x ∈ Ω, x ∈ Ω' → Fc Ω x = Fc Ω' x := by
      intro Ω hΩ Ω' hΩ' x hx hx'
      rcases hch.total hΩ hΩ' with h | h
      · exact huniq Ω (hc hΩ).1 _ _ (hFc Ω hΩ) (fun y hy => hFc Ω' hΩ' y (h hy)) (hFcg Ω hΩ)
          (hFcg Ω' hΩ') hx
      · exact huniq Ω' (hc hΩ').1 _ _ (fun y hy => hFc Ω hΩ y (h hy)) (hFc Ω' hΩ') (hFcg Ω hΩ)
          (hFcg Ω' hΩ') hx'
    set Fu : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun x =>
      if h : ∃ Ω ∈ c, x ∈ Ω then Fc h.choose x else g x
    have hFu : ∀ Ω ∈ c, ∀ x ∈ Ω, Fu x = Fc Ω x := by
      intro Ω hΩ x hx
      have hex : ∃ Ω ∈ c, x ∈ Ω := ⟨Ω, hΩ, hx⟩
      simp only [Fu, hex, ↓reduceDIte]
      exact hcompat _ hex.choose_spec.1 Ω hΩ x hex.choose_spec.2 hx
    refine ⟨⋃₀ c, ⟨isNormalNhd_sUnion_of_isChain hch hne fun Ω hΩ => (hc hΩ).1, Fu,
      fun x hx => ?_, fun p hp => ?_⟩, fun Ω hΩ => subset_sUnion_of_mem hΩ⟩
    · obtain ⟨Ω, hΩ, hxΩ⟩ := hx
      exact (hFc Ω hΩ x hxΩ).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hopen Ω hΩ).mem_nhds hxΩ) fun y hy => (hFu Ω hΩ y hy).symm)
    · obtain ⟨Ω, hΩ⟩ := hne
      obtain ⟨π, ν, hw⟩ := (hc hΩ).1
      rw [hFu Ω hΩ p (hw.subset hp)]
      exact hFcg Ω hΩ p hp
  obtain ⟨m, -, hm⟩ := zorn_subset_nonempty 𝒮 hchain Ω₀ hΩ₀
  refine ⟨m, hm.1.1, hm.1.2, huniq m hm.1.1, fun Ω' hΩ' hmΩ' hF => ?_⟩
  exact (hm.eq_of_subset ⟨hΩ', hF⟩ hmΩ').symm

end CliffordAnalysis
