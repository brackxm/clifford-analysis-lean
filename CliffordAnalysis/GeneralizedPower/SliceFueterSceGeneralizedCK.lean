/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.SliceRadon
public import CliffordAnalysis.GeneralizedPower.FueterSceQianGeneralizedCK
public import CliffordAnalysis.GeneralizedPower.FueterSceQianHolomorphic
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The Fueter–Sce map on slice monogenic functions as a generalized CK extension

[DDG23, Theorem 4.2 and the commutative diagram (4.2), p. 9]: for odd `n = 2m + 1` and
`f₀ ∈ A(Ω₁) ⊗ Cl_{0,n}`, `Δᵐ ∘ S [f₀] = γ_m GCK[f₀⁽²ᵐ⁾]`. Here, for `f` slice monogenic on the
axially symmetric slice domain `Ω_D` and `f₀ = f|_ℝ`, near every point of `D ∩ ℝ`
(`eqOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn_generalizedCK`); and its extension to every
dimension [DDG23, Theorem 4.7 and the diagram after it, p. 12], `∑_ℓ τₙ[xˡ](x₀ − c + x) a_ℓ =
λₙ/(n−1)! GCK[∂^{n−1} f₀]` with Clifford coefficients `a_ℓ`
(`exists_hasSum_fueterSceQianPow_of_isSliceMonogenicOn`), so `τₙ : SM(Ω_D) → AM` near the axis
(`exists_smoothCKMonogenicOnNhd_fueterSceQian_of_isSliceMonogenicOn`); and (5.3),
`τₙ ∘ S = λₙ/((n−1)! σ) Ř ∘ S ∘ ∂^{n−1}` [DDG23, Theorem 5.3, p. 16], on domains symmetric under
conjugation (`exists_hasSum_fueterSceQianPow_sliceRadon`), whose intrinsic functions have
intrinsic derivatives (`iteratedDeriv_conj_of_intrinsic`); and (5.1) on `A(Ω₁) ⊗ Cl_{0,n}`,
`Ř[f] = σ GCK[f₀]` near the axis for slice monogenic `f` (`exists_sliceRadon_eq_generalizedCKAnalytic`).

The library's Theorem 4.2 is for intrinsic holomorphic `F` (`GeneralizedPower/FueterSceGeneralizedCK.lean`);
the Clifford-valued diagram follows from `f = ∑_A S_C[F_A] e_A`, the additivity of `GCK` near the axis
and `GCK[f₀ u] = GCK[f₀] u` for a unit `u` (`generalizedCKAnalytic_mul_unit`), which holds without
any hypothesis on `f₀` since right multiplication by a unit is a linear equivalence and commutes
with derivatives and sums.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set
open scoped ContDiff Nat

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- Right multiplication by a unit, in coordinates, as a continuous linear equivalence. -/
def coordMulRightEquiv (u : (EuclideanCliffordAlgebra n)ˣ) :
    EuclideanCliffordCoordinates n ≃L[ℝ] EuclideanCliffordCoordinates n :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofLinearMap (cliffordCoordinateMulRight (u : EuclideanCliffordAlgebra n)).toLinearMap
      (cliffordCoordinateMulRight (↑u⁻¹ : EuclideanCliffordAlgebra n)).toLinearMap
      (LinearMap.ext fun v => by
        simp [cliffordCoordinateMulRight_apply, mul_assoc])
      (LinearMap.ext fun v => by
        simp [cliffordCoordinateMulRight_apply, mul_assoc]))

theorem coordMulRightEquiv_apply (u : (EuclideanCliffordAlgebra n)ˣ)
    (v : EuclideanCliffordCoordinates n) :
    coordMulRightEquiv u v = 𝔈 ((𝔈).symm v * u) :=
  rfl

/-- **`GCK[f₀ u] = GCK[f₀] u`** for a unit `u`, every `f₀`. -/
theorem generalizedCKAnalytic_mul_unit (u : (EuclideanCliffordAlgebra n)ˣ)
    (f₀ : ℝ → EuclideanCliffordCoordinates n) (p : ℝ × EuclideanPoint n) :
    generalizedCKAnalytic (fun t => 𝔈 ((𝔈).symm (f₀ t) * u)) p = generalizedCKAnalytic f₀ p * u := by
  set E := coordMulRightEquiv u
  have hfun : (fun t => 𝔈 ((𝔈).symm (f₀ t) * u)) = E ∘ f₀ := rfl
  have hder : ∀ j, iteratedDeriv j (E ∘ f₀) p.1 = E (iteratedDeriv j f₀ p.1) := fun j => by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
      E.iteratedFDeriv_comp_left]
    rfl
  rw [generalizedCKAnalytic, generalizedCKAnalytic, hfun]
  simp only [hder]
  have hterm : ∀ j, 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ j *
      (𝔈).symm ((appellDenominator n j)⁻¹ • E (iteratedDeriv j f₀ p.1))) =
      E (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ j *
        (𝔈).symm ((appellDenominator n j)⁻¹ • iteratedDeriv j f₀ p.1))) := fun j => by
    simp only [E, coordMulRightEquiv_apply, map_smul, LinearEquiv.symm_apply_apply, mul_assoc,
      mul_smul_comm]
  simp only [hterm]
  rw [← E.map_tsum, coordMulRightEquiv_apply, LinearEquiv.symm_apply_apply]

/-- The basis monomial `e_A` as a unit. -/
def basisUnit (A : Finset (Fin n)) : (EuclideanCliffordAlgebra n)ˣ :=
  (euclideanCliffordBasis_eq_monomial n A ▸ euclideanCliffordMonomial_isUnit A).unit

theorem coe_basisUnit (A : Finset (Fin n)) :
    (basisUnit A : EuclideanCliffordAlgebra n) = euclideanCliffordBasis n A := by
  simp [basisUnit]

/-- On the axis the coordinates of a slice monogenic `f` are the real parts of its components:
`f(t) = ∑_A Re F_A(t) e_A`. -/
theorem coord_axis_eq_re_sliceComponent {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (η₀ : unitSphere n) (A : Finset (Fin n))
    {t : ℝ} (ht : (t : ℂ) ∈ D) : 𝔈 (f (t, 0)) A = (sliceComponent f η₀ A t).re := by
  have htD : ((t, (0 : EuclideanPoint n)) : ℝ × EuclideanPoint n) ∈ axialSliceDomain D := by
    simpa [axialSliceDomain, euclideanNorm, euclideanNormSq] using ht
  rw [eq_sum_sliceExtension_sliceComponent hD hc hsymm hx₀ hf η₀ htD]
  simp only [sliceExtension_ofReal, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [euclideanCliffordCoordinateEquiv_sum_smul_basis]

/-- **The commutative diagram (4.2) for slice monogenic functions** [DDG23, Theorem 4.2 and (4.2),
p. 9], odd `n = 2m + 1`: for `f` slice monogenic on `Ω_D` and `t₀ ∈ D ∩ ℝ`, near `(t₀, 0)`,
`Δᵐ f = γ_m GCK[f₀⁽²ᵐ⁾]`, `f₀ = f|_ℝ` read in coordinates. -/
theorem eqOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn_generalizedCK (m : ℕ)
    {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn (smoothCKLaplacian^[m] f)
      (generalizedCKAnalytic fun t => fueterSceConst m • fun A =>
        iteratedDeriv (2 * m) (fun s => euclideanCliffordCoordinateEquiv (2 * m + 1) (f (s, 0)) A) t)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  set η₀ := firstUnitVector m
  set b := euclideanCliffordBasis (2 * m + 1)
  set E := euclideanCliffordCoordinateEquiv (2 * m + 1)
  set F : Finset (Fin (2 * m + 1)) → ℂ → ℂ := fun A => sliceComponent f η₀ A
  have hFd : ∀ A, DifferentiableOn ℂ (F A) D := fun A => differentiableOn_sliceComponent hsymm hf η₀ A
  have hFi : ∀ A, ∀ z ∈ D, F A (conj z) = conj (F A z) := fun A z _ => sliceComponent_conj f η₀ A z
  -- Theorem 4.2 for each component
  have h42 : ∀ A, ∃ ε > 0, EqOn (smoothCKLaplacian^[m]
      (smoothAxial (2 * m + 1) (holA (F A)) (holB (F A))))
      (generalizedCKAnalytic fun t => (fueterSceConst m * (iteratedDeriv (2 * m) (F A) t).re) • E 1)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := fun A =>
    eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic m hD (hFd A) (hFi A) ht₀
  choose εA hεA hEA using h42
  -- the components times `e_A`, analytic at `t₀`
  set g : Finset (Fin (2 * m + 1)) → ℝ → EuclideanCliffordCoordinates (2 * m + 1) := fun A t =>
    E (E.symm ((fueterSceConst m * (iteratedDeriv (2 * m) (F A) t).re) • E 1) * b A)
  have hgan : ∀ A ∈ (Finset.univ : Finset (Finset (Fin (2 * m + 1)))), AnalyticAt ℝ (g A) t₀ := by
    intro A _
    have h1 : AnalyticAt ℂ (iteratedDeriv (2 * m) (F A)) (t₀ : ℂ) := by
      rw [iteratedDeriv_eq_iterate]; exact ((hFd A).analyticOnNhd hD).iterated_deriv (2 * m) _ ht₀
    have h2 : AnalyticAt ℝ (fun t : ℝ => (iteratedDeriv (2 * m) (F A) t).re) t₀ :=
      Complex.reCLM.analyticAt _ |>.comp (h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt t₀))
    have h3 : AnalyticAt ℝ (fun t : ℝ =>
        (fueterSceConst m * (iteratedDeriv (2 * m) (F A) t).re) • E 1) t₀ :=
      (analyticAt_const.mul h2).smul analyticAt_const
    exact (coordMulRightEquiv (basisUnit A) : _ →L[ℝ] _).analyticAt _ |>.comp h3 |>.congr
      (Filter.Eventually.of_forall fun t => by
        simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, coordMulRightEquiv_apply,
          coe_basisUnit, g, b, E])
  obtain ⟨εs, hεs, hEs⟩ := eqOn_generalizedCKAnalytic_sum (by omega) Finset.univ hgan
  -- a ball in the domain
  have hU := isOpen_holDomain hD
  have ht₀U : ((t₀, 0) : ℝ × ℝ) ∈ holDomain D := by
    have hw : holW 0 = 0 := by simp [holW]
    simp [holDomain, hw, ht₀]
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hU _ ht₀U
  set εm := Finset.univ.inf' ⟨∅, Finset.mem_univ _⟩ εA
  have hεm : 0 < εm := (Finset.lt_inf'_iff _).2 fun A _ => hεA A
  refine ⟨min (min ε₀ εs) εm, lt_min (lt_min hε₀ hεs) hεm, fun p hp => ?_⟩
  have hp0 : (p.1, euclideanSqNorm p.2) ∈ Metric.ball ((t₀, 0) : ℝ × ℝ) (min (min ε₀ εs) εm) := hp
  have hpε₀ : (p.1, euclideanSqNorm p.2) ∈ holDomain D :=
    hball (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp0)
  have hpV : p ∈ axialSliceDomain D := by
    rw [axialSliceDomain_eq_axialDomain hsymm]; exact hpε₀
  have hps : p ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) εs) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp0
  have hpA : ∀ A, p ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) (εA A)) := fun A =>
    Metric.ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ A))) hp0
  -- `p.1 ∈ D`
  have hp1 : (p.1 : ℂ) ∈ D := by
    have hq : ((p.1, 0) : ℝ × ℝ) ∈ Metric.ball ((t₀, 0) : ℝ × ℝ) ε₀ := by
      have h := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp0
      rw [Metric.mem_ball, Prod.dist_eq] at h ⊢
      simp only [dist_self, max_eq_left dist_nonneg] at h ⊢
      exact (le_max_left _ _).trans_lt h
    have hw : holW 0 = 0 := by simp [holW]
    simpa [holDomain, hw] using (hball hq).1
  have hunit : ∀ A, generalizedCKAnalytic (fun t =>
      (fueterSceConst m * (iteratedDeriv (2 * m) (F A) t).re) • E 1) p * b A =
      generalizedCKAnalytic (g A) p := fun A => by
    rw [← coe_basisUnit A, ← generalizedCKAnalytic_mul_unit]
    simp only [coe_basisUnit]
    rfl
  rw [eqOn_smoothCKLaplacian_iterate_sum_sliceComponent hD hc hsymm hx₀ hf η₀ m hpV]
  refine (Finset.sum_congr rfl fun A _ =>
    (congrArg (· * b A) (hEA A (hpA A))).trans (hunit A)).trans ((hEs hps).symm.trans ?_)
  apply generalizedCKAnalytic_congr
  have hO : IsOpen {y : ℝ | (y : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  filter_upwards [hO.mem_nhds hp1] with t ht
  have hgA : ∀ B, g B t = (fueterSceConst m * (iteratedDeriv (2 * m) (F B) t).re) • E (b B) := by
    intro B
    simp only [g, map_smul, LinearEquiv.symm_apply_apply, smul_mul_assoc, one_mul]
  simp only [hgA]
  rw [show (∑ B, (fueterSceConst m * (iteratedDeriv (2 * m) (F B) t).re) • E (b B)) =
      E (∑ B, (fueterSceConst m * (iteratedDeriv (2 * m) (F B) t).re) • b B) by
    simp only [map_sum, map_smul], euclideanCliffordCoordinateEquiv_sum_smul_basis]
  funext A
  have hev : (fun s : ℝ => E (f (s, 0)) A) =ᶠ[𝓝 t] fun s : ℝ => (F A s).re :=
    Filter.eventually_of_mem (hO.mem_nhds ht) fun s hs =>
      coord_axis_eq_re_sliceComponent hD hc hsymm hx₀ hf η₀ A hs
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_re_ofReal hD (hFd A) _ ht]

/-! ## Every dimension: the extension of the diagram (4.2) -/

theorem iteratedDeriv_continuousLinearEquiv_comp (E : EuclideanCliffordCoordinates n ≃L[ℝ]
    EuclideanCliffordCoordinates n) (h : ℝ → EuclideanCliffordCoordinates n) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s => E (h s)) t = E (iteratedDeriv k h t) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    show (fun s => E (h s)) = E ∘ h from rfl, E.iteratedFDeriv_comp_left]
  rfl

/-- **The extension of the diagram (4.2) to every dimension** [DDG23, Theorem 4.7 and the diagram
after it, p. 12], `n ≥ 1`: for `f` slice monogenic on `Ω_D` and `t₀ ∈ D ∩ ℝ` there is a real `c`
near `t₀` such that near `(t₀, 0)`, `∑_ℓ τₙ[xˡ](x₀ − c + x) a_ℓ`, with the Clifford coefficients
`a_ℓ = ∑_A a_{A,ℓ} e_A` of the Taylor expansions of the components `F_A` about `c`, converges to
`λₙ/(n−1)! GCK[∂^{n−1} f₀]`, `f₀ = f|_ℝ` in coordinates. -/
theorem exists_hasSum_fueterSceQianPow_of_isSliceMonogenicOn (hn : n ≠ 0) {D : Set ℂ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (η₀ : unitSphere n) {t₀ : ℝ}
    (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => 𝔈 (fueterSceQianPow n ℓ (p.1 - c, p.2) *
          ∑ A, intTaylorCoeff (sliceComponent f η₀ A) c ℓ • euclideanCliffordBasis n A))
        (𝔈 ((qianLambda n / (n - 1)!) •
          generalizedCKAnalytic (deriv^[n - 1] fun s => 𝔈 (f (s, 0))) p)) := by
  obtain ⟨c, R, hcR, htc', htcR⟩ := exists_ball_sub_of_mem hD ht₀
  set b := euclideanCliffordBasis n
  set lam := qianLambda n / (n - 1)!
  set F : Finset (Fin n) → ℂ → ℂ := fun A => sliceComponent f η₀ A
  have hFd : ∀ A, DifferentiableOn ℂ (F A) D := fun A => differentiableOn_sliceComponent hsymm hf η₀ A
  have hcD : (c : ℂ) ∈ D := hcR (Metric.mem_ball_self (lt_of_le_of_lt (abs_nonneg _) htcR))
  have hre : ∀ A k, (iteratedDeriv k (F A) c).im = 0 := fun A k =>
    im_iteratedDeriv_eq_zero_of_intrinsic hD (hFd A) (fun z _ => sliceComponent_conj f η₀ A z) k hcD
  have hA := fun A => hasSum_fueterSceQianPow_holomorphic_of_ball hn ((hFd A).mono hcR) (hre A)
    htc' htcR
  choose εA hεA hEA using hA
  -- the components, times `e_A`, as analytic functions on the axis
  set g : Finset (Fin n) → ℝ → EuclideanCliffordCoordinates n :=
    fun A => deriv^[n - 1] fun s => (F A s).re • 𝔈 (1 : EuclideanCliffordAlgebra n)
  set E : Finset (Fin n) → EuclideanCliffordCoordinates n ≃L[ℝ] EuclideanCliffordCoordinates n :=
    fun A => coordMulRightEquiv (basisUnit A)
  have hE : ∀ A v, E A v = 𝔈 ((𝔈).symm v * b A) := fun A v => by
    simp [E, coordMulRightEquiv_apply, coe_basisUnit, b]
  have hO : IsOpen {s : ℝ | (s : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  have hanF : ∀ A, AnalyticOnNhd ℝ (fun s : ℝ => (F A s).re • 𝔈 (1 : EuclideanCliffordAlgebra n))
      {s : ℝ | (s : ℂ) ∈ D} := fun A s hs => by
    have h1 : AnalyticAt ℂ (F A) (s : ℂ) := (hFd A).analyticOnNhd hD _ hs
    have h2 : AnalyticAt ℝ (fun t : ℝ => (F A t).re) s :=
      Complex.reCLM.analyticAt _ |>.comp (h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt s))
    exact h2.smul analyticAt_const
  have hang : ∀ A, AnalyticOnNhd ℝ (g A) {s : ℝ | (s : ℂ) ∈ D} := fun A =>
    (hanF A).iterated_deriv (n - 1)
  have hGan : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))),
      AnalyticAt ℝ (fun s => E A (g A s)) t₀ := fun A _ =>
    ((E A).toContinuousLinearMap.analyticAt _).comp (hang A t₀ ht₀)
  obtain ⟨εs, hεs, hEs⟩ := eqOn_generalizedCKAnalytic_sum hn Finset.univ hGan
  set εm := Finset.univ.inf' ⟨∅, Finset.mem_univ _⟩ εA
  have hεm : 0 < εm := (Finset.lt_inf'_iff _).2 fun A _ => hεA A
  set ε := min (min εm εs) (min 1 (R - |t₀ - c|))
  have hε : 0 < ε := lt_min (lt_min hεm hεs) (lt_min one_pos (by linarith))
  refine ⟨c, ε, hε, fun p hp => ?_⟩
  have hpl : |p.1 - t₀| + euclideanNorm p.2 < ε := hp
  have hn0 := euclideanNorm_nonneg p.2
  have ha0 := abs_nonneg (p.1 - t₀)
  have hε1 : ε ≤ εm := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ εs := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ R - |t₀ - c| := (min_le_right _ _).trans (min_le_right _ _)
  have hpA : ∀ A, p ∈ laurentDomain n t₀ (εA A) := fun A =>
    lt_of_lt_of_le hpl (hε1.trans (Finset.inf'_le _ (Finset.mem_univ A)))
  have hps : p ∈ axialDomain n (Metric.ball (t₀, 0) εs) := by
    show (p.1, euclideanSqNorm p.2) ∈ Metric.ball ((t₀, 0) : ℝ × ℝ) εs
    have hsq : euclideanSqNorm p.2 = euclideanNorm p.2 ^ 2 := by
      rw [euclideanNorm, Real.sq_sqrt (euclideanSqNorm_nonneg _)]
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero]
    rw [hsq, abs_of_nonneg (sq_nonneg (euclideanNorm p.2))]
    refine max_lt (by linarith) ?_
    nlinarith
  -- sum the component series
  have hsum := hasSum_sum (s := Finset.univ) fun A _ => (hEA A p (hpA A)).mapL (E A).toContinuousLinearMap
  have hp1 : ((p.1 : ℝ) : ℂ) ∈ Metric.ball (c : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := abs_sub_le p.1 t₀ c
    linarith
  convert hsum using 1
  · funext ℓ
    simp only [ContinuousLinearEquiv.coe_coe, hE, LinearEquiv.symm_apply_apply, ← map_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [smul_mul_assoc, mul_smul_comm]
  · simp only [ContinuousLinearEquiv.coe_coe, hE, LinearEquiv.symm_apply_apply, ← map_sum]
    congr 1
    simp only [smul_mul_assoc, ← Finset.smul_sum]
    congr 1
    have hunit : ∀ A, generalizedCKAnalytic (g A) p * b A =
        generalizedCKAnalytic (fun s => E A (g A s)) p := fun A => by
      rw [← coe_basisUnit A, ← generalizedCKAnalytic_mul_unit]
      simp only [hE, coe_basisUnit]
      rfl
    have hEs' := hEs hps
    simp only at hEs'
    rw [Finset.sum_congr rfl fun A _ => hunit A, ← hEs']
    -- the germ at `p.1`
    apply generalizedCKAnalytic_congr
    filter_upwards [hO.mem_nhds (hcR hp1)] with t ht
    have hax : (fun s : ℝ => 𝔈 (f (s, 0))) =ᶠ[𝓝 t]
        fun s => ∑ A, E A ((F A s).re • 𝔈 (1 : EuclideanCliffordAlgebra n)) := by
      filter_upwards [hO.mem_nhds ht] with s hs
      funext B
      simp only [hE, map_smul, LinearEquiv.symm_apply_apply, smul_mul_assoc, one_mul]
      rw [show (∑ x, (F x s).re • 𝔈 (b x)) = 𝔈 (∑ x, (F x s).re • b x) by
        simp only [map_sum, map_smul], euclideanCliffordCoordinateEquiv_sum_smul_basis]
      exact coord_axis_eq_re_sliceComponent hD hc hsymm hx₀ hf η₀ B hs
    rw [← iteratedDeriv_eq_iterate, hax.iteratedDeriv_eq, iteratedDeriv_fun_sum]
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [iteratedDeriv_continuousLinearEquiv_comp, iteratedDeriv_eq_iterate]
    · intro A _
      exact (((E A).toContinuousLinearMap.analyticAt _).comp (hanF A t ht)).contDiffAt

/-- **`τₙ : SM(Ω_D) → M` in every dimension** [DDG23, p. 8, Theorems 2.6 and 3.3, through Theorem
4.7], `n ≥ 1`: for `f` slice monogenic on `Ω_D` and `t₀ ∈ D ∩ ℝ`, `τₙ[f] = ∑_ℓ τₙ[xˡ](x − c) a_ℓ`,
with the Clifford Taylor coefficients `a_ℓ` of the components about a real `c` near `t₀`, is
monogenic on a neighbourhood of `(t₀, 0)`, and axial there, `λₙ/(n−1)! (A(x₀, |x|) + x B(x₀, |x|))`
with the Bessel operators of [DDG23, (2.8)] applied to `∂^{n−1} f₀`: `τₙ : SM(Ω_D) → AM`. -/
theorem exists_smoothCKMonogenicOnNhd_fueterSceQian_of_isSliceMonogenicOn (hn : n ≠ 0)
    {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (η₀ : unitSphere n) {t₀ : ℝ}
    (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ U : Set (ℝ × EuclideanPoint n), IsOpen U ∧ ((t₀, 0) : ℝ × EuclideanPoint n) ∈ U ∧
      SmoothCKMonogenicOnNhd (fun p => (𝔈).symm (∑' ℓ, 𝔈 (fueterSceQianPow n ℓ (p.1 - c, p.2) *
        ∑ A, intTaylorCoeff (sliceComponent f η₀ A) c ℓ • euclideanCliffordBasis n A))) U ∧
      ∀ p ∈ U, ∑' ℓ, 𝔈 (fueterSceQianPow n ℓ (p.1 - c, p.2) *
          ∑ A, intTaylorCoeff (sliceComponent f η₀ A) c ℓ • euclideanCliffordBasis n A) =
        (qianLambda n / (n - 1)!) • (generalizedCKBesselEvenOp n (euclideanNorm p.2)
          (deriv^[n - 1] fun s => 𝔈 (f (s, 0))) p.1 +
          𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 * (𝔈).symm
            (generalizedCKBesselOddOp n (euclideanNorm p.2)
              (deriv (deriv^[n - 1] fun s => 𝔈 (f (s, 0)))) p.1))) := by
  obtain ⟨c, ε, hε, h⟩ := exists_hasSum_fueterSceQianPow_of_isSliceMonogenicOn hn hD hc hsymm hx₀
    hf η₀ ht₀
  have hO : IsOpen {s : ℝ | (s : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  have hf₀ : AnalyticOnNhd ℝ (fun s : ℝ => 𝔈 (f (s, 0))) {s : ℝ | (s : ℂ) ∈ D} := by
    refine analyticOnNhd_pi_iff.2 fun A s hs => ?_
    have h1 : AnalyticAt ℂ (sliceComponent f η₀ A) (s : ℂ) :=
      (differentiableOn_sliceComponent hsymm hf η₀ A).analyticOnNhd hD _ hs
    have h2 : AnalyticAt ℝ (fun t : ℝ => (sliceComponent f η₀ A t).re) s :=
      Complex.reCLM.analyticAt _ |>.comp (h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt s))
    refine h2.congr ?_
    filter_upwards [hO.mem_nhds hs] with t ht
    exact (coord_axis_eq_re_sliceComponent hD hc hsymm hx₀ hf η₀ A ht).symm
  obtain ⟨U, hU, hUt, hUm, hUb⟩ := generalizedCKAnalytic_eq_bessel hn (hf₀.iterated_deriv (n - 1))
  have hL := isOpen_laurentDomain (n := n) t₀ ε
  refine ⟨c, U ∩ laurentDomain n t₀ ε, hU.inter hL, ⟨hUt t₀ ht₀, ?_⟩, ?_, fun p hp => ?_⟩
  · show |t₀ - t₀| + euclideanNorm (0 : EuclideanPoint n) < ε
    simp [euclideanNorm, euclideanNormSq, hε]
  · refine SmoothCKMonogenicOnNhd.congr_of_eqOn (hU.inter hL)
      (((hUm.mono inter_subset_left).const_smul (hU.inter hL) (qianLambda n / (n - 1)!)))
      fun p hp => ?_
    show _ = (𝔈).symm _
    rw [(h p hp.2).tsum_eq, LinearEquiv.symm_apply_apply]
  · rw [(h p hp.2).tsum_eq, map_smul, hUb p hp.1]

/-! ## (5.3): `τₙ ∘ S = λₙ/((n−1)! σ) Ř ∘ S ∘ ∂^{n−1}` -/

/-- **The derivatives of an intrinsic function are intrinsic** on an open set symmetric under
conjugation: `f⁽ᵏ⁾(z̄) = conj f⁽ᵏ⁾(z)`. -/
theorem iteratedDeriv_conj_of_intrinsic {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) (k : ℕ) {z : ℂ} (hz : z ∈ D) :
    iteratedDeriv k f (conj z) = conj (iteratedDeriv k f z) := by
  have han : AnalyticOnNhd ℂ f D := hf.analyticOnNhd hD
  induction k generalizing z with
  | zero => simpa using hint z hz
  | succ k ih =>
    set G := iteratedDeriv k f
    have hG : ∀ w ∈ D, DifferentiableAt ℂ G w := fun w hw => by
      have := han.iterated_deriv k
      rw [← iteratedDeriv_eq_iterate] at this
      exact (this w hw).differentiableAt
    rw [iteratedDeriv_succ]
    have h1 : HasDerivAt (conj ∘ G ∘ conj) (conj (deriv G z)) (conj z) :=
      HasDerivAt.conj_conj (hG z hz).hasDerivAt
    have hev : (conj ∘ G ∘ conj) =ᶠ[𝓝 (conj z)] G := by
      filter_upwards [hD.mem_nhds (hsymm z hz)] with u hu
      have := ih (z := conj u) (hsymm u hu)
      simp only [Function.comp_apply, Complex.conj_conj] at this ⊢
      exact this.symm
    exact (h1.congr_of_eventuallyEq hev.symm).deriv

/-- **(5.3), the dual Radon form of the Fueter–Sce–Qian map** [DDG23, Theorem 5.3 and (5.3)–(5.4),
p. 15], `n ≥ 1`: for `f` intrinsic holomorphic on an open `D` symmetric under conjugation and
`t₀ ∈ D ∩ ℝ`, near `(t₀, 0)` the series `τₙ[f] = ∑_ℓ a_ℓ τₙ[xˡ](x − c)` converges to
`λₙ/((n−1)! σ(S^{n−1})) Ř[S_C[f⁽ⁿ⁻¹⁾]]`: `τₙ ∘ S = γₙ Ř ∘ S ∘ ∂^{n−1}`. -/
theorem exists_hasSum_fueterSceQianPow_sliceRadon (hn : n ≠ 0) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => 𝔈 (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        ((qianLambda n / (n - 1)! / (sphereMeasure n).real Set.univ) •
          𝔈 (sliceRadon (sliceExtension (iteratedDeriv (n - 1) f)) p)) := by
  obtain ⟨c, ε₁, hε₁, h₁⟩ := exists_hasSum_fueterSceQianPow_planeWave hn hD hf hint ht₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hD _ ht₀
  refine ⟨c, min ε₁ δ, lt_min hε₁ hδ, fun p hp => ?_⟩
  have hpl : |p.1 - t₀| + euclideanNorm p.2 < min ε₁ δ := hp
  have hp₁ : p ∈ laurentDomain n t₀ ε₁ := lt_of_lt_of_le hpl (min_le_left _ _)
  convert h₁ p hp₁ using 2
  rw [sliceRadon, LinearEquiv.apply_symm_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  set z : ℂ := (p.1 : ℂ) + (p.2 ⬝ᵥ spherePoint η : ℝ) * I
  have hz : z ∈ D := by
    apply hball
    rw [Metric.mem_ball, Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [z, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
      Complex.add_im, Complex.mul_im, zero_add, sub_zero]
    have := abs_dotProduct_spherePoint_le p.2 η
    linarith [lt_of_lt_of_le hpl (min_le_right _ _)]
  have hconj : conj z = (p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I := by
    apply Complex.ext <;> simp [z]
  simp only
  rw [← slicePoint_planeWave, sliceExtension_slicePoint (D := D)
    (fun w hw => iteratedDeriv_conj_of_intrinsic hD hsymm hf hint (n - 1) hw) η hz,
    sliceHom_eq_planeWaveHom_conj, ← iteratedDeriv_conj_of_intrinsic hD hsymm hf hint (n - 1) hz,
    hconj]

/-! ## (5.1) for Clifford-valued functions: `GCK = Ř ∘ S` -/

/-- **`GCK = Ř ∘ S` on `A(Ω₁) ⊗ Cl_{0,n}`** [DDG23, Theorem 5.2 and (5.1), pp. 14–15], `n ≥ 1`: for
`f` slice monogenic on `Ω_D` and `t₀ ∈ D ∩ ℝ`, near `(t₀, 0)`, `Ř[f] = σ(S^{n−1}) GCK[f₀]`,
`f₀ = f|_ℝ`, in coordinates. -/
theorem exists_sliceRadon_eq_generalizedCKAnalytic (hn : n ≠ 0) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (η₀ : unitSphere n) {t₀ : ℝ}
    (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      𝔈 (sliceRadon f p) = (sphereMeasure n).real Set.univ •
        𝔈 (generalizedCKAnalytic (fun s => 𝔈 (f (s, 0))) p) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hD _ ht₀
  set b := euclideanCliffordBasis n
  set F : Finset (Fin n) → ℂ → ℂ := fun A => sliceComponent f η₀ A
  have hFd : ∀ A, DifferentiableOn ℂ (F A) D := fun A => differentiableOn_sliceComponent hsymm hf η₀ A
  set E : Finset (Fin n) → EuclideanCliffordCoordinates n ≃L[ℝ] EuclideanCliffordCoordinates n :=
    fun A => coordMulRightEquiv (basisUnit A)
  have hE : ∀ A v, E A v = 𝔈 ((𝔈).symm v * b A) := fun A v => by
    simp [E, coordMulRightEquiv_apply, coe_basisUnit, b]
  have hO : IsOpen {s : ℝ | (s : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  set G : Finset (Fin n) → ℝ → EuclideanCliffordCoordinates n :=
    fun A s => E A ((F A s).re • 𝔈 (1 : EuclideanCliffordAlgebra n))
  have hGan : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))), AnalyticAt ℝ (G A) t₀ := fun A _ => by
    have h1 : AnalyticAt ℂ (F A) (t₀ : ℂ) := (hFd A).analyticOnNhd hD _ ht₀
    have h2 : AnalyticAt ℝ (fun t : ℝ => (F A t).re) t₀ :=
      Complex.reCLM.analyticAt _ |>.comp (h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt t₀))
    exact ((E A).toContinuousLinearMap.analyticAt _).comp (h2.smul analyticAt_const)
  obtain ⟨εs, hεs, hEs⟩ := eqOn_generalizedCKAnalytic_sum hn Finset.univ hGan
  set ε := min (min δ εs) 1
  have hε : 0 < ε := lt_min (lt_min hδ hεs) one_pos
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hpl : |p.1 - t₀| + euclideanNorm p.2 < ε := hp
  have hn0 := euclideanNorm_nonneg p.2
  have ha0 := abs_nonneg (p.1 - t₀)
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hεs' : ε ≤ εs := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := min_le_right _ _
  -- the plane-wave points lie in the disc about `t₀`
  have hpw : ∀ η : unitSphere n,
      (p.1 : ℂ) + (p.2 ⬝ᵥ spherePoint η : ℝ) * I ∈ Metric.ball (t₀ : ℂ) δ := fun η => by
    rw [Metric.mem_ball, Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
      Complex.add_im, Complex.mul_im, zero_add, sub_zero]
    have := abs_dotProduct_spherePoint_le p.2 η
    linarith
  have hpwD : ∀ η : unitSphere n, (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η) ∈
      axialSliceDomain D := fun η => by
    rw [← slicePoint_planeWave, slicePoint_mem_axialSliceDomain_iff hsymm]
    exact hball (hpw η)
  -- each component: `Ř[S_C[F_A]] = σ GCK[Re F_A]`
  have hcomp : ∀ A, 𝔈 (sliceRadon (sliceExtension (F A)) p) = (sphereMeasure n).real Set.univ •
      𝔈 (generalizedCKAnalytic (fun s : ℝ => (F A s).re • 𝔈 (1 : EuclideanCliffordAlgebra n)) p) :=
    fun A => sliceRadon_sliceExtension_eq_generalizedCKAnalytic hn ((hFd A).mono hball)
      (fun z _ => sliceComponent_conj f η₀ A z) (by linarith)
  -- the integrands are continuous on the sphere
  have hcont : ∀ A, Continuous fun η : unitSphere n =>
      𝔈 (sliceExtension (F A) (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η)) := fun A => by
    have hs := contDiffOn_ckCoordinates_smoothCKLaplacian_iterate_holomorphic (n := n) hD (hFd A) 0
    simp only [Function.iterate_zero, id] at hs
    have hmap : Continuous fun η : unitSphere n =>
        ((p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η) : ℝ × EuclideanPoint n) :=
      continuous_const.prodMk ((continuous_const.dotProduct continuous_spherePoint).smul
        continuous_spherePoint)
    have h1 := hs.continuousOn.comp_continuous hmap (fun η => by
      rw [← axialSliceDomain_eq_axialDomain hsymm]; exact hpwD η)
    refine h1.congr fun η => ?_
    simp only [Function.comp_apply, ckCoordinates]
    rw [sliceExtension_eq_smoothAxial (fun z _ => sliceComponent_conj f η₀ A z) (hpwD η)]
  have hint : ∀ A, MeasureTheory.Integrable (fun η : unitSphere n =>
      E A (𝔈 (sliceExtension (F A) (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η)))) (sphereMeasure n) :=
    fun A => (((E A).continuous.comp (hcont A)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  -- split the integral
  have hsplit : 𝔈 (sliceRadon f p) =
      ∑ A, E A (𝔈 (sliceRadon (sliceExtension (F A)) p)) := by
    rw [sliceRadon, LinearEquiv.apply_symm_apply]
    have : (fun η : unitSphere n => 𝔈 (f (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η))) =
        fun η => ∑ A, E A (𝔈 (sliceExtension (F A) (p.1, (p.2 ⬝ᵥ spherePoint η) • spherePoint η))) := by
      funext η
      rw [eq_sum_sliceExtension_sliceComponent hD hc hsymm hx₀ hf η₀ (hpwD η), map_sum]
      exact Finset.sum_congr rfl fun A _ => by rw [hE, LinearEquiv.symm_apply_apply]
    rw [this, MeasureTheory.integral_finsetSum _ fun A _ => hint A]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [sliceRadon, LinearEquiv.apply_symm_apply, (E A).integral_comp_comm]
  rw [hsplit]
  simp only [hcomp, map_smul]
  rw [← Finset.smul_sum]
  congr 1
  -- the sum of the components' extensions
  have hunit : ∀ A, E A (𝔈 (generalizedCKAnalytic (fun s : ℝ =>
      (F A s).re • 𝔈 (1 : EuclideanCliffordAlgebra n)) p)) = 𝔈 (generalizedCKAnalytic (G A) p) := by
    intro A
    rw [hE, LinearEquiv.symm_apply_apply, ← coe_basisUnit A, ← generalizedCKAnalytic_mul_unit]
    simp only [hE, coe_basisUnit, G]
    rfl
  have hps : p ∈ axialDomain n (Metric.ball (t₀, 0) εs) := by
    show (p.1, euclideanSqNorm p.2) ∈ Metric.ball ((t₀, 0) : ℝ × ℝ) εs
    have hsq : euclideanSqNorm p.2 = euclideanNorm p.2 ^ 2 := by
      rw [euclideanNorm, Real.sq_sqrt (euclideanSqNorm_nonneg _)]
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero]
    rw [hsq, abs_of_nonneg (sq_nonneg (euclideanNorm p.2))]
    refine max_lt (by linarith) ?_
    nlinarith
  have hEs' := hEs hps
  simp only at hEs'
  rw [Finset.sum_congr rfl fun A _ => hunit A, ← map_sum, ← hEs']
  refine congrArg (fun v => 𝔈 v) ?_
  apply generalizedCKAnalytic_congr
  have hp1 : (p.1 : ℂ) ∈ D := by
    apply hball
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  filter_upwards [hO.mem_nhds hp1] with t ht
  funext B
  simp only [G, hE, map_smul, LinearEquiv.symm_apply_apply, smul_mul_assoc, one_mul]
  rw [show (∑ x, (F x t).re • 𝔈 (b x)) = 𝔈 (∑ x, (F x t).re • b x) by
    simp only [map_sum, map_smul], euclideanCliffordCoordinateEquiv_sum_smul_basis]
  exact (coord_axis_eq_re_sliceComponent hD hc hsymm hx₀ hf η₀ B ht).symm

end CliffordAnalysis
