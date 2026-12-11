/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.IntegralRepresentation
public import CliffordAnalysis.Harmonic.TeodorescuComponents

/-!
# The Hermitean Clifford–Koppelman formulae

[BDeSLES09, Theorem 10]. For `f` of class `C¹` near `closure Ω⁺` and `Z ∈ Ω⁺`,
`(−1)^{n(n+1)/2}(2i)ⁿ f(Z) = ∫_{∂Ω} 𝓔(W − Z) dσ_W f − ∫_Ω 𝓔(W − Z) ∂_W f dW
− ∂_Z ∫_Ω 𝓔(W − Z) f dW`, and the same with `𝓔†`, `dσ_W†`, `∂_W†`, `∂_Z†` and the opposite sign
on the boundary term.

The proof: the terms of the formula are the Cauchy–Bitsadze operators `C`, `C|`, the Teodorescu
operators `T`, `T|` and their derivatives, and two mixed boundary operators
`∫_{∂Ω} E| ν f`, `∫_{∂Ω} E ν| f`; after the Borel–Pompeiu formulae and the Teodorescu inversions
what is left is the identity (`mixedKoppelman`)

`∫ E| ν φ − ∫ E ν| φ − T[∂_{X|} φ] + T|[∂_X φ] + ∂_X T|[φ] − ∂_{X|} T[φ] = 0`

for real `φ`. It follows from the derivative of the Teodorescu transform over `Ω⁺`
(`hasFDerivAt_setTeodorescu_domainInner`: `∂ₖ ∫_Ω E(Y − X) b φ = ∫_Ω E b ∂ₖφ − ∫_{∂Ω} νₖ E b φ`),
the expansion `E = Σ_α E_α e_α` and the symmetry `∂ₖT_α = ∂_αT_ₖ` of the components
(`fderiv_teodorescuComp_comm`): the identity becomes `Σ_{α,k} c_{αk} ∂ₖT_α = 0` with
`c_{αk} = 𝒥[e_α]eₖ + eₖ𝒥[e_α] − e_α𝒥[eₖ] − 𝒥[eₖ]e_α` antisymmetric.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis Metric

open scoped TensorProduct InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔠" => EuclideanCliffordCoordinates (n + 1 + n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1))

/-! ## Left multiplication in coordinates -/

/-- Left multiplication by `q` on the coordinates. -/
def lmulCoord (q : ℛ) : 𝔠 →L[ℝ] 𝔠 := cliffordMulCoord (n + 1 + n + 1) (𝔈 q)

private theorem lmulCoord_apply (q b : ℛ) : lmulCoord q (𝔈 b) = 𝔈 (q * b) :=
  cliffordMulCoord_apply q b

private theorem lmulCoord_apply' (q : ℛ) (c : 𝔠) : lmulCoord q c = 𝔈 (q * (𝔈).symm c) := by
  rw [← lmulCoord_apply, LinearEquiv.apply_symm_apply]

private theorem lmulCoord_lmulCoord (a b : ℛ) (c : 𝔠) :
    lmulCoord a (lmulCoord b c) = lmulCoord (a * b) c := by
  rw [lmulCoord_apply' b, lmulCoord_apply, lmulCoord_apply', mul_assoc]

private theorem lmulCoord_add (a b : ℛ) (c : 𝔠) : lmulCoord (a + b) c = lmulCoord a c + lmulCoord b c := by
  simp only [lmulCoord_apply', add_mul, map_add]

private theorem lmulCoord_neg (a : ℛ) (c : 𝔠) : lmulCoord (-a) c = -lmulCoord a c := by
  simp only [lmulCoord_apply', neg_mul, map_neg]

private theorem lmulCoord_sub (a b : ℛ) (c : 𝔠) : lmulCoord (a - b) c = lmulCoord a c - lmulCoord b c := by
  simp only [lmulCoord_apply', sub_mul, map_sub]

/-! ## The derivative of the Teodorescu transform over `Ω⁺` -/

section Derivative

variable {D : SmoothDomain (n + 1 + n + 1)} {U : Set (EuclideanPoint (n + 1 + n + 1))}

/-- `∂ᵥ ∫_Ω E(Y − X) ψ(Y) dV = ∫_Ω E(Y − X) ∂ᵥψ dV − ∫_{∂Ω} ⟪ν, v⟫ E(ζ − X) ψ(ζ) dS` for `ψ` of
class `C¹` near `closure Ω⁺`, by a cutoff from `hasFDerivAt_setTeodorescu_domainInner`. -/
theorem hasFDerivAt_setTeodorescu_of_contDiffOn (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {ψ : 𝔼 → ℛ} (hψ : CliffordContDiffOn 1 ψ U) {x : 𝔼}
    (hx : x ∈ domainInner D) :
    ∃ L : 𝔼 →L[ℝ] 𝔠, HasFDerivAt (setTeodorescu (domainInner D) (cliffordCoordinates ψ)) L x ∧
      ∀ v, L v = setTeodorescu (domainInner D)
        (fun y => fderiv ℝ (cliffordCoordinates ψ) y v) x -
          teodorescuBoundaryTerm D (cliffordCoordinates ψ) v x := by
  obtain ⟨δ, hδ, hδU, χ, hχ, -, hχU, -, hχ1⟩ :=
    exists_contDiff_cutoff (isCompact_closure_domainInner D) hU hsub
  set Φ : 𝔼 → 𝔠 := cliffordCoordinates fun y => χ y • ψ y
  have hΦ : ContDiff ℝ 1 Φ := contDiff_cliffordCoordinates_smul_of_tsupport_subset hχ hU hχU hψ
  have hV : IsOpen (thickening δ (closure (domainInner D))) := isOpen_thickening
  have hKV : closure (domainInner D) ⊆ thickening δ (closure (domainInner D)) :=
    self_subset_thickening hδ _
  have heq : EqOn Φ (cliffordCoordinates ψ) (thickening δ (closure (domainInner D))) :=
    fun y hy => by simp [Φ, cliffordCoordinates_apply, hχ1 y hy]
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_setTeodorescu_domainInner (D := D) hΦ
    (notMem_domainBoundary_of_mem_domainInner D hx)
  have hT : setTeodorescu (domainInner D) Φ = setTeodorescu (domainInner D) (cliffordCoordinates
      ψ) :=
    setTeodorescu_domainInner_congr D fun y hy => heq (hKV (subset_closure hy))
  refine ⟨L, hT ▸ hL, fun v => ?_⟩
  rw [hLv v]
  congr 1
  · exact congrFun (setTeodorescu_domainInner_congr D fun y hy => by
      simp only [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem
        (hV.mem_nhds (hKV (subset_closure hy))) heq)]) x
  · simp only [teodorescuBoundaryTerm]
    refine integral_congr_ae (D.ae_mem_boundary.mono fun ζ hζ => ?_)
    simp only [heq (hKV (domainBoundary_subset_closure_domainInner D
      ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)))]

end Derivative

/-! ## The mixed identity on real functions -/

section Mixed

variable {D : SmoothDomain (n + 1 + n + 1)} {U : Set (EuclideanPoint (n + 1 + n + 1))}
  {φ : EuclideanPoint (n + 1 + n + 1) → EuclideanCliffordAlgebra (n + 1 + n + 1)}
local notation "σ" => ((sJSpin n : spinGroup (euclideanQuadraticForm (n + 1 + n + 1))) : ℛ)
local notation "σ'" => star ((sJSpin n : spinGroup (euclideanQuadraticForm (n + 1 + n + 1))) : ℛ)

/-- The generator `eₖ`. -/
abbrev kopGen (k : Fin (n + 1 + n + 1)) : ℛ := euclideanCliffordGenerator k

/-- `𝒥[eₖ] = s_J eₖ s̄_J`. -/
private abbrev genJ (k : Fin (n + 1 + n + 1)) : ℛ := σ * kopGen k * σ'

variable (D φ) in
/-- `W_b(X) = ∫_Ω E(Y − X) b φ(Y) dV(Y)` in coordinates. -/
def kopW (b : ℛ) (x : 𝔼) : 𝔠 := ∫ y in domainInner D, 𝔈 (fundamentalSolution _ (y - x) * (b * φ y))

variable (D φ) in
/-- `∫_Ω E(Y − X) b ∂ₖφ(Y) dV(Y)`. -/
def kopV (b : ℛ) (k : Fin (n + 1 + n + 1)) (x : 𝔼) : 𝔠 :=
  ∫ y in domainInner D, 𝔈 (fundamentalSolution _ (y - x) * (b * smoothPartial k φ y))

variable (D φ) in
/-- `∫_{∂Ω} νₖ E(ζ − X) b φ(ζ) dS(ζ)`. -/
def kopB (b : ℛ) (k : Fin (n + 1 + n + 1)) (x : 𝔼) : 𝔠 :=
  ∫ ζ, (𝔢 (D.normal ζ)) k • 𝔈 (fundamentalSolution _ (𝔢 ζ - x) * (b * φ (𝔢 ζ))) ∂D.surfaceMeasure

private theorem kopW_eq_setTeodorescu (b : ℛ) :
    kopW D φ b = setTeodorescu (domainInner D) (cliffordCoordinates fun y => b * φ y) := by
  funext x
  simp only [kopW, setTeodorescu, cliffordCoordinates_apply, cliffordMulCoord_apply]

theorem fderiv_kopW (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) {x : 𝔼} (hx : x ∈ domainInner D) (b : ℛ) (k : Fin (n + 1 + n +
        1)) :
    DifferentiableAt ℝ (kopW D φ b) x ∧
      fderiv ℝ (kopW D φ b) x (Pi.single k 1) = kopV D φ b k x - kopB D φ b k x := by
  have hb : CliffordContDiffOn 1 (fun y => b * φ y) U := by
    unfold CliffordContDiffOn
    have e : cliffordCoordinates (fun y => b * φ y) = fun y => lmulCoord b (cliffordCoordinates φ
        y) :=
      funext fun y => by rw [cliffordCoordinates_apply, cliffordCoordinates_apply, lmulCoord_apply]
    rw [e]; exact (lmulCoord b).contDiff.comp_contDiffOn hφ
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_setTeodorescu_of_contDiffOn hU hsub hb hx
  rw [kopW_eq_setTeodorescu]
  refine ⟨hL.differentiableAt, ?_⟩
  rw [hL.fderiv, hLv]
  congr 1
  · simp only [setTeodorescu, kopV]
    refine setIntegral_congr_fun (isOpen_domainInner D).measurableSet fun y hy => ?_
    have hyU := hsub (subset_closure hy)
    have hd : DifferentiableAt ℝ (cliffordCoordinates φ) y :=
      (hφ.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
    have e : cliffordCoordinates (fun y => b * φ y) = (lmulCoord b) ∘ cliffordCoordinates φ :=
      funext fun y => by
        rw [Function.comp_apply, cliffordCoordinates_apply, cliffordCoordinates_apply,
            lmulCoord_apply]
    rw [e, fderiv_comp y (lmulCoord b).differentiableAt hd, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, ← standardBasisVector,
      ← cliffordCoordinates_smoothPartial_apply k φ y hd]
    simp only [cliffordCoordinates_apply, lmulCoord_apply, cliffordMulCoord_apply]
  · simp only [teodorescuBoundaryTerm, kopB, cliffordCoordinates_apply, cliffordMulCoord_apply]
    congr 1; funext ζ
    congr 1
    rw [show (𝔢).symm (Pi.single k 1) = EuclideanSpace.single k 1 from rfl,
      EuclideanSpace.inner_single_right]
    simp


/-- `y ↦ E_α(y − X) u(y)` is integrable on `Ω⁺` for `u` continuous near `closure Ω⁺`. -/
private theorem integrableOn_fundamentalSolutionComp_sub_smul (α : Fin (n + 1 + n + 1)) (x : 𝔼)
    (hsub : closure (domainInner D) ⊆ U) {u : 𝔼 → 𝔠} (hu : ContinuousOn u U) :
    IntegrableOn (fun y => fundamentalSolutionComp _ α (y - x) • u y) (domainInner D) :=
  ((integrableOn_fundamentalSolutionComp_sub α x).smul_continuousOn (hu.mono hsub)
    (isCompact_closure_domainInner D)).mono_set subset_closure

/-- **The expansion** `W_b = −Σ_α e_α b T_α[φ]` through `E = Σ_α E_α e_α`. -/
theorem kopW_eq_sum (hsub : closure (domainInner D) ⊆ U) (hφ : CliffordContDiffOn 1 φ U)
    (b : ℛ) (x : 𝔼) :
    kopW D φ b x = -∑ α, lmulCoord (kopGen α * b)
      (teodorescuComp _ (domainInner D) α (cliffordCoordinates φ) x) := by
  have hi : ∀ α, IntegrableOn (fun y => fundamentalSolutionComp _ α (y - x) •
      cliffordCoordinates φ y) (domainInner D) := fun α =>
    integrableOn_fundamentalSolutionComp_sub_smul α x hsub hφ.continuousOn
  have e : ∀ y, 𝔈 (fundamentalSolution _ (y - x) * (b * φ y)) = ∑ α, lmulCoord (kopGen α * b)
      (fundamentalSolutionComp _ α (y - x) • cliffordCoordinates φ y) := fun y => by
    rw [fundamentalSolution_eq_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, cliffordCoordinates_apply, lmulCoord_apply, smul_mul_assoc, map_smul, mul_assoc]
    rfl
  simp only [kopW, e, teodorescuComp, map_neg, Finset.sum_neg_distrib, neg_neg]
  rw [integral_finsetSum _ fun α _ => (lmulCoord _).integrable_comp (hi α)]
  exact Finset.sum_congr rfl fun α _ => (lmulCoord _).integral_comp_comm (hi α)

private theorem fderiv_kopW_eq_sum (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) {x : 𝔼} (hx : x ∈ domainInner D) (b : ℛ) (v : 𝔼) :
    fderiv ℝ (kopW D φ b) x v = -∑ α, lmulCoord (kopGen α * b)
      (fderiv ℝ (teodorescuComp _ (domainInner D) α (cliffordCoordinates φ)) x v) := by
  have hΩ := isOpen_domainInner D
  have hc : ContDiffOn ℝ 1 (cliffordCoordinates φ) (domainInner D) :=
    hφ.mono (subset_closure.trans hsub)
  have hi : IntegrableOn (cliffordCoordinates φ) (domainInner D) :=
    ((hφ.continuousOn.mono hsub).integrableOn_compact (isCompact_closure_domainInner D)).mono_set
      subset_closure
  have hd : ∀ α, DifferentiableAt ℝ (teodorescuComp _ (domainInner D) α (cliffordCoordinates φ)) x
      :=
    fun α => (differentiableAt_teodorescuComp_and_tendsto (by omega) hΩ hc hi hx α).2.1
  have hF : HasFDerivAt (fun x => -∑ α, lmulCoord (kopGen α * b)
      (teodorescuComp _ (domainInner D) α (cliffordCoordinates φ) x))
      (-∑ α, (lmulCoord (kopGen α * b)).comp
        (fderiv ℝ (teodorescuComp _ (domainInner D) α (cliffordCoordinates φ)) x)) x :=
    (HasFDerivAt.fun_sum fun α _ => (lmulCoord _).hasFDerivAt.comp x (hd α).hasFDerivAt).neg
  rw [show kopW D φ b = _ from funext (kopW_eq_sum hsub hφ b), hF.fderiv]
  simp

/-- **The antisymmetry argument**: `Σ_{k,α} c_{αk} D_{αk} = 0` for `c` antisymmetric and `D`
symmetric. -/
theorem sum_lmulCoord_antisymm {c : Fin (n + 1 + n + 1) → Fin (n + 1 + n + 1) → ℛ}
    {d : Fin (n + 1 + n + 1) → Fin (n + 1 + n + 1) → 𝔠} (hc : ∀ α k, c k α = -c α k)
    (hd : ∀ α k, d k α = d α k) : ∑ k, ∑ α, lmulCoord (c α k) (d α k) = 0 := by
  have h : ∑ k, ∑ α, lmulCoord (c α k) (d α k) = -∑ k, ∑ α, lmulCoord (c α k) (d α k) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => ?_
    rw [hc, hd, lmulCoord_neg]
  have h2 : (2 : ℝ) • ∑ k, ∑ α, lmulCoord (c α k) (d α k) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero


private theorem continuousOn_coord_smoothPartial (hU : IsOpen U) (hφ : CliffordContDiffOn 1 φ U)
    (k : Fin (n + 1 + n + 1)) : ContinuousOn (fun y => 𝔈 (smoothPartial k φ y)) U := by
  have hc := (show ContDiffOn ℝ 1 (cliffordCoordinates φ) U from hφ).continuousOn_fderiv_of_isOpen
      hU
    le_rfl
  refine (hc.clm_apply (continuousOn_const (c := (standardBasisVector k : 𝔼)))).congr
    fun y hy => ?_
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply k φ y
    ((hφ.differentiableOn one_ne_zero y hy).differentiableAt (hU.mem_nhds hy))]

private theorem continuousOn_coord_lmul (b : ℛ) {α : Type*} [TopologicalSpace α] {S : Set α}
    {a : α → ℛ} (ha : ContinuousOn (fun x => 𝔈 (a x)) S) :
    ContinuousOn (fun x => 𝔈 (b * a x)) S :=
  ((lmulCoord b).continuous.comp_continuousOn ha).congr fun _ _ => (lmulCoord_apply _ _).symm

private theorem integrable_kopB_integrand (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) {Y : 𝔼} (hY : Y ∈ domainInner D) (b : ℛ)
    (k : Fin (n + 1 + n + 1)) :
    Integrable (fun ζ => (𝔢 (D.normal ζ)) k • 𝔈 (fundamentalSolution _ (𝔢 ζ - Y) * (b * φ (𝔢 ζ))))
      D.surfaceMeasure := by
  refine D.integrable_of_continuousOn (ContinuousOn.fun_smul ?_ (continuousOn_coord_mul (n := n +
      1 + n)
    (continuousOn_coord_fundamentalSolution_trace (notMem_domainBoundary_of_mem_domainInner D hY))
    (continuousOn_coord_lmul b (continuousOn_coord_trace hsub hφ))))
  exact (continuous_apply k).comp_continuousOn ((𝔢).continuous.comp_continuousOn
    (D.continuousOn_normal.mono fun ζ hζ => D.gradient_ne_zero ζ hζ))

private theorem integrableOn_kopV_integrand (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) (Y : 𝔼) (b : ℛ) (k : Fin (n + 1 + n + 1)) :
    IntegrableOn (fun y => 𝔈 (fundamentalSolution _ (y - Y) * (b * smoothPartial k φ y)))
      (domainInner D) :=
  integrableOn_kernel_mul hsub (continuousOn_coord_lmul b (continuousOn_coord_smoothPartial hU hφ
      k))

private theorem cliffordNormal_eq_sum (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    cliffordNormal D ζ = ∑ k, (𝔢 (D.normal ζ)) k • kopGen k :=
  ι_eq_sum_generator (N := n + 1) _

/-- `∫_{∂Ω} E|(ζ − Y) ν φ dS = Σₖ s_J ∫_{∂Ω} νₖ E s̄_J eₖ φ dS`. -/
private theorem integral_rotKernel_normal (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    ∫ ζ, 𝔈 (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * cliffordNormal D ζ * φ (𝔢 ζ))
        ∂D.surfaceMeasure = ∑ k, lmulCoord σ (kopB D φ (σ' * kopGen k) k Y) := by
  have e : ∀ ζ, 𝔈 (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * cliffordNormal D ζ * φ (𝔢 ζ)) =
      ∑ k, lmulCoord σ ((𝔢 (D.normal ζ)) k •
        𝔈 (fundamentalSolution _ (𝔢 ζ - Y) * ((σ' * kopGen k) * φ (𝔢 ζ)))) := fun ζ => by
    rw [cliffordNormal_eq_sum, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, lmulCoord_apply, ← map_smul]
    congr 1
    simp only [rotFundamentalSolution, spinAd, LinearMap.coe_mk, AddHom.coe_mk, mul_smul_comm,
      smul_mul_assoc, mul_assoc]
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => (lmulCoord σ).integrable_comp
    (integrable_kopB_integrand hsub hφ hY _ k)]
  exact Finset.sum_congr rfl fun k _ =>
    (lmulCoord σ).integral_comp_comm (integrable_kopB_integrand hsub hφ hY _ k)

/-- `∫_{∂Ω} E(ζ − Y) ν| φ dS = Σₖ ∫_{∂Ω} νₖ E 𝒥[eₖ] φ dS`. -/
private theorem integral_kernel_rotNormal (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    ∫ ζ, 𝔈 (fundamentalSolution _ (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ * φ (𝔢 ζ))
        ∂D.surfaceMeasure = ∑ k, kopB D φ (genJ k) k Y := by
  have e : ∀ ζ, 𝔈 (fundamentalSolution _ (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ * φ (𝔢 ζ)) =
      ∑ k, (𝔢 (D.normal ζ)) k • 𝔈 (fundamentalSolution _ (𝔢 ζ - Y) * (genJ k * φ (𝔢 ζ))) :=
    fun ζ => by
      rw [rotNormal, spinAd, LinearMap.coe_mk, AddHom.coe_mk, cliffordNormal_eq_sum, Finset.mul_sum,
        Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_smul]
      congr 1
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  simp_rw [e]
  exact integral_finsetSum _ fun k _ => integrable_kopB_integrand hsub hφ hY _ k

private theorem rotDirac_eq_sum_genJ {f : 𝔼 → ℛ} {x : 𝔼} (hf : DifferentiableAt ℝ (cliffordCoordinates f)
    x) :
    rotDirac (sJSpin n) f x = ∑ k, genJ k * smoothPartial k f x := by
  rw [rotDirac_sJSpin_eq_sum hf]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← spinAd_sJSpin]; rfl

private theorem smoothDirac_eq_sum_gen (f : 𝔼 → ℛ) (x : 𝔼) :
    smoothDirac f x = ∑ k, kopGen k * smoothPartial k f x := by
  simp only [smoothDirac, smul_eq_mul]; rfl

/-- `𝔈 T[∂_{X|} φ](Y) = −Σₖ ∫_Ω E 𝒥[eₖ] ∂ₖφ`. -/
private theorem coord_euclidTeodorescu_rotDirac (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) (Y : 𝔼) :
    𝔈 (euclidTeodorescu (domainInner D) (rotDirac (sJSpin n) φ) Y) =
      -∑ k, kopV D φ (genJ k) k Y := by
  rw [euclidTeodorescu, LinearEquiv.apply_symm_apply, setIntegral_congr_fun
    (isOpen_domainInner D).measurableSet (g := fun y => ∑ k,
      𝔈 (fundamentalSolution _ (y - Y) * (genJ k * smoothPartial k φ y))) fun y hy => ?_,
    integral_finsetSum _ fun k _ => integrableOn_kopV_integrand hU hsub hφ Y _ k]
  · rfl
  · have hyU := hsub (subset_closure hy)
    rw [rotDirac_eq_sum_genJ ((hφ.differentiableOn one_ne_zero y hyU).differentiableAt
      (hU.mem_nhds hyU)), Finset.mul_sum, map_sum]

variable (D) in
/-- `T|_Ω[ψ](X) = −∫_Ω E|(Y − X) ψ(Y) dV(Y)` on real functions. -/
def euclidTeodorescuJ (ψ : 𝔼 → ℛ) (x : 𝔼) : ℛ :=
  (𝔈).symm (-∫ y in domainInner D, 𝔈 (rotFundamentalSolution (sJSpin n) (y - x) * ψ y))

/-- `𝔈 T|[∂_X φ](Y) = −Σₖ s_J ∫_Ω E s̄_J eₖ ∂ₖφ`. -/
private theorem coord_euclidTeodorescuJ_smoothDirac (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) (Y : 𝔼) :
    𝔈 (euclidTeodorescuJ D (smoothDirac φ) Y) =
      -∑ k, lmulCoord σ (kopV D φ (σ' * kopGen k) k Y) := by
  have e : ∀ y, 𝔈 (rotFundamentalSolution (sJSpin n) (y - Y) * smoothDirac φ y) = ∑ k,
      lmulCoord σ (𝔈 (fundamentalSolution _ (y - Y) * ((σ' * kopGen k) * smoothPartial k φ y))) :=
    fun y => by
      rw [smoothDirac_eq_sum_gen, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lmulCoord_apply]
      simp only [rotFundamentalSolution, spinAd, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
  rw [euclidTeodorescuJ, LinearEquiv.apply_symm_apply]
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => (lmulCoord σ).integrable_comp
    (integrableOn_kopV_integrand hU hsub hφ Y _ k)]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ =>
    (lmulCoord σ).integral_comp_comm (integrableOn_kopV_integrand hU hsub hφ Y _ k))

private theorem coord_euclidTeodorescuJ (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) (x : 𝔼) :
    𝔈 (euclidTeodorescuJ D φ x) = -lmulCoord σ (kopW D φ σ' x) := by
  have e : ∀ y, 𝔈 (rotFundamentalSolution (sJSpin n) (y - x) * φ y) =
      lmulCoord σ (𝔈 (fundamentalSolution _ (y - x) * (σ' * φ y))) := fun y => by
    rw [lmulCoord_apply]
    simp only [rotFundamentalSolution, spinAd, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
  rw [euclidTeodorescuJ, LinearEquiv.apply_symm_apply, kopW]
  simp_rw [e]
  rw [(lmulCoord σ).integral_comp_comm (integrableOn_kernel_mul hsub
    (continuousOn_coord_lmul _ hφ.continuousOn))]


private theorem coord_smoothDirac_euclidTeodorescuJ (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    𝔈 (smoothDirac (euclidTeodorescuJ D φ) Y) =
      -∑ k, lmulCoord (kopGen k * σ) (fderiv ℝ (kopW D φ σ') Y (Pi.single k 1)) := by
  have hW := (fderiv_kopW hU hsub hφ hY σ' 0).1
  have e : (fun y => 𝔈 (euclidTeodorescuJ D φ y)) = fun y => -lmulCoord σ (kopW D φ σ' y) :=
    funext (coord_euclidTeodorescuJ hsub hφ)
  have hF : HasFDerivAt (fun y => 𝔈 (euclidTeodorescuJ D φ y))
      (-(lmulCoord σ).comp (fderiv ℝ (kopW D φ σ') Y)) Y := by
    rw [e]; exact ((lmulCoord σ).hasFDerivAt.comp Y hW.hasFDerivAt).neg
  rw [smoothDirac_eq_sum_gen, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smoothPartial_eq_fderiv k hF.differentiableAt, hF.fderiv, ← lmulCoord_apply,
    LinearEquiv.apply_symm_apply]
  simp [lmulCoord_lmulCoord]

private theorem coord_rotDirac_euclidTeodorescu (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    𝔈 (rotDirac (sJSpin n) (euclidTeodorescu (domainInner D) φ) Y) =
      -∑ k, lmulCoord (genJ k) (fderiv ℝ (kopW D φ 1) Y (Pi.single k 1)) := by
  have hW := (fderiv_kopW hU hsub hφ hY 1 0).1
  have e : (fun y => 𝔈 (euclidTeodorescu (domainInner D) φ y)) = fun y => -kopW D φ 1 y :=
    funext fun y => by simp [euclidTeodorescu, kopW]
  have hF : HasFDerivAt (fun y => 𝔈 (euclidTeodorescu (domainInner D) φ y))
      (-fderiv ℝ (kopW D φ 1) Y) Y := by
    rw [e]; exact hW.hasFDerivAt.neg
  rw [rotDirac_eq_sum_genJ (by simpa [cliffordCoordinates] using hF.differentiableAt), map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smoothPartial_eq_fderiv k hF.differentiableAt, hF.fderiv, ← lmulCoord_apply,
    LinearEquiv.apply_symm_apply]
  simp

/-- **The mixed identity**: for `φ` real, of class `C¹` near `closure Ω⁺`, and `Y ∈ Ω⁺`,
`∫_{∂Ω} E| ν φ − ∫_{∂Ω} E ν| φ − T[∂_{X|}φ] + T|[∂_X φ] + ∂_X T|[φ] − ∂_{X|} T[φ] = 0`. -/
theorem mixedKoppelman (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hφ : CliffordContDiffOn 1 φ U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    (∫ ζ, 𝔈 (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * cliffordNormal D ζ * φ (𝔢 ζ))
        ∂D.surfaceMeasure) -
      (∫ ζ, 𝔈 (fundamentalSolution _ (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ * φ (𝔢 ζ))
        ∂D.surfaceMeasure) -
      𝔈 (euclidTeodorescu (domainInner D) (rotDirac (sJSpin n) φ) Y) +
      𝔈 (euclidTeodorescuJ D (smoothDirac φ) Y) +
      𝔈 (smoothDirac (euclidTeodorescuJ D φ) Y) -
      𝔈 (rotDirac (sJSpin n) (euclidTeodorescu (domainInner D) φ) Y) = 0 := by
  rw [integral_rotKernel_normal hsub hφ hY, integral_kernel_rotNormal hsub hφ hY,
    coord_euclidTeodorescu_rotDirac hU hsub hφ, coord_euclidTeodorescuJ_smoothDirac hU hsub hφ,
    coord_smoothDirac_euclidTeodorescuJ hU hsub hφ hY, coord_rotDirac_euclidTeodorescu hU hsub hφ
        hY]
  set d : Fin (n + 1 + n + 1) → Fin (n + 1 + n + 1) → 𝔠 := fun α k =>
    fderiv ℝ (teodorescuComp _ (domainInner D) α (cliffordCoordinates φ)) Y (Pi.single k 1)
  have hV : ∀ b k, kopV D φ b k Y =
      -∑ α, lmulCoord (kopGen α * b) (d α k) + kopB D φ b k Y := fun b k => by
    rw [← fderiv_kopW_eq_sum hsub hφ hY, (fderiv_kopW hU hsub hφ hY b k).2]; abel
  have hW : ∀ b k, fderiv ℝ (kopW D φ b) Y (Pi.single k 1) = -∑ α, lmulCoord (kopGen α * b) (d α k) :=
    fun b k => fderiv_kopW_eq_sum hsub hφ hY b _
  have key : ∀ k, lmulCoord σ (kopB D φ (σ' * kopGen k) k Y) - kopB D φ (genJ k) k Y +
      kopV D φ (genJ k) k Y - lmulCoord σ (kopV D φ (σ' * kopGen k) k Y) -
      lmulCoord (kopGen k * σ) (fderiv ℝ (kopW D φ σ') Y (Pi.single k 1)) +
      lmulCoord (genJ k) (fderiv ℝ (kopW D φ 1) Y (Pi.single k 1)) =
      ∑ α, lmulCoord (σ * kopGen α * σ' * kopGen k - kopGen α * genJ k + kopGen k * σ * kopGen α * σ' -
        genJ k * kopGen α) (d α k) := fun k => by
    rw [hV, hV, hW, hW]
    simp only [map_add, map_neg, map_sum, lmulCoord_lmulCoord, lmulCoord_add, lmulCoord_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one, mul_assoc,
      genJ]
    abel
  have hc : ∀ α k, (σ * kopGen k * σ' * kopGen α - kopGen k * genJ α + kopGen α * σ * kopGen k * σ' -
      genJ α * kopGen k) = -(σ * kopGen α * σ' * kopGen k - kopGen α * genJ k + kopGen k * σ * kopGen α * σ' -
        genJ k * kopGen α) := fun α k => by
    simp only [genJ, mul_assoc]; abel
  have hd : ∀ α k, d k α = d α k := fun α k => by
    simp only [d]
    exact fderiv_teodorescuComp_comm (by omega) (isOpen_domainInner D)
      (hφ.mono (subset_closure.trans hsub))
      (((hφ.continuousOn.mono hsub).integrableOn_compact (isCompact_closure_domainInner D)).mono_set
        subset_closure) hY k α
  have hsum := sum_lmulCoord_antisymm hc hd
  rw [← Finset.sum_congr rfl fun k _ => key k] at hsum
  rw [← hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

end Mixed

/-! ## The Hermitean Clifford–Koppelman formulae -/

section HermiteanKoppelman

variable {D : SmoothDomain (n + 1 + n + 1)} {U : Set (EuclideanPoint (n + 1 + n + 1))}

private theorem reF_cTeodJ_eq (u : 𝔼 → 𝔸) :
    reF (cTeodJ (domainInner D) u) = euclidTeodorescuJ D (reF u) ∧
      imF (cTeodJ (domainInner D) u) = euclidTeodorescuJ D (imF u) := by
  constructor <;> funext x <;>
    simp only [reF, imF, cTeodJ, cInt_one_tmul_mul, neg_cplx, complexifyRe_cplx, complexifyIm_cplx,
      euclidTeodorescuJ, map_neg]

private theorem reF_cDirac (F : 𝔼 → 𝔸) : reF (cDirac F) = smoothDirac (reF F) ∧
    imF (cDirac F) = smoothDirac (imF F) := by
  constructor <;> funext x <;> simp [reF, imF, cDirac]

private theorem reF_cDiracJ (F : 𝔼 → 𝔸) : reF (cDiracJ F) = rotDirac (sJSpin n) (reF F) ∧
    imF (cDiracJ F) = rotDirac (sJSpin n) (imF F) := by
  constructor <;> funext x <;> simp [reF, imF, cDiracJ]

/-- The mixed boundary operators `∫_{∂Ω} E|(W − Z) dσ_W g` and `∫_{∂Ω} E(W − Z) dσ_{W|} g`. -/
def mixedCauchyB₁ (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 :=
  hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) *
    cliffordNormal D ζ) * g (𝔢 ζ))

/-- `∫_{∂Ω} E(W − Z) dσ_{W|} g`. -/
def mixedCauchyB₂ (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 :=
  hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) *
    rotNormal D (sJSpin n) ζ) * g (𝔢 ζ))

private theorem partsIntegrableOn_domainInner (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) : PartsIntegrableOn f (domainInner D) :=
  ⟨integrable_indicator_domainInner (n := n + 1 + n) hsub hf.re.continuousOn,
    integrable_indicator_domainInner (n := n + 1 + n) hsub hf.im.continuousOn⟩

private theorem complexifyRe_mixedCauchyB₁ (g : 𝔼 → 𝔸) (Y : 𝔼) :
    complexifyRe (mixedCauchyB₁ D g Y) = (𝔈).symm (∫ ζ, 𝔈 (rotFundamentalSolution (sJSpin n)
      (𝔢 ζ - Y) * cliffordNormal D ζ * reF g (𝔢 ζ)) ∂D.surfaceMeasure) ∧
    complexifyIm (mixedCauchyB₁ D g Y) = (𝔈).symm (∫ ζ, 𝔈 (rotFundamentalSolution (sJSpin n)
      (𝔢 ζ - Y) * cliffordNormal D ζ * imF g (𝔢 ζ)) ∂D.surfaceMeasure) := by
  constructor <;> simp only [mixedCauchyB₁, hIntegral_eq_cInt, cInt_one_tmul_mul, complexifyRe_cplx,
    complexifyIm_cplx] <;> rfl

private theorem complexifyRe_mixedCauchyB₂ (g : 𝔼 → 𝔸) (Y : 𝔼) :
    complexifyRe (mixedCauchyB₂ D g Y) = (𝔈).symm (∫ ζ, 𝔈 (fundamentalSolution _
      (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ * reF g (𝔢 ζ)) ∂D.surfaceMeasure) ∧
    complexifyIm (mixedCauchyB₂ D g Y) = (𝔈).symm (∫ ζ, 𝔈 (fundamentalSolution _
      (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ * imF g (𝔢 ζ)) ∂D.surfaceMeasure) := by
  constructor <;> simp only [mixedCauchyB₂, hIntegral_eq_cInt, cInt_one_tmul_mul, complexifyRe_cplx,
    complexifyIm_cplx] <;> rfl

private theorem complexify_cTeod (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (x : 𝔼) :
    complexifyRe (cTeod Ω u x) = euclidTeodorescu Ω (reF u) x ∧
      complexifyIm (cTeod Ω u x) = euclidTeodorescu Ω (imF u) x :=
  ⟨congrFun (reF_cTeod Ω u).1 x, congrFun (reF_cTeod Ω u).2 x⟩

private theorem complexify_cTeodJ (u : 𝔼 → 𝔸) (x : 𝔼) :
    complexifyRe (cTeodJ (domainInner D) u x) = euclidTeodorescuJ D (reF u) x ∧
      complexifyIm (cTeodJ (domainInner D) u x) = euclidTeodorescuJ D (imF u) x :=
  ⟨congrFun (reF_cTeodJ_eq u).1 x, congrFun (reF_cTeodJ_eq u).2 x⟩

/-- **The mixed identity on `ℂ_{2n}`-valued functions**. -/
theorem mixedKoppelman_complex (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    mixedCauchyB₁ D f Y - mixedCauchyB₂ D f Y - cTeod (domainInner D) (cDiracJ f) Y +
      cTeodJ (domainInner D) (cDirac f) Y + cDirac (cTeodJ (domainInner D) f) Y -
      cDiracJ (cTeod (domainInner D) f) Y = 0 := by
  have h₁ := mixedKoppelman hU hsub hf.re hY
  have h₂ := mixedKoppelman hU hsub hf.im hY
  refine complexify_ext ?_ ?_
  · apply (𝔈).injective
    simp only [map_zero]
    rw [← h₁]
    simp only [map_sub, map_add, (complexifyRe_mixedCauchyB₁ _ _).1, (complexifyRe_mixedCauchyB₂ _
        _).1,
      (complexify_cTeod _ _ _).1, (complexify_cTeodJ _ _).1, cDirac, cDiracJ, complexifyRe_cplx,
      (reF_cDirac _).1, (reF_cDiracJ _).1, (reF_cTeod _ _).1, (reF_cTeodJ_eq _).1,
      LinearEquiv.apply_symm_apply]
  · apply (𝔈).injective
    simp only [map_zero]
    rw [← h₂]
    simp only [map_sub, map_add, (complexifyRe_mixedCauchyB₁ _ _).2, (complexifyRe_mixedCauchyB₂ _
        _).2,
      (complexify_cTeod _ _ _).2, (complexify_cTeodJ _ _).2, cDirac, cDiracJ, complexifyIm_cplx,
      (reF_cDirac _).2, (reF_cDiracJ _).2, (reF_cTeod _ _).2, (reF_cTeodJ_eq _).2,
      LinearEquiv.apply_symm_apply]


/-- The boundary integrand `𝓔(W − Z) dσ_W` through `E ν`, `E| ν|`, `E| ν`, `E ν|`. -/
private theorem hermKernel_mul_hermSurface (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermKernel x * hermSurface D ζ = (hermConst n / 4) • ((1 : ℂ) ⊗ₜ (fundamentalSolution _ x *
      cliffordNormal D ζ) + (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) x *
        rotNormal D (sJSpin n) ζ) + Complex.I • ((1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) x *
          cliffordNormal D ζ)) - Complex.I • ((1 : ℂ) ⊗ₜ (fundamentalSolution _ x *
            rotNormal D (sJSpin n) ζ))) := by
  rw [hermKernel, hermSurface, neg_mul_tmul]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, smul_sub, smul_add, smul_smul]
  match_scalars <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

private theorem hermKernelDagger_mul_hermSurfaceDagger (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n +
    1))) :
    hermKernelDagger x * hermSurfaceDagger D ζ =
      (-(hermConst n / 4)) • ((1 : ℂ) ⊗ₜ (fundamentalSolution _ x * cliffordNormal D ζ) + (1 : ℂ)
          ⊗ₜ (rotFundamentalSolution (sJSpin n) x *
        rotNormal D (sJSpin n) ζ) - Complex.I • ((1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) x *
          cliffordNormal D ζ)) + Complex.I • ((1 : ℂ) ⊗ₜ (fundamentalSolution _ x *
            rotNormal D (sJSpin n) ζ))) := by
  rw [hermKernelDagger, hermSurfaceDagger]
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, smul_sub, smul_add, smul_smul]
  match_scalars <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

private theorem cInt_surface_real (hsub : closure (domainInner D) ⊆ U)
    {K : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ} (hK : ContinuousOn (fun ζ => 𝔈 (K ζ))
        D.boundary)
    {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt D.surfaceMeasure (fun ζ => (1 : ℂ) ⊗ₜ K ζ * g (𝔢 ζ)) :=
  CCont.cInt_surface ((CCont.real hK).mul (hg.cCont_trace hsub))

private theorem hIntegral_hermKernel_hermSurface (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurface D ζ * f (𝔢 ζ)) =
      (hermConst n / 4) • (cCauchyB D f Y + cCauchyBJ D f Y + Complex.I • mixedCauchyB₁ D f Y -
        Complex.I • mixedCauchyB₂ D f Y) := by
  have hbY := notMem_domainBoundary_of_mem_domainInner D hY
  have hE := continuousOn_coord_fundamentalSolution_trace (D := D) hbY
  have hEJ := continuousOn_coord_spinAd (sJSpin n) hE
  have hν := continuousOn_coord_cliffordNormal D
  have hνJ := continuousOn_coord_spinAd (sJSpin n) hν
  have s₁ := cInt_surface_real hsub (continuousOn_coord_mul (n := n + 1 + n) hE hν) hf
  have s₂ : CInt D.surfaceMeasure (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ -
      Y) *
      rotNormal D (sJSpin n) ζ) * f (𝔢 ζ)) :=
    cInt_surface_real hsub (continuousOn_coord_mul (n := n + 1 + n) hEJ hνJ) hf
  have s₃ : CInt D.surfaceMeasure (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ -
      Y) *
      cliffordNormal D ζ) * f (𝔢 ζ)) :=
    cInt_surface_real hsub (continuousOn_coord_mul (n := n + 1 + n) hEJ hν) hf
  have s₄ : CInt D.surfaceMeasure (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) *
      rotNormal D (sJSpin n) ζ) * f (𝔢 ζ)) :=
    cInt_surface_real hsub (continuousOn_coord_mul (n := n + 1 + n) hE hνJ) hf
  simp only [hermKernel_mul_hermSurface, smul_mul_assoc, add_mul, sub_mul]
  rw [hIntegral_eq_cInt, cInt_smul _ (((s₁.add s₂).add (s₃.smul _)).sub (s₄.smul _)),
    cInt_sub ((s₁.add s₂).add (s₃.smul _)) (s₄.smul _), cInt_add (s₁.add s₂) (s₃.smul _),
    cInt_add s₁ s₂, cInt_smul _ s₃, cInt_smul _ s₄]
  rfl

private theorem hIntegral_hermKernelDagger_hermSurfaceDagger (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 →
    𝔸}
    (hf : PartsContDiffOn f U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ * f (𝔢 ζ)) =
      (-(hermConst n / 4)) • (cCauchyB D f Y + cCauchyBJ D f Y - Complex.I • mixedCauchyB₁ D f Y +
        Complex.I • mixedCauchyB₂ D f Y) := by
  have hbY := notMem_domainBoundary_of_mem_domainInner D hY
  have hE := continuousOn_coord_fundamentalSolution_trace (D := D) hbY
  have hEJ := continuousOn_coord_spinAd (sJSpin n) hE
  have hν := continuousOn_coord_cliffordNormal D
  have hνJ := continuousOn_coord_spinAd (sJSpin n) hν
  have s₁ := cInt_surface_real hsub (continuousOn_coord_mul (n := n + 1 + n) hE hν) hf
  have s₂ : CInt D.surfaceMeasure (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ -
      Y) *
      rotNormal D (sJSpin n) ζ) * f (𝔢 ζ)) :=
    cInt_surface_real hsub (continuousOn_coord_mul (n := n + 1 + n) hEJ hνJ) hf
  have s₃ : CInt D.surfaceMeasure (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ -
      Y) *
      cliffordNormal D ζ) * f (𝔢 ζ)) :=
    cInt_surface_real hsub (continuousOn_coord_mul (n := n + 1 + n) hEJ hν) hf
  have s₄ : CInt D.surfaceMeasure (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) *
      rotNormal D (sJSpin n) ζ) * f (𝔢 ζ)) :=
    cInt_surface_real hsub (continuousOn_coord_mul (n := n + 1 + n) hE hνJ) hf
  simp only [hermKernelDagger_mul_hermSurfaceDagger, smul_mul_assoc, add_mul, sub_mul]
  rw [hIntegral_eq_cInt, cInt_smul _ (((s₁.add s₂).sub (s₃.smul _)).add (s₄.smul _)),
    cInt_add ((s₁.add s₂).sub (s₃.smul _)) (s₄.smul _), cInt_sub (s₁.add s₂) (s₃.smul _),
    cInt_add s₁ s₂, cInt_smul _ s₃, cInt_smul _ s₄]
  rfl

theorem PartsDifferentiableAt.neg_smul {F : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x) :
    cDirac (fun y => -F y) x = -cDirac F x ∧ cDiracJ (fun y => -F y) x = -cDiracJ F x := by
  have h₁ := cDirac_smul_add hF hF (-1) 0
  have h₂ := cDiracJ_smul_add hF hF (-1) 0
  simp only [neg_one_smul, zero_smul, add_zero] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **[BDeSLES09, Theorem 10] (the Hermitean Clifford–Koppelman formula), first form**: for `f` of
class `C¹` near `closure Ω⁺` and `Z ∈ Ω⁺`,
`(−1)^{n(n+1)/2}(2i)ⁿ f(Z) = ∫_{∂Ω} 𝓔(W − Z) dσ_W f(W) − ∫_Ω 𝓔(W − Z) ∂_W f dW
− ∂_Z ∫_Ω 𝓔(W − Z) f(W) dW`. -/
theorem hermKoppelman (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    hermConst n • f Y = hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurface D ζ * f (𝔢 ζ)) -
      hVolW D (fun x => hermKernel (x - Y) * hDiracZ f x) -
      hDiracZ (fun Z => hVolW D (fun x => hermKernel (x - Z) * f x)) Y := by
  have hΩ := isOpen_domainInner D
  have hfΩ : PartsContDiffOn f (domainInner D) :=
    ⟨hf.re.mono (subset_closure.trans hsub), hf.im.mono (subset_closure.trans hsub)⟩
  have hfi := partsIntegrableOn_domainInner hsub hf
  obtain ⟨hC, hT⟩ := cTeod_spec hΩ hfΩ hfi
  obtain ⟨hCJ, hTJ⟩ := cTeodJ_spec hΩ hfΩ hfi
  have hd := hC.partsDifferentiableAt hΩ hY
  have hdJ := hCJ.partsDifferentiableAt hΩ hY
  have hp := cCont_cDirac hU hf
  have hq := cCont_cDiracJ hU hf
  -- the third term
  have e₃ : (fun Z => hVolW D (fun x => hermKernel (x - Z) * f x)) =
      fun Z => -((-hermConst n) • cTeod (domainInner D) f Z +
        (-(hermConst n * Complex.I)) • cTeodJ (domainInner D) f Z) := by
    funext Z
    have h := hermTeod₁_eq_integral hsub hf.cCont Z
    rw [hermTeod₁_eq_smul_add] at h
    beta_reduce at h
    rw [h, neg_neg]
  have hd₃ := hd.smul_add hdJ (-hermConst n) (-(hermConst n * Complex.I))
  rw [e₃, hDiracZ, (hd₃.neg_smul).1, (hd₃.neg_smul).2, cDirac_smul_add hd hdJ,
    cDiracJ_smul_add hd hdJ, hT Y hY, hTJ Y hY]
  -- the second term
  rw [show hVolW D (fun x => hermKernel (x - Y) * hDiracZ f x) =
      -hermTeod₁ (domainInner D) (hDiracZ f) Y by
    rw [hermTeod₁_eq_integral hsub (cCont_hDiracZ hU hf) Y, neg_neg]]
  have eZ : hDiracZ f = fun y => (-(1 / 4 : ℂ)) • cDirac f y + (Complex.I / 4) • cDiracJ f y := by
    funext y; simp only [hDiracZ]; module
  rw [hermTeod₁, eZ, cTeod_smul_add hsub hp hq, cTeodJ_smul_add hsub hp hq,
    hIntegral_hermKernel_hermSurface hsub hf hY]
  have hMix := mixedKoppelman_complex hU hsub hf hY
  have hM₁ : mixedCauchyB₁ D f Y = mixedCauchyB₂ D f Y + cTeod (domainInner D) (cDiracJ f) Y -
      cTeodJ (domainInner D) (cDirac f) Y - cDirac (cTeodJ (domainInner D) f) Y +
      cDiracJ (cTeod (domainInner D) f) Y := by
    rw [← sub_eq_zero, ← hMix]; abel
  rw [hM₁, eq_sub_of_add_eq (cCauchyB_add_cTeod hU hsub hf hY),
    eq_sub_of_add_eq (cCauchyBJ_add_cTeodJ hU hsub hf hY)]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring



/-- **[BDeSLES09, Theorem 10] (the Hermitean Clifford–Koppelman formula), second form**:
`(−1)^{n(n+1)/2}(2i)ⁿ f(Z) = −∫_{∂Ω} 𝓔†(W − Z) dσ_W† f(W) − ∫_Ω 𝓔†(W − Z) ∂_W† f dW
− ∂_{Z†} ∫_Ω 𝓔†(W − Z) f(W) dW`. -/
theorem hermKoppelman_dagger (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    hermConst n • f Y =
      -hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ * f (𝔢 ζ)) -
      hVolW D (fun x => hermKernelDagger (x - Y) * hDiracZDagger f x) -
      hDiracZDagger (fun Z => hVolW D (fun x => hermKernelDagger (x - Z) * f x)) Y := by
  have hΩ := isOpen_domainInner D
  have hfΩ : PartsContDiffOn f (domainInner D) :=
    ⟨hf.re.mono (subset_closure.trans hsub), hf.im.mono (subset_closure.trans hsub)⟩
  have hfi := partsIntegrableOn_domainInner hsub hf
  obtain ⟨hC, hT⟩ := cTeod_spec hΩ hfΩ hfi
  obtain ⟨hCJ, hTJ⟩ := cTeodJ_spec hΩ hfΩ hfi
  have hd := hC.partsDifferentiableAt hΩ hY
  have hdJ := hCJ.partsDifferentiableAt hΩ hY
  have hp := cCont_cDirac hU hf
  have hq := cCont_cDiracJ hU hf
  -- the third term
  have e₃ : (fun Z => hVolW D (fun x => hermKernelDagger (x - Z) * f x)) =
      fun Z => -((hermConst n) • cTeod (domainInner D) f Z +
        (-(hermConst n * Complex.I)) • cTeodJ (domainInner D) f Z) := by
    funext Z
    have h := hermTeod₂_eq_integral hsub hf.cCont Z
    rw [hermTeod₂_eq_smul_add] at h
    beta_reduce at h
    rw [h, neg_neg]
  have hd₃ := hd.smul_add hdJ (hermConst n) (-(hermConst n * Complex.I))
  rw [e₃, hDiracZDagger, (hd₃.neg_smul).1, (hd₃.neg_smul).2, cDirac_smul_add hd hdJ,
    cDiracJ_smul_add hd hdJ, hT Y hY, hTJ Y hY]
  -- the second term
  rw [show hVolW D (fun x => hermKernelDagger (x - Y) * hDiracZDagger f x) =
      -hermTeod₂ (domainInner D) (hDiracZDagger f) Y by
    rw [hermTeod₂_eq_integral hsub (cCont_hDiracZDagger hU hf) Y, neg_neg]]
  have eZ : hDiracZDagger f = fun y => (1 / 4 : ℂ) • cDirac f y + (Complex.I / 4) • cDiracJ f y :=
      by
    funext y; simp only [hDiracZDagger]; module
  rw [hermTeod₂, eZ, cTeod_smul_add hsub hp hq, cTeodJ_smul_add hsub hp hq,
    hIntegral_hermKernelDagger_hermSurfaceDagger hsub hf hY]
  have hMix := mixedKoppelman_complex hU hsub hf hY
  have hM₁ : mixedCauchyB₁ D f Y = mixedCauchyB₂ D f Y + cTeod (domainInner D) (cDiracJ f) Y -
      cTeodJ (domainInner D) (cDirac f) Y - cDirac (cTeodJ (domainInner D) f) Y +
      cDiracJ (cTeod (domainInner D) f) Y := by
    rw [← sub_eq_zero, ← hMix]; abel
  rw [hM₁, eq_sub_of_add_eq (cCauchyB_add_cTeod hU hsub hf hY),
    eq_sub_of_add_eq (cCauchyBJ_add_cTeodJ hU hsub hf hY)]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring


end HermiteanKoppelman

end CliffordAnalysis
