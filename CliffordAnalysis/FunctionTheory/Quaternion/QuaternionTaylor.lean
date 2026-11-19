/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionFueterPolynomial
public import CliffordAnalysis.FunctionTheory.CK.CKTaylorFueter

/-!
# The second Taylor expansion of a (k)-monogenic function of a quaternion variable

[Bra76a, Theorem 9.1 (ii), p. 21]: a left-`(k)`-monogenic `f : ℝ⁴ → ℍ` is, near each point `a` of
its domain,

`f(x) = ∑ₙ ∑_{m<k} ∑_{s ∈ {1,2,3}^{n−m}} ((x₀ − a₀)ᵐ/m!)(1/(n−m)!) z_{s₁}(x − a) ⋯ z_{s_{n−m}}(x − a)
∂_{s_{n−m}} ⋯ ∂_{s₁} Dᵐ f(a)`

(`eventually_hasSum_fueterSeries`), the sum over `m` running over `m ≤ n` as well.

## The argument

`f` is real-analytic [Bra76a, Theorem 9.1 (i)], so near `a` it is the sum of its Taylor terms
`Tₙ(h) = Dⁿf(a)(h, …, h)/n!`. By the symmetry of the iterated derivative,
`D T_{n+1}[g] = (n + 1) Tₙ[Dg]` and `∂_α T_{n+1}[g] = (n + 1) Tₙ[∂_α g]`
(`quaternionDirac_quaternionTaylorTerm_succ`, `quaternionPartial_quaternionTaylorTerm_succ`), so
each `Tₙ` is homogeneous and left-`(k)`-monogenic, and Fueter's formula for `Dᵏ`
(`eq_sum_fueterProduct_quaternionDirac_iterate`, [Bra76a, Theorem 6.1]) expands it, with
`∂_s DᵐTₙ = (n!/(n−m)!) (n−m)! ∂_s Dᵐf(a)`. These are the theorems of
`FunctionTheory/CK/CKTaylorFueter.lean` at `n = 3` read through the corner `σ : ℍ → Cl_{0,3}`, the
Taylor terms of `σ ∘ g` being `σ` of those of `g` (`ckPointTaylorTerm_quaternionCorner`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **The `n`-th Taylor term** `h ↦ Dⁿg(a)(h, …, h)` (without the `1/n!`). -/
def quaternionTaylorTerm (g : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) (n : ℕ)
    (h : EuclideanPoint 4) : ℍ :=
  iteratedFDeriv ℝ n g a (fun _ => h)

theorem contDiff_quaternionTaylorTerm (g : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) (n : ℕ) :
    ContDiff ℝ ∞ (quaternionTaylorTerm g a n) :=
  (iteratedFDeriv ℝ n g a).contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)

theorem quaternionHomogeneous_quaternionTaylorTerm (g : EuclideanPoint 4 → ℍ)
    (a : EuclideanPoint 4) (n : ℕ) : QuaternionHomogeneous n (quaternionTaylorTerm g a n) := by
  intro t h
  have := (iteratedFDeriv ℝ n g a).map_smul_univ (fun _ => t) (fun _ => h)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem quaternionTaylorTerm_zero (g : EuclideanPoint 4 → ℍ) (a h : EuclideanPoint 4) :
    quaternionTaylorTerm g a 0 h = g a := by
  simp [quaternionTaylorTerm]

/-- **`T_p[σ ∘ g] = σ ∘ T_p[g]`** for `g` analytic at `a`. -/
theorem ckPointTaylorTerm_quaternionCorner {g : EuclideanPoint 4 → ℍ} {a : EuclideanPoint 4}
    (hg : ContDiffAt ℝ ω g a) (p : ℕ) :
    ckPointTaylorTerm (fun y => quaternionCorner (g y)) a p =
      fun h => quaternionCorner (quaternionTaylorTerm g a p h) := by
  funext h
  apply (𝔈 3).injective
  have := congrArg (fun L => L fun _ => h)
    (quaternionCornerCoord.iteratedFDeriv_comp_left hg (i := p) (by simp))
  simpa [ckPointTaylorTerm, quaternionTaylorTerm, Function.comp_def,
    quaternionCornerCoord_apply] using this

/-- **The derivative of a Taylor term**: for `g` analytic at `a`,
`D T_{d+1}[g](h)(v) = (d + 1) D^d(Dg)(a)(h, …, h)(v)`. -/
theorem fderiv_quaternionTaylorTerm_succ {g : EuclideanPoint 4 → ℍ} {a : EuclideanPoint 4}
    (hg : ContDiffAt ℝ ω g a) (d : ℕ) (h v : EuclideanPoint 4) :
    fderiv ℝ (quaternionTaylorTerm g a (d + 1)) h v =
      (d + 1) • iteratedFDeriv ℝ d (fderiv ℝ g) a (fun _ => h) v :=
  fderiv_coords_ckPointTaylorTerm_succ (n := 3) hg d h v

/-- `Dᵈ(y ↦ Dg(y)(v))(a) = (Dᵈ(Dg)(a))(·)(v)`, `g` analytic at `a`. -/
theorem iteratedFDeriv_fderiv_apply {g : EuclideanPoint 4 → ℍ} {a : EuclideanPoint 4}
    (hg : ContDiffAt ℝ ω g a) (d : ℕ) (w : Fin d → EuclideanPoint 4) (v : EuclideanPoint 4) :
    iteratedFDeriv ℝ d (fun y => fderiv ℝ g y v) a w = iteratedFDeriv ℝ d (fderiv ℝ g) a w v :=
  iteratedFDeriv_fderiv_apply_coords (n := 3) hg d w v

/-- **`∂_α T_{d+1}[g] = (d + 1) T_d[∂_α g]`**, `g` analytic at `a`. -/
theorem quaternionPartial_quaternionTaylorTerm_succ {g : EuclideanPoint 4 → ℍ}
    {a : EuclideanPoint 4} (hg : ContDiffAt ℝ ω g a) (d : ℕ) (α : Fin 4) (h : EuclideanPoint 4) :
    quaternionPartial α (quaternionTaylorTerm g a (d + 1)) h =
      ((d + 1 : ℕ) : ℝ) • quaternionTaylorTerm (quaternionPartial α g) a d h := by
  rw [show quaternionTaylorTerm (quaternionPartial α g) a d h = iteratedFDeriv ℝ d
    (fun y => fderiv ℝ g y (standardBasisVector α)) a (fun _ => h) from rfl,
    iteratedFDeriv_fderiv_apply hg, Nat.cast_smul_eq_nsmul]
  exact fderiv_quaternionTaylorTerm_succ hg d h _

/-- `D` as a linear map of the derivative: `Λ T = T e₀ + i T e₁ + j T e₂ + k T e₃`. -/
def quaternionDiracCLM : (EuclideanPoint 4 →L[ℝ] ℍ) →L[ℝ] ℍ :=
  ContinuousLinearMap.apply ℝ ℍ (standardBasisVector 0) +
    (ContinuousLinearMap.mul ℝ ℍ ⟨0, 1, 0, 0⟩).comp
      (ContinuousLinearMap.apply ℝ ℍ (standardBasisVector 1)) +
    (ContinuousLinearMap.mul ℝ ℍ ⟨0, 0, 1, 0⟩).comp
      (ContinuousLinearMap.apply ℝ ℍ (standardBasisVector 2)) +
    (ContinuousLinearMap.mul ℝ ℍ ⟨0, 0, 0, 1⟩).comp
      (ContinuousLinearMap.apply ℝ ℍ (standardBasisVector 3))

theorem quaternionDirac_eq_quaternionDiracCLM (g : EuclideanPoint 4 → ℍ) (y : EuclideanPoint 4) :
    quaternionDirac g y = quaternionDiracCLM (fderiv ℝ g y) := rfl

/-- **`D T_{d+1}[g] = (d + 1) T_d[Dg]`**, `g` analytic at `a`. -/
theorem quaternionDirac_quaternionTaylorTerm_succ {g : EuclideanPoint 4 → ℍ}
    {a : EuclideanPoint 4} (hg : ContDiffAt ℝ ω g a) (d : ℕ) (h : EuclideanPoint 4) :
    quaternionDirac (quaternionTaylorTerm g a (d + 1)) h =
      ((d + 1 : ℕ) : ℝ) • quaternionTaylorTerm (quaternionDirac g) a d h := by
  have hDg : ContDiffAt ℝ ω (quaternionDirac g) a := by
    rw [show quaternionDirac g = quaternionDiracCLM ∘ fderiv ℝ g from
      funext (quaternionDirac_eq_quaternionDiracCLM g)]
    exact quaternionDiracCLM.contDiff.contDiffAt.comp a (hg.fderiv_right (m := ω) (by simp))
  have := ckPointDirac_ckPointTaylorTerm_succ (g := fun y => quaternionCorner (g y))
    (quaternionCornerCoord.contDiff.contDiffAt.comp a hg) d h
  rw [ckPointTaylorTerm_quaternionCorner hg, ckPointDirac_quaternionCorner,
    show ckPointDirac (fun y => quaternionCorner (g y)) = fun y => quaternionCorner
      (quaternionDirac g y) from funext (ckPointDirac_quaternionCorner g),
    ckPointTaylorTerm_quaternionCorner hDg, ← map_smul] at this
  exact quaternionCorner_injective this

/-- `D` and `∂_α` preserve analyticity on an open set. -/
theorem analyticOnNhd_quaternionPartial {g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hg : AnalyticOnNhd ℝ g U) (α : Fin 4) : AnalyticOnNhd ℝ (quaternionPartial α g) U :=
  fun y hy => ((ContinuousLinearMap.apply ℝ ℍ (standardBasisVector α)).analyticAt _).comp
    (hg.fderiv y hy) |>.congr (Eventually.of_forall fun _ => rfl)

theorem analyticOnNhd_quaternionDirac {g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hg : AnalyticOnNhd ℝ g U) : AnalyticOnNhd ℝ (quaternionDirac g) U := fun y hy => by
  have : quaternionDirac g = quaternionDiracCLM ∘ fderiv ℝ g :=
    funext fun y => quaternionDirac_eq_quaternionDiracCLM g y
  rw [this]
  exact (quaternionDiracCLM.analyticAt _).comp (hg.fderiv y hy)

theorem analyticOnNhd_quaternionDirac_iterate {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hg : AnalyticOnNhd ℝ g U) (j : ℕ) :
    AnalyticOnNhd ℝ (quaternionDirac^[j] g) U := by
  induction j with
  | zero => exact hg
  | succ j ih => rw [Function.iterate_succ_apply']; exact analyticOnNhd_quaternionDirac ih

theorem analyticOnNhd_coords_quaternionCorner {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hg : AnalyticOnNhd ℝ g U) :
    AnalyticOnNhd ℝ (fun y => 𝔈 3 (quaternionCorner (g y))) U :=
  fun y hy => (quaternionCornerCoord.analyticAt _).comp (hg y hy)

/-- `D(c F) = c DF` for real `c`. -/
theorem quaternionDirac_const_smul (c : ℝ) {F : EuclideanPoint 4 → ℍ} {y : EuclideanPoint 4}
    (hF : DifferentiableAt ℝ F y) :
    quaternionDirac (fun x => c • F x) y = c • quaternionDirac F y := by
  simp only [quaternionDirac_eq_quaternionDiracCLM, fderiv_fun_const_smul hF, map_smul]

/-- **`Dʲ Tₙ[g] = (n!/(n−j)!) T_{n−j}[Dʲg]`** for `j ≤ n`, `g` analytic near `a`. -/
theorem quaternionDirac_iterate_quaternionTaylorTerm {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hg : AnalyticOnNhd ℝ g U) {a : EuclideanPoint 4} (ha : a ∈ U)
    {n : ℕ} : ∀ j ≤ n, (quaternionDirac^[j] (quaternionTaylorTerm g a n)) =
      fun h => ((n.descFactorial j : ℕ) : ℝ) • quaternionTaylorTerm (quaternionDirac^[j] g) a (n - j) h
  | j, hj => by
    have h := ckPointDirac_iterate_ckPointTaylorTerm (analyticOnNhd_coords_quaternionCorner hg) ha
      j hj
    rw [ckPointTaylorTerm_quaternionCorner (hg a ha).contDiffAt,
      ckPointDirac_iterate_quaternionCorner, ckPointDirac_iterate_quaternionCorner,
      ckPointTaylorTerm_quaternionCorner
      (analyticOnNhd_quaternionDirac_iterate hg j a ha).contDiffAt] at h
    simp only [← map_smul] at h
    exact funext fun y => quaternionCorner_injective (congrFun h y)

/-- Spatial and other iterated partials pass through real factors. -/
theorem quaternionPartialWord_const_smul {d : ℕ} (s : Fin d → Fin 4) (c : ℝ)
    {F : EuclideanPoint 4 → ℍ} (hF : ContDiff ℝ ∞ F) :
    quaternionPartialWord s (fun x => c • F x) = fun x => c • quaternionPartialWord s F x := by
  have h := ckPartialWord_const_smul s c (F := fun y => quaternionCorner (F y))
    (quaternionCornerCoord.contDiff.comp hF)
  simp only [← map_smul, ckPartialWord_quaternionCorner] at h
  exact funext fun x => quaternionCorner_injective (congrFun h x)

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_const_smul := quaternionPartialWord_const_smul

/-- **`∂_s T_d[g] = d! ∂_s g(a)`** for `s` of length `d`, `g` analytic near `a`. -/
theorem quaternionPartialWord_quaternionTaylorTerm {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hg : AnalyticOnNhd ℝ g U) {a : EuclideanPoint 4} (ha : a ∈ U)
    {d : ℕ} (s : Fin d → Fin 4) (h : EuclideanPoint 4) :
    quaternionPartialWord s (quaternionTaylorTerm g a d) h =
      (d.factorial : ℝ) • quaternionPartialWord s g a := by
  apply quaternionCorner_injective
  have := ckPartialWord_ckPointTaylorTerm (analyticOnNhd_coords_quaternionCorner hg) ha s h
  simpa only [ckPointTaylorTerm_quaternionCorner (hg a ha).contDiffAt,
    ckPartialWord_quaternionCorner, map_smul] using this

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_quaternionTaylorTerm := quaternionPartialWord_quaternionTaylorTerm

/-! ## The expansion -/

/-- **Each Taylor term of a left-`(k)`-monogenic function is left-`(k')`-monogenic**,
`k' = min k (n + 1)`. -/
theorem quaternionDirac_iterate_quaternionTaylorTerm_eq_zero {k : ℕ} {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hg : AnalyticOnNhd ℝ g U)
    (hD : EqOn (quaternionDirac^[k] g) 0 U) {a : EuclideanPoint 4} (ha : a ∈ U) (n : ℕ)
    (h : EuclideanPoint 4) : (quaternionDirac^[min k (n + 1)] (quaternionTaylorTerm g a n)) h = 0 := by
  apply quaternionCorner_injective
  have := ckPointDirac_iterate_ckPointTaylorTerm_eq_zero (k := k) hU
    (analyticOnNhd_coords_quaternionCorner hg)
    (fun y hy => by simp [ckPointDirac_iterate_quaternionCorner, hD hy]) ha n h
  simpa [ckPointTaylorTerm_quaternionCorner (hg a ha).contDiffAt,
    ckPointDirac_iterate_quaternionCorner] using this

/-- **Each group of the second Taylor expansion is a Taylor term**: for `f` left-`(k)`-monogenic on
`U` open and `a ∈ U`,
`∑_{m < min(k, n+1)} ∑_s ((x₀ − a₀)ᵐ/m!)(1/(n−m)!) z_s(x − a) ∂_s Dᵐf(a) = Dⁿf(a)(x − a, …)/n!`. -/
theorem fueterSeries_term_eq_taylor {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hA : AnalyticOnNhd ℝ f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) {a : EuclideanPoint 4} (ha : a ∈ U) (n : ℕ)
    (x : EuclideanPoint 4) :
    ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      ((x 0 - a 0) ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s (x - a) * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) a) =
      (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f a fun _ => x - a := by
  apply quaternionCorner_injective
  have := ckFueterSeries_term_eq_taylor (k := k) (f := fun y => quaternionCorner (f y)) hU
    (analyticOnNhd_coords_quaternionCorner hA)
    (fun y hy => by simp [ckPointDirac_iterate_quaternionCorner, hD hy]) ha n x
  rw [ckPointTaylorTerm_quaternionCorner (hA a ha).contDiffAt] at this
  simpa only [ckPointDirac_iterate_quaternionCorner, ckPartialWord_quaternionCorner,
    ckFueterProduct_mul_quaternionCorner, map_sum, map_smul, quaternionTaylorTerm] using this

/-- **The Taylor series regrouped in Fueter's polynomials**: for `f` left-`(k)`-monogenic on `U`
open, `a ∈ U`, wherever `f(x) = ∑ₙ Dⁿf(a)(x − a, …, x − a)/n!`, also
`f(x) = ∑ₙ ∑_{m < min(k, n+1)} ∑_s ((x₀ − a₀)ᵐ/m!)(1/(n−m)!) z_s(x − a) ∂_s Dᵐf(a)`. -/
theorem hasSum_fueterSeries_of_hasSum_taylor {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hA : AnalyticOnNhd ℝ f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) {a : EuclideanPoint 4} (ha : a ∈ U)
    {x : EuclideanPoint 4}
    (hS : HasSum (fun n => (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f a fun _ => x - a) (f x)) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      ((x 0 - a 0) ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s (x - a) * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) a))
      (f x) := by
  exact hS.congr_fun fun n => fueterSeries_term_eq_taylor hU hA hD ha n x


/-- **[Bra76a, Theorem 9.1 (ii), p. 21]**, the second Taylor expansion: for `f` left-`(k)`-monogenic
on `U` open and `a ∈ U`, near `a`,
`f(x) = ∑ₙ ∑_{m < min(k, n+1)} ∑_{s ∈ {1,2,3}^{n−m}} ((x₀ − a₀)ᵐ/m!)(1/(n−m)!)
z_{s₁}(x − a) ⋯ z_{s_{n−m}}(x − a) ∂_s Dᵐf(a)`. -/
theorem eventually_hasSum_fueterSeries {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) {a : EuclideanPoint 4} (ha : a ∈ U) :
    ∀ᶠ x in 𝓝 a, HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      ((x 0 - a 0) ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s (x - a) * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) a))
      (f x) := by
  have hA : AnalyticOnNhd ℝ f U := analyticOnNhd_of_quaternionDirac_iterate_eqOn_zero hU hf hD
  obtain ⟨p, r, hp⟩ := hA a ha
  have hball : ∀ᶠ x in 𝓝 a, x - a ∈ Metric.eball (0 : EuclideanPoint 4) r := by
    have hc : Tendsto (fun x : EuclideanPoint 4 => x - a) (𝓝 a) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto a (f := fun x : EuclideanPoint 4 => x - a)
    exact hc (Metric.eball_mem_nhds _ hp.r_pos)
  filter_upwards [hball] with x hx
  have hS := hp.hasSum_iteratedFDeriv hx
  rw [add_sub_cancel] at hS
  exact hasSum_fueterSeries_of_hasSum_taylor hU hA hD ha hS

end CliffordAnalysis
