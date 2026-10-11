/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.LaurentExpKernelEquations

/-!
# Uniqueness for the equations of `H(u, y)`

[BDS82, 15.8.4, pp. 134–135], `n ≥ 2`, the converse proposition: a function `f(u, y)` on
`ℝⁿ × (ℝⁿ ∖ {0})` with the equations (15.5)

`∂_{uᵢ} f(u, y) + ∂_{yᵢ} (1/|u|) ∫₀^{|u|} f(r u/|u|, y) dr = 0`

and the initial condition `f(0, y) = E(y)` is `H(u, y)` (`eq_laurentExpKernel_of_analyticOnNhd`,
for `f` analytic in `(u, y)`; `eq_laurentExpKernel_of_equations`, for `f` smooth in `(u, y)` and
analytic in `u`). The source states the proposition without proof. Monogenicity of `f` is not
used, and the equations are only used in the radial direction `v = u`
(`eq_laurentExpKernel_of_radial`).

## The argument

Fix `u ≠ 0` and put `F(t, y) = f(t u, y)`. Multiplying (15.5) at `t u` along `u` by `t`, as
`t ∫₀¹ f(s t u, y) ds = ∫₀^t F(r, y) dr`,

`t ∂ₜ F(t, y) = −∫₀^t D_y F(r, y) u dr`

for every `t`, differentiating under the integral sign (`fderiv_integral_apply_eq`). Taking `k + 1`
derivatives in `t` at `0` (`iteratedDeriv_succ_smul_id_zero`, `iteratedDeriv_succ_integral`) and
commuting `∂ₜᵏ` with `D_y` by the symmetry of second derivatives
(`iterate_prodPartialFst_prodPartialSnd`), `cₖ(y) = ∂ₜᵏ F(0, y)` satisfies
`(k + 1) cₖ₊₁(y) = −D_y cₖ(y) u`, the recursion `(k + 1) qₖ₊₁(u, y) = −D_y qₖ(u, y) u` of the
`qₖ` (`succ_smul_laurentKernel_succ`), with `c₀ = E = q₀(u, ·)`. So `cₖ(y) = qₖ(u, y)`, and the
Taylor series of the analytic `t ↦ f(t u, y)` at `0` is `∑ₖ tᵏ qₖ(u, y)/k! = H(t u, y)`. As
`t ↦ H(t u, y)` is analytic on `ℝ` (`analyticOnNhd_laurentExpKernel_left`, from monogenicity),
the identity theorem gives `f(u, y) = H(u, y)` at `t = 1`.

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Metric Set
open scoped ContDiff

namespace CliffordAnalysis

/-! ## Partial derivatives on `ℝ × V` -/

section Partial

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The partial derivative `∂ₜ F(t, y)` of a function on `ℝ × V`. -/
def prodPartialFst (F : ℝ × V → E) : ℝ × V → E := fun p => fderiv ℝ F p (1, 0)

/-- The partial derivative `D_y F(t, y) v` of a function on `ℝ × V`, along `v`. -/
def prodPartialSnd (F : ℝ × V → E) (v : V) : ℝ × V → E := fun p => fderiv ℝ F p (0, v)

variable {F : ℝ × V → E} {S : Set (ℝ × V)}

/-- `∂ₜ F` is smooth on an open set where `F` is. -/
theorem contDiffOn_prodPartialFst (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S) :
    ContDiffOn ℝ ∞ (prodPartialFst F) S :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hS).1 hF).2.clm_apply contDiffOn_const

/-- `D_y F v` is smooth on an open set where `F` is. -/
theorem contDiffOn_prodPartialSnd (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S) (v : V) :
    ContDiffOn ℝ ∞ (prodPartialSnd F v) S :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hS).1 hF).2.clm_apply contDiffOn_const

/-- **The partial derivatives commute**, by the symmetry of the second derivative. -/
theorem prodPartialFst_prodPartialSnd (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S) {p : ℝ × V}
    (hp : p ∈ S) (v : V) :
    prodPartialFst (prodPartialSnd F v) p = prodPartialSnd (prodPartialFst F) v p := by
  have hc : ContDiffAt ℝ ∞ F p := hF.contDiffAt (hS.mem_nhds hp)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hc.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)
  have hsymm := hc.isSymmSndFDerivAt (by simp)
  show fderiv ℝ (fun q => fderiv ℝ F q (0, v)) p (1, 0) =
    fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (0, v)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hsymm _ _

/-- `∂ₜ` is local: functions agreeing on an open set have the same `∂ₜ` there. -/
theorem prodPartialFst_congr {G : ℝ × V → E} (hS : IsOpen S) (h : EqOn F G S) {p : ℝ × V}
    (hp : p ∈ S) : prodPartialFst F p = prodPartialFst G p := by
  simp only [prodPartialFst]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hS.mem_nhds hp) h)]

/-- `∂ₜᵏ F` is smooth on an open set where `F` is. -/
theorem contDiffOn_iterate_prodPartialFst (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S) (k : ℕ) :
    ContDiffOn ℝ ∞ (prodPartialFst^[k] F) S := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_prodPartialFst ih hS

/-- `∂ₜᵏ D_y F = D_y ∂ₜᵏ F`. -/
theorem iterate_prodPartialFst_prodPartialSnd (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S)
    (v : V) (k : ℕ) {p : ℝ × V} (hp : p ∈ S) :
    prodPartialFst^[k] (prodPartialSnd F v) p = prodPartialSnd (prodPartialFst^[k] F) v p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      prodPartialFst_congr hS (fun q hq => ih hq) hp]
    exact prodPartialFst_prodPartialSnd (contDiffOn_iterate_prodPartialFst hF hS k) hS hp v

/-- `∂ₜ F(t, y)` is the derivative of `t ↦ F(t, y)`. -/
theorem hasDerivAt_prodPartialFst {t : ℝ} {y : V} (hF : DifferentiableAt ℝ F (t, y)) :
    HasDerivAt (fun t => F (t, y)) (prodPartialFst F (t, y)) t := by
  have h : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : V)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact hF.hasFDerivAt.comp_hasDerivAt t h

/-- `D_y F(t, y) v` is the derivative of `y ↦ F(t, y)` along `v`. -/
theorem fderiv_apply_eq_prodPartialSnd {t : ℝ} {y : V} (hF : DifferentiableAt ℝ F (t, y))
    (v : V) : fderiv ℝ (fun y => F (t, y)) y v = prodPartialSnd F v (t, y) := by
  have h : HasFDerivAt (fun y : V => (t, y)) (ContinuousLinearMap.inr ℝ ℝ V) y :=
    hasFDerivAt_prodMk_right t y
  have h2 := (hF.hasFDerivAt.comp y h).fderiv
  simp only [Function.comp_def] at h2
  rw [h2]
  rfl

/-- `∂ₜᵏ F(t, y)` is the `k`-th derivative of `t ↦ F(t, y)`. -/
theorem iteratedDeriv_eq_iterate_prodPartialFst (hF : ContDiffOn ℝ ∞ F S) (hS : IsOpen S)
    {y : V} (hy : ∀ t : ℝ, (t, y) ∈ S) (k : ℕ) :
    iteratedDeriv k (fun t => F (t, y)) = fun t => prodPartialFst^[k] F (t, y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [Function.iterate_succ_apply']
    have hc := contDiffOn_iterate_prodPartialFst hF hS k
    exact (hasDerivAt_prodPartialFst ((hc.contDiffAt (hS.mem_nhds (hy t))).differentiableAt
      (by simp))).deriv

end Partial

/-! ## Derivatives at `0` in one variable -/

section OneVar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Leibniz' rule for `t • L(t)`**: `(t L)⁽ᵏ⁺¹⁾ = t L⁽ᵏ⁺¹⁾ + (k + 1) L⁽ᵏ⁾`. -/
theorem iteratedDeriv_succ_smul_id {L : ℝ → E} (hL : ContDiff ℝ ∞ L) (k : ℕ) :
    iteratedDeriv (k + 1) (fun t => t • L t) =
      fun t => t • iteratedDeriv (k + 1) L t + ((k : ℝ) + 1) • iteratedDeriv k L t := by
  induction k generalizing L with
  | zero =>
    funext t
    have h : HasDerivAt (fun t => t • L t) (t • deriv L t + (1 : ℝ) • L t) t :=
      (hasDerivAt_id t).smul (hL.differentiable (by simp) t).hasDerivAt
    simp only [iteratedDeriv_one, iteratedDeriv_zero, CharP.cast_eq_zero, zero_add, one_smul]
    rw [h.deriv]
    simp [add_comm]
  | succ k ih =>
    have hL' : ContDiff ℝ ∞ (deriv L) := hL.iterate_deriv 1
    have hd : deriv (fun t => t • L t) = fun t => L t + t • deriv L t := by
      funext t
      have h : HasDerivAt (fun t => t • L t) (t • deriv L t + (1 : ℝ) • L t) t :=
        (hasDerivAt_id t).smul (hL.differentiable (by simp) t).hasDerivAt
      rw [h.deriv]
      simp [add_comm]
    rw [iteratedDeriv_succ', hd]
    funext t
    rw [iteratedDeriv_fun_add (f := L) (g := fun t => t • deriv L t)
      (hL.contDiffAt.of_le (by exact_mod_cast le_top))
      ((contDiff_id.smul hL').contDiffAt.of_le (by exact_mod_cast le_top)), ih hL']
    simp only [← iteratedDeriv_succ']
    push_cast
    module

/-- **The `(k + 1)`-th derivative of `t L(t)` at `0`** is `(k + 1) L⁽ᵏ⁾(0)`. -/
theorem iteratedDeriv_succ_smul_id_zero {L : ℝ → E} (hL : ContDiff ℝ ∞ L) (k : ℕ) :
    iteratedDeriv (k + 1) (fun t => t • L t) 0 = ((k : ℝ) + 1) • iteratedDeriv k L 0 := by
  rw [iteratedDeriv_succ_smul_id hL k]
  simp

/-- **The `(k + 1)`-th derivative of `∫₀ᵗ M`** is `M⁽ᵏ⁾`. -/
theorem iteratedDeriv_succ_integral [CompleteSpace E] {M : ℝ → E} (hM : Continuous M) (k : ℕ) :
    iteratedDeriv (k + 1) (fun t => ∫ r in (0 : ℝ)..t, M r) = iteratedDeriv k M := by
  rw [iteratedDeriv_succ']
  congr 1
  funext t
  exact hM.deriv_integral M 0 t

end OneVar

/-! ## Differentiation under the integral sign -/

section Integral

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ V] {F : ℝ × V → E} {U : Set V}

omit [FiniteDimensional ℝ V] in
/-- A slice `t ↦ G(t, y)` of a smooth function on `ℝ × U` is smooth. -/
theorem contDiff_slice {G : ℝ × V → E} (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (hU : IsOpen U)
    {y : V} (hy : y ∈ U) : ContDiff ℝ ∞ (fun t => G (t, y)) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (hG.contDiffAt ((isOpen_univ.prod hU).mem_nhds (Set.mk_mem_prod (mem_univ t) hy))).comp t
      (contDiffAt_id.prodMk contDiffAt_const)

/-- **Differentiation under the integral sign**: for `F` smooth on `ℝ × U`,
`D_y ∫₀ᵗ F(r, y) dr = ∫₀ᵗ D_y F(r, y) dr`. -/
theorem hasFDerivAt_integral_slice (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) {y : V}
    (hy : y ∈ U) (t : ℝ) :
    HasFDerivAt (fun y => ∫ r in (0 : ℝ)..t, F (r, y))
      (∫ r in (0 : ℝ)..t, (fderiv ℝ F (r, y)).comp (ContinuousLinearMap.inr ℝ ℝ V)) y := by
  have hS : IsOpen (univ ×ˢ U) := (isOpen_univ : IsOpen (univ : Set ℝ)).prod hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y hy
  have hsub : closedBall y (ε / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  set G : ℝ × V → V →L[ℝ] E := fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ V)
  have hGc : ContinuousOn G (univ ×ˢ U) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hS).1 hF).2.continuousOn.clm_comp continuousOn_const
  have hK : IsCompact (uIcc 0 t ×ˢ closedBall y (ε / 2)) :=
    isCompact_uIcc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hGc.mono (prod_mono (subset_univ _) hsub))
  have hslice : ∀ z ∈ U, Continuous fun r : ℝ => F (r, z) := fun z hz =>
    (contDiff_slice hF hU hz).continuous
  have hGslice : Continuous fun r : ℝ => G (r, y) :=
    hGc.comp_continuous (continuous_id.prodMk continuous_const)
      fun r => Set.mk_mem_prod (mem_univ r) hy
  have h := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := MeasureTheory.volume) (a := 0) (b := t) (F := fun z r => F (r, z))
    (F' := fun z r => G (r, z)) (bound := fun _ => C) (closedBall_mem_nhds y (half_pos hε))
    (by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact (hslice z hz).aestronglyMeasurable)
    ((hslice y hy).intervalIntegrable _ _) hGslice.aestronglyMeasurable
    (Eventually.of_forall fun r hr z hz =>
      hC (r, z) (Set.mk_mem_prod (uIoc_subset_uIcc hr) hz))
    intervalIntegrable_const
    (Eventually.of_forall fun r _ z hz => by
      have hd : DifferentiableAt ℝ F (r, z) :=
        (hF.contDiffAt (hS.mem_nhds (Set.mk_mem_prod (mem_univ r) (hsub hz)))).differentiableAt
          (by simp)
      exact hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right r z))
  exact h

/-- **Differentiation under the integral sign**, along `v`:
`D_y ∫₀ᵗ F(r, y) dr v = ∫₀ᵗ D_y F(r, y) v dr`. -/
theorem fderiv_integral_apply_eq (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) {y : V}
    (hy : y ∈ U) (t : ℝ) (v : V) :
    fderiv ℝ (fun y => ∫ r in (0 : ℝ)..t, F (r, y)) y v =
      ∫ r in (0 : ℝ)..t, prodPartialSnd F v (r, y) := by
  have hS : IsOpen (univ ×ˢ U) := (isOpen_univ : IsOpen (univ : Set ℝ)).prod hU
  have hGslice : Continuous fun r : ℝ =>
      (fderiv ℝ F (r, y)).comp (ContinuousLinearMap.inr ℝ ℝ V) :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen hS).1 hF).2.continuousOn.clm_comp
      continuousOn_const).comp_continuous (continuous_id.prodMk continuous_const)
      fun r => Set.mk_mem_prod (mem_univ r) hy
  rw [(hasFDerivAt_integral_slice hU hF hy t).fderiv,
    ContinuousLinearMap.intervalIntegral_apply (hGslice.intervalIntegrable _ _)]
  rfl

end Integral

/-! ## The recursion for `qₖ` along the ray -/

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The recursion `(k + 1) qₖ₊₁(u, y) = −D_y qₖ(u, y) u`**, `n ≥ 2`, `y ≠ 0`: Euler's identity for
the `(k + 1)`-homogeneous `qₖ₊₁(·, y)` and `D_u qₖ₊₁(u, y) = −D_y qₖ(u, y)`. -/
theorem succ_smul_laurentKernel_succ (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (k : ℕ) (u : 𝔼) :
    ((k : ℝ) + 1) • laurentKernel n (k + 1) u y =
      -fderiv ℝ (fun y => laurentKernel n k u y) y u := by
  have h1 : HasDerivAt (fun t : ℝ => laurentKernel n (k + 1) (t • u) y)
      (fderiv ℝ (fun u => laurentKernel n (k + 1) u y) u u) 1 := by
    have h := (differentiableAt_laurentKernel_left hn hy (k + 1)
      ((1 : ℝ) • u)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const u)
    simpa only [Function.comp_def, id, one_smul] using h
  have h2 : HasDerivAt (fun t : ℝ => laurentKernel n (k + 1) (t • u) y)
      ((((k + 1 : ℕ) : ℝ) * (1 : ℝ) ^ k) • laurentKernel n (k + 1) u y) 1 := by
    have hfun : (fun t : ℝ => laurentKernel n (k + 1) (t • u) y) =
        fun t => t ^ (k + 1) • laurentKernel n (k + 1) u y := by
      funext t; exact laurentKernel_smul hn hy (k + 1) t u
    rw [hfun]
    simpa using (hasDerivAt_pow (k + 1) (1 : ℝ)).smul_const (laurentKernel n (k + 1) u y)
  rw [← neg_apply, ← fderiv_laurentKernel_left_eq_neg hn hy k u,
    ← h2.unique h1]
  simp

/-! ## Uniqueness -/

/-- `H(·, y)` is analytic on `ℝⁿ`, `n ≥ 2`, `y ≠ 0`, being monogenic [BDS82, 15.8.3, p. 134]. -/
theorem analyticOnNhd_laurentExpKernel_left (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) :
    AnalyticOnNhd ℝ (fun u => laurentExpKernel n u y) univ := by
  have h := analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn isOpen_univ
    (laurentSeries_inv_factorial_monogenic hn hy).1 (laurentSeries_inv_factorial_monogenic hn hy).2
  have hfun : cliffordCoordinatesL2 (laurentSeries n (fun k => ((k.factorial : ℝ))⁻¹) y) =
      fun u => laurentExpKernel n u y :=
    funext fun u => cliffordCoordinatesL2_laurentSeries_inv_factorial y u
  rw [hfun] at h
  exact fun u _ => h u (by simp)

/-- **The converse of 15.8.4 along rays** [BDS82, 15.8.4, pp. 134–135], `n ≥ 2`: if `f` is
smooth on `ℝⁿ × (ℝⁿ ∖ {0})`, analytic in `u`, satisfies the equations (15.5) in the radial
direction,
`D_u f(u, y) u + D_y (∫₀¹ f(s u, y) ds) u = 0` for `u, y ≠ 0`, and `f(0, y) = E(y)`, then
`f = H`. -/
theorem eq_laurentExpKernel_of_radial {f : 𝔼 → 𝔼 → EuclideanCliffordCoordinates n}
    (hn : 2 ≤ n)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ {0}ᶜ))
    (hfa : ∀ y : 𝔼, y ≠ 0 → AnalyticOnNhd ℝ (fun u => f u y) univ)
    (heq : ∀ u y : 𝔼, u ≠ 0 → y ≠ 0 →
      fderiv ℝ (fun u => f u y) u u + fderiv ℝ (fun y => ∫ s in (0 : ℝ)..1, f (s • u) y) y u = 0)
    (h0 : ∀ y : 𝔼, y ≠ 0 → f 0 y = cliffordCoordinatesL2 (cauchyKernel n) y)
    (u : 𝔼) {y : 𝔼} (hy : y ≠ 0) : f u y = laurentExpKernel n u y := by
  by_cases hu : u = 0
  · subst hu; rw [h0 y hy, laurentExpKernel_zero_left hn hy]
  set F : ℝ × 𝔼 → EuclideanCliffordCoordinates n := fun p => f (p.1 • u) p.2 with hFdef
  have hU : IsOpen ({0}ᶜ : Set 𝔼) := isOpen_compl_singleton
  have hS : IsOpen ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set 𝔼)) :=
    (isOpen_univ : IsOpen (univ : Set ℝ)).prod hU
  have hSmem : ∀ {y' : 𝔼}, y' ≠ 0 → ∀ t : ℝ, (t, y') ∈ (univ : Set ℝ) ×ˢ ({0}ᶜ : Set 𝔼) :=
    fun hy' t => Set.mk_mem_prod (mem_univ t) hy'
  have hF : ContDiffOn ℝ ∞ F ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set 𝔼)) :=
    hf.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × 𝔼 => (p.1 • u, p.2)).contDiffOn
      fun p hp => Set.mk_mem_prod (mem_univ _) hp.2
  -- the equations along the ray `t ↦ t u`, multiplied by `t`
  have hkey : ∀ y' : 𝔼, y' ≠ 0 → ∀ t : ℝ,
      t • prodPartialFst F (t, y') = -∫ r in (0 : ℝ)..t, prodPartialSnd F u (r, y') := by
    intro y' hy' t
    by_cases ht : t = 0
    · subst ht; simp
    have hdF : DifferentiableAt ℝ F (t, y') :=
      (hF.contDiffAt (hS.mem_nhds (hSmem hy' t))).differentiableAt (by simp)
    have hdf : DifferentiableAt ℝ (fun w => f w y') (t • u) :=
      (hfa y' hy' _ (mem_univ _)).differentiableAt
    have hPt : prodPartialFst F (t, y') = fderiv ℝ (fun w => f w y') (t • u) u := by
      have h := hdf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const u)
      simp only [id, one_smul] at h
      exact (hasDerivAt_prodPartialFst hdF).unique h
    have hA : (fun y => ∫ s in (0 : ℝ)..1, f (s • (t • u)) y) =
        fun y => t⁻¹ • ∫ r in (0 : ℝ)..t, F (r, y) := by
      funext z
      have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun r => f (r • u) z) t
      simp only [mul_zero, mul_one] at h
      rw [← h, smul_smul, inv_mul_cancel₀ ht, one_smul]
      congr 1; funext s; rw [smul_smul, mul_comm]
    have hint := (hasFDerivAt_integral_slice hU hF hy' t).differentiableAt
    have h := heq (t • u) y' (smul_ne_zero ht hu) hy'
    rw [hA, fderiv_fun_const_smul hint, map_smul, ← hPt, smul_apply, map_smul,
      fderiv_integral_apply_eq hU hF hy' t u, smul_smul, inv_mul_cancel₀ ht, one_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  -- the recursion for `cₖ(y) = ∂ₜᵏ F(0, y)`
  have hrec : ∀ k : ℕ, ∀ y' : 𝔼, y' ≠ 0 →
      ((k : ℝ) + 1) • prodPartialFst^[k + 1] F (0, y') =
        -fderiv ℝ (fun z => prodPartialFst^[k] F (0, z)) y' u := by
    intro k y' hy'
    have hL := contDiff_slice (contDiffOn_prodPartialFst hF hS) hU hy'
    have hM := contDiff_slice (contDiffOn_prodPartialSnd hF hS u) hU hy'
    have hid : (fun t : ℝ => t • prodPartialFst F (t, y')) =
        fun t => -∫ r in (0 : ℝ)..t, prodPartialSnd F u (r, y') := funext (hkey y' hy')
    have h : iteratedDeriv (k + 1) (fun t : ℝ => t • prodPartialFst F (t, y')) 0 =
        iteratedDeriv (k + 1) (fun t => -∫ r in (0 : ℝ)..t, prodPartialSnd F u (r, y')) 0 := by
      rw [hid]
    rw [iteratedDeriv_succ_smul_id_zero hL, iteratedDeriv_fun_neg,
      iteratedDeriv_succ_integral hM.continuous,
      iteratedDeriv_eq_iterate_prodPartialFst (contDiffOn_prodPartialFst hF hS) hS (hSmem hy'),
      iteratedDeriv_eq_iterate_prodPartialFst (contDiffOn_prodPartialSnd hF hS u) hS
        (hSmem hy')] at h
    simp only at h
    rw [← Function.iterate_succ_apply, iterate_prodPartialFst_prodPartialSnd hF hS u k
      (hSmem hy' 0)] at h
    rw [h, fderiv_apply_eq_prodPartialSnd]
    exact ((contDiffOn_iterate_prodPartialFst hF hS k).contDiffAt
      (hS.mem_nhds (hSmem hy' 0))).differentiableAt (by simp)
  -- `cₖ(y) = qₖ(u, y)`
  have hc : ∀ k : ℕ, ∀ y' : 𝔼, y' ≠ 0 → prodPartialFst^[k] F (0, y') = laurentKernel n k u y' := by
    intro k
    induction k with
    | zero =>
      intro y' hy'
      simp only [Function.iterate_zero, id, F, zero_smul]
      rw [h0 y' hy', laurentKernel_eq_iteratedFDeriv]
      simp
    | succ k ih =>
      intro y' hy'
      have hfd : fderiv ℝ (fun z => prodPartialFst^[k] F (0, z)) y' =
          fderiv ℝ (fun z => laurentKernel n k u z) y' :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hy') ih)
      have h := hrec k y' hy'
      rw [hfd, ← succ_smul_laurentKernel_succ hn hy' k u] at h
      exact smul_right_injective _ (by positivity : (k : ℝ) + 1 ≠ 0) h
  -- the Taylor series of `t ↦ f(t u, y)` at `0`
  set g : ℝ → EuclideanCliffordCoordinates n := fun t => F (t, y) with hgdef
  have hgd : ∀ k, iteratedDeriv k g 0 = laurentKernel n k u y := fun k => by
    rw [hgdef, iteratedDeriv_eq_iterate_prodPartialFst hF hS (hSmem hy)]
    exact hc k y hy
  have hga : AnalyticOnNhd ℝ g univ := fun t _ =>
    (hfa y hy (t • u) (mem_univ _)).comp (f := fun t : ℝ => t • u) (by fun_prop)
  have hHa : AnalyticOnNhd ℝ (fun t : ℝ => laurentExpKernel n (t • u) y) univ := fun t _ =>
    (analyticOnNhd_laurentExpKernel_left hn hy (t • u) (mem_univ _)).comp
      (f := fun t : ℝ => t • u) (by fun_prop)
  obtain ⟨p, r, hp⟩ := hga 0 (mem_univ _)
  have hev : g =ᶠ[𝓝 0] fun t : ℝ => laurentExpKernel n (t • u) y := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hp.r_pos] with t ht
    have hs := hp.hasSum_iteratedFDeriv ht
    simp only [zero_add] at hs
    rw [← hs.tsum_eq, laurentExpKernel]
    congr 1
    funext k
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hgd, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, laurentKernel_smul hn hy]
  have h := hga.eqOn_of_preconnected_of_eventuallyEq hHa isPreconnected_univ (mem_univ 0) hev
    (mem_univ 1)
  simpa [hgdef, F] using h

/-- **The converse of 15.8.4** [BDS82, 15.8.4, pp. 134–135], `n ≥ 2`: if `f` is smooth on
`ℝⁿ × (ℝⁿ ∖ {0})`, analytic in `u`, satisfies the equations (15.5)
`D_u f(u, y) v + D_y ((1/|u|) ∫₀^{|u|} f(r u/|u|, y) dr) v = 0` for `u, y ≠ 0` and every `v`, and
the initial condition `f(0, y) = E(y)`, then `f(u, y) = H(u, y)`. -/
theorem eq_laurentExpKernel_of_equations {f : 𝔼 → 𝔼 → EuclideanCliffordCoordinates n}
    (hn : 2 ≤ n)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ {0}ᶜ))
    (hfa : ∀ y : 𝔼, y ≠ 0 → AnalyticOnNhd ℝ (fun u => f u y) univ)
    (heq : ∀ u y : 𝔼, u ≠ 0 → y ≠ 0 → ∀ v : 𝔼,
      fderiv ℝ (fun u => f u y) u v +
        fderiv ℝ (fun y => ‖u‖⁻¹ • ∫ r in (0 : ℝ)..‖u‖, f (r • (‖u‖⁻¹ • u)) y) y v = 0)
    (h0 : ∀ y : 𝔼, y ≠ 0 → f 0 y = cliffordCoordinatesL2 (cauchyKernel n) y)
    (u : 𝔼) {y : 𝔼} (hy : y ≠ 0) : f u y = laurentExpKernel n u y := by
  refine eq_laurentExpKernel_of_radial hn hf hfa (fun u y hu hy => ?_) h0 u hy
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hfun : (fun y => ‖u‖⁻¹ • ∫ r in (0 : ℝ)..‖u‖, f (r • (‖u‖⁻¹ • u)) y) =
      fun y => ∫ s in (0 : ℝ)..1, f (s • u) y := by
    funext z
    have h := intervalIntegral.inv_smul_integral_comp_div (a := 0) (b := ‖u‖)
      (fun s => f (s • u) z) ‖u‖
    rw [zero_div, div_self hu0] at h
    rw [← h]
    simp only [smul_smul, div_eq_mul_inv]
  have h := heq u y hu hy u
  rwa [hfun] at h

/-- **The converse of 15.8.4** [BDS82, 15.8.4, pp. 134–135], `n ≥ 2`, for `f` analytic in
`(u, y) ∈ ℝⁿ × (ℝⁿ ∖ {0})`: the equations (15.5) for `u, y ≠ 0` and the initial condition
`f(0, y) = E(y)` give `f = H`. Monogenicity of `f` in `u` and `y` is not needed. -/
theorem eq_laurentExpKernel_of_analyticOnNhd {f : 𝔼 → 𝔼 → EuclideanCliffordCoordinates n}
    (hn : 2 ≤ n)
    (hf : AnalyticOnNhd ℝ (Function.uncurry f) (univ ×ˢ {0}ᶜ))
    (heq : ∀ u y : 𝔼, u ≠ 0 → y ≠ 0 → ∀ v : 𝔼,
      fderiv ℝ (fun u => f u y) u v +
        fderiv ℝ (fun y => ‖u‖⁻¹ • ∫ r in (0 : ℝ)..‖u‖, f (r • (‖u‖⁻¹ • u)) y) y v = 0)
    (h0 : ∀ y : 𝔼, y ≠ 0 → f 0 y = cliffordCoordinatesL2 (cauchyKernel n) y)
    (u : 𝔼) {y : 𝔼} (hy : y ≠ 0) : f u y = laurentExpKernel n u y :=
  eq_laurentExpKernel_of_equations hn hf.contDiffOn_of_completeSpace
    (fun y hy w _ => (hf (w, y) (Set.mk_mem_prod (mem_univ _) hy)).comp
      (f := fun w : 𝔼 => (w, y)) (analyticAt_id.prod analyticAt_const)) heq h0 u hy

end CliffordAnalysis
