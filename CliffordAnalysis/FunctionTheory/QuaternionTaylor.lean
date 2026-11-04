/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.QuaternionFueterPolynomial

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
`∂_s DᵐTₙ = (n!/(n−m)!) (n−m)! ∂_s Dᵐf(a)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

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

/-- **The derivative of a Taylor term**: for `g` analytic at `a`,
`D T_{d+1}[g](h)(v) = (d + 1) D^d(Dg)(a)(h, …, h)(v)`. -/
theorem fderiv_quaternionTaylorTerm_succ {g : EuclideanPoint 4 → ℍ} {a : EuclideanPoint 4}
    (hg : ContDiffAt ℝ ω g a) (d : ℕ) (h v : EuclideanPoint 4) :
    fderiv ℝ (quaternionTaylorTerm g a (d + 1)) h v =
      (d + 1) • iteratedFDeriv ℝ d (fderiv ℝ g) a (fun _ => h) v := by
  set A := iteratedFDeriv ℝ (d + 1) g a
  have hsymm : ∀ (w : Fin (d + 1) → EuclideanPoint 4) (σ : Equiv.Perm (Fin (d + 1))),
      A (w ∘ σ) = A w := fun w σ => hg.iteratedFDeriv_comp_perm w σ
  change fderiv ℝ (fun h => A (fun _ => h)) h v = _
  rw [hasFDerivAt_diagonal_of_symm A hsymm h v, iteratedFDeriv_succ_apply_right,
    Fin.init_update_last, Function.update_self]
  rfl

/-- `Dᵈ(y ↦ Dg(y)(v))(a) = (Dᵈ(Dg)(a))(·)(v)`, `g` analytic at `a`. -/
theorem iteratedFDeriv_fderiv_apply {g : EuclideanPoint 4 → ℍ} {a : EuclideanPoint 4}
    (hg : ContDiffAt ℝ ω g a) (d : ℕ) (w : Fin d → EuclideanPoint 4) (v : EuclideanPoint 4) :
    iteratedFDeriv ℝ d (fun y => fderiv ℝ g y v) a w = iteratedFDeriv ℝ d (fderiv ℝ g) a w v := by
  have h := (ContinuousLinearMap.apply ℝ ℍ v).iteratedFDeriv_comp_left
    (hg.fderiv_right (m := ω) (by simp)) (i := d) (by simp)
  have := congrArg (fun L => L w) h
  simpa [Function.comp_def] using this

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
  have hF : fderiv ℝ (quaternionTaylorTerm g a (d + 1)) h =
      (d + 1) • iteratedFDeriv ℝ d (fderiv ℝ g) a (fun _ => h) :=
    ContinuousLinearMap.ext fun v => by
      rw [fderiv_quaternionTaylorTerm_succ hg d h v]; rfl
  have hD : quaternionDirac g = quaternionDiracCLM ∘ fderiv ℝ g :=
    funext fun y => quaternionDirac_eq_quaternionDiracCLM g y
  have h2 := congrArg (fun L => L (fun _ => h))
    (quaternionDiracCLM.iteratedFDeriv_comp_left (hg.fderiv_right (m := ω) (by simp)) (i := d)
      (by simp))
  rw [quaternionDirac_eq_quaternionDiracCLM, hF, map_nsmul, Nat.cast_smul_eq_nsmul,
    quaternionTaylorTerm, hD]
  exact congrArg _ h2.symm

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
  | 0, _ => by funext h; simp
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', quaternionDirac_iterate_quaternionTaylorTerm hg ha j (by omega)]
    funext h
    obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
    rw [quaternionDirac_const_smul _ ((contDiff_quaternionTaylorTerm _ a _).differentiable
      (by simp) h), hd, quaternionDirac_quaternionTaylorTerm_succ
      ((analyticOnNhd_quaternionDirac_iterate hg j a ha).contDiffAt) d h, smul_smul,
      show n - (j + 1) = d by omega, Function.iterate_succ_apply', Nat.descFactorial_succ]
    congr 1
    rw [show n - j = d + 1 from hd]
    push_cast
    ring

/-- Spatial and other iterated partials pass through real factors. -/
theorem quaternionIterPartial_const_smul {d : ℕ} (s : Fin d → Fin 4) (c : ℝ)
    {F : EuclideanPoint 4 → ℍ} (hF : ContDiff ℝ ∞ F) :
    quaternionIterPartial s (fun x => c • F x) = fun x => c • quaternionIterPartial s F x := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    have h : quaternionPartial (s 0) (fun x => c • F x) =
        fun x => c • quaternionPartial (s 0) F x := by
      funext y
      simp only [CliffordAnalysis.quaternionPartial]
      rw [fderiv_fun_const_smul ((hF.differentiable (by simp)) y)]
      rfl
    change quaternionIterPartial (Fin.tail s) (quaternionPartial (s 0) fun x => c • F x) = _
    rw [h, ih (Fin.tail s) (contDiff_quaternionPartial hF _)]
    rfl

/-- **`∂_s T_d[g] = d! ∂_s g(a)`** for `s` of length `d`, `g` analytic near `a`. -/
theorem quaternionIterPartial_quaternionTaylorTerm {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hg : AnalyticOnNhd ℝ g U) {a : EuclideanPoint 4} (ha : a ∈ U)
    {d : ℕ} (s : Fin d → Fin 4) (h : EuclideanPoint 4) :
    quaternionIterPartial s (quaternionTaylorTerm g a d) h =
      (d.factorial : ℝ) • quaternionIterPartial s g a := by
  induction d generalizing g with
  | zero => simp [quaternionIterPartial, quaternionTaylorTerm_zero]
  | succ d ih =>
    have h1 : quaternionPartial (s 0) (quaternionTaylorTerm g a (d + 1)) =
        fun h => ((d + 1 : ℕ) : ℝ) • quaternionTaylorTerm (quaternionPartial (s 0) g) a d h :=
      funext fun h => quaternionPartial_quaternionTaylorTerm_succ (hg a ha).contDiffAt d (s 0) h
    change quaternionIterPartial (Fin.tail s) (quaternionPartial (s 0)
      (quaternionTaylorTerm g a (d + 1))) h = _
    rw [h1, quaternionIterPartial_const_smul _ _ (contDiff_quaternionTaylorTerm _ a d)]
    simp only
    rw [ih (analyticOnNhd_quaternionPartial hg (s 0)) (Fin.tail s), smul_smul, Nat.factorial_succ, Nat.cast_mul]
    rfl

/-! ## The expansion -/

/-- **Each Taylor term of a left-`(k)`-monogenic function is left-`(k')`-monogenic**,
`k' = min k (n + 1)`. -/
theorem quaternionDirac_iterate_quaternionTaylorTerm_eq_zero {k : ℕ} {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hg : AnalyticOnNhd ℝ g U)
    (hD : EqOn (quaternionDirac^[k] g) 0 U) {a : EuclideanPoint 4} (ha : a ∈ U) (n : ℕ)
    (h : EuclideanPoint 4) : (quaternionDirac^[min k (n + 1)] (quaternionTaylorTerm g a n)) h = 0 := by
  rcases le_or_gt k n with hkn | hkn
  · rw [min_eq_left (by omega), quaternionDirac_iterate_quaternionTaylorTerm hg ha k hkn]
    have hz : (quaternionDirac^[k] g) =ᶠ[𝓝 a] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds ha) hD
    have := (hz.iteratedFDeriv ℝ (n - k)).eq_of_nhds
    simp only [quaternionTaylorTerm, this, iteratedFDeriv_fun_zero]
    simp
  · rw [min_eq_right (by omega), Function.iterate_succ_apply',
      quaternionDirac_iterate_quaternionTaylorTerm hg ha n le_rfl]
    simp only [Nat.sub_self, quaternionTaylorTerm_zero]
    simp [quaternionDirac, quaternionPartial]

/-- **Each group of the second Taylor expansion is a Taylor term**: for `f` left-`(k)`-monogenic on
`U` open and `a ∈ U`,
`∑_{m < min(k, n+1)} ∑_s ((x₀ − a₀)ᵐ/m!)(1/(n−m)!) z_s(x − a) ∂_s Dᵐf(a) = Dⁿf(a)(x − a, …)/n!`. -/
theorem fueterSeries_term_eq_taylor {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hA : AnalyticOnNhd ℝ f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) {a : EuclideanPoint 4} (ha : a ∈ U) (n : ℕ)
    (x : EuclideanPoint 4) :
    ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      ((x 0 - a 0) ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s (x - a) * quaternionIterPartial (Fin.succ ∘ s) (quaternionDirac^[m] f) a) =
      (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f a fun _ => x - a := by
  symm
  set y := x - a
  have hy0 : x 0 - a 0 = y 0 := rfl
  -- Fueter's formula for the `n`-th Taylor term
  have hT := eq_sum_fueterProduct_quaternionDirac_iterate (k := min k (n + 1)) (by omega)
    (contDiff_quaternionTaylorTerm f a n) (quaternionHomogeneous_quaternionTaylorTerm f a n)
    (quaternionDirac_iterate_quaternionTaylorTerm_eq_zero hU hA hD ha n) y
  change (n.factorial : ℝ)⁻¹ • quaternionTaylorTerm f a n y = _
  rw [hT, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := by have := Finset.mem_range.1 hm; omega
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hD' : (quaternionDirac^[m] (quaternionTaylorTerm f a n)) =
      fun h => ((n.descFactorial m : ℕ) : ℝ) •
        quaternionTaylorTerm (quaternionDirac^[m] f) a (n - m) h :=
    quaternionDirac_iterate_quaternionTaylorTerm hA ha m hmn
  rw [hD', quaternionIterPartial_const_smul _ _ (contDiff_quaternionTaylorTerm _ a _)]
  simp only
  rw [quaternionIterPartial_quaternionTaylorTerm (analyticOnNhd_quaternionDirac_iterate hA m) ha]
  simp only [mul_smul_comm, smul_smul]
  rw [hy0]
  congr 1
  have hfac := Nat.factorial_mul_descFactorial hmn
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have : ((n - m).factorial : ℝ) * (n.descFactorial m : ℝ) = n.factorial := by exact_mod_cast hfac
  unfold axisPower
  rw [← this]
  have h1 : ((n - m).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n.descFactorial m : ℕ) : ℝ) ≠ 0 := by
    intro h; rw [h, mul_zero] at this; exact hn this.symm
  field_simp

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
        (fueterProduct s (x - a) * quaternionIterPartial (Fin.succ ∘ s) (quaternionDirac^[m] f) a))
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
        (fueterProduct s (x - a) * quaternionIterPartial (Fin.succ ∘ s) (quaternionDirac^[m] f) a))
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
