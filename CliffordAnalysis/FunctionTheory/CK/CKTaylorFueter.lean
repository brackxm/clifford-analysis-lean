/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKFueterMonogenic

/-!
# The Taylor series of a `(k)`-monogenic function in Fueter's polynomials, CK

[DB78, Theorem 2.2 (ii)], `m ≥ 1`: a left `k`-monogenic `f` in `Ω` is, near each `a ∈ Ω`,

`f(x) = ∑_p ∑_{j ≤ inf(p, k−1)} 1/(j!(p−j)!) ∑_{l₁,…,l_{p−j}} (x₀ − a₀)ʲ (z_{l₁} − a'_{l₁}) ⋯
(z_{l_{p−j}} − a'_{l_{p−j}}) ∂^{p−j}Dʲf/∂x_{l₁}⋯∂x_{l_{p−j}}(a)`, `a'_l = a_l e₀ − a₀ e_l`

(`eventually_hasSum_ckFueterSeries`, `exists_isOpen_hasSum_ckFueterSeries`), the series converging
in coordinates.

## The argument

As for `ℍ` (`FunctionTheory/Quaternion/QuaternionTaylor.lean`): `f` is real-analytic (Theorem 2.2 (i)), so
near `a` it is the sum of its Taylor terms `T_p(h) = Dᵖf(a)(h, …, h)/p!` (`ckPointTaylorTerm`). By
the symmetry of the iterated derivative `D T_{p+1}[g] = (p + 1) T_p[Dg]` and
`∂_α T_{p+1}[g] = (p + 1) T_p[∂_α g]` (`ckPointDirac_ckPointTaylorTerm_succ`,
`ckPartial_ckPointTaylorTerm_succ`), so each `T_p` is homogeneous and left `inf(k, p+1)`-monogenic,
and Fueter's formula for `Dᵏ` (`eq_sum_ckFueterProduct_ckPointDirac_iterate`) expands it, with
`∂_s DʲT_p = (p!/(p−j)!) (p−j)! ∂_s Dʲf(a)`. [DB78] expands the homogeneous parts by
Proposition 2.3.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- **The `p`-th Taylor term** `h ↦ Dᵖg(a)(h, …, h)` (without the `1/p!`), read in coordinates. -/
def ckPointTaylorTerm (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (a : EuclideanPoint (n + 1))
    (p : ℕ) (h : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (iteratedFDeriv ℝ p (fun y => 𝔈 n (g y)) a (fun _ => h))

theorem coords_ckPointTaylorTerm (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (a : EuclideanPoint (n + 1)) (p : ℕ) :
    (fun h => 𝔈 n (ckPointTaylorTerm g a p h)) =
      fun h => iteratedFDeriv ℝ p (fun y => 𝔈 n (g y)) a (fun _ => h) := by
  funext h; simp [ckPointTaylorTerm]

theorem contDiff_coords_ckPointTaylorTerm (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (a : EuclideanPoint (n + 1)) (p : ℕ) :
    ContDiff ℝ ∞ (fun h => 𝔈 n (ckPointTaylorTerm g a p h)) := by
  rw [coords_ckPointTaylorTerm]
  exact (iteratedFDeriv ℝ p _ a).contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)

theorem ckHomogeneous_ckPointTaylorTerm (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (a : EuclideanPoint (n + 1)) (p : ℕ) : CKHomogeneous p (ckPointTaylorTerm g a p) := by
  intro t h
  have := (iteratedFDeriv ℝ p (fun y => 𝔈 n (g y)) a).map_smul_univ (fun _ => t) (fun _ => h)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  simp only [ckPointTaylorTerm, this, map_smul]

theorem ckPointTaylorTerm_zero (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (a h : EuclideanPoint (n + 1)) : ckPointTaylorTerm g a 0 h = g a := by
  simp [ckPointTaylorTerm]

/-- The derivative of a Taylor term, in coordinates or any other normed space. -/
theorem fderiv_coords_ckPointTaylorTerm_succ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : EuclideanPoint (n + 1) → G}
    {a : EuclideanPoint (n + 1)} (hF : ContDiffAt ℝ ω F a) (d : ℕ) (h v : EuclideanPoint (n + 1)) :
    fderiv ℝ (fun h => iteratedFDeriv ℝ (d + 1) F a (fun _ => h)) h v =
      (d + 1) • iteratedFDeriv ℝ d (fderiv ℝ F) a (fun _ => h) v := by
  set A := iteratedFDeriv ℝ (d + 1) F a
  have hsymm : ∀ (w : Fin (d + 1) → EuclideanPoint (n + 1)) (σ : Equiv.Perm (Fin (d + 1))),
      A (w ∘ σ) = A w := fun w σ => hF.iteratedFDeriv_comp_perm w σ
  rw [hasFDerivAt_diagonal_of_symm A hsymm h v, iteratedFDeriv_succ_apply_right,
    Fin.init_update_last, Function.update_self]
  rfl

/-- `Dᵈ(y ↦ DF(y)(v))(a) = (Dᵈ(DF)(a))(·)(v)`, `F` analytic at `a`, in coordinates or any other
normed space. -/
theorem iteratedFDeriv_fderiv_apply_coords {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : EuclideanPoint (n + 1) → G}
    {a : EuclideanPoint (n + 1)} (hF : ContDiffAt ℝ ω F a) (d : ℕ)
    (w : Fin d → EuclideanPoint (n + 1)) (v : EuclideanPoint (n + 1)) :
    iteratedFDeriv ℝ d (fun y => fderiv ℝ F y v) a w = iteratedFDeriv ℝ d (fderiv ℝ F) a w v := by
  have h := (ContinuousLinearMap.apply ℝ G v).iteratedFDeriv_comp_left
    (hF.fderiv_right (m := ω) (by simp)) (i := d) (by simp)
  have := congrArg (fun L => L w) h
  simpa [Function.comp_def] using this

/-- **`∂_α T_{d+1}[g] = (d + 1) T_d[∂_α g]`**, `g` analytic at `a` in coordinates. -/
theorem ckPartial_ckPointTaylorTerm_succ {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {a : EuclideanPoint (n + 1)} (hg : ContDiffAt ℝ ω (fun y => 𝔈 n (g y)) a) (d : ℕ)
    (α : Fin (n + 1)) (h : EuclideanPoint (n + 1)) :
    ckPartial α (ckPointTaylorTerm g a (d + 1)) h =
      ((d + 1 : ℕ) : ℝ) • ckPointTaylorTerm (ckPartial α g) a d h := by
  apply (𝔈 n).injective
  rw [coords_ckPartial, coords_ckPointTaylorTerm, map_smul, ckPointTaylorTerm,
    LinearEquiv.apply_symm_apply, fderiv_coords_ckPointTaylorTerm_succ hg d h _,
    Nat.cast_smul_eq_nsmul]
  congr 1
  rw [← iteratedFDeriv_fderiv_apply_coords hg]
  congr 2
  funext y
  exact (coords_ckPartial α g y).symm

/-- **`D T_{d+1}[g] = (d + 1) T_d[Dg]`**, `g` analytic at `a` in coordinates. -/
theorem ckPointDirac_ckPointTaylorTerm_succ
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {a : EuclideanPoint (n + 1)} (hg : ContDiffAt ℝ ω (fun y => 𝔈 n (g y)) a) (d : ℕ)
    (h : EuclideanPoint (n + 1)) :
    ckPointDirac (ckPointTaylorTerm g a (d + 1)) h =
      ((d + 1 : ℕ) : ℝ) • ckPointTaylorTerm (ckPointDirac g) a d h := by
  set F := fun y => 𝔈 n (g y)
  have hF : fderiv ℝ (fun h => 𝔈 n (ckPointTaylorTerm g a (d + 1) h)) h =
      (d + 1) • iteratedFDeriv ℝ d (fderiv ℝ F) a (fun _ => h) := by
    rw [coords_ckPointTaylorTerm]
    exact ContinuousLinearMap.ext fun v => by
      rw [fderiv_coords_ckPointTaylorTerm_succ hg d h v]; rfl
  have hD : (fun y => 𝔈 n (ckPointDirac g y)) = ckDiracCLM ∘ fderiv ℝ F :=
    funext fun y => coords_ckPointDirac_eq_ckDiracCLM g y
  have h2 := congrArg (fun L => L (fun _ => h))
    (ckDiracCLM.iteratedFDeriv_comp_left (hg.fderiv_right (m := ω) (by simp)) (i := d)
      (by simp))
  apply (𝔈 n).injective
  rw [coords_ckPointDirac_eq_ckDiracCLM, hF, map_nsmul, map_smul, Nat.cast_smul_eq_nsmul,
    ckPointTaylorTerm, LinearEquiv.apply_symm_apply, hD]
  exact congrArg _ h2.symm

/-- `D` and `∂_α` preserve analyticity on an open set, in coordinates. -/
theorem analyticOnNhd_coords_ckPartial {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hg : AnalyticOnNhd ℝ (fun y => 𝔈 n (g y)) U)
    (α : Fin (n + 1)) : AnalyticOnNhd ℝ (fun y => 𝔈 n (ckPartial α g y)) U := fun y hy =>
  (((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n)
    (standardBasisVector α)).analyticAt _).comp (hg.fderiv y hy)).congr
    (Eventually.of_forall fun z => (coords_ckPartial α g z).symm)

theorem analyticOnNhd_coords_ckPointDirac {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hg : AnalyticOnNhd ℝ (fun y => 𝔈 n (g y)) U) :
    AnalyticOnNhd ℝ (fun y => 𝔈 n (ckPointDirac g y)) U := fun y hy =>
  ((ckDiracCLM.analyticAt _).comp (hg.fderiv y hy)).congr
    (Eventually.of_forall fun z => (coords_ckPointDirac_eq_ckDiracCLM g z).symm)

theorem analyticOnNhd_coords_ckPointDirac_iterate
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hg : AnalyticOnNhd ℝ (fun y => 𝔈 n (g y)) U) (j : ℕ) :
    AnalyticOnNhd ℝ (fun y => 𝔈 n (ckPointDirac^[j] g y)) U := by
  induction j with
  | zero => exact hg
  | succ j ih => rw [Function.iterate_succ_apply']; exact analyticOnNhd_coords_ckPointDirac ih

/-- **`Dʲ T_p[g] = (p!/(p−j)!) T_{p−j}[Dʲg]`** for `j ≤ p`, `g` analytic near `a`. -/
theorem ckPointDirac_iterate_ckPointTaylorTerm
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hg : AnalyticOnNhd ℝ (fun y => 𝔈 n (g y)) U) {a : EuclideanPoint (n + 1)} (ha : a ∈ U)
    {p : ℕ} : ∀ j ≤ p, (ckPointDirac^[j] (ckPointTaylorTerm g a p)) =
      fun h => ((p.descFactorial j : ℕ) : ℝ) •
        ckPointTaylorTerm (ckPointDirac^[j] g) a (p - j) h
  | 0, _ => by funext h; simp
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', ckPointDirac_iterate_ckPointTaylorTerm hg ha j (by omega)]
    funext h
    obtain ⟨d, hd⟩ : ∃ d, p - j = d + 1 := ⟨p - j - 1, by omega⟩
    rw [ckPointDirac_smul ((contDiff_coords_ckPointTaylorTerm _ a _).differentiable (by simp) h),
      hd, ckPointDirac_ckPointTaylorTerm_succ
      ((analyticOnNhd_coords_ckPointDirac_iterate hg j a ha).contDiffAt) d h, smul_smul,
      show p - (j + 1) = d by omega, Function.iterate_succ_apply', Nat.descFactorial_succ]
    congr 1
    rw [show p - j = d + 1 from hd]
    push_cast
    ring

/-- Iterated partials pass through real factors. -/
theorem ckPartialWord_const_smul {d : ℕ} (s : Fin d → Fin (n + 1)) (c : ℝ)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiff ℝ ∞ (fun y => 𝔈 n (F y))) :
    ckPartialWord s (fun x => c • F x) = fun x => c • ckPartialWord s F x := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    have h : ckPartial (s 0) (fun x => c • F x) = fun x => c • ckPartial (s 0) F x :=
      funext fun y => ckPartial_smul (hF.differentiable (by simp) y) c _
    change ckPartialWord (Fin.tail s) (ckPartial (s 0) fun x => c • F x) = _
    rw [h, ih (Fin.tail s) (contDiff_coords_ckPartial hF _)]
    rfl

@[deprecated (since := "2026-11-18")] alias ckIterPartial_const_smul := ckPartialWord_const_smul

/-- **`∂_s T_d[g] = d! ∂_s g(a)`** for `s` of length `d`, `g` analytic near `a`. -/
theorem ckPartialWord_ckPointTaylorTerm {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hg : AnalyticOnNhd ℝ (fun y => 𝔈 n (g y)) U)
    {a : EuclideanPoint (n + 1)} (ha : a ∈ U) {d : ℕ} (s : Fin d → Fin (n + 1))
    (h : EuclideanPoint (n + 1)) :
    ckPartialWord s (ckPointTaylorTerm g a d) h = (d.factorial : ℝ) • ckPartialWord s g a := by
  induction d generalizing g with
  | zero => simp [ckPartialWord, ckPointTaylorTerm_zero]
  | succ d ih =>
    have h1 : ckPartial (s 0) (ckPointTaylorTerm g a (d + 1)) =
        fun h => ((d + 1 : ℕ) : ℝ) • ckPointTaylorTerm (ckPartial (s 0) g) a d h :=
      funext fun h => ckPartial_ckPointTaylorTerm_succ (hg a ha).contDiffAt d (s 0) h
    change ckPartialWord (Fin.tail s) (ckPartial (s 0) (ckPointTaylorTerm g a (d + 1))) h = _
    rw [h1, ckPartialWord_const_smul _ _ (contDiff_coords_ckPointTaylorTerm _ a d)]
    simp only
    rw [ih (analyticOnNhd_coords_ckPartial hg (s 0)) (Fin.tail s), smul_smul, Nat.factorial_succ,
      Nat.cast_mul]
    rfl

@[deprecated (since := "2026-11-18")]
alias ckIterPartial_ckPointTaylorTerm := ckPartialWord_ckPointTaylorTerm

/-- **Each Taylor term of a left-`(k)`-monogenic function is left-`(min k (p+1))`-monogenic.** -/
theorem ckPointDirac_iterate_ckPointTaylorTerm_eq_zero {k : ℕ}
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hg : AnalyticOnNhd ℝ (fun y => 𝔈 n (g y)) U)
    (hD : EqOn (ckPointDirac^[k] g) 0 U) {a : EuclideanPoint (n + 1)} (ha : a ∈ U) (p : ℕ)
    (h : EuclideanPoint (n + 1)) :
    (ckPointDirac^[min k (p + 1)] (ckPointTaylorTerm g a p)) h = 0 := by
  rcases le_or_gt k p with hkp | hkp
  · rw [min_eq_left (by omega), ckPointDirac_iterate_ckPointTaylorTerm hg ha k hkp]
    have hz : (fun y => 𝔈 n ((ckPointDirac^[k] g) y)) =ᶠ[𝓝 a] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds ha) fun y hy => by simp [hD hy]
    have := (hz.iteratedFDeriv ℝ (p - k)).eq_of_nhds
    simp only [ckPointTaylorTerm, this, iteratedFDeriv_fun_zero]
    simp
  · rw [min_eq_right (by omega), Function.iterate_succ_apply',
      ckPointDirac_iterate_ckPointTaylorTerm hg ha p le_rfl]
    simp only [Nat.sub_self, ckPointTaylorTerm_zero]
    simp [ckPointDirac, ckPartial_const]

/-- **Each group of the expansion is a Taylor term**: for `f` left-`(k)`-monogenic on `U` open,
analytic in coordinates, and `a ∈ U`,
`∑_{j < min(k, p+1)} ∑_s ((x₀ − a₀)ʲ/j!)(1/(p−j)!) z_s(x − a) ∂_s Dʲf(a) = Dᵖf(a)(x − a, …)/p!`. -/
theorem ckFueterSeries_term_eq_taylor {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hA : AnalyticOnNhd ℝ (fun y => 𝔈 n (f y)) U)
    (hD : EqOn (ckPointDirac^[k] f) 0 U) {a : EuclideanPoint (n + 1)} (ha : a ∈ U) (p : ℕ)
    (x : EuclideanPoint (n + 1)) :
    ∑ j ∈ Finset.range (min k (p + 1)), ∑ s : Fin (p - j) → Fin n,
      ((x 0 - a 0) ^ j / j.factorial * ((p - j).factorial : ℝ)⁻¹) •
        (ckFueterProduct s (x - a) * ckPartialWord (Fin.succ ∘ s) (ckPointDirac^[j] f) a) =
      (p.factorial : ℝ)⁻¹ • ckPointTaylorTerm f a p (x - a) := by
  symm
  set y := x - a
  have hy0 : x 0 - a 0 = y 0 := rfl
  have hT := eq_sum_ckFueterProduct_ckPointDirac_iterate (k := min k (p + 1)) (by omega)
    (contDiff_coords_ckPointTaylorTerm f a p) (ckHomogeneous_ckPointTaylorTerm f a p)
    (ckPointDirac_iterate_ckPointTaylorTerm_eq_zero hU hA hD ha p) y
  rw [hT, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjp : j ≤ p := by have := Finset.mem_range.1 hj; omega
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ckPointDirac_iterate_ckPointTaylorTerm hA ha j hjp,
    ckPartialWord_const_smul _ _ (contDiff_coords_ckPointTaylorTerm _ a _)]
  simp only
  rw [ckPartialWord_ckPointTaylorTerm (analyticOnNhd_coords_ckPointDirac_iterate hA j) ha]
  simp only [mul_smul_comm, smul_smul]
  rw [hy0, ckAxisMonomial]
  congr 1
  have hfac := Nat.factorial_mul_descFactorial hjp
  have hn : (p.factorial : ℝ) ≠ 0 := by positivity
  have : ((p - j).factorial : ℝ) * (p.descFactorial j : ℝ) = p.factorial := by exact_mod_cast hfac
  rw [← this]
  have h1 : ((p - j).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((p.descFactorial j : ℕ) : ℝ) ≠ 0 := by
    intro h; rw [h, mul_zero] at this; exact hn this.symm
  field_simp

/-- **The Taylor series of a left-`(k)`-monogenic function in Fueter's polynomials**
[DB78, Theorem 2.2 (ii)], `n ≥ 1`: for `f` left-`(k)`-monogenic on `U` open and `a ∈ U`, near `a`,
`f(x) = ∑_p ∑_{j < min(k, p+1)} ∑_{s ∈ {1,…,m}^{p−j}} ((x₀ − a₀)ʲ/j!)(1/(p−j)!)
z_{s₁}(x − a) ⋯ z_{s_{p−j}}(x − a) ∂_{s_{p−j}} ⋯ ∂_{s₁} Dʲf(a)`, the series converging in
coordinates. -/
theorem eventually_hasSum_ckFueterSeries (hn : 1 ≤ n) {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k (fun y => 𝔈 n (f y)) U)
    (hD : EqOn (ckPointDirac^[k] f) 0 U) {a : EuclideanPoint (n + 1)} (ha : a ∈ U) :
    ∀ᶠ x in 𝓝 a, HasSum (fun p => 𝔈 n (∑ j ∈ Finset.range (min k (p + 1)),
      ∑ s : Fin (p - j) → Fin n,
        ((x 0 - a 0) ^ j / j.factorial * ((p - j).factorial : ℝ)⁻¹) •
          (ckFueterProduct s (x - a) * ckPartialWord (Fin.succ ∘ s) (ckPointDirac^[j] f) a)))
      (𝔈 n (f x)) := by
  have hA : AnalyticOnNhd ℝ (fun y => 𝔈 n (f y)) U :=
    analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero hn hU
      (contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hU hf hD) hD
  obtain ⟨P, r, hP⟩ := hA a ha
  have hball : ∀ᶠ x in 𝓝 a, x - a ∈ Metric.eball (0 : EuclideanPoint (n + 1)) r := by
    have hc : Tendsto (fun x : EuclideanPoint (n + 1) => x - a) (𝓝 a) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto a
        (f := fun x : EuclideanPoint (n + 1) => x - a)
    exact hc (Metric.eball_mem_nhds _ hP.r_pos)
  filter_upwards [hball] with x hx
  have hS := hP.hasSum_iteratedFDeriv hx
  rw [add_sub_cancel] at hS
  refine hS.congr_fun fun p => ?_
  rw [ckFueterSeries_term_eq_taylor hU hA hD ha p x, map_smul, ckPointTaylorTerm,
    LinearEquiv.apply_symm_apply]

theorem ckFueterZ_sub (l : Fin n) (x a : EuclideanPoint (n + 1)) :
    ckFueterZ l x - ckFueterZ l a = ckFueterZ l (x - a) := by
  simp only [ckFueterZ, Pi.sub_apply, sub_smul]
  abel

/-- **[DB78, Theorem 2.2 (ii)]** as the paper writes it: an open neighbourhood `Ω_a ⊆ Ω` of `a`,
`j ≤ inf(p, k − 1)`, the factors `z_l − a'_l`, `a'_l = a_l e₀ − a₀ e_l`, and `1/(j!(p − j)!)`. -/
theorem exists_isOpen_hasSum_ckFueterSeries (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {k : ℕ} (hk : 1 ≤ k) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ k (fun y => 𝔈 n (f y)) Ω) (hD : EqOn (ckPointDirac^[k] f) 0 Ω)
    {a : EuclideanPoint (n + 1)} (ha : a ∈ Ω) :
    ∃ Ωa : Set (EuclideanPoint (n + 1)), IsOpen Ωa ∧ a ∈ Ωa ∧ Ωa ⊆ Ω ∧ ∀ x ∈ Ωa,
      HasSum (fun p => 𝔈 n (∑ j ∈ Finset.range (min p (k - 1) + 1), ∑ s : Fin (p - j) → Fin n,
        ((j.factorial : ℝ) * (p - j).factorial)⁻¹ • ((x 0 - a 0) ^ j •
          ((List.ofFn fun i => ckFueterZ (s i) x - ckFueterZ (s i) a).prod *
            ckPartialWord (Fin.succ ∘ s) (ckPointDirac^[j] f) a)))) (𝔈 n (f x)) := by
  obtain ⟨V, hVsub, hVo, haV⟩ := mem_nhds_iff.1
    ((eventually_hasSum_ckFueterSeries hn hΩ hf hD ha).and (hΩ.mem_nhds ha))
  refine ⟨V, hVo, haV, fun x hx => (hVsub hx).2, fun x hx => ((hVsub hx).1).congr_fun fun p => ?_⟩
  rw [show min p (k - 1) + 1 = min k (p + 1) by omega]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  have hprod : (List.ofFn fun i => ckFueterZ (s i) x - ckFueterZ (s i) a).prod =
      ckFueterProduct s (x - a) := by
    simp only [ckFueterProduct, ckFueterZ_sub]
  rw [hprod, smul_smul]
  congr 1
  rw [mul_inv]
  ring

end CliffordAnalysis
