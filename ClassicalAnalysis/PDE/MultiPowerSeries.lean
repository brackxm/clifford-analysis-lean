/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.BanachPowerSeries
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Real power series in finitely many variables as functions

A formal power series `c = ∑_m c_m X^m` in the variables `σ` (a finite type) defines the function
`psEval c p = ∑_m c_m ∏ᵢ pᵢ^{mᵢ}` on `σ → ℝ`. The series converges in the sup-norm ball of radius
`r` when `∑_m |c_m| r'^{|m|}` converges for every `r' < r` (`PSConv c r`). This holds for sums,
products and partial derivatives of such series, and evaluation is a ring homomorphism there. The
function is differentiated termwise (`hasFDerivAt_tsum_of_isPreconnected`): its partial derivative
in direction `i` is the evaluation of the formal derivative `MvPowerSeries.pderiv i c`. Iterated,
the partial derivatives along a list `l` of directions evaluate `psPdList l c`, whose constant
term is `∏ᵢ αᵢ! · c_α`, `α` the exponent of `l`. So a convergent series vanishing near `0` is
zero.

* `psEval`, `PSConv` — evaluation and convergence on a ball.
* `PSConv.add`, `PSConv.mul`, `PSConv.pow`, `psConv_sum`, `PSConv.pderiv`, … — the algebra.
* `psEval_add`, `psEval_mul`, `psEval_pow`, `psEval_sum`, `psEval_C`, `psEval_X`,
  `psEval_zero_point` — evaluation.
* `PSConv.hasFDerivAt`, `pdFun_psEval` — termwise differentiation.
* `pdList_psEval`, `pdList_psEval_pi` — iterated partial derivatives, also for finitely many
  series at once.
* `coeff_zero_psPdList` — `coeff 0 (psPdList l c) = ∏ᵢ αᵢ! · c_α`.
* `PSConv.eq_zero_of_eventually`, `PSConv.eq_of_eventually` — the identity theorem.

Clifford-free; part of the classical Cauchy–Kowalevski theorem
(`ClassicalAnalysis/PDE/CauchyKowalevski.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

variable {σ : Type*}

/-! ## Convergence on a ball -/

/-- The power series `c` converges absolutely on the closed sup-norm balls of every radius
`r' < r`: `∑_m |c_m| r'^{|m|} < ∞`. -/
def PSConv (c : MvPowerSeries σ ℝ) (r : ℝ) : Prop :=
  ∀ r', 0 ≤ r' → r' < r → Summable fun m : σ →₀ ℕ => |MvPowerSeries.coeff m c| * r' ^ m.degree

/-- Convergence on a ball implies convergence on every smaller ball. -/
theorem PSConv.mono {c : MvPowerSeries σ ℝ} {r s : ℝ} (hc : PSConv c r) (h : s ≤ r) :
    PSConv c s := fun r' h0 h1 => hc r' h0 (h1.trans_le h)

/-- A power series with finitely many nonzero coefficients converges everywhere. -/
theorem psConv_of_finite {c : MvPowerSeries σ ℝ}
    (hc : (Function.support fun m => MvPowerSeries.coeff m c).Finite) (r : ℝ) : PSConv c r :=
  fun r' _ _ => summable_of_ne_finset_zero (s := hc.toFinset) fun m hm => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm
    rw [hm, abs_zero, zero_mul]

/-- The zero series converges everywhere. -/
theorem psConv_zero (r : ℝ) : PSConv (0 : MvPowerSeries σ ℝ) r :=
  psConv_of_finite (by simp) r

/-- A constant converges everywhere. -/
theorem psConv_C (a : ℝ) (r : ℝ) : PSConv (MvPowerSeries.C a : MvPowerSeries σ ℝ) r := by
  classical
  refine psConv_of_finite ((Set.finite_singleton 0).subset fun m hm => ?_) r
  by_contra h
  exact hm (show MvPowerSeries.coeff m (MvPowerSeries.C a) = 0 by simp_all [MvPowerSeries.coeff_C])

/-- The series `1` converges everywhere. -/
theorem psConv_one (r : ℝ) : PSConv (1 : MvPowerSeries σ ℝ) r := by
  simpa using psConv_C (σ := σ) 1 r

/-- A variable converges everywhere. -/
theorem psConv_X (i : σ) (r : ℝ) : PSConv (MvPowerSeries.X i : MvPowerSeries σ ℝ) r := by
  classical
  refine psConv_of_finite ((Set.finite_singleton (Finsupp.single i 1)).subset fun m hm => ?_) r
  by_contra h
  exact hm (show MvPowerSeries.coeff m (MvPowerSeries.X i) = 0 by simp_all [MvPowerSeries.coeff_X])

/-- Sums of convergent series converge. -/
theorem PSConv.add {c d : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) (hd : PSConv d r) :
    PSConv (c + d) r := fun r' h0 h1 => by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    ((hc r' h0 h1).add (hd r' h0 h1))
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

/-- Negatives of convergent series converge. -/
theorem PSConv.neg {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) : PSConv (-c) r :=
  fun r' h0 h1 => by simpa only [map_neg, abs_neg] using hc r' h0 h1

/-- Differences of convergent series converge. -/
theorem PSConv.sub {c d : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) (hd : PSConv d r) :
    PSConv (c - d) r := by
  rw [sub_eq_add_neg]
  exact hc.add hd.neg

/-- Scalar multiples of convergent series converge. -/
theorem PSConv.smul {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) (a : ℝ) :
    PSConv (a • c) r := fun r' h0 h1 => by
  refine ((hc r' h0 h1).mul_left |a|).congr fun m => ?_
  rw [map_smul, smul_eq_mul, abs_mul, mul_assoc]

/-- Products of convergent series converge (the Cauchy product). -/
theorem PSConv.mul {c d : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) (hd : PSConv d r) :
    PSConv (c * d) r := fun r' h0 h1 => by
  classical
  have hfg := (hc r' h0 h1).mul_of_nonneg (hd r' h0 h1)
    (fun m => mul_nonneg (abs_nonneg _) (pow_nonneg h0 _))
    (fun m => mul_nonneg (abs_nonneg _) (pow_nonneg h0 _))
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg h0 _))
    (fun m => ?_) (summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun m => |MvPowerSeries.coeff m c| * r' ^ m.degree)
      (g := fun m => |MvPowerSeries.coeff m d| * r' ^ m.degree) hfg)
  rw [MvPowerSeries.coeff_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  rw [← hq, map_add, pow_add, abs_mul]
  exact le_of_eq (by ring)

/-- Powers of convergent series converge. -/
theorem PSConv.pow {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) (n : ℕ) :
    PSConv (c ^ n) r := by
  induction n with
  | zero => simpa using psConv_one r
  | succ n ih => simpa [pow_succ] using ih.mul hc

/-- Finite sums of convergent series converge. -/
theorem psConv_sum {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ ℝ} {r : ℝ}
    (h : ∀ i ∈ s, PSConv (f i) r) : PSConv (∑ i ∈ s, f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psConv_zero r
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## Evaluation -/

variable [Fintype σ]

/-- The function of the power series `c`: `psEval c p = ∑_m c_m ∏ᵢ pᵢ^{mᵢ}`. -/
def psEval (c : MvPowerSeries σ ℝ) (p : σ → ℝ) : ℝ :=
  psAeval (fun m => MvPowerSeries.coeff m c) p

/-- `psEval c p = ∑_m c_m ∏ᵢ pᵢ^{mᵢ}`. -/
theorem psEval_def (c : MvPowerSeries σ ℝ) (p : σ → ℝ) :
    psEval c p = ∑' m, MvPowerSeries.coeff m c * ∏ i, p i ^ m i := rfl

/-- The terms of `psEval c p` are absolutely summable for `‖p‖ < r`. -/
theorem PSConv.summable_abs {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) {p : σ → ℝ}
    (hp : ‖p‖ < r) :
    Summable fun m : σ →₀ ℕ => |MvPowerSeries.coeff m c * ∏ i, p i ^ m i| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) (hc ‖p‖ (norm_nonneg _) hp)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa only [Real.norm_eq_abs] using
    norm_prod_pow_le (𝔸 := ℝ) (fun i => norm_le_pi_norm p i) m

/-- The terms of `psEval c p` are summable for `‖p‖ < r`. -/
theorem PSConv.summable {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) {p : σ → ℝ}
    (hp : ‖p‖ < r) :
    Summable fun m : σ →₀ ℕ => MvPowerSeries.coeff m c * ∏ i, p i ^ m i :=
  Summable.of_norm (by simpa only [Real.norm_eq_abs] using hc.summable_abs hp)

/-- The series of `psEval c p` converges to it for `‖p‖ < r`. -/
theorem PSConv.hasSum {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) {p : σ → ℝ}
    (hp : ‖p‖ < r) :
    HasSum (fun m : σ →₀ ℕ => MvPowerSeries.coeff m c * ∏ i, p i ^ m i) (psEval c p) :=
  (hc.summable hp).hasSum

/-- Evaluation is additive. -/
theorem psEval_add {c d : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) (hd : PSConv d r)
    {p : σ → ℝ} (hp : ‖p‖ < r) : psEval (c + d) p = psEval c p + psEval d p := by
  rw [psEval_def]
  simp only [map_add, add_mul]
  exact ((hc.hasSum hp).add (hd.hasSum hp)).tsum_eq

/-- Evaluation commutes with negation (no convergence needed). -/
theorem psEval_neg (c : MvPowerSeries σ ℝ) (p : σ → ℝ) : psEval (-c) p = -psEval c p := by
  rw [psEval_def, psEval_def, ← tsum_neg]
  simp only [map_neg, neg_mul]

/-- Evaluation commutes with differences. -/
theorem psEval_sub {c d : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) (hd : PSConv d r)
    {p : σ → ℝ} (hp : ‖p‖ < r) : psEval (c - d) p = psEval c p - psEval d p := by
  rw [sub_eq_add_neg, psEval_add hc hd.neg hp, psEval_neg, sub_eq_add_neg]

/-- Evaluation commutes with scalar multiplication (no convergence needed). -/
theorem psEval_smul (a : ℝ) (c : MvPowerSeries σ ℝ) (p : σ → ℝ) :
    psEval (a • c) p = a * psEval c p := by
  rw [psEval_def, psEval_def, ← tsum_mul_left]
  simp only [map_smul, smul_eq_mul, mul_assoc]

/-- Evaluation is multiplicative. -/
theorem psEval_mul {c d : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) (hd : PSConv d r)
    {p : σ → ℝ} (hp : ‖p‖ < r) : psEval (c * d) p = psEval c p * psEval d p := by
  classical
  have h12 : Summable fun x : (σ →₀ ℕ) × (σ →₀ ℕ) =>
      (MvPowerSeries.coeff x.1 c * ∏ i, p i ^ x.1 i) *
        (MvPowerSeries.coeff x.2 d * ∏ i, p i ^ x.2 i) :=
    summable_mul_of_summable_norm (R := ℝ)
      (f := fun m => MvPowerSeries.coeff m c * ∏ i, p i ^ m i)
      (g := fun m => MvPowerSeries.coeff m d * ∏ i, p i ^ m i)
      (by simp only [Real.norm_eq_abs]; exact hc.summable_abs hp)
      (by simp only [Real.norm_eq_abs]; exact hd.summable_abs hp)
  rw [psEval_def c, psEval_def d,
    (hc.summable hp).tsum_mul_tsum_eq_tsum_sum_antidiagonal (hd.summable hp) h12, psEval_def]
  congr 1
  funext m
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  rw [← hq]
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

/-- A constant evaluates to itself. -/
theorem psEval_C (a : ℝ) (p : σ → ℝ) : psEval (MvPowerSeries.C a : MvPowerSeries σ ℝ) p = a := by
  classical
  rw [psEval_def, tsum_eq_single 0 fun m hm => by simp [MvPowerSeries.coeff_C, hm]]
  simp [MvPowerSeries.coeff_C]

/-- The series `1` evaluates to `1`. -/
theorem psEval_one (p : σ → ℝ) : psEval (1 : MvPowerSeries σ ℝ) p = 1 := by
  simpa using psEval_C (σ := σ) 1 p

/-- The variable `Xᵢ` evaluates to `pᵢ`. -/
theorem psEval_X (i : σ) (p : σ → ℝ) : psEval (MvPowerSeries.X i : MvPowerSeries σ ℝ) p = p i := by
  classical
  rw [psEval_def, tsum_eq_single (Finsupp.single i 1) fun m hm => by
    simp [MvPowerSeries.coeff_X, hm]]
  simp [MvPowerSeries.coeff_X, Finsupp.single_apply, pow_ite]

/-- Evaluation commutes with powers. -/
theorem psEval_pow {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) {p : σ → ℝ} (hp : ‖p‖ < r)
    (n : ℕ) : psEval (c ^ n) p = psEval c p ^ n := by
  induction n with
  | zero => simp [psEval_one]
  | succ n ih => rw [pow_succ, psEval_mul (hc.pow n) hc hp, ih, pow_succ]

/-- Evaluation commutes with finite sums. -/
theorem psEval_sum {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ ℝ} {r : ℝ}
    (h : ∀ i ∈ s, PSConv (f i) r) {p : σ → ℝ} (hp : ‖p‖ < r) :
    psEval (∑ i ∈ s, f i) p = ∑ i ∈ s, psEval (f i) p := by
  rw [psEval_def]
  simp only [map_sum, Finset.sum_mul]
  exact (hasSum_sum fun i hi => (h i hi).hasSum hp).tsum_eq

/-- At the origin a power series takes the value of its constant coefficient. -/
theorem psEval_zero_point (c : MvPowerSeries σ ℝ) : psEval c 0 = MvPowerSeries.coeff 0 c := by
  rw [psEval_def, tsum_eq_single 0 fun m hm => ?_]
  · simp
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]

omit [Fintype σ] in
/-- Formal partial derivatives of convergent series converge on the same ball. -/
theorem PSConv.pderiv {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) (i : σ) :
    PSConv (MvPowerSeries.pderiv i c) r := fun r' h0 h1 => by
  have hs := (summable_degree_mul_pow (a := fun m => MvPowerSeries.coeff m c) hc h0
    h1).comp_injective (add_left_injective (Finsupp.single i 1))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hs
  simp only [Function.comp_apply, MvPowerSeries.coeff_pderiv, map_add, Finsupp.degree_single,
    Nat.add_sub_cancel, abs_mul]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m i + 1), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (abs_nonneg _)
  push_cast
  exact add_le_add_left (by exact_mod_cast Finsupp.le_degree i m) 1

/-- The iterated formal partial derivative `∂_{l₁} ⋯ ∂_{l_k} c` along a list of directions. -/
def psPdList (l : List σ) (c : MvPowerSeries σ ℝ) : MvPowerSeries σ ℝ :=
  l.foldr (fun i c => MvPowerSeries.pderiv i c) c

omit [Fintype σ] in
/-- `psPdList (i :: l) c = ∂ᵢ (psPdList l c)`. -/
theorem psPdList_cons (i : σ) (l : List σ) (c : MvPowerSeries σ ℝ) :
    psPdList (i :: l) c = MvPowerSeries.pderiv i (psPdList l c) := rfl

omit [Fintype σ] in
/-- Iterated formal partial derivatives of convergent series converge on the same ball. -/
theorem PSConv.psPdList {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) (l : List σ) :
    PSConv (psPdList l c) r := by
  induction l with
  | nil => exact hc
  | cons i l ih => exact ih.pderiv i

/-! ## Termwise differentiation -/

variable [DecidableEq σ]

/-- The derivative of a monomial: its value on `eᵢ` is `mᵢ q^{m − eᵢ}`. -/
theorem hasFDerivAt_monomial (m : σ →₀ ℕ) (q : σ → ℝ) :
    ∃ L : (σ → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun q : σ → ℝ => ∏ i, q i ^ m i) L q ∧
      ∀ i, L (Pi.single i 1) = m i * ∏ j, q j ^ (m - Finsupp.single i 1 : σ →₀ ℕ) j := by
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i (q : σ → ℝ) => q i ^ m i)
    (fun i _ => (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : σ => ℝ) i q).pow (m i))
  refine ⟨_, h, fun i => ?_⟩
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [Finset.prod_congr rfl (f := fun j => q j ^ (m - Finsupp.single i 1 : σ →₀ ℕ) j)
    (g := fun j => q j ^ m j) fun j hj => by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), tsub_zero]]
  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
  ring

/-- In the sup norm, `‖L‖ ≤ ∑ᵢ |L eᵢ|` for a linear form `L` on `σ → ℝ`. -/
theorem norm_le_sum_abs_apply_single (L : (σ → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i, |L (Pi.single i 1)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : L v = ∑ i, v i * L (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum]
  rw [hv, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
    (abs_nonneg _)

/-- The derivative of a monomial at `‖q‖ ≤ r'` has norm at most `|m| r'^{|m|−1}`. -/
theorem norm_le_of_apply_single_eq {m : σ →₀ ℕ} {q : σ → ℝ} {r' : ℝ} (hq : ‖q‖ ≤ r')
    (L : (σ → ℝ) →L[ℝ] ℝ)
    (hL : ∀ i, L (Pi.single i 1) = m i * ∏ j, q j ^ (m - Finsupp.single i 1 : σ →₀ ℕ) j) :
    ‖L‖ ≤ m.degree * r' ^ (m.degree - 1) := by
  refine (norm_le_sum_abs_apply_single L).trans ?_
  rw [Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul, ← Finsupp.degree_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hL, abs_mul, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos (m i) with h | h
  · simp [h]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.2 h
  have hdeg : (m - Finsupp.single i 1).degree = m.degree - 1 := by
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single] at this
    omega
  rw [← hdeg]
  simpa only [Real.norm_eq_abs] using
    norm_prod_pow_le (𝔸 := ℝ) (fun j => (norm_le_pi_norm q j).trans hq) (m - Finsupp.single i 1)

/-- **Termwise differentiation**: inside the ball of convergence `psEval c` has a derivative,
whose value on `eᵢ` is `psEval (∂ᵢ c)`. -/
theorem PSConv.hasFDerivAt {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) {p : σ → ℝ}
    (hp : ‖p‖ < r) :
    ∃ L : (σ → ℝ) →L[ℝ] ℝ, HasFDerivAt (psEval c) L p ∧
      ∀ i, L (Pi.single i 1) = psEval (MvPowerSeries.pderiv i c) p := by
  obtain ⟨r', hpr', hr'r⟩ := exists_between hp
  have hr'0 : 0 ≤ r' := (norm_nonneg p).trans hpr'.le
  choose L hL hLi using fun (m : σ →₀ ℕ) (q : σ → ℝ) => hasFDerivAt_monomial m q
  have hu := summable_degree_mul_pow (a := fun m => MvPowerSeries.coeff m c) hc hr'0 hr'r
  have hbound : ∀ (m : σ →₀ ℕ) (q : σ → ℝ), q ∈ Metric.ball (0 : σ → ℝ) r' →
      ‖MvPowerSeries.coeff m c • L m q‖ ≤
        |MvPowerSeries.coeff m c| * m.degree * r' ^ (m.degree - 1) := fun m q hq => by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_le_of_apply_single_eq
      (mem_ball_zero_iff.1 hq).le (L m q) (hLi m q)) (abs_nonneg _)
  have hpb : p ∈ Metric.ball (0 : σ → ℝ) r' := mem_ball_zero_iff.2 hpr'
  have hD := hasFDerivAt_tsum_of_isPreconnected (f := fun m (q : σ → ℝ) =>
      MvPowerSeries.coeff m c • ∏ i, q i ^ m i) (f' := fun m q => MvPowerSeries.coeff m c • L m q)
    hu Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun m q _ => (hL m q).const_smul (MvPowerSeries.coeff m c)) hbound hpb
    (by simpa only [smul_eq_mul] using hc.summable hp) hpb
  refine ⟨_, hD, fun i => ?_⟩
  have hsum : Summable fun m => MvPowerSeries.coeff m c • L m p :=
    Summable.of_norm_bounded hu fun m => hbound m p hpb
  rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) (Pi.single i 1),
    hsum.map_tsum _ (ContinuousLinearMap.continuous _)]
  simp only [ContinuousLinearMap.apply_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hLi]
  have hsupp : Function.support (fun m : σ →₀ ℕ => MvPowerSeries.coeff m c *
      (m i * ∏ j, p j ^ (m - Finsupp.single i 1 : σ →₀ ℕ) j)) ⊆
      Set.range fun n : σ →₀ ℕ => n + Finsupp.single i 1 := fun m hm => by
    have hmi : m i ≠ 0 := fun h => hm (by simp [h])
    exact ⟨m - Finsupp.single i 1, tsub_add_cancel_of_le
      (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hmi))⟩
  rw [← (add_left_injective (Finsupp.single i 1)).tsum_eq hsupp, psEval_def]
  congr 1
  funext n
  simp only [MvPowerSeries.coeff_pderiv, add_tsub_cancel_right, Finsupp.add_apply,
    Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
  ring

/-- Inside the ball of convergence `psEval c` is differentiable. -/
theorem PSConv.differentiableAt {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) {p : σ → ℝ}
    (hp : ‖p‖ < r) : DifferentiableAt ℝ (psEval c) p :=
  let ⟨_, hL, _⟩ := hc.hasFDerivAt hp
  hL.differentiableAt

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The partial derivative `∂ᵢH(p) = DH(p) eᵢ`. -/
def pdFun (i : σ) (H : (σ → ℝ) → V) : (σ → ℝ) → V := fun p => fderiv ℝ H p (Pi.single i 1)

/-- The iterated partial derivative `∂_{l₁} ⋯ ∂_{l_k} H` along a list of directions. -/
def pdList (l : List σ) (H : (σ → ℝ) → V) : (σ → ℝ) → V := l.foldr pdFun H

omit [Fintype σ] in
/-- `pdList (i :: l) H = ∂ᵢ (pdList l H)`. -/
theorem pdList_cons (i : σ) (l : List σ) (H : (σ → ℝ) → V) :
    pdList (i :: l) H = pdFun i (pdList l H) := rfl

/-- **The partial derivative of a convergent series** is the evaluation of its formal partial
derivative. -/
theorem pdFun_psEval {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) {p : σ → ℝ}
    (hp : ‖p‖ < r) (i : σ) : pdFun i (psEval c) p = psEval (MvPowerSeries.pderiv i c) p := by
  obtain ⟨L, hL, hLi⟩ := hc.hasFDerivAt hp
  rw [pdFun, hL.fderiv, hLi]

/-- **Iterated partial derivatives of a convergent series** are evaluations of its iterated formal
partial derivatives. -/
theorem pdList_psEval {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r) {p : σ → ℝ}
    (hp : ‖p‖ < r) (l : List σ) : pdList l (psEval c) p = psEval (psPdList l c) p := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih =>
    have hev : pdList l (psEval c) =ᶠ[nhds p] psEval (psPdList l c) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)] with q hq
      exact ih (mem_ball_zero_iff.1 hq)
    rw [pdList_cons, pdFun, hev.fderiv_eq, ← pdFun, pdFun_psEval (hc.psPdList l) hp,
      psPdList_cons]

/-- The partial derivative of a function with values in `ι → ℝ` is taken componentwise. -/
theorem pdFun_pi {ι : Type*} [Fintype ι] {G : ι → (σ → ℝ) → ℝ} {p : σ → ℝ}
    (hG : ∀ j, DifferentiableAt ℝ (G j) p) (i : σ) :
    pdFun i (fun q j => G j q) p = fun j => pdFun i (G j) p := by
  have h : HasFDerivAt (fun q j => G j q) (ContinuousLinearMap.pi fun j => fderiv ℝ (G j) p) p :=
    hasFDerivAt_pi.2 fun j => (hG j).hasFDerivAt
  rw [pdFun, h.fderiv]
  rfl

/-- Iterated partial derivatives of finitely many convergent series at once. -/
theorem pdList_psEval_pi {ι : Type*} [Fintype ι] (c : ι → MvPowerSeries σ ℝ) {r : ℝ}
    (hc : ∀ j, PSConv (c j) r) {p : σ → ℝ} (hp : ‖p‖ < r) (l : List σ) :
    pdList l (fun q j => psEval (c j) q) p = fun j => psEval (psPdList l (c j)) p := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih =>
    have hev : pdList l (fun q j => psEval (c j) q) =ᶠ[nhds p]
        fun q j => psEval (psPdList l (c j)) q := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)] with q hq
      exact ih (mem_ball_zero_iff.1 hq)
    rw [pdList_cons, pdFun, hev.fderiv_eq, ← pdFun,
      pdFun_pi (fun j => ((hc j).psPdList l).differentiableAt hp)]
    funext j
    rw [pdFun_psEval ((hc j).psPdList l) hp, psPdList_cons]

omit [Fintype σ] in
/-- Iterated partial derivatives of functions agreeing on an open set agree there. -/
theorem pdList_congr {G₁ G₂ : (σ → ℝ) → V} {O : Set (σ → ℝ)} (hO : IsOpen O)
    (h : Set.EqOn G₁ G₂ O) (l : List σ) : Set.EqOn (pdList l G₁) (pdList l G₂) O := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro p hp
    have hev : pdList l G₁ =ᶠ[nhds p] pdList l G₂ :=
      Filter.eventuallyEq_of_mem (hO.mem_nhds hp) ih
    rw [pdList_cons, pdList_cons, pdFun, pdFun, hev.fderiv_eq]

omit [Fintype σ] in
/-- The iterated partial derivatives of the zero function vanish. -/
theorem pdList_zero (l : List σ) : pdList l (fun _ : σ → ℝ => (0 : V)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext p
    rw [pdList_cons, pdFun, ih]
    simp

/-! ## The constant term of an iterated derivative -/

omit [DecidableEq σ] in
/-- The exponent `∑ⱼ e_{lⱼ}` of a list of directions. -/
def listExponent (l : List σ) : σ →₀ ℕ := (l.map fun i => Finsupp.single i 1).sum

omit [Fintype σ] [DecidableEq σ] in
/-- The exponent of `i :: l` is `eᵢ` plus that of `l`. -/
theorem listExponent_cons (i : σ) (l : List σ) :
    listExponent (i :: l) = Finsupp.single i 1 + listExponent l := by
  simp [listExponent]

omit [Fintype σ] in
/-- The exponent of a list is the multiplicity function of the list, mathlib's
`Multiset.toFinsupp`. -/
theorem listExponent_eq_toFinsupp (L : List σ) :
    listExponent L = Multiset.toFinsupp (L : Multiset σ) := by
  induction L with
  | nil => simp [listExponent]
  | cons a L ih =>
    rw [listExponent_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

omit [Fintype σ] [DecidableEq σ] in
/-- Every exponent is the exponent of a list. -/
theorem exists_listExponent_eq (m : σ →₀ ℕ) : ∃ l : List σ, listExponent l = m := by
  classical
  exact ⟨(Finsupp.toMultiset m).toList, by
    rw [listExponent_eq_toFinsupp, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]⟩

omit [DecidableEq σ] in
/-- `∏ₖ (m + eᵢ)ₖ! = (mᵢ + 1) ∏ₖ mₖ!`. -/
theorem prod_factorial_add_single (m : σ →₀ ℕ) (i : σ) :
    (∏ k, ((m + Finsupp.single i 1 : σ →₀ ℕ) k).factorial : ℝ) =
      (m i + 1) * ∏ k, ((m k).factorial : ℝ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun k => ((m k).factorial : ℝ)) (Finset.mem_univ i),
    Finset.prod_congr rfl fun j hj => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  ring

omit [DecidableEq σ] in
/-- **The coefficients of an iterated derivative**:
`∏ₖ mₖ! · coeff m (psPdList l c) = ∏ₖ (m + α)ₖ! · coeff (m + α) c`, `α` the exponent of `l`. -/
theorem prod_factorial_mul_coeff_psPdList (l : List σ) (c : MvPowerSeries σ ℝ) (m : σ →₀ ℕ) :
    (∏ k, ((m k).factorial : ℝ)) * MvPowerSeries.coeff m (psPdList l c) =
      (∏ k, ((m + listExponent l) k).factorial : ℝ) *
        MvPowerSeries.coeff (m + listExponent l) c := by
  induction l generalizing m with
  | nil => simp [psPdList, listExponent]
  | cons i l ih =>
    rw [psPdList_cons, MvPowerSeries.coeff_pderiv, listExponent_cons, ← add_assoc, ← ih,
      prod_factorial_add_single]
    ring

omit [DecidableEq σ] in
/-- **The constant term of an iterated derivative**:
`coeff 0 (psPdList l c) = ∏ᵢ αᵢ! · c_α`, `α` the exponent of `l`. -/
theorem coeff_zero_psPdList (l : List σ) (c : MvPowerSeries σ ℝ) :
    MvPowerSeries.coeff 0 (psPdList l c) =
      (∏ i, ((listExponent l) i).factorial : ℝ) * MvPowerSeries.coeff (listExponent l) c := by
  simpa using prod_factorial_mul_coeff_psPdList l c 0

/-! ## The identity theorem -/

omit [DecidableEq σ] in
/-- **The identity theorem**: a convergent power series whose function vanishes near `0` is
zero. -/
theorem PSConv.eq_zero_of_eventually {c : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r)
    (hr : 0 < r) (h : ∀ᶠ p in nhds 0, psEval c p = 0) : c = 0 := by
  classical
  obtain ⟨t, htU, hto, h0t⟩ := mem_nhds_iff.1 h
  refine MvPowerSeries.ext fun m => ?_
  obtain ⟨l, rfl⟩ := exists_listExponent_eq m
  have h1 := pdList_psEval hc (p := 0) (by simpa using hr) l
  rw [psEval_zero_point, coeff_zero_psPdList,
    pdList_congr hto (G₂ := fun _ => (0 : ℝ)) (fun q hq => htU hq) l h0t, pdList_zero] at h1
  have hne : (∏ i, ((listExponent l) i).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [map_zero]
  exact (mul_eq_zero.1 h1.symm).resolve_left hne

omit [DecidableEq σ] in
/-- **The identity theorem** for two convergent power series agreeing near `0`. -/
theorem PSConv.eq_of_eventually {c d : MvPowerSeries σ ℝ} {r : ℝ} (hc : PSConv c r)
    (hd : PSConv d r) (hr : 0 < r) (h : ∀ᶠ p in nhds 0, psEval c p = psEval d p) : c = d := by
  refine sub_eq_zero.1 ((hc.sub hd).eq_zero_of_eventually hr ?_)
  filter_upwards [h, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with p hp hb
  rw [psEval_sub hc hd (mem_ball_zero_iff.1 hb), hp, sub_self]

end ClassicalAnalysis
