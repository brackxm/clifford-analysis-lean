/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.FantappieKernel

/-!
# The three domains of holomorphy of [BDS84, §8]

[BDS84, §8, pp. 67–68]: the polydisc `Λ(R) = {|ζⱼ| < Rⱼ}` (`openPolydisc 0 R`), the domain
`Λ̃(R) = {∑ⱼ Rⱼ |ζⱼ| < 1}` (`reinhardtSimplex`) and the ball `B*(0, R) = {∑ⱼ |ζⱼ|² < R²}`
(`hermitianBall`) of `ℂⁿ`, and, for the kernel `∑ₖ (⟨u, ζ⟩ − u₀ ζ)ᵏ` of
`Calculus/FantappieKernel.lean`, on the `ε`-neighbourhoods of their closures:

* `kernelBounds_polydisc`, `kernelBounds_simplex`, `kernelBounds_hermitian` — for `u` in
  `{|u₀| |R| + ∑ⱼ Rⱼ |uⱼ| < 1}`, `{|u₀| + |uⱼ| < Rⱼ}`, `{|u₀| + |u| < 1/R}` respectively, the kernel
  radius stays below some `q < 1` on a neighbourhood of the closure, and the coefficients of the
  kernel's terms in `u` have majorants `M_k` with `∑ₖ M_k(U) < ∞` for some `U > |u|`;
* `isAnalyticFunctional_polydisc_ofMoments`, `isAnalyticFunctional_simplex_ofMoments`,
  `isAnalyticFunctional_hermitian_ofMoments` — moments `c_α` with the bounds that the converse of
  [BDS84, Theorem 5] and [BDS84, Theorem 6] supply are the moments of an analytic functional on
  the closure, by the multinomial asymptotics of `Calculus/AnalyticFunctional.lean`;
* `exists_bound_germCoeff_simplex`, `exists_bound_germCoeff_hermitian` — Cauchy's estimates for
  functions holomorphic in `Λ̃(R)` and `B*(0, R)`, on the polydiscs with radii proportional to
  `wⱼ(α)` and `√wⱼ(α)`;
* `hasSum_germCoeff_simplex`, `hasSum_germCoeff_hermitian` — their Taylor series at the real
  points of the domains.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Finset MvPolynomial Filter Topology Metric Set
open scoped Nat

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ### The domains -/

/-- **The domain `Λ̃(R) = {∑ⱼ Rⱼ |ζⱼ| < 1}`** [BDS84, §8, p. 67]. -/
def reinhardtSimplex (R : Fin n → ℝ) : Set (Fin n → ℂ) := {ζ | ∑ j, R j * ‖ζ j‖ < 1}

/-- **The ball `B*(0, R) = {∑ⱼ |ζⱼ|² < R²}`** [BDS84, §8, p. 68]. -/
def hermitianBall (R : ℝ) : Set (Fin n → ℂ) := {ζ | ∑ j, ‖ζ j‖ ^ 2 < R ^ 2}

theorem isOpen_reinhardtSimplex (R : Fin n → ℝ) : IsOpen (reinhardtSimplex R) :=
  isOpen_lt (by fun_prop) continuous_const

theorem isOpen_hermitianBall (R : ℝ) : IsOpen (hermitianBall (n := n) R) :=
  isOpen_lt (by fun_prop) continuous_const

/-- A continuous function of `t` below `c` at `0` stays below `c` for some `t > 0`. -/
theorem exists_pos_lt_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) {c : ℝ}
    (h : f 0 < c) : ∃ t > 0, f t < c := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < c :=
    (hf.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  exact ⟨t, ht2, ht1⟩

/-- Finitely many continuous functions of `t` below `c` at `0` stay below `c` for some `t > 0`. -/
theorem exists_pos_forall_lt_of_continuousAt {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContinuousAt (f i) 0) {c : ℝ} (h : ∀ i, f i 0 < c) : ∃ t > 0, ∀ i, f i t < c := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, f i t < c :=
    (Filter.eventually_all.2 fun i => (hf i).eventually_lt continuousAt_const (h i)).filter_mono
      nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  exact ⟨t, ht2, ht1⟩

/-- A common bound below `c` of finitely many reals below `c`. -/
theorem exists_forall_le_lt {ι : Type*} [Fintype ι] {x : ι → ℝ} {c : ℝ} (h : ∀ i, x i < c) :
    ∃ q < c, ∀ i, x i ≤ q := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨c - 1, by linarith, fun i => isEmptyElim i⟩
  · exact ⟨Finset.univ.sup' Finset.univ_nonempty x,
      (Finset.sup'_lt_iff _).2 fun i _ => h i, fun i => Finset.le_sup' x (Finset.mem_univ i)⟩

/-- `(∑ⱼ xⱼ²)^{1/2}` for real `x`. -/
def rNormTwo (x : Fin n → ℝ) : ℝ := √(∑ j, x j ^ 2)

/-- **Minkowski**: `0 ≤ xⱼ ≤ aⱼ + bⱼ` gives `|x| ≤ |a| + |b|`. -/
theorem rNormTwo_le_add {a b x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (h : ∀ j, x j ≤ a j + b j) :
    rNormTwo x ≤ rNormTwo a + rNormTwo b := by
  have hn : ∀ y : Fin n → ℝ, rNormTwo y = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ :=
    fun y => by rw [EuclideanSpace.norm_eq, rNormTwo]; simp [Real.norm_eq_abs, sq_abs]
  calc rNormTwo x ≤ rNormTwo (a + b) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (hx j) (h j) 2)
    _ = ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)) + WithLp.toLp 2 b‖ := by
        rw [hn, WithLp.toLp_add]
    _ ≤ rNormTwo a + rNormTwo b := by rw [hn a, hn b]; exact norm_add_le _ _

theorem rNormTwo_const (t : ℝ) (ht : 0 ≤ t) : rNormTwo (fun _ : Fin n => t) = t * √n := by
  rw [rNormTwo, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ht, mul_comm]

theorem cNormTwo_eq_rNormTwo (ζ : Fin n → ℂ) : cNormTwo ζ = rNormTwo fun j => ‖ζ j‖ := rfl

theorem cNormTwo_le_sum (ζ : Fin n → ℂ) : cNormTwo ζ ≤ ∑ j, ‖ζ j‖ := by
  have h0 : 0 ≤ ∑ j, ‖ζ j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  rw [cNormTwo, ← Real.sqrt_sq h0]
  refine Real.sqrt_le_sqrt ?_
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => ‖ζ i‖ * ‖ζ j‖) (fun j _ => by positivity)
    (Finset.mem_univ i)

/-- On the `t`-neighbourhood of `S`: a point within `t` of a point of `S`, coordinatewise. -/
theorem exists_near_of_mem_thickening {S : Set (Fin n → ℂ)} {t : ℝ} {ζ : Fin n → ℂ}
    (hζ : ζ ∈ thickening t S) : ∃ w ∈ S, ∀ j, ‖ζ j‖ ≤ ‖w j‖ + t := by
  obtain ⟨w, hw, hd⟩ := mem_thickening_iff.1 hζ
  refine ⟨w, hw, fun j => ?_⟩
  have h1 : dist (ζ j) (w j) ≤ dist ζ w := dist_le_pi_dist ζ w j
  rw [dist_eq_norm] at h1
  have h2 := norm_sub_norm_le (ζ j) (w j)
  linarith

/-- A point all of whose shrinkings `s • w`, `0 ≤ s < 1`, lie in `U` lies in its closure. -/
theorem mem_closure_of_forall_smul_mem {U : Set (Fin n → ℂ)} {w : Fin n → ℂ}
    (h : ∀ s : ℝ, 0 ≤ s → s < 1 → (s : ℂ) • w ∈ U) : w ∈ closure U := by
  have ht : Tendsto (fun s : ℝ => (s : ℂ) • w) (𝓝[<] 1) (𝓝 w) := by
    have : Tendsto (fun s : ℝ => (s : ℂ) • w) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) • w)) :=
      ((continuous_ofReal.tendsto 1).smul tendsto_const_nhds)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  exact h s hs.1.le hs.2

/-- A point `ζ` with `ζ/s ∈ closure U`, `s ≥ 1`, and `(1 − 1/s)|ζⱼ| < ε` lies in the
`ε`-neighbourhood of `closure U`. -/
theorem mem_thickening_of_smul {U : Set (Fin n → ℂ)} {ζ : Fin n → ℂ} {s ε : ℝ} (hs : 1 ≤ s)
    (hε : 0 < ε) (hmem : ((s⁻¹ : ℝ) : ℂ) • ζ ∈ closure U) (hd : ∀ j, (1 - s⁻¹) * ‖ζ j‖ < ε) :
    ζ ∈ thickening ε (closure U) := by
  refine mem_thickening_iff.2 ⟨_, hmem, (dist_pi_lt_iff hε).2 fun j => ?_⟩
  have hs0 : 0 ≤ s⁻¹ := inv_nonneg.2 (zero_le_one.trans hs)
  have hs1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have he : ζ j - ((s⁻¹ : ℝ) : ℂ) * ζ j = ((1 - s⁻¹ : ℝ) : ℂ) * ζ j := by push_cast; ring
  rw [dist_eq_norm, Pi.smul_apply, smul_eq_mul, he, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact hd j

/-! ### The kernel near the closures -/

theorem closure_openPolydisc_subset (R : Fin n → ℝ) :
    closure (openPolydisc (0 : Fin n → ℂ) R) ⊆ closedPolydisc 0 R :=
  closure_minimal (fun _ hζ j _ => ball_subset_closedBall (hζ j (mem_univ j)))
    (isClosed_set_pi fun _ _ => isClosed_closedBall)

theorem closure_reinhardtSimplex_subset (R : Fin n → ℝ) :
    closure (reinhardtSimplex R) ⊆ {ζ | ∑ j, R j * ‖ζ j‖ ≤ 1} :=
  closure_minimal (fun ζ (hζ : ∑ j, R j * ‖ζ j‖ < 1) => (le_of_lt hζ : ∑ j, R j * ‖ζ j‖ ≤ 1))
    (isClosed_le (by fun_prop) continuous_const)

theorem closure_hermitianBall_subset (R : ℝ) :
    closure (hermitianBall (n := n) R) ⊆ {ζ | ∑ j, ‖ζ j‖ ^ 2 ≤ R ^ 2} :=
  closure_minimal (fun ζ (hζ : ∑ j, ‖ζ j‖ ^ 2 < R ^ 2) => (le_of_lt hζ : ∑ j, ‖ζ j‖ ^ 2 ≤ R ^ 2))
    (isClosed_le (by fun_prop) continuous_const)

theorem rNormTwo_nonneg (x : Fin n → ℝ) : 0 ≤ rNormTwo x := Real.sqrt_nonneg _

/-- **The bounds of the kernel at `u` near `S`** that [BDS84, Theorem 5] needs: on some
`ε`-neighbourhood of `S` the kernel radius stays below some `q < 1`, and the coefficients in `u`
of `Sₖ(·, ζ)` and `ζⱼ Vₖ(·, ζ)` have majorants `M_k` with `∑ₖ M_k(U) < ∞` for some `U > |u|`. -/
def KernelBoundsAt (S : Set (Fin n → ℂ)) (u : Fin (n + 1) → ℝ) : Prop :=
  ∃ ε > 0, (∃ q < 1, ∀ ζ ∈ thickening ε S, kernelRadius u ζ ≤ q) ∧
    ∃ U : Fin (n + 1) → ℝ, (∀ i, |u i| < U i) ∧ ∃ M : ℕ → MvPolynomial (Fin (n + 1)) ℝ,
      (∀ k, ∀ ζ ∈ thickening ε S, PolyMajorizes (kernelMapAt ζ (kernelScalar n k)) (M k) ∧
        ∀ j, PolyMajorizes (C (ζ j) * kernelMapAt ζ (kernelVector n k)) (M k)) ∧
      Summable fun k => eval U (M k)

/-- The linear majorant `W X₀ + ∑ⱼ wⱼ Xⱼ`. -/
def kernelLinearMajorant (W : ℝ) (w : Fin n → ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  C W * X 0 + ∑ j : Fin n, C (w j) * X j.succ

theorem eval_kernelLinearMajorant (W : ℝ) (w : Fin n → ℝ) (U : Fin (n + 1) → ℝ) :
    eval U (kernelLinearMajorant W w) = W * U 0 + ∑ j, w j * U j.succ := by
  simp [kernelLinearMajorant]

theorem kernelRadius_le (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) {W : ℝ} {w : Fin n → ℝ}
    (hW : cNormTwo ζ ≤ W) (hw : ∀ j, ‖ζ j‖ ≤ w j) :
    kernelRadius u ζ ≤ |u 0| * W + ∑ j, |u j.succ| * w j := by
  unfold kernelRadius
  have h1 : ∑ j, |u j.succ| * ‖ζ j‖ ≤ ∑ j, |u j.succ| * w j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
  have h2 : |u 0| * cNormTwo ζ ≤ |u 0| * W := mul_le_mul_of_nonneg_left hW (abs_nonneg _)
  linarith

/-- **The polydisc**: for `|u₀| |R| + ∑ⱼ Rⱼ |uⱼ| < 1` the kernel is bounded near `Λ̄(R)`. -/
theorem kernelBoundsAt_polydisc {R : Fin n → ℝ} (hR : ∀ j, 0 ≤ R j) {u : Fin (n + 1) → ℝ}
    (hu : |u 0| * rNormTwo R + ∑ j, R j * |u j.succ| < 1) :
    KernelBoundsAt (closure (openPolydisc 0 R)) u := by
  set f : ℝ → ℝ := fun t =>
    (rNormTwo R + t * √n) * (|u 0| + t) + ∑ j, (R j + t) * (|u j.succ| + t) with hfdef
  have hf : ContinuousAt f 0 := by fun_prop
  have hf0 : f 0 < 1 := by simpa [f, mul_comm] using hu
  obtain ⟨t, ht, hft⟩ := exists_pos_lt_of_continuousAt hf hf0
  set W := rNormTwo R + t * √n with hWdef
  set w : Fin n → ℝ := fun j => R j + t with hwdef
  set U : Fin (n + 1) → ℝ := fun i => |u i| + t with hUdef
  have hW0 : 0 ≤ W := add_nonneg (rNormTwo_nonneg R) (by positivity)
  have hft0 : 0 ≤ f t := add_nonneg (mul_nonneg hW0 (by positivity))
    (Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hR j]) (by positivity))
  have hζ : ∀ ζ ∈ thickening t (closure (openPolydisc 0 R)),
      cNormTwo ζ ≤ W ∧ ∀ j, ‖ζ j‖ ≤ w j := by
    intro ζ hζ
    obtain ⟨v, hv, hvζ⟩ := exists_near_of_mem_thickening hζ
    have hvR : ∀ j, ‖v j‖ ≤ R j := fun j => by
      have := closure_openPolydisc_subset R hv j (mem_univ j)
      simpa using this
    have hw : ∀ j, ‖ζ j‖ ≤ w j := fun j => by
      have h1 := hvζ j; have h2 := hvR j; simp only [hwdef]; linarith
    refine ⟨?_, hw⟩
    rw [cNormTwo_eq_rNormTwo]
    calc rNormTwo (fun j => ‖ζ j‖) ≤ rNormTwo R + rNormTwo (fun _ => t) :=
          rNormTwo_le_add (fun j => norm_nonneg _) hw
      _ = W := by rw [rNormTwo_const t ht.le]
  have hfU : eval U (kernelLinearMajorant W w) = f t := by
    rw [eval_kernelLinearMajorant]
  refine ⟨t, ht, ⟨f t, hft, fun ζ hz => ?_⟩, U, fun i => by simp [hUdef, ht],
    fun k => kernelLinearMajorant W w ^ k, fun k ζ hz => ?_, ?_⟩
  · obtain ⟨hW, hw⟩ := hζ ζ hz
    refine (kernelRadius_le u ζ hW hw).trans ?_
    simp only [hfdef, hwdef]
    refine add_le_add (by nlinarith [abs_nonneg (u 0)]) (Finset.sum_le_sum fun j _ => ?_)
    nlinarith [hR j, abs_nonneg (u j.succ)]
  · obtain ⟨hW, hw⟩ := hζ ζ hz
    exact ⟨(polyMajorizes_kernel hW hw k).1, fun j => polyMajorizes_kernelVector_mul hW hw k j⟩
  · simp only [map_pow, hfU]
    exact summable_geometric_of_lt_one hft0 hft

/-- **Grouping a nonnegative multi-index series by degree.** -/
theorem summable_sum_piAntidiag {m : ℕ} {g : (Fin m → ℕ) → ℝ} (hg : ∀ κ, 0 ≤ g κ)
    (hs : Summable g) : Summable fun k => ∑ κ ∈ piAntidiag univ k, g κ := by
  refine summable_of_sum_range_le (c := ∑' κ, g κ) (fun k => Finset.sum_nonneg fun κ _ => hg κ)
    fun N => ?_
  rw [← Finset.sum_biUnion]
  · exact hs.sum_le_tsum _ fun κ _ => hg κ
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro κ ha hb
    rw [mem_piAntidiag] at ha hb
    exact hab (ha.1.symm.trans hb.1)

/-- `∏ⱼ (X₀ + Xⱼ)^{κⱼ}` has nonnegative coefficients. -/
theorem polyMajorizes_prod_X_add_X (κ : Fin n → ℕ) :
    PolyMajorizes (∏ j, (X 0 + X j.succ : MvPolynomial (Fin (n + 1)) ℝ) ^ κ j)
      (∏ j, (X 0 + X j.succ : MvPolynomial (Fin (n + 1)) ℝ) ^ κ j) :=
  PolyMajorizes.prod _ fun _ _ => ((PolyMajorizes.var _).add (PolyMajorizes.var _)).pow _

/-- **The simplex**: for `|u₀| + |uⱼ| < Rⱼ` the kernel is bounded near the closure of
`Λ̃(R) = {∑ⱼ Rⱼ |ζⱼ| < 1}`. -/
theorem kernelBoundsAt_simplex {R : Fin n → ℝ} (hR : ∀ j, 0 < R j) {u : Fin (n + 1) → ℝ}
    (hu : ∀ j, |u 0| + |u j.succ| < R j) :
    KernelBoundsAt (closure (reinhardtSimplex R)) u := by
  set g : Fin n → ℝ → ℝ := fun j t =>
    (1 + t * ∑ i, R i) * ((|u 0| + t) + (|u j.succ| + t)) / R j with hgdef
  have hg : ∀ j, ContinuousAt (g j) 0 := fun j => by fun_prop
  have hg0 : ∀ j, g j 0 < 1 := fun j => by
    simp only [hgdef]; rw [div_lt_one (hR j)]; simpa using hu j
  obtain ⟨t, ht, hgt⟩ := exists_pos_forall_lt_of_continuousAt hg hg0
  obtain ⟨q, hq, hgq⟩ := exists_forall_le_lt hgt
  set s := 1 + t * ∑ i, R i with hsdef
  have hs : 0 < s := by
    have : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ => (hR i).le
    positivity
  set U : Fin (n + 1) → ℝ := fun i => |u i| + t with hUdef
  have hgU : ∀ j, g j t = s * (U 0 + U j.succ) / R j := fun j => rfl
  set M : ℕ → MvPolynomial (Fin (n + 1)) ℝ := fun k =>
    ∑ κ ∈ piAntidiag univ k, C (s ^ k * ∏ j, (R j)⁻¹ ^ κ j) *
      ∏ j, (X 0 + X j.succ : MvPolynomial (Fin (n + 1)) ℝ) ^ κ j with hMdef
  have hζ : ∀ ζ ∈ thickening t (closure (reinhardtSimplex R)), ∑ j, R j * ‖ζ j‖ ≤ s := by
    intro ζ hζ
    obtain ⟨v, hv, hvζ⟩ := exists_near_of_mem_thickening hζ
    have hv1 : ∑ j, R j * ‖v j‖ ≤ 1 := closure_reinhardtSimplex_subset R hv
    calc ∑ j, R j * ‖ζ j‖ ≤ ∑ j, R j * (‖v j‖ + t) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvζ j) (hR j).le
      _ = ∑ j, R j * ‖v j‖ + t * ∑ i, R i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ s := by rw [hsdef]; linarith
  have hq0 : 0 ≤ max q 0 := le_max_right _ _
  refine ⟨t, ht, ⟨max q 0, max_lt hq one_pos, fun ζ hz => ?_⟩, U, fun i => by simp [hUdef, ht],
    M, fun k ζ hz => ?_, ?_⟩
  · -- the kernel radius
    have h1 : kernelRadius u ζ ≤ ∑ j, ‖ζ j‖ * (|u j.succ| + |u 0|) := by
      unfold kernelRadius
      have := mul_le_mul_of_nonneg_left (cNormTwo_le_sum ζ) (abs_nonneg (u 0))
      rw [Finset.mul_sum] at this
      calc ∑ j, |u j.succ| * ‖ζ j‖ + |u 0| * cNormTwo ζ
          ≤ ∑ j, |u j.succ| * ‖ζ j‖ + ∑ j, |u 0| * ‖ζ j‖ := by linarith
        _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∀ j, ‖ζ j‖ * (|u j.succ| + |u 0|) ≤ max q 0 / s * (R j * ‖ζ j‖) := fun j => by
      have hj := (hgq j).trans (le_max_left q 0)
      rw [hgU, div_le_iff₀ (hR j)] at hj
      have hU : |u j.succ| + |u 0| ≤ U 0 + U j.succ := by simp only [hUdef]; linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      calc ‖ζ j‖ * (|u j.succ| + |u 0|) * s ≤ ‖ζ j‖ * (s * (U 0 + U j.succ)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
        _ ≤ ‖ζ j‖ * (max q 0 * R j) := mul_le_mul_of_nonneg_left hj (norm_nonneg _)
        _ = max q 0 * (R j * ‖ζ j‖) := by ring
    calc kernelRadius u ζ ≤ ∑ j, max q 0 / s * (R j * ‖ζ j‖) :=
          h1.trans (Finset.sum_le_sum fun j _ => h2 j)
      _ = max q 0 / s * ∑ j, R j * ‖ζ j‖ := by rw [Finset.mul_sum]
      _ ≤ max q 0 / s * s := mul_le_mul_of_nonneg_left (hζ ζ hz) (by positivity)
      _ = max q 0 := by field_simp
  · -- the majorants
    have hW : cNormTwo ζ ≤ ∑ j, ‖ζ j‖ := cNormTwo_le_sum ζ
    have hw : ∀ j, ‖ζ j‖ ≤ ‖ζ j‖ := fun j => le_rfl
    have hL : PolyMajorizes ((C (∑ j, ‖ζ j‖) * X 0 + ∑ j : Fin n, C ‖ζ j‖ * X j.succ :
        MvPolynomial (Fin (n + 1)) ℝ) ^ k) (M k) := by
      have hsum : (C (∑ j, ‖ζ j‖) * X 0 + ∑ j : Fin n, C ‖ζ j‖ * X j.succ :
          MvPolynomial (Fin (n + 1)) ℝ) = ∑ j : Fin n, C ‖ζ j‖ * (X 0 + X j.succ) := by
        simp only [map_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
      rw [hsum, Finset.sum_pow_eq_sum_piAntidiag]
      refine PolyMajorizes.sum _ fun κ hκ => ?_
      have hk : ∑ j, κ j = k := (mem_piAntidiag.1 hκ).1
      have heq : (Nat.multinomial univ κ : MvPolynomial (Fin (n + 1)) ℝ) *
          ∏ j, (C ‖ζ j‖ * (X 0 + X j.succ)) ^ κ j =
          C ((Nat.multinomial univ κ : ℝ) * ∏ j, ‖ζ j‖ ^ κ j) *
            ∏ j, (X 0 + X j.succ : MvPolynomial (Fin (n + 1)) ℝ) ^ κ j := by
        simp only [mul_pow, Finset.prod_mul_distrib, C_mul, map_prod, map_pow, map_natCast]
        ring
      rw [heq]
      refine (PolyMajorizes.const ?_).mul (polyMajorizes_prod_X_add_X κ)
      have hm := multinomial_mul_prod_pow_le (w := fun j => R j * ‖ζ j‖)
        (fun j => mul_nonneg (hR j).le (norm_nonneg _)) κ
      rw [hk] at hm
      have hP : 0 < ∏ j, R j ^ κ j := Finset.prod_pos fun j _ => pow_pos (hR j) _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpow : (∑ j, R j * ‖ζ j‖) ^ k ≤ s ^ k :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => mul_nonneg (hR j).le (norm_nonneg _))
          (hζ ζ hz) k
      have hsplit : ∏ j, (R j * ‖ζ j‖) ^ κ j = (∏ j, R j ^ κ j) * ∏ j, ‖ζ j‖ ^ κ j := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => mul_pow _ _ _
      rw [hsplit] at hm
      have hinv : ∏ j, (R j)⁻¹ ^ κ j = (∏ j, R j ^ κ j)⁻¹ := by
        rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun j _ => inv_pow _ _
      rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hP]
      nlinarith
    exact ⟨(polyMajorizes_kernel hW hw k).1.trans hL,
      fun j => (polyMajorizes_kernelVector_mul hW hw k j).trans hL⟩
  · -- `∑ₖ M_k(U) < ∞`
    have hy : ∀ j, 0 ≤ s * (U 0 + U j.succ) / R j := fun j => by
      have : 0 ≤ U 0 + U j.succ := by simp only [hUdef]; positivity
      exact div_nonneg (mul_nonneg hs.le this) (hR j).le
    have hy1 : ∀ j, s * (U 0 + U j.succ) / R j < 1 := fun j => by rw [← hgU]; exact hgt j
    have heval : ∀ k, eval U (M k) = ∑ κ ∈ piAntidiag univ k,
        ∏ j, (s * (U 0 + U j.succ) / R j) ^ κ j := fun k => by
      simp only [hMdef, map_sum, map_mul, eval_C, map_prod, map_pow, map_add, eval_X]
      refine Finset.sum_congr rfl fun κ hκ => ?_
      have hk : ∑ j, κ j = k := (mem_piAntidiag.1 hκ).1
      rw [← hk, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow]
      ring
    simp_rw [heval]
    refine summable_sum_piAntidiag (fun κ => Finset.prod_nonneg fun j _ => pow_nonneg (hy j) _) ?_
    have hgeo : ∀ j, HasSum (fun k : ℕ => (s * (U 0 + U j.succ) / R j) ^ k)
        (1 - s * (U 0 + U j.succ) / R j)⁻¹ := fun j => hasSum_geometric_of_lt_one (hy j) (hy1 j)
    exact (hasSum_fun_prod hgeo fun j => (hgeo j).summable.congr fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hy j) _)]).2.summable

/-- `(m!/γ!) ∏ⱼ aⱼ^{γⱼ} ≤ (m!/γ!)^{1/2} |a|^m`, `m = |γ|`, for `aⱼ ≥ 0`. -/
theorem multinomial_mul_prod_le_sqrt {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) (γ : Fin n → ℕ) :
    (Nat.multinomial univ γ : ℝ) * ∏ j, a j ^ γ j ≤
      √(Nat.multinomial univ γ : ℝ) * rNormTwo a ^ (∑ j, γ j) := by
  have h := multinomial_mul_prod_pow_le (w := fun j => a j ^ 2) (fun j => sq_nonneg _) γ
  set c : ℝ := (Nat.multinomial univ γ : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hP : 0 ≤ ∏ j, a j ^ γ j := Finset.prod_nonneg fun j _ => pow_nonneg (ha j) _
  have hS : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [← pow_le_pow_iff_left₀ (mul_nonneg hc hP) (mul_nonneg (Real.sqrt_nonneg _)
    (pow_nonneg (rNormTwo_nonneg a) _)) two_ne_zero, mul_pow, mul_pow, Real.sq_sqrt hc,
    ← pow_mul, rNormTwo, mul_comm (∑ j, γ j) 2, pow_mul, Real.sq_sqrt hS]
  have hsq : (∏ j, a j ^ γ j) ^ 2 = ∏ j, (a j ^ 2) ^ γ j := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ => by ring
  rw [hsq, sq]
  calc c * c * ∏ j, (a j ^ 2) ^ γ j = c * (c * ∏ j, (a j ^ 2) ^ γ j) := by ring
    _ ≤ c * (∑ j, a j ^ 2) ^ (∑ j, γ j) := mul_le_mul_of_nonneg_left h hc

/-- **Cauchy–Schwarz over the multi-indices**: `∑_{|γ| = m} (m!/γ!)^{1/2} x^γ ≤ (m + 1)ⁿ |x|^m`
for `x ≥ 0`. -/
theorem sum_sqrt_multinomial_mul_le (m : ℕ) (x : Fin n → ℝ) :
    ∑ γ ∈ piAntidiag univ m, √(Nat.multinomial univ γ : ℝ) * ∏ j, x j ^ γ j ≤
      ((m : ℝ) + 1) ^ n * rNormTwo x ^ m := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (piAntidiag univ m) (fun _ => (1 : ℝ))
    (fun γ => √(Nat.multinomial univ γ : ℝ) * ∏ j, x j ^ γ j)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hS : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq : ∑ γ ∈ piAntidiag univ m, (√(Nat.multinomial univ γ : ℝ) * ∏ j, x j ^ γ j) ^ 2 =
      (∑ j, x j ^ 2) ^ m := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by ring
  have hroot : √((∑ j, x j ^ 2) ^ m) = rNormTwo x ^ m := by
    rw [show (∑ j, x j ^ 2) ^ m = (rNormTwo x ^ m) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, rNormTwo, Real.sq_sqrt hS],
      Real.sqrt_sq (pow_nonneg (rNormTwo_nonneg x) m)]
  rw [hsq, hroot] at hcs
  have hcard : ((piAntidiag (univ : Finset (Fin n)) m).card : ℝ) ≤ ((m : ℝ) + 1) ^ n := by
    have hsub : piAntidiag (univ : Finset (Fin n)) m ⊆ Fintype.piFinset fun _ => range (m + 1) := by
      intro γ hγ
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range, Nat.lt_succ_iff]
      rw [← (mem_piAntidiag.1 hγ).1]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (mem_univ j)
    have h1 := Finset.card_le_card hsub
    rw [Fintype.card_piFinset_const, card_range] at h1
    exact_mod_cast h1
  have hsqrt : √((piAntidiag (univ : Finset (Fin n)) m).card : ℝ) ≤
      ((piAntidiag (univ : Finset (Fin n)) m).card : ℝ) := by
    set c := (piAntidiag (univ : Finset (Fin n)) m).card
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ c := by exact_mod_cast h0
      calc √(c : ℝ) ≤ √((c : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = c := Real.sqrt_sq (by positivity)
  calc ∑ γ ∈ piAntidiag univ m, √(Nat.multinomial univ γ : ℝ) * ∏ j, x j ^ γ j
      ≤ √((piAntidiag (univ : Finset (Fin n)) m).card : ℝ) * rNormTwo x ^ m := hcs
    _ ≤ ((m : ℝ) + 1) ^ n * rNormTwo x ^ m :=
        mul_le_mul_of_nonneg_right (hsqrt.trans hcard) (pow_nonneg (rNormTwo_nonneg x) _)

/-- **The ball**: for `R (|u₀| + |u|) < 1` the kernel is bounded near `B̄*(0, R)`. -/
theorem kernelBoundsAt_hermitian {R : ℝ} (hR : 0 ≤ R) {u : Fin (n + 1) → ℝ}
    (hu : R * (|u 0| + rNormTwo fun j => u j.succ) < 1) :
    KernelBoundsAt (closure (hermitianBall (n := n) R)) u := by
  set f : ℝ → ℝ := fun t =>
    (R + t * √n) * ((|u 0| + t) + rNormTwo fun j => |u j.succ| + t) with hfdef
  have hcont : Continuous fun t : ℝ => rNormTwo fun j => |u j.succ| + t := by
    unfold rNormTwo; fun_prop
  have hf : ContinuousAt f 0 :=
    ((continuous_const.add (continuous_id.mul continuous_const)).mul
      ((continuous_const.add continuous_id).add hcont)).continuousAt
  have hf0 : f 0 < 1 := by
    simp only [hfdef, add_zero, zero_mul]
    have : rNormTwo (fun j => |u j.succ|) = rNormTwo fun j => u j.succ := by
      simp [rNormTwo, sq_abs]
    rw [this]; exact hu
  obtain ⟨t, ht, hft⟩ := exists_pos_lt_of_continuousAt hf hf0
  set R' := R + t * √n with hR'def
  have hR' : 0 ≤ R' := by positivity
  set U : Fin (n + 1) → ℝ := fun i => |u i| + t with hUdef
  set V := rNormTwo fun j => U j.succ with hVdef
  have hU0 : ∀ i, 0 ≤ U i := fun i => by simp only [hUdef]; positivity
  have hfU : f t = R' * (U 0 + V) := rfl
  have hft0 : 0 ≤ f t := by rw [hfU]; exact mul_nonneg hR' (add_nonneg (hU0 0) (rNormTwo_nonneg _))
  have hζ : ∀ ζ ∈ thickening t (closure (hermitianBall (n := n) R)), cNormTwo ζ ≤ R' := by
    intro ζ hζ
    obtain ⟨v, hv, hvζ⟩ := exists_near_of_mem_thickening hζ
    have hv1 : rNormTwo (fun j => ‖v j‖) ≤ R := by
      rw [rNormTwo, ← Real.sqrt_sq hR]
      exact Real.sqrt_le_sqrt (closure_hermitianBall_subset R hv)
    rw [cNormTwo_eq_rNormTwo]
    calc rNormTwo (fun j => ‖ζ j‖) ≤ rNormTwo (fun j => ‖v j‖) + rNormTwo (fun _ => t) :=
          rNormTwo_le_add (fun j => norm_nonneg _) hvζ
      _ ≤ R' := by rw [rNormTwo_const t ht.le]; linarith
  set M : ℕ → MvPolynomial (Fin (n + 1)) ℝ := fun k =>
    ∑ l ∈ range (k + 1), (C R' * X 0) ^ l *
      (∑ γ ∈ piAntidiag univ (k - l), C (√(Nat.multinomial univ γ : ℝ) * R' ^ (k - l)) *
        ∏ j : Fin n, (X j.succ : MvPolynomial (Fin (n + 1)) ℝ) ^ γ j) *
          C ((k.choose l : ℕ) : ℝ)
    with hMdef
  refine ⟨t, ht, ⟨f t, hft, fun ζ hz => ?_⟩, U, fun i => by simp [hUdef, ht], M,
    fun k ζ hz => ?_, ?_⟩
  · -- the kernel radius: Cauchy–Schwarz
    have hN := hζ ζ hz
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun j : Fin n => |u j.succ|)
      (fun j => ‖ζ j‖)
    have h1 : √(∑ j : Fin n, |u j.succ| ^ 2) ≤ V := by
      rw [hVdef, rNormTwo]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (abs_nonneg _) (by show |u j.succ| ≤ |u j.succ| + t; linarith) 2)
    have h2 : √(∑ j, ‖ζ j‖ ^ 2) = cNormTwo ζ := rfl
    rw [h2] at hcs
    unfold kernelRadius
    rw [hfU]
    have hu0 : |u 0| ≤ U 0 := by show |u 0| ≤ |u 0| + t; linarith
    calc ∑ j, |u j.succ| * ‖ζ j‖ + |u 0| * cNormTwo ζ ≤ V * cNormTwo ζ + U 0 * cNormTwo ζ :=
          add_le_add (hcs.trans (mul_le_mul_of_nonneg_right h1 (cNormTwo_nonneg ζ)))
            (mul_le_mul_of_nonneg_right hu0 (cNormTwo_nonneg ζ))
      _ = cNormTwo ζ * (U 0 + V) := by ring
      _ ≤ R' * (U 0 + V) := mul_le_mul_of_nonneg_right hN
          (add_nonneg (hU0 0) (rNormTwo_nonneg _))
  · -- the majorants
    have hN := hζ ζ hz
    have hw : ∀ j, ‖ζ j‖ ≤ ‖ζ j‖ := fun j => le_rfl
    have hL : PolyMajorizes ((C (cNormTwo ζ) * X 0 + ∑ j : Fin n, C ‖ζ j‖ * X j.succ :
        MvPolynomial (Fin (n + 1)) ℝ) ^ k) (M k) := by
      rw [add_pow]
      refine PolyMajorizes.sum _ fun l hl => ?_
      refine ((((PolyMajorizes.const ?_).mul (PolyMajorizes.var _)).pow l).mul ?_).mul ?_
      rotate_left 2
      · rw [← map_natCast (C : ℝ →+* MvPolynomial (Fin (n + 1)) ℝ)]
        exact PolyMajorizes.const (by simp)
      · rw [Real.norm_eq_abs, abs_of_nonneg (cNormTwo_nonneg ζ)]; exact hN
      · rw [Finset.sum_pow_eq_sum_piAntidiag]
        refine PolyMajorizes.sum _ fun γ hγ => ?_
        have hk : ∑ j, γ j = k - l := (mem_piAntidiag.1 hγ).1
        have heq : (Nat.multinomial univ γ : MvPolynomial (Fin (n + 1)) ℝ) *
            ∏ j, (C ‖ζ j‖ * X j.succ) ^ γ j =
            C ((Nat.multinomial univ γ : ℝ) * ∏ j, ‖ζ j‖ ^ γ j) *
              ∏ j : Fin n, (X j.succ : MvPolynomial (Fin (n + 1)) ℝ) ^ γ j := by
          simp only [mul_pow, Finset.prod_mul_distrib, C_mul, map_prod, map_pow, map_natCast]
          ring
        rw [heq]
        refine (PolyMajorizes.const ?_).mul
          (PolyMajorizes.prod _ fun _ _ => (PolyMajorizes.var _).pow _)
        have hm := multinomial_mul_prod_le_sqrt (a := fun j => ‖ζ j‖) (fun j => norm_nonneg _) γ
        rw [hk, ← cNormTwo_eq_rNormTwo] at hm
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun j _ => pow_nonneg (norm_nonneg _) _))]
        exact hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cNormTwo_nonneg ζ) hN _)
          (Real.sqrt_nonneg _))
    exact ⟨(polyMajorizes_kernel le_rfl hw k).1.trans hL,
      fun j => (polyMajorizes_kernelVector_mul le_rfl hw k j).trans hL⟩
  · -- `∑ₖ M_k(U) < ∞`
    have hb : ∀ k, eval U (M k) ≤ ((k : ℝ) + 1) ^ n * f t ^ k := fun k => by
      simp only [hMdef, map_sum, map_mul, map_pow, eval_C, eval_X, map_prod, map_natCast]
      calc ∑ l ∈ range (k + 1), (R' * U 0) ^ l *
            (∑ γ ∈ piAntidiag univ (k - l), √(Nat.multinomial univ γ : ℝ) * R' ^ (k - l) *
              ∏ j : Fin n, U j.succ ^ γ j) * (k.choose l : ℝ)
          ≤ ∑ l ∈ range (k + 1), (R' * U 0) ^ l *
            (R' ^ (k - l) * (((k : ℝ) + 1) ^ n * V ^ (k - l))) * (k.choose l : ℝ) := by
            refine Finset.sum_le_sum fun l hl => ?_
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
              (pow_nonneg (mul_nonneg hR' (hU0 0)) _)) (Nat.cast_nonneg _)
            have hs := sum_sqrt_multinomial_mul_le (k - l) (fun j : Fin n => U j.succ)
            have hkl : ((k - l : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by
              have : k - l ≤ k := Nat.sub_le k l
              have : ((k - l : ℕ) : ℝ) ≤ k := by exact_mod_cast this
              linarith
            calc ∑ γ ∈ piAntidiag univ (k - l), √(Nat.multinomial univ γ : ℝ) * R' ^ (k - l) *
                  ∏ j : Fin n, U j.succ ^ γ j
                = R' ^ (k - l) * ∑ γ ∈ piAntidiag univ (k - l),
                    √(Nat.multinomial univ γ : ℝ) * ∏ j : Fin n, U j.succ ^ γ j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ => by ring
              _ ≤ R' ^ (k - l) * ((((k - l : ℕ) : ℝ) + 1) ^ n * V ^ (k - l)) :=
                  mul_le_mul_of_nonneg_left hs (pow_nonneg hR' _)
              _ ≤ R' ^ (k - l) * (((k : ℝ) + 1) ^ n * V ^ (k - l)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (by positivity) hkl n)
                    (pow_nonneg (rNormTwo_nonneg _) _)) (pow_nonneg hR' _)
        _ = ((k : ℝ) + 1) ^ n * (R' * U 0 + R' * V) ^ k := by
            rw [add_pow (R' * U 0) (R' * V) k, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [mul_pow R' V]
            ring
        _ = ((k : ℝ) + 1) ^ n * f t ^ k := by rw [hfU]; ring
    have hM0 : ∀ k, 0 ≤ eval U (M k) := fun k => by
      simp only [hMdef, map_sum, map_mul, map_pow, eval_C, eval_X, map_prod, map_natCast]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg
        (pow_nonneg (mul_nonneg hR' (hU0 0)) _) (Finset.sum_nonneg fun γ _ => mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hR' _))
          (Finset.prod_nonneg fun j _ => pow_nonneg (hU0 _) _))) (Nat.cast_nonneg _)
    refine Summable.of_nonneg_of_le hM0 hb ?_
    have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one n
      (r := f t) (by rwa [Real.norm_eq_abs, abs_of_nonneg hft0]))
    rcases hft0.eq_or_lt with h0 | hpos
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      rw [Finset.mem_singleton] at hk
      rw [← h0, zero_pow hk, mul_zero]
    · refine (h.mul_left (f t)⁻¹).congr fun k => ?_
      push_cast
      rw [pow_succ]
      field_simp

/-! ### Functionals from moments on the three closures -/

/-- The factorial ratio `α!/|α|!`. -/
def multiFactorialRatio (α : Fin n →₀ ℕ) : ℝ := (∏ j, ((α j)! : ℝ)) / ((∑ j, α j)! : ℝ)

theorem multiFactorialRatio_nonneg (α : Fin n →₀ ℕ) : 0 ≤ multiFactorialRatio α := by
  unfold multiFactorialRatio; positivity

/-- `|α|!/α! · α!/|α|! = 1`. -/
theorem multinomial_mul_multiFactorialRatio (α : Fin n →₀ ℕ) :
    (Nat.multinomial univ (⇑α) : ℝ) * multiFactorialRatio α = 1 := by
  have h := Nat.multinomial_spec (s := univ) (f := ⇑α)
  have hpos : (0 : ℝ) < ((∑ j, α j)! : ℕ) := by exact_mod_cast Nat.factorial_pos _
  rw [multiFactorialRatio, mul_div_assoc', div_eq_one_iff_eq hpos.ne']
  exact_mod_cast (mul_comm _ _).trans h

section Moments

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [NormedSpace ℂ F] in
/-- **Moments with multinomial bounds**: if `|c_α| y(α)^α ≤ B α!/|α|!` and
`y(α)ⱼ ρ(α)ⱼ = λ⁻¹ wⱼ(α)`, `0 < λ < 1`, then `∑_α |c_α|/ρ(α)^α < ∞`. -/
theorem summable_moments {c : (Fin n →₀ ℕ) → F} {y ρ : (Fin n →₀ ℕ) → Fin n → ℝ} {B l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hy : ∀ α j, 0 < y α j) (hρ : ∀ α j, 0 < ρ α j)
    (hyρ : ∀ α j, y α j * ρ α j = l⁻¹ * multiWeight α j)
    (hc : ∀ α, ‖c α‖ * ∏ j, y α j ^ α j ≤ B * multiFactorialRatio α) :
    Summable fun α => ‖c α‖ / ∏ j, ρ α j ^ α j := by
  refine summable_of_le_multinomial (B := B) (l := l)
    (fun α => div_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ =>
      pow_nonneg (hρ α j).le _)) hl0.le hl1 fun α => ?_
  have hY : 0 < ∏ j, y α j ^ α j := Finset.prod_pos fun j _ => pow_pos (hy α j) _
  have hP : 0 < ∏ j, ρ α j ^ α j := Finset.prod_pos fun j _ => pow_pos (hρ α j) _
  have hW : 0 < ∏ j, multiWeight α j ^ α j :=
    Finset.prod_pos fun j _ => pow_pos (multiWeight_pos α j) _
  have h1 : (∏ j, y α j ^ α j) * ∏ j, ρ α j ^ α j =
      (∏ j, multiWeight α j ^ α j) * (l⁻¹) ^ (∑ j, α j) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← mul_pow, hyρ, ← mul_pow, mul_comm]
  have hinv : ∏ j, (multiWeight α j)⁻¹ ^ α j = (∏ j, multiWeight α j ^ α j)⁻¹ := by
    rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun j _ => inv_pow _ _
  rw [hinv]
  have hF := multiFactorialRatio_nonneg α
  calc ‖c α‖ / ∏ j, ρ α j ^ α j
      = ‖c α‖ * (∏ j, y α j ^ α j) / ((∏ j, y α j ^ α j) * ∏ j, ρ α j ^ α j) := by
        field_simp
    _ ≤ B * multiFactorialRatio α / ((∏ j, y α j ^ α j) * ∏ j, ρ α j ^ α j) :=
        div_le_div_of_nonneg_right (hc α) (mul_pos hY hP).le
    _ = B * ((∏ j, ((α j)! : ℝ)) / ((∑ j, α j)! : ℝ) * (∏ j, multiWeight α j ^ α j)⁻¹) *
          l ^ (∑ j, α j) := by
        rw [h1, multiFactorialRatio, inv_pow]
        field_simp

theorem isCompact_weightedSimplexSet (R : Fin n → ℝ) (hR : ∀ j, 0 < R j) (s : ℝ) :
    IsCompact {ζ : Fin n → ℂ | ∑ j, R j * ‖ζ j‖ ≤ s} := by
  refine (isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (s / R j)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun ζ hζ j _ => ?_
  rw [mem_closedBall_zero_iff, le_div_iff₀ (hR j), mul_comm]
  exact (Finset.single_le_sum (f := fun i => R i * ‖ζ i‖)
    (fun i _ => mul_nonneg (hR i).le (norm_nonneg _)) (mem_univ j)).trans hζ

theorem isCompact_ballSet (r : ℝ) : IsCompact {ζ : Fin n → ℂ | ∑ j, ‖ζ j‖ ^ 2 ≤ r ^ 2} := by
  refine (isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) |r|).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun ζ hζ j _ => ?_
  rw [mem_closedBall_zero_iff]
  have h := (Finset.single_le_sum (f := fun i => ‖ζ i‖ ^ 2) (fun i _ => sq_nonneg _)
    (mem_univ j)).trans hζ
  simpa using sq_le_sq.1 h

/-- `s₁ = (s₂ + 1)/(2 s₂)` and `λ = 1/(s₁ s₂)` for `s₂ > 1`: `0 < s₁ < 1`, `0 < λ < 1`. -/
theorem moments_scales {s₂ : ℝ} (hs₂ : 1 < s₂) :
    0 < (s₂ + 1) / (2 * s₂) ∧ (s₂ + 1) / (2 * s₂) < 1 ∧
      0 < ((s₂ + 1) / (2 * s₂) * s₂)⁻¹ ∧ ((s₂ + 1) / (2 * s₂) * s₂)⁻¹ < 1 := by
  have h0 : 0 < s₂ := by linarith
  have he : (s₂ + 1) / (2 * s₂) * s₂ = (s₂ + 1) / 2 := by field_simp
  refine ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_, ?_⟩
  · rw [he]; positivity
  · rw [he, inv_lt_one₀ (by positivity)]; linarith

variable [CompleteSpace F]

/-- **Functionals on the closed polydisc `Λ̄(R)` from moments**: if for every `s < 1`,
`|c_α| ∏ⱼ (s wⱼ(α)/Rⱼ)^{αⱼ} ≤ B α!/|α|!`, then `φ ↦ ∑_α c_α(φ) c_α` is an analytic functional on
`Λ̄(R)`. -/
theorem isAnalyticFunctional_polydisc_ofMoments {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    {c : (Fin n →₀ ℕ) → F}
    (hc : ∀ s, 0 < s → s < 1 → ∃ B, ∀ α,
      ‖c α‖ * ∏ j, (s * multiWeight α j / R j) ^ α j ≤ B * multiFactorialRatio α) :
    IsAnalyticFunctional (closure (openPolydisc 0 R)) (analyticFunctionalOfMoments c) := by
  refine isAnalyticFunctional_ofMoments fun ε hε => ?_
  have hS : 0 ≤ ∑ j, R j := Finset.sum_nonneg fun j _ => (hR j).le
  set η := ε / (2 * (∑ j, R j + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηR : ∀ j, η * R j < ε := fun j => by
    have hj : R j ≤ ∑ i, R i := Finset.single_le_sum (fun i _ => (hR i).le) (mem_univ j)
    rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  set s₂ := 1 + η with hs₂def
  have hs₂ : 1 < s₂ := by linarith
  obtain ⟨hs₁0, hs₁1, hl0, hl1⟩ := moments_scales hs₂
  obtain ⟨B, hB⟩ := hc _ hs₁0 hs₁1
  refine ⟨closedPolydisc 0 fun j => s₂ * R j, isCompact_univ_pi fun j => isCompact_closedBall _ _,
    fun ζ hζ => ?_, fun _ j => s₂ * R j, fun _ j => mul_pos (by linarith) (hR j),
    fun _ => subset_rfl, ?_⟩
  · have hζj : ∀ j, ‖ζ j‖ ≤ s₂ * R j := fun j => mem_closedBall_zero_iff.1 (hζ j (mem_univ j))
    refine mem_thickening_of_smul hs₂.le hε (mem_closure_of_forall_smul_mem
      fun s hs0 hs1 j _ => ?_) fun j => ?_
    · show ((s : ℂ) • (((s₂⁻¹ : ℝ) : ℂ) • ζ)) j ∈ ball (0 : ℂ) (R j)
      rw [mem_ball_zero_iff, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul,
        norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hs0, abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < s₂))]
      calc s * (s₂⁻¹ * ‖ζ j‖) ≤ s * (s₂⁻¹ * (s₂ * R j)) := by gcongr; exact hζj j
        _ = s * R j := by field_simp
        _ < R j := by nlinarith [hR j]
    · calc (1 - s₂⁻¹) * ‖ζ j‖ ≤ (1 - s₂⁻¹) * (s₂ * R j) :=
            mul_le_mul_of_nonneg_left (hζj j) (by
              have := inv_le_one_of_one_le₀ hs₂.le; linarith)
        _ = η * R j := by field_simp; ring
        _ < ε := hηR j
  · refine summable_moments hl0 hl1 (fun α j => div_pos (mul_pos hs₁0 (multiWeight_pos α j)) (hR j))
      (fun α j => mul_pos (by linarith) (hR j)) (fun α j => ?_) hB
    rw [inv_inv]
    field_simp [(hR j).ne']

/-- **Functionals on the closure of `Λ̃(R)` from moments**: if for every `s < 1`,
`|c_α| ∏ⱼ (s Rⱼ)^{αⱼ} ≤ B α!/|α|!`, then `φ ↦ ∑_α c_α(φ) c_α` is an analytic functional on the
closure of `Λ̃(R)`. -/
theorem isAnalyticFunctional_simplex_ofMoments {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    {c : (Fin n →₀ ℕ) → F}
    (hc : ∀ s, 0 < s → s < 1 → ∃ B, ∀ α,
      ‖c α‖ * ∏ j, (s * R j) ^ α j ≤ B * multiFactorialRatio α) :
    IsAnalyticFunctional (closure (reinhardtSimplex R)) (analyticFunctionalOfMoments c) := by
  refine isAnalyticFunctional_ofMoments fun ε hε => ?_
  have hS : 0 ≤ ∑ j, (R j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.2 (hR j)).le
  set η := ε / (2 * (∑ j, (R j)⁻¹ + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηR : ∀ j, η * (R j)⁻¹ < ε := fun j => by
    have hj : (R j)⁻¹ ≤ ∑ i, (R i)⁻¹ :=
      Finset.single_le_sum (fun i _ => (inv_pos.2 (hR i)).le) (mem_univ j)
    rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  set s₂ := 1 + η with hs₂def
  have hs₂ : 1 < s₂ := by linarith
  obtain ⟨hs₁0, hs₁1, hl0, hl1⟩ := moments_scales hs₂
  obtain ⟨B, hB⟩ := hc _ hs₁0 hs₁1
  refine ⟨{ζ | ∑ j, R j * ‖ζ j‖ ≤ s₂}, isCompact_weightedSimplexSet R hR s₂, fun ζ hζ => ?_,
    fun α j => s₂ * multiWeight α j / R j, fun α j => by
      have := multiWeight_pos α j; have := hR j; positivity, fun α ζ hζ => ?_, ?_⟩
  · have hζ' : ∑ j, R j * ‖ζ j‖ ≤ s₂ := hζ
    have hζj : ∀ j, ‖ζ j‖ ≤ s₂ / R j := fun j => by
      rw [le_div_iff₀ (hR j), mul_comm]
      exact (Finset.single_le_sum (f := fun i => R i * ‖ζ i‖)
        (fun i _ => mul_nonneg (hR i).le (norm_nonneg _)) (mem_univ j)).trans hζ'
    refine mem_thickening_of_smul hs₂.le hε (mem_closure_of_forall_smul_mem
      fun s hs0 hs1 => ?_) fun j => ?_
    · show ∑ j, R j * ‖(s : ℂ) • (((s₂⁻¹ : ℝ) : ℂ) • ζ) j‖ < 1
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs0, abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < s₂))]
      calc ∑ j, R j * (s * (s₂⁻¹ * ‖ζ j‖)) = s * s₂⁻¹ * ∑ j, R j * ‖ζ j‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ s * s₂⁻¹ * s₂ := mul_le_mul_of_nonneg_left hζ' (by positivity)
        _ = s := by field_simp
        _ < 1 := hs1
    · calc (1 - s₂⁻¹) * ‖ζ j‖ ≤ (1 - s₂⁻¹) * (s₂ / R j) :=
            mul_le_mul_of_nonneg_left (hζj j) (by
              have := inv_le_one_of_one_le₀ hs₂.le; linarith)
        _ = η * (R j)⁻¹ := by field_simp; ring
        _ < ε := hηR j
  · show ∑ j, R j * ‖ζ j‖ ≤ s₂
    calc ∑ j, R j * ‖ζ j‖ ≤ ∑ j, R j * (s₂ * multiWeight α j / R j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (mem_closedBall_zero_iff.1 (hζ j (mem_univ j))) (hR j).le
      _ = s₂ * ∑ j, multiWeight α j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
            field_simp [(hR j).ne']
      _ ≤ s₂ * 1 := mul_le_mul_of_nonneg_left (sum_multiWeight_le α) (by linarith)
      _ = s₂ := mul_one _
  · refine summable_moments hl0 hl1 (fun α j => by have := hR j; positivity)
      (fun α j => by have := multiWeight_pos α j; have := hR j; positivity)
      (fun α j => ?_) hB
    rw [inv_inv]
    field_simp [(hR j).ne']

/-- **Functionals on the closed ball `B̄*(0, R)` from moments**: if for every `s < 1`,
`|c_α| ∏ⱼ ((s/R) wⱼ(α)^{1/2})^{αⱼ} ≤ B α!/|α|!`, then `φ ↦ ∑_α c_α(φ) c_α` is an analytic
functional on `B̄*(0, R)`. -/
theorem isAnalyticFunctional_hermitian_ofMoments {R : ℝ} (hR : 0 < R)
    {c : (Fin n →₀ ℕ) → F}
    (hc : ∀ s, 0 < s → s < 1 → ∃ B, ∀ α,
      ‖c α‖ * ∏ j, (s / R * √(multiWeight α j)) ^ α j ≤ B * multiFactorialRatio α) :
    IsAnalyticFunctional (closure (hermitianBall (n := n) R)) (analyticFunctionalOfMoments c) := by
  refine isAnalyticFunctional_ofMoments fun ε hε => ?_
  set η := ε / (2 * (R + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηR : η * R < ε := by
    rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  set s₂ := 1 + η with hs₂def
  have hs₂ : 1 < s₂ := by linarith
  obtain ⟨hs₁0, hs₁1, hl0, hl1⟩ := moments_scales hs₂
  obtain ⟨B, hB⟩ := hc _ hs₁0 hs₁1
  refine ⟨{ζ | ∑ j, ‖ζ j‖ ^ 2 ≤ (s₂ * R) ^ 2}, isCompact_ballSet _, fun ζ hζ => ?_,
    fun α j => s₂ * R * √(multiWeight α j), fun α j => by
      have := multiWeight_pos α j; positivity, fun α ζ hζ => ?_, ?_⟩
  · have hζ' : ∑ j, ‖ζ j‖ ^ 2 ≤ (s₂ * R) ^ 2 := hζ
    have hζj : ∀ j, ‖ζ j‖ ≤ s₂ * R := fun j => by
      have h := (Finset.single_le_sum (f := fun i => ‖ζ i‖ ^ 2) (fun i _ => sq_nonneg _)
        (mem_univ j)).trans hζ'
      have := sq_le_sq.1 h
      rwa [abs_norm, abs_of_pos (by positivity)] at this
    refine mem_thickening_of_smul hs₂.le hε (mem_closure_of_forall_smul_mem
      fun s hs0 hs1 => ?_) fun j => ?_
    · show ∑ j, ‖(s : ℂ) • (((s₂⁻¹ : ℝ) : ℂ) • ζ) j‖ ^ 2 < R ^ 2
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs0, abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < s₂))]
      calc ∑ j, (s * (s₂⁻¹ * ‖ζ j‖)) ^ 2 = (s * s₂⁻¹) ^ 2 * ∑ j, ‖ζ j‖ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (s * s₂⁻¹) ^ 2 * (s₂ * R) ^ 2 := mul_le_mul_of_nonneg_left hζ' (by positivity)
        _ = s ^ 2 * R ^ 2 := by field_simp
        _ < R ^ 2 := by
          have h1 : s ^ 2 < 1 := by nlinarith
          nlinarith [sq_pos_of_pos hR]
    · calc (1 - s₂⁻¹) * ‖ζ j‖ ≤ (1 - s₂⁻¹) * (s₂ * R) :=
            mul_le_mul_of_nonneg_left (hζj j) (by
              have := inv_le_one_of_one_le₀ hs₂.le; linarith)
        _ = η * R := by field_simp; ring
        _ < ε := hηR
  · show ∑ j, ‖ζ j‖ ^ 2 ≤ (s₂ * R) ^ 2
    calc ∑ j, ‖ζ j‖ ^ 2 ≤ ∑ j, (s₂ * R * √(multiWeight α j)) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
            (mem_closedBall_zero_iff.1 (hζ j (mem_univ j))) 2
      _ = (s₂ * R) ^ 2 * ∑ j, multiWeight α j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
            rw [mul_pow, Real.sq_sqrt (multiWeight_pos α j).le]
      _ ≤ (s₂ * R) ^ 2 * 1 := mul_le_mul_of_nonneg_left (sum_multiWeight_le α) (sq_nonneg _)
      _ = (s₂ * R) ^ 2 := mul_one _
  · refine summable_moments hl0 hl1 (fun α j => by have := multiWeight_pos α j; positivity)
      (fun α j => by have := multiWeight_pos α j; positivity) (fun α j => ?_) hB
    have hw := (multiWeight_pos α j).le
    rw [inv_inv]
    calc (s₂ + 1) / (2 * s₂) / R * √(multiWeight α j) * (s₂ * R * √(multiWeight α j))
        = (s₂ + 1) / (2 * s₂) * s₂ * (R / R) * (√(multiWeight α j) * √(multiWeight α j)) := by
          ring
      _ = (s₂ + 1) / (2 * s₂) * s₂ * multiWeight α j := by
          rw [div_self hR.ne', Real.mul_self_sqrt hw, mul_one]

/-! ### Cauchy's estimates on `Λ̃(R)` and `B*(0, R)` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Cauchy's estimates on `Λ̃(R)`**: for `f` holomorphic in `Λ̃(R)` and `s < 1`,
`|c_α(f)| ∏ⱼ (s wⱼ(α)/Rⱼ)^{αⱼ} ≤ B`. -/
theorem exists_bound_germCoeff_simplex {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (reinhardtSimplex R)) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ B, ∀ α, ‖germCoeff f α‖ * ∏ j, (s * multiWeight α j / R j) ^ α j ≤ B := by
  have hKS : {ζ : Fin n → ℂ | ∑ j, R j * ‖ζ j‖ ≤ s} ⊆ reinhardtSimplex R :=
    fun ζ hζ => lt_of_le_of_lt hζ hs1
  obtain ⟨B, hB⟩ := (isCompact_weightedSimplexSet R hR s).exists_bound_of_continuousOn
    (hf.continuousOn.mono hKS)
  refine ⟨B, fun α => ?_⟩
  have hr : ∀ j, 0 < s * multiWeight α j / R j := fun j => by
    have := multiWeight_pos α j; have := hR j; positivity
  have hsub : closedPolydisc 0 (fun j => s * multiWeight α j / R j) ⊆
      {ζ : Fin n → ℂ | ∑ j, R j * ‖ζ j‖ ≤ s} := fun ζ hζ => by
    show ∑ j, R j * ‖ζ j‖ ≤ s
    calc ∑ j, R j * ‖ζ j‖ ≤ ∑ j, R j * (s * multiWeight α j / R j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (mem_closedBall_zero_iff.1 (hζ j (mem_univ j))) (hR j).le
      _ = s * ∑ j, multiWeight α j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp [(hR j).ne']
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left (sum_multiWeight_le α) hs0.le
      _ = s := mul_one _
  have h := norm_germCoeff_le hr (hf.mono (hsub.trans hKS)) (fun ζ hζ => hB ζ (hsub hζ)) α
  rwa [le_div_iff₀ (Finset.prod_pos fun j _ => pow_pos (hr j) _)] at h

/-- **Cauchy's estimates on `B*(0, R)`**: for `f` holomorphic in `B*(0, R)` and `s < 1`,
`|c_α(f)| ∏ⱼ (s R wⱼ(α)^{1/2})^{αⱼ} ≤ B`. -/
theorem exists_bound_germCoeff_hermitian {R : ℝ} (hR : 0 < R)
    {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (hermitianBall R)) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ B, ∀ α, ‖germCoeff f α‖ * ∏ j, (s * R * √(multiWeight α j)) ^ α j ≤ B := by
  have hKS : {ζ : Fin n → ℂ | ∑ j, ‖ζ j‖ ^ 2 ≤ (s * R) ^ 2} ⊆ hermitianBall R :=
    fun ζ hζ => lt_of_le_of_lt hζ (by
      have : s * R < R := by nlinarith
      exact pow_lt_pow_left₀ this (by positivity) two_ne_zero)
  obtain ⟨B, hB⟩ := (isCompact_ballSet (s * R)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hKS)
  refine ⟨B, fun α => ?_⟩
  have hr : ∀ j, 0 < s * R * √(multiWeight α j) := fun j => by
    have := multiWeight_pos α j; positivity
  have hsub : closedPolydisc 0 (fun j => s * R * √(multiWeight α j)) ⊆
      {ζ : Fin n → ℂ | ∑ j, ‖ζ j‖ ^ 2 ≤ (s * R) ^ 2} := fun ζ hζ => by
    show ∑ j, ‖ζ j‖ ^ 2 ≤ (s * R) ^ 2
    calc ∑ j, ‖ζ j‖ ^ 2 ≤ ∑ j, (s * R * √(multiWeight α j)) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
            (mem_closedBall_zero_iff.1 (hζ j (mem_univ j))) 2
      _ = (s * R) ^ 2 * ∑ j, multiWeight α j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
            rw [mul_pow, Real.sq_sqrt (multiWeight_pos α j).le]
      _ ≤ (s * R) ^ 2 * 1 := mul_le_mul_of_nonneg_left (sum_multiWeight_le α) (sq_nonneg _)
      _ = (s * R) ^ 2 := mul_one _
  have h := norm_germCoeff_le hr (hf.mono (hsub.trans hKS)) (fun ζ hζ => hB ζ (hsub hζ)) α
  rwa [le_div_iff₀ (Finset.prod_pos fun j _ => pow_pos (hr j) _)] at h

/-- **The Taylor series of a function holomorphic in `Λ̃(R)`** converges to it in `Λ̃(R)`. -/
theorem hasSum_germCoeff_simplex {R : Fin n → ℝ} (hR : ∀ j, 0 ≤ R j)
    {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (reinhardtSimplex R)) {z : Fin n → ℂ}
    (hz : z ∈ reinhardtSimplex R) : HasSum (fun α => cMonomial α z • germCoeff f α) (f z) := by
  have hg : ContinuousAt (fun t : ℝ => ∑ j, R j * (‖z j‖ + t)) 0 := by fun_prop
  have hz' : ∑ j, R j * ‖z j‖ < 1 := hz
  obtain ⟨t, ht, hgt⟩ := exists_pos_lt_of_continuousAt hg (by simpa using hz')
  have hr : ∀ j, 0 < ‖z j‖ + t := fun j => by positivity
  refine hasSum_germCoeff hr (hf.mono fun ζ hζ => ?_) fun j _ => ?_
  · show ∑ j, R j * ‖ζ j‖ < 1
    exact lt_of_le_of_lt (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.1 (hζ j (mem_univ j))) (hR j)) hgt
  · show z j ∈ ball (0 : ℂ) (‖z j‖ + t)
    rw [mem_ball_zero_iff]; linarith

/-- **The Taylor series of a function holomorphic in `B*(0, R)`** converges to it in `B*(0, R)`. -/
theorem hasSum_germCoeff_hermitian {R : ℝ}
    {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (hermitianBall R)) {z : Fin n → ℂ}
    (hz : z ∈ hermitianBall R) : HasSum (fun α => cMonomial α z • germCoeff f α) (f z) := by
  have hg : ContinuousAt (fun t : ℝ => ∑ j, (‖z j‖ + t) ^ 2) 0 := by fun_prop
  have hz' : ∑ j, ‖z j‖ ^ 2 < R ^ 2 := hz
  obtain ⟨t, ht, hgt⟩ := exists_pos_lt_of_continuousAt hg (by simpa using hz')
  have hr : ∀ j, 0 < ‖z j‖ + t := fun j => by positivity
  refine hasSum_germCoeff hr (hf.mono fun ζ hζ => ?_) fun j _ => ?_
  · show ∑ j, ‖ζ j‖ ^ 2 < R ^ 2
    exact lt_of_le_of_lt (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
      (mem_closedBall_zero_iff.1 (hζ j (mem_univ j))) 2) hgt
  · show z j ∈ ball (0 : ℂ) (‖z j‖ + t)
    rw [mem_ball_zero_iff]; linarith

end Moments

/-! ### Polynomials in `ζ` -/

theorem differentiable_aeval (q : MvPolynomial (Fin n) ℝ) :
    Differentiable ℂ fun ζ : Fin n → ℂ => aeval ζ q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [show (fun ζ : Fin n → ℂ => aeval ζ (p + q)) = fun ζ => aeval ζ p + aeval ζ q from
      funext fun ζ => map_add _ _ _]
    exact hp.add hq
  | mul_X p i hp =>
    rw [show (fun ζ : Fin n → ℂ => aeval ζ (p * X i)) = fun ζ => aeval ζ p * ζ i from
      funext fun ζ => by simp]
    exact hp.mul (differentiable_apply i)

/-- **`T` on a polynomial in `ζ`**: `T(ζ ↦ q(ζ)) = ∑_α q_α T(ζ^α)`, over any `A ⊇ supp q`. -/
theorem IsAnalyticFunctional.aeval_eq_sum {S : Set (Fin n → ℂ)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {T : ((Fin n → ℂ) → ℂ) → F}
    (hT : IsAnalyticFunctional S T) (q : MvPolynomial (Fin n) ℝ) {A : Finset (Fin n →₀ ℕ)}
    (hA : q.support ⊆ A) :
    T (fun ζ => aeval ζ q) = ∑ α ∈ A, ((q.coeff α : ℝ) : ℂ) • T (cMonomial α) := by
  have h : (fun ζ : Fin n → ℂ => aeval ζ q) =
      fun ζ => ∑ α ∈ A, ((q.coeff α : ℝ) : ℂ) * cMonomial α ζ := funext fun ζ => by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_subset hA (fun α _ hα => by
      rw [notMem_support_iff.1 hα]; simp) |>.symm.trans ?_ |>.symm
    rfl
  rw [h, hT.map_sum one_pos A (g := fun α ζ => ((q.coeff α : ℝ) : ℂ) * cMonomial α ζ) fun α _ =>
    ((differentiable_const _).mul (differentiable_cMonomial α)).differentiableOn]
  exact Finset.sum_congr rfl fun α _ =>
    hT.map_const_mul one_pos (differentiable_cMonomial α).differentiableOn _

end ClassicalAnalysis
