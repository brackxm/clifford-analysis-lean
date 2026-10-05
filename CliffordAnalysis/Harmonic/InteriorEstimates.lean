/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.DerivativeConvergence
import CliffordAnalysis.Analysis.TaylorPolynomial

/-!
# Interior estimates for the derivatives of harmonic functions

For `n ≥ 2`, a harmonic `u` bounded by `M` on `B̄(x, R)` satisfies
`|∂_{v₁} ⋯ ∂_{vₘ} u(x)| ≤ (n m / R)^m |v₁| ⋯ |vₘ| M` (`abs_iteratedDirDeriv_le`): the gradient
estimate (`Harmonic/Liouville.lean`) applied on nested balls of radius `R/m`, derivatives of harmonic
functions being harmonic.  Hence a harmonic function on `ℝⁿ` of growth `|u(y)| ≤ C (1 + |y|)^k` has
all derivatives of order `k + 1` equal to `0` (`iteratedDirDeriv_eq_zero_of_growth`), the estimate on
`B(x, R)` being `O(1/R)`; restricted to the lines `t ↦ t x` (`iteratedDeriv_comp_smul`,
`iteratedDirDeriv_replicate`) it is then its Taylor polynomial of degree `k` at `0`
(`eq_sum_iteratedFDeriv_of_growth`) — Liouville's theorem for polynomial growth
[DSS92, II.1.6.3, Theorem 2 (i)].  Growth `o(|y|^{k+1})` suffices: with `|u| ≤ ε|y|^{k+1} + C` the
estimate is `O(ε) + O(1/R^{k+1})` (`iteratedDirDeriv_eq_zero_of_isLittleO`,
`eq_sum_iteratedFDeriv_of_isLittleO`), also coordinatewise and for monogenic functions
(`eq_sum_iteratedFDeriv_of_smoothDirac_eq_zero_of_isLittleO`).  The Taylor polynomial is a
polynomial in the coordinates of total degree at most `k` (`exists_mvPolynomial_eq_diagonal`), so
the theorem holds as the source states it (`exists_mvPolynomial_of_growth`,
`exists_mvPolynomial_of_smoothDirac_eq_zero`); an entire monogenic function of polynomial
growth is a realized monogenic Clifford polynomial (`exists_polynomialMonogenic_realize_eq_of_growth`).

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Interior estimates for derivatives**: a harmonic `u` on an open `Ω ⊇ B̄(x, R)` bounded by `M`
there satisfies `|∂_{v₁} ⋯ ∂_{vₘ} u(x)| ≤ (n m / R)^m |v₁| ⋯ |vₘ| M`, `n ≥ 2`; the gradient estimate
on nested balls of radius `R/m`. -/
theorem abs_iteratedDirDeriv_le (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼} (hu : HarmonicOnNhd u Ω)
    (vs : List 𝔼) {x : 𝔼} {R M : ℝ} (hR : 0 < R) (hB : closedBall x R ⊆ Ω)
    (hM : ∀ y ∈ closedBall x R, |u y| ≤ M) :
    |iteratedDirDeriv vs u x| ≤ ((n : ℝ) * vs.length / R) ^ vs.length *
      (vs.map (fun v => ‖v‖)).prod * M := by
  induction vs generalizing x R with
  | nil => simpa [iteratedDirDeriv] using hM x (mem_closedBall_self hR.le)
  | cons v vs ih =>
    set m : ℕ := vs.length + 1
    have hm : (0 : ℝ) < m := by positivity
    set r : ℝ := R / m
    have hr : 0 < r := div_pos hR hm
    set R' : ℝ := R - r
    have hR' : 0 < R' ∨ vs = [] := by
      rcases vs with _ | ⟨w, ws⟩
      · exact Or.inr rfl
      · left
        have : (1 : ℝ) < m := by simp [m]; positivity
        simp only [R', r]
        rw [sub_pos, div_lt_iff₀ hm]
        nlinarith
    set g := iteratedDirDeriv vs u
    have hg : HarmonicOnNhd g Ω := harmonicOnNhd_iteratedDirDeriv hn hu vs
    have hrB : closedBall x r ⊆ closedBall x R :=
      closedBall_subset_closedBall (div_le_self hR.le (by simp [m]))
    -- bound for `g` on `B̄(x, r)`
    set Mg : ℝ := ((n : ℝ) * vs.length / R') ^ vs.length * (vs.map (fun v => ‖v‖)).prod * M
    have hMg : ∀ y ∈ closedBall x r, |g y| ≤ Mg := by
      intro y hy
      rcases hR' with hR'pos | hnil
      · refine ih hR'pos (fun z hz => hB ?_) fun z hz => hM z ?_
        all_goals
          rw [mem_closedBall] at hz hy ⊢
          have := dist_triangle z y x
          simp only [R'] at hz
          linarith
      · subst hnil
        simp only [g, iteratedDirDeriv, List.foldr_nil, List.length_nil, pow_zero,
          List.map_nil, List.prod_nil, one_mul, Mg]
        exact hM y (hrB hy)
    have hest := abs_fderiv_apply_le_of_harmonicOnNhd hn hr (hg.continuousOn.mono (hrB.trans hB))
      (hg.mono (ball_subset_closedBall.trans (hrB.trans hB))) hMg v
    rw [iteratedDirDeriv_cons]
    refine hest.trans (le_of_eq ?_)
    -- the constants: `n Mg |v| / r = (n m / R)^m |v| ∏ |vᵢ| M`
    simp only [Mg, r, R', List.length_cons, List.map_cons, List.prod_cons]
    rcases Nat.eq_zero_or_pos vs.length with h0 | hpos
    · rw [h0]; simp [m, h0]; field_simp
    · have hmR : R - R / m = R * vs.length / m := by
        simp only [m]; push_cast; field_simp; ring
      rw [hmR]
      have hl : (0 : ℝ) < vs.length := by exact_mod_cast hpos
      simp only [m]; push_cast
      field_simp
      rw [pow_succ]
      field_simp

/-- **Liouville's theorem for polynomial growth, the derivatives**: a harmonic function on `ℝⁿ` with
`|u(y)| ≤ C (1 + |y|)^k` has all iterated directional derivatives of order `k + 1` equal to `0`,
`n ≥ 2`.  The interior estimate on `B(x, R)` is `O(1/R)`. -/
theorem iteratedDirDeriv_eq_zero_of_growth (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {C : ℝ} {k : ℕ} (hC : ∀ y, |u y| ≤ C * (1 + ‖y‖) ^ k)
    (vs : List 𝔼) (hvs : vs.length = k + 1) (x : 𝔼) : iteratedDirDeriv vs u x = 0 := by
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  set P : ℝ := (vs.map (fun v => ‖v‖)).prod
  have hP : 0 ≤ P := List.prod_nonneg fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha; exact norm_nonneg v
  set A : ℝ := ((n : ℝ) * (k + 1)) ^ (k + 1) * P * C * 2 ^ k
  have hA : 0 ≤ A := by positivity
  -- for `R ≥ 1 + |x|`, `|∂u(x)| ≤ A / R`
  have hbound : ∀ R, 1 + ‖x‖ ≤ R → |iteratedDirDeriv vs u x| ≤ A / R := by
    intro R hRx
    have hR : 0 < R := by linarith [norm_nonneg x]
    have h := abs_iteratedDirDeriv_le hn hu vs hR (Set.subset_univ _)
      (M := C * (2 * R) ^ k) fun y hy => by
        refine (hC y).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ?_ k) hC0)
        have : ‖y‖ ≤ ‖x‖ + R := by
          have := norm_le_norm_add_norm_sub' y x
          rw [mem_closedBall, dist_eq_norm] at hy
          linarith
        linarith
    refine h.trans (le_of_eq ?_)
    rw [hvs]
    simp only [A, P]
    push_cast
    rw [mul_pow, div_pow]
    field_simp
    ring
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  set R : ℝ := max (1 + ‖x‖) (A / ε + 1)
  have hR1 : 1 + ‖x‖ ≤ R := le_max_left _ _
  have hR2 : A / ε + 1 ≤ R := le_max_right _ _
  have hRpos : 0 < R := by linarith [norm_nonneg x]
  refine (hbound R hR1).trans ?_
  rw [zero_add, div_le_iff₀ hRpos]
  have : A ≤ ε * (A / ε) := by rw [mul_div_cancel₀ _ hε.ne']
  nlinarith

/-! ## Polynomial growth -/

/-- `∂_x^j u(y) = D^j u(y)(x, …, x)` for smooth `u`. -/
theorem iteratedDirDeriv_replicate {u : 𝔼 → ℝ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (x y : 𝔼) :
    iteratedDirDeriv (List.replicate j x) u y = iteratedFDeriv ℝ j u y (fun _ => x) := by
  induction j generalizing y with
  | zero => simp [iteratedDirDeriv]
  | succ j ih =>
    rw [List.replicate_succ, iteratedDirDeriv_cons, funext ih, iteratedFDeriv_succ_apply_left]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j u) y :=
      (hu.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) y
    show (fderiv ℝ (fun z => iteratedFDeriv ℝ j u z (fun _ => x)) y) x = _
    rw [fderiv_continuousMultilinear_apply_const_apply hd]
    rfl

/-- Along the line `t ↦ t x`, the `j`-th derivative of `u(t x)` is `∂_x^j u(t x)`. -/
theorem iteratedDeriv_comp_smul {u : 𝔼 → ℝ} (hu : ContDiff ℝ ∞ u) (x : 𝔼) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ => u (s • x)) t = iteratedDirDeriv (List.replicate j x) u (t • x) := by
  induction j generalizing t with
  | zero => simp [iteratedDirDeriv]
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih, List.replicate_succ, iteratedDirDeriv_cons]
    have hG : Differentiable ℝ (iteratedDirDeriv (List.replicate j x) u) := by
      rw [funext (iteratedDirDeriv_replicate hu j x)]
      exact fun z => ((hu.differentiable_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top _)) z).continuousMultilinear_apply_const _
    have hl : HasDerivAt (fun s : ℝ => s • x) x t := by simpa using (hasDerivAt_id t).smul_const x
    exact ((hG (t • x)).hasFDerivAt.comp_hasDerivAt t hl).deriv

/-- A harmonic function on `ℝⁿ` whose iterated directional derivatives of order `k + 1` all
vanish is its Taylor polynomial of degree `k` at `0`, `n ≥ 2`: along each line `t ↦ t x`. -/
theorem eq_sum_iteratedFDeriv_of_iteratedDirDeriv_eq_zero (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {k : ℕ}
    (h0 : ∀ vs : List 𝔼, vs.length = k + 1 → ∀ y, iteratedDirDeriv vs u y = 0) (x : 𝔼) :
    u x = ∑ j ∈ Finset.range (k + 1), iteratedFDeriv ℝ j u 0 (fun _ => x) / j.factorial := by
  have hsm : ContDiff ℝ ∞ u :=
    contDiff_iff_contDiffAt.2 fun y => contDiffAt_of_harmonicAt hn (hu y trivial)
  have hg : ContDiff ℝ ∞ (fun s : ℝ => u (s • x)) := hsm.comp (contDiff_id.smul contDiff_const)
  have h0 : ∀ t, iteratedDeriv (k + 1) (fun s : ℝ => u (s • x)) t = 0 := fun t => by
    rw [iteratedDeriv_comp_smul hsm]
    exact h0 _ (by simp) _
  have h := eq_sum_iteratedDeriv_of_iteratedDeriv_succ_eq_zero hg h0 1
  simp only [one_smul, one_pow, mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_comp_smul hsm, zero_smul, iteratedDirDeriv_replicate hsm]

/-- **Liouville's theorem for polynomial growth** [DSS92, II.1.6.3, Theorem 2 (i)], for harmonic
functions, `n ≥ 2`: a harmonic function on `ℝⁿ` with `|u(y)| ≤ C (1 + |y|)^k` is its Taylor
polynomial of degree `k` at `0`, `u(x) = ∑_{j ≤ k} D^j u(0)(x, …, x)/j!`. -/
theorem eq_sum_iteratedFDeriv_of_growth (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {C : ℝ} {k : ℕ} (hC : ∀ y, |u y| ≤ C * (1 + ‖y‖) ^ k)
    (x : 𝔼) :
    u x = ∑ j ∈ Finset.range (k + 1), iteratedFDeriv ℝ j u 0 (fun _ => x) / j.factorial :=
  eq_sum_iteratedFDeriv_of_iteratedDirDeriv_eq_zero hn hu
    (fun vs hvs y => iteratedDirDeriv_eq_zero_of_growth hn hu hC vs hvs y) x

/-- **Liouville's theorem for growth `o(|y|^{k+1})`, the derivatives**: a harmonic function on `ℝⁿ`
with `u(y) = o(|y|^{k+1})` at infinity has all iterated directional derivatives of order `k + 1`
equal to `0`, `n ≥ 2`.  With `|u| ≤ ε|y|^{k+1} + C`, the interior estimate on `B(x, R)`, `R ≥ |x|`,
is at most `(n(k+1))^{k+1} ∏|vᵢ| (2^{k+1} ε + C/R^{k+1})`. -/
theorem iteratedDirDeriv_eq_zero_of_isLittleO (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {k : ℕ} (ho : u =o[cocompact 𝔼] fun y => ‖y‖ ^ (k + 1))
    (vs : List 𝔼) (hvs : vs.length = k + 1) (x : 𝔼) : iteratedDirDeriv vs u x = 0 := by
  have hcont : Continuous u := continuousOn_univ.1 hu.continuousOn
  set P : ℝ := (vs.map (fun v => ‖v‖)).prod
  have hP : 0 ≤ P := List.prod_nonneg fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha; exact norm_nonneg v
  set K : ℝ := ((n : ℝ) * (k + 1)) ^ (k + 1) * P
  have hK : 0 ≤ K := by positivity
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
  set ε : ℝ := δ / (2 * 2 ^ (k + 1) * (K + 1))
  have hε : 0 < ε := by positivity
  have hKε : K * ε * 2 ^ (k + 1) ≤ δ / 2 := by
    have h1 : K * ε * 2 ^ (k + 1) = δ / 2 * (K / (K + 1)) := by simp only [ε]; field_simp
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_add_of_isLittleO hcont ho hε
  set R : ℝ := max (max ‖x‖ 1) (2 * K * C / δ + 1)
  have hRx : ‖x‖ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR1 : 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRC : 2 * K * C / δ + 1 ≤ R := le_max_right _ _
  have hR : 0 < R := by linarith
  have h := abs_iteratedDirDeriv_le hn hu vs hR (Set.subset_univ _)
    (M := ε * (2 * R) ^ (k + 1) + C) fun y hy => by
      refine (hC y).trans ?_
      gcongr
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_closedBall, dist_eq_norm] at hy
      linarith
  have hRk : R ≤ R ^ (k + 1) := le_self_pow₀ hR1 (by omega)
  have hsecond : K * C / R ^ (k + 1) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * K * C ≤ δ * R := by
      have := (div_le_iff₀ hδ).1 (show 2 * K * C / δ ≤ R by linarith)
      linarith
    nlinarith
  calc |iteratedDirDeriv vs u x|
      ≤ ((n : ℝ) * vs.length / R) ^ vs.length * P * (ε * (2 * R) ^ (k + 1) + C) := h
    _ = K * ε * 2 ^ (k + 1) + K * C / R ^ (k + 1) := by
        rw [hvs]
        simp only [K]
        push_cast
        rw [div_pow, mul_pow]
        field_simp
        ring
    _ ≤ 0 + δ := by linarith

/-- **Liouville's theorem for growth `o(|y|^{k+1})`**, `n ≥ 2`: a harmonic function on `ℝⁿ` with
`u(y) = o(|y|^{k+1})` at infinity is its Taylor polynomial of degree `k` at `0`. -/
theorem eq_sum_iteratedFDeriv_of_isLittleO (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {k : ℕ} (ho : u =o[cocompact 𝔼] fun y => ‖y‖ ^ (k + 1))
    (x : 𝔼) :
    u x = ∑ j ∈ Finset.range (k + 1), iteratedFDeriv ℝ j u 0 (fun _ => x) / j.factorial :=
  eq_sum_iteratedFDeriv_of_iteratedDirDeriv_eq_zero hn hu
    (fun vs hvs y => iteratedDirDeriv_eq_zero_of_isLittleO hn hu ho vs hvs y) x

/-- A harmonic `u` with values in `ι → ℝ` whose coordinates are their Taylor polynomials of degree
`k` at `0` is its Taylor polynomial of degree `k` at `0`: the `j`-th derivative of a coordinate is
that coordinate of the `j`-th derivative. -/
theorem eq_sum_iteratedFDeriv_pi (hn : 2 ≤ n) {ι : Type*} [Fintype ι] {u : 𝔼 → ι → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {k : ℕ}
    (h : ∀ i x, u x i = ∑ j ∈ Finset.range (k + 1),
      iteratedFDeriv ℝ j (fun y => u y i) 0 (fun _ => x) / j.factorial) (x : 𝔼) :
    u x = ∑ j ∈ Finset.range (k + 1),
      (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j u 0 (fun _ => x) := by
  funext i
  set p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  have hsm : ContDiffAt ℝ ∞ u 0 := contDiffAt_of_harmonicAt_pi hn (hu 0 trivial)
  refine (h i x).trans ?_
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := p.iteratedFDeriv_comp_left hsm (i := j) (by exact_mod_cast le_top)
  rw [show (fun y => u y i) = p ∘ u from rfl, hj]
  simp [p, div_eq_inv_mul]

/-- The coordinates of `u` inherit a bound on `‖u‖`. -/
theorem abs_apply_le_of_norm_le {ι : Type*} [Fintype ι] {u : 𝔼 → ι → ℝ} {B : 𝔼 → ℝ}
    (hB : ∀ y, ‖u y‖ ≤ B y) (i : ι) (y : 𝔼) : |u y i| ≤ B y := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (u y) i).trans (hB y)

/-- **Liouville's theorem for polynomial growth**, for values in `ι → ℝ`, coordinatewise. -/
theorem eq_sum_iteratedFDeriv_of_growth_pi (hn : 2 ≤ n) {ι : Type*} [Fintype ι]
    {u : 𝔼 → ι → ℝ} (hu : HarmonicOnNhd u Set.univ) {C : ℝ} {k : ℕ}
    (hC : ∀ y, ‖u y‖ ≤ C * (1 + ‖y‖) ^ k) (x : 𝔼) :
    u x = ∑ j ∈ Finset.range (k + 1),
      (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j u 0 (fun _ => x) :=
  eq_sum_iteratedFDeriv_pi hn hu (fun i x => eq_sum_iteratedFDeriv_of_growth hn
    (hu.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i))
    (abs_apply_le_of_norm_le hC i) x) x

/-- **Liouville's theorem for growth `o(|y|^{k+1})`**, for values in `ι → ℝ`, coordinatewise. -/
theorem eq_sum_iteratedFDeriv_of_isLittleO_pi (hn : 2 ≤ n) {ι : Type*} [Fintype ι]
    {u : 𝔼 → ι → ℝ} (hu : HarmonicOnNhd u Set.univ) {k : ℕ}
    (ho : u =o[cocompact 𝔼] fun y => ‖y‖ ^ (k + 1)) (x : 𝔼) :
    u x = ∑ j ∈ Finset.range (k + 1),
      (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j u 0 (fun _ => x) :=
  eq_sum_iteratedFDeriv_pi hn hu (fun i x => eq_sum_iteratedFDeriv_of_isLittleO hn
    (hu.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i))
    ((Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun w => by
      simpa using norm_le_pi_norm (u w) i)).trans_isLittleO ho) x) x

/-- **Liouville's theorem for polynomial growth** [DSS92, II.1.6.3, Theorem 2 (i), p. 187], for
monogenic functions, `n ≥ 2`: a `C²` function on `ℝⁿ` with `D f = 0` and
`|f(y)| ≤ C (1 + |y|)^k` is, in coordinates, its Taylor polynomial of degree `k` at `0`. -/
theorem eq_sum_iteratedFDeriv_of_smoothDirac_eq_zero (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) {C : ℝ} {k : ℕ}
    (hC : ∀ y, ‖cliffordCoordinatesL2 f y‖ ≤ C * (1 + ‖y‖) ^ k) (x : 𝔼) :
    cliffordCoordinatesL2 f x = ∑ j ∈ Finset.range (k + 1),
      (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j (cliffordCoordinatesL2 f) 0 (fun _ => x) :=
  eq_sum_iteratedFDeriv_of_growth_pi hn (fun z _ => harmonicAt_of_cliffordContDiff hf hD z) hC x

/-- **Liouville's theorem for growth `o(|y|^{k+1})`** for monogenic functions, `n ≥ 2`: a `C²`
function on `ℝⁿ` with `D f = 0` and coordinates `o(|y|^{k+1})` at infinity is, in coordinates, its
Taylor polynomial of degree `k` at `0`. -/
theorem eq_sum_iteratedFDeriv_of_smoothDirac_eq_zero_of_isLittleO (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) {k : ℕ}
    (ho : cliffordCoordinatesL2 f =o[cocompact 𝔼] fun y => ‖y‖ ^ (k + 1)) (x : 𝔼) :
    cliffordCoordinatesL2 f x = ∑ j ∈ Finset.range (k + 1),
      (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j (cliffordCoordinatesL2 f) 0 (fun _ => x) :=
  eq_sum_iteratedFDeriv_of_isLittleO_pi hn (fun z _ => harmonicAt_of_cliffordContDiff hf hD z) ho x

/-- A continuous `j`-linear form on `ℝⁿ` evaluated on the diagonal is a polynomial of total degree
at most `j`: `m(x, …, x) = ∑_{r : Fin j → Fin n} m(e_{r 0}, …, e_{r (j−1)}) x_{r 0} ⋯ x_{r (j−1)}`. -/
theorem exists_mvPolynomial_eq_diagonal {j : ℕ}
    (m : ContinuousMultilinearMap ℝ (fun _ : Fin j => 𝔼) ℝ) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ j ∧
      ∀ x : 𝔼, m (fun _ => x) = MvPolynomial.eval (fun i => x i) P := by
  classical
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  refine ⟨∑ r : Fin j → Fin n, MvPolynomial.C (m fun k => b (r k)) *
    ∏ k, MvPolynomial.X (r k), ?_, fun x => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun r _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  · have hx : x = ∑ i, x i • b i := (b.sum_repr x).symm.trans (by simp [b])
    conv_lhs => rw [hx]
    rw [m.map_sum]
    simp only [map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod,
      MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [m.map_smul_univ, smul_eq_mul, mul_comm]

/-- **Liouville's theorem for polynomial growth, as polynomials** [DSS92, II.1.6.3, Theorem 2 (i),
p. 187], `n ≥ 2`: a harmonic function on `ℝⁿ` with `|u(y)| ≤ C (1 + |y|)^k` is a polynomial of
total degree at most `k`. -/
theorem exists_mvPolynomial_of_growth (hn : 2 ≤ n) {u : 𝔼 → ℝ} (hu : HarmonicOnNhd u Set.univ)
    {C : ℝ} {k : ℕ} (hC : ∀ y, |u y| ≤ C * (1 + ‖y‖) ^ k) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ k ∧
      ∀ x : 𝔼, u x = MvPolynomial.eval (fun i => x i) P := by
  choose P hPdeg hP using fun j : ℕ => exists_mvPolynomial_eq_diagonal (n := n)
    (iteratedFDeriv ℝ j u 0)
  refine ⟨∑ j ∈ Finset.range (k + 1), MvPolynomial.C (j.factorial : ℝ)⁻¹ * P j, ?_, fun x => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (hPdeg j).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · rw [eq_sum_iteratedFDeriv_of_growth hn hu hC x, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, ← hP j x, div_eq_inv_mul]

/-- **Liouville's theorem for polynomial growth for monogenic functions, as polynomials**
[DSS92, II.1.6.3, Theorem 2 (i), p. 187], `n ≥ 2`: a `C²` function on `ℝⁿ` with `D f = 0` and
coordinates of norm at most `C (1 + |y|)^k` has polynomial coordinates of total degree at most `k`. -/
theorem exists_mvPolynomial_of_smoothDirac_eq_zero (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) {C : ℝ} {k : ℕ}
    (hC : ∀ y, ‖cliffordCoordinatesL2 f y‖ ≤ C * (1 + ‖y‖) ^ k) :
    ∃ P : Finset (Fin n) → MvPolynomial (Fin n) ℝ, (∀ s, (P s).totalDegree ≤ k) ∧
      ∀ (x : 𝔼) s, cliffordCoordinatesL2 f x s = MvPolynomial.eval (fun i => x i) (P s) := by
  have hH : HarmonicOnNhd (cliffordCoordinatesL2 f) Set.univ := fun z _ =>
    harmonicAt_of_cliffordContDiff hf hD z
  choose P hPdeg hP using fun s : Finset (Fin n) => exists_mvPolynomial_of_growth hn
    (hH.comp_CLM (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ))
    (abs_apply_le_of_norm_le hC s)
  exact ⟨P, hPdeg, fun x s => hP s x⟩

/-- **An entire monogenic function of polynomial growth is a monogenic polynomial**
[DSS92, II.1.6.3, Theorem 2 (i), p. 187], `n ≥ 2`: a `C²` function on `ℝⁿ` with `D f = 0` and
coordinates of norm at most `C (1 + |y|)^k` is the realization of a monogenic Clifford polynomial
`∑_A e_A Q_A` with each `Q_A` of total degree at most `k`. -/
theorem exists_polynomialMonogenic_realize_eq_of_growth (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) {C : ℝ} {k : ℕ}
    (hC : ∀ y, ‖cliffordCoordinatesL2 f y‖ ≤ C * (1 + ‖y‖) ^ k) :
    ∃ Q : Finset (Fin n) → MvPolynomial (Fin n) ℝ, (∀ s, (Q s).totalDegree ≤ k) ∧
      PolynomialMonogenic (∑ s, CliffordPolynomial.tmul (euclideanCliffordBasis n s) (Q s)) ∧
      cliffordPolynomialRealize n (∑ s, CliffordPolynomial.tmul (euclideanCliffordBasis n s) (Q s)) =
        f := by
  obtain ⟨Q, hQdeg, hQ⟩ := exists_mvPolynomial_of_smoothDirac_eq_zero hn hf hD hC
  have hreal : cliffordPolynomialRealize n
      (∑ s, CliffordPolynomial.tmul (euclideanCliffordBasis n s) (Q s)) = f := by
    funext x
    rw [map_sum, Finset.sum_apply]
    simp only [cliffordPolynomialRealize_tmul]
    have hcoord : ∀ s, MvPolynomial.eval x (Q s) = (euclideanCliffordBasis n).repr (f x) s := by
      intro s
      have h := hQ ((euclideanSpaceEquiv n).symm x) s
      simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
        ContinuousLinearEquiv.apply_symm_apply] at h
      rw [← show (fun i => ((euclideanSpaceEquiv n).symm x) i) = x from rfl, ← h]
      rfl
    simp only [hcoord]
    exact (euclideanCliffordBasis n).sum_repr (f x)
  exact ⟨Q, hQdeg, (polynomialMonogenic_iff_smoothDirac_realize_eq_zero _).2 (by rw [hreal]; exact hD),
    hreal⟩

end CliffordAnalysis
