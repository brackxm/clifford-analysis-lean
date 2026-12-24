/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenicExtension

/-!
# The estimates of the convergence proof

[MPS09, pp. 3–4], the source's convergence argument for the series (3), norms in coordinates:

* `exists_ball_norm_smoothDiracSandwich_le` — for `A₀`, `A₁` real-analytic in `Ω` and `y ∈ Ω`
  there are a ball `B(y, R(y)) ⊆ Ω` and `M(y)` with
  `|∂ₓⁿ⁻ʲAₛ(x)∂ₓʲ| ≤ M(y) n!/R(y)ⁿ`, `x ∈ B(y, R(y))`, `j = 0, …, n`, `s = 0, 1`: the Cauchy
  estimates of `Aₛ` (`exists_norm_iteratedFDeriv_le_of_analyticAt`) bound every derivative, each
  `∂ₓ` costing a factor `K` and one order;
* `norm_inframonogenicCKCoeff_le` — "it follows that" `|Aₙ(x)| ≤ M(y)(n + R(y) − 1)/R(y)ⁿ`,
  `n ≥ 2`, for the coefficients (4);
* `exists_summable_bound_inframonogenicCKCoeff` — "and therefore the series (3) converges
  normally" on `[−ρ, ρ] × B(y, R(y))`, `ρ < R(y)`;
* `isX0NormalNhd_iUnion_ball` — `Ω̃ = ⋃_y (−R(y), R(y)) × B(y, R(y))` is an `x₀`-normal open
  neighbourhood of `Ω`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Finset
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## One Dirac operator costs one derivative -/

section Step

/-- The constant `K = 1 + ∑ⱼ (‖Mⱼ‖ + ‖Nⱼ‖)`. -/
private def opConst (n : ℕ) : ℝ :=
  1 + ∑ j : Fin n, (‖cliffordCoordinateMulι (n := n) j‖ + ‖cliffordCoordinateMulιRight (n := n) j‖)

private theorem one_le_opConst : 1 ≤ opConst n := by
  unfold opConst
  linarith [Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
    add_nonneg (norm_nonneg (cliffordCoordinateMulι (n := n) j))
      (norm_nonneg (cliffordCoordinateMulιRight (n := n) j))]

private theorem norm_iteratedFDeriv_fderiv_apply_le
    {g₀ : EuclideanPoint n → EuclideanCliffordCoordinates n} (hg₀ : ContDiff ℝ ∞ g₀)
    (v : EuclideanPoint n) (m : ℕ) (z : EuclideanPoint n) :
    ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ g₀ y v) z‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (m + 1) g₀ z‖ := by
  have h := (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) v).norm_iteratedFDeriv_comp_left
    (f := fderiv ℝ g₀) (x := z) (N := ∞) ((hg₀.fderiv_right (m := ∞) (by simp)).contDiffAt)
    (n := m) (by simp)
  rw [norm_iteratedFDeriv_fderiv] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => ?_
  rw [ContinuousLinearMap.apply_apply, mul_comm]
  exact L.le_opNorm v

/-- `‖Dᵐ(∑ⱼ cⱼ ∂ⱼg₀)‖ ≤ (∑ⱼ ‖cⱼ‖) ‖Dᵐ⁺¹g₀‖`. -/
private theorem norm_iteratedFDeriv_sum_le
    {g₀ : EuclideanPoint n → EuclideanCliffordCoordinates n} (hg₀ : ContDiff ℝ ∞ g₀)
    (c : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (m : ℕ) (z : EuclideanPoint n) :
    ‖iteratedFDeriv ℝ m (fun y => ∑ j, c j (fderiv ℝ g₀ y (standardBasisVector j))) z‖ ≤
      (∑ j, ‖c j‖) * ‖iteratedFDeriv ℝ (m + 1) g₀ z‖ := by
  have hd : ∀ j, ContDiff ℝ ∞ fun y => fderiv ℝ g₀ y (standardBasisVector j) := fun j =>
    (hg₀.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [iteratedFDeriv_fun_sum_apply (f := fun j y => c j (fderiv ℝ g₀ y (standardBasisVector j)))
    fun j _ => ((c j).contDiff.comp (hd j)).contDiffAt.of_le (by simp), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 := (c j).norm_iteratedFDeriv_comp_left (f := fun y => fderiv ℝ g₀ y (standardBasisVector j))
    (x := z) (N := ∞) (hd j).contDiffAt (n := m) (by simp)
  have h2 := norm_iteratedFDeriv_fderiv_apply_le hg₀ (standardBasisVector j) m z
  have hv : ‖(standardBasisVector j : EuclideanPoint n)‖ ≤ 1 := by
    simp [standardBasisVector, Pi.norm_single]
  calc ‖iteratedFDeriv ℝ m (fun y => c j (fderiv ℝ g₀ y (standardBasisVector j))) z‖
      ≤ ‖c j‖ * ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ g₀ y (standardBasisVector j)) z‖ := h1
    _ ≤ ‖c j‖ * (1 * ‖iteratedFDeriv ℝ (m + 1) g₀ z‖) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))
          (norm_nonneg _)
    _ = _ := by ring

private theorem sumM_le : ∑ j : Fin n, ‖cliffordCoordinateMulι (n := n) j‖ ≤ opConst n := by
  unfold opConst
  have : ∑ j : Fin n, ‖cliffordCoordinateMulι (n := n) j‖ ≤
      ∑ j : Fin n, (‖cliffordCoordinateMulι (n := n) j‖ + ‖cliffordCoordinateMulιRight (n := n) j‖) :=
    Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (norm_nonneg _)
  linarith

private theorem sumN_le : ∑ j : Fin n, ‖cliffordCoordinateMulιRight (n := n) j‖ ≤ opConst n := by
  unfold opConst
  have : ∑ j : Fin n, ‖cliffordCoordinateMulιRight (n := n) j‖ ≤
      ∑ j : Fin n, (‖cliffordCoordinateMulι (n := n) j‖ + ‖cliffordCoordinateMulιRight (n := n) j‖) :=
    Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (norm_nonneg _)
  linarith

private theorem cliffordCoordinates_smoothDirac_eq {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hh : CliffordSmooth h) : cliffordCoordinates (smoothDirac h) =
      fun y => ∑ j, cliffordCoordinateMulι j (fderiv ℝ (cliffordCoordinates h) y (standardBasisVector j)) :=
  funext fun y => euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv
    ((show ContDiff ℝ ∞ (cliffordCoordinates h) from hh).differentiable (by simp) y)

private theorem cliffordCoordinates_smoothRightDirac_eq
    {h : EuclideanPoint n → EuclideanCliffordAlgebra n} (hh : CliffordSmooth h) :
    cliffordCoordinates (smoothRightDirac h) = fun y => ∑ j, cliffordCoordinateMulιRight j
      (fderiv ℝ (cliffordCoordinates h) y (standardBasisVector j)) :=
  funext fun y => euclideanCliffordCoordinateEquiv_smoothRightDirac_eq_sum_fderiv
    ((show ContDiff ℝ ∞ (cliffordCoordinates h) from hh).differentiable (by simp) y)

/-- One Dirac operator: `‖Dᵐ (Op h)‖ ≤ K ‖Dᵐ⁺¹ h‖`, `Op = ∂ₓ` or `·∂ₓ`, `h` globally smooth. -/
private theorem norm_iteratedFDeriv_op_le {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hh : CliffordSmooth h) (m : ℕ) (z : EuclideanPoint n) :
    ‖iteratedFDeriv ℝ m (cliffordCoordinates (smoothDirac h)) z‖ ≤
        opConst n * ‖iteratedFDeriv ℝ (m + 1) (cliffordCoordinates h) z‖ ∧
      ‖iteratedFDeriv ℝ m (cliffordCoordinates (smoothRightDirac h)) z‖ ≤
        opConst n * ‖iteratedFDeriv ℝ (m + 1) (cliffordCoordinates h) z‖ := by
  constructor
  · rw [cliffordCoordinates_smoothDirac_eq hh]
    exact (norm_iteratedFDeriv_sum_le hh _ m z).trans
      (mul_le_mul_of_nonneg_right sumM_le (norm_nonneg _))
  · rw [cliffordCoordinates_smoothRightDirac_eq hh]
    exact (norm_iteratedFDeriv_sum_le hh _ m z).trans
      (mul_le_mul_of_nonneg_right sumN_le (norm_nonneg _))

/-- `a` Dirac operators: `‖Dᵐ (∂ₓⁱ h ∂ₓʲ)‖ ≤ K^{i+j} (m + i + j)! C A^{m+i+j}` where
`‖Dᵐ h‖ ≤ m! C Aᵐ`. -/
private theorem norm_iteratedFDeriv_sandwich_le {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hh : CliffordSmooth h) {z : EuclideanPoint n} {C A : ℝ}
    (hb : ∀ m, ‖iteratedFDeriv ℝ m (cliffordCoordinates h) z‖ ≤ m ! * C * A ^ m) (i j m : ℕ) :
    ‖iteratedFDeriv ℝ m (cliffordCoordinates (smoothDiracSandwich i j h)) z‖ ≤
      opConst n ^ (i + j) * ((m + (i + j)) ! * C * A ^ (m + (i + j))) := by
  have hK : 0 ≤ opConst n := zero_le_one.trans one_le_opConst
  have hsR : ∀ j, CliffordSmooth (smoothRightDirac^[j] h) := fun j => by
    induction j with
    | zero => exact hh
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.smoothRightDirac
  have hR : ∀ j m, ‖iteratedFDeriv ℝ m (cliffordCoordinates (smoothRightDirac^[j] h)) z‖ ≤
      opConst n ^ j * ((m + j) ! * C * A ^ (m + j)) := fun j => by
    induction j with
    | zero => intro m; simpa using hb m
    | succ j ih =>
      intro m
      rw [Function.iterate_succ_apply']
      refine ((norm_iteratedFDeriv_op_le (hsR j) m z).2).trans ?_
      calc opConst n * ‖iteratedFDeriv ℝ (m + 1) (cliffordCoordinates (smoothRightDirac^[j] h)) z‖
          ≤ opConst n * (opConst n ^ j * ((m + 1 + j) ! * C * A ^ (m + 1 + j))) :=
            mul_le_mul_of_nonneg_left (ih (m + 1)) hK
        _ = _ := by rw [show m + 1 + j = m + (j + 1) by omega, pow_succ]; ring
  have hsL : ∀ i, CliffordSmooth (smoothDirac^[i] (smoothRightDirac^[j] h)) := fun i => by
    induction i with
    | zero => exact hsR j
    | succ i ih => rw [Function.iterate_succ_apply']; exact ih.smoothDirac
  induction i generalizing m with
  | zero => simpa [smoothDiracSandwich] using hR j m
  | succ i ih =>
    simp only [smoothDiracSandwich, Function.iterate_succ_apply']
    refine ((norm_iteratedFDeriv_op_le (hsL i) m z).1).trans ?_
    calc opConst n * ‖iteratedFDeriv ℝ (m + 1)
          (cliffordCoordinates (smoothDirac^[i] (smoothRightDirac^[j] h))) z‖
        ≤ opConst n * (opConst n ^ (i + j) * ((m + 1 + (i + j)) ! * C * A ^ (m + 1 + (i + j)))) :=
          mul_le_mul_of_nonneg_left (ih (m + 1)) hK
      _ = _ := by
        rw [show m + 1 + (i + j) = m + (i + 1 + j) by omega, show i + 1 + j = i + j + 1 by omega,
          pow_succ]
        ring

end Step

/-! ## The estimates of p. 3 -/

section Estimates

variable {Ω : Set (EuclideanPoint n)} {A₀ A₁ : EuclideanPoint n → EuclideanCliffordAlgebra n}

/-- The estimate for one analytic function. -/
private theorem exists_ball_norm_sandwich_le_one (hΩ : IsOpen Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : AnalyticOnNhd ℝ (cliffordCoordinates f) Ω) {y : EuclideanPoint n} (hy : y ∈ Ω) :
    ∃ R > 0, ∃ M ≥ (0 : ℝ), ball y R ⊆ Ω ∧ ∀ x ∈ ball y R, ∀ k j, j ≤ k →
      ‖𝔈 (smoothDiracSandwich (k - j) j f x)‖ ≤ M * k ! / R ^ k := by
  obtain ⟨δ, hδ, C, hC, A, hA, hb⟩ := exists_norm_iteratedFDeriv_le_of_analyticAt (hf y hy)
  have hsm : CliffordSmoothOn f Ω := cliffordSmoothOn_of_analyticOnNhd hf hΩ
  obtain ⟨g, hg, hfg⟩ := hsm.exists_cliffordSmooth_eventuallyEq hΩ hy
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1 (hfg.and (hΩ.mem_nhds hy))
  set A' := max A 1
  have hA' : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K := opConst n
  have hK : 1 ≤ K := one_le_opConst
  set R := min (min δ ε) (K * A')⁻¹
  have hR : 0 < R := lt_min (lt_min hδ hε) (by positivity)
  refine ⟨R, hR, C, hC, fun x hx => (hεs x (ball_subset_ball ((min_le_left _ _).trans
    (min_le_right _ _)) hx)).2, fun x hx k j hjk => ?_⟩
  have hxδ : x ∈ ball y δ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
  have hxε : x ∈ ball y ε := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
  -- `f = g` near `x`
  have hev : f =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_ball.mem_nhds hxε] with z hz using (hεs z hz).1
  have hloc : smoothDiracSandwich (k - j) j f x = smoothDiracSandwich (k - j) j g x :=
    ((IsGermLocal.smoothDirac.iterate (k - j)).comp (IsGermLocal.smoothRightDirac.iterate j)) hev
  have hbg : ∀ m, ‖iteratedFDeriv ℝ m (cliffordCoordinates g) x‖ ≤ m ! * C * A' ^ m := fun m => by
    have hcoord : cliffordCoordinates f =ᶠ[𝓝 x] cliffordCoordinates g := by
      filter_upwards [hev] with z hz using by simp [cliffordCoordinates, hz]
    rw [← (hcoord.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
    refine (hb x hxδ m).trans ?_
    have : A ^ m ≤ A' ^ m := pow_le_pow_left₀ hA (le_max_left _ _) m
    have h0 : (0 : ℝ) ≤ m ! * C := by positivity
    exact mul_le_mul_of_nonneg_left this h0
  have h := norm_iteratedFDeriv_sandwich_le hg hbg (k - j) j 0
  rw [norm_iteratedFDeriv_zero, Nat.sub_add_cancel hjk, zero_add] at h
  rw [hloc]
  refine h.trans ?_
  have hKA : K * A' ≤ R⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hR]
    exact min_le_right _ _
  have hpow : K ^ k * A' ^ k ≤ (R ^ k)⁻¹ := by
    rw [← mul_pow, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hKA k
  calc K ^ k * ((k ! : ℝ) * C * A' ^ k) = C * k ! * (K ^ k * A' ^ k) := by ring
    _ ≤ C * k ! * (R ^ k)⁻¹ := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = C * k ! / R ^ k := by rw [div_eq_mul_inv]

/-- **[MPS09, p. 3]**: for `A₀`, `A₁` real-analytic in an open `Ω` and `y ∈ Ω` there are a ball
`B(y, R) ⊆ Ω` and `M` with `|∂ₓⁿ⁻ʲAₛ(x)∂ₓʲ| ≤ M n!/Rⁿ` for `x ∈ B(y, R)`, `j = 0, …, n`,
`s = 0, 1` (norms in coordinates). -/
theorem exists_ball_norm_smoothDiracSandwich_le (hΩ : IsOpen Ω)
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω)
    (hA₁ : AnalyticOnNhd ℝ (cliffordCoordinates A₁) Ω) {y : EuclideanPoint n} (hy : y ∈ Ω) :
    ∃ R > 0, ∃ M ≥ (0 : ℝ), ball y R ⊆ Ω ∧ ∀ x ∈ ball y R, ∀ k j, j ≤ k →
      ‖𝔈 (smoothDiracSandwich (k - j) j A₀ x)‖ ≤ M * k ! / R ^ k ∧
        ‖𝔈 (smoothDiracSandwich (k - j) j A₁ x)‖ ≤ M * k ! / R ^ k := by
  obtain ⟨R₀, hR₀, M₀, hM₀, hB₀, h₀⟩ := exists_ball_norm_sandwich_le_one hΩ hA₀ hy
  obtain ⟨R₁, hR₁, M₁, hM₁, hB₁, h₁⟩ := exists_ball_norm_sandwich_le_one hΩ hA₁ hy
  set R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  have hmono : ∀ {R' M' : ℝ}, 0 ≤ M' → R ≤ R' → M' ≤ max M₀ M₁ → ∀ k,
      M' * k ! / R' ^ k ≤ max M₀ M₁ * k ! / R ^ k := by
    intro R' M' hM' hRR hMM k
    have h1 : (R' ^ k)⁻¹ ≤ (R ^ k)⁻¹ := inv_anti₀ (pow_pos hR k) (pow_le_pow_left₀ hR.le hRR k)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hMM (by positivity)) h1
      (inv_nonneg.2 (pow_nonneg (hR.le.trans hRR) k))
      (mul_nonneg (le_max_of_le_left hM₀) (by positivity))
  refine ⟨R, hR, max M₀ M₁, le_max_of_le_left hM₀, (ball_subset_ball (min_le_left _ _)).trans hB₀,
    fun x hx k j hjk => ⟨?_, ?_⟩⟩
  · exact (h₀ x (ball_subset_ball (min_le_left _ _) hx) k j hjk).trans
      (hmono hM₀ (min_le_left _ _) (le_max_left _ _) k)
  · exact (h₁ x (ball_subset_ball (min_le_right _ _) hx) k j hjk).trans
      (hmono hM₁ (min_le_right _ _) (le_max_right _ _) k)

/-- **[MPS09, p. 4]**: "it follows that" `|Aₙ(x)| ≤ M(n + R − 1)/Rⁿ`, `n ≥ 2`, at a point where
the estimates of p. 3 hold. -/
theorem norm_inframonogenicCKCoeff_le {R M : ℝ} (hR : 0 < R) {x : EuclideanPoint n}
    (h : ∀ k j, j ≤ k → ‖𝔈 (smoothDiracSandwich (k - j) j A₀ x)‖ ≤ M * k ! / R ^ k ∧
      ‖𝔈 (smoothDiracSandwich (k - j) j A₁ x)‖ ≤ M * k ! / R ^ k) {k : ℕ} (hk : 2 ≤ k) :
    ‖𝔈 (inframonogenicCKCoeff A₀ A₁ k x)‖ ≤ M * (k + R - 1) / R ^ k := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  simp only [inframonogenicCKCoeff, map_smul, map_add, map_sum, norm_smul]
  have hf : (0 : ℝ) < (l + 1)! := by positivity
  have hsum₀ : ‖∑ j ∈ range l, 𝔈 (smoothDiracSandwich (l - j) (j + 1) A₀ x)‖ ≤
      l * (M * (l + 1)! / R ^ (l + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum (s := range l) fun j hj =>
      (show ‖𝔈 (smoothDiracSandwich (l - j) (j + 1) A₀ x)‖ ≤ M * (l + 1)! / R ^ (l + 1) by
        have h' := (h (l + 1) (j + 1) (by have := Finset.mem_range.1 hj; omega)).1
        rwa [show l + 1 - (j + 1) = l - j by omega] at h')
    simpa using this
  have hsum₁ : ‖∑ j ∈ range (l + 1), 𝔈 (smoothDiracSandwich (l - j) j A₁ x)‖ ≤
      (l + 1) * (M * l ! / R ^ l) := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum (s := range (l + 1)) fun j hj =>
      (h l j (by have := Finset.mem_range.1 hj; omega)).2
    simpa using this
  have hM : 0 ≤ M := by
    have := (norm_nonneg _).trans (h 0 0 le_rfl).1
    simpa using this
  rw [show ‖((-1 : ℝ) ^ (l + 2) / ((l + 1)! : ℝ))‖ = ((l + 1)! : ℝ)⁻¹ by
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, one_div]]
  calc ((l + 1)! : ℝ)⁻¹ * ‖∑ j ∈ range l, 𝔈 (smoothDiracSandwich (l - j) (j + 1) A₀ x) +
        ∑ j ∈ range (l + 1), 𝔈 (smoothDiracSandwich (l - j) j A₁ x)‖
      ≤ ((l + 1)! : ℝ)⁻¹ * (l * (M * (l + 1)! / R ^ (l + 1)) + (l + 1) * (M * l ! / R ^ l)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hsum₀ hsum₁))
          (by positivity)
    _ = M * (↑(l + 1) + R - 1) / R ^ (l + 1) := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
        ring

/-- **[MPS09, p. 4]**: "therefore the series (3) converges normally": on `[−ρ, ρ] × B(y, R)`,
`0 ≤ ρ < R`, its terms are bounded by those of a convergent series. -/
theorem exists_summable_bound_inframonogenicCKCoeff {R M ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hρR : ρ < R) {B : Set (EuclideanPoint n)}
    (h : ∀ x ∈ B, ∀ k j, j ≤ k → ‖𝔈 (smoothDiracSandwich (k - j) j A₀ x)‖ ≤ M * k ! / R ^ k ∧
      ‖𝔈 (smoothDiracSandwich (k - j) j A₁ x)‖ ≤ M * k ! / R ^ k) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k, 2 ≤ k → ∀ x ∈ B, ∀ t : ℝ, |t| ≤ ρ →
      ‖t ^ k • 𝔈 (inframonogenicCKCoeff A₀ A₁ k x)‖ ≤ u k := by
  have hq : ρ / R < 1 := (div_lt_one hR).2 hρR
  have hq0 : 0 ≤ ρ / R := div_nonneg hρ hR.le
  refine ⟨fun k => |M| * ((k : ℝ) + R) * (ρ / R) ^ k, ?_, fun k hk x hx t ht => ?_⟩
  · have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hq0])).mul_left |M|
    have h2 := (summable_geometric_of_lt_one hq0 hq).mul_left (|M| * R)
    refine (h1.add h2).congr fun k => ?_
    simp only [pow_one]
    ring
  · rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have hc := norm_inframonogenicCKCoeff_le hR (h x hx) hk
    have hR1 : 0 ≤ (k : ℝ) + R - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    calc |t| ^ k * ‖𝔈 (inframonogenicCKCoeff A₀ A₁ k x)‖ ≤ ρ ^ k * (M * (k + R - 1) / R ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht k) hc (norm_nonneg _) (by positivity)
      _ = M * ((k : ℝ) + R - 1) * (ρ / R) ^ k := by
          rw [div_pow]
          field_simp
      _ ≤ |M| * ((k : ℝ) + R) * (ρ / R) ^ k := by
          have : M * ((k : ℝ) + R - 1) ≤ |M| * ((k : ℝ) + R) :=
            (mul_le_mul_of_nonneg_right (le_abs_self M) hR1).trans
              (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (abs_nonneg M))
          exact mul_le_mul_of_nonneg_right this (pow_nonneg hq0 k)

/-- **[MPS09, p. 4]**: `Ω̃ = ⋃_{y ∈ Ω} (−R(y), R(y)) × B(y, R(y))` (the sup-norm balls of `ℝ × ℝᵐ`)
is an `x₀`-normal open neighbourhood of `Ω` when every `B(y, R(y)) ⊆ Ω`, `R(y) > 0`. -/
theorem isX0NormalNhd_iUnion_ball {R : EuclideanPoint n → ℝ} (hR : ∀ y ∈ Ω, 0 < R y)
    (hRΩ : ∀ y ∈ Ω, ball y (R y) ⊆ Ω) :
    IsX0NormalNhd Ω (⋃ y ∈ Ω, ball ((0 : ℝ), y) (R y)) := by
  have hdist : ∀ (s t : ℝ) (z y : EuclideanPoint n), |t| ≤ |s| →
      dist ((t, z) : ℝ × EuclideanPoint n) (0, y) ≤
        dist ((s, z) : ℝ × EuclideanPoint n) (0, y) := fun s t z y hts => by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le_max hts le_rfl
  refine isX0NormalNhd_iff.2 ⟨isOpen_biUnion fun _ _ => isOpen_ball,
    fun x hx => mem_biUnion hx (mem_ball_self (hR x hx)), fun p hp => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
    refine hRΩ x hx (lt_of_le_of_lt ?_ (mem_ball.1 hpx))
    rw [Prod.dist_eq]
    exact le_max_right _ _
  · refine isPreconnected_of_abs_le fun s hs t hts => ?_
    obtain ⟨y, hy, hsy⟩ := mem_iUnion₂.1 hs
    exact mem_biUnion hy (lt_of_le_of_lt (hdist s t p.2 y hts) (mem_ball.1 hsy))

end Estimates

end CliffordAnalysis
