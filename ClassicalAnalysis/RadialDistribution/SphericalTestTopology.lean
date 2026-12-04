/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.SphericalRepresentation
public import ClassicalAnalysis.DistributionTheory.ParameterDifferenceQuotient

/-!
# The topology of `D(ℝ^m)` through `V`

[Bra18, §1, p. 3; §2, p. 5; Bra19, §§1, 3]. The space `V = {φ̃ : φ ∈ D(ℝ^m)}`, `φ̃(r, ω) = φ(rω)`,
carries the topology induced by `D(ℝ × S^{m−1})`, and a linear functional on `V` is **bounded** when
it is bounded on the bounded sets; those of the strict inductive limit `D(ℝ × S^{m−1})` lie in one
step `{supp ⊆ [−R, R] × S^{m−1}}` and are bounded by each of its seminorms, so a bounded functional
is one with `|⟨T̃, φ̃⟩| ≤ C max_{n ≤ N} sup_{r, |v| = 1} ‖Dⁿφ̃(r, v)‖` on each step
(`IsBoundedOnV`). The seminorms of `D(ℝ × S^{m−1})` are read through the extension
`(r, v) ↦ φ(rv)` of `φ̃` to `ℝ × ℝ^m` (`polarTest`), its derivatives taken on `|v| = 1`.

Clifford-free. **The topology through `V` is the topology of `D(ℝ^m)`**, at the level of
functionals: a linear functional on `D(ℝ^m)` is continuous if and only if it is bounded through `V`
(`isBoundedOnV_iff_continuous`, `m ≥ 1`), so that the distributions are the bounded functionals on
`V`, as [Bra18, p. 3] says.

* `norm_iteratedFDeriv_polar_le` — `Dⁿφ̃(r, v)` by Faà di Bruno through `Dⁱφ(rv)`, `i ≤ n`, so a
  functional bounded through `V` is continuous (`continuous_of_isBoundedOnV`);
* `norm_iteratedFDeriv_le_of_polar` — **`‖Dʲφ(x)‖ ≤ max_{n ≤ 2j} sup ‖Dⁿφ̃‖`**, the estimate behind
  Helgason's lemma: with `x = rv`, `F(s) = Dʲφ̃(s, v)((0, w₁), …, (0, wⱼ)) = sʲDʲφ(sv)(w)` vanishes
  at `0` with its first `j − 1` derivatives, and Taylor's formula gives
  `rʲ|Dʲφ(rv)(w)| ≤ rʲ sup |F⁽ʲ⁾|`, `F⁽ʲ⁾` being a `2j`-th derivative of `φ̃`; at `x = 0` by
  continuity, the `s`-derivatives of `DⁿΦ(s, v)(u)` being `D^{n+k}Φ(s, v)((1, 0), …, u)`
  (`norm_iteratedDeriv_iteratedFDeriv_line_apply_le`); so a continuous functional is bounded through
  `V` (`IsBoundedOnV.of_continuous`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff Distributions

namespace ClassicalAnalysis

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A functional bounded through `V`** [Bra18, §1, p. 3]: on the test functions supported in each
ball `|x| ≤ R`, `‖Tφ‖ ≤ C max_{n ≤ N} sup_{r ∈ ℝ, |v| = 1} ‖Dⁿφ̃(r, v)‖`, `φ̃(r, v) = φ(rv)`. -/
def IsBoundedOnV (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] F) : Prop :=
  ∀ R : ℝ, ∃ N : ℕ, ∃ C : ℝ, ∀ φ : 𝓓(euclideanOpens m, ℝ), tsupport φ ⊆ Metric.closedBall 0 R →
    ∀ M : ℝ, 0 ≤ M → (∀ n ≤ N, ∀ (r : ℝ) (v : EuclideanPoint m), euclideanNorm v = 1 →
      ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanPoint m => φ (p.1 • p.2)) (r, v)‖ ≤ M) →
      ‖T φ‖ ≤ C * M

/-! ## The derivatives of a linear map -/

/-- The derivatives of a continuous linear map: `‖DᵏL(x)‖ ≤ ‖Lx‖ + ‖L‖`. -/
theorem norm_iteratedFDeriv_clm_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k L x‖ ≤ ‖L x‖ + ‖L‖ := by
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_zero]; exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun y => L.fderiv]
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]; exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      positivity

/-! ## From `D(ℝ^m)` to `V` -/

/-- `‖Dⁱ(r, v) ↦ rv‖ ≤ (4(1 + |r|))ⁱ` for `|v| ≤ 1`, `i ≥ 1`. -/
theorem norm_iteratedFDeriv_smul_le_pow {r : ℝ} {v : EuclideanPoint m} (hv : ‖v‖ ≤ 1) {i : ℕ}
    (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun p : ℝ × EuclideanPoint m => p.1 • p.2) (r, v)‖ ≤
      (4 * (1 + |r|)) ^ i := by
  have h := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := ∞) (f := fun p : ℝ × EuclideanPoint m => p.1)
    (g := fun p : ℝ × EuclideanPoint m => p.2) contDiff_fst contDiff_snd (r, v)
    (n := i) (by exact_mod_cast le_top)
  have hf : ∀ k, ‖iteratedFDeriv ℝ k (fun p : ℝ × EuclideanPoint m => p.1) (r, v)‖ ≤ 1 + |r| :=
    fun k => (norm_iteratedFDeriv_clm_le (ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint m)) k
      (r, v)).trans (by
        simp only [ContinuousLinearMap.coe_fst', Real.norm_eq_abs]
        linarith [ContinuousLinearMap.norm_fst_le ℝ ℝ (EuclideanPoint m)])
  have hg : ∀ k, ‖iteratedFDeriv ℝ k (fun p : ℝ × EuclideanPoint m => p.2) (r, v)‖ ≤ 2 :=
    fun k => (norm_iteratedFDeriv_clm_le (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint m)) k
      (r, v)).trans (by
        simp only [ContinuousLinearMap.coe_snd']
        linarith [ContinuousLinearMap.norm_snd_le ℝ ℝ (EuclideanPoint m)])
  have hsum : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
      ‖iteratedFDeriv ℝ k (fun p : ℝ × EuclideanPoint m => p.1) (r, v)‖ *
      ‖iteratedFDeriv ℝ (i - k) (fun p : ℝ × EuclideanPoint m => p.2) (r, v)‖ ≤
      ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ((1 + |r|) * 2) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf k) (hg _) (norm_nonneg _) (by positivity))
      (by positivity)
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose] at hsum
  have h1 : (1 : ℝ) ≤ 1 + |r| := le_add_of_nonneg_right (abs_nonneg r)
  calc _ ≤ _ := h.trans hsum
    _ = 2 ^ i * (2 * (1 + |r|)) := by push_cast; ring
    _ ≤ 2 ^ i * (2 * (1 + |r|)) ^ i := by
        gcongr
        exact le_self_pow₀ (by linarith) (by omega)
    _ = (4 * (1 + |r|)) ^ i := by rw [← mul_pow]; ring

/-- **`Dⁿφ̃` through `Dⁱφ`, `i ≤ n`**: for `φ` supported in `|x| ≤ R` and `|v| = 1`,
`‖Dⁿφ̃(r, v)‖ ≤ n! M (4(1 + m|R|))ⁿ` when `‖Dⁱφ‖ ≤ M`, `i ≤ n`. -/
theorem norm_iteratedFDeriv_polar_le {φ : 𝓓(euclideanOpens m, ℝ)} {R : ℝ}
    (hR : tsupport φ ⊆ Metric.closedBall 0 R) (n : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M) (r : ℝ) {v : EuclideanPoint m}
    (hv : euclideanNorm v = 1) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanPoint m => φ (p.1 • p.2)) (r, v)‖ ≤
      Nat.factorial n * M * (4 * (1 + m * |R|)) ^ n := by
  have hv1 : ‖v‖ ≤ 1 := hv ▸ norm_le_euclideanNorm v
  have hcomp : (fun p : ℝ × EuclideanPoint m => φ (p.1 • p.2)) =
      φ ∘ fun p : ℝ × EuclideanPoint m => p.1 • p.2 := rfl
  have hD : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun p : ℝ × EuclideanPoint m => p.1 • p.2) (r, v)‖ ≤
        (4 * (1 + |r|)) ^ i := fun i hi _ => norm_iteratedFDeriv_smul_le_pow hv1 hi
  by_cases hrv : r • v ∈ tsupport φ
  · have hr : |r| ≤ m * |R| := by
      have h1 := euclideanNorm_le_natCast_mul_norm (r • v)
      rw [euclideanNorm_smul, hv, mul_one] at h1
      have h2 : ‖r • v‖ ≤ |R| := by
        have := hR hrv
        rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans (le_abs_self R)
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    rw [hcomp]
    refine (norm_iteratedFDeriv_comp_le φ.contDiff (contDiff_fst.smul contDiff_snd)
      (by exact_mod_cast le_top) (r, v) (fun i hi => hM i hi _) hD).trans ?_
    gcongr
  · have h0 : ∀ i, ‖iteratedFDeriv ℝ i φ (r • v)‖ ≤ 0 := fun i => by
      rw [norm_le_zero_iff]
      by_contra h
      exact hrv (support_iteratedFDeriv_subset i h)
    rw [hcomp]
    refine (norm_iteratedFDeriv_comp_le φ.contDiff (contDiff_fst.smul contDiff_snd)
      (by exact_mod_cast le_top) (r, v) (fun i _ => h0 i) hD).trans ?_
    simp only [mul_zero, zero_mul]
    positivity

/-- **A functional bounded through `V` is continuous** on `D(ℝ^m)`. -/
theorem continuous_of_isBoundedOnV {T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] F} (h : IsBoundedOnV T) :
    Continuous T := by
  refine continuous_of_bound T fun K hK _ => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨N, C, hC⟩ := h R
  refine ⟨N, C * (Nat.factorial N * (4 * (1 + m * |R|)) ^ N), fun φ hφ M hM0 hM => ?_⟩
  have hb := hC φ (hφ.trans hR) (Nat.factorial N * M * (4 * (1 + m * |R|)) ^ N) (by positivity)
    fun n hn r v hv => (norm_iteratedFDeriv_polar_le (hφ.trans hR) n hM0
      (fun i hi x => hM i (hi.trans hn) x) r hv).trans (by
        have h4 : (1 : ℝ) ≤ 4 * (1 + m * |R|) := by
          nlinarith [abs_nonneg R, Nat.cast_nonneg (α := ℝ) m]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hn) hM0)
          (pow_le_pow_right₀ h4 hn) (by positivity) (by positivity))
  calc ‖T φ‖ ≤ C * (Nat.factorial N * M * (4 * (1 + m * |R|)) ^ N) := hb
    _ = C * (Nat.factorial N * (4 * (1 + m * |R|)) ^ N) * M := by ring

/-! ## From `V` to `D(ℝ^m)` -/

/-- Every point is `rv` with `|v| = 1`, `m ≥ 1`. -/
theorem exists_eq_smul_euclideanNorm_eq_one (hm : 0 < m) (x : EuclideanPoint m) :
    ∃ (r : ℝ) (v : EuclideanPoint m), euclideanNorm v = 1 ∧ x = r • v := by
  by_cases hx : x = 0
  · exact ⟨0, standardBasisVector ⟨0, hm⟩, euclideanNorm_standardBasisVector _, by simp [hx]⟩
  · have hpos := euclideanNorm_pos_of_ne_zero hx
    refine ⟨euclideanNorm x, (euclideanNorm x)⁻¹ • x, ?_, ?_⟩
    · rw [euclideanNorm_smul, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- `Dʲ_vφ̃(s, v)(w) = sʲDʲφ(sv)(w)`. -/
theorem iteratedFDeriv_polar_inr {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) (s : ℝ)
    (v : EuclideanPoint m) (w : Fin j → EuclideanPoint m) :
    iteratedFDeriv ℝ j (fun p : ℝ × EuclideanPoint m => φ (p.1 • p.2)) (s, v)
        (fun i => ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint m) (w i)) =
      s ^ j * iteratedFDeriv ℝ j φ (s • v) w := by
  have hΦ : ContDiff ℝ ∞ (fun p : ℝ × EuclideanPoint m => φ (p.1 • p.2)) :=
    hφ.comp (contDiff_fst.smul contDiff_snd)
  have h1 := iteratedFDeriv_slice hΦ j s v
  have h2 : (fun y : EuclideanPoint m => φ (s • y)) =
      φ ∘ (s • ContinuousLinearMap.id ℝ (EuclideanPoint m)) := rfl
  have h3 := congrArg (fun A => A w) h1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h3
  rw [← h3, h2, ContinuousLinearMap.iteratedFDeriv_comp_right _ hφ _ (by exact_mod_cast le_top)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    smul_apply, ContinuousLinearMap.id_apply]
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- `s ↦ DⁿΦ(s, v)(u)` is smooth. -/
theorem contDiff_iteratedFDeriv_line_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (n : ℕ) (v : E) (u : Fin n → ℝ × E) :
    ContDiff ℝ ∞ (fun s : ℝ => iteratedFDeriv ℝ n Φ (s, v) u) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × E) ℝ u).contDiff.comp
    ((hΦ.iteratedFDeriv_right (by simp)).comp (contDiff_id.prodMk contDiff_const))

/-- `d/ds DⁿΦ(s, v)(u) = D^{n+1}Φ(s, v)((1, 0), u)`. -/
theorem hasDerivAt_iteratedFDeriv_line_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : ℝ × E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (n : ℕ) (v : E)
    (u : Fin n → ℝ × E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n Φ (s, v) u)
      (iteratedFDeriv ℝ (n + 1) Φ (s, v) (Fin.cons ((1 : ℝ), (0 : E)) u)) s := by
  have hline : HasDerivAt (fun s : ℝ => ((s, v) : ℝ × E)) ((1 : ℝ), (0 : E)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s v)
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n Φ) (s, v) :=
    (hΦ.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) _
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × E) ℝ u).hasFDerivAt
    |>.comp_hasDerivAt s (hd.hasFDerivAt.comp_hasDerivAt s hline)
  refine h.congr_deriv ?_
  rw [iteratedFDeriv_succ_apply_left]
  simp

/-- `|dᵏ/dsᵏ DⁿΦ(s, v)(u)| ≤ ‖D^{n+k}Φ(s, v)‖ ∏ ‖uᵢ‖`. -/
theorem norm_iteratedDeriv_iteratedFDeriv_line_apply_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : ℝ × E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (k n : ℕ) (v : E)
    (u : Fin n → ℝ × E) (s : ℝ) :
    ‖iteratedDeriv k (fun s : ℝ => iteratedFDeriv ℝ n Φ (s, v) u) s‖ ≤
      ‖iteratedFDeriv ℝ (n + k) Φ (s, v)‖ * ∏ i, ‖u i‖ := by
  induction k generalizing n with
  | zero =>
    rw [iteratedDeriv_zero, add_zero]
    exact (iteratedFDeriv ℝ n Φ (s, v)).le_opNorm u
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun s : ℝ => iteratedFDeriv ℝ n Φ (s, v) u) =
      fun s => iteratedFDeriv ℝ (n + 1) Φ (s, v) (Fin.cons ((1 : ℝ), (0 : E)) u) from
      funext fun s => (hasDerivAt_iteratedFDeriv_line_apply hΦ n v u s).deriv]
    refine (ih (n + 1) (Fin.cons ((1 : ℝ), (0 : E)) u)).trans (le_of_eq ?_)
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, Prod.norm_mk, norm_one, norm_zero]
    rw [max_eq_left zero_le_one, one_mul, Nat.add_right_comm, add_assoc]

/-- **`‖Dʲφ(x)‖ ≤ max_{n ≤ 2j} sup ‖Dⁿφ̃‖`** (`m ≥ 1`). -/
theorem norm_iteratedFDeriv_le_of_polar (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (j : ℕ) {M : ℝ}
    (hM : ∀ n ≤ 2 * j, ∀ (r : ℝ) (v : EuclideanPoint m), euclideanNorm v = 1 →
      ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanPoint m => φ (p.1 • p.2)) (r, v)‖ ≤ M)
    (x : EuclideanPoint m) : ‖iteratedFDeriv ℝ j φ x‖ ≤ M := by
  set Φ : ℝ × EuclideanPoint m → ℝ := fun p => φ (p.1 • p.2) with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := hφ.comp (contDiff_fst.smul contDiff_snd)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0 _
    (euclideanNorm_standardBasisVector ⟨0, hm⟩))
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨r, v, hv, rfl⟩ := exists_eq_smul_euclideanNorm_eq_one hm x
    simpa [norm_iteratedFDeriv_zero, hΦdef] using hM 0 le_rfl r v hv
  -- the bound off the origin
  have hoff : ∀ x : EuclideanPoint m, x ≠ 0 → ‖iteratedFDeriv ℝ j φ x‖ ≤ M := by
    intro x hx
    have hr := euclideanNorm_pos_of_ne_zero hx
    set r := euclideanNorm x
    set v := r⁻¹ • x
    have hv : euclideanNorm v = 1 := by
      rw [euclideanNorm_smul, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
    have hxv : x = r • v := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    refine ContinuousMultilinearMap.opNorm_le_bound hM0 fun w => ?_
    -- `F(s) = Dʲφ̃(s, v)((0, w))`
    set w' : Fin j → ℝ × EuclideanPoint m :=
      fun i => ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint m) (w i)
    set Fn : ℝ → ℝ := fun s => iteratedFDeriv ℝ j Φ (s, v) w'
    set g : ℝ → ℝ := fun s => iteratedFDeriv ℝ j φ (s • v) w
    have hFg : Fn = fun s => s ^ j * g s := funext fun s => iteratedFDeriv_polar_inr hφ j s v w
    have hFn : ContDiff ℝ ∞ Fn := contDiff_iteratedFDeriv_line_apply hΦ j v w'
    have hg : ContDiff ℝ ∞ g := by
      have : ContDiff ℝ ∞ (fun s : ℝ => iteratedFDeriv ℝ j φ (s • v)) :=
        (hφ.iteratedFDeriv_right (by simp)).comp (contDiff_id.smul contDiff_const)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => EuclideanPoint m) ℝ w).contDiff.comp
        this
    -- the derivatives of `F` below order `j` vanish at `0`
    have hvan : ∀ k < j, iteratedDeriv k Fn 0 = 0 := fun k hk => by
      rw [hFg, show (fun s => s ^ j * g s) = (fun s : ℝ => s ^ j) * g from rfl,
        iteratedDeriv_mul (f := fun s : ℝ => s ^ j) (g := g) (by fun_prop)
          (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i ≠ j := by have := Finset.mem_range.1 hi; omega
      rw [iteratedDeriv_fun_pow_zero]
      simp [hij]
    -- the `j`-th derivative of `F` is bounded by `M ∏ ‖wᵢ‖`
    have hbd : ∀ s, ‖iteratedDeriv j Fn s‖ ≤ M * ∏ i, ‖w i‖ := fun s => by
      refine (norm_iteratedDeriv_iteratedFDeriv_line_apply_le hΦ j j v w' s).trans ?_
      have hw' : ∏ i, ‖w' i‖ = ∏ i, ‖w i‖ := Finset.prod_congr rfl fun i _ => by simp [w']
      rw [hw']
      exact mul_le_mul_of_nonneg_right (hM (j + j) (by omega) s v hv)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    -- Taylor's formula on `[0, r]`
    have htay := taylor_mean_remainder_bound (f := Fn) (a := 0) (b := r) (x := r) (n := j - 1)
      (C := M * ∏ i, ‖w i‖)
      (hFn.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))
      (right_mem_Icc.2 hr.le) fun y hy => by
        rw [Nat.sub_add_cancel hj, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hr)
          (hFn.contDiffAt.of_le (by exact_mod_cast le_top)) hy]
        exact hbd y
    have htw : taylorWithinEval Fn (j - 1) (Icc 0 r) 0 r = 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' : k < j := by have := Finset.mem_range.1 hk; omega
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hr)
        (hFn.contDiffAt.of_le (by exact_mod_cast le_top)) (left_mem_Icc.2 hr.le), hvan k hk',
        smul_zero]
    rw [htw, sub_zero, Nat.sub_add_cancel hj, sub_zero] at htay
    have hFr : Fn r = r ^ j * g r := by rw [hFg]
    rw [hFr, norm_mul, norm_pow, Real.norm_of_nonneg hr.le] at htay
    have hrj : 0 < r ^ j := pow_pos hr j
    have hfac : (1 : ℝ) ≤ (j - 1).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    have hC0 : 0 ≤ M * ∏ i, ‖w i‖ := mul_nonneg hM0 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hg' : ‖g r‖ ≤ M * ∏ i, ‖w i‖ := by
      have h1 : r ^ j * ‖g r‖ ≤ (M * ∏ i, ‖w i‖) * r ^ j := by
        refine htay.trans ?_
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hC0 hrj.le]
      nlinarith
    rw [hxv]
    exact hg'
  -- at the origin by continuity
  by_cases hx : x = 0
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hcl : IsClosed {y : EuclideanPoint m | ‖iteratedFDeriv ℝ j φ y‖ ≤ M} :=
      isClosed_le ((hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm)
        continuous_const
    have hsub : ({0}ᶜ : Set (EuclideanPoint m)) ⊆ {y | ‖iteratedFDeriv ℝ j φ y‖ ≤ M} :=
      fun y hy => hoff y hy
    have := hcl.closure_subset_iff.2 hsub
    rw [(dense_compl_singleton (0 : EuclideanPoint m)).closure_eq] at this
    exact this (mem_univ x)
  · exact hoff x hx

/-- **A continuous functional on `D(ℝ^m)` is bounded through `V`** (`m ≥ 1`). -/
theorem IsBoundedOnV.of_continuous (hm : 0 < m) {T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] F}
    (hT : Continuous T) : IsBoundedOnV T := by
  intro R
  obtain ⟨N, C, -, hC⟩ := exists_bound_of_continuous T hT (isCompact_closedBall 0 R)
    (subset_univ _)
  exact ⟨2 * N, C, fun φ hφ M hM0 hM => hC φ hφ M hM0 fun j hj x =>
    norm_iteratedFDeriv_le_of_polar hm φ.contDiff j (fun n hn r v hv =>
      hM n (hn.trans (by omega)) r v hv) x⟩

/-- **The topology of `D(ℝ^m)` through `V`** [Bra18, §1, p. 3]: a linear functional on `D(ℝ^m)` is
continuous if and only if it is bounded through `V` (`m ≥ 1`). -/
theorem isBoundedOnV_iff_continuous (hm : 0 < m) {T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] F} :
    IsBoundedOnV T ↔ Continuous T :=
  ⟨continuous_of_isBoundedOnV, IsBoundedOnV.of_continuous hm⟩

end ClassicalAnalysis
