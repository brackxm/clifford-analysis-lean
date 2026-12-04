/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.Polar
public import ClassicalAnalysis.PotentialTheory.CauchyKernelCoefficient

/-!
# Derivatives of `x^α |x|^{−s}` and the constant `C(m, r)`

[BPdom, Lemmas 2.3–2.4], Clifford-free. A finite list `L` of pairs `(α, c)`, `α` a multi-index on
`ℝ^d` and `c` a vector of a normed space `V`, stands for `x ↦ ∑ x^α |x|^{−s} c`
(`radialTermSum`). Off the origin

`∂ⱼ (x^α |x|^{−s}) = (αⱼ x^{α−eⱼ} |x|² − s x^{α+eⱼ}) |x|^{−s−2}
  = ∑ᵢ αⱼ x^{α−eⱼ+2eᵢ} |x|^{−s−2} − s x^{α+eⱼ} |x|^{−s−2}`,

so the partial derivative of such a sum is again one, with `s + 2` and the list
`radialTermStep j s L` (`fderiv_radialTermSum`). If every term with `c ≠ 0` has degree `D`, the
new terms have degree `D + 1` and the coefficient sum `N(L) = ∑ |c|` grows at most by the factor
`dD + s` (`radialTermNorm_radialTermStep_le`); and `|∑ x^α |x|^{−s} c| ≤ N(L) |x|^{D−s}`
(`norm_radialTermSum_le`). For the Cauchy kernel `x̄ |x|^{−(m+1)}` of `ℝ^{m+1}`, `d = m + 1`,
`D = r + 1`, `s = m + 1 + 2r`, the factor is `(m + 3)(r + 1) + (m − 1)`, which is how the constant

`C(m, r) = (m + 1)(2m + 2)(3m + 5) ⋯ ((m + 3) r + (m − 1))` (`kernelDerivConstant`)

of [BPdom, Lemma 2.3] arises (`CliffordAnalysis/FunctionTheory/CK/CKKernelDerivatives.lean`).
**[BPdom, Lemma 2.4]**: `∑_r C(m, r) (mʳ/r!) (|x|/R)ʳ` converges normally in
`B(0, R/(m(m + 3)))` (`exists_summable_kernelDerivConstant_series`), by the ratio test.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace ClassicalAnalysis

/-! ## The constant `C(m, r)` and Lemma 2.4 -/

/-- **The constant `C(m, r)`** [BPdom, Lemma 2.3, p. 4]:
`(m + 1)[(2m + 2)(3m + 5) ⋯ ((m + 3) r + (m − 1))]`. -/
def kernelDerivConstant (m r : ℕ) : ℝ :=
  ((m : ℝ) + 1) * ∏ j ∈ Finset.range r, (((m : ℝ) + 3) * ((j : ℝ) + 1) + ((m : ℝ) - 1))

theorem kernelDerivConstant_zero (m : ℕ) : kernelDerivConstant m 0 = (m : ℝ) + 1 := by
  simp [kernelDerivConstant]

theorem kernelDerivConstant_succ (m r : ℕ) :
    kernelDerivConstant m (r + 1) =
      kernelDerivConstant m r * (((m : ℝ) + 3) * ((r : ℝ) + 1) + ((m : ℝ) - 1)) := by
  simp only [kernelDerivConstant, Finset.prod_range_succ]
  ring

theorem kernelDerivFactor_pos (m j : ℕ) : 0 < ((m : ℝ) + 3) * ((j : ℝ) + 1) + ((m : ℝ) - 1) := by
  have h1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem kernelDerivConstant_pos (m r : ℕ) : 0 < kernelDerivConstant m r := by
  refine mul_pos (by positivity) (Finset.prod_pos fun j _ => kernelDerivFactor_pos m j)

/-- The ratio of consecutive terms of `C(m, r) mʳ/r! tʳ`. -/
theorem tendsto_kernelDerivConstant_ratio (m : ℕ) :
    Tendsto (fun r : ℕ => (((m : ℝ) + 3) * ((r : ℝ) + 1) + ((m : ℝ) - 1)) / ((r : ℝ) + 1))
      atTop (𝓝 ((m : ℝ) + 3)) := by
  have h : (fun r : ℕ => (((m : ℝ) + 3) * ((r : ℝ) + 1) + ((m : ℝ) - 1)) / ((r : ℝ) + 1)) =
      fun r : ℕ => ((m : ℝ) + 3) + ((m : ℝ) - 1) * (1 / ((r : ℝ) + 1)) := by
    funext r
    have : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [h]
  have h0 : Tendsto (fun r : ℕ => 1 / ((r : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (h0.const_mul ((m : ℝ) - 1)).const_add ((m : ℝ) + 3)

/-- The numerical series `∑ C(m, r) (mʳ/r!) tʳ` converges for `0 ≤ t < 1/(m(m + 3))`. -/
theorem summable_kernelDerivConstant_series {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (htm : t < 1 / ((m : ℝ) * ((m : ℝ) + 3))) :
    Summable fun r : ℕ => kernelDerivConstant m r * ((m : ℝ) ^ r / r.factorial) * t ^ r := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : ∀ r : ℕ, 0 < kernelDerivConstant m r * ((m : ℝ) ^ r / r.factorial) * t ^ r :=
    fun r => by have := kernelDerivConstant_pos m r; positivity
  have hl : ((m : ℝ) + 3) * ((m : ℝ) * t) < 1 := by
    have h3 : 0 < (m : ℝ) * ((m : ℝ) + 3) := by positivity
    rw [lt_div_iff₀ h3] at htm
    nlinarith
  refine summable_of_ratio_test_tendsto_lt_one hl
    (Eventually.of_forall fun r => (hpos r).ne') ?_
  have hratio : ∀ r : ℕ,
      ‖kernelDerivConstant m (r + 1) * ((m : ℝ) ^ (r + 1) / (r + 1).factorial) * t ^ (r + 1)‖ /
        ‖kernelDerivConstant m r * ((m : ℝ) ^ r / r.factorial) * t ^ r‖ =
      (((m : ℝ) + 3) * ((r : ℝ) + 1) + ((m : ℝ) - 1)) / ((r : ℝ) + 1) * ((m : ℝ) * t) := by
    intro r
    rw [Real.norm_of_nonneg (hpos _).le, Real.norm_of_nonneg (hpos _).le,
      kernelDerivConstant_succ, Nat.factorial_succ, Nat.cast_mul]
    have h1 := (kernelDerivConstant_pos m r).ne'
    have h2 : (r.factorial : ℝ) ≠ 0 := by positivity
    have h3 : (m : ℝ) ≠ 0 := by positivity
    have h4 : t ≠ 0 := ht.ne'
    have h5 : ((r : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  simp_rw [hratio]
  exact (tendsto_kernelDerivConstant_ratio m).mul_const _

/-- **[BPdom, Lemma 2.4], p. 4**: for `R > 0` the series `∑_r C(m, r) (mʳ/r!) (|x|/R)ʳ` converges
normally in `B̊(0, R_m)`, `R_m = R/(m(m + 3))`: on each compact `K ⊆ B̊(0, R_m)` its terms have a
summable bound. -/
theorem exists_summable_kernelDerivConstant_series {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {K : Set (EuclideanPoint (m + 1))} (hK : IsCompact K)
    (hKB : K ⊆ euclideanBall 0 (R / ((m : ℝ) * ((m : ℝ) + 3)))) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ r, ∀ x ∈ K,
      |kernelDerivConstant m r * ((m : ℝ) ^ r / r.factorial) * (euclideanNorm x / R) ^ r| ≤
        M r := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set Rm := R / ((m : ℝ) * ((m : ℝ) + 3)) with hRm
  have hRm0 : 0 < Rm := by positivity
  obtain ⟨ρ, hρ0, hρ, hKρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < Rm ∧ ∀ x ∈ K, euclideanNorm x ≤ ρ := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨Rm / 2, by positivity, by linarith, by simp [he]⟩
    obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne continuous_euclideanNorm.continuousOn
    have hx₀B : euclideanNorm x₀ < Rm := by
      have := hKB hx₀
      simpa [euclideanBall] using this
    refine ⟨(euclideanNorm x₀ + Rm) / 2, by linarith [euclideanNorm_nonneg x₀], by linarith,
      fun x hx => ?_⟩
    have : euclideanNorm x ≤ euclideanNorm x₀ := hmax hx
    linarith
  have ht : ρ / R < 1 / ((m : ℝ) * ((m : ℝ) + 3)) := by
    rw [div_lt_iff₀ hR]; rw [hRm, div_eq_mul_inv] at hρ
    calc ρ < R * ((m : ℝ) * ((m : ℝ) + 3))⁻¹ := hρ
      _ = 1 / ((m : ℝ) * ((m : ℝ) + 3)) * R := by ring
  refine ⟨_, summable_kernelDerivConstant_series hm (div_pos hρ0 hR) ht, fun r x hx => ?_⟩
  have hC := (kernelDerivConstant_pos m r).le
  have h1 : 0 ≤ euclideanNorm x / R := div_nonneg (euclideanNorm_nonneg x) hR.le
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exact hKρ x hx

/-! ## Sums of terms `x^α |x|^{−s} c` -/

/-- `x^{eᵢ} = xᵢ`. -/
theorem prodPow_pi_single {d : ℕ} (i : Fin d) (x : EuclideanPoint d) :
    (∏ q, x q ^ (Pi.single i 1 : Fin d → ℕ) q) = x i := by
  classical
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `∑_{(α, c) ∈ L} x^α |x|^{−s} c`, `|x|^{−s}` written `(|x|²)^{−s/2}`. -/
def radialTermSum (L : List ((Fin d → ℕ) × V)) (s : ℕ) (x : EuclideanPoint d) : V :=
  (L.map fun t => ((∏ q, x q ^ t.1 q) * euclideanNormSq x ^ (-(s : ℝ) / 2)) • t.2).sum

/-- The coefficient sum `N(L) = ∑ |c|`. -/
def radialTermNorm (L : List ((Fin d → ℕ) × V)) : ℝ :=
  (L.map fun t => ‖t.2‖).sum

/-- The list of `∂ⱼ`: each `(α, c)` gives `(α − eⱼ + 2eᵢ, αⱼ c)`, `i = 1, …, d`, and
`(α + eⱼ, −s c)`. -/
def radialTermStep (j : Fin d) (s : ℕ) (L : List ((Fin d → ℕ) × V)) :
    List ((Fin d → ℕ) × V) :=
  L.flatMap fun t => (List.finRange d).map (fun i =>
    (t.1 - (Pi.single j 1 : Fin d → ℕ) + (Pi.single i 2 : Fin d → ℕ), ((t.1 j : ℕ) : ℝ) • t.2)) ++
      [(t.1 + (Pi.single j 1 : Fin d → ℕ), (-(s : ℝ)) • t.2)]

omit [NormedSpace ℝ V] in
theorem radialTermNorm_cons (t : (Fin d → ℕ) × V) (L : List ((Fin d → ℕ) × V)) :
    radialTermNorm (t :: L) = ‖t.2‖ + radialTermNorm L := by
  simp [radialTermNorm]

omit [NormedSpace ℝ V] in
theorem radialTermNorm_append (L L' : List ((Fin d → ℕ) × V)) :
    radialTermNorm (L ++ L') = radialTermNorm L + radialTermNorm L' := by
  simp [radialTermNorm]

@[simp] theorem radialTermSum_nil (s : ℕ) (x : EuclideanPoint d) :
    radialTermSum ([] : List ((Fin d → ℕ) × V)) s x = 0 := rfl

theorem radialTermSum_cons (t : (Fin d → ℕ) × V) (L : List ((Fin d → ℕ) × V)) (s : ℕ)
    (x : EuclideanPoint d) :
    radialTermSum (t :: L) s x =
      ((∏ q, x q ^ t.1 q) * euclideanNormSq x ^ (-(s : ℝ) / 2)) • t.2 + radialTermSum L s x := by
  simp [radialTermSum]

theorem radialTermSum_append (L L' : List ((Fin d → ℕ) × V)) (s : ℕ) (x : EuclideanPoint d) :
    radialTermSum (L ++ L') s x = radialTermSum L s x + radialTermSum L' s x := by
  simp [radialTermSum]

/-- The monomial along the `j`-th coordinate line: `x^α = t^{αⱼ} ∏_{i ≠ j} xᵢ^{αᵢ}`. -/
theorem prodPow_update (α : Fin d → ℕ) (x : EuclideanPoint d) (j : Fin d) (t : ℝ) :
    (∏ q, (Function.update x j t) q ^ α q) =
      t ^ α j * ∏ i ∈ Finset.univ.erase j, x i ^ α i := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem prodPow_sub_single (α : Fin d → ℕ) (x : EuclideanPoint d) (j : Fin d) :
    ((α j : ℕ) : ℝ) * (∏ q, x q ^ (α - (Pi.single j 1 : Fin d → ℕ)) q) =
      ((α j : ℕ) : ℝ) * (x j ^ (α j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ α i) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 2
  · simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]

theorem prodPow_add_single (α : Fin d → ℕ) (x : EuclideanPoint d) (j : Fin d) :
    (∏ q, x q ^ (α + (Pi.single j 1 : Fin d → ℕ)) q) = x j * (∏ q, x q ^ α q) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => x i ^ α i) (Finset.mem_univ j)]
  have h : ∏ i ∈ Finset.univ.erase j, x i ^ (α + (Pi.single j 1 : Fin d → ℕ)) i =
      ∏ i ∈ Finset.univ.erase j, x i ^ α i :=
    Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  rw [h]
  simp only [Pi.add_apply, Pi.single_eq_same, pow_succ]
  ring

theorem prodPow_add_single_two (α : Fin d → ℕ) (x : EuclideanPoint d) (i : Fin d) :
    (∏ q, x q ^ (α + (Pi.single i 2 : Fin d → ℕ)) q) = x i ^ 2 * (∏ q, x q ^ α q) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => x k ^ α k) (Finset.mem_univ i)]
  have h : ∏ k ∈ Finset.univ.erase i, x k ^ (α + (Pi.single i 2 : Fin d → ℕ)) k =
      ∏ k ∈ Finset.univ.erase i, x k ^ α k :=
    Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  rw [h]
  simp only [Pi.add_apply, Pi.single_eq_same, pow_add]
  ring

theorem contDiff_prodPow (α : Fin d → ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : EuclideanPoint d => ∏ q, x q ^ α q) := by
  exact contDiff_prod fun i _ => by fun_prop

/-- One term `x^α |x|^{−s}` is smooth off the origin. -/
theorem contDiffAt_radialTerm (α : Fin d → ℕ) (s : ℕ) {x : EuclideanPoint d} (hx : x ≠ 0)
    {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fun y => (∏ q, y q ^ α q) * euclideanNormSq y ^ (-(s : ℝ) / 2)) x :=
  (contDiff_prodPow α).contDiffAt.mul
    (contDiff_euclideanNormSq.contDiffAt.rpow_const_of_ne (euclideanNormSq_ne_zero hx))

/-- The derivative of one term along the `j`-th coordinate line. -/
theorem hasDerivAt_radialTerm_update (α : Fin d → ℕ) (s : ℕ) {x : EuclideanPoint d}
    (hx : x ≠ 0) (j : Fin d) :
    HasDerivAt (fun t : ℝ => (∏ q, (Function.update x j t) q ^ α q) *
        euclideanNormSq (Function.update x j t) ^ (-(s : ℝ) / 2))
      (((α j : ℕ) : ℝ) * (∏ q, x q ^ (α - (Pi.single j 1 : Fin d → ℕ)) q) * euclideanNormSq x ^ (-(s : ℝ) / 2) -
        (s : ℝ) * (∏ q, x q ^ (α + (Pi.single j 1 : Fin d → ℕ)) q) *
          euclideanNormSq x ^ (-((s + 2 : ℕ) : ℝ) / 2)) (x j) := by
  classical
  have hρ := (hasDerivAt_euclideanNormSq_update x j).rpow_const (p := -(s : ℝ) / 2)
    (Or.inl (by rw [Function.update_eq_self]; exact euclideanNormSq_ne_zero hx))
  have hm : HasDerivAt (fun t : ℝ => (∏ q, (Function.update x j t) q ^ α q))
      (((α j : ℕ) : ℝ) * x j ^ (α j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ α i) (x j) := by
    simp_rw [prodPow_update]
    exact (hasDerivAt_pow (α j) (x j)).mul_const _
  have h := hm.mul hρ
  simp only [Function.update_eq_self] at h
  convert h using 1
  have hq := euclideanNormSq_ne_zero hx
  have hq0 := euclideanNormSq_pos hx
  rw [prodPow_sub_single, prodPow_add_single,
    show (-((s + 2 : ℕ) : ℝ) / 2) = (-(s : ℝ) / 2 - 1) by push_cast; ring]
  have hmono : (∏ q, x q ^ α q) = x j ^ α j * ∏ i ∈ Finset.univ.erase j, x i ^ α i := by
    have := prodPow_update α x j (x j)
    rwa [Function.update_eq_self] at this
  rw [hmono]
  ring

/-- `∂ⱼ (x^α |x|^{−s})` off the origin. -/
theorem fderiv_radialTerm (α : Fin d → ℕ) (s : ℕ) {x : EuclideanPoint d} (hx : x ≠ 0)
    (j : Fin d) :
    fderiv ℝ (fun y => (∏ q, y q ^ α q) * euclideanNormSq y ^ (-(s : ℝ) / 2)) x
        (standardBasisVector j) =
      ((α j : ℕ) : ℝ) * (∏ q, x q ^ (α - (Pi.single j 1 : Fin d → ℕ)) q) * euclideanNormSq x ^ (-(s : ℝ) / 2) -
        (s : ℝ) * (∏ q, x q ^ (α + (Pi.single j 1 : Fin d → ℕ)) q) *
          euclideanNormSq x ^ (-((s + 2 : ℕ) : ℝ) / 2) := by
  have hd : DifferentiableAt ℝ
      (fun y => (∏ q, y q ^ α q) * euclideanNormSq y ^ (-(s : ℝ) / 2)) x :=
    (contDiffAt_radialTerm α s hx (k := 1)).differentiableAt one_ne_zero
  have hd' : HasFDerivAt (fun y => (∏ q, y q ^ α q) * euclideanNormSq y ^ (-(s : ℝ) / 2))
      (fderiv ℝ (fun y => (∏ q, y q ^ α q) * euclideanNormSq y ^ (-(s : ℝ) / 2)) x)
      (Function.update x j (x j)) := by
    rw [Function.update_eq_self]; exact hd.hasFDerivAt
  have hl := hd'.comp_hasDerivAt (x j) (hasDerivAt_pi.2 fun k =>
    hasDerivAt_update_apply x j k)
  simp only [Function.comp_def] at hl
  exact hl.unique (hasDerivAt_radialTerm_update α s hx j)

/-- The first factor rewritten with `|x|² = ∑ᵢ xᵢ²`. -/
theorem radialTerm_sub_single_eq (α : Fin d → ℕ) (s : ℕ) {x : EuclideanPoint d} (hx : x ≠ 0)
    (j : Fin d) :
    ((α j : ℕ) : ℝ) * (∏ q, x q ^ (α - (Pi.single j 1 : Fin d → ℕ)) q) * euclideanNormSq x ^ (-(s : ℝ) / 2) =
      ∑ i, (∏ q, x q ^ (α - (Pi.single j 1 : Fin d → ℕ) + (Pi.single i 2 : Fin d → ℕ)) q) * ((α j : ℕ) : ℝ) *
        euclideanNormSq x ^ (-((s + 2 : ℕ) : ℝ) / 2) := by
  have hq0 := euclideanNormSq_pos hx
  set Q := euclideanNormSq x ^ (-((s + 2 : ℕ) : ℝ) / 2) with hQ
  have hpow : euclideanNormSq x ^ (-(s : ℝ) / 2) = (∑ i, x i ^ 2) * Q := by
    rw [hQ, show (-((s + 2 : ℕ) : ℝ) / 2) = (-(s : ℝ) / 2) - 1 by push_cast; ring,
      Real.rpow_sub hq0, Real.rpow_one, ← euclideanNormSq]
    field_simp
  simp only [prodPow_add_single_two]
  rw [hpow, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A sum of terms is smooth off the origin. -/
theorem contDiffAt_radialTermSum (L : List ((Fin d → ℕ) × V)) (s : ℕ) {x : EuclideanPoint d}
    (hx : x ≠ 0) {k : WithTop ℕ∞} : ContDiffAt ℝ k (radialTermSum L s) x := by
  induction L with
  | nil =>
    have h0 : radialTermSum ([] : List ((Fin d → ℕ) × V)) s = fun _ => 0 := funext fun _ => rfl
    rw [h0]; exact contDiffAt_const
  | cons u L ih =>
    have := ((contDiffAt_radialTerm u.1 s hx (k := k)).smul
      (contDiffAt_const (c := u.2))).add ih
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact radialTermSum_cons u L s y

/-- **`∂ⱼ` of a sum of terms** off the origin: the sum of `radialTermStep j s L`, with `s + 2`. -/
theorem fderiv_radialTermSum (L : List ((Fin d → ℕ) × V)) (s : ℕ) {x : EuclideanPoint d}
    (hx : x ≠ 0) (j : Fin d) :
    fderiv ℝ (radialTermSum L s) x (standardBasisVector j) =
      radialTermSum (radialTermStep j s L) (s + 2) x := by
  induction L with
  | nil =>
    have h0 : radialTermSum ([] : List ((Fin d → ℕ) × V)) s = fun _ => 0 := funext fun _ => rfl
    rw [h0]
    simp [radialTermStep, radialTermSum]
  | cons t L ih =>
    have hd1 : DifferentiableAt ℝ (fun y =>
        ((∏ q, y q ^ t.1 q) * euclideanNormSq y ^ (-(s : ℝ) / 2)) • t.2) x :=
      ((contDiffAt_radialTerm t.1 s hx (k := 1)).differentiableAt one_ne_zero).smul_const _
    have hd2 : DifferentiableAt ℝ (radialTermSum L s) x :=
      (contDiffAt_radialTermSum L s hx (k := 1)).differentiableAt one_ne_zero
    have hfun : radialTermSum (t :: L) s = fun y =>
        ((∏ q, y q ^ t.1 q) * euclideanNormSq y ^ (-(s : ℝ) / 2)) • t.2 + radialTermSum L s y :=
      funext fun y => radialTermSum_cons t L s y
    rw [hfun, fderiv_fun_add hd1 hd2, add_apply, ih,
      fderiv_smul_const ((contDiffAt_radialTerm t.1 s hx (k := 1)).differentiableAt
        one_ne_zero), ContinuousLinearMap.smulRight_apply, fderiv_radialTerm t.1 s hx j]
    have hstep : radialTermStep j s (t :: L) =
        ((List.finRange d).map (fun i =>
          (t.1 - (Pi.single j 1 : Fin d → ℕ) + (Pi.single i 2 : Fin d → ℕ), ((t.1 j : ℕ) : ℝ) • t.2)) ++
          [(t.1 + (Pi.single j 1 : Fin d → ℕ), (-(s : ℝ)) • t.2)]) ++ radialTermStep j s L := by
      simp [radialTermStep]
    rw [hstep, radialTermSum_append, radialTermSum_append, radialTermSum_cons, radialTermSum_nil,
      add_zero]
    congr 1
    rw [sub_smul, radialTerm_sub_single_eq t.1 s hx j, Finset.sum_smul, sub_eq_add_neg]
    congr 1
    · simp only [radialTermSum, List.map_map, Function.comp_def, smul_smul]
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      ring
    · rw [smul_smul, ← neg_smul]
      congr 1
      ring

/-- The terms of `radialTermStep` in terms of those of `L`. -/
theorem mem_radialTermStep {j : Fin d} {s : ℕ} {L : List ((Fin d → ℕ) × V)}
    {u : (Fin d → ℕ) × V} (hu : u ∈ radialTermStep j s L) :
    ∃ t ∈ L, (∃ i, u = (t.1 - (Pi.single j 1 : Fin d → ℕ) + (Pi.single i 2 : Fin d → ℕ), ((t.1 j : ℕ) : ℝ) • t.2)) ∨
      u = (t.1 + (Pi.single j 1 : Fin d → ℕ), (-(s : ℝ)) • t.2) := by
  simp only [radialTermStep, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, List.mem_singleton] at hu
  obtain ⟨t, ht, h⟩ := hu
  refine ⟨t, ht, ?_⟩
  rcases h with ⟨i, rfl⟩ | rfl
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr rfl

/-- **The degree invariant**: if every term with `c ≠ 0` has degree `D`, every term of the step
with `c ≠ 0` has degree `D + 1`. -/
theorem radialTermStep_degree {j : Fin d} {s D : ℕ} {L : List ((Fin d → ℕ) × V)}
    (hL : ∀ t ∈ L, t.2 ≠ 0 → ∑ i, t.1 i = D) :
    ∀ u ∈ radialTermStep j s L, u.2 ≠ 0 → ∑ i, u.1 i = D + 1 := by
  intro u hu hu0
  obtain ⟨t, ht, ⟨i, rfl⟩ | rfl⟩ := mem_radialTermStep hu
  · have hj : t.1 j ≠ 0 := fun h => hu0 (by simp [h])
    have ht0 : t.2 ≠ 0 := fun h => hu0 (by simp [h])
    have hD := hL t ht ht0
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib]
    have h1 : ∑ k, (t.1 k - (Pi.single j 1 : Fin d → ℕ) k) = D - 1 := by
      rw [← hD]
      have := Finset.sum_tsub_distrib (s := Finset.univ) (f := t.1)
        (g := (Pi.single j 1 : Fin d → ℕ))
        (fun k _ => by
          by_cases hk : k = j
          · subst hk; simp; omega
          · simp [hk])
      rw [this]
      simp
    rw [h1]
    simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true]
    have : 1 ≤ D := by
      rw [← hD]; exact (Nat.one_le_iff_ne_zero.2 hj).trans
        (Finset.single_le_sum (f := t.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    omega
  · have ht0 : t.2 ≠ 0 := fun h => hu0 (by simp [h])
    simp only [Pi.add_apply, Finset.sum_add_distrib, hL t ht ht0]
    simp

/-- **The coefficient sum of the step**: `N(step) ≤ (dD + s) N(L)` under the degree invariant. -/
theorem radialTermNorm_radialTermStep_le {j : Fin d} {s D : ℕ} {L : List ((Fin d → ℕ) × V)}
    (hL : ∀ t ∈ L, t.2 ≠ 0 → ∑ i, t.1 i = D) :
    radialTermNorm (radialTermStep j s L) ≤ ((d : ℝ) * D + s) * radialTermNorm L := by
  induction L with
  | nil => simp [radialTermStep, radialTermNorm]
  | cons t L ih =>
    have hstep : radialTermStep j s (t :: L) =
        ((List.finRange d).map (fun i =>
          (t.1 - (Pi.single j 1 : Fin d → ℕ) + (Pi.single i 2 : Fin d → ℕ), ((t.1 j : ℕ) : ℝ) • t.2)) ++
          [(t.1 + (Pi.single j 1 : Fin d → ℕ), (-(s : ℝ)) • t.2)]) ++ radialTermStep j s L := by
      simp [radialTermStep]
    rw [hstep, radialTermNorm_append, radialTermNorm_append, radialTermNorm_cons,
      radialTermNorm_cons]
    have hrest := ih fun u hu => hL u (List.mem_cons_of_mem t hu)
    have hfirst : radialTermNorm ((List.finRange d).map (fun i =>
          (t.1 - (Pi.single j 1 : Fin d → ℕ) + (Pi.single i 2 : Fin d → ℕ), ((t.1 j : ℕ) : ℝ) • t.2))) =
        (d : ℝ) * (((t.1 j : ℕ) : ℝ) * ‖t.2‖) := by
      simp only [radialTermNorm, List.map_map, Function.comp_def]
      rw [← Fin.sum_univ_def]
      simp [norm_smul]
    have hj : ((t.1 j : ℕ) : ℝ) * ‖t.2‖ ≤ (D : ℝ) * ‖t.2‖ := by
      by_cases h0 : t.2 = 0
      · simp [h0]
      · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← hL t (List.mem_cons_self) h0]
        exact_mod_cast Finset.single_le_sum (f := t.1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
    rw [hfirst]
    simp only [radialTermNorm, List.map_nil, List.sum_nil, norm_smul, norm_neg,
      Real.norm_natCast, add_zero]
    simp only [radialTermNorm] at hrest
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [norm_nonneg t.2]

/-- `|x^α| ≤ |x|^{|α|}`. -/
theorem abs_prodPow_le (α : Fin d → ℕ) (x : EuclideanPoint d) :
    |(∏ q, x q ^ α q)| ≤ euclideanNorm x ^ (∑ i, α i) := by
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_euclideanNorm x i) _

/-- **The bound** `|∑ x^α |x|^{−s} c| ≤ N(L) |x|^{D−s}` off the origin, `D ≤ s`, when every term
with `c ≠ 0` has degree `D`. -/
theorem norm_radialTermSum_le {L : List ((Fin d → ℕ) × V)} {s D : ℕ} (hDs : D ≤ s)
    (hL : ∀ t ∈ L, t.2 ≠ 0 → ∑ i, t.1 i = D) {x : EuclideanPoint d} (hx : x ≠ 0) :
    ‖radialTermSum L s x‖ ≤ radialTermNorm L * (euclideanNorm x ^ (s - D))⁻¹ := by
  have hN := euclideanNorm_pos_of_ne_zero hx
  have hterm : ∀ t ∈ L,
      ‖((∏ q, x q ^ t.1 q) * euclideanNormSq x ^ (-(s : ℝ) / 2)) • t.2‖ ≤
        ‖t.2‖ * (euclideanNorm x ^ (s - D))⁻¹ := by
    intro t ht
    by_cases h0 : t.2 = 0
    · simp [h0]
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [euclideanNormSq_rpow_neg_natCast_div_two, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (euclideanNorm x ^ s)⁻¹)]
    calc |(∏ q, x q ^ t.1 q)| * (euclideanNorm x ^ s)⁻¹
        ≤ euclideanNorm x ^ D * (euclideanNorm x ^ s)⁻¹ := by
          gcongr
          rw [← hL t ht h0]
          exact abs_prodPow_le _ _
      _ = (euclideanNorm x ^ (s - D))⁻¹ := by
          rw [← Nat.sub_add_cancel hDs, pow_add, Nat.add_sub_cancel]
          field_simp
  induction L with
  | nil => simp [radialTermNorm]
  | cons t L ih =>
    rw [radialTermSum_cons, radialTermNorm_cons, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hterm t List.mem_cons_self)
      (ih (fun u hu => hL u (List.mem_cons_of_mem t hu))
        (fun u hu => hterm u (List.mem_cons_of_mem t hu))))

/-- A sum of terms with coefficients in a submodule lies in it; so do the coefficients of the
step. -/
theorem radialTermSum_mem {P : Submodule ℝ V} {L : List ((Fin d → ℕ) × V)}
    (hL : ∀ t ∈ L, t.2 ∈ P) (s : ℕ) (x : EuclideanPoint d) : radialTermSum L s x ∈ P := by
  induction L with
  | nil => exact P.zero_mem
  | cons t L ih =>
    rw [radialTermSum_cons]
    exact P.add_mem (P.smul_mem _ (hL t List.mem_cons_self))
      (ih fun u hu => hL u (List.mem_cons_of_mem t hu))

theorem radialTermStep_mem {P : Submodule ℝ V} {L : List ((Fin d → ℕ) × V)}
    (hL : ∀ t ∈ L, t.2 ∈ P) (j : Fin d) (s : ℕ) : ∀ u ∈ radialTermStep j s L, u.2 ∈ P := by
  intro u hu
  obtain ⟨t, ht, ⟨i, rfl⟩ | rfl⟩ := mem_radialTermStep hu
  · exact P.smul_mem _ (hL t ht)
  · exact P.smul_mem _ (hL t ht)

/-! ## Iterated partial derivatives -/

/-- **Iterated partial derivatives** `∂_{w_{r}} ⋯ ∂_{w_1} F` along a word `w`, `∂_{w₀}` first, of
a function with values in a normed space. -/
def partialWord : {r : ℕ} → (Fin r → Fin d) → (EuclideanPoint d → V) → EuclideanPoint d → V
  | 0, _, F => F
  | _ + 1, w, F => partialWord (Fin.tail w) (fun x => fderiv ℝ F x (standardBasisVector (w 0)))

/-- Iterated partials only depend on the function near the point. -/
theorem partialWord_congr {U : Set (EuclideanPoint d)} (hU : IsOpen U) {F G : EuclideanPoint d → V}
    (h : EqOn F G U) {r : ℕ} (w : Fin r → Fin d) : EqOn (partialWord w F) (partialWord w G) U := by
  induction r generalizing F G with
  | zero => exact h
  | succ r ih =>
    refine ih (fun x hx => ?_) (Fin.tail w)
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h)]

/-- **The iterated partials of a sum of terms** off the origin: the sum of the iterated step,
with `s + 2r`. -/
def radialTermStepWord (s : ℕ) : {r : ℕ} → (Fin r → Fin d) → List ((Fin d → ℕ) × V) →
    List ((Fin d → ℕ) × V)
  | 0, _, L => L
  | _ + 1, w, L => radialTermStepWord (s + 2) (Fin.tail w) (radialTermStep (w 0) s L)

theorem partialWord_radialTermSum (s : ℕ) {r : ℕ} (w : Fin r → Fin d)
    (L : List ((Fin d → ℕ) × V)) {x : EuclideanPoint d} (hx : x ≠ 0) :
    partialWord w (radialTermSum L s) x = radialTermSum (radialTermStepWord s w L) (s + 2 * r) x := by
  induction r generalizing s L with
  | zero => rfl
  | succ r ih =>
    have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint d)) := isOpen_compl_singleton
    have h := partialWord_congr hU (F := fun y => fderiv ℝ (radialTermSum L s) y
        (standardBasisVector (w 0))) (G := radialTermSum (radialTermStep (w 0) s L) (s + 2))
      (fun y hy => fderiv_radialTermSum L s hy (w 0)) (Fin.tail w) hx
    change partialWord (Fin.tail w) _ x = _
    rw [h, ih (s + 2) (Fin.tail w) _]
    simp only [radialTermStepWord]
    congr 1
    ring

theorem radialTermStepWord_mem {P : Submodule ℝ V} (s : ℕ) {r : ℕ} (w : Fin r → Fin d)
    {L : List ((Fin d → ℕ) × V)} (hL : ∀ t ∈ L, t.2 ∈ P) :
    ∀ u ∈ radialTermStepWord s w L, u.2 ∈ P := by
  induction r generalizing s L with
  | zero => exact hL
  | succ r ih => exact ih (s + 2) (Fin.tail w) (radialTermStep_mem hL (w 0) s)

theorem radialTermStepWord_degree (s : ℕ) {r : ℕ} (w : Fin r → Fin d) {D : ℕ}
    {L : List ((Fin d → ℕ) × V)} (hL : ∀ t ∈ L, t.2 ≠ 0 → ∑ i, t.1 i = D) :
    ∀ u ∈ radialTermStepWord s w L, u.2 ≠ 0 → ∑ i, u.1 i = D + r := by
  induction r generalizing s D L with
  | zero => exact hL
  | succ r ih =>
    have := ih (s + 2) (Fin.tail w) (radialTermStep_degree (j := w 0) (s := s) hL)
    intro u hu hu0
    rw [this u hu hu0]
    ring

/-- **The coefficient sum of the iterated step** for the Cauchy kernel's parameters
`d = m + 1`, `D = r₀ + 1`, `s = m + 1 + 2r₀`: `N ≤ ∏ ((m + 3)(r₀ + k + 1) + (m − 1)) N(L)`. -/
theorem radialTermNorm_radialTermStepWord_le (m : ℕ) {r₀ : ℕ} {r : ℕ} (w : Fin r → Fin (m + 1))
    {L : List ((Fin (m + 1) → ℕ) × V)} (hL : ∀ t ∈ L, t.2 ≠ 0 → ∑ i, t.1 i = r₀ + 1) :
    radialTermNorm (radialTermStepWord (m + 1 + 2 * r₀) w L) ≤
      (∏ k ∈ Finset.range r, (((m : ℝ) + 3) * (((r₀ + k : ℕ) : ℝ) + 1) + ((m : ℝ) - 1))) *
        radialTermNorm L := by
  induction r generalizing r₀ L with
  | zero => simp [radialTermStepWord]
  | succ r ih =>
    change radialTermNorm (radialTermStepWord (m + 1 + 2 * r₀ + 2) (Fin.tail w)
      (radialTermStep (w 0) (m + 1 + 2 * r₀) L)) ≤ _
    have hdeg := radialTermStep_degree (j := w 0) (s := m + 1 + 2 * r₀) hL
    have h1 := ih (r₀ := r₀ + 1) (Fin.tail w) (L := radialTermStep (w 0) (m + 1 + 2 * r₀) L)
      (fun u hu hu0 => by rw [hdeg u hu hu0])
    rw [show m + 1 + 2 * (r₀ + 1) = m + 1 + 2 * r₀ + 2 by ring] at h1
    have h2 := radialTermNorm_radialTermStep_le (j := w 0) (s := m + 1 + 2 * r₀) hL
    have hfac : ((m + 1 : ℕ) : ℝ) * ((r₀ + 1 : ℕ) : ℝ) + ((m + 1 + 2 * r₀ : ℕ) : ℝ) =
        ((m : ℝ) + 3) * (((r₀ + 0 : ℕ) : ℝ) + 1) + ((m : ℝ) - 1) := by
      push_cast; ring
    rw [hfac] at h2
    have hprod : (∏ k ∈ Finset.range (r + 1),
        (((m : ℝ) + 3) * (((r₀ + k : ℕ) : ℝ) + 1) + ((m : ℝ) - 1))) =
        (∏ k ∈ Finset.range r,
          (((m : ℝ) + 3) * (((r₀ + 1 + k : ℕ) : ℝ) + 1) + ((m : ℝ) - 1))) *
          (((m : ℝ) + 3) * (((r₀ + 0 : ℕ) : ℝ) + 1) + ((m : ℝ) - 1)) := by
      rw [Finset.prod_range_succ']
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hprod, mul_assoc]
    refine h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun k _ => ?_))
    exact (kernelDerivFactor_pos m (r₀ + 1 + k)).le

end ClassicalAnalysis
