/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The one-dimensional delta distribution and its calculus

[Bra24c, §3]: the delta distribution `δ(t)` on the real line, its derivatives `δ⁽ᵏ⁾(t)`, their
products by powers of `t` and their quotients by powers of `t`. As in
`ClassicalAnalysis/RadialDistribution/RadialDeltaRelations.lean`, a distribution is a linear functional on
the test functions `𝓓(ℝ)`, without topology (`LineDist`).

* `lineDelta`, `lineDerivD`, `lineMulD`, `lineDeltaDeriv k` — `δ`, `T ↦ T′`, `T ↦ tT` and `δ⁽ᵏ⁾`,
  with `⟨δ⁽ᵏ⁾, φ⟩ = (−1)ᵏφ⁽ᵏ⁾(0)` (`lineDeltaDeriv_apply`);
* `lineDeltaDeriv_eq_zero_of_eventuallyEq_zero`, `abs_lineDeltaDeriv_apply_le` — `δ⁽ᵏ⁾` is
  supported at the origin and of order `k`; `lineFlipD_lineDelta`, `lineDilateD_lineDelta` —
  `δ(−t) = δ(t)`, `δ(at) = δ(t)/|a|`;
* `lineMulD_lineDerivD` — `t T′ = (tT)′ − T`; `lineMulD_iterate_lineDeltaDeriv` —
  **`tʲδ⁽ᵏ⁾ = (−1)ʲ k(k − 1)⋯(k − j + 1) δ⁽ᵏ⁻ʲ⁾`**, `0` for `j > k`;
* `lineDivD j T` — the class `t⁻ʲT` of the solutions of `tʲS = T`; `mem_lineDivD_lineDeltaDeriv` —
  **`t⁻ʲδ⁽ᵏ⁻ʲ⁾ ∋ (−1)ʲ (k − j)!/k! δ⁽ᵏ⁾`**; `IsLineHomogeneous`, `lineDeltaCoset` and
  `subsingleton_lineDeltaCoset_isLineHomogeneous` — in the class `S + ∑_{i<j} cᵢδ⁽ⁱ⁾` there is at
  most one member homogeneous of degree `−k − 1`, `δ⁽ⁱ⁾` being homogeneous of degree `−i − 1`.

Clifford-free.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology Distributions
open TopologicalSpace Filter

namespace ClassicalAnalysis

/-- **The test functions on the real line**, `𝓓(ℝ)`. -/
abbrev LineTest := 𝓓((⊤ : Opens ℝ), ℝ)

/-- **A distribution on the real line**: a linear functional on `𝓓(ℝ)`. -/
abbrev LineDist := LineTest →ₗ[ℝ] ℝ

/-! ## Operators on test functions -/

/-- The derivative `φ ↦ φ′` of test functions. -/
def lineTestDeriv : LineTest →L[ℝ] LineTest := TestFunction.lineDerivCLM ℝ (1 : ℝ)

theorem coe_lineTestDeriv (φ : LineTest) : ⇑(lineTestDeriv φ) = deriv φ := by
  funext t
  rw [lineTestDeriv, TestFunction.lineDerivCLM_apply_of_le le_top,
    ((φ.contDiff.differentiable (by simp)) t).lineDeriv_eq_fderiv]
  rfl

theorem coe_lineTestDeriv_iterate (k : ℕ) (φ : LineTest) :
    ⇑(lineTestDeriv^[k] φ) = iteratedDeriv k φ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coe_lineTestDeriv, ih, iteratedDeriv_succ]

/-- Multiplication `φ ↦ tφ` of test functions by the variable. -/
def lineTestMul : LineTest →L[ℝ] LineTest :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) contDiff_id

theorem coe_lineTestMul (φ : LineTest) : ⇑(lineTestMul φ) = fun t => t * φ t := by
  funext t
  exact mul_comm _ _

/-- The reflected test function `φ(−t)`. -/
def lineTestFlip (φ : LineTest) : LineTest :=
  ⟨fun t => φ (-t), φ.contDiff.comp contDiff_neg, φ.hasCompactSupport.comp_homeomorph
    (Homeomorph.neg ℝ), by simp⟩

/-- The dilated test function `φ(t/a)`, `a ≠ 0`. -/
def lineTestDilate {a : ℝ} (ha : a ≠ 0) (φ : LineTest) : LineTest :=
  ⟨fun t => φ (t / a), φ.contDiff.comp (contDiff_id.div_const a),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha)), by simp⟩

@[simp] theorem lineTestFlip_apply (φ : LineTest) (t : ℝ) : lineTestFlip φ t = φ (-t) := rfl

@[simp] theorem lineTestDilate_apply {a : ℝ} (ha : a ≠ 0) (φ : LineTest) (t : ℝ) :
    lineTestDilate ha φ t = φ (t / a) := rfl

/-! ## Operators on distributions -/

/-- **`δ(t)`**: `⟨δ, φ⟩ = φ(0)`. -/
def lineDelta : LineDist where
  toFun φ := φ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem lineDelta_apply (φ : LineTest) : lineDelta φ = φ 0 := rfl

/-- **The derivative** `⟨T′, φ⟩ = −⟨T, φ′⟩`. -/
def lineDerivD : LineDist →ₗ[ℝ] LineDist where
  toFun T := -(T ∘ₗ lineTestDeriv.toLinearMap)
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp

@[simp] theorem lineDerivD_apply (T : LineDist) (φ : LineTest) :
    lineDerivD T φ = -T (lineTestDeriv φ) := rfl

/-- **Multiplication by `t`**: `⟨tT, φ⟩ = ⟨T, tφ⟩`. -/
def lineMulD : LineDist →ₗ[ℝ] LineDist where
  toFun T := T ∘ₗ lineTestMul.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem lineMulD_apply (T : LineDist) (φ : LineTest) :
    lineMulD T φ = T (lineTestMul φ) := rfl

/-- **The reflection** `⟨T(−t), φ⟩ = ⟨T, φ(−t)⟩`. -/
def lineFlipD (T : LineDist) : LineDist where
  toFun φ := T (lineTestFlip φ)
  map_add' φ ψ := by rw [← map_add]; rfl
  map_smul' c φ := by rw [RingHom.id_apply, ← map_smul]; rfl

@[simp] theorem lineFlipD_apply (T : LineDist) (φ : LineTest) :
    lineFlipD T φ = T (lineTestFlip φ) := rfl

/-- **The dilation** `⟨T(at), φ⟩ = |a|⁻¹⟨T, φ(t/a)⟩`, `a ≠ 0`. -/
def lineDilateD {a : ℝ} (ha : a ≠ 0) (T : LineDist) : LineDist where
  toFun φ := |a|⁻¹ * T (lineTestDilate ha φ)
  map_add' φ ψ := by
    rw [← mul_add, ← map_add]; rfl
  map_smul' c φ := by
    rw [RingHom.id_apply, smul_eq_mul, mul_left_comm, ← smul_eq_mul (a := c), ← map_smul]; rfl

@[simp] theorem lineDilateD_apply {a : ℝ} (ha : a ≠ 0) (T : LineDist) (φ : LineTest) :
    lineDilateD ha T φ = |a|⁻¹ * T (lineTestDilate ha φ) := rfl

/-- **`δ⁽ᵏ⁾`**, the `k`-th derivative of `δ`. -/
def lineDeltaDeriv (k : ℕ) : LineDist := lineDerivD^[k] lineDelta

theorem lineDeltaDeriv_zero : lineDeltaDeriv 0 = lineDelta := rfl

theorem lineDeltaDeriv_succ (k : ℕ) : lineDeltaDeriv (k + 1) = lineDerivD (lineDeltaDeriv k) := by
  rw [lineDeltaDeriv, lineDeltaDeriv, Function.iterate_succ_apply']

theorem lineDerivD_iterate_apply (k : ℕ) (T : LineDist) (φ : LineTest) :
    (lineDerivD^[k] T) φ = (-1) ^ k * T (lineTestDeriv^[k] φ) := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', lineDerivD_apply, ih, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply', pow_succ]
    ring

/-- **`⟨δ⁽ᵏ⁾, φ⟩ = (−1)ᵏφ⁽ᵏ⁾(0)`**. -/
theorem lineDeltaDeriv_apply (k : ℕ) (φ : LineTest) :
    lineDeltaDeriv k φ = (-1) ^ k * iteratedDeriv k φ 0 := by
  rw [lineDeltaDeriv, lineDerivD_iterate_apply, lineDelta_apply, coe_lineTestDeriv_iterate]

/-- **`δ⁽ᵏ⁾` is supported at the origin**: it vanishes on the test functions vanishing near `0`. -/
theorem lineDeltaDeriv_eq_zero_of_eventuallyEq_zero (k : ℕ) {φ : LineTest}
    (hφ : (φ : ℝ → ℝ) =ᶠ[𝓝 0] 0) : lineDeltaDeriv k φ = 0 := by
  rw [lineDeltaDeriv_apply, hφ.iteratedDeriv_eq]; simp

/-- **`δ⁽ᵏ⁾` is of order `k`**: `|⟨δ⁽ᵏ⁾, φ⟩| ≤ sup |φ⁽ᵏ⁾|`. -/
theorem abs_lineDeltaDeriv_apply_le (k : ℕ) (φ : LineTest) {M : ℝ}
    (hM : ∀ t, |iteratedDeriv k φ t| ≤ M) : |lineDeltaDeriv k φ| ≤ M := by
  rw [lineDeltaDeriv_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hM 0

/-- **`δ` is even**: `δ(−t) = δ(t)`. -/
theorem lineFlipD_lineDelta : lineFlipD lineDelta = lineDelta := by
  ext φ; simp

/-- **`δ` is homogeneous of order `−1`**: `δ(at) = δ(t)/|a|`. -/
theorem lineDilateD_lineDelta {a : ℝ} (ha : a ≠ 0) : lineDilateD ha lineDelta = |a|⁻¹ • lineDelta := by
  ext φ; simp

/-! ## Products by powers of `t` -/

/-- `(tφ)′ = φ + tφ′`. -/
theorem lineTestDeriv_lineTestMul (φ : LineTest) :
    lineTestDeriv (lineTestMul φ) = φ + lineTestMul (lineTestDeriv φ) := by
  ext t
  have hd : DifferentiableAt ℝ φ t := (φ.contDiff.differentiable (by simp)) t
  change lineTestDeriv (lineTestMul φ) t = φ t + lineTestMul (lineTestDeriv φ) t
  rw [coe_lineTestDeriv, coe_lineTestMul, coe_lineTestMul, coe_lineTestDeriv]
  change deriv (fun t => t * φ t) t = φ t + t * deriv φ t
  have h : HasDerivAt (fun y => y * φ y) (1 * φ t + t * deriv φ t) t :=
    (hasDerivAt_id' t).mul hd.hasDerivAt
  rw [h.deriv]
  ring

/-- **`tT′ = (tT)′ − T`**. -/
theorem lineMulD_lineDerivD (T : LineDist) :
    lineMulD (lineDerivD T) = lineDerivD (lineMulD T) - T := by
  ext φ
  simp only [lineMulD_apply, lineDerivD_apply, LinearMap.sub_apply, lineTestDeriv_lineTestMul,
    map_add]
  ring

/-- **`tδ = 0`**. -/
theorem lineMulD_lineDelta : lineMulD lineDelta = 0 := by
  ext φ; simp [coe_lineTestMul]

/-- **`tδ⁽ᵏ⁺¹⁾ = −(k + 1)δ⁽ᵏ⁾`**. -/
theorem lineMulD_lineDeltaDeriv_succ (k : ℕ) :
    lineMulD (lineDeltaDeriv (k + 1)) = -((k : ℝ) + 1) • lineDeltaDeriv k := by
  induction k with
  | zero =>
    rw [lineDeltaDeriv_succ, lineMulD_lineDerivD, lineDeltaDeriv_zero, lineMulD_lineDelta,
      map_zero]
    simp only [zero_sub, CharP.cast_eq_zero, zero_add]
    exact (neg_one_smul ℝ _).symm
  | succ k ih =>
    rw [lineDeltaDeriv_succ (k + 1), lineMulD_lineDerivD, ih, map_smul, ← lineDeltaDeriv_succ]
    push_cast
    module

/-- **`tʲδ⁽ᵏ⁾ = (−1)ʲ k(k − 1)⋯(k − j + 1) δ⁽ᵏ⁻ʲ⁾`**, which is `0` for `j > k`. -/
theorem lineMulD_iterate_lineDeltaDeriv (j k : ℕ) :
    lineMulD^[j] (lineDeltaDeriv k) =
      ((-1) ^ j * (k.descFactorial j : ℝ)) • lineDeltaDeriv (k - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_smul]
    rcases Nat.lt_or_ge j k with h | h
    · obtain ⟨n, hn⟩ : ∃ n, k - j = n + 1 := ⟨k - j - 1, by omega⟩
      rw [hn, lineMulD_lineDeltaDeriv_succ, smul_smul, show k - (j + 1) = n by omega,
        Nat.descFactorial_succ, show k - j = n + 1 from hn]
      congr 1; push_cast; ring
    · rw [show k - j = 0 by omega, lineDeltaDeriv_zero, lineMulD_lineDelta, smul_zero,
        Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
      simp

/-! ## Quotients by powers of `t` -/

/-- **The class `t⁻ʲT`**: the solutions `S` of `tʲS = T`. -/
def lineDivD (j : ℕ) (T : LineDist) : Set LineDist := {S | lineMulD^[j] S = T}

/-- **`t⁻ʲδ⁽ᵏ⁻ʲ⁾ ∋ (−1)ʲ (k − j)!/k! δ⁽ᵏ⁾`**, `j ≤ k`. -/
theorem mem_lineDivD_lineDeltaDeriv {j k : ℕ} (hjk : j ≤ k) :
    ((-1) ^ j * ((k - j).factorial / k.factorial : ℝ)) • lineDeltaDeriv k ∈
      lineDivD j (lineDeltaDeriv (k - j)) := by
  rw [lineDivD, Set.mem_ofPred_eq, ← pow_apply_eq_iterate, map_smul, pow_apply_eq_iterate,
    lineMulD_iterate_lineDeltaDeriv, smul_smul]
  have hd : (k.descFactorial j : ℝ) = k.factorial / (k - j).factorial := by
    rw [Nat.descFactorial_eq_div hjk, Nat.cast_div (Nat.factorial_dvd_factorial (by omega))
      (by positivity)]
  rw [hd]
  have h1 : ((k - j).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  convert one_smul ℝ (lineDeltaDeriv (k - j)) using 2
  field_simp
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **The Euler operator** `t d/dt`. -/
def lineEulerD (T : LineDist) : LineDist := lineMulD (lineDerivD T)

/-- **Homogeneous distributions of degree `λ`**: `t T′ = λT`. -/
def IsLineHomogeneous (l : ℝ) (T : LineDist) : Prop := lineEulerD T = l • T

/-- **`δ⁽ᵏ⁾` is homogeneous of degree `−k − 1`**. -/
theorem isLineHomogeneous_lineDeltaDeriv (k : ℕ) :
    IsLineHomogeneous (-(k : ℝ) - 1) (lineDeltaDeriv k) := by
  rw [IsLineHomogeneous, lineEulerD, ← lineDeltaDeriv_succ, lineMulD_lineDeltaDeriv_succ]
  congr 1; ring

/-- **The class `S + ∑_{i<j} cᵢδ⁽ⁱ⁾`**: `t⁻ʲT` as the source parametrizes it, a particular solution `S`
of `tʲS = T` and arbitrary constants. -/
def lineDeltaCoset (j : ℕ) (S : LineDist) : Set LineDist :=
  {R | ∃ c : Fin j → ℝ, R = S + ∑ i, c i • lineDeltaDeriv i}

theorem lineDeltaCoset_subset_lineDivD {j : ℕ} {S T : LineDist} (h : S ∈ lineDivD j T) :
    lineDeltaCoset j S ⊆ lineDivD j T := by
  rintro R ⟨c, rfl⟩
  rw [lineDivD, Set.mem_ofPred_eq, ← pow_apply_eq_iterate, map_add, pow_apply_eq_iterate, h,
    add_eq_left, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, pow_apply_eq_iterate, lineMulD_iterate_lineDeltaDeriv,
    Nat.descFactorial_eq_zero_iff_lt.2 i.2]
  simp

/-- A bump `ψ = 1` near `0`, and `⟨δ⁽ⁱ⁾, tⁿψ⟩ = (−1)ⁿ n! [i = n]`. -/
theorem exists_lineTest_pow (n : ℕ) : ∃ φ : LineTest, ∀ i : ℕ,
    lineDeltaDeriv i φ = if i = n then (-1) ^ n * (n.factorial : ℝ) else 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : ContDiff ℝ ∞ (fun t : ℝ => t ^ n * b t) :=
    (contDiff_id.pow n).mul b.contDiff
  have hs : HasCompactSupport (fun t : ℝ => t ^ n * b t) := b.hasCompactSupport.mul_left
  refine ⟨⟨fun t => t ^ n * b t, hc, hs, by simp⟩, fun i => ?_⟩
  rw [lineDeltaDeriv_apply]
  have he : (fun t : ℝ => t ^ n * b t) =ᶠ[𝓝 0] fun t => t ^ n := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht), mul_one]
  change (-1) ^ i * iteratedDeriv i (fun t : ℝ => t ^ n * b t) 0 = _
  rw [he.iteratedDeriv_eq, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; rfl
  · simp

/-- **Uniqueness by homogeneity** [Bra24c, §3]: for `j ≤ k`, the class `S + ∑_{i<j} cᵢδ⁽ⁱ⁾` has at
most one member homogeneous of degree `−k − 1`. -/
theorem subsingleton_lineDeltaCoset_isLineHomogeneous {j k : ℕ} (hjk : j ≤ k) (S : LineDist) :
    {R ∈ lineDeltaCoset j S | IsLineHomogeneous (-(k : ℝ) - 1) R}.Subsingleton := by
  rintro R₁ ⟨⟨c₁, rfl⟩, h₁⟩ R₂ ⟨⟨c₂, rfl⟩, h₂⟩
  -- the difference `D = ∑ dᵢδ⁽ⁱ⁾` is homogeneous of degree `−k − 1`
  set d : Fin j → ℝ := c₁ - c₂
  have hD : lineEulerD (∑ i, d i • lineDeltaDeriv i) =
      (-(k : ℝ) - 1) • ∑ i, d i • lineDeltaDeriv i := by
    have : ∑ i, d i • lineDeltaDeriv i = (S + ∑ i, c₁ i • lineDeltaDeriv i) -
        (S + ∑ i, c₂ i • lineDeltaDeriv i) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      simp only [d, Pi.sub_apply]
      exact Finset.sum_congr rfl fun i _ => by module
    rw [this, lineEulerD, map_sub, map_sub, ← lineEulerD, ← lineEulerD, h₁, h₂, smul_sub]
  have hE : ∀ i : ℕ, lineEulerD (lineDeltaDeriv i) = (-(i : ℝ) - 1) • lineDeltaDeriv i :=
    isLineHomogeneous_lineDeltaDeriv
  have hD' : ∑ i : Fin j, ((k : ℝ) - i) • d i • lineDeltaDeriv i = 0 := by
    have h := hD
    have hE' : ∀ i : Fin j, lineMulD (lineDerivD (d i • lineDeltaDeriv i)) =
        d i • ((-(i : ℝ) - 1) • lineDeltaDeriv i) := fun i => by
      rw [map_smul, map_smul, ← hE i]; rfl
    rw [lineEulerD, map_sum, map_sum, Finset.smul_sum] at h
    simp_rw [hE', smul_smul] at h
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← sub_smul]; congr 1; ring
  have hd : d = 0 := by
    funext n
    obtain ⟨φ, hφ⟩ := exists_lineTest_pow n
    have h := LinearMap.congr_fun hD' φ
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hφ, smul_eq_mul, LinearMap.zero_apply,
      Fin.val_eq_val] at h
    rw [Finset.sum_eq_single n (fun i _ hi => by simp [hi]) (by simp)] at h
    simp only [↓reduceIte] at h
    have hk : ((k : ℝ) - n) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : k ≠ n))
    have hf : (-1 : ℝ) ^ (n : ℕ) * ((n : ℕ).factorial : ℝ) ≠ 0 := by
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
    simpa [hk, hf] using h
  have : c₁ = c₂ := sub_eq_zero.1 hd
  rw [this]

end ClassicalAnalysis
