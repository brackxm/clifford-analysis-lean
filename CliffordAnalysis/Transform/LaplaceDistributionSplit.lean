/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceDistributionMonogenic

/-!
# The Laplace transform of a tempered distribution without support condition

[BDS82, 31.13, pp. 260–261]: for `T ∈ S*_(l)(ℝᵐ; A)` with no restriction on its support, the
source writes `T = T₁ + T₂`, `T₁` vanishing in `B̊(0, R − ε)` and `T₂` with support in
`B̊(0, R − ε/2)`, and defines `LT = LT₁ ± ½ FT₂` on `ℝ^{m+1}_±`, left monogenic off `x₀ = 0` and
satisfying `|LT(x)| ≤ C (1 + |x₀|^{−r}) (1 + |x|²)^k e^{R |x₀|}` (31.2). Here, with a cut-off
`α`, `T₁ = T(α ·)` and `T₂ = T((1 − α) ·)`:

* `exists_isFiniteOrderFunctional_cutoff_compl` — **`T₂` has finite order on a ball**: for `T`
  tempered of order `k` and `α = 1` on `|t| ≥ r`, `w ↦ T((1 − α) w)` is of order `k` on
  `|t| ≤ R`, `R ≥ r`, by the Leibniz rule; `cutoff_compl_mul` — it commutes with the left
  multiplications by the generators when `T` does;
* `cliffordLaplaceDistSplit` — **the split transform** `LT = LT₁ + ½ FT₂` on `x₀ > 0` and
  `LT₁ − ½ FT₂` on `x₀ ≤ 0`, `LT₁(x) = ⟨T_t, α(t) E₂(t, x)⟩` (resp. `E₁`) and
  `FT₂(x) = ⟨T_t, (1 − α(t)) E(t, x)⟩`;
* `smoothCKMonogenicOnNhd_cliffordLaplaceDistSplit` — **`LT` is left monogenic off `x₀ = 0`**,
  through `smoothCKMonogenicOnNhd_cliffordLaplaceUpperDist`,
  `smoothCKMonogenicOnNhd_cliffordLaplaceLowerDist` and
  `smoothCKMonogenicOnNhd_cliffordFourierDist`;
* `exists_norm_cliffordLaplaceDistSplit_le` — **the estimate (31.2)**:
  `‖LT(x)‖ ≤ C' (1 + |x₀|⁻¹)^k (1 + ‖x‖)^K e^{R |x₀|}` on `x₀ ≠ 0`, through Theorem 31.9 for
  `LT₁` and Theorem 30.18 for `FT₂`.

## Deviations from the source

* `T` is a tempered functional of finite order (`IsTemperedFunctional`), its left `A`-linearity
  the commutation with the generators, as in `Transform/LaplaceDistributionMonogenic.lean`.
* The source's decomposition `T = T₁ + T₂` is made by a cut-off: `T₁ = T(α ·)`, `T₂ = T((1 − α) ·)`;
  `LT₁` is read as `⟨T_t, α(t) E₂(t, x)⟩`, which is the source's `⟨T₁, α_ε E₂⟩` when the cut-off
  of 31.8 equals `1` on the support of `α`. `α` vanishes on `|t| ≤ ρ`, equals `1` on `|t| ≥ r`, and
  the exponent `R` is any `R ≥ r, ρ`: the source's `R − ε` and `R − ε/2` are `ρ` and `r`.
* In (31.2) the weight is `(1 + |x₀|⁻¹)^k`, the source's `1 + |x₀|^{−r}` up to `2^k` with `r = k`
  the order of `T`, and `(1 + ‖x‖)^K` with the sup norm of `ℝ^{n+1}` for `(1 + |x|²)^k`. The
  value at `x₀ = 0` is a convention.
* The rest of 31.13, that `FT` is the boundary value of `LT` in `S*` and the converse (a
  monogenic `h` with (31.2) differs from `LT` by an entire function satisfying (31.3)), needs
  boundary values in `S*` [BDS82, 26.8] and is not formalized here; for functions it is
  `tendsto_cliffordLaplaceSplit_jump` and `exists_entire_eq_sub_cliffordLaplaceSplit_of_norm_le`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The splitting `T = T(α ·) + T((1 − α) ·)` -/

/-- **The compactly supported part `T₂ = T((1 − α) ·)` has finite order on a ball**
[BDS82, 31.13, p. 260]: for `T` tempered of order `k` and `α` smooth with bounded derivatives,
`α = 1` on `|t| ≥ r`, `0 < r ≤ R`, `w ↦ T((1 − α) w)` is linear on smooth functions and of
order `k` on `|t| ≤ R`, the hypothesis of 30.17–30.18. -/
theorem exists_isFiniteOrderFunctional_cutoff_compl
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hα1 : ∀ t, r ≤ euclideanNorm t → α t = 1) :
    ∃ C', IsFiniteOrderFunctional (fun w => T fun t => (1 - α t) • w t) k
      {t | √(∑ j, t j ^ 2) ≤ R} C' := by
  choose A hA using hαb
  set B : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), |A j|
  have hf : ContDiff ℝ ∞ fun t => 1 - α t := contDiff_const.sub hα
  have hB : ∀ j ≤ k, ∀ t, ‖iteratedFDeriv ℝ j (fun t => 1 - α t) t‖ ≤ B := fun j hj t => by
    change ‖iteratedFDeriv ℝ j ((fun _ => (1 : ℝ)) - α) t‖ ≤ B
    rw [iteratedFDeriv_sub_apply contDiff_const.contDiffAt
      (hα.contDiffAt.of_le (mod_cast le_top))]
    have h1 : ‖iteratedFDeriv ℝ j (fun _ : EuclideanPoint n => (1 : ℝ)) t‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · rw [iteratedFDeriv_const_of_ne hj0.ne']
        simp
    have h2 : ‖iteratedFDeriv ℝ j α t‖ ≤ ∑ j ∈ Finset.range (k + 1), |A j| :=
      ((hA j t).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun j => |A j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ B := by simp only [B]; linarith
  refine ⟨C * ((1 + R) ^ k * 2 ^ k * B), ⟨fun c w₁ w₂ h₁ h₂ => ?_, fun w hw M hM => ?_⟩⟩
  · have e : (fun t => (1 - α t) • (c • w₁ + w₂) t) =
        c • (fun t => (1 - α t) • w₁ t) + fun t => (1 - α t) • w₂ t := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm c]
    rw [e]
    exact hT.map_smul_add c _ _ (hf.smul h₁) (hf.smul h₂)
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0 (by
      show √(∑ j, (0 : EuclideanPoint n) j ^ 2) ≤ R
      simp only [Pi.zero_apply]
      simp
      linarith))
    have hTb := hT.norm_le (fun t => (1 - α t) • w t) (hf.smul hw) ((1 + R) ^ k * 2 ^ k * B * M)
      fun i hi t => ?_
    · calc _ ≤ _ := hTb
        _ = _ := by ring
    have hB0 : 0 ≤ B := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (k + 1)) => abs_nonneg (A j)
      simp only [B]; linarith
    by_cases ht : euclideanNorm t ≤ r
    · have htR : √(∑ j, t j ^ 2) ≤ R := ht.trans hrR
      have hL := norm_iteratedFDerivWithin_smul_le_of_le uniqueDiffOn_univ hf.contDiffOn
        hw.contDiffOn (mem_univ t) i (A := B) (B := M)
        (fun j hj => by rw [iteratedFDerivWithin_univ]; exact hB j (hj.trans hi) t)
        (fun j hj => by rw [iteratedFDerivWithin_univ]; exact hM j (hj.trans hi) t htR)
      rw [iteratedFDerivWithin_univ] at hL
      have htn : ‖t‖ ≤ R := (norm_le_euclideanNorm t).trans htR
      calc (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i (fun t => (1 - α t) • w t) t‖
          ≤ (1 + R) ^ k * (2 ^ i * B * M) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k) hL (norm_nonneg _)
              (pow_nonneg (by linarith) k)
        _ ≤ (1 + R) ^ k * (2 ^ k * B * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hi) hB0) hM0) (pow_nonneg (by linarith) k)
        _ = _ := by ring
    · replace ht := not_le.1 ht
      have hev : (fun t => (1 - α t) • w t) =ᶠ[𝓝 t] fun _ => 0 := by
        have hopen : IsOpen {s : EuclideanPoint n | r < euclideanNorm s} :=
          isOpen_lt continuous_const continuous_euclideanNorm
        filter_upwards [hopen.mem_nhds ht] with s hs
        rw [hα1 s (le_of_lt hs), sub_self, zero_smul]
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
        norm_zero, mul_zero]
      have : 0 ≤ (1 + R) ^ k := pow_nonneg (by linarith) _
      positivity

/-- `T₂ = T((1 − α) ·)` commutes with the left multiplications by the generators when `T`
does. -/
theorem cutoff_compl_mul
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
      ContDiff ℝ ∞ w →
        T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) (j : Fin n)
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) (hw : ContDiff ℝ ∞ w) :
    (T fun t => (1 - α t) • cliffordCoordinateMulι j (w t)) =
      cliffordCoordinateMulι j (T fun t => (1 - α t) • w t) := by
  have e : (fun t => (1 - α t) • cliffordCoordinateMulι j (w t)) =
      fun t => cliffordCoordinateMulι j ((1 - α t) • w t) := by
    funext t
    rw [map_smul]
  rw [e]
  exact hmul j (fun t => (1 - α t) • w t) ((contDiff_const.sub hα).smul hw)

/-! ## The split transform -/

/-- **The generalized Laplace transform of a tempered distribution** [BDS82, 31.13, p. 261]:
for `T` without support condition, split by a cut-off `α` (`0` near the origin, `1` off a ball)
into `T₁ = T(α ·)`, vanishing near the origin, and `T₂ = T((1 − α) ·)`, of compact support,
`LT = LT₁ + ½ FT₂` on `x₀ > 0` and `LT₁ − ½ FT₂` on `x₀ ≤ 0`; here
`LT₁(x) = ⟨T_t, α(t) E₂(t, x)⟩` (`cliffordLaplaceUpperDist`, `cliffordLaplaceLowerDist`) and
`FT₂(x) = ⟨T_t, (1 − α(t)) E(t, x)⟩` (`cliffordFourierDist`). -/
def cliffordLaplaceDistSplit
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (α : EuclideanPoint n → ℝ) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  if 0 < p.1 then
    cliffordLaplaceUpperDist T α p +
      (1 / 2 : ℝ) • cliffordFourierDist (fun w => T fun t => (1 - α t) • w t) p
  else
    cliffordLaplaceLowerDist T α p -
      (1 / 2 : ℝ) • cliffordFourierDist (fun w => T fun t => (1 - α t) • w t) p

/-- **The split transform is left monogenic off `x₀ = 0`** [BDS82, 31.13, p. 261]: `LT₁` on
each half-space (`smoothCKMonogenicOnNhd_cliffordLaplaceUpperDist`,
`smoothCKMonogenicOnNhd_cliffordLaplaceLowerDist`) and `FT₂` on `ℝ^{n+1}`
(`smoothCKMonogenicOnNhd_cliffordFourierDist`). -/
theorem smoothCKMonogenicOnNhd_cliffordLaplaceDistSplit
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
      ContDiff ℝ ∞ w →
        T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) {r : ℝ}
    (hα1 : ∀ t, r ≤ euclideanNorm t → α t = 1) :
    SmoothCKMonogenicOnNhd (cliffordLaplaceDistSplit T α) {p | p.1 ≠ 0} := by
  have hr : 0 < max r ρ := lt_max_of_lt_right hρ
  have hα1' : ∀ t, max r ρ ≤ euclideanNorm t → α t = 1 := fun t ht =>
    hα1 t ((le_max_left _ _).trans ht)
  obtain ⟨C', hT₂⟩ := exists_isFiniteOrderFunctional_cutoff_compl hT hα hαb hr le_rfl hα1'
  have hF := (smoothCKMonogenicOnNhd_cliffordFourierDist hT₂
    fun j w hw => cutoff_compl_mul hmul hα j w hw).const_smul isOpen_univ (1 / 2)
  intro p hp
  rcases lt_or_gt_of_ne (show p.1 ≠ 0 from hp) with hneg | hpos
  · have hG := (smoothCKMonogenicOnNhd_cliffordLaplaceLowerDist hT hmul hα hρ hα0 hαb).sub
      (isOpen_lt continuous_fst continuous_const) (hF.mono (subset_univ _))
    refine (hG p hneg).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show p ∈ {q : ℝ × EuclideanPoint n | q.1 < 0} from hneg)] with q (hq : q.1 < 0)
    exact (ite_eq_right (not_lt.2 hq.le)).symm
  · have hG := (smoothCKMonogenicOnNhd_cliffordLaplaceUpperDist hT hmul hα hρ hα0 hαb).add
      (isOpen_lt continuous_const continuous_fst) (hF.mono (subset_univ _))
    refine (hG p hpos).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show p ∈ {q : ℝ × EuclideanPoint n | 0 < q.1} from hpos)] with q (hq : 0 < q.1)
    exact (ite_eq_left hq).symm

/-- **The estimate (31.2)** [BDS82, 31.13, p. 261]: under the hypotheses of
`smoothCKMonogenicOnNhd_cliffordLaplaceDistSplit` without the commutation, for `R ≥ r, ρ` there
are `C'` and `K` with `‖LT(x)‖ ≤ C' (1 + |x₀|⁻¹)^k (1 + ‖x‖)^K e^{R |x₀|}` on `x₀ ≠ 0`; from
Theorem 31.9 for `LT₁` (`exists_norm_cliffordLaplaceUpperDist_le`,
`exists_norm_cliffordLaplaceLowerDist_le`) and Theorem 30.18 for `FT₂`
(`exists_norm_cliffordFourierDist_le`). -/
theorem exists_norm_cliffordLaplaceDistSplit_le
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) {r : ℝ}
    (hα1 : ∀ t, r ≤ euclideanNorm t → α t = 1) {R : ℝ} (hrR : r ≤ R) (hρR : ρ ≤ R) :
    ∃ C' : ℝ, ∃ K : ℕ, ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 →
      ‖𝔈 (cliffordLaplaceDistSplit T α p)‖ ≤
        C' * (1 + |p.1|⁻¹) ^ k * (1 + ‖p‖) ^ K * Real.exp (R * |p.1|) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_cliffordLaplaceUpperDist_le hT.norm_le hα hρ hα0 hαb
  obtain ⟨C₂, hC₂⟩ := exists_norm_cliffordLaplaceLowerDist_le hT.norm_le hα hρ hα0 hαb
  have hα1' : ∀ t, max r ρ ≤ euclideanNorm t → α t = 1 := fun t ht =>
    hα1 t ((le_max_left _ _).trans ht)
  obtain ⟨C', hT₂⟩ := exists_isFiniteOrderFunctional_cutoff_compl hT hα hαb
    (lt_max_of_lt_right hρ) (max_le hrR hρR) hα1'
  obtain ⟨C₃, k', hC₃⟩ := exists_norm_cliffordFourierDist_le hT₂.norm_le
  set K := k + k * n + k'
  refine ⟨|C₁| + |C₂| + |C₃|, K, fun p hp => ?_⟩
  set X := (1 + |p.1|⁻¹) ^ k with hXdef
  set Y := 1 + ‖p‖ with hYdef
  set E := Real.exp (R * |p.1|) with hEdef
  have hR0 : 0 ≤ R := hρ.le.trans hρR
  have hX : 1 ≤ X := one_le_pow₀ (by have := inv_nonneg.2 (abs_nonneg p.1); linarith)
  have hY : 1 ≤ Y := by have := norm_nonneg p; linarith
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hR0 (abs_nonneg _))
  have h1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have hYK : ∀ m ≤ K, Y ^ m ≤ Y ^ K := fun m hm => pow_le_pow_right₀ hY hm
  -- the Laplace part, `y = |x₀| > 0`
  have hlap : ∀ c : ℝ, ∀ v : EuclideanCliffordCoordinates n,
      ‖v‖ ≤ c * (1 + |p.1|) ^ k * (1 + |p.1|⁻¹) ^ k * (1 + ‖p.2‖) ^ (k * n) *
        Real.exp (-(ρ * |p.1|)) → ‖v‖ ≤ |c| * X * Y ^ K * E := fun c v hv => by
    have a1 : (1 + |p.1|) ^ k ≤ Y ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have a2 : (1 + ‖p.2‖) ^ (k * n) ≤ Y ^ (k * n) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have a3 : Real.exp (-(ρ * |p.1|)) ≤ E :=
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hρ.le (abs_nonneg _)))).trans hE
    have a4 : Y ^ k * Y ^ (k * n) ≤ Y ^ K := by rw [← pow_add]; exact hYK _ (by omega)
    have hX0 : 0 ≤ X := by positivity
    calc ‖v‖ ≤ c * (1 + |p.1|) ^ k * (1 + |p.1|⁻¹) ^ k * (1 + ‖p.2‖) ^ (k * n) *
          Real.exp (-(ρ * |p.1|)) := hv
      _ ≤ |c| * ((1 + |p.1|) ^ k * (1 + ‖p.2‖) ^ (k * n)) * X * Real.exp (-(ρ * |p.1|)) := by
          rw [← hXdef]
          have : c * (1 + |p.1|) ^ k * X * (1 + ‖p.2‖) ^ (k * n) * Real.exp (-(ρ * |p.1|)) =
              c * ((1 + |p.1|) ^ k * (1 + ‖p.2‖) ^ (k * n)) * X * Real.exp (-(ρ * |p.1|)) := by
            ring
          rw [this]
          gcongr
          exact le_abs_self c
      _ ≤ |c| * Y ^ K * X * E := by
          gcongr
          exact (mul_le_mul a1 a2 (by positivity) (by positivity)).trans a4
      _ = |c| * X * Y ^ K * E := by ring
  have hFT : ‖𝔈 (cliffordFourierDist (fun w => T fun t => (1 - α t) • w t) p)‖ ≤
      |C₃| * X * Y ^ K * E := by
    calc _ ≤ C₃ * Y ^ k' * E := hC₃ p
      _ ≤ |C₃| * Y ^ k' * E := by gcongr; exact le_abs_self C₃
      _ ≤ |C₃| * (X * Y ^ K) * E := by
          gcongr
          calc Y ^ k' = 1 * Y ^ k' := (one_mul _).symm
            _ ≤ X * Y ^ K := mul_le_mul hX (hYK _ (by omega)) (by positivity) (by positivity)
      _ = _ := by ring
  have hpos0 : 0 ≤ X * Y ^ K * E := by positivity
  unfold cliffordLaplaceDistSplit
  split_ifs with hpos
  · have hL := hlap C₁ _ (by
      have := hC₁ p.1 hpos p.2
      rwa [abs_of_pos hpos])
    rw [map_add, map_smul]
    calc _ ≤ ‖𝔈 (cliffordLaplaceUpperDist T α p)‖ +
          ‖(1 / 2 : ℝ) • 𝔈 (cliffordFourierDist (fun w => T fun t => (1 - α t) • w t) p)‖ :=
          norm_add_le _ _
      _ ≤ |C₁| * X * Y ^ K * E + |C₃| * X * Y ^ K * E := by
          gcongr
          rw [norm_smul]
          calc _ ≤ 1 * ‖𝔈 (cliffordFourierDist (fun w => T fun t => (1 - α t) • w t) p)‖ := by
                gcongr; norm_num
            _ ≤ _ := by rw [one_mul]; exact hFT
      _ ≤ _ := by nlinarith [abs_nonneg C₂]
  · have hneg : p.1 < 0 := lt_of_le_of_ne (not_lt.1 hpos) hp
    have hL := hlap C₂ _ (hC₂ p.1 hneg p.2)
    rw [map_sub, map_smul]
    calc _ ≤ ‖𝔈 (cliffordLaplaceLowerDist T α p)‖ +
          ‖(1 / 2 : ℝ) • 𝔈 (cliffordFourierDist (fun w => T fun t => (1 - α t) • w t) p)‖ :=
          norm_sub_le _ _
      _ ≤ |C₂| * X * Y ^ K * E + |C₃| * X * Y ^ K * E := by
          gcongr
          rw [norm_smul]
          calc _ ≤ 1 * ‖𝔈 (cliffordFourierDist (fun w => T fun t => (1 - α t) • w t) p)‖ := by
                gcongr; norm_num
            _ ≤ _ := by rw [one_mul]; exact hFT
      _ ≤ _ := by nlinarith [abs_nonneg C₁]

end CliffordAnalysis
