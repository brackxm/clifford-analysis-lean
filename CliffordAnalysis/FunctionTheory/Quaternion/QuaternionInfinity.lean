/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionLaurentUnique
public import CliffordAnalysis.Harmonic.PolyharmonicLiouville

/-!
# (k)-monogenic functions at infinity: the core

[Bra78, §2]: if `f = I − ∑_{m<k} (x₀ᵐ/m!) O_m` outside a ball, `I` left-`(k)`-entire and each `O_m`
left monogenic with an expansion `O_m = ∑_d T_{m,d}` in functions `T_{m,d}` homogeneous of degree
`−3 − d`, and if `f → c` and `x₀ʲ Dʲf → 0` (`1 ≤ j < k`) at infinity, then `I = c` and
`x₀ᵐ T_{m,d} = 0` for `d + 3 ≤ m` (`quaternionDirac_iterate_entire_eq_const_of_tendsto`).

## The argument

[Bra78]'s proof of Theorem 2.1 passes to the limit in the coefficient integrals after dividing by
`u₀ᵐ`, which is not integrable on the sphere; it is replaced by a Liouville argument along rays.

* **The layers.** `I = ∑_m (x₀ᵐ/m!) I_m` with `I_m = ∑_{j=m}^{k−1} ((−x₀)^{j−m}/(j−m)!) DʲI` entire
  monogenic (`sum_axisPower_smul_quaternionOuterData`), and outside the ball `I_m = F_m + O_m`,
  `F_m` the same layer of `f` (`quaternionOuterData_add_eqOn`). By the hypotheses `x₀ᵐ F_m → δ_{m0} c`.
* **Liouville.** `Ψ_m = (x₀ᵐ/m!) I_m` is entire with `D^{m+1}Ψ_m = 0`, hence polyharmonic, and
  `|Ψ_m(y)| ≤ C(1 + |y|)ᵐ`; so its `(m + 1)`-th differences vanish
  (`sum_fwdDiff_quaternion_eq_zero`, from `Harmonic/PolyharmonicLiouville.lean`).
* **Along a ray** `t ↦ t y`: `Ψ_m(t y) = P(t) + δ_{m0} c + o(1)` as `t → ∞`, `P` the polynomial
  `∑_{d+3≤m} t^{m−3−d} (y₀ᵐ/m!) T_{m,d}(y)`, the rest of the series of `O_m` decaying like `1/t`.
  The remainder `r` has vanishing `(m + 1)`-th differences and tends to `0`, so it is `0`
  (`eq_zero_of_sum_fwdDiff_eq_zero`); then `Ψ_m(t y) = P(t)` is `O(tᵐ)` at `0` with `deg P < m`,
  so `P = 0` (`eq_zero_of_sum_pow_smul_eq_pow_smul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff fwdDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

/-! ## Liouville's theorem in `ℍ` -/

/-- **Liouville's theorem for polymonogenic functions of polynomial growth**: if `F : ℝ⁴ → ℍ` is
smooth with `DᵐF = 0` and `|F(y)| ≤ C(1 + |y|)ᵖ`, its `(p + 1)`-th differences vanish. -/
theorem sum_fwdDiff_quaternion_eq_zero {m : ℕ} {F : EuclideanPoint 4 → ℍ} (hF : ContDiff ℝ ∞ F)
    (hD : ∀ y, (quaternionDirac^[m] F) y = 0) {C : ℝ} {p : ℕ}
    (hg : ∀ y, ‖F y‖ ≤ C * (1 + euclideanNorm y) ^ p) (x h : EuclideanPoint 4) :
    ∑ i ∈ Finset.range (p + 1 + 1),
      ((-1 : ℤ) ^ (p + 1 - i) * ((p + 1).choose i : ℤ)) • F (x + i • h) = 0 := by
  obtain ⟨hf, hΔ⟩ := quaternionVectorForm_polyharmonic (k := m) isOpen_univ hF.contDiffOn
    fun y _ => hD y
  have hg' : ∀ y, ‖cliffordCoordinatesL2 (quaternionVectorForm F) y‖ ≤
      (‖quaternionVectorCoord‖ * C) * (1 + ‖y‖) ^ p := fun y => by
    rw [cliffordCoordinatesL2_quaternionVectorForm, Function.comp_apply, Function.comp_apply]
    refine (quaternionVectorCoord.le_opNorm _).trans ?_
    rw [mul_assoc, ← euclideanNorm_euclideanSpaceEquiv]
    exact mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
  have h0 := fwdDiff_iter_cliffordCoordinatesL2_eq_zero (N := 4) (by norm_num) hf
    (fun y => hΔ y (mem_univ y)) hg' ((𝔢).symm h) ((𝔢).symm x)
  rw [fwdDiff_iter_eq_sum_shift] at h0
  have h1 := congrArg quaternionVectorCoordInv h0
  rw [map_sum, map_zero] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 1
  conv_lhs => rw [eq_quaternionVectorCoordInv_comp F]
  simp only [map_add, map_nsmul]

/-! ## Finite differences of one real variable -/

/-- **The `n`-th differences of `t ↦ tᵉ` vanish for `e < n`**, with any step `h > 0`. -/
theorem sum_fwdDiff_pow_eq_zero {e n : ℕ} (hen : e < n) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    ∑ i ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - i) * (n.choose i : ℤ)) • (t + i * h) ^ e = 0 := by
  have h0 := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hen) (t / h)
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h0
  have h1 := congrArg (fun z => h ^ e * z) h0
  simp only [mul_zero, Finset.mul_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, mul_one, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, mul_comm (h ^ e),
    mul_assoc, ← mul_pow]
  congr 2
  field_simp

/-- **A function with vanishing differences and limit `0` at `+∞` vanishes**: if
`∑_{i≤n} (−1)^{n−i} C(n, i) r(t + i h) = 0` for all `h > 0` and `r(s) → 0` as `s → ∞`, then
`r(t) = 0`. -/
theorem eq_zero_of_sum_fwdDiff_eq_zero {E : Type*} [NormedAddCommGroup E] {r : ℝ → E} (hr : Tendsto r atTop (𝓝 0)) {n : ℕ} {t : ℝ}
    (hd : ∀ h : ℝ, 0 < h →
      ∑ i ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - i) * (n.choose i : ℤ)) • r (t + i * h) = 0) :
    r t = 0 := by
  have hlim : Tendsto (fun h : ℝ => ∑ i ∈ Finset.range n,
      ((-1 : ℤ) ^ (n - (i + 1)) * (n.choose (i + 1) : ℤ)) • r (t + ((i + 1 : ℕ) : ℝ) * h))
      atTop (𝓝 0) := by
    rw [show (0 : E) = ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ (n - (i + 1)) * (n.choose (i + 1) : ℤ)) •
      (0 : E) by simp]
    refine tendsto_finsetSum _ fun i _ => (hr.comp ?_).const_smul _
    exact tendsto_atTop_add_const_left _ _
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < ((i + 1 : ℕ) : ℝ)))
  have hc : ∀ h : ℝ, 0 < h → ((-1 : ℤ) ^ n) • r t = -∑ i ∈ Finset.range n,
      ((-1 : ℤ) ^ (n - (i + 1)) * (n.choose (i + 1) : ℤ)) • r (t + ((i + 1 : ℕ) : ℝ) * h) :=
    fun h hh => by
      have := hd h hh
      rw [Finset.sum_range_succ'] at this
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
        zero_mul, add_zero] at this
      exact eq_neg_of_add_eq_zero_right this
  have hconst : Tendsto (fun _ : ℝ => ((-1 : ℤ) ^ n) • r t) atTop (𝓝 0) := by
    have := hlim.neg
    rw [neg_zero] at this
    exact this.congr' (eventually_gt_atTop 0 |>.mono fun h hh => (hc h hh).symm)
  have h0 := tendsto_nhds_unique tendsto_const_nhds hconst
  rcases neg_one_pow_eq_or ℤ n with h1 | h1 <;> simpa [h1] using h0

/-- **A polynomial of degree `< q ≤ n` that is `O(tⁿ)` vanishes**: if
`∑_{d<q} t^{q−1−d} γ_d = tⁿ φ(t)` for all `t`, `φ` continuous and `q ≤ n`, every `γ_d = 0`. -/
theorem eq_zero_of_sum_pow_smul_eq_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (q : ℕ) {n : ℕ}, q ≤ n → ∀ {γ : ℕ → E} {φ : ℝ → E}, Continuous φ →
      (∀ t : ℝ, ∑ d ∈ Finset.range q, t ^ (q - 1 - d) • γ d = t ^ n • φ t) → ∀ d < q, γ d = 0
  | 0, _, _, _, _, _, _, d, hd => absurd hd (Nat.not_lt_zero d)
  | q + 1, n, hqn, γ, φ, hφ, h, d, hd => by
    have hq : γ q = 0 := by
      have := h 0
      rw [Finset.sum_range_succ] at this
      have e1 : ∑ d ∈ Finset.range q, (0 : ℝ) ^ (q + 1 - 1 - d) • γ d = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have := Finset.mem_range.1 hd
          rw [zero_pow (by omega), zero_smul]
      rw [e1, zero_add, show q + 1 - 1 - q = 0 by omega, pow_zero, one_smul,
        zero_pow (by omega : n ≠ 0), zero_smul] at this
      exact this
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hrest : ∀ t : ℝ, ∑ d ∈ Finset.range q, t ^ (q - 1 - d) • γ d = t ^ n' • φ t := by
      have hne : ∀ t : ℝ, t ≠ 0 → ∑ d ∈ Finset.range q, t ^ (q - 1 - d) • γ d = t ^ n' • φ t :=
        fun t ht => by
          have := h t
          rw [Finset.sum_range_succ, hq, smul_zero, add_zero] at this
          have h2 : ∑ d ∈ Finset.range q, t ^ (q + 1 - 1 - d) • γ d =
              t • ∑ d ∈ Finset.range q, t ^ (q - 1 - d) • γ d := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [smul_smul, ← pow_succ']
            congr 2
            have := Finset.mem_range.1 hd; omega
          rw [h2, pow_succ', mul_smul] at this
          exact smul_right_injective E ht this
      have hc1 : Continuous fun t : ℝ => ∑ d ∈ Finset.range q, t ^ (q - 1 - d) • γ d := by fun_prop
      have hc2 : Continuous fun t : ℝ => t ^ n' • φ t := by fun_prop
      intro t
      exact congrFun (hc1.ext_on (dense_compl_singleton 0) hc2 fun s hs => hne s hs) t
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | rfl
    · exact eq_zero_of_sum_pow_smul_eq_pow_smul q (by omega) hφ hrest d hd
    · exact hq

/-! ## The layers `I_m` -/

/-- **The layers rebuild the function**: `∑_{m<k} (x₀ᵐ/m!) ∑_{j=m}^{k−1} ((−x₀)^{j−m}/(j−m)!) G_j = G₀`. -/
theorem sum_axisPower_smul_quaternionOuterData {k : ℕ} (hk : 0 < k) (G : ℕ → EuclideanPoint 4 → ℍ)
    (y : EuclideanPoint 4) :
    ∑ m ∈ Finset.range k, axisPower m (y 0) • quaternionOuterData k G m y = G 0 y := by
  simp only [quaternionOuterData, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm' (t' := Finset.range k) (s' := fun j => Finset.range (j + 1)) (by
    intro m j
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega)]
  rw [Finset.sum_eq_single 0]
  · simp [axisPower]
  · intro j _ hj
    rw [← Finset.sum_smul]
    have := sum_pow_div_mul_pow_div (y 0) (-y 0) j
    simp only [axisPower] at *
    rw [this, add_neg_cancel, zero_pow hj, zero_div, zero_smul]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem contDiffOn_quaternionOuterData {k m : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (quaternionOuterData k (fun j => quaternionDirac^[j] f) m) U := by
  show ContDiffOn ℝ ∞ (fun u => ∑ j ∈ Finset.Ico m k,
    ((-u 0) ^ (j - m) / ((j - m).factorial : ℝ)) • (quaternionDirac^[j] f) u) U
  refine ContDiffOn.sum fun j _ => ContDiffOn.smul
    (f := fun u : EuclideanPoint 4 => (-u 0) ^ (j - m) / ((j - m).factorial : ℝ))
    (g := quaternionDirac^[j] f) ?_ ?_
  · exact (by fun_prop : ContDiff ℝ ∞ fun u : EuclideanPoint 4 =>
      (-u 0) ^ (j - m) / ((j - m).factorial : ℝ)).contDiffOn
  · intro y hy
    refine ContDiffAt.contDiffWithinAt ?_
    rw [contDiffAt_infty]
    intro n
    exact ((contDiffOn_quaternionDirac_iterate (m := n) j hU (hf.of_le (by exact_mod_cast le_top)))
      y hy).contDiffAt (hU.mem_nhds hy)

theorem contDiffOn_axisPower_smul (m : ℕ) {P : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hP : ContDiffOn ℝ ∞ P U) : ContDiffOn ℝ ∞ (fun y => axisPower m (y 0) • P y) U :=
  ((by unfold axisPower; fun_prop : ContDiff ℝ ∞ fun y : EuclideanPoint 4 => axisPower m (y 0))
    |>.contDiffOn).smul hP

/-- **The layers of `I = f + ∑_m (x₀ᵐ/m!) O_m`**: on an open `V` where `I` and the `O_m` are smooth
and the `O_m` left monogenic, the `m`-th layer of `I` is that of `f` plus `O_m`. -/
theorem quaternionOuterData_add_eqOn {k m : ℕ} (hmk : m < k) {V : Set (EuclideanPoint 4)}
    (hV : IsOpen V) {I : EuclideanPoint 4 → ℍ} (hI : ContDiffOn ℝ ∞ I V)
    {O : ℕ → EuclideanPoint 4 → ℍ} (hO : ∀ m < k, ContDiffOn ℝ ∞ (O m) V)
    (hOD : ∀ m < k, EqOn (quaternionDirac (O m)) 0 V) :
    EqOn (quaternionOuterData k (fun j => quaternionDirac^[j] I) m)
      (fun u => quaternionOuterData k (fun j => quaternionDirac^[j] fun y =>
        I y - ∑ m' ∈ Finset.range k, axisPower m' (y 0) • O m' y) m u + O m u) V := by
  intro u hu
  dsimp only
  have hS : ContDiffOn ℝ ∞ (fun y => ∑ m' ∈ Finset.range k, axisPower m' (y 0) • O m' y) V :=
    ContDiffOn.sum fun m' hm' => contDiffOn_axisPower_smul m' (hO m' (Finset.mem_range.1 hm'))
  have hj : ∀ j, (quaternionDirac^[j] fun y => I y - ∑ m' ∈ Finset.range k,
      axisPower m' (y 0) • O m' y) u = (quaternionDirac^[j] I) u -
        ∑ m' ∈ Finset.range k, (quaternionDirac^[j] fun y => axisPower m' (y 0) • O m' y) u :=
    fun j => by
      rw [quaternionDirac_iterate_sub_eqOn hV hI hS j hu]
      dsimp only
      rw [quaternionDirac_iterate_finset_sum hV (fun m' hm' =>
        contDiffOn_axisPower_smul m' (hO m' (Finset.mem_range.1 hm'))) j hu]
  have hcol : ∀ m' ∈ Finset.range k, quaternionOuterData k (fun j => quaternionDirac^[j]
      fun y => axisPower m' (y 0) • O m' y) m u = if m = m' then O m' u else 0 := fun m' hm' =>
    outerData_axisPower_smul hV (hO m' (Finset.mem_range.1 hm'))
      (hOD m' (Finset.mem_range.1 hm')) (Finset.mem_range.1 hm') m hu
  have hlin : quaternionOuterData k (fun j => quaternionDirac^[j] fun y =>
      I y - ∑ m' ∈ Finset.range k, axisPower m' (y 0) • O m' y) m u =
      quaternionOuterData k (fun j => quaternionDirac^[j] I) m u -
        ∑ m' ∈ Finset.range k, quaternionOuterData k (fun j => quaternionDirac^[j]
          fun y => axisPower m' (y 0) • O m' y) m u := by
    simp only [quaternionOuterData, hj, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [hlin, Finset.sum_congr rfl hcol, Finset.sum_ite_eq (Finset.range k) m]
  simp [Finset.mem_range.2 hmk]

/-- The layers of a smooth left-`(k)`-entire function are left monogenic. -/
theorem quaternionDirac_quaternionOuterData_entire {k : ℕ} {I : EuclideanPoint 4 → ℍ}
    (hI : ContDiff ℝ ∞ I) (hID : ∀ y, (quaternionDirac^[k] I) y = 0) (m : ℕ) (y : EuclideanPoint 4) :
    quaternionDirac (quaternionOuterData k (fun j => quaternionDirac^[j] I) m) y = 0 := by
  have := quaternionDirac_outerData_eqOn_zero isOpen_univ hI.contDiffOn (fun y _ => hID y) 0 m
    (mem_univ y)
  simp only [zero_sub] at this
  exact this

theorem axisPower_mul (m : ℕ) (t a : ℝ) : axisPower m (t * a) = t ^ m * axisPower m a := by
  simp only [axisPower, mul_pow]; ring

theorem tendsto_smul_comap_euclideanNorm {y : EuclideanPoint 4} (hy : y ≠ 0) :
    Tendsto (fun t : ℝ => t • y) atTop (comap euclideanNorm atTop) := by
  rw [tendsto_comap_iff]
  have hy' := euclideanNorm_pos_of_ne_zero (n := 4) hy
  refine (tendsto_id.atTop_mul_const hy').congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [Function.comp, euclideanNorm_smul, abs_of_nonneg ht]

/-- Every point lies on a ray through a point of norm `> ρ`. -/
theorem exists_eq_smul_of_lt_euclideanNorm {ρ : ℝ} (hρ : 0 < ρ) (z : EuclideanPoint 4) :
    ∃ y : EuclideanPoint 4, ρ < euclideanNorm y ∧ ∃ t : ℝ, z = t • y := by
  have key : ∀ w : EuclideanPoint 4, w ≠ 0 →
      ρ < euclideanNorm (((ρ + 1) / euclideanNorm w) • w) := fun w hw => by
    have hw' := euclideanNorm_pos_of_ne_zero (n := 4) hw
    rw [euclideanNorm_smul, abs_of_pos (by positivity), div_mul_cancel₀ _ hw'.ne']
    linarith
  rcases eq_or_ne z 0 with rfl | hz
  · have hw : (Pi.single 0 1 : EuclideanPoint 4) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    exact ⟨_, key _ hw, 0, by simp⟩
  · have hz' := euclideanNorm_pos_of_ne_zero (n := 4) hz
    refine ⟨_, key z hz, euclideanNorm z / (ρ + 1), ?_⟩
    rw [smul_smul, div_mul_div_comm, mul_comm, div_self (by positivity), one_smul]

/-- `∑_i (−1)^{n−i} C(n, i) ((t + i h)ᵉ A) = 0` for `e < n`, `h > 0`. -/
theorem sum_fwdDiff_pow_smul_eq_zero {e n : ℕ} (hen : e < n) (t : ℝ) {h : ℝ} (hh : 0 < h) (A : ℍ) :
    ∑ i ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - i) * (n.choose i : ℤ)) • ((t + i * h) ^ e • A) =
      0 := by
  simp_rw [← smul_assoc]
  rw [← Finset.sum_smul, sum_fwdDiff_pow_eq_zero hen t hh, zero_smul]

/-- `x₀ᵐ/m! · F_m = ∑_{j=m}^{k−1} ((−1)^{j−m}/((j−m)! m!)) x₀ʲ Dʲf`. -/
theorem axisPower_smul_quaternionOuterData (k m : ℕ) (G : ℕ → EuclideanPoint 4 → ℍ)
    (y : EuclideanPoint 4) :
    axisPower m (y 0) • quaternionOuterData k G m y = ∑ j ∈ Finset.Ico m k,
      ((-1 : ℝ) ^ (j - m) / ((j - m).factorial * m.factorial)) • ((y 0) ^ j • G j y) := by
  simp only [quaternionOuterData, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = m + i := ⟨j - m, by have := (Finset.mem_Ico.1 hj).1; omega⟩
  congr 1
  rw [axisPower, Nat.add_sub_cancel_left, neg_pow, pow_add]
  field_simp

/-- **The core of [Bra78, Theorems 2.1–2.2]**: let `I` be smooth and left-`(k)`-entire, and
`O_m`, `m < k`, smooth and left monogenic in `|y| > ρ`, bounded in `|y| ≥ 2ρ`, with
`O_m = ∑_d T_{m,d}` there, `T_{m,d}` homogeneous of degree `−3 − d`. If
`f = I − ∑_{m<k} (x₀ᵐ/m!) O_m` has `x₀ʲ Dʲf → δ_{j0} c` at infinity, `j < k`, then `I = c`, and
`x₀ᵐ T_{m,d} = 0` for `d + 3 ≤ m`. -/
theorem quaternionDirac_iterate_entire_eq_const_of_tendsto {k : ℕ} (hk : 0 < k) {ρ : ℝ} (hρ : 0 < ρ)
    {I : EuclideanPoint 4 → ℍ} (hI : ContDiff ℝ ∞ I) (hID : ∀ y, (quaternionDirac^[k] I) y = 0)
    {O : ℕ → EuclideanPoint 4 → ℍ}
    (hO : ∀ m < k, ContDiffOn ℝ ∞ (O m) {y | ρ < euclideanNorm y})
    (hOD : ∀ m < k, EqOn (quaternionDirac (O m)) 0 {y | ρ < euclideanNorm y})
    (hObd : ∀ m < k, ∃ C, ∀ y, 2 * ρ ≤ euclideanNorm y → ‖O m y‖ ≤ C)
    {T : ℕ → ℕ → EuclideanPoint 4 → ℍ}
    (hT : ∀ m < k, ∀ y, ρ < euclideanNorm y → HasSum (fun d => T m d y) (O m y))
    (hThom : ∀ m d (y : EuclideanPoint 4) {t : ℝ}, 0 < t →
      T m d (t • y) = (t ^ (d + 3))⁻¹ • T m d y)
    {c : ℍ}
    (hlim : ∀ j < k, Tendsto (fun y => (y 0) ^ j • (quaternionDirac^[j] fun x =>
        I x - ∑ m ∈ Finset.range k, axisPower m (x 0) • O m x) y)
      (comap euclideanNorm atTop) (𝓝 (if j = 0 then c else 0))) :
    (∀ y, I y = c) ∧
      ∀ m < k, ∀ d, d + 3 ≤ m → ∀ y, ρ < euclideanNorm y → (y 0) ^ m • T m d y = 0 := by
  set V : Set (EuclideanPoint 4) := {y | ρ < euclideanNorm y}
  have hV : IsOpen V := isOpen_euclideanNorm_gt ρ
  set f : EuclideanPoint 4 → ℍ := fun x => I x - ∑ m ∈ Finset.range k, axisPower m (x 0) • O m x
  set Im : ℕ → EuclideanPoint 4 → ℍ := fun m => quaternionOuterData k (fun j => quaternionDirac^[j] I) m
  set F : ℕ → EuclideanPoint 4 → ℍ := fun m => quaternionOuterData k (fun j => quaternionDirac^[j] f) m
  have hImF : ∀ m < k, ∀ u ∈ V, Im m u = F m u + O m u := fun m hm u hu =>
    quaternionOuterData_add_eqOn hm hV hI.contDiffOn hO hOD hu
  have hImS : ∀ m, ContDiff ℝ ∞ (Im m) := fun m =>
    contDiffOn_univ.1 (contDiffOn_quaternionOuterData isOpen_univ hI.contDiffOn)
  have hImD : ∀ m y, quaternionDirac (Im m) y = 0 := quaternionDirac_quaternionOuterData_entire hI hID
  -- the layers of `f` at infinity
  set L : ℕ → ℍ := fun m => if m = 0 then c else 0
  have hFlim : ∀ m < k, Tendsto (fun y => axisPower m (y 0) • F m y) (comap euclideanNorm atTop)
      (𝓝 (L m)) := fun m hm => by
    have hsum : Tendsto (fun y => ∑ j ∈ Finset.Ico m k,
        ((-1 : ℝ) ^ (j - m) / ((j - m).factorial * m.factorial)) •
          ((y 0) ^ j • (quaternionDirac^[j] f) y)) (comap euclideanNorm atTop)
        (𝓝 (∑ j ∈ Finset.Ico m k, ((-1 : ℝ) ^ (j - m) / ((j - m).factorial * m.factorial)) •
          (if j = 0 then c else 0))) :=
      tendsto_finsetSum _ fun j hj => (hlim j (Finset.mem_Ico.1 hj).2).const_smul _
    have hL : ∑ j ∈ Finset.Ico m k, ((-1 : ℝ) ^ (j - m) / ((j - m).factorial * m.factorial)) •
        (if j = 0 then c else 0) = L m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [Finset.sum_eq_single 0]
        · simp [L]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_Ico.2 ⟨le_rfl, hk⟩) h
      · simp only [L, hm0.ne', ↓reduceIte]
        exact Finset.sum_eq_zero fun j hj => by
          simp [show j ≠ 0 by have := (Finset.mem_Ico.1 hj).1; omega]
    rw [← hL]
    refine hsum.congr fun y => ?_
    exact (axisPower_smul_quaternionOuterData k m _ y).symm
  -- `Ψ_m = (x₀ᵐ/m!) I_m`
  set Ψ : ℕ → EuclideanPoint 4 → ℍ := fun m y => axisPower m (y 0) • Im m y
  have hΨs : ∀ m, ContDiff ℝ ∞ (Ψ m) := fun m => contDiff_axisPower_smul m (hImS m)
  have hΨD : ∀ m y, (quaternionDirac^[m + 1] (Ψ m)) y = 0 := fun m y =>
    quaternionDirac_iterate_axisPower_smul_eqOn_zero isOpen_univ (hImS m).contDiffOn
      (fun y _ => hImD m y) (Nat.lt_succ_self m) (mem_univ y)
  -- its growth
  have hΨg : ∀ m < k, ∃ C, ∀ y, ‖Ψ m y‖ ≤ C * (1 + euclideanNorm y) ^ m := fun m hm => by
    obtain ⟨C₁, hC₁⟩ := hObd m hm
    have hev := (hFlim m hm).eventually (Metric.ball_mem_nhds (L m) one_pos)
    rw [Filter.eventually_comap, eventually_atTop] at hev
    obtain ⟨R₁, hR₁⟩ := hev
    set R₂ := max R₁ (2 * ρ)
    obtain ⟨B, hB⟩ := (isCompact_euclideanClosedBall (0 : EuclideanPoint 4) R₂).exists_bound_of_continuousOn
      (hΨs m).continuous.continuousOn
    refine ⟨max B 0 + ‖L m‖ + 1 + |C₁|, fun y => ?_⟩
    have h1 : 1 ≤ (1 + euclideanNorm y) ^ m := one_le_pow₀ (by linarith [euclideanNorm_nonneg y])
    by_cases hy : euclideanNorm y ≤ R₂
    · have := hB y (show euclideanNorm (y - 0) ≤ R₂ by rw [sub_zero]; exact hy)
      have : ‖Ψ m y‖ ≤ (max B 0 + ‖L m‖ + 1 + |C₁|) * 1 := by
        rw [mul_one]
        linarith [le_max_left B 0, norm_nonneg (L m), abs_nonneg C₁]
      exact this.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    · rw [not_le] at hy
      have hyV : y ∈ V := show ρ < euclideanNorm y by
        linarith [le_max_right R₁ (2 * ρ)]
      have hF : ‖axisPower m (y 0) • F m y‖ ≤ ‖L m‖ + 1 := by
        have := hR₁ (euclideanNorm y) (by linarith [le_max_left R₁ (2 * ρ)]) y rfl
        rw [dist_eq_norm] at this
        calc _ = ‖(axisPower m (y 0) • F m y - L m) + L m‖ := by rw [sub_add_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (by linarith)
      have hax : |axisPower m (y 0)| ≤ (1 + euclideanNorm y) ^ m := by
        rw [axisPower, abs_div, abs_pow, Nat.abs_cast]
        refine (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos m))).trans (pow_le_pow_left₀ (abs_nonneg _) ?_ m)
        linarith [abs_apply_le_euclideanNorm y 0]
      have hOy : ‖axisPower m (y 0) • O m y‖ ≤ (1 + euclideanNorm y) ^ m * |C₁| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hax ((hC₁ y (by linarith [le_max_right R₁ (2 * ρ)])).trans (le_abs_self _))
          (norm_nonneg _) (by positivity)
      have hΨy : Ψ m y = axisPower m (y 0) • F m y + axisPower m (y 0) • O m y := by
        simp only [Ψ, hImF m hm y hyV, smul_add]
      rw [hΨy]
      refine (norm_add_le _ _).trans ?_
      have := le_max_right B 0
      nlinarith [norm_nonneg (L m), abs_nonneg C₁]
  -- the differences of `Ψ_m` vanish
  have hΔ : ∀ m < k, ∀ x h : EuclideanPoint 4, ∑ i ∈ Finset.range (m + 1 + 1),
      ((-1 : ℤ) ^ (m + 1 - i) * ((m + 1).choose i : ℤ)) • Ψ m (x + i • h) = 0 := fun m hm x h => by
    obtain ⟨C, hC⟩ := hΨg m hm
    exact sum_fwdDiff_quaternion_eq_zero (hΨs m) (hΨD m) hC x h
  -- along a ray
  have key : ∀ m < k, ∀ y, ρ < euclideanNorm y → ∀ t : ℝ, Ψ m (t • y) =
      ∑ d ∈ Finset.range (m - 2), t ^ (m - 3 - d) • (axisPower m (y 0) • T m d y) + L m := by
    intro m hm y hy
    have hy0 : y ≠ 0 := by
      rintro rfl; simp [euclideanNorm, euclideanNormSq] at hy; linarith
    set A : ℕ → ℍ := fun d => axisPower m (y 0) • T m d y
    set P : ℝ → ℍ := fun t => ∑ d ∈ Finset.range (m - 2), t ^ (m - 3 - d) • A d
    set r : ℝ → ℍ := fun t => Ψ m (t • y) - P t - L m
    -- `r → 0`
    obtain ⟨M, hM⟩ : ∃ M, ∀ d, ‖A d‖ ≤ M := by
      obtain ⟨M, hM⟩ := (hT m hm y hy).summable.tendsto_atTop_zero.norm.bddAbove_range
      exact ⟨‖axisPower m (y 0)‖ * M, fun d => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hM ⟨d, rfl⟩) (norm_nonneg _)⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have htail : ∀ t : ℝ, 2 ≤ t →
        ‖axisPower m ((t • y) 0) • O m (t • y) - P t‖ ≤ 2 * M * t⁻¹ := fun t ht => by
      have ht0 : 0 < t := by linarith
      have hty : ρ < euclideanNorm (t • y) := by
        rw [euclideanNorm_smul, abs_of_pos ht0]; nlinarith
      have hS := ((hT m hm _ hty).const_smul (axisPower m ((t • y) 0)))
      simp only [hThom m _ y ht0, smul_smul] at hS
      have hS' : HasSum (fun d => (t ^ m * (t ^ (d + 3))⁻¹) • A d)
          (axisPower m ((t • y) 0) • O m (t • y)) := by
        refine hS.congr_fun fun d => ?_
        simp only [A, smul_smul, Pi.smul_apply, smul_eq_mul, axisPower_mul]
        ring_nf
      have hP : P t = ∑ d ∈ Finset.range (m - 2), (t ^ m * (t ^ (d + 3))⁻¹) • A d :=
        Finset.sum_congr rfl fun d hd => by
          have hd' := Finset.mem_range.1 hd
          congr 1
          rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ ht0.ne'), ← pow_add]
          congr 1; omega
      rw [hP]
      have hR := (hasSum_nat_add_iff' (m - 2)).2 hS'
      refine hR.norm_le_of_bounded ((hasSum_geometric_of_lt_one (inv_nonneg.2 ht0.le)
        (inv_lt_one_of_one_lt₀ (by linarith))).mul_left (t⁻¹ * M)) (fun d => ?_) |>.trans ?_
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hpow : t ^ m * (t ^ (d + (m - 2) + 3))⁻¹ ≤ t⁻¹ * t⁻¹ ^ d := by
          have h1 : t ^ m ≤ t ^ (m - 2 + 2) := pow_le_pow_right₀ (by linarith) (by omega)
          calc t ^ m * (t ^ (d + (m - 2) + 3))⁻¹ ≤ t ^ (m - 2 + 2) * (t ^ (d + (m - 2) + 3))⁻¹ :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = t⁻¹ * t⁻¹ ^ d := by
                rw [show d + (m - 2) + 3 = (m - 2 + 2) + (d + 1) by omega, pow_add t (m - 2 + 2), mul_inv,
                  ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0.ne'), one_mul, pow_succ, mul_inv,
                  ← inv_pow, mul_comm]
        calc t ^ m * (t ^ (d + (m - 2) + 3))⁻¹ * ‖A (d + (m - 2))‖ ≤ t⁻¹ * t⁻¹ ^ d * M :=
              mul_le_mul hpow (hM _) (norm_nonneg _) (by positivity)
          _ = t⁻¹ * M * t⁻¹ ^ d := by ring
      · have h2 : (1 - t⁻¹)⁻¹ ≤ 2 := by
          have hti : t⁻¹ ≤ 1 / 2 := by
            rw [inv_eq_one_div, div_le_div_iff₀ ht0 (by norm_num)]; linarith
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        calc t⁻¹ * M * (1 - t⁻¹)⁻¹ ≤ t⁻¹ * M * 2 :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * M * t⁻¹ := by ring
    have hr : Tendsto r atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => axisPower m ((t • y) 0) • F m (t • y) - L m) atTop (𝓝 0) := by
        have := ((hFlim m hm).comp (tendsto_smul_comap_euclideanNorm hy0)).sub_const (L m)
        rwa [sub_self] at this
      have h2 : Tendsto (fun t : ℝ => axisPower m ((t • y) 0) • O m (t • y) - P t) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (eventually_ge_atTop 2 |>.mono htail) ?_
        simpa using (tendsto_inv_atTop_zero.const_mul (2 * M))
      have := h1.add h2
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with t ht
      have hty : t • y ∈ V := show ρ < euclideanNorm (t • y) by
        rw [euclideanNorm_smul, abs_of_pos (by linarith)]; nlinarith
      simp only [r, Ψ, hImF m hm _ hty, smul_add]
      abel
    -- its differences vanish
    have hr0 : ∀ t, r t = 0 := fun t => eq_zero_of_sum_fwdDiff_eq_zero hr (n := m + 1) fun h hh => by
      simp only [r, smul_sub, Finset.sum_sub_distrib]
      have e1 : ∑ i ∈ Finset.range (m + 1 + 1), ((-1 : ℤ) ^ (m + 1 - i) * ((m + 1).choose i : ℤ)) •
          Ψ m ((t + i * h) • y) = 0 := by
        rw [← hΔ m hm (t • y) (h • y)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_smul, show ((i : ℝ) * h) • y = i • (h • y) by
          rw [mul_smul, Nat.cast_smul_eq_nsmul]]
      have e2 : ∑ i ∈ Finset.range (m + 1 + 1), ((-1 : ℤ) ^ (m + 1 - i) * ((m + 1).choose i : ℤ)) •
          P (t + i * h) = 0 := by
        simp only [P, Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun d _ => sum_fwdDiff_pow_smul_eq_zero (by omega) t hh _
      have e3 : ∑ i ∈ Finset.range (m + 1 + 1), ((-1 : ℤ) ^ (m + 1 - i) * ((m + 1).choose i : ℤ)) •
          L m = 0 := by
        have := sum_fwdDiff_pow_smul_eq_zero (e := 0) (n := m + 1) (by omega) t hh (L m)
        simpa using this
      rw [e1, e2, e3, sub_zero, sub_zero]
    intro t
    have := hr0 t
    simp only [r] at this
    rw [sub_sub, sub_eq_zero] at this
    exact this
  -- the coefficients `P` vanish for `m ≥ 1`
  have hA : ∀ m < k, ∀ y, ρ < euclideanNorm y → ∀ d < m - 2, axisPower m (y 0) • T m d y = 0 := by
    intro m hm y hy d hd
    have hm1 : 1 ≤ m := by omega
    refine eq_zero_of_sum_pow_smul_eq_pow_smul (m - 2) (n := m) (by omega)
      (γ := fun d => axisPower m (y 0) • T m d y) (φ := fun t => axisPower m (y 0) • Im m (t • y))
      (by have := (hImS m).continuous; fun_prop) (fun t => ?_) d hd
    have := key m hm y hy t
    simp only [L, show m ≠ 0 by omega, ↓reduceIte, add_zero] at this
    rw [show ∑ d ∈ Finset.range (m - 2), t ^ (m - 2 - 1 - d) • (axisPower m (y 0) • T m d y) =
      ∑ d ∈ Finset.range (m - 2), t ^ (m - 3 - d) • (axisPower m (y 0) • T m d y) from
        Finset.sum_congr rfl fun d _ => by congr 2, ← this]
    simp only [Ψ, smul_smul, Pi.smul_apply, smul_eq_mul, axisPower_mul]
  -- so `Ψ_m = δ_{m0} c`
  have hΨL : ∀ m < k, ∀ z, Ψ m z = L m := fun m hm z => by
    obtain ⟨y, hy, t, rfl⟩ := exists_eq_smul_of_lt_euclideanNorm hρ z
    rw [key m hm y hy t, Finset.sum_eq_zero fun d hd => by
      rw [hA m hm y hy d (Finset.mem_range.1 hd), smul_zero], zero_add]
  refine ⟨fun y => ?_, fun m hm d hd y hy => ?_⟩
  · have h := sum_axisPower_smul_quaternionOuterData hk (fun j => quaternionDirac^[j] I) y
    simp only [Function.iterate_zero, id] at h
    rw [← h]
    change ∑ m ∈ Finset.range k, Ψ m y = c
    rw [Finset.sum_congr rfl fun m hm => hΨL m (Finset.mem_range.1 hm) y]
    simp [L, Finset.mem_range.2 hk]
  · have := hA m hm y hy d (by omega)
    have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
    rw [axisPower, div_eq_mul_inv, mul_comm, mul_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hfac)

@[deprecated (since := "2026-11-18")] alias quaternion_infinity_core :=
  quaternionDirac_iterate_entire_eq_const_of_tendsto

end CliffordAnalysis
