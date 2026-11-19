/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionInfinityPoles
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionTaylorUnique

/-!
# The axial kernels `x̄ x₀ᵐ/ρ⁴` at `0` and at `∞`

[Bra78, §5, Examples (i)–(iii)]: `E_m(x) = x̄ x₀ᵐ/|x|⁴ = (x₀ᵐ/m!) Q_∅(x) b_m`, `Q_∅ = −g₁` and
`b_m = −2π² m!` (`quaternionAxialKernel_eq`), is left-`(k)`-monogenic off `0` for `m < k`; it is
left-`(k)`-monogenic at `∞` with value `0` for `m < 3`
(`isQuaternionMonogenicAtInfinity_quaternionAxialKernel`) and not for `m = 3`, where `∞` is a pole
of the second kind (`isQuaternionPoleSecondKindInfinity_quaternionAxialKernel_three`); `0` is a
pole of order `1` (`isQuaternionPole_quaternionAxialKernel`), with residue `1` for `m = 0` and `0`
otherwise (`quaternionResidue_quaternionAxialKernel`), so `Res(∞) = −Res(0)`.

## The argument

`Dʲ E_m = (x₀^{m−j}/(m−j)!) Q_∅ b_m`, so `|x₀ʲ DʲE_m| ≤ m! |x|ᵐ/|x|³`; the data
`∑_j ((−x₀)ʲ/j!) DʲE_m` of the residue collapse to `δ_{m0} Q_∅ b_m`
(`outerData_axisPower_smul`), and `∫_{|u|=ρ} dσ_u g₁(u) b = b`
(`quaternionBallFlux_one_quaternionKernel_one_mul`). At `0`, `DᵐE_m = Q_∅ b_m` is unbounded, so
`0` is a non-monogenic point, and `isQuaternionPole_of_eqOn` gives the order.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

/-- The paper's `x̄ x₀ᵐ/ρ⁴` [Bra78, §5]. -/
def quaternionAxialKernel (m : ℕ) (x : EuclideanPoint 4) : ℍ :=
  (x 0 ^ m / euclideanNormSq x ^ 2) • star (quaternionPoint x)

/-- The coefficient `b_m = −2π² m!` of `E_m` in the outer function `Q_∅`. -/
def quaternionAxialCoeff (m : ℕ) : ℍ := ((-(2 * Real.pi ^ 2 * m.factorial) : ℝ) : ℍ)

/-- The empty sequence. -/
abbrev emptySeq : Fin 0 → Fin 3 := Fin.elim0

theorem quaternionOuterFunction_emptySeq (x : EuclideanPoint 4) :
    quaternionOuterFunction emptySeq x = -quaternionKernel 1 x := by
  simp [quaternionOuterFunction, quaternionPartialWord]

theorem quaternionAxialKernel_eq (m : ℕ) (x : EuclideanPoint 4) :
    quaternionAxialKernel m x =
      axisPower m (x 0) • (quaternionOuterFunction emptySeq x * quaternionAxialCoeff m) := by
  rw [quaternionOuterFunction_emptySeq, quaternionAxialCoeff, Quaternion.mul_coe_eq_smul,
    quaternionAxialKernel, quaternionKernel, smul_neg, neg_smul, neg_neg, smul_smul, smul_smul]
  congr 1
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  simp only [axisPower, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  field_simp

theorem quaternionAxialKernel_funext (m : ℕ) :
    quaternionAxialKernel m =
      fun x => axisPower m (x 0) • (quaternionOuterFunction emptySeq x * quaternionAxialCoeff m) :=
  funext (quaternionAxialKernel_eq m)

/-- **`E_m` is left-`(k)`-monogenic off `0`**, `m < k`. -/
theorem quaternionAxialKernel_spec {m k : ℕ} (hmk : m < k) :
    ContDiffOn ℝ ∞ (quaternionAxialKernel m) {x | 0 < euclideanNorm x} ∧
      EqOn (quaternionDirac^[k] (quaternionAxialKernel m)) 0 {x | 0 < euclideanNorm x} := by
  have h := isQuaternionOuterType_outerTerm hmk le_rfl emptySeq (quaternionAxialCoeff m)
  rw [quaternionAxialKernel_funext]
  exact ⟨h.1, h.2.1⟩

theorem quaternionDirac_iterate_quaternionAxialKernel (m j : ℕ) {y : EuclideanPoint 4}
    (hy : y ≠ 0) : (quaternionDirac^[j] (quaternionAxialKernel m)) y =
      if j ≤ m then axisPower (m - j) (y 0) • (quaternionOuterFunction emptySeq y * quaternionAxialCoeff m)
      else 0 := by
  rw [quaternionAxialKernel_funext]
  exact quaternionDirac_iterate_outerTerm m j emptySeq _ hy

theorem norm_quaternionOuterFunction_emptySeq_mul_axialCoeff (m : ℕ) (y : EuclideanPoint 4) :
    ‖quaternionOuterFunction emptySeq y * quaternionAxialCoeff m‖ = m.factorial * (euclideanNorm y ^ 3)⁻¹ := by
  rw [norm_mul, quaternionOuterFunction_emptySeq, norm_neg, norm_quaternionKernel_one, quaternionAxialCoeff,
    Quaternion.norm_coe, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  field_simp

/-- `|x₀ʲ DʲE_m(y)| ≤ m! |y|ᵐ/|y|³`. -/
theorem norm_smul_quaternionDirac_iterate_quaternionAxialKernel_le (m j : ℕ) {y : EuclideanPoint 4}
    (hy : y ≠ 0) :
    ‖(y 0) ^ j • (quaternionDirac^[j] (quaternionAxialKernel m)) y‖ ≤
      m.factorial * euclideanNorm y ^ m * (euclideanNorm y ^ 3)⁻¹ := by
  rw [quaternionDirac_iterate_quaternionAxialKernel m j hy]
  split_ifs with h
  · rw [norm_smul, norm_smul, norm_quaternionOuterFunction_emptySeq_mul_axialCoeff, norm_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, axisPower, abs_div, abs_pow, Nat.abs_cast]
    have h0 := abs_apply_le_euclideanNorm y 0
    have h1 : |y 0| ^ j * (|y 0| ^ (m - j) / ((m - j).factorial : ℝ)) ≤ euclideanNorm y ^ m := by
      rw [show euclideanNorm y ^ m = euclideanNorm y ^ j * euclideanNorm y ^ (m - j) by
        rw [← pow_add]; congr 1; omega]
      refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h0 j) ((div_le_self (by positivity)
        (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans (pow_le_pow_left₀ (abs_nonneg _) h0 _))
        (by positivity) (pow_nonneg (euclideanNorm_nonneg y) j)
    have hn3 : 0 ≤ (m.factorial : ℝ) * (euclideanNorm y ^ 3)⁻¹ :=
      mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (pow_nonneg (euclideanNorm_nonneg y) 3))
    calc |y 0| ^ j * (|y 0| ^ (m - j) / ((m - j).factorial : ℝ) *
          (m.factorial * (euclideanNorm y ^ 3)⁻¹)) =
        (|y 0| ^ j * (|y 0| ^ (m - j) / ((m - j).factorial : ℝ))) *
          (m.factorial * (euclideanNorm y ^ 3)⁻¹) := by ring
      _ ≤ euclideanNorm y ^ m * (m.factorial * (euclideanNorm y ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_right h1 hn3
      _ = _ := by ring
  · simp only [smul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (euclideanNorm_nonneg y) m))
      (inv_nonneg.2 (pow_nonneg (euclideanNorm_nonneg y) 3))

/-- **`E_m`, `m < 3`, is left-`(k)`-monogenic at `∞` with value `0`** [Bra78, §5 (i)–(ii)]. -/
theorem isQuaternionMonogenicAtInfinity_quaternionAxialKernel {m k : ℕ} (hm : m < 3)
    (hmk : m < k) : IsQuaternionMonogenicAtInfinity k (quaternionAxialKernel m) 0 := by
  have hlim : ∀ j, Tendsto (fun y => (y 0) ^ j • (quaternionDirac^[j] (quaternionAxialKernel m)) y)
      (comap euclideanNorm atTop) (𝓝 0) := fun j => by
    have hev : ∀ᶠ y in comap euclideanNorm atTop, ‖(y 0) ^ j •
        (quaternionDirac^[j] (quaternionAxialKernel m)) y‖ ≤ m.factorial / euclideanNorm y :=
      Filter.eventually_comap.2 (eventually_atTop.2 ⟨1, fun b hb y hy => by
        have hy1 : 1 ≤ euclideanNorm y := hy ▸ hb
        have hy0 : y ≠ 0 := ne_zero_of_lt_euclideanNorm le_rfl (by linarith)
        have hpos : 0 < euclideanNorm y := by linarith
        refine (norm_smul_quaternionDirac_iterate_quaternionAxialKernel_le m j hy0).trans ?_
        have h2 : euclideanNorm y ^ m * (euclideanNorm y ^ 3)⁻¹ ≤ (euclideanNorm y)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hpos 3),
            show (euclideanNorm y)⁻¹ * euclideanNorm y ^ 3 = euclideanNorm y ^ 2 by
              field_simp]
          exact pow_le_pow_right₀ hy1 (by omega)
        rw [div_eq_mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)⟩)
    exact squeeze_zero_norm' hev (tendsto_const_nhds.div_atTop tendsto_comap)
  refine ⟨⟨0, ((quaternionAxialKernel_spec hmk).1).of_le (by exact_mod_cast le_top),
    (quaternionAxialKernel_spec hmk).2⟩, by simpa using hlim 0, fun j _ _ => hlim j⟩

/-! ## Residues -/

theorem quaternionPoint_smul (c : ℝ) (y : EuclideanPoint 4) :
    quaternionPoint (c • y) = c • quaternionPoint y := by
  ext <;> simp [quaternionPoint]

/-- **`∫_{|u|=ρ} dσ_u g₁(u) b = b`**. -/
theorem quaternionBallFlux_one_quaternionKernel_one_mul {ρ : ℝ} (hρ : 0 < ρ) (b : ℍ) :
    quaternionBallFlux 0 ρ (fun _ => 1) (fun u => quaternionKernel 1 u * b) = b := by
  have hpt : ∀ u : unitSphere 4, ρ ^ 3 • ((fun _ => (1 : ℍ)) ((0 : EuclideanPoint 4) + ρ • 𝔢 u) *
      quaternionPoint (𝔢 u) * (quaternionKernel 1 ((0 : EuclideanPoint 4) + ρ • 𝔢 u) * b)) =
      (2 * Real.pi ^ 2)⁻¹ • b := fun u => by
    set q := quaternionPoint (𝔢 u)
    have hq : q * star q = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_quaternionPoint_sphere]
      simp
    have hN1 : euclideanNormSq (𝔢 u) = 1 := by
      rw [← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 u.2, one_pow]
    have hK : quaternionKernel 1 (𝔢 u) = (2 * Real.pi ^ 2)⁻¹ • star q := by
      simp [quaternionKernel, hN1, q]
    rw [zero_add, quaternionKernel_one_smul hρ, hK, one_mul, smul_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← mul_assoc q (star q) b, hq, one_mul]
    congr 1
    field_simp
  rw [quaternionBallFlux, integral_congr_ae (Eventually.of_forall hpt), integral_const, smul_smul,
    sphereMeasure_real_univ_four, mul_inv_cancel₀ (by positivity), one_smul]

/-- **The data of the residue of `E_m` collapse**: `∑_{j<k} ((−u₀)ʲ/j!) DʲE_m(u) = δ_{m0} Q_∅(u) b_m`. -/
theorem sum_quaternionDirac_iterate_quaternionAxialKernel {m k : ℕ} (hmk : m < k)
    {u : EuclideanPoint 4} (hu : u ≠ 0) :
    ∑ j ∈ Finset.range k, ((-u 0) ^ j / j.factorial) • (quaternionDirac^[j] (quaternionAxialKernel m)) u =
      if m = 0 then quaternionOuterFunction emptySeq u * quaternionAxialCoeff m else 0 := by
  have hV : IsOpen {x : EuclideanPoint 4 | x ≠ 0} := isOpen_ne
  have hP : ContDiffOn ℝ ∞ (fun x => quaternionOuterFunction emptySeq x * quaternionAxialCoeff m)
      {x | x ≠ 0} := (contDiffOn_quaternionOuterFunction emptySeq).mul contDiffOn_const
  have hPD : EqOn (quaternionDirac fun x => quaternionOuterFunction emptySeq x * quaternionAxialCoeff m) 0
      {x | x ≠ 0} := fun x hx => quaternionDirac_quaternionOuterFunction_mul emptySeq _ hx
  have h := outerData_axisPower_smul hV hP hPD hmk 0 hu
  rw [← quaternionAxialKernel_funext] at h
  simp only [quaternionOuterData, Nat.sub_zero, ← Finset.range_eq_Ico] at h
  rw [h]
  simp only [eq_comm (a := 0)]

/-- **The residue of `E_m` at `0`** [Bra78, §5]: `Res(0) = 1` for `m = 0`, `0` otherwise, on every
sphere. -/
theorem quaternionResidue_quaternionAxialKernel {m k : ℕ} (hmk : m < k) {ρ : ℝ} (hρ : 0 < ρ) :
    quaternionResidue k (quaternionAxialKernel m) 0 ρ = if m = 0 then 1 else 0 := by
  rw [quaternionResidue, quaternionBallFlux_congr_right _ (ψ' := fun u =>
    if m = 0 then quaternionOuterFunction emptySeq u * quaternionAxialCoeff m else 0) fun u =>
      sum_quaternionDirac_iterate_quaternionAxialKernel hmk (u := (0 : EuclideanPoint 4) + ρ • 𝔢 u)
        (ne_zero_of_lt_euclideanNorm le_rfl (by rw [euclideanNorm_zero_add_smul_sphere hρ.le]; exact hρ))]
  split_ifs with h
  · subst h
    simp only [quaternionOuterFunction_emptySeq, neg_mul, ← mul_neg]
    rw [quaternionBallFlux_one_quaternionKernel_one_mul hρ, quaternionAxialCoeff]
    have hπ : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_zero, Nat.cast_one, mul_one, Quaternion.coe_neg, neg_neg, Quaternion.smul_coe,
      inv_mul_cancel₀ hπ, Quaternion.coe_one]
  · simp [quaternionBallFlux]

/-- **`Res(∞) = −Res(0)`** for `E_m`. -/
theorem quaternionResidueInfinity_quaternionAxialKernel {m k : ℕ} (hmk : m < k) {ρ : ℝ}
    (hρ : 0 < ρ) : quaternionResidueInfinity k (quaternionAxialKernel m) ρ = if m = 0 then -1 else 0 := by
  rw [quaternionResidueInfinity, quaternionResidue_quaternionAxialKernel hmk hρ]
  split_ifs <;> simp

theorem quaternionAxialKernel_zero :
    quaternionAxialKernel 0 = fun x => (euclideanNormSq x ^ 2)⁻¹ • star (quaternionPoint x) := by
  funext x; simp [quaternionAxialKernel]

/-! ## The pole at `0` -/

/-- The unit vector `e₀`. -/
abbrev unitE0 : EuclideanPoint 4 := Pi.single 0 1

theorem euclideanNorm_unitE0 : euclideanNorm unitE0 = 1 := by
  simp [euclideanNorm, euclideanNormSq, Pi.single_apply]

/-- **`0` is a non-left-`(k)`-monogenic point of `E_m`**: `DᵐE_m = Q_∅ b_m` is unbounded near `0`. -/
theorem isQuaternionNonMonogenicPoint_quaternionAxialKernel (m k : ℕ) :
    IsQuaternionNonMonogenicPoint k (quaternionAxialKernel m) 0 := by
  rintro ⟨V, hV, h0, hf, hD⟩
  have hs := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hV hf hD
  have hc : ContinuousAt (quaternionDirac^[m] (quaternionAxialKernel m)) 0 :=
    ((contDiffOn_quaternionDirac_iterate (m := 0) m hV (hs.of_le (by exact_mod_cast le_top))).continuousOn).continuousAt
      (hV.mem_nhds h0)
  have hpath : Tendsto (fun t : ℝ => t • unitE0) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • unitE0) (𝓝 0) (𝓝 ((0 : ℝ) • unitE0)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := (hc.tendsto.comp hpath).norm
  have h2 : Tendsto (fun t : ℝ => ‖(quaternionDirac^[m] (quaternionAxialKernel m)) (t • unitE0)‖)
      (𝓝[>] 0) atTop := by
    have hcube : Tendsto (fun t : ℝ => t ^ 3) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ?_⟩
      · have := ((continuous_pow 3).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      · exact pow_pos ht 3
    refine ((tendsto_inv_nhdsGT_zero.comp hcube).const_mul_atTop
      (by positivity : (0 : ℝ) < m.factorial)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t • unitE0 ≠ 0 := smul_ne_zero (ne_of_gt ht) (by simp [unitE0])
    rw [Function.comp_apply, quaternionDirac_iterate_quaternionAxialKernel m m ht0]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, axisPower_zero, one_smul]
    rw [norm_quaternionOuterFunction_emptySeq_mul_axialCoeff, euclideanNorm_smul,
      euclideanNorm_unitE0, mul_one, abs_of_pos ht]
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ h1

/-- **`0` is a left-`(k)`-pole of order `1` of `E_m`**, `m < k` [Bra78, §5]. -/
theorem isQuaternionPole_quaternionAxialKernel {m k : ℕ} (hmk : m < k) :
    IsQuaternionPole k (quaternionAxialKernel m) 0 1 := by
  set b : (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ := fun _ j _ => if j = m then quaternionAxialCoeff m else 0
  have hpp : ∀ x, quaternionPrincipalPart k 1 b (x - 0) = quaternionAxialKernel m x := fun x => by
    have hs : ∀ g : (Fin 0 → Fin 3) → ℍ, ∑ s, g s = g emptySeq := fun g =>
      Fintype.sum_eq_single emptySeq (fun s hs => absurd (Subsingleton.elim s emptySeq) hs)
    rw [sub_zero, quaternionPrincipalPart, Finset.sum_range_one, quaternionAxialKernel_eq]
    simp only [hs, b, mul_ite, mul_zero, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq' (Finset.range k) m]
    simp [Finset.mem_range.2 hmk]
  have hk : 0 < k := by omega
  refine isQuaternionPole_of_eqOn one_pos (b := b) (h := fun _ => 0) one_pos contDiffOn_const
    (fun y _ => by rw [quaternionDirac_iterate_const 0 hk]) (fun x _ => by
      show _ = quaternionPrincipalPart k 1 b (x - 0) + 0
      rw [hpp, add_zero]) ?_
  simp only [hpp]
  exact isQuaternionNonMonogenicPoint_quaternionAxialKernel m k

/-! ## `m = 3` at `∞` -/

theorem quaternionAxialKernel_three_smul_unitE0 {t : ℝ} (ht : 0 < t) :
    quaternionAxialKernel 3 (t • unitE0) = 1 := by
  have ht' : t ≠ 0 := ht.ne'
  ext <;> simp [quaternionAxialKernel, quaternionPoint, euclideanNormSq, Pi.single_apply]
  field_simp

theorem quaternionAxialKernel_smul_unitE1 (m : ℕ) (hm : 0 < m) (t : ℝ) :
    quaternionAxialKernel m (t • (Pi.single 1 1 : EuclideanPoint 4)) = 0 := by
  simp [quaternionAxialKernel, zero_pow hm.ne']

/-- **`E₃` has no limit at `∞`** [Bra78, §5 (iii)]: `E₃ = 1` on the `x₀`-axis and `0` on the
`x₁`-axis. -/
theorem not_tendsto_quaternionAxialKernel_three :
    ¬ ∃ c, Tendsto (quaternionAxialKernel 3) (comap euclideanNorm atTop) (𝓝 c) := by
  rintro ⟨c, hc⟩
  have h0 : (unitE0 : EuclideanPoint 4) ≠ 0 := by simp [unitE0]
  have h1 : (Pi.single 1 1 : EuclideanPoint 4) ≠ 0 := by
    intro h; have := congrFun h 1; simp at this
  have hA := hc.comp (tendsto_smul_comap_euclideanNorm h0)
  have hB := hc.comp (tendsto_smul_comap_euclideanNorm h1)
  have hA1 : c = 1 := tendsto_nhds_unique hA (tendsto_const_nhds.congr' (eventually_gt_atTop 0
    |>.mono fun t ht => (quaternionAxialKernel_three_smul_unitE0 ht).symm))
  have hB0 : c = 0 := tendsto_nhds_unique hB (tendsto_const_nhds.congr'
    (Eventually.of_forall fun t => (quaternionAxialKernel_smul_unitE1 3 (by norm_num) t).symm))
  exact one_ne_zero (hA1.symm.trans hB0)

/-- `∞` is not a left-`(k)`-monogenic point of `E₃`. -/
theorem not_isQuaternionMonogenicAtInfinity_quaternionAxialKernel_three (k : ℕ) :
    ¬ ∃ c, IsQuaternionMonogenicAtInfinity k (quaternionAxialKernel 3) c := fun ⟨c, h⟩ =>
  not_tendsto_quaternionAxialKernel_three ⟨c, h.2.1⟩

/-- **`∞` is a left-`(4)`-pole of the second kind of `E₃`** [Bra78, §5 (iii)]: the term
`Q_∅(x) ∫ dσ D³E₃` of the second series, with `m = 3 ≥ 0 + 3`, is `−Q_∅(x) b₃ ≠ 0`. -/
theorem isQuaternionPoleSecondKindInfinity_quaternionAxialKernel_three :
    IsQuaternionPoleSecondKindInfinity 4 (quaternionAxialKernel 3) := by
  have hnear : IsQuaternionMonogenicNearInfinity 4 (quaternionAxialKernel 3) 1 := by
    refine ⟨one_pos, fun r _ _ => ?_⟩
    have hsub : euclideanAnnulus (0 : EuclideanPoint 4) 1⁻¹ r⁻¹ ⊆ {x | 0 < euclideanNorm x} :=
      fun x hx => by
        have := hx.1; rw [sub_zero, inv_one] at this
        show 0 < euclideanNorm x; linarith
    exact ⟨((quaternionAxialKernel_spec (by norm_num : 3 < 4)).1.mono hsub).of_le
      (by norm_num), (quaternionAxialKernel_spec (by norm_num : 3 < 4)).2.mono hsub⟩
  refine ⟨⟨not_isQuaternionMonogenicAtInfinity_quaternionAxialKernel_three 4, 1, hnear⟩, 1, hnear,
    fun ρ hρ => ⟨3, by norm_num, 0, by norm_num, unitE0, by simp [unitE0], ?_⟩⟩
  rw [inv_one] at hρ
  have hρ0 : 0 < ρ := by linarith
  have hdata : ∀ u : unitSphere 4, ∑ j ∈ Finset.Ico 3 4,
      ((-(((0 : EuclideanPoint 4) + ρ • 𝔢 u) 0 - (0 : EuclideanPoint 4) 0)) ^ (j - 3) /
        ((j - 3).factorial : ℝ)) •
        (quaternionDirac^[j] (quaternionAxialKernel 3)) ((0 : EuclideanPoint 4) + ρ • 𝔢 u) =
      quaternionKernel 1 ((0 : EuclideanPoint 4) + ρ • 𝔢 u) * -quaternionAxialCoeff 3 := fun u => by
    have hu : (0 : EuclideanPoint 4) + ρ • 𝔢 u ≠ 0 := ne_zero_of_lt_euclideanNorm le_rfl
      (by rw [euclideanNorm_zero_add_smul_sphere hρ0.le]; exact hρ0)
    simp only [show Finset.Ico 3 4 = {3} by rfl, Finset.sum_singleton, Nat.sub_self,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
    rw [quaternionDirac_iterate_quaternionAxialKernel 3 3 hu]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, axisPower_zero, one_smul]
    rw [quaternionOuterFunction_emptySeq, neg_mul, mul_neg]
  simp only [quaternionSecondSeriesTerm]
  rw [Fintype.sum_eq_single emptySeq (fun s hs => absurd (Subsingleton.elim s emptySeq) hs)]
  have hfp : (fun u => fueterProduct emptySeq (u - 0)) = fun _ => (1 : ℍ) := by
    funext u; simp [fueterProduct]
  rw [hfp, quaternionBallFlux_congr_right _ (ψ' := fun u => quaternionKernel 1 u * -quaternionAxialCoeff 3) hdata,
    quaternionBallFlux_one_quaternionKernel_one_mul hρ0,
    sub_zero, quaternionOuterFunction_emptySeq]
  have hK : quaternionKernel 1 unitE0 ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [norm_quaternionKernel_one, euclideanNorm_unitE0, norm_zero] at this
    simp at this
  have hb : quaternionAxialCoeff 3 ≠ 0 := by
    rw [quaternionAxialCoeff, Ne, ← Quaternion.coe_zero, Quaternion.coe_inj]
    exact neg_ne_zero.2 (by positivity)
  simpa using mul_ne_zero (neg_ne_zero.2 hK) (neg_ne_zero.2 hb)

/-! ## The examples of [Bra78, §5] -/

/-- [Bra78, §5 (i)]: `E₀ = x̄/ρ⁴`. -/
theorem quaternionAxialKernel_example_zero :
    (ContDiffOn ℝ ∞ (quaternionAxialKernel 0) {x | 0 < euclideanNorm x} ∧
      EqOn (quaternionDirac^[1] (quaternionAxialKernel 0)) 0 {x | 0 < euclideanNorm x}) ∧
    IsQuaternionMonogenicAtInfinity 1 (quaternionAxialKernel 0) 0 ∧
    (∀ ρ, 0 < ρ → quaternionResidueInfinity 1 (quaternionAxialKernel 0) ρ = -1) ∧
    IsQuaternionPole 1 (quaternionAxialKernel 0) 0 1 ∧
    ∀ ρ, 0 < ρ → quaternionResidue 1 (quaternionAxialKernel 0) 0 ρ = 1 :=
  ⟨quaternionAxialKernel_spec one_pos,
    isQuaternionMonogenicAtInfinity_quaternionAxialKernel (by norm_num) one_pos,
    fun ρ hρ => by simpa using quaternionResidueInfinity_quaternionAxialKernel one_pos hρ,
    isQuaternionPole_quaternionAxialKernel one_pos,
    fun ρ hρ => by simpa using quaternionResidue_quaternionAxialKernel one_pos hρ⟩

/-- [Bra78, §5 (ii)]: `E₂ = x̄ x₀²/ρ⁴`, `k = 3`. -/
theorem quaternionAxialKernel_example_two :
    (ContDiffOn ℝ ∞ (quaternionAxialKernel 2) {x | 0 < euclideanNorm x} ∧
      EqOn (quaternionDirac^[3] (quaternionAxialKernel 2)) 0 {x | 0 < euclideanNorm x}) ∧
    IsQuaternionMonogenicAtInfinity 3 (quaternionAxialKernel 2) 0 ∧
    (∀ ρ, 0 < ρ → quaternionResidueInfinity 3 (quaternionAxialKernel 2) ρ = 0) ∧
    IsQuaternionPole 3 (quaternionAxialKernel 2) 0 1 ∧
    ∀ ρ, 0 < ρ → quaternionResidue 3 (quaternionAxialKernel 2) 0 ρ = 0 :=
  ⟨quaternionAxialKernel_spec (by norm_num),
    isQuaternionMonogenicAtInfinity_quaternionAxialKernel (by norm_num) (by norm_num),
    fun ρ hρ => by simpa using quaternionResidueInfinity_quaternionAxialKernel (by norm_num : 2 < 3) hρ,
    isQuaternionPole_quaternionAxialKernel (by norm_num),
    fun ρ hρ => by simpa using quaternionResidue_quaternionAxialKernel (by norm_num : 2 < 3) hρ⟩

/-- [Bra78, §5 (iii)]: `E₃ = x̄ x₀³/ρ⁴`, `k = 4`. -/
theorem quaternionAxialKernel_example_three :
    (ContDiffOn ℝ ∞ (quaternionAxialKernel 3) {x | 0 < euclideanNorm x} ∧
      EqOn (quaternionDirac^[4] (quaternionAxialKernel 3)) 0 {x | 0 < euclideanNorm x}) ∧
    (¬ ∃ c, Tendsto (quaternionAxialKernel 3) (comap euclideanNorm atTop) (𝓝 c)) ∧
    IsQuaternionPoleSecondKindInfinity 4 (quaternionAxialKernel 3) ∧
    (∀ ρ, 0 < ρ → quaternionResidueInfinity 4 (quaternionAxialKernel 3) ρ = 0) ∧
    IsQuaternionPole 4 (quaternionAxialKernel 3) 0 1 ∧
    ∀ ρ, 0 < ρ → quaternionResidue 4 (quaternionAxialKernel 3) 0 ρ = 0 :=
  ⟨quaternionAxialKernel_spec (by norm_num), not_tendsto_quaternionAxialKernel_three,
    isQuaternionPoleSecondKindInfinity_quaternionAxialKernel_three,
    fun ρ hρ => by simpa using quaternionResidueInfinity_quaternionAxialKernel (by norm_num : 3 < 4) hρ,
    isQuaternionPole_quaternionAxialKernel (by norm_num),
    fun ρ hρ => by simpa using quaternionResidue_quaternionAxialKernel (by norm_num : 3 < 4) hρ⟩

/-! ## Example (iv): a homogeneous `(k)`-monogenic polynomial -/

theorem quaternionPartialWord_eqOn {U : Set (EuclideanPoint 4)} (hU : IsOpen U) :
    ∀ {n : ℕ} (s : Fin n → Fin 4) {Q Q' : EuclideanPoint 4 → ℍ}, EqOn Q Q' U →
      EqOn (quaternionPartialWord s Q) (quaternionPartialWord s Q') U
  | 0, _, _, _, h => h
  | n + 1, s, Q, Q', h => by
    have hp : EqOn (quaternionPartial (s 0) Q) (quaternionPartial (s 0) Q') U := fun x hx => by
      simp only [quaternionPartial,
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h).fderiv_eq]
    exact quaternionPartialWord_eqOn hU (Fin.tail s) hp

@[deprecated (since := "2026-11-18")] alias quaternionIterPartial_eqOn := quaternionPartialWord_eqOn

/-- The paper's `f(x) = ∑_{m<k} ∑_{(l)} (x₀ᵐ/m!) P_{l₁…l_{n−m}}(x) a^{(m)}_{l₁…l_{n−m}}`, `n` fixed,
`P_l = (1/(n−m)!) ∑_σ z_{l∘σ}`. -/
def quaternionHomogeneousEntire (k n : ℕ) (a : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ)
    (x : EuclideanPoint 4) : ℍ :=
  ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
    (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) • (fueterSym s x * a m s)

theorem isQuaternionEntire_quaternionHomogeneousEntire (k n : ℕ)
    (a : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ) :
    IsQuaternionEntire k (quaternionHomogeneousEntire k n a) := by
  have h := isQuaternionEntire_sum (k := k) (Finset.range (min k (n + 1))) fun m hm =>
    isQuaternionEntire_sum (Finset.univ : Finset (Fin (n - m) → Fin 3)) fun s _ =>
      isQuaternionEntire_innerTerm (lt_of_lt_of_le (Finset.mem_range.1 hm) (min_le_left _ _)) s (a m s)
  convert h using 2 with x
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, axisPower]

theorem quaternionHomogeneousEntire_smul (k n : ℕ) (a : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ)
    (t : ℝ) (x : EuclideanPoint 4) :
    quaternionHomogeneousEntire k n a (t • x) = t ^ n • quaternionHomogeneousEntire k n a x := by
  simp only [quaternionHomogeneousEntire, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun s _ => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (lt_of_lt_of_le (Finset.mem_range.1 hm) (min_le_right _ _))
  rw [fueterSym_smul, smul_mul_assoc, smul_smul, smul_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
  congr 1
  rw [show n = m + (n - m) by omega, pow_add, show m + (n - m) - m = n - m by omega]
  ring

/-- The Taylor groups of an entire function are homogeneous. -/
theorem fueterTaylorGroup_smul (k : ℕ) (f : EuclideanPoint 4 → ℍ) (n : ℕ) (t : ℝ)
    (x : EuclideanPoint 4) :
    (∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      ((t • x) 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s (t • x) * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) 0)) =
      t ^ n • ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
        (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
          (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) 0) := by
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun s _ => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (lt_of_lt_of_le (Finset.mem_range.1 hm) (min_le_right _ _))
  rw [fueterProduct_smul, smul_mul_assoc, smul_smul, smul_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
  congr 1
  rw [show n = m + (n - m) by omega, pow_add, show m + (n - m) - m = n - m by omega]
  ring

/-- **[Bra78, §5 (iv)]**: for `0 < n` and `f ≠ 0`, `f` is left-`(k)`-entire, has no limit at `∞`,
has at `∞` a left-`(k)`-pole of the first kind of order `n`, and `Res(∞) = 0`. -/
theorem quaternionHomogeneousEntire_example {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (a : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ)
    (hne : ∃ x, quaternionHomogeneousEntire k n a x ≠ 0) :
    (ContDiff ℝ ∞ (quaternionHomogeneousEntire k n a) ∧
      ∀ x, (quaternionDirac^[k] (quaternionHomogeneousEntire k n a)) x = 0) ∧
    (¬ ∃ c, Tendsto (quaternionHomogeneousEntire k n a) (comap euclideanNorm atTop) (𝓝 c)) ∧
    IsQuaternionPoleFirstKindInfinity k (quaternionHomogeneousEntire k n a) n ∧
    ∀ ρ, 0 < ρ → quaternionResidueInfinity k (quaternionHomogeneousEntire k n a) ρ = 0 := by
  set f := quaternionHomogeneousEntire k n a
  obtain ⟨hfs, hD⟩ := isQuaternionEntire_quaternionHomogeneousEntire k n a
  have hhom : ∀ (t : ℝ) x, f (t • x) = t ^ n • f x := quaternionHomogeneousEntire_smul k n a
  -- no limit at `∞`
  have hlim : ¬ ∃ c, Tendsto f (comap euclideanNorm atTop) (𝓝 c) := by
    rintro ⟨c, hc⟩
    obtain ⟨x, hx⟩ := hne
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hx
      have := hhom 0 0
      rwa [zero_smul, zero_pow hn.ne', zero_smul] at this
    have h1 := (hc.comp (tendsto_smul_comap_euclideanNorm hx0)).norm
    have h2 : Tendsto (fun t : ℝ => ‖f (t • x)‖) atTop atTop := by
      refine ((tendsto_pow_atTop hn.ne').atTop_mul_const (norm_pos_iff.2 hx)).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hhom, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg ht]
    exact not_tendsto_nhds_of_tendsto_atTop h2 _ h1
  have hnear : IsQuaternionMonogenicNearInfinity k f 1 :=
    ⟨one_pos, fun r _ _ => ⟨hfs.contDiffOn.of_le (by exact_mod_cast le_top), fun y _ => hD y⟩⟩
  -- `Res(∞) = 0`, the residue theorem with no points
  have hres : ∀ ρ, 0 < ρ → quaternionResidueInfinity k f ρ = 0 := fun ρ hρ => by
    obtain ⟨r, hr⟩ := (sum_quaternionResidue_add_quaternionResidueInfinity (k := k)
      (∅ : Finset Empty) (a := Empty.elim) (by simp) (f := f)
      (hfs.contDiffOn.of_le (by exact_mod_cast le_top)) (fun y _ => hD y) hρ (by simp)).exists
    simpa using hr
  refine ⟨⟨hfs, hD⟩, hlim, ⟨hn, ⟨fun ⟨c, hc⟩ => hlim ⟨c, hc.2.1⟩, 1, hnear⟩, 1, hnear,
    fun ρ R₁ hρ hR₁ => ⟨fun n' hn' x => ?_, fun m hm d _ x hx => ?_⟩⟩, hres⟩
  · -- the first series breaks off: it is the Taylor series of `f`, homogeneous of degree `n`
    rw [inv_one] at hρ
    have hR₁0 : 0 < R₁ := by linarith
    have hJ : EqOn (quaternionCauchyTypeIntegral k 0 R₁ fun j => quaternionDirac^[j] f) f
        (euclideanBall 0 R₁) := fun y hy =>
      (eq_sum_quaternionBallFlux hk hy isOpen_univ (subset_univ _)
        (hfs.contDiffOn.of_le (by exact_mod_cast le_top)) fun y _ => hD y).symm
    have h0 : (0 : EuclideanPoint 4) ∈ euclideanBall 0 R₁ := show euclideanNorm (0 - 0) < R₁ by
      simpa [euclideanNorm, euclideanNormSq] using hR₁0
    have hcoef : ∀ m (s : Fin (n' - m) → Fin 3),
        quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m]
          (quaternionCauchyTypeIntegral k 0 R₁ fun j => quaternionDirac^[j] f)) 0 =
        quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) 0 := fun m s =>
      quaternionPartialWord_eqOn (isOpen_euclideanBall 0 R₁) _
        (quaternionDirac_iterate_eqOn_of_eqOn (isOpen_euclideanBall 0 R₁) hJ m) h0
    simp only [quaternionFirstSeriesTerm, hcoef]
    -- the Taylor groups minus `f` in degree `n` sum to `0`
    set T : ℕ → EuclideanPoint 4 → ℍ := fun N y => ∑ m ∈ Finset.range (min k (N + 1)),
      ∑ s : Fin (N - m) → Fin 3, (y 0 ^ m / m.factorial * ((N - m).factorial : ℝ)⁻¹) •
        (fueterProduct s y * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) 0)
    have hd := eq_zero_of_hasSum_homogeneous (d := fun N y => T N y - if N = n then f y else 0)
      (fun N t y => by
        simp only [T, fueterTaylorGroup_smul, smul_sub]
        split_ifs with h
        · subst h; rw [hhom]
        · simp) one_pos (fun y _ => by
          have := (hasSum_fueterSeries_of_entire (hfs.of_le (by exact_mod_cast le_top)) hD y).sub
            (hasSum_ite_eq n (f y))
          rwa [sub_self] at this) n' x
    simpa [show n' ≠ n by omega] using hd
  · -- the second series vanishes: `f` is entire
    rw [inv_one] at hρ
    exact quaternionSecondSeriesTerm_eq_zero_of_eqOn hm (Nat.zero_le d) (b := fun _ _ _ => 0)
      (h := f) (r := ρ + 1) (by linarith) (by linarith) hfs.contDiffOn (fun y _ => hD y)
      (fun y _ => by simp [quaternionPrincipalPart]) hx

end CliffordAnalysis
