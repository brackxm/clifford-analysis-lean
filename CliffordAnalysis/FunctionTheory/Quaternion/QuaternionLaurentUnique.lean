/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionPoles

/-!
# The Laurent expansion is unique

[Bra76b, Theorem 3.3, p. 143]: if `f = f₁′ + f₂′` on an annulus `r < |x| < R`, with `f₁′` an inner
series `∑ (x₀ᵐ/m!) P_s(x) a` converging locally uniformly in `B(0, R)` and `−f₂′` an outer series
`∑ (x₀ᵐ/m!) Q_s(x) b` converging locally uniformly in `|x| > r`, then `f₁′` and `f₂′` are the first
and second series of Theorem 3.1, the Cauchy-type integrals of `f` over the spheres of the annulus
(`quaternionCauchyTypeIntegral_eq_of_laurent`).

## The argument

Both series are left-`(k)`-monogenic in their domains (Weierstrass). Cauchy's formula on balls
reproduces the inner one. For an outer term `T = (x₀ᵐ/m!) Q_s b` the data
`∑_{j≥m′} ((−u₀)^{j−m′}/(j−m′)!) DʲT` collapse to `δ_{m m′} Q_s b`, since
`∑_i (−u₀)ⁱ/i! · u₀^{N−i}/(N−i)! = (u₀ − u₀)^N/N!` (`outerData_axisPower_smul`); and
`∫_{|u|=ρ} g₁(u − x) dσ_u Q_s(u) b` does not depend on `ρ > |x|` and is `O(ρ⁻³)`, `Q_s` being
homogeneous of degree `−3 − |s|` (`quaternionOuterFunction_smul`); so the inner integral of an outer
term vanishes (`quaternionCauchyTypeIntegral_outerTerm_eq_zero`), and of the outer series by
uniform convergence on the sphere. Cauchy's formula on the annulus then gives the second series.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

/-! ## Norms on the sphere -/

theorem norm_quaternionPoint (y : EuclideanPoint 4) : ‖quaternionPoint y‖ = euclideanNorm y := by
  have h1 : ‖quaternionPoint y‖ ^ 2 = euclideanNorm y ^ 2 := by
    rw [sq_euclideanNorm, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [quaternionPoint, euclideanNormSq, Fin.sum_univ_four]
  exact (sq_eq_sq₀ (norm_nonneg _) (euclideanNorm_nonneg _)).1 h1

theorem norm_quaternionPoint_sphere (u : unitSphere 4) : ‖quaternionPoint (𝔢 u)‖ = 1 := by
  rw [norm_quaternionPoint, euclideanNorm_euclideanSpaceEquiv]
  exact mem_unitSphere_iff.1 u.2

/-- `‖∫_{|u−c|=ρ} φ dσ ψ‖ ≤ ρ³ ω₄ Mφ Mψ`. -/
theorem norm_quaternionBallFlux_le {c : EuclideanPoint 4} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {φ ψ : EuclideanPoint 4 → ℍ} {Mφ Mψ : ℝ}
    (hφ : ∀ u : unitSphere 4, ‖φ (c + ρ • 𝔢 u)‖ ≤ Mφ)
    (hψ : ∀ u : unitSphere 4, ‖ψ (c + ρ • 𝔢 u)‖ ≤ Mψ) :
    ‖quaternionBallFlux c ρ φ ψ‖ ≤ ρ ^ 3 * Mφ * Mψ * (sphereMeasure 4).real univ := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => ?_)
  rw [norm_smul, norm_mul, norm_mul, norm_quaternionPoint_sphere, Real.norm_of_nonneg (by positivity),
    mul_one, mul_assoc]
  have hφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hφ u)
  gcongr
  · exact hφ u
  · exact hψ u

/-- The flux is additive in its right argument, both arguments continuous on the sphere. -/
theorem quaternionBallFlux_sum_right {ι : Type*} (s : Finset ι) {c : EuclideanPoint 4} {ρ : ℝ}
    {φ : EuclideanPoint 4 → ℍ} {ψ : ι → EuclideanPoint 4 → ℍ}
    (hφ : Continuous fun u : unitSphere 4 => φ (c + ρ • 𝔢 u))
    (hψ : ∀ i ∈ s, Continuous fun u : unitSphere 4 => ψ i (c + ρ • 𝔢 u)) :
    quaternionBallFlux c ρ φ (fun y => ∑ i ∈ s, ψ i y) = ∑ i ∈ s, quaternionBallFlux c ρ φ (ψ i) := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  simp only [quaternionBallFlux, Finset.mul_sum, Finset.smul_sum]
  refine integral_finsetSum _ fun i hi => Continuous.integrable_of_hasCompactSupport ?_
    (HasCompactSupport.of_compactSpace _)
  exact (((hφ.mul continuous_quaternionPoint_sphere).mul (hψ i hi)).const_smul (ρ ^ 3) :
    Continuous fun u : unitSphere 4 =>
      ρ ^ 3 • (φ (c + ρ • 𝔢 u) * quaternionPoint (𝔢 u) * ψ i (c + ρ • 𝔢 u)))

/-! ## The outer functions are homogeneous -/

theorem quaternionPartialWord_smul_left {c : ℝ} (hc : c ≠ 0) :
    ∀ {d : ℕ} (s : Fin d → Fin 4) (H : EuclideanPoint 4 → ℍ),
      quaternionPartialWord s (fun y => c • H y) = fun y => c • quaternionPartialWord s H y
  | 0, _, _ => rfl
  | d + 1, s, H => by
    have h : quaternionPartial (s 0) (fun y => c • H y) = fun y => c • quaternionPartial (s 0) H y := by
      funext y
      set L : ℍ ≃L[ℝ] ℍ := (LinearEquiv.smulOfNeZero ℝ ℍ c hc).toContinuousLinearEquiv
      have := L.comp_fderiv (f := H) (x := y)
      simp only [quaternionPartial]
      rw [show (fun y => c • H y) = L ∘ H from rfl, this]
      rfl
    change quaternionPartialWord (Fin.tail s) (quaternionPartial (s 0) fun y => c • H y) = _
    rw [h, quaternionPartialWord_smul_left hc (Fin.tail s)]
    rfl

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_smul_left := quaternionPartialWord_smul_left

theorem quaternionPartialWord_comp_smul {t : ℝ} (ht : t ≠ 0) :
    ∀ {d : ℕ} (s : Fin d → Fin 4) (F : EuclideanPoint 4 → ℍ),
      quaternionPartialWord s (fun y => F (t • y)) = fun y => t ^ d • quaternionPartialWord s F (t • y)
  | 0, _, _ => by funext y; simp [quaternionPartialWord]
  | d + 1, s, F => by
    have h : quaternionPartial (s 0) (fun y => F (t • y)) =
        fun y => (fun z => t • quaternionPartial (s 0) F z) (t • y) := by
      funext y
      set L : EuclideanPoint 4 ≃L[ℝ] EuclideanPoint 4 :=
        (LinearEquiv.smulOfNeZero ℝ (EuclideanPoint 4) t ht).toContinuousLinearEquiv
      have := L.comp_right_fderiv (f := F) (x := y)
      simp only [quaternionPartial]
      rw [show (fun y => F (t • y)) = F ∘ L from rfl, this]
      simp [L]
    change quaternionPartialWord (Fin.tail s) (quaternionPartial (s 0) fun y => F (t • y)) = _
    rw [h, quaternionPartialWord_comp_smul ht (Fin.tail s)
      (fun z => t • quaternionPartial (s 0) F z), quaternionPartialWord_smul_left ht]
    funext y
    simp only [smul_smul, pow_succ]
    rfl

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_comp_smul := quaternionPartialWord_comp_smul

theorem quaternionKernel_one_smul {t : ℝ} (ht : 0 < t) (y : EuclideanPoint 4) :
    quaternionKernel 1 (t • y) = (t ^ 3)⁻¹ • quaternionKernel 1 y := by
  have hp : quaternionPoint (t • y) = t • quaternionPoint y := by
    ext <;> simp [quaternionPoint]
  have hn : euclideanNormSq (t • y) = t ^ 2 * euclideanNormSq y := by
    simp [euclideanNormSq, Finset.mul_sum, mul_pow]
  have hs : star (t • quaternionPoint y) = t • star (quaternionPoint y) := by
    ext <;> simp [quaternionPoint]
  simp only [quaternionKernel, hp, hn, hs, smul_smul, Nat.sub_self, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]
  rcases eq_or_ne (euclideanNormSq y) 0 with h0 | h0
  · simp [h0]
  · congr 1
    field_simp

/-- **The outer functions are homogeneous**: `Q_s(t y) = t^{−3−|s|} Q_s(y)`, `t > 0`. -/
theorem quaternionOuterFunction_smul {d : ℕ} (s : Fin d → Fin 3) {t : ℝ} (ht : 0 < t)
    (y : EuclideanPoint 4) :
    quaternionOuterFunction s (t • y) = (t ^ (d + 3))⁻¹ • quaternionOuterFunction s y := by
  have h1 := congrFun (quaternionPartialWord_comp_smul ht.ne' (Fin.succ ∘ s) (quaternionKernel 1)) y
  have h2 : (fun y => quaternionKernel 1 (t • y)) = fun y => (t ^ 3)⁻¹ • quaternionKernel 1 y :=
    funext (quaternionKernel_one_smul ht)
  rw [h2, quaternionPartialWord_smul_left (inv_ne_zero (pow_ne_zero 3 ht.ne'))] at h1
  simp only at h1
  have h3 : quaternionPartialWord (Fin.succ ∘ s) (quaternionKernel 1) (t • y) =
      (t ^ (d + 3))⁻¹ • quaternionPartialWord (Fin.succ ∘ s) (quaternionKernel 1) y := by
    have htd : t ^ d ≠ 0 := pow_ne_zero d ht.ne'
    have := congrArg (fun q => (t ^ d)⁻¹ • q) h1
    simp only [smul_smul, inv_mul_cancel₀ htd, one_smul] at this
    rw [← this, pow_add]
    congr 1
    field_simp
  simp only [quaternionOuterFunction, h3, smul_comm ((-1 : ℝ) ^ (d + 1))]

/-- `‖Q_s(u)‖ ≤ M |u|^{−3−|s|}` on the sphere `|u| = ρ`. -/
theorem exists_norm_quaternionOuterFunction_le {d : ℕ} (s : Fin d → Fin 3) :
    ∃ M, ∀ {ρ : ℝ}, 0 < ρ → ∀ u : unitSphere 4,
      ‖quaternionOuterFunction s ((0 : EuclideanPoint 4) + ρ • 𝔢 u)‖ ≤ M * (ρ ^ (d + 3))⁻¹ := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hc : Continuous fun u : unitSphere 4 => quaternionOuterFunction s (𝔢 u) := by
    refine (contDiffOn_quaternionOuterFunction s).continuousOn.comp_continuous
      ((𝔢).continuous.comp continuous_subtype_val) fun u h => ?_
    have h1 : euclideanNorm (𝔢 u) = 1 := by
      rw [euclideanNorm_euclideanSpaceEquiv]; exact mem_unitSphere_iff.1 u.2
    rw [show 𝔢 u = 0 from h] at h1
    simp [euclideanNorm, euclideanNormSq] at h1
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun {ρ} hρ u => ?_⟩
  rw [zero_add, quaternionOuterFunction_smul s hρ, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (hM u (mem_univ _)) (by positivity)

theorem norm_quaternionKernel_one (y : EuclideanPoint 4) :
    ‖quaternionKernel 1 y‖ = (2 * Real.pi ^ 2)⁻¹ * (euclideanNorm y ^ 3)⁻¹ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [quaternionKernel, euclideanNormSq, euclideanNorm]
  have hN := euclideanNorm_pos_of_ne_zero (n := 4) hy
  simp only [quaternionKernel, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    norm_smul, norm_star, norm_quaternionPoint, ← sq_euclideanNorm]
  rw [Real.norm_of_nonneg (by positivity)]
  field_simp

/-! ## `Dʲ` of `x₀ᵐ/m! · P` on an open set, and the collapse of the data -/

/-- **`Dʲ((x₀ᵐ/m!) P) = (x₀^{m−j}/(m−j)!) P`** for `P` smooth and left monogenic on an open `V`,
`j ≤ m`. -/
theorem quaternionDirac_iterate_axisPower_smul_eqOn {V : Set (EuclideanPoint 4)} (hV : IsOpen V)
    {P : EuclideanPoint 4 → ℍ} (hP : ContDiffOn ℝ ∞ P V) (hD : EqOn (quaternionDirac P) 0 V)
    {m : ℕ} : ∀ {j : ℕ}, j ≤ m →
      EqOn (quaternionDirac^[j] fun x => axisPower m (x 0) • P x)
        (fun x => axisPower (m - j) (x 0) • P x) V
  | 0, _ => fun _ _ => rfl
  | j + 1, hj => fun y hy => by
    rw [Function.iterate_succ_apply',
      quaternionDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hV.mem_nhds hy)
        (quaternionDirac_iterate_axisPower_smul_eqOn hV hP hD (j := j) (by omega)))]
    obtain ⟨i, hi⟩ : ∃ i, m - j = i + 1 := ⟨m - j - 1, by omega⟩
    rw [hi, quaternionDirac_smul_axis (hasDerivAt_axisPower i (y 0))
      ((hP.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)), hD hy, Pi.zero_apply,
      smul_zero, add_zero, show m - (j + 1) = i by omega]

/-- `Dʲ((x₀ᵐ/m!) P) = 0` on `V` for `j > m`. -/
theorem quaternionDirac_iterate_axisPower_smul_eqOn_zero {V : Set (EuclideanPoint 4)}
    (hV : IsOpen V) {P : EuclideanPoint 4 → ℍ} (hP : ContDiffOn ℝ ∞ P V)
    (hD : EqOn (quaternionDirac P) 0 V) {m j : ℕ} (hj : m < j) :
    EqOn (quaternionDirac^[j] fun x => axisPower m (x 0) • P x) 0 V := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + (m + 1) := ⟨j - (m + 1), by omega⟩
  rw [Function.iterate_add]
  refine quaternionDirac_iterate_eqOn_zero_of_eqOn_zero hV (fun y hy => ?_) i
  rw [Function.iterate_succ_apply',
    quaternionDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hV.mem_nhds hy)
      (quaternionDirac_iterate_axisPower_smul_eqOn hV hP hD (le_refl m)))]
  simp only [Nat.sub_self, axisPower_zero, one_smul]
  exact hD hy

/-- `∑_{i≤N} (aⁱ/i!)(b^{N−i}/(N−i)!) = (a + b)^N/N!`. -/
theorem sum_pow_div_mul_pow_div (a b : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), a ^ i / i.factorial * (b ^ (N - i) / (N - i).factorial) =
      (a + b) ^ N / N.factorial := by
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hc := Nat.choose_mul_factorial_mul_factorial hiN
  have hch : (N.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hiN).ne'
  have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((N - i).factorial : ℝ) ≠ 0 := by positivity
  rw [← hc]
  push_cast
  field_simp

/-- **The collapse of the data**: for `T = (x₀ᵐ/m!) P`, `P` smooth and left monogenic on `V`,
`m < k`, `∑_{j=m′}^{k−1} ((−u₀)^{j−m′}/(j−m′)!) DʲT = δ_{m m′} P` on `V`. -/
theorem outerData_axisPower_smul {V : Set (EuclideanPoint 4)} (hV : IsOpen V)
    {P : EuclideanPoint 4 → ℍ} (hP : ContDiffOn ℝ ∞ P V) (hD : EqOn (quaternionDirac P) 0 V)
    {k m : ℕ} (hmk : m < k) (m' : ℕ) :
    EqOn (quaternionOuterData k (fun j => quaternionDirac^[j] fun x => axisPower m (x 0) • P x) m')
      (fun u => if m' = m then P u else 0) V := by
  intro u hu
  simp only [quaternionOuterData]
  have hj : ∀ j, (quaternionDirac^[j] fun x => axisPower m (x 0) • P x) u =
      if j ≤ m then axisPower (m - j) (u 0) • P u else 0 := fun j => by
    split_ifs with h
    · exact quaternionDirac_iterate_axisPower_smul_eqOn hV hP hD h hu
    · exact quaternionDirac_iterate_axisPower_smul_eqOn_zero hV hP hD (by omega) hu
  simp only [hj]
  rcases lt_or_ge m m' with h | h
  · have hne : m' ≠ m := by omega
    simp only [hne, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj' => by
      have := (Finset.mem_Ico.1 hj').1
      simp [show ¬ j ≤ m by omega]
  · -- the sum runs over `j = m′, …, m`
    have hsplit : ∑ j ∈ Finset.Ico m' k, ((-u 0) ^ (j - m') / ((j - m').factorial : ℝ)) •
        (if j ≤ m then axisPower (m - j) (u 0) • P u else 0) =
        ∑ i ∈ Finset.range (m - m' + 1), ((-u 0) ^ i / (i.factorial : ℝ) *
          ((u 0) ^ (m - m' - i) / ((m - m' - i).factorial : ℝ))) • P u := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hk : k - m' = (m - m' + 1) + (k - m' - (m - m' + 1)) := by omega
      rw [hk, Finset.sum_range_add]
      have h0 : ∑ x ∈ Finset.range (k - m' - (m - m' + 1)), ((-u 0) ^ (m' + (m - m' + 1 + x) - m') /
          ((m' + (m - m' + 1 + x) - m').factorial : ℝ)) • (if m' + (m - m' + 1 + x) ≤ m then
            axisPower (m - (m' + (m - m' + 1 + x))) (u 0) • P u else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [show ¬ m' + (m - m' + 1 + x) ≤ m by omega]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have hle : m' + i ≤ m := by omega
      simp only [hle, ↓reduceIte]
      rw [smul_smul, Nat.add_sub_cancel_left]
      simp only [axisPower, show m - (m' + i) = m - m' - i by omega]
    rw [hsplit, ← Finset.sum_smul, sum_pow_div_mul_pow_div, neg_add_cancel]
    rcases eq_or_ne m' m with he | he
    · subst he; simp
    · simp only [he, ↓reduceIte]
      rw [zero_pow (by omega), zero_div, zero_smul]

/-! ## The inner integral of an outer term vanishes -/

/-- **`∫_{|u|=ρ} g₁(u − x) dσ_u Q_s(u) b = 0` for `|x| < ρ`**: the flux does not depend on
`ρ > |x|` and is `O(ρ⁻³)`. -/
theorem quaternionBallFlux_quaternionKernel_one_outerFunction {d : ℕ} (s : Fin d → Fin 3) (b : ℍ)
    {x : EuclideanPoint 4} {ρ : ℝ} (hρ : euclideanNorm x < ρ) :
    quaternionBallFlux 0 ρ (fun u => quaternionKernel 1 (u - x))
      (fun u => quaternionOuterFunction s u * b) = 0 := by
  have hx0 := euclideanNorm_nonneg x
  set U : Set (EuclideanPoint 4) := {u | euclideanNorm x < euclideanNorm u}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_euclideanNorm
  have hUx : U ⊆ {u | u ≠ x} := fun u hu h => by
    change euclideanNorm x < euclideanNorm u at hu; rw [h] at hu; exact lt_irrefl _ hu
  have hU0 : U ⊆ {u | u ≠ 0} := fun u hu h => by
    change euclideanNorm x < euclideanNorm u at hu
    rw [h, show (0 : EuclideanPoint 4) = euclideanSpaceEquiv 4 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero] at hu
    linarith
  have hg : ContDiffOn ℝ 1 (fun u => quaternionKernel 1 (u - x)) U :=
    ((analyticOnNhd_quaternionKernel_one_sub x).contDiffOn_of_completeSpace).mono hUx
  have hq : ContDiffOn ℝ 1 (fun u => quaternionOuterFunction s u * b) U :=
    (((contDiffOn_quaternionOuterFunction s).mul contDiffOn_const).of_le (by simp)).mono hU0
  have hDg : EqOn (quaternionRightDirac fun u => quaternionKernel 1 (u - x)) 0 U :=
    fun u hu => quaternionRightDirac_quaternionKernel_one_sub x (hUx hu)
  have hDq : EqOn (quaternionDirac fun u => quaternionOuterFunction s u * b) 0 U :=
    fun u hu => quaternionDirac_quaternionOuterFunction_mul s b (hU0 hu)
  -- independence of the radius
  have hind : ∀ ρ', ρ ≤ ρ' → quaternionBallFlux 0 ρ' (fun u => quaternionKernel 1 (u - x))
      (fun u => quaternionOuterFunction s u * b) = quaternionBallFlux 0 ρ
        (fun u => quaternionKernel 1 (u - x)) (fun u => quaternionOuterFunction s u * b) := by
    intro ρ' h
    rcases h.lt_or_eq with h | h
    · exact quaternionBallFlux_eq_of_annulus (lt_of_le_of_lt hx0 hρ) h hU
        (fun y hy => by
          have := hy.1; simp only [sub_zero] at this; show euclideanNorm x < euclideanNorm y
          linarith) hg hq hDg hDq
    · rw [h]
  -- the bound
  obtain ⟨M, hM⟩ := exists_norm_quaternionOuterFunction_le s
  set K := (2 * Real.pi ^ 2)⁻¹ * 8 * (max M 0 * ‖b‖) * (sphereMeasure 4).real univ
  have hbound : ∀ ρ', max ρ (2 * euclideanNorm x + 1) ≤ ρ' →
      ‖quaternionBallFlux 0 ρ (fun u => quaternionKernel 1 (u - x))
        (fun u => quaternionOuterFunction s u * b)‖ ≤ K * (ρ' ^ (d + 3))⁻¹ := by
    intro ρ' h
    have hρ'1 : 2 * euclideanNorm x + 1 ≤ ρ' := le_of_max_le_right h
    have hρ'pos : 0 < ρ' := by linarith
    rw [← hind ρ' (le_of_max_le_left h)]
    have hdist : ∀ u : unitSphere 4, ρ' / 2 ≤ euclideanNorm ((0 : EuclideanPoint 4) + ρ' • 𝔢 u - x) := by
      intro u
      have h1 : euclideanNorm ((0 : EuclideanPoint 4) + ρ' • 𝔢 u) = ρ' :=
        euclideanNorm_zero_add_smul_sphere hρ'pos.le u
      have h2 := euclideanNorm_add_le ((0 : EuclideanPoint 4) + ρ' • 𝔢 u - x) x
      rw [sub_add_cancel, h1] at h2
      linarith
    refine (norm_quaternionBallFlux_le hρ'pos.le (Mφ := (2 * Real.pi ^ 2)⁻¹ * ((ρ' / 2) ^ 3)⁻¹)
      (Mψ := max M 0 * (ρ' ^ (d + 3))⁻¹ * ‖b‖) (fun u => ?_) (fun u => ?_)).trans (le_of_eq ?_)
    · rw [norm_quaternionKernel_one]
      gcongr
      exact hdist u
    · rw [norm_mul]
      gcongr
      exact (hM hρ'pos u).trans (by gcongr; exact le_max_left _ _)
    · simp only [K]
      field_simp
      ring
  have hlim : Tendsto (fun ρ' : ℝ => K * (ρ' ^ (d + 3))⁻¹) atTop (𝓝 (K * 0)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))).const_mul K
  have h0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨_, hbound⟩)
  rw [mul_zero] at h0
  exact norm_le_zero_iff.1 h0

/-! ## The Cauchy-type integral in its data -/

theorem quaternionBallFlux_congr_right {c : EuclideanPoint 4} {ρ : ℝ} (φ : EuclideanPoint 4 → ℍ)
    {ψ ψ' : EuclideanPoint 4 → ℍ} (h : ∀ u : unitSphere 4, ψ (c + ρ • 𝔢 u) = ψ' (c + ρ • 𝔢 u)) :
    quaternionBallFlux c ρ φ ψ = quaternionBallFlux c ρ φ ψ' := by
  simp only [quaternionBallFlux, h]

theorem quaternionBallFlux_sub_right {c : EuclideanPoint 4} {ρ : ℝ} {φ ψ ψ' : EuclideanPoint 4 → ℍ}
    (hφ : Continuous fun u : unitSphere 4 => φ (c + ρ • 𝔢 u))
    (hψ : Continuous fun u : unitSphere 4 => ψ (c + ρ • 𝔢 u))
    (hψ' : Continuous fun u : unitSphere 4 => ψ' (c + ρ • 𝔢 u)) :
    quaternionBallFlux c ρ φ (fun y => ψ y - ψ' y) =
      quaternionBallFlux c ρ φ ψ - quaternionBallFlux c ρ φ ψ' := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  simp only [quaternionBallFlux, mul_sub, smul_sub]
  refine integral_sub ?_ ?_ <;>
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  · exact (((hφ.mul continuous_quaternionPoint_sphere).mul hψ).const_smul (ρ ^ 3) :
      Continuous fun u : unitSphere 4 => ρ ^ 3 • (φ (c + ρ • 𝔢 u) * quaternionPoint (𝔢 u) * ψ (c + ρ • 𝔢 u)))
  · exact (((hφ.mul continuous_quaternionPoint_sphere).mul hψ').const_smul (ρ ^ 3) :
      Continuous fun u : unitSphere 4 => ρ ^ 3 • (φ (c + ρ • 𝔢 u) * quaternionPoint (𝔢 u) * ψ' (c + ρ • 𝔢 u)))

/-- The left factors `u ↦ g_{j+1}(u − x)` are continuous on a sphere avoiding `x`. -/
theorem continuous_quaternionKernel_sub_sphere (j : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : EuclideanPoint 4}
    (hx : euclideanNorm x ≠ ρ) :
    Continuous fun u : unitSphere 4 => quaternionKernel (j + 1) ((0 : EuclideanPoint 4) + ρ • 𝔢 u - x) :=
  (contDiffOn_quaternionKernel (j + 1)).continuousOn.comp_continuous
    ((continuous_sphere_point ρ).sub continuous_const) fun u h => by
      have h' : (0 : EuclideanPoint 4) + ρ • 𝔢 u = x := sub_eq_zero.1 h
      apply hx; rw [← h']; exact euclideanNorm_zero_add_smul_sphere hρ u

/-- The Cauchy-type integral is additive in its data. -/
theorem quaternionCauchyTypeIntegral_sub {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {G H : ℕ → EuclideanPoint 4 → ℍ}
    (hG : ∀ j < k, Continuous fun u : unitSphere 4 => G j ((0 : EuclideanPoint 4) + ρ • 𝔢 u))
    (hH : ∀ j < k, Continuous fun u : unitSphere 4 => H j ((0 : EuclideanPoint 4) + ρ • 𝔢 u))
    {x : EuclideanPoint 4} (hx : euclideanNorm x ≠ ρ) :
    quaternionCauchyTypeIntegral k 0 ρ (fun j y => G j y - H j y) x =
      quaternionCauchyTypeIntegral k 0 ρ G x - quaternionCauchyTypeIntegral k 0 ρ H x := by
  simp only [quaternionCauchyTypeIntegral, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [quaternionBallFlux_sub_right (continuous_quaternionKernel_sub_sphere j hρ hx)
    (hG j (Finset.mem_range.1 hj)) (hH j (Finset.mem_range.1 hj))]

/-- The Cauchy-type integral is additive in its data, finite sums. -/
theorem quaternionCauchyTypeIntegral_sum {k : ℕ} {ι : Type*} (t : Finset ι) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {G : ι → ℕ → EuclideanPoint 4 → ℍ}
    (hG : ∀ i ∈ t, ∀ j < k, Continuous fun u : unitSphere 4 => G i j ((0 : EuclideanPoint 4) + ρ • 𝔢 u))
    {x : EuclideanPoint 4} (hx : euclideanNorm x ≠ ρ) :
    quaternionCauchyTypeIntegral k 0 ρ (fun j y => ∑ i ∈ t, G i j y) x =
      ∑ i ∈ t, quaternionCauchyTypeIntegral k 0 ρ (G i) x := by
  simp only [quaternionCauchyTypeIntegral]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.smul_sum, quaternionBallFlux_sum_right t (continuous_quaternionKernel_sub_sphere j hρ hx)
    fun i hi => hG i hi j (Finset.mem_range.1 hj)]

/-- The Cauchy-type integral is continuous in its data, uniformly on the sphere. -/
theorem tendsto_quaternionCauchyTypeIntegral {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {G : ℕ → ℕ → EuclideanPoint 4 → ℍ} {H : ℕ → EuclideanPoint 4 → ℍ}
    (hG : ∀ N, ∀ j < k, Continuous fun u : unitSphere 4 => G N j ((0 : EuclideanPoint 4) + ρ • 𝔢 u))
    (hH : ∀ j < k, Continuous fun u : unitSphere 4 => H j ((0 : EuclideanPoint 4) + ρ • 𝔢 u))
    (hlim : ∀ j < k, TendstoUniformly (fun N (u : unitSphere 4) => G N j ((0 : EuclideanPoint 4) + ρ • 𝔢 u))
      (fun u => H j ((0 : EuclideanPoint 4) + ρ • 𝔢 u)) atTop)
    {x : EuclideanPoint 4} (hx : euclideanNorm x ≠ ρ) :
    Tendsto (fun N => quaternionCauchyTypeIntegral k 0 ρ (G N) x) atTop
      (𝓝 (quaternionCauchyTypeIntegral k 0 ρ H x)) := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  simp only [quaternionCauchyTypeIntegral]
  refine tendsto_finsetSum _ fun j hj => (Tendsto.const_smul ?_ _)
  have hj' := Finset.mem_range.1 hj
  obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_quaternionKernel_sub_sphere j hρ hx).continuousOn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ N, ‖quaternionBallFlux 0 ρ (fun y => quaternionKernel (j + 1) (y - x)) (G N j) -
      quaternionBallFlux 0 ρ (fun y => quaternionKernel (j + 1) (y - x)) (H j)‖ ≤
      ρ ^ 3 * Mφ * (⨆ u : unitSphere 4, ‖G N j ((0 : EuclideanPoint 4) + ρ • 𝔢 u) -
        H j ((0 : EuclideanPoint 4) + ρ • 𝔢 u)‖) * (sphereMeasure 4).real univ := fun N => by
    rw [← quaternionBallFlux_sub_right (continuous_quaternionKernel_sub_sphere j hρ hx)
      (hG N j hj') (hH j hj')]
    refine norm_quaternionBallFlux_le hρ (fun u => hMφ u (mem_univ _)) fun u => ?_
    exact le_ciSup (f := fun u : unitSphere 4 => ‖G N j ((0 : EuclideanPoint 4) + ρ • 𝔢 u) -
        H j ((0 : EuclideanPoint 4) + ρ • 𝔢 u)‖)
      ((isCompact_range (((hG N j hj').sub (hH j hj')).norm)).bddAbove) u
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  have hsup : Tendsto (fun N => ⨆ u : unitSphere 4, ‖G N j ((0 : EuclideanPoint 4) + ρ • 𝔢 u) -
      H j ((0 : EuclideanPoint 4) + ρ • 𝔢 u)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendstoUniformly_iff.1 (hlim j hj') (ε / 2) (by positivity)
      |>.exists_forall_of_atTop
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have h0 : 0 ≤ ⨆ u : unitSphere 4, ‖G N j ((0 : EuclideanPoint 4) + ρ • 𝔢 u) -
        H j ((0 : EuclideanPoint 4) + ρ • 𝔢 u)‖ := Real.iSup_nonneg fun _ => norm_nonneg _
    rw [abs_of_nonneg h0]
    refine lt_of_le_of_lt (Real.iSup_le (fun u => ?_) (by positivity)) (half_lt_self hε)
    have := hN₀ N hN u
    rw [dist_eq_norm, norm_sub_rev] at this
    exact this.le
  simpa using (hsup.const_mul (ρ ^ 3 * Mφ)).mul_const ((sphereMeasure 4).real univ)


/-! ## Outer functions: their inner integrals vanish -/

/-- A function of outer type off `B̄(0, r)`: smooth and left-`(k)`-monogenic in `|x| > r`, with
vanishing Cauchy-type integral inside each sphere `|u| = ρ > r`. -/
def IsQuaternionOuterType (k : ℕ) (r : ℝ) (T : EuclideanPoint 4 → ℍ) : Prop :=
  ContDiffOn ℝ ∞ T {x | r < euclideanNorm x} ∧
    EqOn (quaternionDirac^[k] T) 0 {x | r < euclideanNorm x} ∧
    ∀ ρ x, r < ρ → euclideanNorm x < ρ →
      quaternionCauchyTypeIntegral k 0 ρ (fun j => quaternionDirac^[j] T) x = 0

theorem isOpen_euclideanNorm_gt (r : ℝ) : IsOpen {x : EuclideanPoint 4 | r < euclideanNorm x} :=
  isOpen_lt continuous_const continuous_euclideanNorm

theorem continuous_sphere_of_contDiffOn {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) {T : EuclideanPoint 4 → ℍ}
    (hT : ContDiffOn ℝ ∞ T {x | r < euclideanNorm x}) (j : ℕ) :
    Continuous fun u : unitSphere 4 => (quaternionDirac^[j] T) ((0 : EuclideanPoint 4) + ρ • 𝔢 u) :=
  (contDiffOn_quaternionDirac_iterate (m := 0) j (isOpen_euclideanNorm_gt r)
    (hT.of_le (by exact_mod_cast le_top))).continuousOn.comp_continuous (continuous_sphere_point ρ)
    fun u => by
      show r < euclideanNorm _
      rw [euclideanNorm_zero_add_smul_sphere (hr.trans hrρ.le) u]; exact hrρ

/-- **An outer term `(x₀ᵐ/m!) Q_s(x) b`, `m < k`, is of outer type.** -/
theorem isQuaternionOuterType_outerTerm {k m : ℕ} (hmk : m < k) {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    (s : Fin d → Fin 3) (b : ℍ) :
    IsQuaternionOuterType k r fun x => axisPower m (x 0) • (quaternionOuterFunction s x * b) := by
  set V : Set (EuclideanPoint 4) := {x | x ≠ 0}
  have hV : IsOpen V := isOpen_ne
  have hrV : {x : EuclideanPoint 4 | r < euclideanNorm x} ⊆ V := fun x hx h => by
    change r < euclideanNorm x at hx
    rw [h, show (0 : EuclideanPoint 4) = euclideanSpaceEquiv 4 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero] at hx
    linarith
  have hP : ContDiffOn ℝ ∞ (fun x => quaternionOuterFunction s x * b) V :=
    (contDiffOn_quaternionOuterFunction s).mul contDiffOn_const
  have hPD : EqOn (quaternionDirac fun x => quaternionOuterFunction s x * b) 0 V :=
    fun x hx => quaternionDirac_quaternionOuterFunction_mul s b hx
  have hT : ContDiffOn ℝ ∞ (fun x => axisPower m (x 0) • (quaternionOuterFunction s x * b)) V := by
    refine ContDiffOn.smul (f := fun x : EuclideanPoint 4 => axisPower m (x 0))
      (g := fun x => quaternionOuterFunction s x * b) ?_ hP
    exact (by simp only [axisPower]; fun_prop : ContDiff ℝ ∞ fun x : EuclideanPoint 4 =>
      axisPower m (x 0)).contDiffOn
  refine ⟨hT.mono hrV, fun x hx => quaternionDirac_iterate_axisPower_smul_eqOn_zero hV hP hPD hmk
    (hrV hx), fun ρ x hrρ hxρ => ?_⟩
  have hρ : 0 < ρ := lt_of_le_of_lt hr hrρ
  rw [quaternionCauchyTypeIntegral_eq_sum hρ (fun i _ => continuous_sphere_of_contDiffOn hr hrρ
    (hT.mono hrV) i) (ne_of_lt hxρ)]
  refine Finset.sum_eq_zero fun m' _ => ?_
  rw [quaternionBallFlux_congr_right _ (ψ' := fun u => if m' = m then
    quaternionOuterFunction s u * b else 0) fun u => outerData_axisPower_smul hV hP hPD hmk m'
      (hrV (show r < euclideanNorm _ by
        rw [euclideanNorm_zero_add_smul_sphere hρ.le u]; exact hrρ))]
  split_ifs
  · rw [quaternionBallFlux_quaternionKernel_one_outerFunction s b hxρ, smul_zero]
  · simp [quaternionBallFlux]

/-- Outer type is preserved by finite sums. -/
theorem isQuaternionOuterType_sum {k : ℕ} {r : ℝ} (hr : 0 ≤ r) {ι : Type*} (t : Finset ι)
    {T : ι → EuclideanPoint 4 → ℍ} (hT : ∀ i ∈ t, IsQuaternionOuterType k r (T i)) :
    IsQuaternionOuterType k r fun x => ∑ i ∈ t, T i x := by
  have hV := isOpen_euclideanNorm_gt r
  have hs : ∀ i ∈ t, ContDiffOn ℝ ∞ (T i) {x | r < euclideanNorm x} := fun i hi => (hT i hi).1
  refine ⟨ContDiffOn.sum hs, fun x hx => ?_, fun ρ x hrρ hxρ => ?_⟩
  · rw [quaternionDirac_iterate_finset_sum hV hs k hx]
    exact Finset.sum_eq_zero fun i hi => (hT i hi).2.1 hx
  · have hρ : 0 < ρ := lt_of_le_of_lt hr hrρ
    have hsph : ∀ u : unitSphere 4, (0 : EuclideanPoint 4) + ρ • 𝔢 u ∈ {x | r < euclideanNorm x} :=
      fun u => show r < euclideanNorm _ by rw [euclideanNorm_zero_add_smul_sphere hρ.le u]; exact hrρ
    have hcongr : quaternionCauchyTypeIntegral k 0 ρ (fun j => quaternionDirac^[j] fun x => ∑ i ∈ t, T i x) x =
        quaternionCauchyTypeIntegral k 0 ρ (fun j y => ∑ i ∈ t, (quaternionDirac^[j] (T i)) y) x := by
      simp only [quaternionCauchyTypeIntegral]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [quaternionBallFlux_congr_right _
        (ψ' := fun y => ∑ i ∈ t, (quaternionDirac^[j] (T i)) y)
        fun u => quaternionDirac_iterate_finset_sum hV hs j (hsph u)]
    rw [hcongr, quaternionCauchyTypeIntegral_sum t hρ.le (fun i hi j _ =>
      continuous_sphere_of_contDiffOn hr hrρ (hT i hi).1 j) (ne_of_lt hxρ)]
    exact Finset.sum_eq_zero fun i hi => (hT i hi).2.2 ρ x hrρ hxρ

/-- `Dʲ(F − G) = DʲF − DʲG` on an open set where both are smooth. -/
theorem quaternionDirac_iterate_sub_eqOn {W : Set (EuclideanPoint 4)} (hW : IsOpen W)
    {F G : EuclideanPoint 4 → ℍ} (hF : ContDiffOn ℝ ∞ F W) (hG : ContDiffOn ℝ ∞ G W) :
    ∀ j, EqOn (quaternionDirac^[j] fun y => F y - G y)
      (fun y => (quaternionDirac^[j] F) y - (quaternionDirac^[j] G) y) W
  | 0 => fun _ _ => rfl
  | j + 1 => fun y hy => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      quaternionDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hy)
        (quaternionDirac_iterate_sub_eqOn hW hF hG j))]
    have hd : ∀ H : EuclideanPoint 4 → ℍ, ContDiffOn ℝ ∞ H W →
        DifferentiableAt ℝ (quaternionDirac^[j] H) y := fun H hH =>
      ((contDiffOn_quaternionDirac_iterate (m := 1) j hW (hH.of_le (by exact_mod_cast le_top))).contDiffAt
        (hW.mem_nhds hy)).differentiableAt one_ne_zero
    exact quaternionDirac_sub_apply (hd F hF) (hd G hG)

/-! ## Uniqueness -/

/-- **The Laurent decomposition is unique** [Bra76b, Theorem 3.3]: if `f = I − O` on the annulus
`r < |x| < R`, `I` left-`(k)`-monogenic in `B(0, R)` and `O` a locally uniform limit in `|x| > r` of
functions of outer type, then for `r < ρ₁ < |x| < ρ₂ < R` the Cauchy-type integrals of `f` over the
two spheres are `I(x)` and `O(x)`. -/
theorem quaternionCauchyTypeIntegral_eq_of_laurent {k : ℕ} (hk : 0 < k) {r R : ℝ} (hr : 0 ≤ r)
    {I O : EuclideanPoint 4 → ℍ} (hI : ContDiffOn ℝ k I (euclideanBall 0 R))
    (hID : EqOn (quaternionDirac^[k] I) 0 (euclideanBall 0 R)) {S : ℕ → EuclideanPoint 4 → ℍ}
    (hS : ∀ N, IsQuaternionOuterType k r (S N))
    (hlim : TendstoLocallyUniformlyOn S O atTop {x | r < euclideanNorm x})
    {ρ₁ ρ₂ : ℝ} (h1 : r < ρ₁) (h2 : ρ₂ < R) {x : EuclideanPoint 4} (hx1 : ρ₁ < euclideanNorm x)
    (hx2 : euclideanNorm x < ρ₂) :
    quaternionCauchyTypeIntegral k 0 ρ₂ (fun j => quaternionDirac^[j] fun y => I y - O y) x = I x ∧
      quaternionCauchyTypeIntegral k 0 ρ₁ (fun j => quaternionDirac^[j] fun y => I y - O y) x =
        O x := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set V : Set (EuclideanPoint 4) := {x | r < euclideanNorm x}
  have hV : IsOpen V := isOpen_euclideanNorm_gt r
  have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt hr h1
  have hρ₂ : 0 < ρ₂ := hρ₁.trans (hx1.trans hx2)
  have hB : IsOpen (euclideanBall (0 : EuclideanPoint 4) R) := isOpen_euclideanBall 0 R
  -- the outer limit
  have hW := fun i => tendstoLocallyUniformlyOn_quaternionDirac_iterate hV
    (Eventually.of_forall fun N => ⟨((hS N).1).of_le (by exact_mod_cast le_top), (hS N).2.1⟩) hlim i
  have hOs : ContDiffOn ℝ ∞ O V := (hW 0).1
  -- smoothness of `I`
  have hIs : ContDiffOn ℝ ∞ I (euclideanBall 0 R) :=
    contDiffOn_of_quaternionDirac_iterate_eqOn_zero hB hI hID
  have hsph : ∀ ρ, r < ρ → ρ < R → ∀ u : unitSphere 4,
      (0 : EuclideanPoint 4) + ρ • 𝔢 u ∈ V ∩ euclideanBall 0 R := fun ρ hr' hR' u => by
    have hρ : 0 ≤ ρ := hr.trans hr'.le
    refine ⟨show r < euclideanNorm _ by rw [euclideanNorm_zero_add_smul_sphere hρ u]; exact hr', ?_⟩
    show euclideanNorm (_ - 0) < R
    rw [sub_zero, euclideanNorm_zero_add_smul_sphere hρ u]; exact hR'
  have hcI : ∀ ρ, r < ρ → ρ < R → ∀ j, Continuous fun u : unitSphere 4 =>
      (quaternionDirac^[j] I) ((0 : EuclideanPoint 4) + ρ • 𝔢 u) := fun ρ hr' hR' j =>
    (contDiffOn_quaternionDirac_iterate (m := 0) j hB (hIs.of_le (by exact_mod_cast le_top))).continuousOn
      |>.comp_continuous (continuous_sphere_point ρ) fun u => (hsph ρ hr' hR' u).2
  have hcO : ∀ ρ, r < ρ → ∀ j, Continuous fun u : unitSphere 4 =>
      (quaternionDirac^[j] O) ((0 : EuclideanPoint 4) + ρ • 𝔢 u) := fun ρ hr' j =>
    continuous_sphere_of_contDiffOn hr hr' hOs j
  -- the inner integral of `O` vanishes
  have hO0 : quaternionCauchyTypeIntegral k 0 ρ₂ (fun j => quaternionDirac^[j] O) x = 0 := by
    have hT := tendsto_quaternionCauchyTypeIntegral (k := k) hρ₂.le
      (G := fun N j => quaternionDirac^[j] (S N)) (H := fun j => quaternionDirac^[j] O)
      (fun N j _ => continuous_sphere_of_contDiffOn hr (h1.trans (hx1.trans hx2)) (hS N).1 j)
      (fun j _ => hcO ρ₂ (h1.trans (hx1.trans hx2)) j) (fun j _ => ?_) (ne_of_lt hx2)
    · refine tendsto_nhds_unique hT ?_
      simp only [(hS _).2.2 ρ₂ x (h1.trans (hx1.trans hx2)) hx2]
      exact tendsto_const_nhds
    · have hKV : (range fun u : unitSphere 4 => (0 : EuclideanPoint 4) + ρ₂ • 𝔢 u) ⊆ V := by
        rintro _ ⟨u, rfl⟩; exact (hsph ρ₂ (h1.trans (hx1.trans hx2)) h2 u).1
      have hU := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hV).1 (hW j).2) _ hKV
        (isCompact_range (continuous_sphere_point ρ₂))
      have hc := hU.comp fun u : unitSphere 4 => (0 : EuclideanPoint 4) + ρ₂ • 𝔢 u
      rw [Set.preimage_range] at hc
      exact tendstoUniformlyOn_univ.1 hc
  -- `Dʲ(I − O) = DʲI − DʲO` near the spheres
  set W := V ∩ euclideanBall (0 : EuclideanPoint 4) R
  have hW' : IsOpen W := hV.inter hB
  have hIW : ContDiffOn ℝ ∞ I W := hIs.mono inter_subset_right
  have hOW : ContDiffOn ℝ ∞ O W := hOs.mono inter_subset_left
  have hsub : ∀ j, EqOn (quaternionDirac^[j] fun y => I y - O y)
      (fun y => (quaternionDirac^[j] I) y - (quaternionDirac^[j] O) y) W :=
    quaternionDirac_iterate_sub_eqOn hW' hIW hOW
  have hf : ∀ ρ, r < ρ → ρ < R → ∀ y : EuclideanPoint 4, euclideanNorm y ≠ ρ →
      quaternionCauchyTypeIntegral k 0 ρ (fun j => quaternionDirac^[j] fun y => I y - O y) y =
        quaternionCauchyTypeIntegral k 0 ρ (fun j => quaternionDirac^[j] I) y -
          quaternionCauchyTypeIntegral k 0 ρ (fun j => quaternionDirac^[j] O) y := by
    intro ρ hr' hR' y hy
    have hρ : 0 ≤ ρ := hr.trans hr'.le
    rw [← quaternionCauchyTypeIntegral_sub hρ (fun j _ => hcI ρ hr' hR' j) (fun j _ => hcO ρ hr' j) hy]
    simp only [quaternionCauchyTypeIntegral]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [quaternionBallFlux_congr_right _
      (ψ' := fun y => (quaternionDirac^[j] I) y - (quaternionDirac^[j] O) y)
      fun u => hsub j (hsph ρ hr' hR' u)]
  -- the first series
  have hball : euclideanClosedBall (0 : EuclideanPoint 4) ρ₂ ⊆ euclideanBall 0 R := fun y hy =>
    lt_of_le_of_lt hy h2
  have hxB : x ∈ euclideanBall (0 : EuclideanPoint 4) ρ₂ := by
    show euclideanNorm (x - 0) < ρ₂; rw [sub_zero]; exact hx2
  have hF2 : quaternionCauchyTypeIntegral k 0 ρ₂ (fun j => quaternionDirac^[j] fun y => I y - O y) x =
      I x := by
    rw [hf ρ₂ (h1.trans (hx1.trans hx2)) h2 x (ne_of_lt hx2), hO0, sub_zero]
    exact (eq_sum_quaternionBallFlux hk hxB hB hball hI hID).symm
  refine ⟨hF2, ?_⟩
  -- the second series, by Cauchy's formula on the annulus
  have hann : euclideanClosedAnnulus (0 : EuclideanPoint 4) ρ₁ ρ₂ ⊆ W := fun y hy => by
    refine ⟨show r < euclideanNorm y from ?_, show euclideanNorm (y - 0) < R from ?_⟩
    · have := hy.1; rw [sub_zero] at this; linarith
    · have := hy.2; linarith
  have hfW : ContDiffOn ℝ k (fun y => I y - O y) W :=
    (hIW.sub hOW).of_le (by exact_mod_cast le_top)
  have hOD : EqOn (quaternionDirac^[k] O) 0 V :=
    (quaternionDirac_iterate_eqOn_zero_of_tendstoLocallyUniformlyOn hV
      (Eventually.of_forall fun N => ⟨((hS N).1).of_le (by exact_mod_cast le_top), (hS N).2.1⟩)
      hlim).2
  have hfD : EqOn (quaternionDirac^[k] fun y => I y - O y) 0 W := fun y hy => by
    rw [hsub k hy]
    show (quaternionDirac^[k] I) y - (quaternionDirac^[k] O) y = 0
    rw [hID hy.2, hOD hy.1]
    simp
  have hxA : x ∈ euclideanAnnulus (0 : EuclideanPoint 4) ρ₁ ρ₂ := by
    refine ⟨by rw [sub_zero]; exact hx1, by rw [sub_zero]; exact hx2⟩
  have hC := eq_sum_quaternionBallFlux_sub_annulus hk hρ₁ hxA hW' hann hfW hfD
  simp only [smul_sub, Finset.sum_sub_distrib] at hC
  change I x - O x = quaternionCauchyTypeIntegral k 0 ρ₂ (fun j => quaternionDirac^[j] fun y => I y - O y) x -
    quaternionCauchyTypeIntegral k 0 ρ₁ (fun j => quaternionDirac^[j] fun y => I y - O y) x at hC
  rw [hF2, sub_right_inj] at hC
  exact hC.symm


/-! ## The series of Theorem 3.3 -/

/-- A left-`(k)`-entire smooth function. -/
def IsQuaternionEntire (k : ℕ) (T : EuclideanPoint 4 → ℍ) : Prop :=
  ContDiff ℝ ∞ T ∧ ∀ x, (quaternionDirac^[k] T) x = 0

theorem isQuaternionEntire_sum {k : ℕ} {ι : Type*} (t : Finset ι) {T : ι → EuclideanPoint 4 → ℍ}
    (hT : ∀ i ∈ t, IsQuaternionEntire k (T i)) : IsQuaternionEntire k fun x => ∑ i ∈ t, T i x := by
  refine ⟨ContDiff.sum fun i hi => (hT i hi).1, fun x => ?_⟩
  rw [quaternionDirac_iterate_finset_sum isOpen_univ (fun i hi => (hT i hi).1.contDiffOn) k (mem_univ x)]
  exact Finset.sum_eq_zero fun i hi => (hT i hi).2 x

/-- **An inner term `(x₀ᵐ/m!) P_s(x) a`, `m < k`, is left-`(k)`-entire.** -/
theorem isQuaternionEntire_innerTerm {k m : ℕ} (hmk : m < k) {n : ℕ} (s : Fin n → Fin 3) (a : ℍ) :
    IsQuaternionEntire k fun x => axisPower m (x 0) • ((n.factorial : ℝ)⁻¹ • (fueterSym s x * a)) := by
  have hP : ContDiff ℝ ∞ fun x => (n.factorial : ℝ)⁻¹ • (fueterSym s x * a) :=
    ((contDiff_fueterSym s).mul contDiff_const).const_smul _
  have hPD : ∀ x, quaternionDirac (fun x => (n.factorial : ℝ)⁻¹ • (fueterSym s x * a)) x = 0 :=
    fun x => by
      have hd : DifferentiableAt ℝ (fueterSym s) x := (contDiff_fueterSym s).differentiable (by simp) x
      rw [quaternionDirac_const_smul _ (hd.mul_const a), quaternionDirac_mul_const hd,
        quaternionDirac_fueterSym, zero_mul, smul_zero]
  refine ⟨?_, fun x => quaternionDirac_iterate_axisPower_smul_eqOn_zero isOpen_univ hP.contDiffOn
    (fun x _ => hPD x) hmk (mem_univ x)⟩
  exact (by simp only [axisPower]; fun_prop : ContDiff ℝ ∞ fun x : EuclideanPoint 4 =>
    axisPower m (x 0)).smul hP

/-- **The Laurent expansion is unique** [Bra76b, Theorem 3.3]: if the inner series
`∑ₙ ∑_s ∑_{m<k} (x₀ᵐ/m!) P_s(x) a_{n,m,s}`, `P_s = (1/n!) ∑_σ z_{s∘σ}`, converges locally uniformly to
`f₁′` in `B(0, R)` and the outer series `∑ₙ ∑_s ∑_{m<k} (x₀ᵐ/m!) Q_s(x) b_{n,m,s}` to `−f₂′` in
`|x| > r`, then for `f = f₁′ + f₂′` and `r < ρ₁ < |x| < ρ₂ < R` the Cauchy-type integrals of `f`
over `|u| = ρ₂` and `|u| = ρ₁`, the first and second series of Theorem 3.1 up to sign, are
`f₁′(x)` and `−f₂′(x)`. -/
theorem quaternionLaurent_unique {k : ℕ} (hk : 0 < k) {r R : ℝ} (hr : 0 ≤ r)
    (a b : (n : ℕ) → ℕ → (Fin n → Fin 3) → ℍ) {I O : EuclideanPoint 4 → ℍ}
    (hI : TendstoLocallyUniformlyOn (fun N x => ∑ n ∈ Finset.range N, ∑ s : Fin n → Fin 3,
      ∑ m ∈ Finset.range k, axisPower m (x 0) • ((n.factorial : ℝ)⁻¹ • (fueterSym s x * a n m s)))
      I atTop (euclideanBall 0 R))
    (hO : TendstoLocallyUniformlyOn (fun N x => ∑ n ∈ Finset.range N, ∑ s : Fin n → Fin 3,
      ∑ m ∈ Finset.range k, axisPower m (x 0) • (quaternionOuterFunction s x * b n m s))
      O atTop {x | r < euclideanNorm x})
    {ρ₁ ρ₂ : ℝ} (h1 : r < ρ₁) (h2 : ρ₂ < R) {x : EuclideanPoint 4} (hx1 : ρ₁ < euclideanNorm x)
    (hx2 : euclideanNorm x < ρ₂) :
    quaternionCauchyTypeIntegral k 0 ρ₂ (fun j => quaternionDirac^[j] fun y => I y - O y) x = I x ∧
      quaternionCauchyTypeIntegral k 0 ρ₁ (fun j => quaternionDirac^[j] fun y => I y - O y) x =
        O x := by
  have hIe : ∀ N, IsQuaternionEntire k fun x => ∑ n ∈ Finset.range N, ∑ s : Fin n → Fin 3,
      ∑ m ∈ Finset.range k, axisPower m (x 0) • ((n.factorial : ℝ)⁻¹ • (fueterSym s x * a n m s)) :=
    fun N => isQuaternionEntire_sum _ fun n _ => isQuaternionEntire_sum _ fun s _ =>
      isQuaternionEntire_sum _ fun m hm => isQuaternionEntire_innerTerm (Finset.mem_range.1 hm) s _
  have hB : IsOpen (euclideanBall (0 : EuclideanPoint 4) R) := isOpen_euclideanBall 0 R
  obtain ⟨hIs, hID⟩ := quaternionDirac_iterate_eqOn_zero_of_tendstoLocallyUniformlyOn hB
    (Eventually.of_forall fun N => ⟨(hIe N).1.contDiffOn.of_le (by exact_mod_cast le_top),
      fun y _ => (hIe N).2 y⟩) hI
  have hOt : ∀ N, IsQuaternionOuterType k r fun x => ∑ n ∈ Finset.range N, ∑ s : Fin n → Fin 3,
      ∑ m ∈ Finset.range k, axisPower m (x 0) • (quaternionOuterFunction s x * b n m s) :=
    fun N => isQuaternionOuterType_sum hr _ fun n _ => isQuaternionOuterType_sum hr _ fun s _ =>
      isQuaternionOuterType_sum hr _ fun m hm =>
        isQuaternionOuterType_outerTerm (Finset.mem_range.1 hm) hr s _
  exact quaternionCauchyTypeIntegral_eq_of_laurent hk hr (hIs.of_le (by exact_mod_cast le_top)) hID
    hOt hO h1 h2 hx1 hx2

end CliffordAnalysis
