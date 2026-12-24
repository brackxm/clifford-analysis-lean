/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterSceAppellSeries

/-!
# The Fueter–Sce map on entire slice functions

[DDG23b, §3.2, pp. 9–13]. For an entire intrinsic `F(z) = ∑ₖ aₖ zᵏ` with real `aₖ`, odd
`n = 2m + 1`, on all of `ℝ^{n+1}`:

* `sliceExtension_eq_sliceSeries_of_hasSum` — its slice extension is the series `∑ₖ aₖ xᵏ`;
* `smoothCKLaplacian_iterate_sliceExtension_of_hasSum` — `Δᵐ F(x) = γₙ ∑ₖ (2m + k)!/k! a_{2m+k}
  P_k(x)`, the series of Theorem 3.8;
* `generalizedCKAnalytic_eq_generalizedCKSeries_of_hasSum` — `GCK[f₀] = ∑ₖ bₖ P_k` for an entire
  real `f₀ = ∑ₖ bₖ tᵏ`;
* `smoothCKConjugateDirac_generalizedCKSeries` — `∂̄ ∑ₖ P_k cₖ = 2 ∑ₖ (k + 1) P_k c_{k+1}`, the Appell
  property (3.4) termwise, for an entire series;
* `cliffordAbs_generalizedCKSeries_zero_le` — `|∑ₖ P_k(x) cₖ| ≤ ∑ₖ |x|ᵏ |cₖ|`, from (3.10).

No series is differentiated termwise: both sides of the derivative formulas are monogenic on
`ℝ^{n+1}` and agree near the axis, where the generalized CK extension intertwines `d/dx₀` with
`½ ∂̄` (`smoothCKConjugateDirac_generalizedCKAnalytic`).

See the reference key in `references.md`.
-/

@[expose] public section

open Finset Filter Topology Complex ComplexConjugate

open scoped Nat ENNReal NNReal

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Entire vector power series are analytic -/

/-- `t ↦ ∑ₖ tᵏ vₖ` is analytic at `0` when `∑ₖ ‖vₖ‖ rᵏ` converges for some `r > 0`. -/
theorem analyticAt_tsum_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℕ → E} {r : ℝ} (hr : 0 < r) (hv : Summable fun k => ‖v k‖ * r ^ k) :
    AnalyticAt ℝ (fun t : ℝ => ∑' k, t ^ k • v k) 0 := by
  set P : FormalMultilinearSeries ℝ ℝ E := fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (v k)
  have hrad : (Real.toNNReal r : ℝ≥0∞) ≤ P.radius := P.le_radius_of_summable_norm (by
    simpa [P, ContinuousMultilinearMap.norm_mkPiRing, Real.coe_toNNReal _ hr.le] using hv)
  have hpos : 0 < P.radius := lt_of_lt_of_le (by simpa using hr) hrad
  have h := (P.hasFPowerSeriesOnBall hpos).analyticAt
  convert h using 1
  funext t
  simp [P, FormalMultilinearSeries.sum, ContinuousMultilinearMap.mkPiRing_apply]

/-! ## Entire real series -/

/-- The real coefficients make `F` intrinsic: `F(z̄) = F(z)‾`. -/
theorem conj_of_hasSum {F : ℂ → ℂ} {a : ℕ → ℝ} (ha : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (F z))
    (z : ℂ) : F (conj z) = conj (F z) := by
  refine (ha (conj z)).unique ?_
  have h := (ha z).mapL Complex.conjCLE.toContinuousLinearMap
  convert h using 1
  · funext k
    simp [map_mul, map_pow]
  · rfl

/-- **The slice extension of an entire real series** `F(z) = ∑ₖ aₖ zᵏ` is `∑ₖ aₖ xᵏ`
[DDG23b, Definition 3.6, p. 10]. -/
theorem hasSum_sliceExtension_of_hasSum {F : ℂ → ℂ} {a : ℕ → ℝ}
    (ha : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (F z)) (ω₀ : unitSphere n)
    (p : ℝ × EuclideanPoint n) :
    HasSum (fun k => 𝔈 (a k • ckParavector p ^ k)) (𝔈 (sliceExtension F p)) := by
  obtain ⟨ω, hω⟩ := exists_slicePoint_eq_of_unitSphere ω₀ p
  set z : ℂ := (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I
  have hx : sliceHom ω z = ckParavector p := by
    rw [← paravector_slicePoint, hω]
    rfl
  have hS : sliceExtension F p = sliceHom ω (F z) := by
    rw [← hω]
    exact sliceExtension_slicePoint (D := Set.univ) (fun z _ => conj_of_hasSum ha z) ω trivial
  rw [hS, ← sliceHomCLM_apply]
  convert (ha z).mapL (sliceHomCLM ω) using 1
  funext k
  rw [sliceHomCLM_apply, map_mul, map_pow, hx, show sliceHom ω (a k : ℂ) = algebraMap ℝ _ (a k) from
    (sliceHom ω).commutes _, ← Algebra.smul_def]

private theorem sliceExtension_eq_sliceSeries_of_hasSum {F : ℂ → ℂ} {a : ℕ → ℝ}
    (ha : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (F z)) (ω₀ : unitSphere n)
    (p : ℝ × EuclideanPoint n) :
    sliceExtension F p = sliceSeries 0 (fun k => a k • 1) (ckParavector p) := by
  have h := (hasSum_sliceExtension_of_hasSum ha ω₀ p).tsum_eq
  rw [sliceSeries_zero]
  apply (𝔈).injective
  rw [LinearEquiv.apply_symm_apply, ← h]
  refine tsum_congr fun k => ?_
  rw [mul_smul_comm, mul_one]

theorem summable_coeff_smul_one {a : ℕ → ℝ} (hs : ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k) :
    ∀ r, 0 ≤ r →
      Summable fun k => ‖𝔈 (a k • (1 : EuclideanCliffordAlgebra n))‖ * r ^ k := fun r hr =>
  ((hs r hr).mul_left ‖𝔈 1‖).congr fun k => by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    ring

/-- **The Fueter–Sce map on an entire slice function** [DDG23b, proof of Theorem 3.8, p. 10],
`n = 2m + 1`: for `F(z) = ∑ₖ aₖ zᵏ` with real `aₖ`, on all of `ℝ^{n+1}`,
`Δᵐ F(x) = γₙ ∑ₖ (2m + k)!/k! a_{2m+k} P_k(x)`. -/
theorem smoothCKLaplacian_iterate_sliceExtension_of_hasSum (m : ℕ) {F : ℂ → ℂ} {a : ℕ → ℝ}
    (hs : ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k)
    (ha : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (F z)) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKLaplacian^[m] (sliceExtension F) p = fueterSceConst m •
      generalizedCKSeries 0 (fun k => ((((2 * m + k) ! / k ! : ℝ)) * a (2 * m + k)) • 1) p := by
  have hfun : sliceExtension (n := 2 * m + 1) F =
      fun q => sliceSeries 0 (fun k => a k • 1) (ckParavector q) :=
    funext fun q => sliceExtension_eq_sliceSeries_of_hasSum ha (firstUnitVector m) q
  rw [hfun, smoothCKLaplacian_iterate_sliceSeries m (R := ckNorm p + 1)
    (fun r hr _ => summable_coeff_smul_one hs r hr) (by linarith)]
  simp only [smul_smul]

/-- **`GCK[f₀] = ∑ₖ bₖ P_k`** for an entire real `f₀(t) = ∑ₖ bₖ tᵏ`, on all of `ℝ^{n+1}`. -/
theorem generalizedCKAnalytic_eq_generalizedCKSeries_of_hasSum (hn : n ≠ 0) {f : ℝ → ℝ}
    {a : ℕ → ℝ} (hs : ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k)
    (ha : ∀ t, HasSum (fun k => a k * t ^ k) (f t)) (p : ℝ × EuclideanPoint n) :
    generalizedCKAnalytic (fun t => f t • 𝔈 1) p = generalizedCKSeries 0 (fun k => a k • 1) p := by
  refine generalizedCKAnalytic_eq_generalizedCKSeries hn (R := |p.1| + euclideanNorm p.2 + 1)
    (fun r hr _ => summable_coeff_smul_one hs r hr) (fun t _ => ?_) (by linarith)
  rw [← (ha t).tsum_eq, ← Summable.tsum_smul_const (ha t).summable]
  refine tsum_congr fun k => ?_
  rw [map_smul, smul_smul, mul_comm]

/-- **The hypercomplex derivative of an entire Clifford–Appell series**, `n ≥ 1`:
`∂̄ ∑ₖ P_k cₖ = ∑ₖ 2(k + 1) P_k c_{k+1}` on `ℝ^{n+1}`, the Appell property (3.4) termwise. -/
theorem smoothCKConjugateDirac_generalizedCKSeries (hn : n ≠ 0) {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) (p : ℝ × EuclideanPoint n) :
    smoothCKConjugateDirac (generalizedCKSeries 0 c) p =
      generalizedCKSeries 0 (fun k : ℕ => (2 * ((k : ℝ) + 1)) • c (k + 1)) p := by
  set f₀ : ℝ → EuclideanCliffordCoordinates n := fun t => ∑' k, t ^ k • 𝔈 (c k) with hf₀
  have hGCK : generalizedCKAnalytic f₀ = generalizedCKSeries 0 c := funext fun q =>
    generalizedCKAnalytic_eq_generalizedCKSeries hn (R := |q.1| + euclideanNorm q.2 + 1)
      (fun r hr _ => hc r hr) (fun t _ => rfl) (by linarith)
  have hd : ∀ r, 0 ≤ r → Summable fun k : ℕ => ‖𝔈 (((k : ℝ) + 1) • c (k + 1))‖ * r ^ k :=
    fun r hr => (summable_descFactorial_shift (R := r + 1) (fun r' hr' _ => hc r' hr') 1 r hr
      (by linarith)).congr fun k => by
        rw [factorial_div_factorial_eq_descFactorial 1 k, Nat.descFactorial_one, add_comm 1 k]
        push_cast
        rfl
  have hc' : ∀ r, 0 ≤ r → Summable fun k : ℕ => ‖𝔈 ((2 * ((k : ℝ) + 1)) • c (k + 1))‖ * r ^ k :=
    fun r hr => ((hd r hr).mul_left 2).congr fun k => by
      rw [mul_smul, map_smul (𝔈) (2 : ℝ), norm_smul]
      norm_num
      ring
  have hder : deriv f₀ = fun t => ∑' k : ℕ, t ^ k • 𝔈 (((k : ℝ) + 1) • c (k + 1)) := by
    funext t
    have h := iteratedDeriv_powSeries (t₀ := 0) (R := |t| + 1) (fun r hr _ => hc r hr) 1
      (t := t) (by simp)
    simp only [sub_zero] at h
    rw [← iteratedDeriv_one, hf₀, h, powDerivSeries]
    refine tsum_congr fun k => ?_
    rw [Nat.descFactorial_one, sub_zero, map_smul, smul_smul]
    push_cast
    ring_nf
  have hGCK' : generalizedCKAnalytic (deriv f₀) =
      generalizedCKSeries 0 (fun k : ℕ => ((k : ℝ) + 1) • c (k + 1)) := by
    rw [hder]
    exact funext fun q =>
      generalizedCKAnalytic_eq_generalizedCKSeries hn (R := |q.1| + euclideanNorm q.2 + 1)
        (fun r hr _ => hd r hr) (fun t _ => rfl) (by linarith)
  have hF : SmoothCKMonogenicOnNhd (generalizedCKSeries 0 c) Set.univ :=
    smoothCKMonogenicOnNhd_univ_generalizedCKSeries hn 0 (fun r => hc r r.2)
  have hL : SmoothCKMonogenicOnNhd (smoothCKConjugateDirac (generalizedCKSeries 0 c)) Set.univ :=
    smoothCKMonogenicOnNhd_smoothCKConjugateDirac (by omega) isOpen_univ
      (harmonicOnNhd_ckCoordinates_comp isOpen_univ hF)
  have hR : SmoothCKMonogenicOnNhd
      (generalizedCKSeries 0 (fun k : ℕ => (2 * ((k : ℝ) + 1)) • c (k + 1))) Set.univ :=
    smoothCKMonogenicOnNhd_univ_generalizedCKSeries hn 0 (fun r => hc' r r.2)
  have han : AnalyticAt ℝ f₀ 0 := analyticAt_tsum_pow_smul one_pos (by simpa using hc 1 zero_le_one)
  obtain ⟨ε, hε, hE⟩ := smoothCKConjugateDirac_generalizedCKAnalytic hn han
  have hev : smoothCKConjugateDirac (generalizedCKSeries 0 c) =ᶠ[𝓝 0]
      generalizedCKSeries 0 (fun k : ℕ => (2 * ((k : ℝ) + 1)) • c (k + 1)) := by
    filter_upwards [(isOpen_axialDomain (n := n) Metric.isOpen_ball).mem_nhds
      (show (0 : ℝ × EuclideanPoint n) ∈ axialDomain n (Metric.ball ((0 : ℝ), (0 : ℝ)) ε) by
        simp [mem_axialDomain, euclideanNormSq, hε])] with q hq
    have h := hE hq
    rw [hGCK, hGCK'] at h
    simp only at h
    simp only [mul_smul]
    rw [generalizedCKSeries_smul, ← h, smul_smul]
    norm_num
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (Nat.one_le_iff_ne_zero.2 hn) isOpen_univ
    isPreconnected_univ hL hR (Set.mem_univ 0) hev (Set.mem_univ p)

/-- **`|∑ₖ P_k(x) cₖ| ≤ ∑ₖ |x|ᵏ |cₖ|`**, from (3.10). -/
theorem cliffordAbs_generalizedCKSeries_zero_le (hn : n ≠ 0) {c : ℕ → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hs : Summable fun k => ‖𝔈 (c k)‖ * ckNorm p ^ k) :
    cliffordAbs (generalizedCKSeries 0 c p) ≤ ∑' k, ckNorm p ^ k * cliffordAbs (c k) := by
  have h := (hasSum_generalizedCKSeries_zero hn hs).mapL
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Finset (Fin n) => ℝ)).symm.toContinuousLinearMap
  have hg : Summable fun k => ckNorm p ^ k * cliffordAbs (c k) :=
    (hs.mul_left (2 ^ n)).of_nonneg_of_le
      (fun k => mul_nonneg (pow_nonneg (ckNorm_nonneg p) k) (cliffordAbs_nonneg _)) fun k => by
        have := cliffordAbs_le_norm_coord (c k)
        have := pow_nonneg (ckNorm_nonneg p) k
        nlinarith
  exact h.norm_le_of_bounded hg.hasSum fun k =>
    cliffordAbs_ckAppellPolynomial_mul_le hn k p (c k)

/-! ## The elementary functions -/

/-- The Taylor coefficients of `exp`. -/
def expCoeff (k : ℕ) : ℝ := (k ! : ℝ)⁻¹

/-- The Taylor coefficients of `cosh`. -/
def coshCoeff (k : ℕ) : ℝ := if Even k then (k ! : ℝ)⁻¹ else 0

/-- The Taylor coefficients of `sinh`. -/
def sinhCoeff (k : ℕ) : ℝ := if Even k then 0 else (k ! : ℝ)⁻¹

/-- The Taylor coefficients of `cos`. -/
def cosCoeff (k : ℕ) : ℝ := if Even k then (-1) ^ (k / 2) * (k ! : ℝ)⁻¹ else 0

/-- The Taylor coefficients of `sin`. -/
def sinCoeff (k : ℕ) : ℝ := if Even k then 0 else (-1) ^ (k / 2) * (k ! : ℝ)⁻¹

private theorem abs_le_of_cases {a : ℕ → ℝ} (h : ∀ k, a k = 0 ∨ |a k| = (k ! : ℝ)⁻¹) (k : ℕ) :
    |a k| ≤ (k ! : ℝ)⁻¹ := by
  rcases h k with h | h
  · rw [h, abs_zero]; positivity
  · exact h.le

theorem summable_of_abs_le {a : ℕ → ℝ} (h : ∀ k, |a k| ≤ (k ! : ℝ)⁻¹) :
    ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k := fun r hr =>
  (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun k => by positivity) fun k => by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left (h k) (pow_nonneg hr k)

private theorem abs_expCoeff (k : ℕ) : |expCoeff k| = (k ! : ℝ)⁻¹ := abs_of_nonneg (by unfold expCoeff; positivity)

private theorem abs_coshCoeff_le (k : ℕ) : |coshCoeff k| ≤ (k ! : ℝ)⁻¹ :=
  abs_le_of_cases (fun k => by unfold coshCoeff; split_ifs <;> simp) k

private theorem abs_sinhCoeff_le (k : ℕ) : |sinhCoeff k| ≤ (k ! : ℝ)⁻¹ :=
  abs_le_of_cases (fun k => by unfold sinhCoeff; split_ifs <;> simp) k

private theorem abs_cosCoeff (k : ℕ) : |cosCoeff k| = coshCoeff k := by
  unfold cosCoeff coshCoeff; split_ifs <;> simp [abs_mul]

private theorem abs_sinCoeff (k : ℕ) : |sinCoeff k| = sinhCoeff k := by
  unfold sinCoeff sinhCoeff; split_ifs <;> simp [abs_mul]

private theorem abs_coshCoeff (k : ℕ) : |coshCoeff k| = coshCoeff k := by
  unfold coshCoeff; split_ifs <;> simp

private theorem abs_sinhCoeff (k : ℕ) : |sinhCoeff k| = sinhCoeff k := by
  unfold sinhCoeff; split_ifs <;> simp

/-- A series vanishing at the odd indices is summed over the even ones. -/
theorem hasSum_even_iff {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {f : ℕ → α} {s : α}
    (hf : ∀ k, ¬ Even k → f k = 0) : HasSum (fun j => f (2 * j)) s ↔ HasSum f s :=
  (Function.Injective.hasSum_iff (g := fun j => 2 * j) (fun a b h => by simpa using h)
    fun k hk => hf k fun ⟨j, hj⟩ => hk ⟨j, by simp only; omega⟩)

/-- A series vanishing at the even indices is summed over the odd ones. -/
theorem hasSum_odd_iff {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {f : ℕ → α} {s : α}
    (hf : ∀ k, Even k → f k = 0) : HasSum (fun j => f (2 * j + 1)) s ↔ HasSum f s :=
  (Function.Injective.hasSum_iff (g := fun j => 2 * j + 1) (fun a b h => by simpa using h)
    fun k hk => hf k (by
      rcases Nat.even_or_odd k with he | ⟨j, hj⟩
      · exact he
      · exact absurd ⟨j, hj.symm⟩ hk))

private theorem hasSum_expCoeff (z : ℂ) : HasSum (fun k => (expCoeff k : ℂ) * z ^ k) (Complex.exp z) := by
  have h := NormedSpace.expSeries_div_hasSum_exp z
  rw [← Complex.exp_eq_exp_ℂ] at h
  convert h using 1
  funext k
  simp [expCoeff, div_eq_inv_mul]

theorem hasSum_expCoeff_real (t : ℝ) : HasSum (fun k => expCoeff k * t ^ k) (Real.exp t) := by
  have h := NormedSpace.expSeries_div_hasSum_exp t
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  funext k
  simp [expCoeff, div_eq_inv_mul]

private theorem hasSum_coshCoeff (z : ℂ) :
    HasSum (fun k => (coshCoeff k : ℂ) * z ^ k) (Complex.cosh z) := by
  refine (hasSum_even_iff fun k hk => by simp [coshCoeff, hk]).1 ?_
  convert Complex.hasSum_cosh z using 1
  funext j
  simp [coshCoeff, div_eq_inv_mul]

theorem hasSum_coshCoeff_real (t : ℝ) : HasSum (fun k => coshCoeff k * t ^ k) (Real.cosh t) := by
  refine (hasSum_even_iff fun k hk => by simp [coshCoeff, hk]).1 ?_
  convert Real.hasSum_cosh t using 1
  funext j
  simp [coshCoeff, div_eq_inv_mul]

private theorem hasSum_sinhCoeff (z : ℂ) :
    HasSum (fun k => (sinhCoeff k : ℂ) * z ^ k) (Complex.sinh z) := by
  refine (hasSum_odd_iff fun k hk => by simp [sinhCoeff, hk]).1 ?_
  convert Complex.hasSum_sinh z using 1
  funext j
  simp [sinhCoeff, div_eq_inv_mul]

private theorem hasSum_sinhCoeff_real (t : ℝ) : HasSum (fun k => sinhCoeff k * t ^ k) (Real.sinh t) := by
  refine (hasSum_odd_iff fun k hk => by simp [sinhCoeff, hk]).1 ?_
  convert Real.hasSum_sinh t using 1
  funext j
  simp [sinhCoeff, div_eq_inv_mul]

private theorem hasSum_cosCoeff (z : ℂ) : HasSum (fun k => (cosCoeff k : ℂ) * z ^ k) (Complex.cos z) := by
  refine (hasSum_even_iff fun k hk => by simp [cosCoeff, hk]).1 ?_
  convert Complex.hasSum_cos z using 1
  funext j
  simp [cosCoeff, div_eq_inv_mul]
  ring

theorem hasSum_cosCoeff_real (t : ℝ) : HasSum (fun k => cosCoeff k * t ^ k) (Real.cos t) := by
  refine (hasSum_even_iff fun k hk => by simp [cosCoeff, hk]).1 ?_
  convert Real.hasSum_cos t using 1
  funext j
  simp [cosCoeff, div_eq_inv_mul]
  ring

private theorem hasSum_sinCoeff (z : ℂ) : HasSum (fun k => (sinCoeff k : ℂ) * z ^ k) (Complex.sin z) := by
  refine (hasSum_odd_iff fun k hk => by simp [sinCoeff, hk]).1 ?_
  convert Complex.hasSum_sin z using 1
  funext j
  have h : (2 * j + 1) / 2 = j := by omega
  simp [sinCoeff, div_eq_inv_mul, h]
  ring

private theorem hasSum_sinCoeff_real (t : ℝ) : HasSum (fun k => sinCoeff k * t ^ k) (Real.sin t) := by
  refine (hasSum_odd_iff fun k hk => by simp [sinCoeff, hk]).1 ?_
  convert Real.hasSum_sin t using 1
  funext j
  have h : (2 * j + 1) / 2 = j := by omega
  simp [sinCoeff, div_eq_inv_mul, h]
  ring

/-! ### Shifting by `2m` derivatives -/

private theorem fact_div_mul_inv (m k : ℕ) :
    (((2 * m + k) ! / k ! : ℝ)) * ((2 * m + k) ! : ℝ)⁻¹ = (k ! : ℝ)⁻¹ := by
  field_simp

private theorem even_two_mul_add_iff (m k : ℕ) : Even (2 * m + k) ↔ Even k := by
  simp [Nat.even_add]

private theorem two_mul_add_div_two (m k : ℕ) : (2 * m + k) / 2 = m + k / 2 := by omega

private theorem shift_expCoeff (m k : ℕ) :
    (((2 * m + k) ! / k ! : ℝ)) * expCoeff (2 * m + k) = 1 * expCoeff k := by
  simp only [expCoeff, fact_div_mul_inv, one_mul]

private theorem shift_coshCoeff (m k : ℕ) :
    (((2 * m + k) ! / k ! : ℝ)) * coshCoeff (2 * m + k) = 1 * coshCoeff k := by
  simp only [coshCoeff, even_two_mul_add_iff, one_mul]
  split_ifs
  · exact fact_div_mul_inv m k
  · exact mul_zero _

private theorem shift_sinhCoeff (m k : ℕ) :
    (((2 * m + k) ! / k ! : ℝ)) * sinhCoeff (2 * m + k) = 1 * sinhCoeff k := by
  simp only [sinhCoeff, even_two_mul_add_iff, one_mul]
  split_ifs
  · exact mul_zero _
  · exact fact_div_mul_inv m k

private theorem shift_cosCoeff (m k : ℕ) :
    (((2 * m + k) ! / k ! : ℝ)) * cosCoeff (2 * m + k) = (-1) ^ m * cosCoeff k := by
  simp only [cosCoeff, even_two_mul_add_iff, two_mul_add_div_two]
  split_ifs
  · rw [pow_add, ← fact_div_mul_inv m k]
    ring
  · simp

private theorem shift_sinCoeff (m k : ℕ) :
    (((2 * m + k) ! / k ! : ℝ)) * sinCoeff (2 * m + k) = (-1) ^ m * sinCoeff k := by
  simp only [sinCoeff, even_two_mul_add_iff, two_mul_add_div_two]
  split_ifs
  · simp
  · rw [pow_add, ← fact_div_mul_inv m k]
    ring

/-! ### The engine -/

/-- **`Δᵐ` of an entire slice function as a Clifford–Appell series**, `n = 2m + 1`: when
`(2m + k)!/k! a_{2m+k} = μ aₖ`, that is `F⁽²ᵐ⁾ = μ F`, `Δᵐ F(x) = ∑ₖ γₙ μ aₖ P_k(x)`. -/
theorem smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKSeries (m : ℕ) {F : ℂ → ℂ}
    {a : ℕ → ℝ} {μ : ℝ} (hs : ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k)
    (ha : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (F z))
    (hshift : ∀ k, (((2 * m + k) ! / k ! : ℝ)) * a (2 * m + k) = μ * a k) :
    smoothCKLaplacian^[m] (sliceExtension (n := 2 * m + 1) F) =
      generalizedCKSeries 0 (fun k => (fueterSceConst m * μ * a k) • 1) := by
  funext p
  rw [smoothCKLaplacian_iterate_sliceExtension_of_hasSum m hs ha p, ← generalizedCKSeries_smul]
  congr 1
  funext k
  rw [hshift, smul_smul]
  ring_nf

private theorem summable_const_mul {a : ℕ → ℝ} (c : ℝ)
    (hs : ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k) :
    ∀ r, 0 ≤ r → Summable fun k => |c * a k| * r ^ k := fun r hr =>
  ((hs r hr).mul_left |c|).congr fun k => by rw [abs_mul]; ring

/-- **The Fueter–Sce map as a generalized CK extension** [DDG23b, (3.7)–(3.9), pp. 9–10]: when
`F⁽²ᵐ⁾ = μ F`, `Δᵐ F(x) = γₙ μ GCK[F(x₀)]` on `ℝ^{n+1}`. -/
theorem smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKAnalytic (m : ℕ) {F : ℂ → ℂ}
    {f : ℝ → ℝ} {a : ℕ → ℝ} {μ : ℝ} (hs : ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k)
    (ha : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (F z))
    (hf : ∀ t, HasSum (fun k => a k * t ^ k) (f t))
    (hshift : ∀ k, (((2 * m + k) ! / k ! : ℝ)) * a (2 * m + k) = μ * a k)
    (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKLaplacian^[m] (sliceExtension F) p = (fueterSceConst m * μ) •
      generalizedCKAnalytic (fun t => f t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p := by
  rw [smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKSeries m hs ha hshift,
    generalizedCKAnalytic_eq_generalizedCKSeries_of_hasSum (Nat.succ_ne_zero _) hs hf,
    ← generalizedCKSeries_smul]
  simp only [smul_smul]

/-- **The Clifford–Appell expansion** [DDG23b, Theorem 3.8, p. 10]: when `F⁽²ᵐ⁾ = μ F`,
`Δᵐ F(x) = ∑ₖ γₙ μ aₖ P_k(x)`, absolutely convergent on `ℝ^{n+1}`. -/
theorem hasSum_smoothCKLaplacian_iterate_sliceExtension (m : ℕ) {F : ℂ → ℂ} {a : ℕ → ℝ} {μ : ℝ}
    (hs : ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k)
    (ha : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (F z))
    (hshift : ∀ k, (((2 * m + k) ! / k ! : ℝ)) * a (2 * m + k) = μ * a k)
    (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
        ((fueterSceConst m * μ * a k) • ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) k) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (smoothCKLaplacian^[m] (sliceExtension F) p)) := by
  rw [smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKSeries m hs ha hshift]
  have h := hasSum_generalizedCKSeries_zero (Nat.succ_ne_zero (2 * m))
    (c := fun k => (fueterSceConst m * μ * a k) • 1) (p := p)
    (summable_coeff_smul_one (summable_const_mul _ hs) _ (ckNorm_nonneg p))
  simpa only [mul_smul_comm, mul_one] using h

/-- **The hypercomplex derivative of `Δᵐ F`** [DDG23b, Proposition 3.9, p. 11]: when
`F⁽²ᵐ⁾ = μ F`, `G⁽²ᵐ⁾ = μ G` and `F′ = σ G`, `∂̄ Δᵐ F = 2σ Δᵐ G` on `ℝ^{n+1}`. -/
theorem smoothCKConjugateDirac_smoothCKLaplacian_iterate_sliceExtension (m : ℕ) {F G : ℂ → ℂ}
    {a b : ℕ → ℝ} {μ σ : ℝ} (hsa : ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k)
    (hsb : ∀ r, 0 ≤ r → Summable fun k => |b k| * r ^ k)
    (ha : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (F z))
    (hb : ∀ z, HasSum (fun k => (b k : ℂ) * z ^ k) (G z))
    (hshifta : ∀ k, (((2 * m + k) ! / k ! : ℝ)) * a (2 * m + k) = μ * a k)
    (hshiftb : ∀ k, (((2 * m + k) ! / k ! : ℝ)) * b (2 * m + k) = μ * b k)
    (hab : ∀ k : ℕ, ((k : ℝ) + 1) * a (k + 1) = σ * b k) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKConjugateDirac (smoothCKLaplacian^[m] (sliceExtension F)) p =
      (2 * σ) • smoothCKLaplacian^[m] (sliceExtension G) p := by
  rw [smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKSeries m hsa ha hshifta,
    smoothCKConjugateDirac_generalizedCKSeries (Nat.succ_ne_zero _)
      (summable_coeff_smul_one (summable_const_mul _ hsa)),
    smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKSeries m hsb hb hshiftb,
    ← generalizedCKSeries_smul]
  congr 1
  funext k
  rw [smul_smul, smul_smul]
  congr 1
  linear_combination (2 * fueterSceConst m * μ) * hab k

/-- **The estimate** [DDG23b, Proposition 3.11, p. 11]: when `F⁽²ᵐ⁾ = μ F` with `|μ| = 1`,
`|Δᵐ F(x)| ≤ |γₙ| ∑ₖ |aₖ| |x|ᵏ`, by (3.10). -/
theorem cliffordAbs_smoothCKLaplacian_iterate_sliceExtension_le (m : ℕ) {F : ℂ → ℂ} {a : ℕ → ℝ}
    {μ : ℝ} (hμ : |μ| = 1) (hs : ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k)
    (ha : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (F z))
    (hshift : ∀ k, (((2 * m + k) ! / k ! : ℝ)) * a (2 * m + k) = μ * a k)
    (p : ℝ × EuclideanPoint (2 * m + 1)) :
    cliffordAbs (smoothCKLaplacian^[m] (sliceExtension F) p) ≤
      |fueterSceConst m| * ∑' k, |a k| * ckNorm p ^ k := by
  rw [smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKSeries m hs ha hshift]
  have h1 : cliffordAbs (1 : EuclideanCliffordAlgebra (2 * m + 1)) = 1 := cliffordAbs_one
  refine (cliffordAbs_generalizedCKSeries_zero_le (Nat.succ_ne_zero _)
    (summable_coeff_smul_one (summable_const_mul _ hs) _ (ckNorm_nonneg p))).trans (le_of_eq ?_)
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [cliffordAbs_smul, h1, abs_mul, abs_mul, hμ]
  ring

/-! ### Definition 3.6: the slice elementary functions -/

/-- [DDG23b, Definition 3.6, p. 10]: `eˣ = ∑ₖ xᵏ/k!`. -/
theorem hasSum_sliceExtension_exp (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) ((k ! : ℝ)⁻¹ • ckParavector p ^ k))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (sliceExtension Complex.exp p)) :=
  hasSum_sliceExtension_of_hasSum hasSum_expCoeff (firstUnitVector m) p

/-- [DDG23b, Definition 3.6, p. 10]: `sinh(x) = ∑ₖ x^{2k+1}/(2k + 1)!`. -/
theorem hasSum_sliceExtension_sinh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) (((2 * k + 1) ! : ℝ)⁻¹ • ckParavector p ^ (2 * k + 1)))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (sliceExtension Complex.sinh p)) := by
  have h := hasSum_sliceExtension_of_hasSum hasSum_sinhCoeff (firstUnitVector m) p
  rw [← hasSum_odd_iff fun k hk => by simp [sinhCoeff, hk]] at h
  convert h using 3 with k
  simp [sinhCoeff]

/-- [DDG23b, Definition 3.6, p. 10]: `cosh(x) = ∑ₖ x^{2k}/(2k)!`. -/
theorem hasSum_sliceExtension_cosh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) (((2 * k) ! : ℝ)⁻¹ • ckParavector p ^ (2 * k)))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (sliceExtension Complex.cosh p)) := by
  have h := hasSum_sliceExtension_of_hasSum hasSum_coshCoeff (firstUnitVector m) p
  rw [← hasSum_even_iff fun k hk => by simp [coshCoeff, hk]] at h
  convert h using 3 with k
  simp [coshCoeff]

/-- [DDG23b, Definition 3.6, p. 10]: `sin(x) = ∑ₖ (−1)ᵏ x^{2k+1}/(2k + 1)!`. -/
theorem hasSum_sliceExtension_sin (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) (((-1) ^ k / (2 * k + 1) ! : ℝ) • ckParavector p ^ (2 * k + 1)))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (sliceExtension Complex.sin p)) := by
  have h := hasSum_sliceExtension_of_hasSum hasSum_sinCoeff (firstUnitVector m) p
  rw [← hasSum_odd_iff fun k hk => by simp [sinCoeff, hk]] at h
  convert h using 3 with k
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [sinCoeff, h2, div_eq_mul_inv]

/-- [DDG23b, Definition 3.6, p. 10]: `cos(x) = ∑ₖ (−1)ᵏ x^{2k}/(2k)!`. -/
theorem hasSum_sliceExtension_cos (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) (((-1) ^ k / (2 * k) ! : ℝ) • ckParavector p ^ (2 * k)))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (sliceExtension Complex.cos p)) := by
  have h := hasSum_sliceExtension_of_hasSum hasSum_cosCoeff (firstUnitVector m) p
  rw [← hasSum_even_iff fun k hk => by simp [cosCoeff, hk]] at h
  convert h using 3 with k
  simp [cosCoeff, div_eq_mul_inv]

/-! ### The monogenic elementary functions -/

private theorem summable_expCoeff : ∀ r, 0 ≤ r → Summable fun k => |expCoeff k| * r ^ k :=
  summable_of_abs_le fun k => (abs_expCoeff k).le

theorem summable_coshCoeff : ∀ r, 0 ≤ r → Summable fun k => |coshCoeff k| * r ^ k :=
  summable_of_abs_le abs_coshCoeff_le

private theorem summable_sinhCoeff : ∀ r, 0 ≤ r → Summable fun k => |sinhCoeff k| * r ^ k :=
  summable_of_abs_le abs_sinhCoeff_le

theorem summable_cosCoeff : ∀ r, 0 ≤ r → Summable fun k => |cosCoeff k| * r ^ k :=
  summable_of_abs_le fun k => (abs_cosCoeff k).trans_le (by simpa [abs_coshCoeff] using abs_coshCoeff_le k)

private theorem summable_sinCoeff : ∀ r, 0 ≤ r → Summable fun k => |sinCoeff k| * r ^ k :=
  summable_of_abs_le fun k => (abs_sinCoeff k).trans_le (by simpa [abs_sinhCoeff] using abs_sinhCoeff_le k)

/-- **The monogenic exp** [DDG23b, Definition 3.7, p. 10], `EXP(x) = Δ^{(n−1)/2} exp(x)`,
`n = 2m + 1`, `exp(x)` the slice exp of Definition 3.6. -/
def monogenicExp (m : ℕ) : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
  smoothCKLaplacian^[m] (sliceExtension Complex.exp)

private theorem monogenicExp_eq_generalizedCKSeries (m : ℕ) :
    monogenicExp m = generalizedCKSeries 0 (fun k => (fueterSceConst m * 1 * expCoeff k) • 1) :=
  smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKSeries m summable_expCoeff hasSum_expCoeff
    (shift_expCoeff m)

/-- **The monogenic sinh** [DDG23b, Definition 3.7, p. 10], `SINH(x) = Δ^{(n−1)/2} sinh(x)`,
`n = 2m + 1`, `sinh(x)` the slice sinh of Definition 3.6. -/
def monogenicSinh (m : ℕ) : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
  smoothCKLaplacian^[m] (sliceExtension Complex.sinh)

private theorem monogenicSinh_eq_generalizedCKSeries (m : ℕ) :
    monogenicSinh m = generalizedCKSeries 0 (fun k => (fueterSceConst m * 1 * sinhCoeff k) • 1) :=
  smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKSeries m summable_sinhCoeff hasSum_sinhCoeff
    (shift_sinhCoeff m)

/-- **The monogenic cosh** [DDG23b, Definition 3.7, p. 10], `COSH(x) = Δ^{(n−1)/2} cosh(x)`,
`n = 2m + 1`, `cosh(x)` the slice cosh of Definition 3.6. -/
def monogenicCosh (m : ℕ) : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
  smoothCKLaplacian^[m] (sliceExtension Complex.cosh)

private theorem monogenicCosh_eq_generalizedCKSeries (m : ℕ) :
    monogenicCosh m = generalizedCKSeries 0 (fun k => (fueterSceConst m * 1 * coshCoeff k) • 1) :=
  smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKSeries m summable_coshCoeff hasSum_coshCoeff
    (shift_coshCoeff m)

/-- **The monogenic sin** [DDG23b, Definition 3.7, p. 10], `SIN(x) = Δ^{(n−1)/2} sin(x)`,
`n = 2m + 1`, `sin(x)` the slice sin of Definition 3.6. -/
def monogenicSin (m : ℕ) : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
  smoothCKLaplacian^[m] (sliceExtension Complex.sin)

theorem monogenicSin_eq_generalizedCKSeries (m : ℕ) :
    monogenicSin m = generalizedCKSeries 0 (fun k => (fueterSceConst m * (-1) ^ m * sinCoeff k) • 1) :=
  smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKSeries m summable_sinCoeff hasSum_sinCoeff
    (shift_sinCoeff m)

/-- **The monogenic cos** [DDG23b, Definition 3.7, p. 10], `COS(x) = Δ^{(n−1)/2} cos(x)`,
`n = 2m + 1`, `cos(x)` the slice cos of Definition 3.6. -/
def monogenicCos (m : ℕ) : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
  smoothCKLaplacian^[m] (sliceExtension Complex.cos)

theorem monogenicCos_eq_generalizedCKSeries (m : ℕ) :
    monogenicCos m = generalizedCKSeries 0 (fun k => (fueterSceConst m * (-1) ^ m * cosCoeff k) • 1) :=
  smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKSeries m summable_cosCoeff hasSum_cosCoeff
    (shift_cosCoeff m)

/-! ### (3.8)–(3.9): the Fueter–Sce map and the generalized CK extension coincide -/

/-- [DDG23b, (3.8)–(3.9), p. 10]: `EXP(x) = γₙ GCK[exp(x₀)]` on `ℝ^{n+1}`. -/
theorem monogenicExp_eq_generalizedCKAnalytic (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicExp m p = fueterSceConst m •
      generalizedCKAnalytic (fun t => Real.exp t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p := by
  have h := smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKAnalytic m summable_expCoeff
    hasSum_expCoeff hasSum_expCoeff_real (shift_expCoeff m) p
  rwa [mul_one] at h

/-- [DDG23b, (3.8)–(3.9), p. 10]: `SINH(x) = γₙ GCK[sinh(x₀)]` on `ℝ^{n+1}`. -/
theorem monogenicSinh_eq_generalizedCKAnalytic (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicSinh m p = fueterSceConst m •
      generalizedCKAnalytic (fun t => Real.sinh t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p := by
  have h := smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKAnalytic m summable_sinhCoeff
    hasSum_sinhCoeff hasSum_sinhCoeff_real (shift_sinhCoeff m) p
  rwa [mul_one] at h

/-- [DDG23b, (3.8)–(3.9), p. 10]: `COSH(x) = γₙ GCK[cosh(x₀)]` on `ℝ^{n+1}`. -/
theorem monogenicCosh_eq_generalizedCKAnalytic (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicCosh m p = fueterSceConst m •
      generalizedCKAnalytic (fun t => Real.cosh t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p := by
  have h := smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKAnalytic m summable_coshCoeff
    hasSum_coshCoeff hasSum_coshCoeff_real (shift_coshCoeff m) p
  rwa [mul_one] at h

/-- [DDG23b, (3.8)–(3.9), p. 10]: `SIN(x) = γₙ (−1)^{(n−1)/2} GCK[sin(x₀)]` on `ℝ^{n+1}`. -/
theorem monogenicSin_eq_generalizedCKAnalytic (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicSin m p = (fueterSceConst m * (-1) ^ m) •
      generalizedCKAnalytic (fun t => Real.sin t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p := by
  have h := smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKAnalytic m summable_sinCoeff
    hasSum_sinCoeff hasSum_sinCoeff_real (shift_sinCoeff m) p
  exact h

/-- [DDG23b, (3.8)–(3.9), p. 10]: `COS(x) = γₙ (−1)^{(n−1)/2} GCK[cos(x₀)]` on `ℝ^{n+1}`. -/
theorem monogenicCos_eq_generalizedCKAnalytic (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicCos m p = (fueterSceConst m * (-1) ^ m) •
      generalizedCKAnalytic (fun t => Real.cos t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p := by
  have h := smoothCKLaplacian_iterate_sliceExtension_eq_generalizedCKAnalytic m summable_cosCoeff
    hasSum_cosCoeff hasSum_cosCoeff_real (shift_cosCoeff m) p
  exact h

/-! ### Theorem 3.8: the Clifford–Appell expansions -/

/-- [DDG23b, Theorem 3.8, p. 10]: `EXP(x) = γₙ ∑ₖ P_k(x)/k!`. -/
theorem hasSum_monogenicExp (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) ((fueterSceConst m / k !) • ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) k) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicExp m p)) := by
  rw [monogenicExp]
  have h := hasSum_smoothCKLaplacian_iterate_sliceExtension m summable_expCoeff hasSum_expCoeff
    (shift_expCoeff m) p
  simpa [expCoeff, div_eq_mul_inv] using h

/-- [DDG23b, Theorem 3.8, p. 10, with the lower limit of the table on p. 12]:
`SINH(x) = γₙ ∑_{k ≥ 0} P_{2k+1}(x)/(2k + 1)!`. -/
theorem hasSum_monogenicSinh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) ((fueterSceConst m / (2 * k + 1) !) • ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k + 1)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicSinh m p)) := by
  rw [monogenicSinh]
  have h := hasSum_smoothCKLaplacian_iterate_sliceExtension m summable_sinhCoeff hasSum_sinhCoeff
    (shift_sinhCoeff m) p
  rw [← hasSum_odd_iff fun k hk => by simp [sinhCoeff, hk]] at h
  convert h using 2 with k
  have hk : ¬ Even (2 * k + 1) := by simp
  simp [sinhCoeff, hk, div_eq_mul_inv]

/-- [DDG23b, Theorem 3.8, p. 11]: `COSH(x) = γₙ ∑ₖ P_{2k}(x)/(2k)!`. -/
theorem hasSum_monogenicCosh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) ((fueterSceConst m / (2 * k) !) • ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicCosh m p)) := by
  rw [monogenicCosh]
  have h := hasSum_smoothCKLaplacian_iterate_sliceExtension m summable_coshCoeff hasSum_coshCoeff
    (shift_coshCoeff m) p
  rw [← hasSum_even_iff fun k hk => by simp [coshCoeff, hk]] at h
  convert h using 2 with k
  simp [coshCoeff, div_eq_mul_inv]

/-- [DDG23b, Theorem 3.8, p. 11, with the factor `(−1)^{(n−1)/2}` of (3.9)]:
`SIN(x) = γₙ (−1)^{(n−1)/2} ∑ₖ (−1)ᵏ P_{2k+1}(x)/(2k + 1)!`. -/
theorem hasSum_monogenicSin (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) ((fueterSceConst m * (-1) ^ m * ((-1) ^ k / (2 * k + 1) !)) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k + 1)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicSin m p)) := by
  rw [monogenicSin]
  have h := hasSum_smoothCKLaplacian_iterate_sliceExtension m summable_sinCoeff hasSum_sinCoeff
    (shift_sinCoeff m) p
  rw [← hasSum_odd_iff fun k hk => by simp [sinCoeff, hk]] at h
  convert h using 2 with k
  have hk : ¬ Even (2 * k + 1) := by simp
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [sinCoeff, hk, h2, div_eq_mul_inv]

/-- [DDG23b, Theorem 3.8, p. 11, with the factor `(−1)^{(n−1)/2}` of (3.9)]:
`COS(x) = γₙ (−1)^{(n−1)/2} ∑ₖ (−1)ᵏ P_{2k}(x)/(2k)!`. -/
theorem hasSum_monogenicCos (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) ((fueterSceConst m * (-1) ^ m * ((-1) ^ k / (2 * k) !)) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicCos m p)) := by
  rw [monogenicCos]
  have h := hasSum_smoothCKLaplacian_iterate_sliceExtension m summable_cosCoeff hasSum_cosCoeff
    (shift_cosCoeff m) p
  rw [← hasSum_even_iff fun k hk => by simp [cosCoeff, hk]] at h
  convert h using 2 with k
  simp [cosCoeff, div_eq_mul_inv]

/-! ### Proposition 3.9: hypercomplex derivatives -/

private theorem succ_mul_inv_factorial_succ (k : ℕ) :
    ((k : ℝ) + 1) * (((k + 1) ! : ℕ) : ℝ)⁻¹ = (k ! : ℝ)⁻¹ := by
  rw [Nat.factorial_succ]
  push_cast
  field_simp

private theorem succ_mul_expCoeff (k : ℕ) : ((k : ℝ) + 1) * expCoeff (k + 1) = 1 * expCoeff k := by
  rw [expCoeff, expCoeff, succ_mul_inv_factorial_succ, one_mul]

private theorem succ_mul_sinhCoeff (k : ℕ) : ((k : ℝ) + 1) * sinhCoeff (k + 1) = 1 * coshCoeff k := by
  simp only [sinhCoeff, coshCoeff, Nat.even_add_one, one_mul]
  split_ifs
  · exact succ_mul_inv_factorial_succ k
  · simp

private theorem succ_mul_coshCoeff (k : ℕ) : ((k : ℝ) + 1) * coshCoeff (k + 1) = 1 * sinhCoeff k := by
  simp only [sinhCoeff, coshCoeff, Nat.even_add_one, one_mul]
  split_ifs
  · simp
  · exact succ_mul_inv_factorial_succ k

private theorem succ_mul_sinCoeff (k : ℕ) : ((k : ℝ) + 1) * sinCoeff (k + 1) = 1 * cosCoeff k := by
  by_cases h : Even k
  · have h2 : (k + 1) / 2 = k / 2 := by obtain ⟨j, rfl⟩ := h; omega
    simp only [sinCoeff, cosCoeff, Nat.even_add_one, h, not_true_eq_false, ite_false, ite_true,
      one_mul, h2]
    rw [mul_left_comm, succ_mul_inv_factorial_succ]
  · simp [sinCoeff, cosCoeff, Nat.even_add_one, h]

private theorem succ_mul_cosCoeff (k : ℕ) : ((k : ℝ) + 1) * cosCoeff (k + 1) = -1 * sinCoeff k := by
  by_cases h : Even k
  · simp [sinCoeff, cosCoeff, Nat.even_add_one, h]
  · have h2 : (k + 1) / 2 = k / 2 + 1 := by
      obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.1 h; omega
    simp only [sinCoeff, cosCoeff, Nat.even_add_one, h, not_false_eq_true, ite_false, ite_true, h2]
    rw [pow_succ, mul_left_comm, succ_mul_inv_factorial_succ]
    ring

/-- [DDG23b, Proposition 3.9, p. 11]: `∂̄ EXP = 2 EXP`. -/
theorem smoothCKConjugateDirac_monogenicExp (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKConjugateDirac (monogenicExp m) p = (2 : ℝ) • monogenicExp m p := by
  rw [monogenicExp]
  simpa using smoothCKConjugateDirac_smoothCKLaplacian_iterate_sliceExtension m summable_expCoeff
    summable_expCoeff hasSum_expCoeff hasSum_expCoeff (shift_expCoeff m) (shift_expCoeff m)
    succ_mul_expCoeff p

/-- [DDG23b, Proposition 3.9, p. 11]: `∂̄ SINH = 2 COSH`. -/
theorem smoothCKConjugateDirac_monogenicSinh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKConjugateDirac (monogenicSinh m) p = (2 : ℝ) • monogenicCosh m p := by
  rw [monogenicSinh, monogenicCosh]
  simpa using smoothCKConjugateDirac_smoothCKLaplacian_iterate_sliceExtension m summable_sinhCoeff
    summable_coshCoeff hasSum_sinhCoeff hasSum_coshCoeff (shift_sinhCoeff m) (shift_coshCoeff m)
    succ_mul_sinhCoeff p

/-- [DDG23b, Proposition 3.9, p. 11]: `∂̄ COSH = 2 SINH`. -/
theorem smoothCKConjugateDirac_monogenicCosh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKConjugateDirac (monogenicCosh m) p = (2 : ℝ) • monogenicSinh m p := by
  rw [monogenicCosh, monogenicSinh]
  simpa using smoothCKConjugateDirac_smoothCKLaplacian_iterate_sliceExtension m summable_coshCoeff
    summable_sinhCoeff hasSum_coshCoeff hasSum_sinhCoeff (shift_coshCoeff m) (shift_sinhCoeff m)
    succ_mul_coshCoeff p

/-- [DDG23b, Proposition 3.9, p. 11]: `∂̄ SIN = 2 COS`. -/
theorem smoothCKConjugateDirac_monogenicSin (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKConjugateDirac (monogenicSin m) p = (2 : ℝ) • monogenicCos m p := by
  rw [monogenicSin, monogenicCos]
  simpa using smoothCKConjugateDirac_smoothCKLaplacian_iterate_sliceExtension m summable_sinCoeff
    summable_cosCoeff hasSum_sinCoeff hasSum_cosCoeff (shift_sinCoeff m) (shift_cosCoeff m)
    succ_mul_sinCoeff p

/-- [DDG23b, Proposition 3.9, p. 11]: `∂̄ COS = −2 SIN`. -/
theorem smoothCKConjugateDirac_monogenicCos (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKConjugateDirac (monogenicCos m) p = (-2 : ℝ) • monogenicSin m p := by
  rw [monogenicCos, monogenicSin]
  have h := smoothCKConjugateDirac_smoothCKLaplacian_iterate_sliceExtension m summable_cosCoeff
    summable_sinCoeff hasSum_cosCoeff hasSum_sinCoeff (shift_cosCoeff m) (shift_sinCoeff m)
    succ_mul_cosCoeff p
  rw [show (2 : ℝ) * -1 = -2 by norm_num] at h
  exact h

/-! ### Proposition 3.11: estimates -/

private theorem tsum_abs_mul_pow {a b : ℕ → ℝ} {f : ℝ → ℝ} (hab : ∀ k, |a k| = b k)
    (hb : ∀ t, HasSum (fun k => b k * t ^ k) (f t)) (r : ℝ) :
    ∑' k, |a k| * r ^ k = f r := by
  simp only [hab]
  exact (hb r).tsum_eq

private theorem abs_neg_one_pow (m : ℕ) : |((-1 : ℝ) ^ m)| = 1 := by simp

/-- [DDG23b, Proposition 3.11, p. 11]: `|EXP(x)| ≤ |γₙ| e^{|x|}`. -/
theorem cliffordAbs_monogenicExp_le (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    cliffordAbs (monogenicExp m p) ≤ |fueterSceConst m| * Real.exp (ckNorm p) := by
  rw [← tsum_abs_mul_pow (f := Real.exp) abs_expCoeff hasSum_expCoeff_real]
  exact cliffordAbs_smoothCKLaplacian_iterate_sliceExtension_le m abs_one summable_expCoeff
    hasSum_expCoeff (shift_expCoeff m) p

/-- [DDG23b, Proposition 3.11, p. 12]: `|SINH(x)| ≤ |γₙ| sinh(|x|)`. -/
theorem cliffordAbs_monogenicSinh_le (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    cliffordAbs (monogenicSinh m p) ≤ |fueterSceConst m| * Real.sinh (ckNorm p) := by
  rw [← tsum_abs_mul_pow abs_sinhCoeff hasSum_sinhCoeff_real]
  exact cliffordAbs_smoothCKLaplacian_iterate_sliceExtension_le m abs_one summable_sinhCoeff
    hasSum_sinhCoeff (shift_sinhCoeff m) p

/-- [DDG23b, Proposition 3.11, p. 12]: `|COSH(x)| ≤ |γₙ| cosh(|x|)`. -/
theorem cliffordAbs_monogenicCosh_le (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    cliffordAbs (monogenicCosh m p) ≤ |fueterSceConst m| * Real.cosh (ckNorm p) := by
  rw [← tsum_abs_mul_pow abs_coshCoeff hasSum_coshCoeff_real]
  exact cliffordAbs_smoothCKLaplacian_iterate_sliceExtension_le m abs_one summable_coshCoeff
    hasSum_coshCoeff (shift_coshCoeff m) p

/-- [DDG23b, Proposition 3.11, p. 12]: `|SIN(x)| ≤ |γₙ| sinh(|x|)`. -/
theorem cliffordAbs_monogenicSin_le (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    cliffordAbs (monogenicSin m p) ≤ |fueterSceConst m| * Real.sinh (ckNorm p) := by
  rw [← tsum_abs_mul_pow abs_sinCoeff hasSum_sinhCoeff_real]
  exact cliffordAbs_smoothCKLaplacian_iterate_sliceExtension_le m (abs_neg_one_pow m)
    summable_sinCoeff hasSum_sinCoeff (shift_sinCoeff m) p

/-- [DDG23b, Proposition 3.11, p. 12]: `|COS(x)| ≤ |γₙ| cosh(|x|)`. -/
theorem cliffordAbs_monogenicCos_le (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    cliffordAbs (monogenicCos m p) ≤ |fueterSceConst m| * Real.cosh (ckNorm p) := by
  rw [← tsum_abs_mul_pow abs_cosCoeff hasSum_coshCoeff_real]
  exact cliffordAbs_smoothCKLaplacian_iterate_sliceExtension_le m (abs_neg_one_pow m)
    summable_cosCoeff hasSum_cosCoeff (shift_cosCoeff m) p

/-! ### Proposition 3.12 and Remark 3.10 -/

private theorem hasSum_monogenic_of_eq {F : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    {a : ℕ → ℝ} (hs : ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k)
    (hF : F = generalizedCKSeries 0 (fun k => (a k) • 1)) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) (a k • ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) k) p)) (euclideanCliffordCoordinateEquiv (2 * m + 1) (F p)) := by
  rw [hF]
  simpa [mul_smul_comm] using hasSum_generalizedCKSeries_zero (Nat.succ_ne_zero (2 * m))
    (c := fun k => a k • 1) (p := p) (summable_coeff_smul_one hs _ (ckNorm_nonneg p))

private theorem hasSum_monogenic_neg {F : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    {a : ℕ → ℝ} (hs : ∀ r, 0 ≤ r → Summable fun k => |a k| * r ^ k)
    (hF : F = generalizedCKSeries 0 (fun k => (a k) • 1)) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) (((-1) ^ k * a k) • ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) k) p)) (euclideanCliffordCoordinateEquiv (2 * m + 1) (F (-p))) := by
  convert hasSum_monogenic_of_eq hs hF (-p) using 2 with k
  rw [ckRealize_ckAppellPolynomial_neg (Nat.succ_ne_zero _), smul_smul, mul_comm (a k)]

/-- [DDG23b, Proposition 3.12, p. 12]: `COSH(x) = (EXP(x) + EXP(−x))/2`. -/
theorem monogenicCosh_eq (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicCosh m p = (1 / 2 : ℝ) • (monogenicExp m p + monogenicExp m (-p)) := by
  have hs := summable_const_mul (fueterSceConst m * 1) summable_expCoeff
  have h1 := hasSum_monogenic_of_eq hs (monogenicExp_eq_generalizedCKSeries m) p
  have h2 := hasSum_monogenic_neg hs (monogenicExp_eq_generalizedCKSeries m) p
  have h3 := hasSum_monogenic_of_eq (summable_const_mul (fueterSceConst m * 1) summable_coshCoeff)
    (monogenicCosh_eq_generalizedCKSeries m) p
  apply (euclideanCliffordCoordinateEquiv (2 * m + 1)).injective
  rw [map_smul, map_add]
  refine h3.unique ?_
  convert (h1.add h2).const_smul (1 / 2 : ℝ) using 2 with k
  rw [← map_add, ← map_smul, ← add_smul, smul_smul]
  congr 2
  unfold coshCoeff expCoeff
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_left hk, hk.neg_one_pow]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 hk), hk.neg_one_pow]; ring

/-- [DDG23b, Proposition 3.12, p. 12]: `SINH(x) = (EXP(x) − EXP(−x))/2`. -/
theorem monogenicSinh_eq (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicSinh m p = (1 / 2 : ℝ) • (monogenicExp m p - monogenicExp m (-p)) := by
  have hs := summable_const_mul (fueterSceConst m * 1) summable_expCoeff
  have h1 := hasSum_monogenic_of_eq hs (monogenicExp_eq_generalizedCKSeries m) p
  have h2 := hasSum_monogenic_neg hs (monogenicExp_eq_generalizedCKSeries m) p
  have h3 := hasSum_monogenic_of_eq (summable_const_mul (fueterSceConst m * 1) summable_sinhCoeff)
    (monogenicSinh_eq_generalizedCKSeries m) p
  apply (euclideanCliffordCoordinateEquiv (2 * m + 1)).injective
  rw [map_smul, map_sub]
  refine h3.unique ?_
  convert (h1.sub h2).const_smul (1 / 2 : ℝ) using 2 with k
  rw [← map_sub, ← map_smul, ← sub_smul, smul_smul]
  congr 2
  unfold sinhCoeff expCoeff
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_left hk, hk.neg_one_pow]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 hk), hk.neg_one_pow]; ring

/-- [DDG23b, Remark 3.10, p. 11]: by the Appell property, `∂̄ EXP(x) = 2γₙ ∑ₖ k P_{k−1}(x)/k!`,
which is `2 EXP(x)`. -/
theorem hasSum_smoothCKConjugateDirac_monogenicExp (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) ((2 * fueterSceConst m * k / k !) • ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (k - 1)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (smoothCKConjugateDirac (monogenicExp m) p)) := by
  rw [smoothCKConjugateDirac_monogenicExp, map_smul, ← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_div, zero_smul, map_zero,
    sub_zero, Nat.add_sub_cancel]
  convert (hasSum_monogenicExp m p).const_smul (2 : ℝ) using 2 with k
  rw [← map_smul, smul_smul, Nat.factorial_succ]
  congr 2
  push_cast
  field_simp

/-- [DDG23b, Theorem 3.8, p. 10], **as printed**: the series for `SINH` from `k = 1`,
`γₙ ∑_{k ≥ 1} P_{2k+1}(x)/(2k + 1)!`, is not `SINH(x)` (it misses `γₙ P₁(x)`; the table on
p. 12 and the proof on p. 11 sum from `k = 0`). -/
theorem hasSum_monogenicSinh_printed (m : ℕ) :
    ¬ ∀ p : ℝ × EuclideanPoint (2 * m + 1), HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
      ((fueterSceConst m / (2 * (k + 1) + 1) !) • ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * (k + 1) + 1)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicSinh m p)) := by
  intro h
  set p : ℝ × EuclideanPoint (2 * m + 1) := (1, 0)
  have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_monogenicSinh m p)
  have h2 := (h p).unique h1
  simp only [range_one, sum_singleton, mul_zero, zero_add, Nat.factorial_one, Nat.cast_one,
    div_one, p, ckRealize_ckAppellPolynomial_axis, one_pow, one_smul, map_smul] at h2
  rcases smul_eq_zero.1 (sub_eq_self.1 h2.symm) with h3 | h3
  · exact fueterSceConst_ne_zero m h3
  · exact one_ne_zero ((euclideanCliffordCoordinateEquiv (2 * m + 1)).map_eq_zero_iff.1 h3)

theorem monogenic_axis {F : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    {c : ℝ} {f : ℝ → ℝ}
    (hF : ∀ p, F p = c • generalizedCKAnalytic (fun t => f t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p) (t : ℝ) :
    F (t, 0) = (c * f t) • 1 := by
  apply (euclideanCliffordCoordinateEquiv (2 * m + 1)).injective
  rw [hF, map_smul, generalizedCKAnalytic_axis, smul_smul, map_smul]

/-- [DDG23b, Theorem 3.8, p. 11], **as printed**: without the factor `(−1)^{(n−1)/2}` of (3.9),
`γₙ ∑ₖ (−1)ᵏ P_{2k}(x)/(2k)!` is not `COS(x)`: for `n = 3` it is `−COS(x)`. -/
theorem hasSum_monogenicCos_printed :
    ¬ ∀ (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)), HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
      ((fueterSceConst m * ((-1) ^ k / (2 * k) !)) • ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicCos m p)) := by
  intro h
  have h1 := (hasSum_monogenicCos 1 0).neg
  have h2 := (h 1 0).unique (by convert h1 using 2 with k; rw [← map_neg, ← neg_smul]; ring_nf)
  have h3 : euclideanCliffordCoordinateEquiv 3 (monogenicCos 1 0) = 0 := by
    have h4 : (2 : ℝ) • euclideanCliffordCoordinateEquiv 3 (monogenicCos 1 0) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h2]
      exact add_neg_cancel _
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  rw [show (0 : ℝ × EuclideanPoint 3) = ((0 : ℝ), (0 : EuclideanPoint 3)) from rfl,
    monogenic_axis (monogenicCos_eq_generalizedCKAnalytic 1)] at h3
  simp [fueterSceConst_ne_zero] at h3

/-- [DDG23b, Theorem 3.8, p. 11], **as printed**: without the factor `(−1)^{(n−1)/2}` of (3.9),
`γₙ ∑ₖ (−1)ᵏ P_{2k+1}(x)/(2k + 1)!` is not `SIN(x)`: for `n = 3` it is `−SIN(x)`. -/
theorem hasSum_monogenicSin_printed :
    ¬ ∀ (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)), HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
      ((fueterSceConst m * ((-1) ^ k / (2 * k + 1) !)) • ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k + 1)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicSin m p)) := by
  intro h
  set p : ℝ × EuclideanPoint 3 := (Real.pi / 2, 0)
  have h1 := (hasSum_monogenicSin 1 p).neg
  have h2 := (h 1 p).unique (by convert h1 using 2 with k; rw [← map_neg, ← neg_smul]; ring_nf)
  have h3 : euclideanCliffordCoordinateEquiv 3 (monogenicSin 1 p) = 0 := by
    have h4 : (2 : ℝ) • euclideanCliffordCoordinateEquiv 3 (monogenicSin 1 p) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h2]
      exact add_neg_cancel _
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  rw [monogenic_axis (monogenicSin_eq_generalizedCKAnalytic 1)] at h3
  simp [fueterSceConst_ne_zero] at h3

end CliffordAnalysis
