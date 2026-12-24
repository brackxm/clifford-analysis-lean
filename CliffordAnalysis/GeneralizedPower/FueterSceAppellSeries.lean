/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.AppellEstimate
public import CliffordAnalysis.GeneralizedPower.SliceFueterSceGeneralizedCK
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import CliffordAnalysis.CKSmooth.Taylor

/-!
# The Fueter–Sce map on slice power series and the Clifford–Appell series

[DDG23b, §3 and Theorem 4.3, pp. 7–17]. On the Euclidean ball `|x| < R` of `ℝ^{n+1}`:

* `smoothCKMonogenicOnNhd_generalizedCKSeries_ckNorm`, `hasSum_generalizedCKSeries_zero` — the
  Clifford–Appell series `∑ₖ P_k(x) cₖ` (`generalizedCKSeries 0 c`) converges absolutely and is
  monogenic on `|x| < R` whenever `∑ₖ |cₖ| rᵏ` converges for `r < R`: by (3.10),
  `|P_k(x) cₖ| ≤ |x|ᵏ |cₖ|`. The library's `smoothCKMonogenicOnNhd_generalizedCKSeries` has it on
  `|x₀| + |x| < R`.
* `isSliceMonogenicOn_sliceSeries` — the slice power series `∑ₖ xᵏ cₖ` (`sliceSeries 0 c`) is slice
  monogenic on the ball: componentwise it is `∑_A S_C[F_A] e_A` with
  `F_A(z) = ∑ₖ (c_k)_A zᵏ` intrinsic holomorphic on the disc (`eq_sum_sliceExtension_sliceSeries`).
* `smoothCKLaplacian_iterate_sliceSeries` — **the Fueter–Sce map on a slice power series**, odd
  `n = 2m + 1`: `Δᵐ ∑ₖ xᵏ cₖ = γₙ ∑ₖ (2m + k)!/k! P_k(x) c_{2m+k}` on the ball, the series of
  Theorem 3.1 applied termwise (the proofs of Theorems 3.8 and 4.3). Near the axis this is the
  generalized CK form of the Fueter–Sce map (`eqOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn_generalizedCK`),
  and both sides are monogenic on the connected ball (`eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq`).

See the reference key in `references.md`.
-/

@[expose] public section

open Finset Filter Topology Complex ComplexConjugate

open scoped Nat

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The Clifford–Appell series on the Euclidean ball -/

private theorem continuous_ckNorm : Continuous (ckNorm (n := n)) :=
  Real.continuous_sqrt.comp continuous_ckNormSq

theorem generalizedCKTerm_zero (c : EuclideanCliffordAlgebra n) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    generalizedCKTerm 0 c k p = ckRealize n (ckAppellPolynomial n k) p * c := by
  rw [generalizedCKTerm, sub_zero]

/-- `|P_k(x) c|` in coordinates, from (3.10). -/
theorem norm_generalizedCKTerm_zero_le (hn : n ≠ 0) (c : EuclideanCliffordAlgebra n) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (generalizedCKTerm 0 c k p)‖ ≤ 2 ^ n * ‖𝔈 c‖ * ckNorm p ^ k := by
  rw [generalizedCKTerm_zero]
  calc ‖𝔈 (ckRealize n (ckAppellPolynomial n k) p * c)‖
      ≤ cliffordAbs (ckRealize n (ckAppellPolynomial n k) p * c) := norm_coord_le_cliffordAbs _
    _ ≤ ckNorm p ^ k * cliffordAbs c := cliffordAbs_ckAppellPolynomial_mul_le hn k p c
    _ ≤ ckNorm p ^ k * (2 ^ n * ‖𝔈 c‖) :=
        mul_le_mul_of_nonneg_left (cliffordAbs_le_norm_coord c) (pow_nonneg (ckNorm_nonneg p) k)
    _ = 2 ^ n * ‖𝔈 c‖ * ckNorm p ^ k := by ring

/-- The terms `P_k(x) cₖ` are summable where `∑ₖ |cₖ| |x|ᵏ` converges. -/
theorem summable_generalizedCKTerm_zero (hn : n ≠ 0) {c : ℕ → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hs : Summable fun k => ‖𝔈 (c k)‖ * ckNorm p ^ k) :
    Summable fun k => 𝔈 (generalizedCKTerm 0 (c k) k p) :=
  Summable.of_norm_bounded (hs.mul_left (2 ^ n)) fun k =>
    (norm_generalizedCKTerm_zero_le hn (c k) k p).trans (le_of_eq (by ring))

/-- **`∑ₖ P_k(x) cₖ` converges** where `∑ₖ |cₖ| |x|ᵏ` does, to the generalized CK extension of
`∑ₖ x₀ᵏ cₖ`. -/
theorem hasSum_generalizedCKSeries_zero (hn : n ≠ 0) {c : ℕ → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hs : Summable fun k => ‖𝔈 (c k)‖ * ckNorm p ^ k) :
    HasSum (fun k => 𝔈 (ckRealize n (ckAppellPolynomial n k) p * c k))
      (𝔈 (generalizedCKSeries 0 c p)) := by
  have h := (summable_generalizedCKTerm_zero hn hs).hasSum
  rw [generalizedCKSeries, LinearEquiv.apply_symm_apply]
  simpa only [generalizedCKTerm_zero] using h

/-- **The Clifford–Appell series is monogenic on the Euclidean ball** `|x| < R`, `n ≥ 1`, when
`∑ₖ |cₖ| rᵏ` converges for every `r < R`. -/
theorem smoothCKMonogenicOnNhd_generalizedCKSeries_ckNorm (hn : n ≠ 0) {R : ℝ}
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) :
    SmoothCKMonogenicOnNhd (generalizedCKSeries 0 c) {p | ckNorm p < R} := by
  set S : ℝ → Set (ℝ × EuclideanPoint n) := fun r => {p | ckNorm p < r}
  have hSo : ∀ r, IsOpen (S r) := fun r => isOpen_lt continuous_ckNorm continuous_const
  have hΩ : {p : ℝ × EuclideanPoint n | ckNorm p < R} =
      ⋃ r ∈ {r : ℝ | 0 ≤ r ∧ r < R}, S r := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, S]
    constructor
    · intro h
      exact ⟨(ckNorm p + R) / 2, ⟨by linarith [ckNorm_nonneg p], by linarith⟩, by linarith⟩
    · rintro ⟨r, ⟨-, hr⟩, hp⟩
      linarith
  refine (smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum (Nat.one_le_iff_ne_zero.mpr hn)
    (hSo R) (fun k p _ => smoothCKMonogenicAt_generalizedCKTerm hn 0 (c k) k p) ?_).1
  change TendstoLocallyUniformlyOn _ _ _ {p | ckNorm p < R}
  rw [hΩ]
  refine tendstoLocallyUniformlyOn_biUnion (fun r _ => hSo r) fun r hr => ?_
  have hT := tendstoUniformlyOn_tsum_nat ((hc r hr.1 hr.2).mul_left (2 ^ n))
    (f := fun k p => 𝔈 (generalizedCKTerm 0 (c k) k p)) (s := S r) fun k p hp => by
      refine (norm_generalizedCKTerm_zero_le hn (c k) k p).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (ckNorm_nonneg p) (le_of_lt hp) k) (norm_nonneg _)) (by positivity)
  refine hT.tendstoLocallyUniformlyOn.congr_right ?_ |>.congr ?_
  · intro p _
    simp [ckCoordinates, generalizedCKSeries]
  · intro N p _
    simp [ckCoordinates, map_sum]

/-! ## Slice power series -/

theorem sliceSeries_zero (c : ℕ → EuclideanCliffordAlgebra n) (q : EuclideanCliffordAlgebra n) :
    sliceSeries 0 c q = (𝔈).symm (∑' k, 𝔈 (q ^ k * c k)) := by
  simp [sliceSeries]

private theorem ckParavector_axis (t : ℝ) :
    ckParavector ((t, 0) : ℝ × EuclideanPoint n) = algebraMap ℝ _ t := by
  simp [ckParavector]

/-- On the axis the slice series `∑ₖ xᵏ cₖ` is `∑ₖ x₀ᵏ cₖ`. -/
theorem sliceSeries_ckParavector_axis (c : ℕ → EuclideanCliffordAlgebra n) (t : ℝ) :
    𝔈 (sliceSeries 0 c (ckParavector ((t, 0) : ℝ × EuclideanPoint n))) =
      ∑' k, t ^ k • 𝔈 (c k) := by
  rw [sliceSeries_zero, LinearEquiv.apply_symm_apply, ckParavector_axis]
  refine tsum_congr fun k => ?_
  rw [← map_pow, ← Algebra.smul_def, map_smul]

/-- The `A`-th component of `∑ₖ zᵏ cₖ`, a complex power series with real coefficients. -/
private def sliceSeriesComponent (c : ℕ → EuclideanCliffordAlgebra n) (A : Finset (Fin n)) (z : ℂ) :
    ℂ :=
  ∑' k, ((𝔈 (c k) A : ℝ) : ℂ) * z ^ k

private theorem norm_sliceSeriesComponent_term_le (c : ℕ → EuclideanCliffordAlgebra n)
    (A : Finset (Fin n)) (k : ℕ) (z : ℂ) :
    ‖((𝔈 (c k) A : ℝ) : ℂ) * z ^ k‖ ≤ ‖𝔈 (c k)‖ * ‖z‖ ^ k := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (𝔈 (c k)) A

private theorem differentiableOn_sliceSeriesComponent {R : ℝ} {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) (A : Finset (Fin n)) :
    DifferentiableOn ℂ (sliceSeriesComponent c A) (Metric.ball 0 R) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  set r := (‖z‖ + R) / 2
  have hr0 : 0 ≤ r := by have := norm_nonneg z; simp only [r]; linarith
  have hrR : r < R := by simp only [r]; linarith
  have hD : DifferentiableOn ℂ (sliceSeriesComponent c A) (Metric.ball 0 r) :=
    differentiableOn_tsum_of_summable_norm (hc r hr0 hrR)
      (fun k => ((differentiable_pow k).const_mul _).differentiableOn) Metric.isOpen_ball
      fun k w hw => by
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact (norm_sliceSeriesComponent_term_le c A k w).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le k) (norm_nonneg _))
  have hzr : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; simp only [r]; linarith
  exact (hD.differentiableAt (Metric.isOpen_ball.mem_nhds hzr)).differentiableWithinAt

private theorem sliceSeriesComponent_conj (c : ℕ → EuclideanCliffordAlgebra n) (A : Finset (Fin n))
    (z : ℂ) : sliceSeriesComponent c A (conj z) = conj (sliceSeriesComponent c A z) := by
  rw [sliceSeriesComponent, sliceSeriesComponent]
  rw [show conj (∑' k, ((𝔈 (c k) A : ℝ) : ℂ) * z ^ k) =
      Complex.conjCLE (∑' k, ((𝔈 (c k) A : ℝ) : ℂ) * z ^ k) from rfl, ContinuousLinearEquiv.map_tsum]
  refine tsum_congr fun k => ?_
  simp [map_mul, map_pow]

private theorem norm_ofReal_add_mul_I_eq_ckNorm (p : ℝ × EuclideanPoint n) :
    ‖(p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I‖ = ckNorm p := by
  rw [norm_add_mul_I, sq_euclideanNorm]
  rfl

/-- The slice domain over the disc `|z| < R` is the Euclidean ball `|x| < R`. -/
theorem mem_axialSliceDomain_ball {R : ℝ} {p : ℝ × EuclideanPoint n} :
    p ∈ axialSliceDomain (Metric.ball (0 : ℂ) R) ↔ ckNorm p < R := by
  rw [axialSliceDomain, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
    norm_ofReal_add_mul_I_eq_ckNorm]

/-- The disc `|z| < R` is symmetric under conjugation. -/
theorem ball_symm {R : ℝ} : ∀ z ∈ Metric.ball (0 : ℂ) R, conj z ∈ Metric.ball (0 : ℂ) R :=
  fun z hz => by rwa [Metric.mem_ball, dist_zero_right, Complex.norm_conj, ← dist_zero_right]

/-- On the ball, `∑ₖ xᵏ cₖ = ∑_A S_C[F_A] e_A` with `F_A(z) = ∑ₖ (cₖ)_A zᵏ`. -/
private theorem hasSum_sliceSeries_sum_sliceExtension {R : ℝ} {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) (ω₀ : unitSphere n)
    {p : ℝ × EuclideanPoint n} (hp : ckNorm p < R) :
    HasSum (fun k => 𝔈 (ckParavector p ^ k * c k))
      (𝔈 (∑ A, sliceExtension (sliceSeriesComponent c A) p * euclideanCliffordBasis n A)) := by
  obtain ⟨ω, hω⟩ := exists_slicePoint_eq_of_unitSphere ω₀ p
  set z : ℂ := (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I
  have hz : ‖z‖ = ckNorm p := norm_ofReal_add_mul_I_eq_ckNorm p
  have hzD : z ∈ Metric.ball (0 : ℂ) R := by rwa [Metric.mem_ball, dist_zero_right, hz]
  have hx : sliceHom ω z = ckParavector p := by
    rw [← paravector_slicePoint, hω]
    rfl
  have hsum : ∀ A, HasSum (fun k => ((𝔈 (c k) A : ℝ) : ℂ) * z ^ k) (sliceSeriesComponent c A z) :=
    fun A => (Summable.of_norm_bounded (hc ‖z‖ (norm_nonneg z) (by rw [hz]; exact hp))
      fun k => norm_sliceSeriesComponent_term_le c A k z).hasSum
  have hA : ∀ A ∈ (univ : Finset (Finset (Fin n))), HasSum
      (fun k => 𝔈 (ckParavector p ^ k * ((𝔈 (c k) A) • euclideanCliffordBasis n A)))
      (𝔈 (sliceExtension (sliceSeriesComponent c A) p * euclideanCliffordBasis n A)) := by
    intro A _
    have h := (hsum A).mapL ((cliffordCoordMulRight (euclideanCliffordBasis n A)).comp
      (sliceHomCLM ω))
    have hS : sliceExtension (sliceSeriesComponent c A) p =
        sliceHom ω (sliceSeriesComponent c A z) := by
      rw [← hω]
      exact sliceExtension_slicePoint (fun z _ => sliceSeriesComponent_conj c A z) ω hzD
    rw [hS]
    convert h using 1
    · funext k
      rw [ContinuousLinearMap.comp_apply, sliceHomCLM_apply, cliffordCoordMulRight_apply]
      congr 1
      rw [map_mul (sliceHom ω), map_pow (sliceHom ω), hx,
        show sliceHom ω ((𝔈 (c k) A : ℝ) : ℂ) = algebraMap ℝ _ (𝔈 (c k) A) from
          (sliceHom ω).commutes _, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm]
    · rw [ContinuousLinearMap.comp_apply, sliceHomCLM_apply, cliffordCoordMulRight_apply]
  convert hasSum_sum hA using 1
  · funext k
    rw [← map_sum, ← mul_sum, ← euclideanCliffordCoordinateEquiv_symm_apply_eq_sum,
      LinearEquiv.symm_apply_apply]
  · rw [map_sum]

/-- **On the ball the slice series is `∑_A S_C[F_A] e_A`**, `F_A(z) = ∑ₖ (cₖ)_A zᵏ`. -/
private theorem sliceSeries_eq_sum_sliceExtension {R : ℝ} {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) (ω₀ : unitSphere n)
    {p : ℝ × EuclideanPoint n} (hp : ckNorm p < R) :
    sliceSeries 0 c (ckParavector p) =
      ∑ A, sliceExtension (sliceSeriesComponent c A) p * euclideanCliffordBasis n A := by
  rw [sliceSeries_zero, (hasSum_sliceSeries_sum_sliceExtension hc ω₀ hp).tsum_eq,
    LinearEquiv.symm_apply_apply]

private theorem isSliceMonogenicOn_finset_sum {Ω : Set (ℝ × EuclideanPoint n)} {ι : Type*}
    (s : Finset ι) {g : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ i ∈ s, IsSliceMonogenicOn (g i) Ω) : IsSliceMonogenicOn (fun p => ∑ i ∈ s, g i p) Ω := by
  classical
  intro ω z hz
  have hfun : sliceCoord (fun p => ∑ i ∈ s, g i p) ω = ∑ i ∈ s, sliceCoord (g i) ω := by
    funext w
    simp [sliceCoord, map_sum]
  rw [hfun]
  clear hfun
  induction s using Finset.induction_on with
  | empty => exact ⟨differentiableAt_const _, by simp⟩
  | insert i s hi ih =>
      rw [sum_insert hi]
      exact (hg i (mem_insert_self i s) ω z hz).add
        (ih fun j hj => hg j (mem_insert_of_mem hj))

/-- **The slice power series `∑ₖ xᵏ cₖ` is slice monogenic** on the ball `|x| < R` where
`∑ₖ |cₖ| rᵏ` converges for `r < R` [DDG23b, Theorem 2.6, p. 5, and (4.1), p. 14]. -/
theorem isSliceMonogenicOn_sliceSeries {R : ℝ} {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) :
    IsSliceMonogenicOn (fun p => sliceSeries 0 c (ckParavector p))
      (axialSliceDomain (Metric.ball (0 : ℂ) R)) := by
  intro ω z hz
  have hO : IsOpen (axialSliceDomain (n := n) (Metric.ball (0 : ℂ) R)) :=
    isOpen_axialSliceDomain Metric.isOpen_ball ball_symm
  have hG := isSliceMonogenicOn_finset_sum (Ω := axialSliceDomain (Metric.ball (0 : ℂ) R)) univ
    (g := fun A p => sliceExtension (sliceSeriesComponent c A) p * euclideanCliffordBasis n A)
    fun A _ => isSliceMonogenicOn_sliceExtension_mul Metric.isOpen_ball ball_symm
      (fun z _ => sliceSeriesComponent_conj c A z) (differentiableOn_sliceSeriesComponent hc A) _
  refine (hG ω z hz).congr_of_eventuallyEq ?_
  have hcont : Continuous (slicePoint (n := n) ω) := by
    unfold slicePoint
    fun_prop
  filter_upwards [(hO.preimage hcont).mem_nhds hz] with w hw
  simp only [sliceCoord]
  rw [sliceSeries_eq_sum_sliceExtension hc ω (mem_axialSliceDomain_ball.1 hw)]

/-! ## The generalized CK extension of a power series -/

/-- `∑ₖ P_k(x) (a cₖ) = a ∑ₖ P_k(x) cₖ`. -/
theorem generalizedCKSeries_smul (t₀ a : ℝ) (c : ℕ → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) :
    generalizedCKSeries t₀ (fun k => a • c k) p = a • generalizedCKSeries t₀ c p := by
  simp only [generalizedCKSeries, generalizedCKTerm, mul_smul_comm, map_smul]
  rw [tsum_const_smul'', map_smul]

/-- **`GCK[f₀] = ∑ₖ P_k(x) cₖ`** where `f₀(t) = ∑ₖ tᵏ cₖ` on `|t| < R`, at `|x₀| + |x| < R`. -/
theorem generalizedCKAnalytic_eq_generalizedCKSeries (hn : n ≠ 0) {R : ℝ}
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k)
    {g : ℝ → EuclideanCliffordCoordinates n} (hg : ∀ t, |t| < R → g t = ∑' k, t ^ k • 𝔈 (c k))
    {p : ℝ × EuclideanPoint n} (hp : |p.1| + euclideanNorm p.2 < R) :
    generalizedCKAnalytic g p = generalizedCKSeries 0 c p := by
  apply (𝔈).injective
  rw [generalizedCKSeries_eq_tsum_iteratedDeriv hn 0 hc (by rwa [sub_zero]), generalizedCKAnalytic,
    LinearEquiv.apply_symm_apply]
  have hU : IsOpen {t : ℝ | |t| < R} := isOpen_lt continuous_abs continuous_const
  have hev : g =ᶠ[𝓝 p.1] fun t => ∑' k, (t - 0) ^ k • 𝔈 (c k) := by
    filter_upwards [hU.mem_nhds (show |p.1| < R by linarith [euclideanNorm_nonneg p.2])]
      with t ht
    rw [hg t ht]
    simp
  refine tsum_congr fun j => ?_
  rw [hev.iteratedDeriv_eq]

theorem factorial_div_factorial_eq_descFactorial (j k : ℕ) :
    (((j + k) ! / k ! : ℝ)) = ((j + k).descFactorial j : ℝ) := by
  have h := Nat.factorial_mul_descFactorial (show j ≤ j + k by omega)
  rw [show j + k - j = k by omega] at h
  rw [div_eq_iff (by positivity), ← h]
  push_cast
  ring

/-- The shifted coefficients `(j + k)!/k! c_{j+k}` of the `j`-th derivative have the same radius. -/
theorem summable_descFactorial_shift {R : ℝ} {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) (j : ℕ) :
    ∀ r, 0 ≤ r → r < R →
      Summable fun k => ‖𝔈 ((((j + k) ! / k ! : ℝ)) • c (j + k))‖ * r ^ k := by
  intro r hr hrR
  rcases hr.lt_or_eq with hr | hr
  · refine (summable_shift_pow_mul (v := fun k => 𝔈 (c k)) hr hrR (by simpa using hc) j j).of_nonneg_of_le
      (fun k => by positivity) fun k => ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc,
      add_comm j k]
    gcongr
    rw [add_comm k j, factorial_div_factorial_eq_descFactorial]
    have h1 : (j + k).descFactorial j ≤ (j + k + j) ^ j :=
      (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast h1
  · subst hr
    exact summable_of_ne_finset_zero (s := {0}) fun k hk => by
      rw [Finset.mem_singleton] at hk
      rw [zero_pow hk, mul_zero]

/-! ## The Fueter–Sce map on a slice power series -/

theorem ckNorm_smul (a : ℝ) (p : ℝ × EuclideanPoint n) : ckNorm (a • p) = |a| * ckNorm p := by
  rw [ckNorm, ckNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [ckNormSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, euclideanNormSq, Pi.smul_apply,
    mul_pow, ← Finset.mul_sum]
  ring

@[simp]
theorem ckNorm_zero : ckNorm (0 : ℝ × EuclideanPoint n) = 0 := by
  simp [ckNorm, ckNormSq, euclideanNormSq]

/-- The Euclidean ball `|x| < R` is preconnected. -/
theorem isPreconnected_ckNorm_lt (R : ℝ) :
    IsPreconnected {p : ℝ × EuclideanPoint n | ckNorm p < R} := by
  rcases le_or_gt R 0 with hR | hR
  · have h : {p : ℝ × EuclideanPoint n | ckNorm p < R} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p (hp : ckNorm p < R) =>
        absurd (lt_of_le_of_lt (ckNorm_nonneg p) hp) (not_lt.2 hR)
    rw [h]
    exact isPreconnected_empty
  · refine (StarConvex.isPathConnected (a := 0) ?_ (by simpa using hR)).isConnected.isPreconnected
    intro y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, smul_zero, zero_add, ckNorm_smul, abs_of_nonneg hb] at hy ⊢
    calc b * ckNorm y ≤ 1 * ckNorm y := by gcongr; exacts [ckNorm_nonneg y, by linarith]
      _ < R := by rwa [one_mul]

/-- **The Fueter–Sce map on a slice power series** [DDG23b, proofs of Theorems 3.8 and 4.3,
pp. 10 and 16], `n = 2m + 1`: on `|x| < R`, where `∑ₖ |cₖ| rᵏ` converges for `r < R`,
`Δᵐ ∑ₖ xᵏ cₖ = γₙ ∑ₖ (2m + k)!/k! P_k(x) c_{2m+k}`. -/
theorem smoothCKLaplacian_iterate_sliceSeries (m : ℕ) {R : ℝ}
    {c : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hc : ∀ r, 0 ≤ r → r < R →
      Summable fun k => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (c k)‖ * r ^ k)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : ckNorm p < R) :
    smoothCKLaplacian^[m] (fun q => sliceSeries 0 c (ckParavector q)) p =
      fueterSceConst m •
        generalizedCKSeries 0 (fun k => (((2 * m + k) ! / k ! : ℝ)) • c (2 * m + k)) p := by
  have hR : 0 < R := (ckNorm_nonneg p).trans_lt hp
  have hD : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have hDc : IsPreconnected (Metric.ball (0 : ℂ) R) := (convex_ball _ _).isPreconnected
  have hx₀ : ((0 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using hR
  have hf := isSliceMonogenicOn_sliceSeries hc
  have hΩ : axialSliceDomain (n := 2 * m + 1) (Metric.ball (0 : ℂ) R) = {q | ckNorm q < R} :=
    Set.ext fun q => mem_axialSliceDomain_ball
  set c' : ℕ → EuclideanCliffordAlgebra (2 * m + 1) :=
    fun k => fueterSceConst m • ((((2 * m + k) ! / k ! : ℝ)) • c (2 * m + k)) with hc'def
  have hc' : ∀ r, 0 ≤ r → r < R → Summable fun k =>
      ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (c' k)‖ * r ^ k := fun r hr hrR =>
    ((summable_descFactorial_shift hc (2 * m) r hr hrR).mul_left |fueterSceConst m|).congr
      fun k => by
        simp only [hc'def, map_smul, norm_smul, Real.norm_eq_abs]
        ring
  have h1 := smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_of_isSliceMonogenicOn m hD hDc
    ball_symm hx₀ hf
  rw [hΩ] at h1
  have h2 := smoothCKMonogenicOnNhd_generalizedCKSeries_ckNorm (Nat.succ_ne_zero _) hc'
  obtain ⟨ε, hε, h3⟩ := eqOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn_generalizedCK m hD
    hDc ball_symm hx₀ hf hx₀
  have hsumA : ∀ t, |t| < R → ∀ A : Finset (Fin (2 * m + 1)),
      Summable fun k => ‖t ^ k • euclideanCliffordCoordinateEquiv (2 * m + 1) (c k) A‖ :=
    fun t ht A => (hc |t| (abs_nonneg t) ht).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (norm_le_pi_norm (euclideanCliffordCoordinateEquiv (2 * m + 1) (c k)) A) (by positivity)
  have hsumV : ∀ {d : ℕ → EuclideanCliffordAlgebra (2 * m + 1)},
      (∀ r, 0 ≤ r → r < R → Summable fun k =>
        ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (d k)‖ * r ^ k) →
      ∀ t, |t| < R → Summable fun k => t ^ k • euclideanCliffordCoordinateEquiv (2 * m + 1) (d k) :=
    fun hd t ht => Summable.of_norm_bounded (hd |t| (abs_nonneg t) ht) fun k => by
      rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]
  have hg : ∀ t, |t| < R → (fueterSceConst m • fun A => iteratedDeriv (2 * m)
      (fun s => euclideanCliffordCoordinateEquiv (2 * m + 1)
        (sliceSeries 0 c (ckParavector (s, (0 : EuclideanPoint (2 * m + 1))))) A) t) =
      ∑' k, t ^ k • euclideanCliffordCoordinateEquiv (2 * m + 1) (c' k) := by
    intro t ht
    have hU : IsOpen {s : ℝ | |s| < R} := isOpen_lt continuous_abs continuous_const
    funext A
    have hev : (fun s => euclideanCliffordCoordinateEquiv (2 * m + 1)
        (sliceSeries 0 c (ckParavector (s, (0 : EuclideanPoint (2 * m + 1))))) A) =ᶠ[𝓝 t]
        fun s => ∑' k, (s - 0) ^ k • euclideanCliffordCoordinateEquiv (2 * m + 1) (c k) A := by
      filter_upwards [hU.mem_nhds ht] with s hs
      rw [sliceSeries_ckParavector_axis, Pi.tsum_apply (hsumV hc s hs)]
      simp
    have hvA : ∀ r, 0 ≤ r → r < R → Summable fun k =>
        ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (c k) A‖ * r ^ k := fun r hr hrR =>
      (hc r hr hrR).of_nonneg_of_le (fun _ => by positivity) fun k =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm _ A) (by positivity)
    rw [Pi.smul_apply, hev.iteratedDeriv_eq, iteratedDeriv_powSeries hvA (2 * m)
      (by rwa [sub_zero]), Pi.tsum_apply (hsumV hc' t ht), powDerivSeries, smul_eq_mul,
      ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [hc'def]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, sub_zero]
    rw [add_comm k (2 * m), ← factorial_div_factorial_eq_descFactorial]
    ring
  have hev : smoothCKLaplacian^[m] (fun q => sliceSeries 0 c (ckParavector q)) =ᶠ[𝓝 0]
      generalizedCKSeries 0 c' := by
    have hU1 : axialDomain (2 * m + 1) (Metric.ball ((0 : ℝ), (0 : ℝ)) ε) ∈
        𝓝 (0 : ℝ × EuclideanPoint (2 * m + 1)) :=
      (isOpen_axialDomain Metric.isOpen_ball).mem_nhds (by
        simp [mem_axialDomain, euclideanNormSq, hε])
    have hU2 : {q : ℝ × EuclideanPoint (2 * m + 1) | |q.1| + euclideanNorm q.2 < R} ∈
        𝓝 (0 : ℝ × EuclideanPoint (2 * m + 1)) :=
      (isOpen_lt ((continuous_abs.comp continuous_fst).add
        (continuous_euclideanNorm.comp continuous_snd)) continuous_const).mem_nhds (by
          simpa [euclideanNorm, euclideanNormSq] using hR)
    filter_upwards [hU1, hU2] with q hq1 hq2
    rw [h3 hq1]
    exact generalizedCKAnalytic_eq_generalizedCKSeries (Nat.succ_ne_zero _) hc' hg hq2
  have hEq := eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega)
    (isOpen_lt continuous_ckNorm continuous_const) (isPreconnected_ckNorm_lt R) h1 h2
    (p₀ := 0) (by simpa using hR) hev hp
  rw [hEq, hc'def, generalizedCKSeries_smul]

/-! ## The Taylor series of an axially monogenic function -/

theorem abs_fst_le_ckNorm (p : ℝ × EuclideanPoint n) : |p.1| ≤ ckNorm p := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by unfold ckNormSq; linarith [euclideanNormSq_nonneg p.2])

private theorem euclideanNorm_snd_le_ckNorm (p : ℝ × EuclideanPoint n) : euclideanNorm p.2 ≤ ckNorm p := by
  rw [← Real.sqrt_sq (euclideanNorm_nonneg p.2), sq_euclideanNorm]
  exact Real.sqrt_le_sqrt (by unfold ckNormSq; nlinarith [sq_nonneg p.1])

/-- The Taylor coefficients of a power series: `f⁽ᵏ⁾(0)/k! = cₖ` for `f(t) = ∑ₖ tᵏ cₖ`. -/
theorem iteratedDeriv_powSeries_zero {R : ℝ} (hR : 0 < R) {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k)
    {g : ℝ → EuclideanCliffordCoordinates n} (hg : ∀ t, |t| < R → g t = ∑' k, t ^ k • 𝔈 (c k))
    (k : ℕ) : (k ! : ℝ)⁻¹ • (𝔈).symm (iteratedDeriv k g 0) = c k := by
  have hU : IsOpen {t : ℝ | |t| < R} := isOpen_lt continuous_abs continuous_const
  have hev : g =ᶠ[𝓝 0] fun t => ∑' j, (t - 0) ^ j • 𝔈 (c j) := by
    filter_upwards [hU.mem_nhds (by simpa using hR)] with t ht
    rw [hg t ht, sub_zero]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_powSeries hc k (by simpa using hR), powDerivSeries,
    tsum_eq_single 0 fun a ha => by rw [sub_zero, zero_pow ha, mul_zero, zero_smul]]
  simp only [zero_add, sub_zero, pow_zero, mul_one, Nat.descFactorial_self, map_smul,
    LinearEquiv.symm_apply_apply, smul_smul]
  rw [inv_mul_cancel₀ (by positivity), one_smul]

/-- **The Taylor series of an axially monogenic function in the Clifford–Appell polynomials**
[DDG23b, Theorem 3.5, p. 9], `n ≥ 1`: an axially monogenic `f` near the origin is
`f(x) = ∑ₖ P_k(x) f⁽ᵏ⁾(0)/k!` near the origin, `f⁽ᵏ⁾(0)` the derivatives along the real axis. -/
theorem exists_hasSum_ckAppellPolynomial_of_axial (hn : n ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b S) U)
    (hG : SmoothCKMonogenicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ U) :
    ∃ ε > 0, ∀ p, ckNorm p < ε → HasSum (fun k => 𝔈 (ckRealize n (ckAppellPolynomial n k) p *
      ((k ! : ℝ)⁻¹ • (𝔈).symm (iteratedDeriv k (fun t => 𝔈 (∑ S, smoothAxial n (a S) (b S) (t, 0) *
        euclideanCliffordBasis n S)) 0))))
      (𝔈 (∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)) := by
  obtain ⟨hga, ε, hε, hEq⟩ := eqOn_generalizedCKAnalytic_of_axial hn hU ha hb hG h0
  obtain ⟨R, hR, c, hc, hgc⟩ := exists_powSeries_of_analyticAt hga
  have hg : ∀ t, |t| < R → 𝔈 (∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S) =
      ∑' k, t ^ k • 𝔈 (c k) := fun t ht => by simpa using hgc t (by simpa using ht)
  refine ⟨min (min (R / 2) ε) 1, by positivity, fun p hp => ?_⟩
  have hpR : ckNorm p < R / 2 := hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hpε : ckNorm p < ε := hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hp1 : ckNorm p < 1 := hp.trans_le (min_le_right _ _)
  have hn0 := ckNorm_nonneg p
  have hmem : p ∈ axialDomain n (Metric.ball ((0 : ℝ), (0 : ℝ)) ε) := by
    rw [mem_axialDomain, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero,
      sub_zero, max_lt_iff, ← sq_euclideanNorm]
    have h2 := euclideanNorm_snd_le_ckNorm p
    refine ⟨(abs_fst_le_ckNorm p).trans_lt hpε, ?_⟩
    rw [abs_of_nonneg (sq_nonneg (euclideanNorm p.2))]
    nlinarith [euclideanNorm_nonneg p.2]
  have hdiam : |p.1| + euclideanNorm p.2 < R := by
    linarith [abs_fst_le_ckNorm p, euclideanNorm_snd_le_ckNorm p]
  have h := hEq hmem
  simp only at h
  rw [h, generalizedCKAnalytic_eq_generalizedCKSeries hn hc hg hdiam]
  simp only [iteratedDeriv_powSeries_zero hR hc hg]
  exact hasSum_generalizedCKSeries_zero hn (hc (ckNorm p) hn0 (by linarith))

/-! ## The kernel of the Fueter–Sce map -/

/-- The paravector power `xᵏ` is the realization of `ckPosition n ^ k`. -/
theorem ckParavector_pow_eq_ckRealize (k : ℕ) :
    (fun p : ℝ × EuclideanPoint n => ckParavector p ^ k) = ckRealize n (ckPosition n ^ k) := by
  funext p
  rw [map_pow, Pi.pow_apply, ckRealize_ckPosition_eq_ckParavector]

/-- `Δʲ ∑_{k ∈ s} xᵏ αₖ = ∑_{k ∈ s} (Δʲ xᵏ) αₖ`. -/
theorem smoothCKLaplacian_iterate_sum_pow_mul (j : ℕ) (s : Finset ℕ)
    (α : ℕ → EuclideanCliffordAlgebra n) :
    smoothCKLaplacian^[j] (fun p => ∑ k ∈ s, ckParavector p ^ k * α k) =
      fun p => ∑ k ∈ s, smoothCKLaplacian^[j] (fun q => ckParavector q ^ k) p * α k := by
  induction j with
  | zero => rfl
  | succ j ih =>
      funext p
      rw [Function.iterate_succ_apply', ih]
      simp only [Function.iterate_succ_apply']
      refine smoothCKLaplacian_sum_mul_const s α isOpen_univ (fun k _ => ?_) (Set.mem_univ p)
      rw [ckParavector_pow_eq_ckRealize, smoothCKLaplacian_iterate_ckRealize]
      exact (ckRealize_ckSmooth _).contDiffOn

/-- Equality on an open set is kept by `Δʲ`. -/
theorem smoothCKLaplacian_iterate_eqOn {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U) (h : Set.EqOn F G U) (j : ℕ) :
    Set.EqOn (smoothCKLaplacian^[j] F) (smoothCKLaplacian^[j] G) U := by
  induction j with
  | zero => exact h
  | succ j ih =>
      intro p hp
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact smoothCKLaplacian_congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => ih hq)

/-- `∑_{k<N} xᵏ αₖ`, the slice polynomials of degree `< N` with coefficients on the right. -/
private def IsSlicePolyLT (N : ℕ) (g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ∃ α : ℕ → EuclideanCliffordAlgebra n, ∀ p, g p = ∑ k ∈ range N, ckParavector p ^ k * α k

private theorem IsSlicePolyLT.add {N : ℕ} {g h : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : IsSlicePolyLT N g) (hh : IsSlicePolyLT N h) : IsSlicePolyLT N (fun p => g p + h p) := by
  obtain ⟨α, hα⟩ := hg
  obtain ⟨β, hβ⟩ := hh
  exact ⟨α + β, fun p => by simp only [hα, hβ, Pi.add_apply, mul_add, sum_add_distrib]⟩

private theorem IsSlicePolyLT.sum {N : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ i ∈ s, IsSlicePolyLT N (g i)) : IsSlicePolyLT N (fun p => ∑ i ∈ s, g i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun p => by simp⟩
  | insert i s hi ih =>
      simp only [sum_insert hi]
      exact (hg i (mem_insert_self i s)).add (ih fun j hj => hg j (mem_insert_of_mem hj))

/-- `(x − x₀)ᵏ c` is a slice polynomial of degree `< N` for `k < N`. -/
private theorem isSlicePolyLT_sub_pow_mul {N k : ℕ} (hk : k < N) (x₀ : ℝ)
    (c : EuclideanCliffordAlgebra n) :
    IsSlicePolyLT N (fun p => (ckParavector p - algebraMap ℝ _ x₀) ^ k * c) := by
  classical
  refine ⟨fun i => if i ≤ k then ((k.choose i : ℝ) * (-x₀) ^ (k - i)) • c else 0, fun p => ?_⟩
  have hc : Commute (ckParavector p) (algebraMap ℝ (EuclideanCliffordAlgebra n) (-x₀)) :=
    (Algebra.commutes _ _).symm
  dsimp only
  rw [sub_eq_add_neg, ← map_neg, hc.add_pow, sum_mul]
  rw [← sum_subset (range_subset_range.2 (by omega : k + 1 ≤ N)) fun i hi hik => by
    rw [ite_eq_right (by simp at hik; omega), mul_zero]]
  refine sum_congr rfl fun i hi => ?_
  rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hi)), ← map_pow, mul_assoc, mul_assoc,
    ← map_natCast (algebraMap ℝ (EuclideanCliffordAlgebra n)) (k.choose i), ← Algebra.smul_def,
    ← Algebra.smul_def, smul_smul, mul_comm ((-x₀) ^ (k - i))]

theorem fueterSceConst_ne_zero (m : ℕ) : fueterSceConst m ≠ 0 := by
  rw [fueterSceConst_eq]
  have : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ this)) ‹_›

/-- The slice extension of a polynomial `∑ₖ aₖ (z − x₀)ᵏ` with real coefficients is
`∑ₖ aₖ (x − x₀)ᵏ`. -/
private theorem sliceExtension_poly (N : ℕ) (a : ℕ → ℝ) (x₀ : ℝ) (ω₀ : unitSphere n)
    (p : ℝ × EuclideanPoint n) :
    sliceExtension (fun z => ∑ k ∈ range N, (a k : ℂ) * (z - x₀) ^ k) p =
      ∑ k ∈ range N, a k • (ckParavector p - algebraMap ℝ _ x₀) ^ k := by
  obtain ⟨ω, hω⟩ := exists_slicePoint_eq_of_unitSphere ω₀ p
  have hF : ∀ z ∈ (Set.univ : Set ℂ), (fun z => ∑ k ∈ range N, (a k : ℂ) * (z - x₀) ^ k) (conj z) =
      conj ((fun z => ∑ k ∈ range N, (a k : ℂ) * (z - x₀) ^ k) z) := fun z _ => by
    simp [map_sum, map_mul, map_pow, map_sub]
  rw [← hω, sliceExtension_slicePoint hF ω (Set.mem_univ _), map_sum, hω]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_sub, show sliceHom ω (a k : ℂ) = algebraMap ℝ _ (a k) from
    (sliceHom ω).commutes _, show sliceHom ω (x₀ : ℂ) = algebraMap ℝ _ x₀ from
    (sliceHom ω).commutes _, ← paravector_slicePoint, hω, ← Algebra.smul_def]
  rfl

/-- **The kernel of the Fueter–Sce map** [DDG23b, Theorem 4.7, p. 20], `n = 2m + 1`: a slice
monogenic `f` on an axially symmetric slice domain `Ω` has `Δᵐ f = 0` on `Ω` exactly when it is a
polynomial `∑_{k ≤ n−2} xᵏ αₖ` there. -/
theorem smoothCKLaplacian_iterate_eq_zero_iff (m : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) :
    (∀ p ∈ axialSliceDomain D, smoothCKLaplacian^[m] f p = 0) ↔
      ∃ α : ℕ → EuclideanCliffordAlgebra (2 * m + 1),
        Set.EqOn f (fun p => ∑ k ∈ range (2 * m), ckParavector p ^ k * α k)
          (axialSliceDomain D) := by
  have hΩ : IsOpen (axialSliceDomain (n := 2 * m + 1) D) := isOpen_axialSliceDomain hD hsymm
  constructor
  · intro h0
    set η₀ := firstUnitVector m
    set F : Finset (Fin (2 * m + 1)) → ℂ → ℂ := fun A => sliceComponent f η₀ A
    have hFd : ∀ A, DifferentiableOn ℂ (F A) D := fun A => differentiableOn_sliceComponent hsymm hf η₀ A
    have hFi : ∀ A z, F A (conj z) = conj (F A z) := fun A z => sliceComponent_conj f η₀ A z
    have hFa : ∀ A, AnalyticOnNhd ℂ (F A) D := fun A => (hFd A).analyticOnNhd hD
    obtain ⟨ε, hε, h3⟩ := eqOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn_generalizedCK m hD hc
      hsymm hx₀ hf hx₀
    have hO : IsOpen {t : ℝ | (t : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
    -- the `2m`-th derivatives of the components vanish at the real points near `x₀`
    have hvan : ∀ᶠ t : ℝ in 𝓝 x₀, ∀ A, iteratedDeriv (2 * m) (F A) t = 0 := by
      filter_upwards [Metric.ball_mem_nhds x₀ hε, hO.mem_nhds hx₀] with t ht htD
      intro A
      have hp : ((t, 0) : ℝ × EuclideanPoint (2 * m + 1)) ∈
          axialDomain (2 * m + 1) (Metric.ball (x₀, 0) ε) := by
        rw [mem_axialDomain, Metric.mem_ball, Prod.dist_eq]
        simpa [euclideanNormSq, hε] using ht
      have hpΩ : ((t, 0) : ℝ × EuclideanPoint (2 * m + 1)) ∈ axialSliceDomain D := by
        simpa [axialSliceDomain, euclideanNorm, euclideanNormSq] using htD
      have h := h3 hp
      rw [h0 _ hpΩ] at h
      have hg := congrArg (euclideanCliffordCoordinateEquiv (2 * m + 1)) h
      rw [map_zero, generalizedCKAnalytic_axis] at hg
      have hgA := congrFun hg A
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hgA
      have hre := (mul_eq_zero.1 hgA.symm).resolve_left (fueterSceConst_ne_zero m)
      have hev : (fun s : ℝ => euclideanCliffordCoordinateEquiv (2 * m + 1) (f (s, 0)) A) =ᶠ[𝓝 t]
          fun s : ℝ => (F A s).re :=
        Filter.eventually_of_mem (hO.mem_nhds htD) fun s hs =>
          coord_axis_eq_re_sliceComponent hD hc hsymm hx₀ hf η₀ A hs
      rw [hev.iteratedDeriv_eq, iteratedDeriv_re_ofReal hD (hFd A) _ htD] at hre
      have him : (iteratedDeriv (2 * m) (F A) t).im = 0 := by
        have h := iteratedDeriv_conj_of_intrinsic hD hsymm (hFd A) (fun z _ => hFi A z) (2 * m) htD
        rw [Complex.conj_ofReal] at h
        exact Complex.conj_eq_iff_im.1 h.symm
      exact Complex.ext hre him
    -- so they vanish on `D`
    have hH : ∀ A, Set.EqOn (iteratedDeriv (2 * m) (F A)) 0 D := by
      intro A
      have hfreq : ∃ᶠ w in 𝓝[≠] (x₀ : ℂ), iteratedDeriv (2 * m) (F A) w = 0 := by
        have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (Complex.continuous_ofReal.tendsto x₀ |>.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun t ht => by
              simpa using (Complex.ofReal_injective.ne ht))
        have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, iteratedDeriv (2 * m) (F A) (t : ℂ) = 0 :=
          (hvan.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht A
        exact ht.frequently hev.frequently
      have han : AnalyticOnNhd ℂ (iteratedDeriv (2 * m) (F A)) D := by
        rw [iteratedDeriv_eq_iterate]
        exact (hFa A).iterated_deriv (2 * m)
      exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero hc hx₀ hfreq
    -- the Taylor polynomials
    set P : Finset (Fin (2 * m + 1)) → ℂ → ℂ := fun A z => ∑ k ∈ range (2 * m),
      (((k ! : ℝ)⁻¹ * (iteratedDeriv k (F A) x₀).re : ℝ) : ℂ) * (z - x₀) ^ k
    have hreal : ∀ A k, ((iteratedDeriv k (F A) x₀).re : ℂ) = iteratedDeriv k (F A) x₀ := by
      intro A k
      have h := iteratedDeriv_conj_of_intrinsic hD hsymm (hFd A) (fun z _ => hFi A z) k hx₀
      rw [Complex.conj_ofReal] at h
      exact Complex.conj_eq_iff_re.1 h.symm
    have hFP : ∀ A, Set.EqOn (F A) (P A) D := by
      intro A
      obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD _ hx₀
      have hloc : F A =ᶠ[𝓝 (x₀ : ℂ)] P A := by
        filter_upwards [Metric.ball_mem_nhds (x₀ : ℂ) hr] with z hz
        have hT := Complex.hasSum_taylorSeries_on_ball ((hFd A).mono hrD) hz
        have hzero : ∀ k ∉ range (2 * m),
            ((k ! : ℂ)⁻¹ • (z - x₀) ^ k • iteratedDeriv k (F A) x₀) = 0 := by
          intro k hk
          have hk' : 2 * m ≤ k := by simpa using hk
          have hHx : iteratedDeriv (2 * m) (F A) =ᶠ[𝓝 (x₀ : ℂ)] 0 :=
            Filter.eventually_of_mem (hD.mem_nhds hx₀) fun w hw => hH A hw
          have hd : iteratedDeriv k (F A) x₀ = 0 := by
            rw [iteratedDeriv_eq_iterate, show k = (k - 2 * m) + 2 * m by omega,
              Function.iterate_add_apply, ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate,
              hHx.iteratedDeriv_eq]
            simp
          rw [hd, smul_zero, smul_zero]
        have h2 := hasSum_sum_of_ne_finset_zero
          (f := fun k => (k ! : ℂ)⁻¹ • (z - x₀) ^ k • iteratedDeriv k (F A) x₀)
          (L := SummationFilter.unconditional ℕ) hzero
        rw [hT.unique h2]
        refine sum_congr rfl fun k _ => ?_
        rw [Complex.ofReal_mul, hreal, smul_eq_mul, smul_eq_mul, Complex.ofReal_inv,
          Complex.ofReal_natCast]
        ring
      have hPa : AnalyticOnNhd ℂ (P A) D := fun z _ => by
        simp only [P]
        fun_prop
      exact (hFa A).eqOn_of_preconnected_of_eventuallyEq hPa hc hx₀ hloc
    have hpoly : IsSlicePolyLT (2 * m) (fun p => ∑ A, (∑ k ∈ range (2 * m),
        ((k ! : ℝ)⁻¹ * (iteratedDeriv k (F A) x₀).re) •
          (ckParavector p - algebraMap ℝ _ x₀) ^ k) * euclideanCliffordBasis (2 * m + 1) A) := by
      refine IsSlicePolyLT.sum univ fun A _ => ?_
      have h := IsSlicePolyLT.sum (range (2 * m)) fun k hk =>
        isSlicePolyLT_sub_pow_mul (mem_range.1 hk) x₀
          (((k ! : ℝ)⁻¹ * (iteratedDeriv k (F A) x₀).re) • euclideanCliffordBasis (2 * m + 1) A)
      convert h using 2 with p
      rw [sum_mul]
      exact sum_congr rfl fun k _ => by rw [smul_mul_assoc, mul_smul_comm]
    obtain ⟨α, hα⟩ := hpoly
    refine ⟨α, fun p hp => ?_⟩
    show f p = ∑ k ∈ range (2 * m), ckParavector p ^ k * α k
    rw [eq_sum_sliceExtension_sliceComponent hD hc hsymm hx₀ hf η₀ hp, ← hα p]
    refine sum_congr rfl fun A _ => ?_
    congr 1
    have hzD : (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I ∈ D := hp
    have hSE : sliceExtension (F A) p = sliceExtension (P A) p := by
      unfold sliceExtension
      rw [hFP A hzD]
    rw [hSE]
    exact sliceExtension_poly (2 * m) (fun k => (k ! : ℝ)⁻¹ * (iteratedDeriv k (F A) x₀).re) x₀
      η₀ p
  · rintro ⟨α, hα⟩ p hp
    rw [smoothCKLaplacian_iterate_eqOn hΩ hα m hp, smoothCKLaplacian_iterate_sum_pow_mul]
    refine sum_eq_zero fun k hk => ?_
    rw [ckParavector_pow_eq_smoothAxial, smoothCKLaplacian_iterate_pow_eq_zero (mem_range.1 hk),
      Pi.zero_apply, zero_mul]

/-! ## Theorem 3.1, Remark 3.2 and Corollary 3.3 -/

/-- **The Fueter–Sce map on paravector powers** [DDG23b, Theorem 3.1, (3.6), p. 8], `n = 2m + 1`:
`Δ^{(n−1)/2} x^{n+k−1} = γₙ (n + k − 1)!/k! P_k(x)`,
`γₙ = (−1)^{(n−1)/2} 2^{n−1}/(n − 1)! Γ((n + 1)/2)²`. -/
theorem smoothCKLaplacian_iterate_ckParavector_pow_add (m k : ℕ) :
    smoothCKLaplacian^[m] (fun p : ℝ × EuclideanPoint (2 * m + 1) => ckParavector p ^ (2 * m + k)) =
      fun p => ((-1) ^ m * 2 ^ (2 * m) / ((2 * m).factorial : ℝ) *
          Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 * ((2 * m + k) ! / k ! : ℝ)) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) k) p := by
  rw [ckParavector_pow_eq_smoothAxial, smoothCKLaplacian_iterate_pow_add_eq, fueterSceConst_eq_Gamma]

/-- [DDG23b, Remark 3.2, p. 8], `n = 3`: `Δ x^{k+2} = −2(k + 2)(k + 1) P³_k(x)`. -/
theorem smoothCKLaplacian_ckParavector_pow_add_two (k : ℕ) :
    smoothCKLaplacian (fun p : ℝ × EuclideanPoint 3 => ckParavector p ^ (k + 2)) =
      fun p => (-2 * ((k : ℝ) + 2) * ((k : ℝ) + 1)) • ckRealize 3 (ckAppellPolynomial 3 k) p := by
  have h := smoothCKLaplacian_iterate_pow_add_eq 1 k
  rw [← ckParavector_pow_eq_smoothAxial] at h
  simp only [Function.iterate_one, show 2 * 1 + k = k + 2 by ring] at h
  rw [h]
  funext p
  congr 1
  have h2 := factorial_div_factorial_eq_descFactorial 2 k
  rw [add_comm 2 k] at h2
  rw [h2, fueterSceConst_eq, show k + 2 = (k + 1) + 1 by ring, Nat.succ_descFactorial_succ,
    Nat.descFactorial_one]
  push_cast
  ring

/-- **The Fueter–Sce map on all paravector powers** [DDG23b, Corollary 3.3, p. 8], `n = 2m + 1`:
`Δ^{(n−1)/2} xʲ` is `γₙ j!/(j − n + 1)! P_{j+1−n}` for `j > n − 1`, `γₙ (n − 1)!` for `j = n − 1`
and `0` for `j < n − 1`. -/
theorem smoothCKLaplacian_iterate_ckParavector_pow (m j : ℕ) :
    (2 * m < j → smoothCKLaplacian^[m] (fun p : ℝ × EuclideanPoint (2 * m + 1) =>
        ckParavector p ^ j) = fun p => (fueterSceConst m * (j ! / (j - 2 * m) ! : ℝ)) •
          ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (j - 2 * m)) p) ∧
    (j = 2 * m → smoothCKLaplacian^[m] (fun p : ℝ × EuclideanPoint (2 * m + 1) =>
        ckParavector p ^ j) = fun _ => (fueterSceConst m * ((2 * m) ! : ℝ)) • 1) ∧
    (j < 2 * m → smoothCKLaplacian^[m] (fun p : ℝ × EuclideanPoint (2 * m + 1) =>
        ckParavector p ^ j) = 0) := by
  refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hj
    rw [show 2 * m + k + 1 = 2 * m + (k + 1) by ring, smoothCKLaplacian_iterate_ckParavector_pow_add,
      Nat.add_sub_cancel_left, fueterSceConst_eq_Gamma]
  · subst hj
    have h := smoothCKLaplacian_iterate_ckParavector_pow_add m 0
    rw [add_zero] at h
    rw [h, ← fueterSceConst_eq_Gamma]
    funext p
    rw [ckRealize_ckAppellPolynomial_zero (Nat.succ_ne_zero _), Nat.factorial_zero, Nat.cast_one,
      div_one]
  · rw [ckParavector_pow_eq_smoothAxial, smoothCKLaplacian_iterate_pow_eq_zero hj]

/-! ## (3.4) and Theorem 3.4 -/

/-- **The Appell property** [DDG23b, (3.4), p. 8], on `ℝ^{n+1}`: `½ ∂̄ P_{k+1} = (k + 1) P_k`. -/
theorem smoothCKConjugateDirac_ckAppellPolynomial (hn : n ≠ 0) (k : ℕ) :
    (fun p => (1 / 2 : ℝ) • smoothCKConjugateDirac (ckRealize n (ckAppellPolynomial n (k + 1))) p) =
      fun p => ((k : ℝ) + 1) • ckRealize n (ckAppellPolynomial n k) p := by
  rw [smoothCKConjugateDirac_ckRealize]
  funext p
  rw [← Pi.smul_apply, ← map_smul, ckConjugateDirac_ckAppellPolynomial hn, map_smul, Pi.smul_apply]

/-- **The Taylor series in the Fueter polynomials** [DDG23b, Theorem 3.4, p. 9], from [BDS82,
11.3.4]: a monogenic `f` near the origin is `∑ₖ ∑_{|α| = k} V_α(x) a_α` near the origin, `V_α`
the CK extension of `x^α`. -/
theorem exists_hasSum_ckFueterPolynomial (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) (h0 : (0 : ℝ × EuclideanPoint n) ∈ Ω) :
    ∃ a : (k : ℕ) → HomogeneousExponent n k → EuclideanCliffordAlgebra n,
      ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanPoint n), HasSum (fun k => 𝔈 (ckRealize n
        (∑ α : HomogeneousExponent n k, ckRightMul (a k α) (ckFueterPolynomial α.1)) q))
        (𝔈 (F q)) := by
  choose a ha using fun k => exists_ckTaylorTerm_eq_sum_ckFueterPolynomial hn hΩ hF h0 k
  refine ⟨fun k α => ((k.factorial : ℝ))⁻¹ • a k α, ?_⟩
  filter_upwards [eventually_hasSum_ckTaylorTerm hn hΩ hF h0] with q hq
  rw [zero_add] at hq
  refine hq.congr_fun fun k => ?_
  have hr : ∀ (r : ℝ) (b : EuclideanCliffordAlgebra n) (f : CKPolynomial n),
      ckRightMul (r • b) f = r • ckRightMul b f := fun r b f => by
    rw [ckRightMul_eq_mul_const, ckRightMul_eq_mul_const, CKPolynomial.tmul,
      ← TensorProduct.smul_tmul', mul_smul_comm]
  simp only [ckCoordinates, ha k, hr, ← Finset.smul_sum, map_smul, Pi.smul_apply]

/-! ## Slice monogenic functions: the representation formula and the power series -/

/-- **The representation formula, sufficiency** [DDG23b, Theorem 2.4, p. 4]: if
`f(u + Iv) = α(u, v) + I β(u, v)` on every slice, with `α`, `β` differentiable on `D` satisfying the
Cauchy–Riemann system `∂ᵤα − ∂ᵥβ = 0`, `∂ᵥα + ∂ᵤβ = 0`, then `f` is slice monogenic on
`Ω_D`. -/
theorem isSliceMonogenicOn_of_eq_add_mul {D : Set ℂ} (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {α β : ℂ → EuclideanCliffordAlgebra n}
    (hα : ∀ z ∈ D, DifferentiableAt ℝ (fun w => 𝔈 (α w)) z)
    (hβ : ∀ z ∈ D, DifferentiableAt ℝ (fun w => 𝔈 (β w)) z)
    (hCR₁ : ∀ z ∈ D, fderiv ℝ (fun w => 𝔈 (α w)) z 1 - fderiv ℝ (fun w => 𝔈 (β w)) z I = 0)
    (hCR₂ : ∀ z ∈ D, fderiv ℝ (fun w => 𝔈 (α w)) z I + fderiv ℝ (fun w => 𝔈 (β w)) z 1 = 0)
    (hf : ∀ (ω : unitSphere n) (z : ℂ), z ∈ D → f (slicePoint ω z) = α z + sliceUnit ω * β z) :
    IsSliceMonogenicOn f (axialSliceDomain D) := by
  intro ω z hz
  rw [slicePoint_mem_axialSliceDomain_iff hsymm] at hz
  set J := cliffordCoordMulLeft (sliceUnit ω)
  have hJ : ∀ e, J (J e) = -e := cliffordCoordMulLeft_sliceUnit_sq ω
  have hev : sliceCoord f ω =ᶠ[𝓝 z] fun w => 𝔈 (α w) + J (𝔈 (β w)) := by
    filter_upwards [hD.mem_nhds hz] with w hw
    rw [sliceCoord, hf ω w hw, map_add, cliffordCoordMulLeft_eq, LinearEquiv.symm_apply_apply]
  have hd : DifferentiableAt ℝ (fun w => 𝔈 (α w) + J (𝔈 (β w))) z :=
    (hα z hz).add (J.differentiableAt.comp z (hβ z hz))
  refine ⟨hd.congr_of_eventuallyEq hev, ?_⟩
  have hfd : HasFDerivAt (fun w => 𝔈 (α w) + J (𝔈 (β w)))
      (fderiv ℝ (fun w => 𝔈 (α w)) z + J.comp (fderiv ℝ (fun w => 𝔈 (β w)) z)) z :=
    (hα z hz).hasFDerivAt.add (J.hasFDerivAt.comp z (hβ z hz).hasFDerivAt)
  rw [hev.fderiv_eq, hfd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, hJ]
  have h1 := hCR₁ z hz
  have h2 := hCR₂ z hz
  rw [show fderiv ℝ (fun w => 𝔈 (α w)) z 1 + J (fderiv ℝ (fun w => 𝔈 (β w)) z 1) +
      (J (fderiv ℝ (fun w => 𝔈 (α w)) z I) + -fderiv ℝ (fun w => 𝔈 (β w)) z I) =
      (fderiv ℝ (fun w => 𝔈 (α w)) z 1 - fderiv ℝ (fun w => 𝔈 (β w)) z I) +
        J (fderiv ℝ (fun w => 𝔈 (α w)) z I + fderiv ℝ (fun w => 𝔈 (β w)) z 1) by
    rw [map_add]; abel, h1, h2, map_zero, add_zero]

/-- [DDG23b, Remark 2.5, p. 5]: an odd `β`, `β(u, −v) = −β(u, v)`, vanishes on the real line. -/
theorem eq_zero_of_odd {E : Type*} [AddCommGroup E] [Module ℝ E] {β : ℂ → E}
    (hβ : ∀ z, β (conj z) = -β z) (x : ℝ) : β x = 0 := by
  have h := hβ x
  rw [Complex.conj_ofReal] at h
  have h2 : (2 : ℝ) • β x = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **The power series of a slice monogenic function** [DDG23b, Theorem 2.6, p. 5]: `f` slice
monogenic on an open set containing the ball `|x| < R` is `f(x) = ∑ₖ xᵏ aₖ` there, `aₖ ∈ Cl_{0,n}`
(`n ≥ 1`). -/
theorem exists_hasSum_of_isSliceMonogenicOn (hn : n ≠ 0) {U : Set (ℝ × EuclideanPoint n)}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsSliceMonogenicOn f U) {R : ℝ}
    (hR : 0 < R) (hU : {p | ckNorm p < R} ⊆ U) :
    ∃ a : ℕ → EuclideanCliffordAlgebra n, ∀ p, ckNorm p < R →
      HasSum (fun k => 𝔈 (ckParavector p ^ k * a k)) (𝔈 (f p)) := by
  set D : Set ℂ := Metric.ball 0 R
  have hD : IsOpen D := Metric.isOpen_ball
  have hDc : IsPreconnected D := (convex_ball _ _).isPreconnected
  have hx₀ : ((0 : ℝ) : ℂ) ∈ D := by simpa [D] using hR
  have hfD : IsSliceMonogenicOn f (axialSliceDomain D) := fun ω z hz =>
    hf ω z (hU (mem_axialSliceDomain_ball.1 hz))
  set ω₀ : unitSphere n := ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, by simp⟩
  set F := fun A => sliceComponent f ω₀ A
  have hFd : ∀ A, DifferentiableOn ℂ (F A) D := fun A =>
    differentiableOn_sliceComponent ball_symm hfD ω₀ A
  have hFi : ∀ A z, F A (conj z) = conj (F A z) := fun A z => sliceComponent_conj f ω₀ A z
  set c : Finset (Fin n) → ℕ → ℝ := fun A k => (k ! : ℝ)⁻¹ * (iteratedDeriv k (F A) 0).re
  have hre : ∀ A k, ((iteratedDeriv k (F A) 0).re : ℂ) = iteratedDeriv k (F A) 0 := fun A k => by
    have h := iteratedDeriv_conj_of_intrinsic hD ball_symm (hFd A) (fun z _ => hFi A z) k hx₀
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_re.1 h.symm
  refine ⟨fun k => ∑ A, c A k • euclideanCliffordBasis n A, fun p hp => ?_⟩
  have hpΩ : p ∈ axialSliceDomain D := mem_axialSliceDomain_ball.2 hp
  obtain ⟨ω, hω⟩ := exists_slicePoint_eq_of_unitSphere ω₀ p
  set z : ℂ := (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I
  have hz : z ∈ D := hpΩ
  have hx : sliceHom ω z = ckParavector p := by rw [← paravector_slicePoint, hω]; rfl
  have hT : ∀ A, HasSum (fun k => ((c A k : ℝ) : ℂ) * z ^ k) (F A z) := fun A => by
    convert Complex.hasSum_taylorSeries_on_ball (hFd A) hz using 1
    funext k
    simp only [c, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hre, sub_zero,
      smul_eq_mul]
    ring
  rw [eq_sum_sliceExtension_sliceComponent hD hDc ball_symm hx₀ hfD ω₀ hpΩ]
  have hA : ∀ A ∈ (univ : Finset (Finset (Fin n))), HasSum
      (fun k => 𝔈 (ckParavector p ^ k * (c A k • euclideanCliffordBasis n A)))
      (𝔈 (sliceExtension (F A) p * euclideanCliffordBasis n A)) := by
    intro A _
    have hS : sliceExtension (F A) p = sliceHom ω (F A z) := by
      rw [← hω]
      exact sliceExtension_slicePoint (fun z _ => hFi A z) ω hz
    rw [hS]
    convert (hT A).mapL ((cliffordCoordMulRight (euclideanCliffordBasis n A)).comp
      (sliceHomCLM ω)) using 1
    · funext k
      rw [ContinuousLinearMap.comp_apply, sliceHomCLM_apply, cliffordCoordMulRight_apply]
      congr 1
      rw [map_mul (sliceHom ω), map_pow (sliceHom ω), hx,
        show sliceHom ω ((c A k : ℝ) : ℂ) = algebraMap ℝ _ (c A k) from (sliceHom ω).commutes _,
        ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm]
    · rw [ContinuousLinearMap.comp_apply, sliceHomCLM_apply, cliffordCoordMulRight_apply]
  convert hasSum_sum hA using 1
  · funext k
    rw [← map_sum, ← mul_sum]
  · rw [map_sum]

end CliffordAnalysis
