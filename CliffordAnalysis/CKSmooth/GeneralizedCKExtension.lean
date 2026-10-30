/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Harmonic
public import CliffordAnalysis.Axial.AppellPolynomial
public import CliffordAnalysis.Spherical.RadialIntegrability
public import Mathlib.Analysis.Analytic.Basic

/-!
# The generalized CK extension of a power series

[DDG23, Theorem 2.10, p. 7], existence. A Clifford-valued power series `f₀(x₀) = ∑ₖ (x₀ − t₀)ᵏ cₖ`
on the real axis extends to a monogenic function of `(x₀, x)`: since the generalized CK extension of
`x₀ᵏ` is the Appell polynomial `Q_k` (`Axial/AppellPolynomial.lean`), the extension is the series

`GCK[f₀](x₀, x) = ∑ₖ Q_k(x₀ − t₀, x) cₖ`   (`generalizedCKSeries`),

and it converges and is monogenic on `|x₀ − t₀| + |x| < R` whenever `∑ₖ ‖cₖ‖ rᵏ` converges for
every `r < R` (`smoothCKMonogenicOnNhd_generalizedCKSeries`), in particular on the whole of
`ℝ^{n+1}` for an entire series (`smoothCKMonogenicOnNhd_univ_generalizedCKSeries`), and on the axis
it is `f₀` (`generalizedCKSeries_axis`). So every real-analytic `f₀`, given by its power series on
`|x₀ − t₀| < R`, has a monogenic extension to the axially symmetric neighbourhood
`|x₀ − t₀| + |x| < R` of that interval
(`exists_smoothCKMonogenicOnNhd_eq_of_hasFPowerSeriesOnBall`).

The bound is elementary: `Q_k = ∑_{a+b=k} k!/(a! P(b)) x₀ᵃ xᵇ` with `P(b) ≥ b!`
(`factorial_le_appellDenominator`), and `|xᵇ c| ≤ K |x|ᵇ |c|` in coordinates, so
`|Q_k(x₀, x) c| ≤ K (|x₀| + |x|)ᵏ |c|` (`norm_generalizedCKTerm_le`); monogenicity then follows from
Weierstrass' theorem (`smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum`), translation
in `x₀` and right multiplication by a constant preserving monogenicity
(`SmoothCKMonogenicAt.comp_sub`, `SmoothCKMonogenicAt.mul_const`), which, like smoothness, only sees
the germ (`SmoothCKMonogenicAt.congr_of_eventuallyEq`).

The source writes the extension as `∑ⱼ xʲ fⱼ(x₀)`, which with the extension of every real-analytic
`f₀` is `CKSmooth/GeneralizedCKAxisSeries.lean`, and in closed form through Bessel functions of `|x|
∂_{x₀}`, `CKSmooth/GeneralizedCKBessel.lean`. The uniqueness half of the theorem, for axial
functions with real coefficient functions, is `eqOn_zero_of_smoothAxial_axis`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff NNReal ENNReal

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Translation and right multiplication -/

/-- **Monogenicity is invariant under translation.** -/
theorem SmoothCKMonogenicAt.comp_sub {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p a : ℝ × EuclideanPoint n} (hF : SmoothCKMonogenicAt F (p - a)) :
    SmoothCKMonogenicAt (fun q => F (q - a)) p := by
  have hc : ckCoordinates (fun q => F (q - a)) = fun q => ckCoordinates F (q - a) := rfl
  have hd : ContDiffAt ℝ ∞ (ckCoordinates (fun q => F (q - a))) p := by
    rw [hc]
    exact ContDiffAt.comp (g := ckCoordinates F) (f := fun q => q - a) p hF.1
      (contDiffAt_id.sub contDiffAt_const)
  refine ⟨hd, (euclideanCliffordCoordinateEquiv n).injective ?_⟩
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac (hd.differentiableAt (by simp)), map_zero, hc,
    fderiv_comp_sub, ← euclideanCliffordCoordinateEquiv_smoothCKDirac
      (hF.1.differentiableAt (by simp)), hF.2, map_zero]

/-- Right multiplication by `c`, read in coordinates. -/
def cliffordCoordinateMulRight (c : EuclideanCliffordAlgebra n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ LinearMap.mulRight ℝ c ∘ₗ
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

theorem cliffordCoordinateMulRight_apply (c : EuclideanCliffordAlgebra n)
    (v : EuclideanCliffordCoordinates n) :
    cliffordCoordinateMulRight c v = 𝔈 ((𝔈).symm v * c) := rfl

/-- **Monogenicity is invariant under right multiplication by a constant.** -/
theorem SmoothCKMonogenicAt.mul_const {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : SmoothCKMonogenicAt F p) (c : EuclideanCliffordAlgebra n) :
    SmoothCKMonogenicAt (fun q => F q * c) p := by
  set R := cliffordCoordinateMulRight (n := n) c
  have hc : ckCoordinates (fun q => F q * c) = R ∘ ckCoordinates F := by
    funext q
    simp [R, cliffordCoordinateMulRight_apply, ckCoordinates]
  have hd : ContDiffAt ℝ ∞ (ckCoordinates (fun q => F q * c)) p := by
    rw [hc]
    exact R.contDiff.contDiffAt.comp p hF.1
  have hF1 : DifferentiableAt ℝ (ckCoordinates F) p := hF.1.differentiableAt (by simp)
  refine ⟨hd, (euclideanCliffordCoordinateEquiv n).injective ?_⟩
  have hfd : fderiv ℝ (ckCoordinates fun q => F q * c) p =
      R.comp (fderiv ℝ (ckCoordinates F) p) := by
    rw [hc]
    exact (R.hasFDerivAt.comp p hF1.hasFDerivAt).fderiv
  have hcomm : ∀ j v, cliffordCoordinateMulι j (R v) = R (cliffordCoordinateMulι j v) := by
    intro j v
    simp [R, cliffordCoordinateMulRight_apply, cliffordCoordinateMulι, mul_assoc]
  have h0 := congrArg (euclideanCliffordCoordinateEquiv n) hF.2
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hF1, map_zero] at h0
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac (hd.differentiableAt (by simp)), map_zero, hfd]
  simp only [ContinuousLinearMap.comp_apply, hcomm, ← map_sum, ← map_add, h0, map_zero]

/-- A monogenic function is determined near a point by its germ. -/
theorem SmoothCKMonogenicAt.congr_of_eventuallyEq
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : SmoothCKMonogenicAt F p) (h : F =ᶠ[𝓝 p] G) : SmoothCKMonogenicAt G p := by
  refine ⟨hF.1.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [h] with q hq
    simp [ckCoordinates, hq]
  · rw [← smoothCKDirac_congr_of_eventuallyEq h]
    exact hF.2

/-! ## The terms `Q_k(x₀ − t₀, x) c` -/

/-- `P(b) ≥ b!`, `n ≥ 1`: each factor `κ(i + 1)` is `i + 1` or `i + n`. -/
theorem factorial_le_appellDenominator (hn : n ≠ 0) (b : ℕ) :
    (b.factorial : ℝ) ≤ appellDenominator n b := by
  induction b with
  | zero => simp [appellDenominator]
  | succ b ih =>
    have hκ : ((b : ℝ) + 1) ≤ positionPowerDiracConstant n 0 (b + 1) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      unfold positionPowerDiracConstant
      split_ifs <;> push_cast <;> linarith
    rw [appellDenominator, Finset.prod_range_succ, ← appellDenominator, Nat.factorial_succ,
      Nat.cast_mul, mul_comm]
    push_cast
    exact mul_le_mul ih hκ (by positivity) ((Nat.cast_nonneg _).trans ih)

/-- The coefficients of `Q_k` are at most the binomial coefficients. -/
theorem appellCoeff_le_choose (hn : n ≠ 0) {k j : ℕ} (hj : j ≤ k) :
    appellCoeff n k j (k - j) ≤ k.choose j := by
  rw [appellCoeff, ite_eq_left (by omega), Nat.cast_choose ℝ hj]
  have h1 : (0 : ℝ) < j.factorial := by positivity
  have h2 : (0 : ℝ) < (k - j).factorial := by positivity
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (factorial_le_appellDenominator hn _) h1.le)

theorem appellCoeff_nonneg (k j : ℕ) : 0 ≤ appellCoeff n k j (k - j) := by
  unfold appellCoeff
  split_ifs
  · refine div_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    exact Finset.prod_nonneg fun i _ => by
      have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
      unfold positionPowerDiracConstant; split_ifs <;> push_cast <;> linarith
  · exact le_rfl

theorem abs_apply_le_euclideanNorm (x : EuclideanPoint n) (i : Fin n) : |x i| ≤ euclideanNorm x :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
    (Finset.mem_univ i))

/-- `|x c| ≤ K |x| |c|` in coordinates. -/
theorem exists_norm_ι_mul_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ (x : EuclideanPoint n)
    (c : EuclideanCliffordAlgebra n),
    ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * c)‖ ≤ K * euclideanNorm x * ‖𝔈 c‖ := by
  refine ⟨1 + ∑ i, ‖cliffordCoordinateMulι (n := n) i‖, le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => norm_nonneg _), fun x c => ?_⟩
  have hx : CliffordAlgebra.ι (euclideanQuadraticForm n) x =
      ∑ i, x i • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
    have hxs : x = ∑ i, x i • standardBasisVector i := by
      funext j
      simp [standardBasisVector, Pi.single_apply]
    conv_lhs => rw [hxs]
    simp only [map_sum, map_smul]
  have hterm : ∀ i,
      𝔈 (x i • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * c) =
      x i • cliffordCoordinateMulι i (𝔈 c) := fun i => by
    rw [smul_mul_assoc, map_smul]
    congr 1
    change _ = 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
      (𝔈).symm (𝔈 c))
    rw [LinearEquiv.symm_apply_apply]
  rw [hx, Finset.sum_mul, map_sum]
  simp only [hterm]
  refine (norm_sum_le _ _).trans ?_
  have hx0 := euclideanNorm_nonneg x
  calc ∑ i, ‖x i • cliffordCoordinateMulι i (𝔈 c)‖
      ≤ ∑ i, euclideanNorm x * (‖cliffordCoordinateMulι (n := n) i‖ * ‖𝔈 c‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (abs_apply_le_euclideanNorm x i) ((cliffordCoordinateMulι i).le_opNorm _)
          (norm_nonneg _) hx0
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        have := mul_nonneg hx0 (norm_nonneg (𝔈 c))
        nlinarith [norm_nonneg (𝔈 c), Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          norm_nonneg (cliffordCoordinateMulι (n := n) i)]

/-- `|xᵇ c| ≤ K |x|ᵇ |c|` in coordinates. -/
theorem norm_ι_pow_mul_le {K : ℝ} (hK : 1 ≤ K)
    (hKx : ∀ (x : EuclideanPoint n) (c : EuclideanCliffordAlgebra n),
      ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * c)‖ ≤ K * euclideanNorm x * ‖𝔈 c‖)
    (x : EuclideanPoint n) (c : EuclideanCliffordAlgebra n) (b : ℕ) :
    ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ b * c)‖ ≤
      K * euclideanNorm x ^ b * ‖𝔈 c‖ := by
  have hsq : euclideanSqNorm x = euclideanNorm x ^ 2 := (sq_euclideanNorm x).symm
  have hx0 := euclideanNorm_nonneg x
  rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
  · rw [ι_pow_even, smul_mul_assoc, one_mul, map_smul, norm_smul, Real.norm_eq_abs, hsq, abs_pow,
      abs_neg, abs_pow, abs_of_nonneg hx0, ← pow_mul]
    have := mul_nonneg (pow_nonneg hx0 (2 * j)) (norm_nonneg (𝔈 c))
    nlinarith
  · rw [ι_pow_odd, smul_mul_assoc, map_smul, norm_smul, Real.norm_eq_abs, hsq, abs_pow, abs_neg,
      abs_pow, abs_of_nonneg hx0]
    calc (euclideanNorm x ^ 2) ^ j * ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * c)‖
        ≤ (euclideanNorm x ^ 2) ^ j * (K * euclideanNorm x * ‖𝔈 c‖) :=
          mul_le_mul_of_nonneg_left (hKx x c) (by positivity)
      _ = _ := by ring

/-- The term `Q_k(x₀ − t₀, x) c` of the generalized CK extension of `∑ₖ (x₀ − t₀)ᵏ cₖ`. -/
def generalizedCKTerm (t₀ : ℝ) (c : EuclideanCliffordAlgebra n) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  ckRealize n (ckAppellPolynomial n k) (p.1 - t₀, p.2) * c

/-- `Q_k(x₀ − t₀, x) c` is monogenic on `ℝ^{n+1}`, `n ≥ 1`. -/
theorem smoothCKMonogenicAt_generalizedCKTerm (hn : n ≠ 0) (t₀ : ℝ)
    (c : EuclideanCliffordAlgebra n) (k : ℕ)
    (p : ℝ × EuclideanPoint n) : SmoothCKMonogenicAt (generalizedCKTerm t₀ c k) p := by
  have hQ : SmoothCKMonogenicOnNhd (ckRealize n (ckAppellPolynomial n k)) Set.univ :=
    (smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2
      (mem_ckMonogenicSubmodule.2 (ckDirac_ckAppellPolynomial hn k))
  have h := ((hQ (p - (t₀, 0)) trivial).comp_sub (a := (t₀, 0))).mul_const c
  convert h using 2 with q
  rw [generalizedCKTerm, show q - ((t₀, 0) : ℝ × EuclideanPoint n) = (q.1 - t₀, q.2) from
    Prod.ext rfl (sub_zero _)]

/-- `Q_k(x₀ − t₀, x) c` on the axis: `(x₀ − t₀)ᵏ c`. -/
theorem generalizedCKTerm_axis (t₀ : ℝ) (c : EuclideanCliffordAlgebra n) (k : ℕ) (t : ℝ) :
    generalizedCKTerm t₀ c k (t, 0) = (t - t₀) ^ k • c := by
  rw [generalizedCKTerm, ckRealize_ckAppellPolynomial_axis, smul_mul_assoc, one_mul]

/-- **`|Q_k(x₀ − t₀, x) c| ≤ K (|x₀ − t₀| + |x|)ᵏ |c|`** in coordinates, `n ≥ 1`. -/
theorem norm_generalizedCKTerm_le (hn : n ≠ 0) {K : ℝ} (hK : 1 ≤ K)
    (hKx : ∀ (x : EuclideanPoint n) (c : EuclideanCliffordAlgebra n),
      ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * c)‖ ≤ K * euclideanNorm x * ‖𝔈 c‖)
    (t₀ : ℝ) (c : EuclideanCliffordAlgebra n) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (generalizedCKTerm t₀ c k p)‖ ≤ K * ‖𝔈 c‖ * (|p.1 - t₀| + euclideanNorm p.2) ^ k := by
  set t := p.1 - t₀
  set x := p.2
  have hQ : ckRealize n (ckAppellPolynomial n k) (t, x) = ∑ j ∈ Finset.range (k + 1),
      appellCoeff n k j (k - j) •
        (t ^ j • CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ (k - j)) := by
    rw [ckAppellPolynomial, ckAxialSum_antidiagonal k _ fun a b h => by simp [appellCoeff, h],
      map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, ckRealize_ckAxialMonomial]
  rw [generalizedCKTerm, hQ, Finset.sum_mul, map_sum, add_pow, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (appellCoeff_nonneg k j), abs_pow]
  have h1 := norm_ι_pow_mul_le hK hKx x c (k - j)
  have h2 := appellCoeff_le_choose hn hjk
  have h3 := appellCoeff_nonneg (n := n) k j
  have h4 : 0 ≤ |t| ^ j := by positivity
  have h5 : 0 ≤ K * euclideanNorm x ^ (k - j) * ‖𝔈 c‖ :=
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (euclideanNorm_nonneg x) _)) (norm_nonneg _)
  calc appellCoeff n k j (k - j) * (|t| ^ j *
        ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ (k - j) * c)‖)
      ≤ (k.choose j : ℝ) * (|t| ^ j * (K * euclideanNorm x ^ (k - j) * ‖𝔈 c‖)) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 h4) (mul_nonneg h4 (norm_nonneg _))
          (by positivity)
    _ = _ := by ring

/-! ## The series -/

/-- **The generalized CK extension of `∑ₖ (x₀ − t₀)ᵏ cₖ`**: `∑ₖ Q_k(x₀ − t₀, x) cₖ`, summed in
coordinates. -/
def generalizedCKSeries (t₀ : ℝ) (c : ℕ → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (∑' k, 𝔈 (generalizedCKTerm t₀ (c k) k p))

/-- **On the axis the generalized CK extension is `f₀`**: `∑ₖ (x₀ − t₀)ᵏ cₖ`. -/
theorem generalizedCKSeries_axis (t₀ : ℝ) (c : ℕ → EuclideanCliffordAlgebra n) (t : ℝ) :
    generalizedCKSeries t₀ c (t, 0) = (𝔈).symm (∑' k, (t - t₀) ^ k • 𝔈 (c k)) := by
  simp only [generalizedCKSeries, generalizedCKTerm_axis, map_smul]

/-- **The generalized CK extension** [DDG23, Theorem 2.10, p. 7], existence, `n ≥ 1`: if
`∑ₖ ‖cₖ‖ rᵏ` converges for every `r < R`, then `∑ₖ Q_k(x₀ − t₀, x) cₖ` converges and is monogenic
on `|x₀ − t₀| + |x| < R`, and is `∑ₖ (x₀ − t₀)ᵏ cₖ` on the axis (`generalizedCKSeries_axis`). For
`R = ∞` it is monogenic on `ℝ^{n+1}`. -/
theorem smoothCKMonogenicOnNhd_generalizedCKSeries (hn : n ≠ 0) (t₀ : ℝ) {R : ℝ≥0∞}
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k => ‖𝔈 (c k)‖ * (r : ℝ) ^ k) :
    SmoothCKMonogenicOnNhd (generalizedCKSeries t₀ c)
      {p | ENNReal.ofReal (|p.1 - t₀| + euclideanNorm p.2) < R} := by
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  set ρ : ℝ × EuclideanPoint n → ℝ := fun p => |p.1 - t₀| + euclideanNorm p.2
  have hρ : Continuous ρ :=
    ((continuous_fst.sub continuous_const).abs).add (continuous_euclideanNorm.comp continuous_snd)
  have hρ0 : ∀ p, 0 ≤ ρ p := fun p => add_nonneg (abs_nonneg _) (euclideanNorm_nonneg _)
  set S : ℝ≥0 → Set (ℝ × EuclideanPoint n) := fun r => {p | ρ p < r}
  have hΩ : {p | ENNReal.ofReal (ρ p) < R} = ⋃ r ∈ {r : ℝ≥0 | (r : ℝ≥0∞) < R}, S r := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, S]
    constructor
    · intro h
      obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
      refine ⟨r, h2, ?_⟩
      rw [ENNReal.ofReal, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
        Real.coe_toNNReal _ (hρ0 p)] at h1
      exact h1
    · rintro ⟨r, hr, hp⟩
      refine lt_of_le_of_lt ?_ hr
      rw [ENNReal.ofReal, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (hρ0 p)]
      exact hp.le
  have hSo : ∀ r, IsOpen (S r) := fun r => isOpen_lt hρ continuous_const
  have hopen : IsOpen {p | ENNReal.ofReal (ρ p) < R} := by
    rw [hΩ]; exact isOpen_biUnion fun r _ => hSo r
  refine (smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum (Nat.one_le_iff_ne_zero.mpr hn)
    hopen (fun k p _ => smoothCKMonogenicAt_generalizedCKTerm hn t₀ (c k) k p) ?_).1
  rw [hΩ]
  refine tendstoLocallyUniformlyOn_biUnion (fun r _ => hSo r) fun r hr => ?_
  have hT := tendstoUniformlyOn_tsum_nat ((hc r hr).mul_left K)
    (f := fun k p => 𝔈 (generalizedCKTerm t₀ (c k) k p)) (s := S r) fun k p hp => by
      refine (norm_generalizedCKTerm_le hn hK hKx t₀ (c k) k p).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hρ0 p) (le_of_lt hp) k) (norm_nonneg _)) (by linarith)
  refine hT.tendstoLocallyUniformlyOn.congr_right ?_ |>.congr ?_
  · intro p _
    simp [ckCoordinates, generalizedCKSeries]
  · intro N p _
    simp [ckCoordinates, map_sum]

/-- **The generalized CK extension of an entire series is monogenic on `ℝ^{n+1}`**, `n ≥ 1`: if
`∑ₖ ‖cₖ‖ rᵏ` converges for every `r`. -/
theorem smoothCKMonogenicOnNhd_univ_generalizedCKSeries (hn : n ≠ 0) (t₀ : ℝ)
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r : ℝ≥0, Summable fun k => ‖𝔈 (c k)‖ * (r : ℝ) ^ k) :
    SmoothCKMonogenicOnNhd (generalizedCKSeries t₀ c) Set.univ := by
  simpa using smoothCKMonogenicOnNhd_generalizedCKSeries hn t₀ (R := ⊤) fun r _ => hc r

/-- **Every real-analytic function on the axis has a monogenic extension** [DDG23, Theorem 2.10,
p. 7], `n ≥ 1`: if `f₀` has the power series `P` on `|x₀ − t₀| < R`, then a monogenic function on
`|x₀ − t₀| + |x| < R` is `f₀` there on the axis: `GCK[f₀] = ∑ₖ Q_k(x₀ − t₀, x) Pₖ`. -/
theorem exists_smoothCKMonogenicOnNhd_eq_of_hasFPowerSeriesOnBall (hn : n ≠ 0)
    {f₀ : ℝ → EuclideanCliffordCoordinates n}
    {P : FormalMultilinearSeries ℝ ℝ (EuclideanCliffordCoordinates n)}
    {t₀ : ℝ} {R : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f₀ P t₀ R) :
    ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd F {p | ENNReal.ofReal (|p.1 - t₀| + euclideanNorm p.2) < R} ∧
        ∀ t, ENNReal.ofReal |t - t₀| < R → 𝔈 (F (t, 0)) = f₀ t := by
  refine ⟨generalizedCKSeries t₀ fun k => (𝔈).symm (P.coeff k),
      smoothCKMonogenicOnNhd_generalizedCKSeries hn t₀
    fun r hr => ?_, fun t ht => ?_⟩
  · simpa [← FormalMultilinearSeries.norm_apply_eq_norm_coef] using
      P.summable_norm_mul_pow (hr.trans_le hf.r_le)
  · rw [generalizedCKSeries_axis, LinearEquiv.apply_symm_apply]
    have hy : t - t₀ ∈ Metric.eball (0 : ℝ) R := by
      rw [Metric.mem_eball, edist_zero_right, ← Real.norm_eq_abs, ← ofReal_norm] at *
      assumption
    have h := hf.hasSum hy
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, add_sub_cancel] at h
    simpa [LinearEquiv.apply_symm_apply] using h.tsum_eq

end CliffordAnalysis
