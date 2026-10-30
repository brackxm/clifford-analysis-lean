/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GeneralizedCKExtension
public import CliffordAnalysis.CK.PositionPowerExtension
public import CliffordAnalysis.Axial.CKFischerOrthogonality
public import CliffordAnalysis.Smooth.Rodrigues
public import CliffordAnalysis.Spherical.HermiteCompleteness

/-!
# Abel's lemma: the CK extension of `F(x) Pₖ(x)` for a power series `F` in `x`

[DSS92, III.2.2, Theorem 2.2.4 (Abel's Lemma), p. 316]. For `Pₖ` homogeneous monogenic of degree
`k` and a real power series `F(x) = ∑ₛ cₛ xˢ` in the vector variable `x`, the CK extension of
`F(x) Pₖ(x)` is the series of the CK extensions of `xˢ Pₖ` (`CK/PositionPowerExtension.lean`):

`CK(F Pₖ)(x₀, x) = ∑ₛ cₛ CK(xˢ Pₖ)(x₀, x)`   (`abelSeries`).

`CK(xˢ Pₖ) = ∑ⱼ (∏_{i<j} κ(s − i))/j! x₀ʲ x^{s−j} Pₖ` with `κ(t) ≤ t + 2k + n − 1`, so its
coefficients are at most `C(s + c, j) ≤ (s + c)^c C(s, j)`, `c = 2k + n − 1`
(`abelCoeff_le`), and `|CK(xˢ Pₖ)(x₀, x)| ≤ K (s + c)^c (|x₀| + |x|)ˢ |Pₖ(x)|`
(`norm_abelTerm_le`). Hence, for `n ≥ 1`, if `∑ₛ |cₛ| rˢ` converges for every `r < R`, the series
converges and is monogenic on `|x₀| + |x| < R` (`smoothCKMonogenicOnNhd_abelSeries`), is
`F(x) Pₖ(x)` on `x₀ = 0` (`abelSeries_zero_fst`), and is the only monogenic function there with
these values (`eqOn_abelSeries`).

The source takes `R = 1`, complex `cₛ` and the unit ball of `ℝ^{m+1}`, through the Gegenbauer
bound `|C_s^ν(t)| ≤ Γ(2ν + s)/(s! Γ(2ν))`; here `cₛ` are real (complex ones coordinatewise) and the
domain is the axially symmetric `|x₀| + |x| < R` inside that ball.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The coefficients -/

/-- The coefficient `(∏_{i<j} κ(s − i))/j!` of `x₀ʲ x^{s−j} Pₖ` in `CK(xˢ Pₖ)`. -/
def abelCoeff (n k s j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range j, positionPowerDiracConstant n k (s - i)) / (j.factorial : ℝ)

theorem positionPowerDiracConstant_le (hn : n ≠ 0) (k t : ℕ) :
    positionPowerDiracConstant n k t ≤ ((t + (2 * k + n - 1) : ℕ) : ℝ) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h1 : 1 ≤ 2 * k + n := by omega
  unfold positionPowerDiracConstant
  split_ifs
  · push_cast [Nat.cast_sub h1]; linarith
  · push_cast [Nat.cast_sub h1]; linarith

theorem abelCoeff_nonneg (k s j : ℕ) : 0 ≤ abelCoeff n k s j :=
  div_nonneg (Finset.prod_nonneg fun _ _ => positionPowerDiracConstant_nonneg _ _ _)
    (by positivity)

/-- **`(∏_{i<j} κ(s − i))/j! ≤ (s + c)^c C(s, j)`**, `c = 2k + n − 1`, for `j ≤ s`. -/
theorem abelCoeff_le (hn : n ≠ 0) (k : ℕ) {s j : ℕ} (hj : j ≤ s) :
    abelCoeff n k s j ≤ ((s + (2 * k + n - 1) : ℕ) : ℝ) ^ (2 * k + n - 1) * s.choose j := by
  set c := 2 * k + n - 1
  -- the product is at most the falling factorial `(s + c)ᵢ`
  have hprod : ∏ i ∈ Finset.range j, positionPowerDiracConstant n k (s - i) ≤
      ((s + c).descFactorial j : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => positionPowerDiracConstant_nonneg _ _ _) fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    refine (positionPowerDiracConstant_le hn k (s - i)).trans (le_of_eq ?_)
    congr 1
    omega
  have hchoose : ((s + c).choose j : ℝ) ≤ ((s + c).choose s : ℝ) * s.choose j := by
    have h := Nat.choose_mul (n := s + c) (k := s) (s := j) hj
    have h1 : 1 ≤ (s + c - j).choose (s - j) := Nat.choose_pos (by omega)
    have : (s + c).choose j ≤ (s + c).choose s * s.choose j := by
      rw [h]; exact Nat.le_mul_of_pos_right _ h1
    exact_mod_cast this
  have hsc : ((s + c).choose s : ℝ) ≤ ((s + c : ℕ) : ℝ) ^ c := by
    rw [show s + c = s + c from rfl, Nat.choose_symm_add]
    refine (Nat.choose_le_pow_div (α := ℝ) c (s + c)).trans ?_
    exact div_le_self (by positivity)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero c))
  calc abelCoeff n k s j ≤ ((s + c).descFactorial j : ℝ) / j.factorial :=
        div_le_div_of_nonneg_right hprod (by positivity)
    _ = (s + c).choose j := by
        rw [Nat.choose_eq_descFactorial_div_factorial,
          Nat.cast_div (Nat.factorial_dvd_descFactorial _ _)
          (by positivity)]
    _ ≤ ((s + c).choose s : ℝ) * s.choose j := hchoose
    _ ≤ _ := mul_le_mul_of_nonneg_right hsc (by positivity)

/-! ## The terms `CK(xˢ Pₖ)` -/

/-- `CK(xˢ M)`, realized. -/
def abelTerm (M : CliffordPolynomial n) (s : ℕ) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  ckRealize n (ckExtension (polynomialPositionPower s M))

theorem abelTerm_eq {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (s : ℕ) (p : ℝ × EuclideanPoint n) :
    abelTerm M s p = ∑ j ∈ Finset.range (s + 1), abelCoeff n k s j •
      (p.1 ^ j • (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ (s - j) *
        cliffordPolynomialRealize n M p.2)) := by
  rw [abelTerm, ckExtension_polynomialPositionPower hM hmono, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, ckRealize_ckScalarPolynomialMul_X_none_pow, ckRealize_ckBoundaryLift,
    cliffordPolynomialRealize_polynomialPositionPower, abelCoeff]

theorem smoothCKMonogenicOnNhd_abelTerm (M : CliffordPolynomial n) (s : ℕ) :
    SmoothCKMonogenicOnNhd (abelTerm M s) Set.univ :=
  (smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2
    (mem_ckMonogenicSubmodule.2 (ckDirac_ckExtension _))

theorem abelTerm_zero_fst (M : CliffordPolynomial n) (s : ℕ) (x : EuclideanPoint n) :
    abelTerm M s (0, x) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ s * cliffordPolynomialRealize n M x := by
  rw [abelTerm, ckRealize_zero_fst, ckBoundaryEval_ckExtension,
    cliffordPolynomialRealize_polynomialPositionPower]

/-- **`|CK(xˢ Pₖ)(x₀, x)| ≤ K (s + c)^c (|x₀| + |x|)ˢ |Pₖ(x)|`** in coordinates, `n ≥ 1`. -/
theorem norm_abelTerm_le (hn : n ≠ 0) {K : ℝ} (hK : 1 ≤ K)
    (hKx : ∀ (x : EuclideanPoint n) (c : EuclideanCliffordAlgebra n),
      ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * c)‖ ≤ K * euclideanNorm x * ‖𝔈 c‖)
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (s : ℕ) (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (abelTerm M s p)‖ ≤ K * ((s + (2 * k + n - 1) : ℕ) : ℝ) ^ (2 * k + n - 1) *
      (|p.1| + euclideanNorm p.2) ^ s * ‖𝔈 (cliffordPolynomialRealize n M p.2)‖ := by
  set C := ((s + (2 * k + n - 1) : ℕ) : ℝ) ^ (2 * k + n - 1)
  set v := cliffordPolynomialRealize n M p.2
  have hC : 0 ≤ C := by positivity
  rw [abelTerm_eq hM hmono, map_sum, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (abelCoeff_nonneg k s j), abs_pow]
  have h1 := norm_ι_pow_mul_le hK hKx p.2 v (s - j)
  have h2 := abelCoeff_le hn k hjs
  have h4 : 0 ≤ |p.1| ^ j := by positivity
  calc abelCoeff n k s j * (|p.1| ^ j *
        ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ (s - j) * v)‖)
      ≤ (C * s.choose j) * (|p.1| ^ j * (K * euclideanNorm p.2 ^ (s - j) * ‖𝔈 v‖)) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 h4) (mul_nonneg h4 (norm_nonneg _))
          (by positivity)
    _ = _ := by ring

/-! ## The series -/

/-- **The CK extension of `F(x) M(x)`, `F(x) = ∑ₛ cₛ xˢ`**: `∑ₛ cₛ CK(xˢ M)`, summed in
coordinates. -/
def abelSeries (M : CliffordPolynomial n) (c : ℕ → ℝ) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (∑' s, c s • 𝔈 (abelTerm M s p))

/-- **On `x₀ = 0` the series is `F(x) M(x)`**: `∑ₛ cₛ xˢ M(x)`. -/
theorem abelSeries_zero_fst (M : CliffordPolynomial n) (c : ℕ → ℝ) (x : EuclideanPoint n) :
    abelSeries M c (0, x) =
      (𝔈).symm (∑' s, c s • 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ s *
        cliffordPolynomialRealize n M x)) := by
  simp only [abelSeries, abelTerm_zero_fst]

/-- A polynomial factor does not change the radius: `∑ₛ (s + c)^c |aₛ| ρˢ < ∞` for `0 < ρ < r` when
`∑ₛ |aₛ| rˢ < ∞`. -/
theorem summable_pow_mul_of_lt {a : ℕ → ℝ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (ha : Summable fun s => |a s| * r ^ s) (c : ℕ) :
    Summable fun s => ((s + c : ℕ) : ℝ) ^ c * (|a s| * ρ ^ s) := by
  have hr : 0 < r := hρ.trans hρr
  set q := ρ / r
  have hq0 : 0 < q := div_pos hρ hr
  have hq1 : q < 1 := (div_lt_one hr).2 hρr
  obtain ⟨B, hB⟩ : ∃ B, ∀ s, |a s| * r ^ s ≤ B :=
    ⟨_, fun s => ha.le_tsum s fun t _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _)⟩
  have hg0 : Summable fun m : ℕ => (m : ℝ) ^ c * q ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one c (by rwa [Real.norm_eq_abs, abs_of_pos hq0])
  have hg : Summable fun s : ℕ => ((s + c : ℕ) : ℝ) ^ c * q ^ (s + c) :=
    hg0.comp_injective (add_left_injective c)
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_)
    ((hg.mul_left (B * (q ^ c)⁻¹)))
  have hqs : ρ ^ s = q ^ s * r ^ s := by rw [div_pow, div_mul_cancel₀ _ (pow_pos hr s).ne']
  have hqc : 0 < q ^ c := pow_pos hq0 c
  calc ((s + c : ℕ) : ℝ) ^ c * (|a s| * ρ ^ s)
      = ((s + c : ℕ) : ℝ) ^ c * q ^ s * (|a s| * r ^ s) := by rw [hqs]; ring
    _ ≤ ((s + c : ℕ) : ℝ) ^ c * q ^ s * B :=
        mul_le_mul_of_nonneg_left (hB s) (by positivity)
    _ = B * (q ^ c)⁻¹ * (((s + c : ℕ) : ℝ) ^ c * q ^ (s + c)) := by
        rw [pow_add]; field_simp

theorem convex_abelDomain (R : ℝ) :
    Convex ℝ {p : ℝ × EuclideanPoint n | |p.1| + euclideanNorm p.2 < R} := by
  have hf : ConvexOn ℝ Set.univ fun p : ℝ × EuclideanPoint n =>
      ‖p.1‖ + ‖(euclideanSpaceEquiv n).symm p.2‖ :=
    ((convexOn_norm convex_univ).comp_linearMap (LinearMap.fst ℝ ℝ (EuclideanPoint n))).add
      ((convexOn_norm convex_univ).comp_linearMap
        ((euclideanSpaceEquiv n).symm.toLinearEquiv.toLinearMap ∘ₗ
          LinearMap.snd ℝ ℝ (EuclideanPoint n)))
  convert hf.convex_lt R using 1
  ext p
  simp [Real.norm_eq_abs, norm_euclideanSpaceEquiv_symm]

/-- **Abel's lemma** [DSS92, III.2.2, Theorem 2.2.4, p. 316], `n ≥ 1`: for `M` homogeneous
monogenic and `∑ₛ |cₛ| rˢ < ∞` whenever `r < R`, the series `∑ₛ cₛ CK(xˢ M)` converges and is
monogenic on `|x₀| + |x| < R`; on `x₀ = 0` it is `∑ₛ cₛ xˢ M(x)` (`abelSeries_zero_fst`). -/
theorem smoothCKMonogenicOnNhd_abelSeries (hn : n ≠ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) {R : ℝ} {c : ℕ → ℝ}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun s => |c s| * r ^ s) :
    SmoothCKMonogenicOnNhd (abelSeries M c) {p | |p.1| + euclideanNorm p.2 < R} := by
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  set ρ : ℝ × EuclideanPoint n → ℝ := fun p => |p.1| + euclideanNorm p.2
  have hρ : Continuous ρ :=
    continuous_fst.abs.add (continuous_euclideanNorm.comp continuous_snd)
  have hρ0 : ∀ p, 0 ≤ ρ p := fun p => add_nonneg (abs_nonneg _) (euclideanNorm_nonneg _)
  set S : ℝ → Set (ℝ × EuclideanPoint n) := fun r => {p | ρ p < r}
  have hΩ : {p : ℝ × EuclideanPoint n | ρ p < R} = ⋃ r ∈ Set.Ioo (0 : ℝ) R, S r := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ioo, exists_prop, S]
    constructor
    · intro h
      exact ⟨(ρ p + R) / 2, ⟨by linarith [hρ0 p], by linarith⟩, by linarith⟩
    · rintro ⟨r, ⟨-, hr⟩, hp⟩
      exact hp.trans hr
  have hSo : ∀ r, IsOpen (S r) := fun r => isOpen_lt hρ continuous_const
  have hopen : IsOpen {p : ℝ × EuclideanPoint n | ρ p < R} := by
    rw [hΩ]; exact isOpen_biUnion fun r _ => hSo r
  have hMc : Continuous fun x => 𝔈 (cliffordPolynomialRealize n M x) :=
    (cliffordPolynomialRealize_smooth M).continuous
  refine (smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum (Nat.one_le_iff_ne_zero.mpr hn)
    hopen (F := fun s => ckRealize n (c s • ckExtension (polynomialPositionPower s M)))
    (fun s p _ => (smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2
      (Submodule.smul_mem _ _ (mem_ckMonogenicSubmodule.2 (ckDirac_ckExtension _))) p trivial) ?_).1
  rw [hΩ]
  refine tendstoLocallyUniformlyOn_biUnion (fun r _ => hSo r) fun r hr => ?_
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanPoint n) r).exists_bound_of_continuousOn
    hMc.continuousOn
  have hsum := summable_pow_mul_of_lt hr.1 (show r < (r + R) / 2 by linarith [hr.2])
    (hc _ (by linarith [hr.1, hr.2]) (by linarith [hr.2])) (2 * k + n - 1)
  have hT := tendstoUniformlyOn_tsum_nat ((hsum.mul_left (K * B)))
    (f := fun s p => c s • 𝔈 (abelTerm M s p)) (s := S r) fun s p hp => by
      have hp' : ρ p < r := hp
      have hx : p.2 ∈ Metric.closedBall (0 : EuclideanPoint n) r := by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.1.le]
        intro i
        rw [Real.norm_eq_abs]
        exact (abs_apply_le_euclideanNorm p.2 i).trans (by linarith [abs_nonneg p.1])
      have h1 := norm_abelTerm_le hn hK hKx hM hmono s p
      have hB' := hB _ hx
      rw [norm_smul, Real.norm_eq_abs]
      have hρs : (|p.1| + euclideanNorm p.2) ^ s ≤ r ^ s :=
        pow_le_pow_left₀ (hρ0 p) hp'.le s
      calc |c s| * ‖𝔈 (abelTerm M s p)‖
          ≤ |c s| * (K * ((s + (2 * k + n - 1) : ℕ) : ℝ) ^ (2 * k + n - 1) *
              (|p.1| + euclideanNorm p.2) ^ s * ‖𝔈 (cliffordPolynomialRealize n M p.2)‖) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ |c s| * (K * ((s + (2 * k + n - 1) : ℕ) : ℝ) ^ (2 * k + n - 1) * r ^ s * B) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hKC : 0 ≤ K * ((s + (2 * k + n - 1) : ℕ) : ℝ) ^ (2 * k + n - 1) :=
              mul_nonneg (by linarith) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hρs hKC) hB' (norm_nonneg _)
              (mul_nonneg hKC (pow_nonneg hr.1.le _))
        _ = K * B * (((s + (2 * k + n - 1) : ℕ) : ℝ) ^ (2 * k + n - 1) * (|c s| * r ^ s)) := by ring
  refine hT.tendstoLocallyUniformlyOn.congr_right ?_ |>.congr ?_
  · intro p _
    simp [ckCoordinates, abelSeries]
  · intro N p _
    simp [ckCoordinates, map_sum, abelTerm]

/-- **The CK extension of `F(x) M(x)` is unique** on `|x₀| + |x| < R`, `n ≥ 1`: a monogenic function
there that is `∑ₛ cₛ xˢ M(x)` on `x₀ = 0` is `∑ₛ cₛ CK(xˢ M)`. -/
theorem eqOn_abelSeries (hn : n ≠ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) {R : ℝ} (hR : 0 < R)
    {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ r → r < R → Summable fun s => |c s| * r ^ s)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G {p | |p.1| + euclideanNorm p.2 < R})
    (h0 : ∀ x : EuclideanPoint n, euclideanNorm x < R → G (0, x) = (𝔈).symm (∑' s, c s •
      𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ s * cliffordPolynomialRealize n M x))) :
    Set.EqOn (abelSeries M c) G {p | |p.1| + euclideanNorm p.2 < R} := by
  have hopen : IsOpen {p : ℝ × EuclideanPoint n | |p.1| + euclideanNorm p.2 < R} :=
    isOpen_lt (continuous_fst.abs.add (continuous_euclideanNorm.comp continuous_snd))
      continuous_const
  refine eqOn_of_smoothCKMonogenicOnNhd (Nat.one_le_iff_ne_zero.mpr hn) hopen
    (convex_abelDomain R).isPreconnected (smoothCKMonogenicOnNhd_abelSeries hn hM hmono hc) hG hopen
    subset_rfl (p₀ := (0, 0)) (by simp [euclideanNorm, euclideanNormSq, hR]) rfl ?_
  intro p hp hp0
  obtain ⟨t, x⟩ := p
  simp only at hp0
  subst hp0
  have hx : euclideanNorm x < R := by simpa using hp
  rw [abelSeries_zero_fst, h0 x hx]

end CliffordAnalysis
