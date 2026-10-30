/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.AxialExponential
public import CliffordAnalysis.CK.Sommen
public import CliffordAnalysis.CKSmooth.GeneralizedCKBessel
public import CliffordAnalysis.CKSmooth.GeneralizedTaylorFunction
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Bessel forms: generalized Taylor functions and axially exponential functions

The Bessel functions `J_ν` of `CKSmooth/GeneralizedCKBessel.lean` (`besselJ`) in two places of
DSS92.

**[DSS92, II.5.1, Theorem 5.1.1, pp. 265–267].** For `Pₖ` homogeneous monogenic of degree `k`
and `A₀(x₀) = ∑ₛ cₛ (x₀ − t₀)ˢ`, the generalized CK extension `f` of `A₀(x₀) Pₖ(x)`
(`generalizedTaylorFunctionSeries`, `CKSmooth/GeneralizedTaylorFunction.lean`) is the source's
series `∑ₗ xˡ Pₖ(x) Aₗ(x₀)`, `Aₗ = A₀⁽ˡ⁾/Pₖ(l)`
(`summable_generalizedTaylorFunctionAxisTerm_and_eq`), regrouped from the absolutely convergent
double series in the powers of `x₀ − t₀` and of `x`
(`summable_generalizedTaylorFunctionDouble_and_eq`). The denominators `Pₖ(l) = κₖ(1) ⋯ κₖ(l)`, the
source's `2l(2l − 2) ⋯ 2 (2l + 2k + p − 2) ⋯ (2k + p)` and
`(2l)(2l − 2) ⋯ 2 (2l + 2k + p) ⋯ (2k + p)`, are the denominators `P(l)` of weight `n + 2k`
(`positionPowerDiracConstant_eq_add_two_mul` of `CK/Sommen.lean`, `abelCoeff_add_mul`), so the Gamma
identities of `CKSmooth/GeneralizedCKBessel.lean` give, with `ν = k + n/2`, **the Bessel form** (p.
266)

`f(x₀, x) = Γ(ν)(|x|∂₀/2)^{−ν}[(|x|∂₀/2) J_{ν−1}(|x|∂₀) + (x∂₀/2) J_ν(|x|∂₀)](Pₖ(x) A₀(x₀))`

(`generalizedTaylorFunctionSeries_eq_bessel`), the operators read through the power series of the
two Bessel functions (`generalizedTaylorFunctionBesselEvenOp`,
`generalizedTaylorFunctionBesselOddOp`), and literally, the Bessel functions evaluated at
`z = |x| s`, for `A₀(x₀) = e^{s x₀}`, `s > 0` (`generalizedTaylorFunctionSeries_exp_eq_bessel`).

**[DSS92, III.2.4, p. 326].** The axially exponential function
`e^{x₀}(α(|x|²) − 2x α'(|x|²)) Pₖ(x)` of `Axial/AxialExponential.lean` has
`α(ρ²) = Γ(ν)(ρ/2)^{1−ν} J_{ν−1}(ρ)` and `−2α'(ρ²) = Γ(ν)(ρ/2)^{−ν} J_ν(ρ)/2`, `ν = k + n/2`
(`entirePowerSeries_axialExpCoeff_sq`, `neg_two_mul_entirePowerSeries_derivCoeffs_sq`, from
`axialExpCoeff_eq_generalizedCKEvenCoeff`), whence the source's
`Eₖ(x) = 2^{ν−1} Γ(ν) e^{x₀} ρ^{1−ν} (J_{ν−1}(ρ) + ω J_ν(ρ))`, `ρ = |x| > 0`, `ω = x/ρ`
(`axialExponential_eq_bessel`, `axialExponential_eq_besselJ`).

The source works in `ℝ^m = ℝ^p × ℝ^q` with `∂_x + ∂_y` and `√Δ_y`; here `q = 1`, in the
`(x₀, x)` model with `∂₀ + D`, the source's `p` being `n`, `√Δ_y` becoming `∂₀`, and `cₛ` real.
Its expansion on p. 267, `∑ₗ α^{2l}/(2^{2l} l! Γ(l + k + p/2)) = Γ(p/2)(α/2)^{−k−p/2+1}
J_{k+p/2−1}(α)`, lacks the sign `(−1)ˡ` on the left and has a spurious factor `Γ(p/2)` on the
right (`besselExpansion_coeff_ne_printed`); the theorem's formula on p. 266 is the corrected
identity, which is what is used here (`generalizedCKBesselEven_eq_tsum` of weight `n + 2k`). The uniqueness of the sequence `(Aₗ)`, the
convergence argument through Stirling's inequality, and the source's derivation of `Eₖ` from the
Vekua system and Bessel's equation are not formalized: `Eₖ` is identified through its series.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Real

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The denominators of degree `k` are those of weight `n + 2k` -/

/-- `κₖ(b + 1) ⋯ κₖ(a + b) · Pₖ(b) = Pₖ(a + b)`, `Pₖ(j) = κₖ(1) ⋯ κₖ(j)` written as the
denominator `P(j)` of weight `n + 2k`. -/
theorem prod_positionPowerDiracConstant_mul_appellDenominator (k a b : ℕ) :
    (∏ m ∈ Finset.range a, positionPowerDiracConstant n k (a + b - m)) *
      appellDenominator (n + 2 * k) b = appellDenominator (n + 2 * k) (a + b) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : appellDenominator (n + 2 * k) (a + 1 + b) = appellDenominator (n + 2 * k) (a + b) *
        positionPowerDiracConstant (n + 2 * k) 0 (a + b + 1) := by
      rw [show a + 1 + b = a + b + 1 by ring, appellDenominator, Finset.prod_range_succ,
        ← appellDenominator]
    rw [h1, ← ih, Finset.prod_range_succ', ← positionPowerDiracConstant_eq_add_two_mul n k]
    simp only [show ∀ m, a + 1 + b - (m + 1) = a + b - m from fun m => by omega,
      show a + 1 + b - 0 = a + b + 1 by omega]
    ring

/-- The coefficient of `x₀ᵃ xᵇ Pₖ` in `CK(x^{a+b} Pₖ)` is `Pₖ(a + b)/(a! Pₖ(b))`. -/
theorem abelCoeff_add_mul (k a b : ℕ) :
    abelCoeff n k (a + b) a * (a.factorial * appellDenominator (n + 2 * k) b) =
      appellDenominator (n + 2 * k) (a + b) := by
  rw [abelCoeff, ← prod_positionPowerDiracConstant_mul_appellDenominator k a b]
  have : (a.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The coefficient of `x₀ᵃ xᵇ Pₖ` in the series of `f`: `c_{a+b} (a + b)!/(a! Pₖ(b))`. -/
theorem generalizedTaylorFunctionCoeff_mul_abelCoeff (hn : n ≠ 0) (k : ℕ) (c : ℕ → ℝ) (a b : ℕ) :
    generalizedTaylorFunctionCoeff n k c (a + b) * abelCoeff n k (a + b) a =
      c (a + b) * ((a + b).descFactorial b : ℝ) / appellDenominator (n + 2 * k) b := by
  have hN : n + 2 * k ≠ 0 := by omega
  have hP := appellDenominator_ne_zero hN (a + b)
  have hPb := appellDenominator_ne_zero hN b
  have ha : (a.factorial : ℝ) ≠ 0 := by positivity
  have hs : ((a + b).factorial : ℝ) ≠ 0 := by positivity
  have h0 := abelCoeff_add_mul (n := n) k (a + b) 0
  rw [add_zero, show appellDenominator (n + 2 * k) 0 = 1 by simp [appellDenominator],
    mul_one] at h0
  have hss : abelCoeff n k (a + b) (a + b) =
      appellDenominator (n + 2 * k) (a + b) / (a + b).factorial := by
    rw [eq_div_iff hs]; exact h0
  have hsa : abelCoeff n k (a + b) a =
      appellDenominator (n + 2 * k) (a + b) / (a.factorial * appellDenominator (n + 2 * k) b) := by
    rw [eq_div_iff (mul_ne_zero ha hPb)]; exact abelCoeff_add_mul k a b
  have hd : (a.factorial : ℝ) * (a + b).descFactorial b = (a + b).factorial := by
    have := Nat.factorial_mul_descFactorial (show b ≤ a + b by omega)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  rw [generalizedTaylorFunctionCoeff, hss, hsa, ← hd]
  field_simp

/-! ## The series `∑ₗ xˡ Pₖ(x) Aₗ(x₀)` -/

/-- The double series of `f` in the powers of `x₀ − t₀` and of `x`:
`c_{a+b} (a + b)!/(a! Pₖ(b)) (x₀ − t₀)ᵃ xᵇ Pₖ(x)`, in coordinates. -/
def generalizedTaylorFunctionDouble (k : ℕ) (M : CliffordPolynomial n) (t₀ : ℝ) (c : ℕ → ℝ)
    (p : ℝ × EuclideanPoint n) (q : ℕ × ℕ) : EuclideanCliffordCoordinates n :=
  (c (q.1 + q.2) * ((q.1 + q.2).descFactorial q.2 : ℝ) / appellDenominator (n + 2 * k) q.2 *
    (p.1 - t₀) ^ q.1) •
      𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ q.2 * cliffordPolynomialRealize n M p.2)

/-- **The double series converges absolutely to `f`** on `|x₀ − t₀| + |x| < R`, `n ≥ 1`. -/
theorem summable_generalizedTaylorFunctionDouble_and_eq (hn : n ≠ 0) {k : ℕ}
    {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (t₀ : ℝ) {R : ℝ}
    {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ r → r < R → Summable fun s => |c s| * r ^ s)
    {p : ℝ × EuclideanPoint n} (hp : |p.1 - t₀| + euclideanNorm p.2 < R) :
    Summable (generalizedTaylorFunctionDouble k M t₀ c p) ∧
      𝔈 (generalizedTaylorFunctionSeries k M t₀ c p) = ∑' q,
          generalizedTaylorFunctionDouble k M t₀ c p q := by
  have hN : n + 2 * k ≠ 0 := by omega
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  set u := p.1 - t₀
  set x := p.2
  set X := CliffordAlgebra.ι (euclideanQuadraticForm n) x
  set v := cliffordPolynomialRealize n M x
  have hx0 := euclideanNorm_nonneg x
  set g := generalizedTaylorFunctionDouble k M t₀ c p
  set h : ℕ × ℕ → ℝ := fun q =>
    ((q.1 + q.2).choose q.1 : ℝ) * |u| ^ q.1 * (K * euclideanNorm x ^ q.2) * ‖𝔈 v‖ *
      |c (q.1 + q.2)|
  have hgh : ∀ q, ‖g q‖ ≤ h q := by
    rintro ⟨a, b⟩
    have hP := factorial_le_appellDenominator hN b
    have hb : (0 : ℝ) < b.factorial := by positivity
    have hPpos : 0 < appellDenominator (n + 2 * k) b := hb.trans_le hP
    have h1 : ((a + b).descFactorial b : ℝ) / appellDenominator (n + 2 * k) b ≤
        ((a + b).choose a : ℝ) := by
      rw [Nat.choose_symm_add, Nat.descFactorial_eq_factorial_mul_choose, div_le_iff₀ hPpos]
      push_cast
      rw [mul_comm]
      gcongr
    have h2 := norm_ι_pow_mul_le hK hKx x v b
    simp only [g, generalizedTaylorFunctionDouble, h, norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
        abs_pow,
      Nat.abs_cast, abs_of_pos hPpos]
    calc |c (a + b)| * ((a + b).descFactorial b : ℝ) / appellDenominator (n + 2 * k) b *
          |u| ^ a * ‖𝔈 (X ^ b * v)‖
        ≤ |c (a + b)| * ((a + b).choose a : ℝ) * |u| ^ a * (K * euclideanNorm x ^ b * ‖𝔈 v‖) := by
          rw [mul_div_assoc]
          gcongr
      _ = _ := by ring
  have hh0 : ∀ q, 0 ≤ h q := fun q => by
    simp only [h]; have := hK; positivity
  set e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hdiag : ∀ s, ∑ q ∈ Finset.antidiagonal s, h q =
      K * ‖𝔈 v‖ * |c s| * (|u| + euclideanNorm x) ^ s := by
    intro s
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have has : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [h, show a + (s - a) = s by omega]
    ring
  have hsums : Summable fun s => K * ‖𝔈 v‖ * |c s| * (|u| + euclideanNorm x) ^ s :=
    ((hc _ (by positivity) hp).mul_left (K * ‖𝔈 v‖)).congr fun s => by ring
  have hhs : Summable h := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg fun _ => hh0 _).2 ⟨fun s => Summable.of_finite, ?_⟩
    refine hsums.congr fun s => ?_
    rw [← hdiag s, ← Finset.tsum_subtype]
    rfl
  have hgs : Summable g := Summable.of_norm_bounded hhs hgh
  have hterm : ∀ s, generalizedTaylorFunctionCoeff n k c s • 𝔈 (abelTerm M s (u, x)) =
      ∑ q ∈ Finset.antidiagonal s, g q := by
    intro s
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, abelTerm_eq hM hmono, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have has : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have key := generalizedTaylorFunctionCoeff_mul_abelCoeff hn k c a (s - a)
    rw [show a + (s - a) = s by omega] at key
    simp only [g, generalizedTaylorFunctionDouble, show a + (s - a) = s by omega, map_smul,
        smul_smul]
    congr 1
    rw [← key]
    ring
  refine ⟨hgs, ?_⟩
  clear_value g
  calc 𝔈 (generalizedTaylorFunctionSeries k M t₀ c p) = ∑' s, ∑ q ∈ Finset.antidiagonal s, g q := by
        simp only [generalizedTaylorFunctionSeries, abelSeries, LinearEquiv.apply_symm_apply]
        exact tsum_congr hterm
    _ = ∑' q, g q := by
        have hS : Summable fun z : (Σ s : ℕ, Finset.antidiagonal s) => g (e z) :=
          (e.summable_iff).2 hgs
        have hfin : ∀ s, Summable fun q : Finset.antidiagonal s => g (e ⟨s, q⟩) :=
          fun s => (Finset.antidiagonal s).summable g
        rw [← e.tsum_eq g, Summable.tsum_sigma' hfin hS]
        refine tsum_congr fun s => ?_
        rw [← Finset.tsum_subtype (Finset.antidiagonal s) g]
        rfl

/-- The term `xˡ Pₖ(x) A⁽ˡ⁾(x₀)/Pₖ(l)` of the series of `f`, in coordinates. -/
def generalizedTaylorFunctionAxisTerm (k : ℕ) (M : CliffordPolynomial n) (A : ℝ → ℝ)
    (p : ℝ × EuclideanPoint n)
    (l : ℕ) : EuclideanCliffordCoordinates n :=
  ((appellDenominator (n + 2 * k) l)⁻¹ * iteratedDeriv l A p.1) •
    𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ l * cliffordPolynomialRealize n M p.2)

/-- **The generalized CK extension of `A₀(x₀) Pₖ(x)` as `∑ₗ xˡ Pₖ(x) Aₗ(x₀)`** [DSS92, II.5.1,
Theorem 5.1.1, pp. 265–266], `n ≥ 1`: on `|x₀ − t₀| + |x| < R` the series
`∑ₗ xˡ Pₖ(x) A₀⁽ˡ⁾(x₀)/Pₖ(l)` converges to `f(x₀, x)`, `Pₖ(l) = κₖ(1) ⋯ κₖ(l)` being the
denominator `P(l)` of weight `n + 2k` and `A₀(x₀) = ∑ₛ cₛ (x₀ − t₀)ˢ`, in coordinates. -/
theorem summable_generalizedTaylorFunctionAxisTerm_and_eq (hn : n ≠ 0) {k : ℕ}
    {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (t₀ : ℝ) {R : ℝ}
    {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ r → r < R → Summable fun s => |c s| * r ^ s)
    {p : ℝ × EuclideanPoint n} (hp : |p.1 - t₀| + euclideanNorm p.2 < R) :
    Summable (generalizedTaylorFunctionAxisTerm k M (fun t => ∑' s, c s * (t - t₀) ^ s) p) ∧
      𝔈 (generalizedTaylorFunctionSeries k M t₀ c p) = ∑' l,
          generalizedTaylorFunctionAxisTerm k M (fun t => ∑' s, c s * (t - t₀) ^ s) p l := by
  obtain ⟨hgs, heq⟩ := summable_generalizedTaylorFunctionDouble_and_eq hn hM hmono t₀ hc hp
  set u := p.1 - t₀
  set g := generalizedTaylorFunctionDouble k M t₀ c p
  have hc' : ∀ r, 0 ≤ r → r < R → Summable fun s => ‖c s‖ * r ^ s := fun r h0 h1 => by
    simpa only [Real.norm_eq_abs] using hc r h0 h1
  have hA : (fun t => ∑' s, c s * (t - t₀) ^ s) = fun t => ∑' s, (t - t₀) ^ s • c s := by
    funext t
    exact tsum_congr fun s => by rw [smul_eq_mul, mul_comm]
  have hu : |u| < R := (le_add_of_nonneg_right (euclideanNorm_nonneg _)).trans_lt hp
  have hinner : ∀ b, Summable fun a => (((a + b).descFactorial b : ℝ) * u ^ a) • c (a + b) := by
    intro b
    obtain ⟨r, hur, hrR⟩ : ∃ r, |u| < r ∧ r < R := ⟨(|u| + R) / 2, by linarith, by linarith⟩
    have hr : 0 < r := (abs_nonneg u).trans_lt hur
    refine Summable.of_norm_bounded (summable_shift_pow_mul hr hrR hc' b b) fun a => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
    have h1 : ((a + b).descFactorial b : ℝ) ≤ ((a + b + b : ℕ) : ℝ) ^ b := by
      exact_mod_cast (Nat.descFactorial_le_pow (a + b) b).trans (Nat.pow_le_pow_left (by omega) b)
    calc ((a + b).descFactorial b : ℝ) * |u| ^ a * ‖c (a + b)‖
        ≤ ((a + b + b : ℕ) : ℝ) ^ b * r ^ a * ‖c (a + b)‖ := by gcongr
      _ = _ := by ring
  have hrow : ∀ b, ∑' a, g (a, b) =
      generalizedTaylorFunctionAxisTerm k M (fun t => ∑' s, c s * (t - t₀) ^ s) p b := by
    intro b
    rw [generalizedTaylorFunctionAxisTerm, hA, iteratedDeriv_powSeries hc' b hu, powDerivSeries,
        ← tsum_mul_left,
      ← ((hinner b).mul_left _).tsum_smul_const]
    refine tsum_congr fun a => ?_
    simp only [g, generalizedTaylorFunctionDouble, smul_eq_mul]
    congr 1
    ring
  refine ⟨(hgs.prod_symm.prod).congr hrow, ?_⟩
  rw [heq]
  calc ∑' q, g q = ∑' q : ℕ × ℕ, g q.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq g).symm
    _ = ∑' b, ∑' a, g (a, b) :=
        Summable.tsum_prod' (f := fun q : ℕ × ℕ => g q.swap) hgs.prod_symm
          fun b => hgs.prod_symm.prod_factor b
    _ = _ := tsum_congr hrow

/-! ## The Bessel form -/

/-- `∑ₗ aₗ w = (∑ₗ aₗ) w` whenever the left side converges. -/
theorem tsum_smul_const_of_summable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → ℝ} {w : E} (h : Summable fun l => a l • w) :
    ∑' l, a l • w = (∑' l, a l) • w := by
  by_cases hw : w = 0
  · simp [hw]
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw
  have ha : Summable a := (f.summable h).congr fun l => by simp [hf]
  exact ha.tsum_smul_const w

/-- `Γ(ν)(r∂₀/2)^{−ν}(r∂₀/2) J_{ν−1}(r∂₀) A`, `ν = N/2` [DSS92, II.5.1, Theorem 5.1.1, p. 266],
by the power series of `generalizedCKBesselEven N` (`generalizedCKBesselEven_eq_tsum`):
`∑ₗ (−1)ˡ r^{2l} A⁽²ˡ⁾(t)/P(2l)`, `P` of weight `N`. -/
def generalizedTaylorFunctionBesselEvenOp (N : ℕ) (r : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' l, generalizedCKEvenCoeff N l * r ^ (2 * l) * iteratedDeriv (2 * l) A t

/-- `Γ(ν)(r∂₀/2)^{−ν} J_ν(r∂₀)/2 A`, `ν = N/2` [DSS92, II.5.1, Theorem 5.1.1, p. 266], by the
power series of `generalizedCKBesselOdd N` (`generalizedCKBesselOdd_eq_tsum`):
`∑ₗ (−1)ˡ r^{2l} A⁽²ˡ⁾(t)/P(2l + 1)`. -/
def generalizedTaylorFunctionBesselOddOp (N : ℕ) (r : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' l, generalizedCKOddCoeff N l * r ^ (2 * l) * iteratedDeriv (2 * l) A t

/-- **The Bessel form of the generalized CK extension of `A₀(x₀) Pₖ(x)`** [DSS92, II.5.1,
Theorem 5.1.1, p. 266], `n ≥ 1`, `ν = k + n/2`: on `|x₀ − t₀| + |x| < R`,
`f(x₀, x) = Γ(ν)(|x|∂₀/2)^{−ν}[(|x|∂₀/2) J_{ν−1}(|x|∂₀) + (x∂₀/2) J_ν(|x|∂₀)](Pₖ(x) A₀(x₀))`,
read as `generalizedTaylorFunctionBesselEvenOp` on `A₀` times `Pₖ(x)` plus
`generalizedTaylorFunctionBesselOddOp` on `∂₀A₀` times `x Pₖ(x)`, in coordinates. -/
theorem generalizedTaylorFunctionSeries_eq_bessel (hn : n ≠ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (t₀ : ℝ) {R : ℝ}
    {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ r → r < R → Summable fun s => |c s| * r ^ s)
    {p : ℝ × EuclideanPoint n} (hp : |p.1 - t₀| + euclideanNorm p.2 < R) :
    𝔈 (generalizedTaylorFunctionSeries k M t₀ c p) =
      generalizedTaylorFunctionBesselEvenOp (n + 2 * k) (euclideanNorm p.2)
          (fun t => ∑' s, c s * (t - t₀) ^ s) p.1 •
          𝔈 (cliffordPolynomialRealize n M p.2) +
        generalizedTaylorFunctionBesselOddOp (n + 2 * k) (euclideanNorm p.2)
            (deriv fun t => ∑' s, c s * (t - t₀) ^ s) p.1 •
          𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 *
            cliffordPolynomialRealize n M p.2) := by
  obtain ⟨hs, hT⟩ := summable_generalizedTaylorFunctionAxisTerm_and_eq hn hM hmono t₀ hc hp
  set A : ℝ → ℝ := fun t => ∑' s, c s * (t - t₀) ^ s
  set x := p.2
  set v := cliffordPolynomialRealize n M x
  have hev : ∀ l, generalizedTaylorFunctionAxisTerm k M A p (2 * l) =
      (generalizedCKEvenCoeff (n + 2 * k) l * euclideanNorm x ^ (2 * l) *
          iteratedDeriv (2 * l) A p.1) •
        𝔈 v := by
    intro l
    rw [generalizedTaylorFunctionAxisTerm, ι_pow_even, smul_mul_assoc, one_mul, map_smul, smul_smul,
        generalizedCKEvenCoeff,
      ← sq_euclideanNorm_eq_euclideanSqNorm, pow_mul, neg_pow]
    congr 1
    ring
  have hodd : ∀ l, generalizedTaylorFunctionAxisTerm k M A p (2 * l + 1) =
      (generalizedCKOddCoeff (n + 2 * k) l * euclideanNorm x ^ (2 * l) *
        iteratedDeriv (2 * l) (deriv A) p.1) •
          𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * v) := by
    intro l
    rw [generalizedTaylorFunctionAxisTerm, ι_pow_odd, smul_mul_assoc, map_smul, smul_smul,
        generalizedCKOddCoeff,
      iteratedDeriv_succ', ← sq_euclideanNorm_eq_euclideanSqNorm, pow_mul, neg_pow]
    congr 1
    ring
  have he := hs.comp_injective (mul_right_injective₀ (two_ne_zero (α := ℕ)))
  have ho := hs.comp_injective (show Function.Injective fun l : ℕ => 2 * l + 1 from
    fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
  rw [hT, ← tsum_even_add_odd he ho, generalizedTaylorFunctionBesselEvenOp,
      generalizedTaylorFunctionBesselOddOp]
  simp only [Function.comp_def, hev, hodd] at he ho ⊢
  rw [tsum_smul_const_of_summable he, tsum_smul_const_of_summable ho]

/-- **The Bessel form for `A₀(x₀) = e^{s x₀}`** [DSS92, II.5.1, Theorem 5.1.1, p. 266], `n ≥ 1`,
`s > 0`, `|x| > 0`: `∂₀` acts as `s`, and with `z = |x| s`, `ν = k + n/2`,
`f(x₀, x) = e^{s x₀} Γ(ν)(z/2)^{−ν}[(z/2) J_{ν−1}(z) Pₖ(x) + (x s/2) J_ν(z) Pₖ(x)]`,
the Bessel functions evaluated at `z`, in coordinates. -/
theorem generalizedTaylorFunctionSeries_exp_eq_bessel (hn : n ≠ 0) {k : ℕ}
    {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) {s : ℝ}
    (hs : 0 < s) (x₀ : ℝ) {x : EuclideanPoint n} (hx : 0 < euclideanNorm x) :
    𝔈 (generalizedTaylorFunctionSeries k M 0 (fun j => s ^ j / j.factorial) (x₀, x)) =
        exp (s * x₀) •
      (generalizedCKBesselEven (n + 2 * k) (euclideanNorm x * s) •
          𝔈 (cliffordPolynomialRealize n M x) +
        (s * generalizedCKBesselOdd (n + 2 * k) (euclideanNorm x * s)) •
          𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
            cliffordPolynomialRealize n M x)) := by
  have hN : n + 2 * k ≠ 0 := by omega
  have hc : ∀ r, 0 ≤ r → r < |x₀| + euclideanNorm x + 1 →
      Summable fun j => |s ^ j / (j.factorial : ℝ)| * r ^ j := fun r hr _ =>
    (Real.summable_pow_div_factorial (s * r)).congr fun j => by
      rw [abs_of_nonneg (by positivity), mul_pow]; ring
  have hA : (fun t => ∑' j, s ^ j / (j.factorial : ℝ) * (t - 0) ^ j) = fun t => exp (s * t) := by
    funext t
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr fun j => by rw [sub_zero, mul_pow]; ring
  have h := generalizedTaylorFunctionSeries_eq_bessel hn hM hmono 0 hc (p := (x₀, x)) (by simp)
  rw [h, hA, generalizedTaylorFunctionBesselEvenOp, generalizedTaylorFunctionBesselOddOp]
  simp only [← iteratedDeriv_succ', iteratedDeriv_exp_const_mul]
  have hz : 0 < euclideanNorm x * s := mul_pos hx hs
  have hE : ∑' l, generalizedCKEvenCoeff (n + 2 * k) l * euclideanNorm x ^ (2 * l) *
      (s ^ (2 * l) * exp (s * x₀)) =
      exp (s * x₀) * generalizedCKBesselEven (n + 2 * k) (euclideanNorm x * s) := by
    rw [generalizedCKBesselEven_eq_tsum hN hz, ← tsum_mul_left]
    exact tsum_congr fun l => by rw [mul_pow]; ring
  have hO : ∑' l, generalizedCKOddCoeff (n + 2 * k) l * euclideanNorm x ^ (2 * l) *
      (s ^ (2 * l + 1) * exp (s * x₀)) =
      exp (s * x₀) * (s * generalizedCKBesselOdd (n + 2 * k) (euclideanNorm x * s)) := by
    rw [generalizedCKBesselOdd_eq_tsum hN hz, ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun l => by rw [mul_pow, pow_succ]; ring
  rw [hE, hO, smul_add, smul_smul, smul_smul]

/-- **The printed expansion of p. 267 fails** [DSS92, II.5.1, proof of Theorem 5.1.1, p. 267]: the
identity of power series in an indeterminate `α`,
`∑ₗ α^{2l}/(2^{2l} l! Γ(l + k + n/2)) = Γ(n/2)(α/2)^{−ν} J_ν(α)`, `ν = k + n/2 − 1`, whose right
side is `Γ(n/2) ∑ₗ (−1)ˡ α^{2l}/(2^{2l} l! Γ(l + ν + 1))` (`besselJ`), fails at `α²`: the left
coefficient is positive, the right one is not. -/
theorem besselExpansion_coeff_ne_printed (k : ℕ) :
    ¬ ∀ l : ℕ, 1 / (2 ^ (2 * l) * (l.factorial : ℝ) * Gamma (l + k + n / 2)) =
      Gamma (n / 2) * ((-1) ^ l / (2 ^ (2 * l) * (l.factorial : ℝ) *
        Gamma (l + ((k : ℝ) + n / 2 - 1) + 1))) := by
  intro h
  have h1 := h 1
  rw [show ((1 : ℕ) : ℝ) + ((k : ℝ) + n / 2 - 1) + 1 = (1 : ℕ) + k + n / 2 by ring] at h1
  have hG : 0 < Gamma ((1 : ℕ) + k + n / 2) := Gamma_pos_of_pos (by positivity)
  have hG' : 0 ≤ Gamma (n / 2) := Gamma_nonneg_of_nonneg (by positivity)
  have hL : 0 < 1 / (2 ^ (2 * 1) * ((1 : ℕ).factorial : ℝ) * Gamma ((1 : ℕ) + k + n / 2)) := by
    positivity
  have hR : Gamma (n / 2) * ((-1) ^ 1 / (2 ^ (2 * 1) * ((1 : ℕ).factorial : ℝ) *
      Gamma ((1 : ℕ) + k + n / 2))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hG'
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  linarith

/-! ## Axially exponential functions -/

/-- The coefficients of `α` are those of the first Bessel function of weight `N`:
`(−1)ⁱ/(4ⁱ i! (N/2)ᵢ) = (−1)ⁱ/P(2i)`. -/
theorem axialExpCoeff_eq_generalizedCKEvenCoeff {N : ℕ} (hN : N ≠ 0) (i : ℕ) :
    axialExpCoeff (N : ℝ) i = generalizedCKEvenCoeff N i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  induction i with
  | zero => simp [axialExpCoeff, generalizedCKEvenCoeff, appellDenominator]
  | succ i ih =>
    have hP := appellDenominator_ne_zero hN (2 * i)
    have h1 : (N : ℝ) + 2 * i ≠ 0 := by positivity
    simp only [axialExpCoeff]
    rw [ih, generalizedCKEvenCoeff, generalizedCKEvenCoeff, appellDenominator_two_mul_add_two,
        pow_succ]
    field_simp
    ring

/-- The coefficients of `−2α'` are those of the second Bessel function of weight `N`:
`−2(i + 1) cᵢ₊₁ = (−1)ⁱ/P(2i + 1)`. -/
theorem neg_two_mul_derivCoeffs_axialExpCoeff {N : ℕ} (hN : N ≠ 0) (i : ℕ) :
    -2 * derivCoeffs (axialExpCoeff (N : ℝ)) i = generalizedCKOddCoeff N i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hP := appellDenominator_ne_zero hN (2 * i)
  have h1 : (N : ℝ) + 2 * i ≠ 0 := by positivity
  have h2 : (i : ℝ) + 1 ≠ 0 := by positivity
  simp only [derivCoeffs, axialExpCoeff]
  rw [axialExpCoeff_eq_generalizedCKEvenCoeff hN, generalizedCKEvenCoeff, generalizedCKOddCoeff,
    appellDenominator_two_mul_add_one]
  field_simp
  ring

/-- **`α(ρ²) = Γ(N/2)(ρ/2)^{1−N/2} J_{N/2−1}(ρ)`** [DSS92, III.2.4, p. 326], `ρ > 0`. -/
theorem entirePowerSeries_axialExpCoeff_sq {N : ℕ} (hN : N ≠ 0) {r : ℝ} (hr : 0 < r) :
    entirePowerSeries (axialExpCoeff (N : ℝ)) (r ^ 2) = generalizedCKBesselEven N r := by
  rw [generalizedCKBesselEven_eq_tsum hN hr, entirePowerSeries]
  exact tsum_congr fun i => by rw [axialExpCoeff_eq_generalizedCKEvenCoeff hN, pow_mul]

/-- **`−2α'(ρ²) = Γ(N/2)(ρ/2)^{−N/2} J_{N/2}(ρ)/2`** [DSS92, III.2.4, p. 326], `ρ > 0`. -/
theorem neg_two_mul_entirePowerSeries_derivCoeffs_sq {N : ℕ} (hN : N ≠ 0) {r : ℝ} (hr : 0 < r) :
    -2 * entirePowerSeries (derivCoeffs (axialExpCoeff (N : ℝ))) (r ^ 2) =
        generalizedCKBesselOdd N r := by
  rw [generalizedCKBesselOdd_eq_tsum hN hr, entirePowerSeries, ← tsum_mul_left]
  exact tsum_congr fun i => by
    rw [← mul_assoc, neg_two_mul_derivCoeffs_axialExpCoeff hN, pow_mul]

/-- **The axially exponential functions in Bessel form** [DSS92, III.2.4, p. 326], `n + 2k ≥ 1`,
`|x| > 0`: with `N = n + 2k`, `ρ = |x|`,
`e^{x₀}(α(ρ²) − 2x α'(ρ²)) Q(x) =
  e^{x₀}(Γ(N/2)(ρ/2)^{1−N/2} J_{N/2−1}(ρ) Q(x) + Γ(N/2)(ρ/2)^{−N/2} J_{N/2}(ρ)/2 · x Q(x))`. -/
theorem axialExponential_eq_bessel {k : ℕ} (hnk : n + 2 * k ≠ 0)
    (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) (x₀ : ℝ) {x : EuclideanPoint n}
    (hx : 0 < euclideanNorm x) :
    axialExponential n k Q (x₀, x) = exp x₀ •
      (generalizedCKBesselEven (n + 2 * k) (euclideanNorm x) • Q x +
        generalizedCKBesselOdd (n + 2 * k) (euclideanNorm x) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x * Q x)) := by
  have hν : (n : ℝ) + 2 * k = ((n + 2 * k : ℕ) : ℝ) := by push_cast; ring
  simp only [axialExponential, smoothAxialMul_apply]
  rw [hν, ← sq_euclideanNorm_eq_euclideanSqNorm, entirePowerSeries_axialExpCoeff_sq hnk hx,
    neg_two_mul_entirePowerSeries_derivCoeffs_sq hnk hx, smul_add, smul_smul, smul_smul]

/-- `Γ(ν)(ρ/2)^{−ν}(ρ/2) = 2^{ν−1} Γ(ν) ρ^{1−ν}`: the source's normalisation. -/
theorem rpow_neg_mul_half {r : ℝ} (hr : 0 < r) (ν : ℝ) :
    (r / 2) ^ (-ν) * (r / 2) = 2 ^ (ν - 1) * r ^ (1 - ν) := by
  rw [Real.div_rpow hr.le zero_le_two, Real.rpow_neg hr.le, Real.rpow_neg zero_le_two,
    Real.rpow_sub hr, Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_one]
  have h1 : 0 < r ^ ν := Real.rpow_pos_of_pos hr ν
  have h2 : 0 < (2 : ℝ) ^ ν := Real.rpow_pos_of_pos two_pos ν
  field_simp

/-- **The axially exponential functions in the source's form** [DSS92, III.2.4, p. 326],
`n + 2k ≥ 1`, `|x| > 0`: with `ν = k + n/2`, `ρ = |x|`, `ω = x/ρ`,
`Eₖ(x) Q(x) = 2^{ν−1} Γ(ν) e^{x₀} ρ^{1−ν} (J_{ν−1}(ρ) + ω J_ν(ρ)) Q(x)`. -/
theorem axialExponential_eq_besselJ {k : ℕ} (hnk : n + 2 * k ≠ 0)
    (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) (x₀ : ℝ) {x : EuclideanPoint n}
    (hx : 0 < euclideanNorm x) :
    axialExponential n k Q (x₀, x) =
      (2 ^ ((k : ℝ) + n / 2 - 1) * Gamma ((k : ℝ) + n / 2) * exp x₀ *
          euclideanNorm x ^ (1 - ((k : ℝ) + n / 2))) •
        (besselJ ((k : ℝ) + n / 2 - 1) (euclideanNorm x) • Q x +
          besselJ ((k : ℝ) + n / 2) (euclideanNorm x) •
            ((euclideanNorm x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x * Q x)) := by
  have hν : ((n + 2 * k : ℕ) : ℝ) / 2 = (k : ℝ) + n / 2 := by push_cast; ring
  rw [axialExponential_eq_bessel hnk Q x₀ hx, generalizedCKBesselEven, generalizedCKBesselOdd, hν]
  set ρ := euclideanNorm x
  set ν : ℝ := (k : ℝ) + n / 2
  have h := rpow_neg_mul_half hx ν
  have hE : Gamma ν * (ρ / 2) ^ (-ν) * (ρ / 2 * besselJ (ν - 1) ρ) =
      2 ^ (ν - 1) * Gamma ν * ρ ^ (1 - ν) * besselJ (ν - 1) ρ := by
    rw [← mul_assoc, mul_assoc (Gamma ν), h]; ring
  have hO : Gamma ν * (ρ / 2) ^ (-ν) * (besselJ ν ρ / 2) =
      2 ^ (ν - 1) * Gamma ν * ρ ^ (1 - ν) * (besselJ ν ρ * ρ⁻¹) := by
    have h' : 2 ^ (ν - 1) * Gamma ν * ρ ^ (1 - ν) * (besselJ ν ρ * ρ⁻¹) =
        Gamma ν * ((ρ / 2) ^ (-ν) * (ρ / 2)) * besselJ ν ρ * ρ⁻¹ := by
      rw [h]; ring
    rw [h']
    field_simp
  rw [hE, hO, smul_mul_assoc]
  module

end CliffordAnalysis
