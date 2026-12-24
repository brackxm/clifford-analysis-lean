/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterTransformExamples
public import ClassicalAnalysis.Calculus.EntirePowerSeriesDeriv

/-!
# The Fueter transform of an entire function

[PS09, Proposition 1, p. 8]: for odd `m`, `Pₖ` homogeneous monogenic of degree `k` and
`H(z) = ∑ₙ cₙ zⁿ` entire with real coefficients, `Ft[H(z), Pₖ(x)]` is the restriction to `x ≠ 0` of
the entire monogenic function

`∑_{n ≥ 2k+m−1} Cₙ CK[x^{n−(2k+m−1)} Pₖ(x)]`,  `Cₙ = cₙ γ(n − (2k + m − 1))`

(`fueterTransform_entire`), with `γ(s)` the constant of
`Δᴷ[(x₀ + x)^{s+2K} Pₖ] = γ(s) CK[xˢ Pₖ]`, `K = k + (m − 1)/2` (`fueterPowerConstant`,
`ckLaplacian_iterate_ckPosition_pow_eq_fueterPowerConstant`).

## The argument

Off the axis, `Ft[f, Pₖ]` is a fixed linear combination of the derivatives `f⁽ᵛ⁾(x₀ + ir)`,
`ν ≤ K` (`fueterTransform_eqOn_sum`), and those of `H` are the termwise series
(`hasSum_iteratedDeriv_of_forall_hasSum_pow`); so `Ft[H] = ∑ₙ cₙ Ft[zⁿ]`, and
`Ft[zⁿ] = Δᴷ[(x₀ + x)ⁿ Pₖ]` is `0` for `n < 2K` and `γ CK[x^{n−2K} Pₖ]` otherwise (Example 3). The
series of CK extensions converges locally uniformly on `ℝ^{m+1}`: `|CK[xˢ Pₖ]| ≤ C ρˢ` on compact
sets (`norm_ckRealize_ckExtension_polynomialPositionPower_le`), `γ` grows polynomially and the `cₙ`
faster than every geometric sequence; Weierstrass' theorem makes the sum monogenic.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex Finset
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m k : ℕ} {P : CliffordPolynomial m}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-- The constant `γ(s)` of `Δᴷ[(x₀ + x)^{s+2K} Pₖ] = γ(s) CK[xˢ Pₖ]`, `K = k + (m − 1)/2`. -/
def fueterPowerConstant (m k s : ℕ) : ℝ :=
  if (m - 1) / 2 + k = 0 then 1 else fueterSceConstant ((m - 1) / 2 + k) s

/-- **[PS09, Example 3]**, in closed form: `Δᴷ[(x₀ + x)^{s+2k+m−1} Pₖ] = γ(s) CK[xˢ Pₖ]`. -/
theorem ckLaplacian_iterate_ckPosition_pow_eq_fueterPowerConstant (hm : Odd m)
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    ckLaplacian^[k + (m - 1) / 2] (ckPosition m ^ (s + (2 * k + m - 1)) * ckBoundaryLift P) =
      fueterPowerConstant m k s • ckExtension (polynomialPositionPower s P) := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule _).1 hP
  obtain ⟨M, rfl⟩ := hm
  rw [fueterPowerConstant, show (2 * M + 1 - 1) / 2 = M by omega]
  split_ifs with h0
  · obtain ⟨rfl, rfl⟩ : M = 0 ∧ k = 0 := by omega
    obtain ⟨c, hc⟩ := exists_ckLaplacian_iterate_ckPosition_pow_eq (m := 1) ⟨0, rfl⟩ hP
      (n := s + (2 * 0 + 1 - 1)) (by omega)
    have e := ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_ckExtension 0 hPh hPm
      (s + (2 * 0 + (2 * 0 + 1) - 1))
    simp only [Nat.add_zero, Function.iterate_zero, id_eq] at e ⊢
    rw [one_smul, e]
    congr 1
    rw [ckPosition_pow_eq_ckAxialSum, ckBoundaryEval_ckAxialSum_mul_boundaryLift,
      Finset.sum_eq_single s]
    · simp [paravectorCoeff]
    · intro b _ hb; simp [paravectorCoeff, hb]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · have e := ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckExtension M hPh hPm h0 s
    rwa [show s + 2 * (M + k) = s + (2 * k + (2 * M + 1) - 1) by omega] at e

/-- `|γ(s)| ≤ 2ᴷ K! ((2K + 2)(s + 1))ᴷ`, `K = (m − 1)/2 + k`. -/
theorem abs_fueterPowerConstant_le (m k s : ℕ) :
    |fueterPowerConstant m k s| ≤ 2 ^ ((m - 1) / 2 + k) * (((m - 1) / 2 + k).factorial : ℝ) *
      ((2 * (((m - 1) / 2 + k : ℕ) : ℝ) + 2) * (s + 1)) ^ ((m - 1) / 2 + k) := by
  rw [fueterPowerConstant]
  split_ifs with h0
  · rw [h0, abs_one]; simp
  · set K := (m - 1) / 2 + k
    rw [fueterSceConstant, abs_mul, abs_mul, abs_pow, abs_neg, abs_two,
      abs_of_nonneg (Nat.cast_nonneg (K.factorial)), Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => ?_).trans
      (by rw [Finset.prod_const, Finset.card_range])
    have hi' := Finset.mem_range.1 hi
    have h2 : (2 * ((s / 2 : ℕ) : ℝ)) ≤ s := by
      have := Nat.mul_div_le s 2; exact_mod_cast this
    rw [abs_of_nonneg (by positivity)]
    have : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi'
    nlinarith [show (0 : ℝ) ≤ s from Nat.cast_nonneg s, show (0 : ℝ) ≤ i from Nat.cast_nonneg i]

private theorem pow_succ_le (n K : ℕ) : ((n : ℝ) + 1) ^ K ≤ 2 ^ K * ((n : ℝ) ^ K + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, one_pow]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · norm_num
    · rw [zero_pow hK.ne']; simp [one_le_pow₀]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc ((n : ℝ) + 1) ^ K ≤ (2 * n) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
      _ = 2 ^ K * n ^ K := mul_pow _ _ _
      _ ≤ 2 ^ K * ((n : ℝ) ^ K + 1) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]

/-! ## The CK extensions `CK[xˢ Pₖ]` -/

/-- `|CK[xˢ Pₖ](x₀, x)| ≤ C e^{(2k+m)T} (R eᵀ)ˢ` in coordinates, for `|x|² ≤ R²`, `R ≥ 1`,
`|x₀| ≤ T` and `C` bounding `Pₖ(x)` and `x Pₖ(x)`. -/
theorem norm_ckRealize_ckExtension_polynomialPositionPower_le
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {C R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    {p : ℝ × EuclideanPoint m} (hx : p.2 ⬝ᵥ p.2 ≤ R ^ 2) (ht : |p.1| ≤ T)
    (hC₁ : ‖𝔈 (cliffordPolynomialRealize m P p.2)‖ ≤ C)
    (hC₂ : ‖𝔈 (ιₘ p.2 * cliffordPolynomialRealize m P p.2)‖ ≤ C) (s : ℕ) :
    ‖𝔈 (ckRealize m (ckExtension (polynomialPositionPower s P)) p)‖ ≤
      C * Real.exp ((2 * k + m) * T) * (R * Real.exp T) ^ s := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule _).1 hP
  have hC : 0 ≤ C := (norm_nonneg _).trans hC₁
  set N : ℝ := 2 * k + m
  rw [ckRealize_ckExtension_polynomialPositionPower hPh hPm, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ range (s + 1),
      ‖𝔈 (((∏ i ∈ range j, positionPowerDiracConstant m k (s - i)) / (j.factorial : ℝ) * p.1 ^ j) •
          cliffordPolynomialRealize m (polynomialPositionPower (s - j) P) p.2)‖ ≤
        C * R ^ s * (((s + N) * T) ^ j / j.factorial) := by
    intro j hj
    have hj' : j ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    simp only [abs_mul, abs_div, Finset.abs_prod, abs_pow, Nat.abs_cast]
    have hprod : ∏ i ∈ range j, |positionPowerDiracConstant m k (s - i)| ≤ ((s : ℝ) + N) ^ j := by
      refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => ?_).trans
        (by rw [Finset.prod_const, Finset.card_range])
      refine (abs_positionPowerDiracConstant_le m k (s - i)).trans ?_
      have : ((s - i : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s i
      simp only [N]; linarith
    have hpow : ‖𝔈 (cliffordPolynomialRealize m (polynomialPositionPower (s - j) P) p.2)‖ ≤
        R ^ s * C :=
      (norm_positionPower_le hR hx hC₁ hC₂ (s - j)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (Nat.sub_le s j)) hC)
    calc (∏ i ∈ range j, |positionPowerDiracConstant m k (s - i)|) / (j.factorial : ℝ) *
          |p.1| ^ j * ‖𝔈 (cliffordPolynomialRealize m (polynomialPositionPower (s - j) P) p.2)‖
        ≤ ((s : ℝ) + N) ^ j / j.factorial * T ^ j * (R ^ s * C) := by
          gcongr
      _ = C * R ^ s * (((s + N) * T) ^ j / j.factorial) := by rw [mul_pow]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  calc C * R ^ s * ∑ j ∈ range (s + 1), ((s + N) * T) ^ j / j.factorial
      ≤ C * R ^ s * Real.exp ((s + N) * T) :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
    _ = C * Real.exp (N * T) * (R * Real.exp T) ^ s := by
        rw [mul_pow, ← Real.exp_nat_mul, show ((s : ℝ) + N) * T = N * T + s * T by ring,
          Real.exp_add]
        ring

/-! ## Proposition 1 -/

variable {c : ℕ → ℝ} {H : ℂ → ℂ}

private theorem summable_coeff (hH : ∀ z, HasSum (fun n => ((c n : ℝ) : ℂ) * z ^ n) (H z))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (K N₀ : ℕ) :
    Summable fun s => |c (s + N₀)| * ((s : ℝ) + 1) ^ K * ρ ^ s := by
  have h1 := summable_norm_mul_pow_mul_pow hH (by linarith : (0 : ℝ) ≤ ρ) K
  have h0 := summable_norm_mul_pow_mul_pow hH (by linarith : (0 : ℝ) ≤ ρ) 0
  have hg : Summable fun n => |c n| * ((n : ℝ) + 1) ^ K * ρ ^ n := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((h1.add h0).mul_left (2 ^ K))
    simp only [Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one]
    have := pow_succ_le n K
    have hρn : 0 ≤ ρ ^ n := by positivity
    nlinarith [abs_nonneg (c n), mul_nonneg (abs_nonneg (c n)) hρn]
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_)
    ((summable_nat_add_iff N₀).2 hg)
  have hs : ((s : ℝ) + 1) ^ K ≤ (((s + N₀ : ℕ) : ℝ) + 1) ^ K :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]) K
  have hr : ρ ^ s ≤ ρ ^ (s + N₀) := pow_le_pow_right₀ hρ (Nat.le_add_right s N₀)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hr (by positivity) (by positivity)

/-- The sum `∑ₛ C_{s+2k+m−1} CK[xˢ Pₖ]`, `Cₙ = cₙ γ(n − (2k + m − 1))`. -/
def fueterEntireSeries (m k : ℕ) (c : ℕ → ℝ) (P : CliffordPolynomial m) (p : ℝ × EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  (euclideanCliffordCoordinateEquiv m).symm (∑' s, (c (s + (2 * k + m - 1)) *
    fueterPowerConstant m k s) • euclideanCliffordCoordinateEquiv m
      (ckRealize m (ckExtension (polynomialPositionPower s P)) p))

private theorem fueterEntire_bound (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (hH : ∀ z, HasSum (fun n => ((c n : ℝ) : ℂ) * z ^ n) (H z)) {K' : Set (ℝ × EuclideanPoint m)}
    (hK : IsCompact K') :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ s, ∀ p ∈ K', ‖(c (s + (2 * k + m - 1)) * fueterPowerConstant m k s) •
      𝔈 (ckRealize m (ckExtension (polynomialPositionPower s P)) p)‖ ≤ u s := by
  obtain ⟨C, R, T, hR, h⟩ := exists_hermiteGenerating_bound P hK
  set T' := max T 0
  set A : ℝ := 2 ^ ((m - 1) / 2 + k) * (((m - 1) / 2 + k).factorial : ℝ) *
    (2 * (((m - 1) / 2 + k : ℕ) : ℝ) + 2) ^ ((m - 1) / 2 + k)
  set C' := max C 0 * Real.exp ((2 * k + m) * T')
  have hρ : 1 ≤ R * Real.exp T' := by
    have := Real.one_le_exp (le_max_right T 0)
    nlinarith
  refine ⟨fun s => (A * C') * (|c (s + (2 * k + m - 1))| * ((s : ℝ) + 1) ^ ((m - 1) / 2 + k) *
    (R * Real.exp T') ^ s), (summable_coeff hH hρ _ _).mul_left _, fun s p hp => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h p hp
  have hb := norm_ckRealize_ckExtension_polynomialPositionPower_le hP hR (le_max_right T 0) h1
    (h2.trans (le_max_left T 0)) (h3.trans (le_max_left C 0)) (h4.trans (le_max_left C 0)) s
  have hγ := abs_fueterPowerConstant_le m k s
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  calc |c (s + (2 * k + m - 1))| * |fueterPowerConstant m k s| *
        ‖𝔈 (ckRealize m (ckExtension (polynomialPositionPower s P)) p)‖
      ≤ |c (s + (2 * k + m - 1))| * (A * ((s : ℝ) + 1) ^ ((m - 1) / 2 + k)) *
          (C' * (R * Real.exp T') ^ s) := by
        gcongr
        · rw [mul_pow] at hγ; simpa [A, mul_assoc] using hγ
    _ = _ := by ring

/-- The series converges, in coordinates, to `fueterEntireSeries`. -/
theorem hasSum_fueterEntireSeries (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (hH : ∀ z, HasSum (fun n => ((c n : ℝ) : ℂ) * z ^ n) (H z)) (p : ℝ × EuclideanPoint m) :
    HasSum (fun s => (c (s + (2 * k + m - 1)) * fueterPowerConstant m k s) •
        𝔈 (ckRealize m (ckExtension (polynomialPositionPower s P)) p))
      (𝔈 (fueterEntireSeries m k c P p)) := by
  obtain ⟨u, hu, hb⟩ := fueterEntire_bound hP hH (isCompact_singleton (x := p))
  rw [fueterEntireSeries, LinearEquiv.apply_symm_apply]
  exact (Summable.of_norm_bounded hu fun s => hb s p rfl).hasSum

/-- The series is monogenic on `ℝ^{m+1}`, `m ≥ 1`. -/
theorem smoothCKMonogenicOnNhd_fueterEntireSeries (hm : 1 ≤ m)
    (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (hH : ∀ z, HasSum (fun n => ((c n : ℝ) : ℂ) * z ^ n) (H z)) :
    SmoothCKMonogenicOnNhd (fueterEntireSeries m k c P) univ := by
  refine (smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum hm isOpen_univ
    (F := fun s => ckRealize m ((c (s + (2 * k + m - 1)) * fueterPowerConstant m k s) •
      ckExtension (polynomialPositionPower s P)))
    (fun s => (smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2 (Submodule.smul_mem _ _
      (mem_ckMonogenicSubmodule.2 (ckDirac_ckExtension _)))) ?_).1
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K' _ hK
  obtain ⟨u, hu, hb⟩ := fueterEntire_bound hP hH hK
  have hunif := tendstoUniformlyOn_tsum_nat (f := fun s p =>
      (c (s + (2 * k + m - 1)) * fueterPowerConstant m k s) •
        𝔈 (ckRealize m (ckExtension (polynomialPositionPower s P)) p)) hu (s := K')
    fun s p hp => hb s p hp
  refine hunif.congr_right (fun p _ => ?_) |>.congr (Eventually.of_forall fun N p _ => ?_)
  · simp [ckCoordinates, fueterEntireSeries]
  · simp [ckCoordinates, map_sum]

/-- **[PS09, Proposition 1], p. 8**: for odd `m`, `Pₖ` homogeneous monogenic of degree `k` and
`H(z) = ∑ₙ cₙ zⁿ` entire, `cₙ ∈ ℝ`, `Ft[H(z), Pₖ(x)]` is, off the axis, the entire monogenic
function `∑_{n ≥ 2k+m−1} Cₙ CK[x^{n−(2k+m−1)} Pₖ(x)]`, `Cₙ = cₙ γ(n − (2k + m − 1)) ∈ ℝ`. -/
theorem fueterTransform_entire (hm : Odd m) (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (hH : ∀ z, HasSum (fun n => ((c n : ℝ) : ℂ) * z ^ n) (H z)) :
    SmoothCKMonogenicOnNhd (fueterEntireSeries m k c P) univ ∧
      (∀ p, HasSum (fun s => (c (s + (2 * k + m - 1)) * fueterPowerConstant m k s) •
          𝔈 (ckRealize m (ckExtension (polynomialPositionPower s P)) p))
        (𝔈 (fueterEntireSeries m k c P p))) ∧
      EqOn (fueterTransform m k H P) (fueterEntireSeries m k c P) {p | p.2 ≠ 0} := by
  have hm1 : 1 ≤ m := by obtain ⟨M, rfl⟩ := hm; omega
  refine ⟨smoothCKMonogenicOnNhd_fueterEntireSeries hm1 hP hH, hasSum_fueterEntireSeries hP hH,
    fun p hp => ?_⟩
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule _).1 hP
  have hp' := (mem_radialAxialDomain_upper (m := m)).2 (show p.2 ≠ 0 from hp)
  have hHd : Differentiable ℂ H := differentiable_of_forall_hasSum_pow hH
  set K := k + (m - 1) / 2
  set N₀ := 2 * k + m - 1
  set t := radialPlanePoint p.1 √(euclideanNormSq p.2)
  set z := planeToC t
  set r := √(euclideanNormSq p.2)
  set Q := cliffordPolynomialRealize m P p.2
  set om := r⁻¹ • ιₘ p.2
  -- the coefficients of `Ft[f]` at `p`
  set U : (ℂ → ℂ) → ℝ := fun f => ((N₀)‼ : ℝ) * ∑ ν ∈ range (K + 1),
    invCoordDerivCoeff K ν * (I ^ ν * iteratedDeriv ν f z).re / t 1 ^ (2 * K - ν)
  set V : (ℂ → ℂ) → ℝ := fun f => ((N₀)‼ : ℝ) * ∑ ν ∈ range (K + 1),
    invCoordDerivCoeff (K + 1) (ν + 1) * (I ^ ν * iteratedDeriv ν f z).im / t 1 ^ (2 * K - ν)
  have hFt : ∀ f : ℂ → ℂ, Differentiable ℂ f →
      𝔈 (fueterTransform m k f P p) = U f • 𝔈 Q + V f • 𝔈 (om * Q) := fun f hf => by
    rw [fueterTransform_eqOn_sum hm isOpen_upperHalfPlaneSet (fun z hz => hz) hf.differentiableOn
      hP hp']
    simp only [radialAxialMul, add_mul, smul_mul_assoc, one_mul, map_add, map_smul]
    simp only [U, V, om, Q, z, t, r, K, N₀, smul_mul_assoc, map_smul]
  -- termwise
  have hre : ∀ ν, HasSum (fun n => c n * (I ^ ν * iteratedDeriv ν (fun w : ℂ => w ^ n) z).re)
      (I ^ ν * iteratedDeriv ν H z).re := fun ν => by
    have := Complex.hasSum_re ((hasSum_iteratedDeriv_of_forall_hasSum_pow hH ν z).mul_left (I ^ ν))
    refine this.congr_fun fun n => ?_
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have him : ∀ ν, HasSum (fun n => c n * (I ^ ν * iteratedDeriv ν (fun w : ℂ => w ^ n) z).im)
      (I ^ ν * iteratedDeriv ν H z).im := fun ν => by
    have := Complex.hasSum_im ((hasSum_iteratedDeriv_of_forall_hasSum_pow hH ν z).mul_left (I ^ ν))
    refine this.congr_fun fun n => ?_
    rw [mul_left_comm, Complex.im_ofReal_mul]
  have hU : HasSum (fun n => c n * U (· ^ n)) (U H) := by
    have := (hasSum_sum fun ν (_ : ν ∈ range (K + 1)) =>
      ((hre ν).mul_left (invCoordDerivCoeff K ν)).div_const (t 1 ^ (2 * K - ν))).mul_left
        ((N₀)‼ : ℝ)
    refine this.congr_fun fun n => ?_
    simp only [U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  have hV : HasSum (fun n => c n * V (· ^ n)) (V H) := by
    have := (hasSum_sum fun ν (_ : ν ∈ range (K + 1)) =>
      ((him ν).mul_left (invCoordDerivCoeff (K + 1) (ν + 1))).div_const
        (t 1 ^ (2 * K - ν))).mul_left ((N₀)‼ : ℝ)
    refine this.congr_fun fun n => ?_
    simp only [V, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  have hall : HasSum (fun n => c n • 𝔈 (fueterTransform m k (· ^ n) P p))
      (𝔈 (fueterTransform m k H P p)) := by
    rw [hFt H hHd]
    refine ((hU.smul_const (𝔈 Q)).add (hV.smul_const (𝔈 (om * Q)))).congr_fun fun n => ?_
    rw [hFt _ (by fun_prop), smul_add, smul_smul, smul_smul]
  -- the powers
  have hpow : ∀ n, fueterTransform m k (· ^ n) P p =
      ckRealize m (ckLaplacian^[K] (ckPosition m ^ n * ckBoundaryLift P)) p := fun n => by
    rw [fueterTransform_pow_eq_ckRealize]
  have hlow : ∑ i ∈ range N₀, c i • 𝔈 (fueterTransform m k (· ^ i) P p) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hpow, ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_zero hPh hPm
      (by have := Finset.mem_range.1 hi; obtain ⟨M, rfl⟩ := hm; simp only [N₀, K] at *; omega),
      map_zero, Pi.zero_apply, map_zero, smul_zero]
  have hshift := (hasSum_nat_add_iff' N₀).2 hall
  rw [hlow, sub_zero] at hshift
  apply (euclideanCliffordCoordinateEquiv m).injective
  refine hshift.unique ((hasSum_fueterEntireSeries hP hH p).congr_fun fun s => ?_)
  rw [hpow, ckLaplacian_iterate_ckPosition_pow_eq_fueterPowerConstant hm hP s, map_smul,
    Pi.smul_apply, map_smul, smul_smul]

end CliffordAnalysis
