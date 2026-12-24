/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.AxialHarmonic
public import CliffordAnalysis.FunctionTheory.ConjugateHarmonic
public import CliffordAnalysis.GeneralizedPower.FueterSceElementary

/-!
# The harmonic generalized CK extension

[DG26, Theorem 3.1, (3.2), (3.3), p. 9; Remark 3.2 and Proposition 3.3, p. 11]. For two initial
functions `A₀`, `A₁` on the axis, the **harmonic generalized CK extension** is (3.2),

`HGCK[A₀, A₁](x₀, x) = Γ(m/2)(|x|∂₀/2)^{−m/2}[(|x|∂₀/2)J_{m/2−1}(|x|∂₀) A₀ + (m x/2) J_{m/2}(|x|∂₀) A₁]`

(`harmonicGeneralizedCK`), the two Bessel operators read through their power series as in
[DDG23, (2.8)] (`generalizedCKBesselEvenOp`, `generalizedCKBesselOddOp`): the first is the even part
of the generalized CK extension `GCK[A₀]`, the second, applied to `A₁ = 𝒜₁′`, its odd part
`x ∑ⱼ (−1)ʲ|x|^{2j} 𝒜₁^{(2j+1)}/P(2j+1)`. So, for a primitive `𝒜₁` of `A₁`,

`HGCK[A₀, A₁](x₀, x) = ½(GCK[A₀](x₀, x) + GCK[A₀](x₀, −x)) + (m/2)(GCK[𝒜₁](x₀, x) − GCK[𝒜₁](x₀, −x))`

(`harmonicGeneralizedCK_eq_half`), and everything follows from the monogenic extension: the series
`∑ⱼ xʲ A_j(x₀)` with the coefficients (3.5), (3.6) converges near the axis
(`hasSum_harmonicGeneralizedCK`), the extension is harmonic there, `GCK` being monogenic hence
harmonic and harmonicity surviving `x ↦ −x` (`exists_smoothCKHarmonicOnNhd_harmonicGeneralizedCK`),
and the initial functions are recovered by (3.3), `HGCK(x₀, 0) = A₀(x₀)`
(`harmonicGeneralizedCK_axis`) and `−(1/m)∂_x HGCK(x₀, 0) = A₁(x₀)`
(`smoothCKSpatialDirac_harmonicGeneralizedCK_axis`). The primitive is the termwise antiderivative of
the power series of `A₁` (`exists_primitive_powSeries`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The definition -/

/-- **The harmonic generalized CK extension of the couple `(A₀, A₁)`** [DG26, Theorem 3.1, (3.2),
p. 9]: `Γ(m/2)(|x|∂₀/2)^{−m/2}(|x|∂₀/2)J_{m/2−1}(|x|∂₀)[A₀] +
Γ(m/2)(|x|∂₀/2)^{−m/2}(m x/2)J_{m/2}(|x|∂₀)[A₁]`, the Bessel operators through their power series
in `|x|∂₀`, in coordinates. -/
def harmonicGeneralizedCK (n : ℕ) (A₀ A₁ : ℝ → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (generalizedCKBesselEvenOp n (euclideanNorm p.2) A₀ p.1 +
      (n : ℝ) • euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 *
          (euclideanCliffordCoordinateEquiv n).symm
            (generalizedCKBesselOddOp n (euclideanNorm p.2) A₁ p.1)))

theorem euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK
    (A₀ A₁ : ℝ → EuclideanCliffordCoordinates n) (p : ℝ × EuclideanPoint n) :
    𝔈 (harmonicGeneralizedCK n A₀ A₁ p) =
      generalizedCKBesselEvenOp n (euclideanNorm p.2) A₀ p.1 +
        (n : ℝ) • 𝔈 (ιₙ p.2 * (𝔈).symm (generalizedCKBesselOddOp n (euclideanNorm p.2) A₁ p.1)) := by
  rw [harmonicGeneralizedCK, LinearEquiv.apply_symm_apply]

/-- **The first initial function is the value on the axis** [DG26, Theorem 3.1, (3.3), p. 9]:
`HGCK[A₀, A₁](x₀, 0) = A₀(x₀)`. -/
theorem harmonicGeneralizedCK_axis (A₀ A₁ : ℝ → EuclideanCliffordCoordinates n) (t : ℝ) :
    𝔈 (harmonicGeneralizedCK n A₀ A₁ (t, 0)) = A₀ t := by
  rw [euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK]
  simp only [map_zero, zero_mul, smul_zero, add_zero, generalizedCKBesselEvenOp]
  rw [tsum_eq_single 0]
  · simp [generalizedCKEvenCoeff, appellDenominator, euclideanNorm, euclideanNormSq]
  · intro k hk
    simp [euclideanNorm, euclideanNormSq, zero_pow (by omega : 2 * k ≠ 0)]

/-- **[DG26, Remark 3.2, p. 11]**: `HGCK[A₀, A₁] = HGCK[A₀, 0] + HGCK[0, A₁]`. -/
theorem harmonicGeneralizedCK_add_zero (A₀ A₁ : ℝ → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) :
    harmonicGeneralizedCK n A₀ A₁ p =
      harmonicGeneralizedCK n A₀ 0 p + harmonicGeneralizedCK n 0 A₁ p := by
  apply (𝔈).injective
  have h0 : ∀ r t, generalizedCKBesselEvenOp n r (0 : ℝ → EuclideanCliffordCoordinates n) t = 0 :=
    fun r t => by simp [generalizedCKBesselEvenOp]
  have h1 : ∀ r t, generalizedCKBesselOddOp n r (0 : ℝ → EuclideanCliffordCoordinates n) t = 0 :=
    fun r t => by simp [generalizedCKBesselOddOp]
  simp only [map_add, euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK, h0, h1, map_zero,
    mul_zero, smul_zero, add_zero, zero_add]

/-! ## The even and odd parts of the generalized CK extension -/

/-- The term `(−x)ʲ g⁽ʲ⁾/P(j)` is `(−1)ʲ` times the term at `x`. -/
theorem generalizedCKAxisTerm_neg (g : ℝ → EuclideanCliffordCoordinates n) (t : ℝ)
    (x : EuclideanPoint n) (j : ℕ) :
    generalizedCKAxisTerm g t (-x) j = ((-1 : ℝ) ^ j) • generalizedCKAxisTerm g t x j := by
  rw [generalizedCKAxisTerm, generalizedCKAxisTerm, map_neg, neg_pow, ← map_smul]
  congr 1
  have h : ∀ Y : EuclideanCliffordAlgebra n, (-1 : EuclideanCliffordAlgebra n) ^ j * Y =
      ((-1 : ℝ) ^ j) • Y := fun Y => by rw [Algebra.smul_def]; simp
  rw [mul_assoc, h]

theorem summable_generalizedCKAxisTerm_neg {g : ℝ → EuclideanCliffordCoordinates n} {t : ℝ}
    {x : EuclideanPoint n} (h : Summable (generalizedCKAxisTerm g t x)) :
    Summable (generalizedCKAxisTerm g t (-x)) := by
  rw [← summable_norm_iff] at h ⊢
  refine h.congr fun j => ?_
  rw [generalizedCKAxisTerm_neg, norm_smul]
  simp

/-- `BesselOddOp` only sees the derivatives of its function at the point. -/
theorem generalizedCKBesselOddOp_congr {f g : ℝ → EuclideanCliffordCoordinates n} {t : ℝ}
    (h : f =ᶠ[𝓝 t] g) (r : ℝ) :
    generalizedCKBesselOddOp n r f t = generalizedCKBesselOddOp n r g t := by
  simp only [generalizedCKBesselOddOp]
  refine tsum_congr fun k => ?_
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    (h.iteratedFDeriv ℝ (2 * k)).eq_of_nhds]

theorem generalizedCKBesselEvenOp_congr {f g : ℝ → EuclideanCliffordCoordinates n} {t : ℝ}
    (h : f =ᶠ[𝓝 t] g) (r : ℝ) :
    generalizedCKBesselEvenOp n r f t = generalizedCKBesselEvenOp n r g t := by
  simp only [generalizedCKBesselEvenOp]
  refine tsum_congr fun k => ?_
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    (h.iteratedFDeriv ℝ (2 * k)).eq_of_nhds]

/-- **The harmonic extension through the monogenic one**: if `f₀ = A₀` and `g′ = A₁` near `t` and
the series of `GCK[f₀]` and `GCK[g]` converge at `(t, x)`, then `HGCK[A₀, A₁](t, x)` is
`½(∑ⱼ xʲ f₀⁽ʲ⁾/P(j) + ∑ⱼ (−x)ʲ f₀⁽ʲ⁾/P(j)) + (n/2)(∑ⱼ xʲ g⁽ʲ⁾/P(j) − ∑ⱼ (−x)ʲ g⁽ʲ⁾/P(j))`. -/
theorem harmonicGeneralizedCK_eq_half {A₀ A₁ f₀ g : ℝ → EuclideanCliffordCoordinates n} {t : ℝ}
    {x : EuclideanPoint n} (hf : f₀ =ᶠ[𝓝 t] A₀) (hg : deriv g =ᶠ[𝓝 t] A₁)
    (h0 : Summable (generalizedCKAxisTerm f₀ t x)) (h1 : Summable (generalizedCKAxisTerm g t x)) :
    𝔈 (harmonicGeneralizedCK n A₀ A₁ (t, x)) =
      (1 / 2 : ℝ) • (∑' j, generalizedCKAxisTerm f₀ t x j + ∑' j, generalizedCKAxisTerm f₀ t (-x) j)
        + ((n : ℝ) / 2) •
          (∑' j, generalizedCKAxisTerm g t x j - ∑' j, generalizedCKAxisTerm g t (-x) j) := by
  rw [tsum_generalizedCK_eq_bessel f₀ t x h0,
    tsum_generalizedCK_eq_bessel f₀ t (-x) (summable_generalizedCKAxisTerm_neg h0),
    tsum_generalizedCK_eq_bessel g t x h1,
    tsum_generalizedCK_eq_bessel g t (-x) (summable_generalizedCKAxisTerm_neg h1),
    euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK, euclideanNorm_neg,
    generalizedCKBesselEvenOp_congr hf, generalizedCKBesselOddOp_congr hg]
  simp only [map_neg, neg_mul]
  module

/-! ## The primitive of a power series -/

/-- **A primitive of a convergent power series**: if `A₁ = ∑ₖ (s − t₀)ᵏ cₖ` on `|s − t₀| < R`, the
series `∑ₖ (s − t₀)^{k+1} cₖ/(k + 1)` converges with the same radius and has derivative `A₁` there. -/
theorem exists_primitive_powSeries {A₁ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ}
    (hA : AnalyticAt ℝ A₁ t₀) :
    ∃ R > 0, ∃ d : ℕ → EuclideanCliffordAlgebra n,
      (∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (d k)‖ * r ^ k) ∧
        ∀ s, |s - t₀| < R → HasDerivAt (fun s => ∑' k, (s - t₀) ^ k • 𝔈 (d k)) (A₁ s) s := by
  obtain ⟨R, hR, c, hc, hfc⟩ := exists_powSeries_of_analyticAt hA
  set d : ℕ → EuclideanCliffordAlgebra n := fun k =>
    Nat.casesOn (motive := fun _ => EuclideanCliffordAlgebra n) k 0
      fun k => (((k : ℝ) + 1)⁻¹) • c k with hd
  have hd0 : d 0 = 0 := rfl
  have hds : ∀ k, d (k + 1) = (((k : ℝ) + 1)⁻¹) • c k := fun k => rfl
  have hsum : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (d k)‖ * r ^ k := by
    intro r hr hrR
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((hc r hr hrR).mul_left r)
    rw [hds, map_smul, norm_smul, pow_succ, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
    have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])
    have h2 : 0 ≤ ‖𝔈 (c k)‖ * r ^ k := by positivity
    calc ((k : ℝ) + 1)⁻¹ * ‖𝔈 (c k)‖ * (r ^ k * r) ≤ 1 * ‖𝔈 (c k)‖ * (r ^ k * r) := by gcongr
      _ = r * (‖𝔈 (c k)‖ * r ^ k) := by ring
  refine ⟨R, hR, d, hsum, fun s hs => ?_⟩
  have h := hasDerivAt_powDerivSeries (v := fun k => 𝔈 (d k)) hsum 0 hs
  have e0 : powDerivSeries t₀ (fun k => 𝔈 (d k)) 0 = fun s => ∑' k, (s - t₀) ^ k • 𝔈 (d k) := by
    funext s'
    simp [powDerivSeries]
  have e1 : powDerivSeries t₀ (fun k => 𝔈 (d k)) 1 s = A₁ s := by
    rw [hfc s hs, powDerivSeries]
    refine tsum_congr fun a => ?_
    rw [hds, map_smul, smul_smul]
    congr 1
    rw [Nat.descFactorial_one]
    push_cast
    field_simp
  rw [e0, e1] at h
  exact h

/-! ## Near an axis point -/

/-- `ofReal r < ofReal R ↔ r < R` for `R > 0`, on the diamonds `|x₀ − t₀| + |x| < R`. -/
private theorem diamond_eq {t₀ R : ℝ} (hR : 0 < R) :
    {p : ℝ × EuclideanPoint n | ENNReal.ofReal (|p.1 - t₀| + euclideanNorm p.2) <
      ENNReal.ofReal R} = {p | |p.1 - t₀| + euclideanNorm p.2 < R} := by
  ext p
  simp [ENNReal.ofReal_lt_ofReal_iff hR]

private theorem isOpen_diamond (t₀ R : ℝ) :
    IsOpen {p : ℝ × EuclideanPoint n | |p.1 - t₀| + euclideanNorm p.2 < R} :=
  isOpen_lt ((continuous_fst.sub continuous_const).abs.add
    (continuous_euclideanNorm.comp continuous_snd)) continuous_const

/-- The generalized CK extension of a convergent power series is monogenic on its diamond. -/
theorem smoothCKMonogenicOnNhd_generalizedCKSeries_diamond (hn : n ≠ 0) (t₀ : ℝ) {R : ℝ}
    (hR : 0 < R) {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) :
    SmoothCKMonogenicOnNhd (generalizedCKSeries t₀ c)
      {p | |p.1 - t₀| + euclideanNorm p.2 < R} := by
  rw [← diamond_eq hR]
  exact smoothCKMonogenicOnNhd_generalizedCKSeries hn t₀
    (fun r hr => hc r r.2 ((ENNReal.ofReal_lt_ofReal_iff hR).1 (by simpa using hr)))

/-- **The local data of the harmonic extension at an axis point**: for `A₀`, `A₁` analytic at `t₀`,
power series `A₀ = ∑ₖ (s − t₀)ᵏ cₖ` and a primitive `g = ∑ₖ (s − t₀)ᵏ dₖ`, `g′ = A₁`, on a common
interval `|s − t₀| < R`, and on the diamond `|x₀ − t₀| + |x| < R`
`HGCK[A₀, A₁] = ½(G_c + G_c ∘ ρ) + (n/2)(G_d − G_d ∘ ρ)`, `G = generalizedCKSeries`, `ρ(x₀, x) =
(x₀, −x)`. -/
theorem exists_harmonicGeneralizedCK_eq_generalizedCKSeries (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (h₀ : AnalyticAt ℝ A₀ t₀)
    (h₁ : AnalyticAt ℝ A₁ t₀) :
    ∃ R > 0, ∃ c d : ℕ → EuclideanCliffordAlgebra n,
      (∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) ∧
      (∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (d k)‖ * r ^ k) ∧
      (∀ s, |s - t₀| < R → A₀ s = ∑' k, (s - t₀) ^ k • 𝔈 (c k)) ∧
      (∀ s, |s - t₀| < R → HasDerivAt (fun s => ∑' k, (s - t₀) ^ k • 𝔈 (d k)) (A₁ s) s) ∧
      ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < R →
        harmonicGeneralizedCK n A₀ A₁ p =
          (1 / 2 : ℝ) • (generalizedCKSeries t₀ c p + generalizedCKSeries t₀ c (p.1, -p.2)) +
            ((n : ℝ) / 2) • (generalizedCKSeries t₀ d p - generalizedCKSeries t₀ d (p.1, -p.2)) := by
  obtain ⟨R₀, hR₀, c, hc, hfc⟩ := exists_powSeries_of_analyticAt h₀
  obtain ⟨R₁, hR₁, d, hd, hgd⟩ := exists_primitive_powSeries h₁
  set R := min R₀ R₁
  have hc' : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k := fun r hr hrR =>
    hc r hr (hrR.trans_le (min_le_left _ _))
  have hd' : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (d k)‖ * r ^ k := fun r hr hrR =>
    hd r hr (hrR.trans_le (min_le_right _ _))
  refine ⟨R, lt_min hR₀ hR₁, c, d, hc', hd',
    fun s hs => hfc s (hs.trans_le (min_le_left _ _)),
    fun s hs => hgd s (hs.trans_le (min_le_right _ _)), fun p hp => ?_⟩
  have hp1 : |p.1 - t₀| < R := lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hp
  have hp' : |(p.1, -p.2).1 - t₀| + euclideanNorm (p.1, -p.2).2 < R := by
    simpa [euclideanNorm_neg] using hp
  have hI : IsOpen {s : ℝ | |s - t₀| < R} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  set f₀ : ℝ → EuclideanCliffordCoordinates n := fun s => ∑' k, (s - t₀) ^ k • 𝔈 (c k)
  set g : ℝ → EuclideanCliffordCoordinates n := fun s => ∑' k, (s - t₀) ^ k • 𝔈 (d k)
  have hf : f₀ =ᶠ[𝓝 p.1] A₀ := by
    filter_upwards [hI.mem_nhds hp1] with s hs
    exact (hfc s (hs.trans_le (min_le_left _ _))).symm
  have hg : deriv g =ᶠ[𝓝 p.1] A₁ := by
    filter_upwards [hI.mem_nhds hp1] with s hs
    exact (hgd s (hs.trans_le (min_le_right _ _))).deriv
  apply (𝔈).injective
  rw [harmonicGeneralizedCK_eq_half hf hg (summable_generalizedCKAxisTerm hn t₀ hc' hp)
      (summable_generalizedCKAxisTerm hn t₀ hd' hp), map_add, map_smul, map_smul, map_add,
    map_sub, generalizedCKSeries_eq_tsum_iteratedDeriv hn t₀ hc' hp,
    generalizedCKSeries_eq_tsum_iteratedDeriv hn t₀ hc' hp',
    generalizedCKSeries_eq_tsum_iteratedDeriv hn t₀ hd' hp,
    generalizedCKSeries_eq_tsum_iteratedDeriv hn t₀ hd' hp']
  rfl

/-- **The harmonic extension is harmonic on the diamond** about an axis point where `A₀`, `A₁` are
analytic, `n ≥ 1`. -/
theorem exists_smoothCKHarmonicOnNhd_harmonicGeneralizedCK_diamond (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (h₀ : AnalyticAt ℝ A₀ t₀)
    (h₁ : AnalyticAt ℝ A₁ t₀) :
    ∃ R > 0, SmoothCKHarmonicOnNhd (harmonicGeneralizedCK n A₀ A₁)
      {p | |p.1 - t₀| + euclideanNorm p.2 < R} := by
  obtain ⟨R, hR, c, d, hc, hd, -, -, hEq⟩ :=
    exists_harmonicGeneralizedCK_eq_generalizedCKSeries hn h₀ h₁
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  set Ω : Set (ℝ × EuclideanPoint n) := {p | |p.1 - t₀| + euclideanNorm p.2 < R}
  have hΩ : IsOpen Ω := isOpen_diamond t₀ R
  have hρ : (fun p : ℝ × EuclideanPoint n => (p.1, -p.2)) ⁻¹' Ω = Ω := by
    ext p; simp [Ω, euclideanNorm_neg]
  have hGc := (smoothCKMonogenicOnNhd_generalizedCKSeries_diamond hn t₀ hR hc).smoothCKHarmonicOnNhd
    hΩ
  have hGd := (smoothCKMonogenicOnNhd_generalizedCKSeries_diamond hn t₀ hR hd).smoothCKHarmonicOnNhd
    hΩ
  have hGc' := hGc.comp_reflect hn1 hΩ
  have hGd' := hGd.comp_reflect hn1 hΩ
  rw [hρ] at hGc' hGd'
  have h := ((hGc.add hn1 hΩ hGc').const_smul hn1 hΩ (1 / 2)).add hn1 hΩ
    ((hGd.sub hn1 hΩ hGd').const_smul hn1 hΩ ((n : ℝ) / 2))
  exact ⟨R, hR, h.congr hΩ fun p hp => (hEq p hp).symm⟩

/-- **The harmonic generalized CK extension exists** [DG26, Theorem 3.1, p. 9], `n ≥ 1`: for
`A₀`, `A₁` real-analytic near every point of `Ω₁ ⊆ ℝ`, `HGCK[A₀, A₁]` is harmonic on an axially
symmetric open neighbourhood `axialDomain n V` of `Ω₁ × {0}`. -/
theorem exists_smoothCKHarmonicOnNhd_harmonicGeneralizedCK (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} {Ω₁ : Set ℝ} (h₀ : AnalyticOnNhd ℝ A₀ Ω₁)
    (h₁ : AnalyticOnNhd ℝ A₁ Ω₁) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (∀ t ∈ Ω₁, (t, (0 : ℝ)) ∈ V) ∧
      SmoothCKHarmonicOnNhd (harmonicGeneralizedCK n A₀ A₁) (axialDomain n V) := by
  choose! R hR hH using fun t ht =>
    exists_smoothCKHarmonicOnNhd_harmonicGeneralizedCK_diamond hn (h₀ t ht) (h₁ t ht)
  set W : ℝ → Set (ℝ × ℝ) := fun t => {q | |q.1 - t| + Real.sqrt q.2 < R t}
  have hWo : ∀ t, IsOpen (W t) := fun t =>
    isOpen_lt ((continuous_fst.sub continuous_const).abs.add
      (Real.continuous_sqrt.comp continuous_snd)) continuous_const
  refine ⟨⋃ t ∈ Ω₁, W t, isOpen_biUnion fun t _ => hWo t, fun t ht =>
    Set.mem_biUnion ht (by simp [W, hR t ht]), fun p hp => ?_⟩
  rw [mem_axialDomain] at hp
  obtain ⟨t, ht, hpt⟩ := Set.mem_iUnion₂.1 hp
  exact hH t ht p hpt

/-! ## Derivatives of the even–odd combination -/

/-- The spatial reflection `ρ(x₀, x) = (x₀, −x)` as a continuous linear map. -/
def spatialReflectionCLM (n : ℕ) : (ℝ × EuclideanPoint n) →L[ℝ] (ℝ × EuclideanPoint n) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (-ContinuousLinearMap.id ℝ (EuclideanPoint n))

@[simp]
private theorem spatialReflectionCLM_apply (p : ℝ × EuclideanPoint n) :
    spatialReflectionCLM n p = (p.1, -p.2) := rfl

/-- **`D̄` and `D` of `½(G_c + G_c ∘ ρ) + (n/2)(G_d − G_d ∘ ρ)`** for `G_c`, `G_d` monogenic on a
`ρ`-invariant open `Ω`: `D̄ H = ∂₀G_c + n ∂₀G_d` on `Ω` (as `D̄(G ∘ ρ) = (D G) ∘ ρ = 0`), and on the
axis `D H = −n ∂₀G_d`. -/
theorem smoothCKConjugateDirac_half {Gc Gd H : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hρ : ∀ p ∈ Ω, (p.1, -p.2) ∈ Ω)
    (hc : SmoothCKMonogenicOnNhd Gc Ω) (hd : SmoothCKMonogenicOnNhd Gd Ω)
    (hH : ∀ p ∈ Ω, H p = (1 / 2 : ℝ) • (Gc p + Gc (p.1, -p.2)) +
      ((n : ℝ) / 2) • (Gd p - Gd (p.1, -p.2))) {p : ℝ × EuclideanPoint n} (hp : p ∈ Ω) :
    smoothCKConjugateDirac H p =
        smoothCKTimeDerivative Gc p + (n : ℝ) • smoothCKTimeDerivative Gd p ∧
      (p.2 = 0 → smoothCKSpatialDirac H p = -((n : ℝ) • smoothCKTimeDerivative Gd p)) := by
  set Φc := ckCoordinates Gc
  set Φd := ckCoordinates Gd
  set ρL := spatialReflectionCLM n
  have hdc : ∀ q ∈ Ω, DifferentiableAt ℝ Φc q := fun q hq =>
    (hc q hq).1.differentiableAt (by simp)
  have hdd : ∀ q ∈ Ω, DifferentiableAt ℝ Φd q := fun q hq =>
    (hd q hq).1.differentiableAt (by simp)
  have hpρ : ρL p ∈ Ω := hρ p hp
  set L := (1 / 2 : ℝ) • (fderiv ℝ Φc p + (fderiv ℝ Φc (ρL p)).comp ρL) +
    ((n : ℝ) / 2) • (fderiv ℝ Φd p - (fderiv ℝ Φd (ρL p)).comp ρL) with hLdef
  have hL : HasFDerivAt (ckCoordinates H) L p := by
    have e : (fun q => (1 / 2 : ℝ) • (Φc q + Φc (ρL q)) + ((n : ℝ) / 2) • (Φd q - Φd (ρL q)))
        =ᶠ[𝓝 p] ckCoordinates H := by
      filter_upwards [hΩ.mem_nhds hp] with q hq
      simp only [ckCoordinates, hH q hq, map_add, map_smul, map_sub, Φc, Φd, ρL,
        spatialReflectionCLM_apply]
    have h2 : HasFDerivAt (fun q => Φc (ρL q)) ((fderiv ℝ Φc (ρL p)).comp ρL) p :=
      (hdc _ hpρ).hasFDerivAt.comp p ρL.hasFDerivAt
    have h4 : HasFDerivAt (fun q => Φd (ρL q)) ((fderiv ℝ Φd (ρL p)).comp ρL) p :=
      (hdd _ hpρ).hasFDerivAt.comp p ρL.hasFDerivAt
    exact ((((hdc p hp).hasFDerivAt.add h2).const_smul (1 / 2 : ℝ)).add
      (((hdd p hp).hasFDerivAt.sub h4).const_smul ((n : ℝ) / 2))).congr_of_eventuallyEq e.symm
  -- monogenicity in coordinates
  have hmono : ∀ (G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n),
      SmoothCKMonogenicOnNhd G Ω → ∀ q ∈ Ω,
        fderiv ℝ (ckCoordinates G) q ((1 : ℝ), (0 : EuclideanPoint n)) +
          ∑ j, cliffordCoordinateMulι j
            (fderiv ℝ (ckCoordinates G) q ((0 : ℝ), standardBasisVector j)) = 0 := by
    intro G hG q hq
    rw [← euclideanCliffordCoordinateEquiv_smoothCKDirac ((hG q hq).1.differentiableAt (by simp)),
      (hG q hq).2, map_zero]
  have hA : fderiv ℝ Φc p ((1 : ℝ), (0 : EuclideanPoint n)) + ∑ j, cliffordCoordinateMulι j
      (fderiv ℝ Φc p ((0 : ℝ), standardBasisVector j)) = 0 := hmono Gc hc p hp
  have hB : fderiv ℝ Φc (ρL p) ((1 : ℝ), (0 : EuclideanPoint n)) + ∑ j, cliffordCoordinateMulι j
      (fderiv ℝ Φc (ρL p) ((0 : ℝ), standardBasisVector j)) = 0 := hmono Gc hc _ hpρ
  have hC : fderiv ℝ Φd p ((1 : ℝ), (0 : EuclideanPoint n)) + ∑ j, cliffordCoordinateMulι j
      (fderiv ℝ Φd p ((0 : ℝ), standardBasisVector j)) = 0 := hmono Gd hd p hp
  have hE : fderiv ℝ Φd (ρL p) ((1 : ℝ), (0 : EuclideanPoint n)) + ∑ j, cliffordCoordinateMulι j
      (fderiv ℝ Φd (ρL p) ((0 : ℝ), standardBasisVector j)) = 0 := hmono Gd hd _ hpρ
  have hL0 : L ((1 : ℝ), (0 : EuclideanPoint n)) =
      (1 / 2 : ℝ) • (fderiv ℝ Φc p (1, 0) + fderiv ℝ Φc (ρL p) (1, 0)) +
        ((n : ℝ) / 2) • (fderiv ℝ Φd p (1, 0) - fderiv ℝ Φd (ρL p) (1, 0)) := by
    simp [hLdef, ρL]
  have hLj : ∀ j, cliffordCoordinateMulι j (L ((0 : ℝ), standardBasisVector j)) =
      (1 / 2 : ℝ) • (cliffordCoordinateMulι j (fderiv ℝ Φc p (0, standardBasisVector j)) -
          cliffordCoordinateMulι j (fderiv ℝ Φc (ρL p) (0, standardBasisVector j))) +
        ((n : ℝ) / 2) • (cliffordCoordinateMulι j (fderiv ℝ Φd p (0, standardBasisVector j)) +
          cliffordCoordinateMulι j (fderiv ℝ Φd (ρL p) (0, standardBasisVector j))) := by
    intro j
    have hneg : ρL ((0 : ℝ), standardBasisVector j) = -((0 : ℝ), standardBasisVector j) := by
      simp [ρL]
    rw [hLdef]
    simp only [FunLike.coe_add, FunLike.coe_smul,
      FunLike.coe_sub, ContinuousLinearMap.coe_comp, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, Function.comp_apply, hneg, map_neg, map_add, map_smul, map_sub]
    module
  have hsum : ∑ j, cliffordCoordinateMulι j (L ((0 : ℝ), standardBasisVector j)) =
      (1 / 2 : ℝ) • (∑ j, cliffordCoordinateMulι j (fderiv ℝ Φc p (0, standardBasisVector j)) -
          ∑ j, cliffordCoordinateMulι j (fderiv ℝ Φc (ρL p) (0, standardBasisVector j))) +
        ((n : ℝ) / 2) • (∑ j, cliffordCoordinateMulι j (fderiv ℝ Φd p (0, standardBasisVector j)) +
          ∑ j, cliffordCoordinateMulι j (fderiv ℝ Φd (ρL p) (0, standardBasisVector j))) := by
    rw [Finset.sum_congr rfl fun j _ => hLj j, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hdH : DifferentiableAt ℝ (ckCoordinates H) p := hL.differentiableAt
  refine ⟨(𝔈).injective ?_, fun h0 => (𝔈).injective ?_⟩
  · rw [euclideanCliffordCoordinateEquiv_smoothCKConjugateDirac hdH, hL.fderiv, hsum, hL0,
      map_add, map_smul, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative (hdc p hp),
      euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative (hdd p hp)]
    linear_combination (norm := module) (-1 / 2 : ℝ) • hA + (1 / 2 : ℝ) • hB -
      ((n : ℝ) / 2) • hC - ((n : ℝ) / 2) • hE
  · have hpp : ρL p = p := by
      rw [spatialReflectionCLM_apply]
      exact Prod.ext rfl (by simp [h0])
    rw [euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hdH, hL.fderiv, hsum, hpp,
      map_neg, map_smul, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative (hdd p hp)]
    linear_combination (norm := module) (n : ℝ) • hC

/-! ## Recovering the second initial function -/

/-- A power series about `t₀` converging below `R > 0` is analytic at `t₀`. -/
theorem analyticAt_powSeries {t₀ R : ℝ} (hR : 0 < R) {d : ℕ → EuclideanCliffordAlgebra n}
    (hd : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (d k)‖ * r ^ k) :
    AnalyticAt ℝ (fun s => ∑' k, (s - t₀) ^ k • 𝔈 (d k)) t₀ := by
  have h := analyticAt_tsum_pow_smul (v := fun k => 𝔈 (d k)) (half_pos hR)
    (hd (R / 2) (by positivity) (by linarith))
  have h0 : AnalyticAt ℝ (fun s : ℝ => s - t₀) t₀ := analyticAt_id.sub analyticAt_const
  exact h.comp_of_eq h0 (by simp)

/-- **The second initial function is recovered by `−(1/m) ∂_x` on the axis** [DG26, Theorem 3.1,
(3.3), p. 9], `n ≥ 1`: `∂_x HGCK[A₀, A₁](x₀, 0) = −n A₁(x₀)` where `A₀`, `A₁` are analytic. -/
theorem smoothCKSpatialDirac_harmonicGeneralizedCK_axis (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} {t : ℝ} (h₀ : AnalyticAt ℝ A₀ t)
    (h₁ : AnalyticAt ℝ A₁ t) :
    𝔈 (smoothCKSpatialDirac (harmonicGeneralizedCK n A₀ A₁) (t, 0)) = -((n : ℝ) • A₁ t) := by
  obtain ⟨R, hR, c, d, hc, hd, -, hgd, hEq⟩ :=
    exists_harmonicGeneralizedCK_eq_generalizedCKSeries hn h₀ h₁
  set Ω : Set (ℝ × EuclideanPoint n) := {p | |p.1 - t| + euclideanNorm p.2 < R}
  have hρ : ∀ p ∈ Ω, (p.1, -p.2) ∈ Ω := fun p hp => by simpa [Ω, euclideanNorm_neg] using hp
  have htΩ : ((t, 0) : ℝ × EuclideanPoint n) ∈ Ω := by
    simp [Ω, hR, euclideanNorm, euclideanNormSq]
  have h := (smoothCKConjugateDirac_half (isOpen_diamond t R) hρ
    (smoothCKMonogenicOnNhd_generalizedCKSeries_diamond hn t hR hc)
    (smoothCKMonogenicOnNhd_generalizedCKSeries_diamond hn t hR hd) hEq htΩ).2 rfl
  rw [h, map_neg, map_smul]
  congr 2
  -- `∂₀ G_d` on the axis is the derivative of the axis values, `A₁`
  have hdiff : DifferentiableAt ℝ (ckCoordinates (generalizedCKSeries t d)) (t, 0) :=
    ((smoothCKMonogenicOnNhd_generalizedCKSeries_diamond hn t hR hd) _ htΩ).1.differentiableAt
      (by simp)
  rw [euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hdiff]
  have hl : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × EuclideanPoint n)) ((1 : ℝ), 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  have h1 := hdiff.hasFDerivAt.comp_hasDerivAt t hl
  have h2 : (ckCoordinates (generalizedCKSeries t d) ∘ fun s : ℝ => ((s, 0) :
      ℝ × EuclideanPoint n)) = fun s => ∑' k, (s - t) ^ k • 𝔈 (d k) := by
    funext s
    simp [ckCoordinates, generalizedCKSeries_axis]
  rw [h2] at h1
  exact h1.unique (hgd t (by simpa using hR))

/-! ## The conjugate Cauchy–Riemann operator -/

/-- **`D̄ HGCK[A₀, A₁] = GCK[A₀′] + m GCK[A₁]`** near every axis point where `A₀`, `A₁` are
analytic, `n ≥ 1`: the lower squares of the diagrams (5.6) and (5.14) of [DG26, pp. 15, 17] along
the couples `(A₀, 0)` and `(0, A₁)`. -/
theorem smoothCKConjugateDirac_harmonicGeneralizedCK (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (h₀ : AnalyticAt ℝ A₀ t₀)
    (h₁ : AnalyticAt ℝ A₁ t₀) :
    ∃ ε > 0, EqOn (smoothCKConjugateDirac (harmonicGeneralizedCK n A₀ A₁))
      (fun p => generalizedCKAnalytic (deriv A₀) p + (n : ℝ) • generalizedCKAnalytic A₁ p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨R, hR, c, d, hc, hd, hfc, hgd, hEq⟩ :=
    exists_harmonicGeneralizedCK_eq_generalizedCKSeries hn h₀ h₁
  set g : ℝ → EuclideanCliffordCoordinates n := fun s => ∑' k, (s - t₀) ^ k • 𝔈 (d k)
  have hg : AnalyticAt ℝ g t₀ := analyticAt_powSeries hR hd
  obtain ⟨ε₁, hε₁, hT₀⟩ := smoothCKTimeDerivative_generalizedCKAnalytic hn h₀
  obtain ⟨ε₂, hε₂, hTg⟩ := smoothCKTimeDerivative_generalizedCKAnalytic hn hg
  set Ω : Set (ℝ × EuclideanPoint n) := {p | |p.1 - t₀| + euclideanNorm p.2 < R}
  have hΩ : IsOpen Ω := isOpen_diamond t₀ R
  have hρ : ∀ p ∈ Ω, (p.1, -p.2) ∈ Ω := fun p hp => by simpa [Ω, euclideanNorm_neg] using hp
  set ε := min (min ε₁ ε₂) (generalizedCKRadius R)
  refine ⟨ε, lt_min (lt_min hε₁ hε₂) (generalizedCKRadius_pos hR), fun p hp => ?_⟩
  have hpΩ : p ∈ Ω := abs_add_euclideanNorm_lt_of_mem hR (min_le_right _ _) hp
  have hp1 : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₁) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp
  have hp2 : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₂) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp
  rw [(smoothCKConjugateDirac_half hΩ hρ
    (smoothCKMonogenicOnNhd_generalizedCKSeries_diamond hn t₀ hR hc)
    (smoothCKMonogenicOnNhd_generalizedCKSeries_diamond hn t₀ hR hd) hEq hpΩ).1]
  -- on the diamond the two series are `GCK[A₀]` and `GCK[g]`
  have ec : generalizedCKSeries t₀ c =ᶠ[𝓝 p] generalizedCKAnalytic A₀ := by
    filter_upwards [hΩ.mem_nhds hpΩ] with q hq
    exact generalizedCKSeries_eq_generalizedCKAnalytic hn hc hfc hq
  have ed : generalizedCKSeries t₀ d =ᶠ[𝓝 p] generalizedCKAnalytic g := by
    filter_upwards [hΩ.mem_nhds hpΩ] with q hq
    exact generalizedCKSeries_eq_generalizedCKAnalytic hn hd (fun s _ => rfl) hq
  have hp1' : |p.1 - t₀| < R :=
    lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hpΩ
  have hI : IsOpen {s : ℝ | |s - t₀| < R} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hdg : deriv g =ᶠ[𝓝 p.1] A₁ := by
    filter_upwards [hI.mem_nhds hp1'] with s hs
    exact (hgd s hs).deriv
  rw [smoothCKTimeDerivative_congr_of_eventuallyEq ec,
    smoothCKTimeDerivative_congr_of_eventuallyEq ed, hT₀ hp1, hTg hp2,
    generalizedCKAnalytic_congr hdg]

/-- **[DG26, (5.6) and (5.14), pp. 15, 17], the lower squares as printed fail**: `D̄ ∘ HGCK =
GCK ∘ ∂₀P₁` would give `D̄ HGCK[0, 1] = GCK[0] = 0`, but `HGCK[0, 1] = x` and `D̄ x = m`. -/
theorem smoothCKConjugateDirac_harmonicGeneralizedCK_zero_one (hn : n ≠ 0) (t : ℝ) :
    𝔈 (smoothCKConjugateDirac (harmonicGeneralizedCK n 0 fun _ => 𝔈 1) (t, 0)) =
      (n : ℝ) • 𝔈 1 := by
  obtain ⟨ε, hε, h⟩ := smoothCKConjugateDirac_harmonicGeneralizedCK hn (t₀ := t)
    (A₀ := 0) (A₁ := fun _ => 𝔈 1) analyticAt_const analyticAt_const
  rw [h (by simp [mem_axialDomain, euclideanNormSq, hε])]
  have e0 : deriv (0 : ℝ → EuclideanCliffordCoordinates n) = 0 := by
    funext s; simp
  rw [e0, map_add, map_smul]
  simp [generalizedCKAnalytic_axis]

/-! ## The generalized CK extension through the harmonic one -/

theorem generalizedCKAxisTerm_zero (t : ℝ) (x : EuclideanPoint n) (j : ℕ) :
    generalizedCKAxisTerm (0 : ℝ → EuclideanCliffordCoordinates n) t x j = 0 := by
  simp [generalizedCKAxisTerm]

/-- **[DG26, Proposition 3.3, (3.10), p. 11]**: `GCK[A₀] = HGCK[A₀, 0] + (1/m) HGCK[0, ∂₀A₀]`,
wherever the series of `GCK[A₀]` converges, `n ≥ 1`. -/
theorem generalizedCKAnalytic_eq_harmonicGeneralizedCK_add (hn : n ≠ 0)
    (A₀ : ℝ → EuclideanCliffordCoordinates n) {p : ℝ × EuclideanPoint n}
    (h : Summable (generalizedCKAxisTerm A₀ p.1 p.2)) :
    generalizedCKAnalytic A₀ p = harmonicGeneralizedCK n A₀ 0 p +
      (1 / (n : ℝ)) • harmonicGeneralizedCK n 0 (deriv A₀) p := by
  have hz : Summable (generalizedCKAxisTerm (0 : ℝ → EuclideanCliffordCoordinates n) p.1 p.2) := by
    have e : generalizedCKAxisTerm (0 : ℝ → EuclideanCliffordCoordinates n) p.1 p.2 = 0 :=
      funext (generalizedCKAxisTerm_zero _ _)
    rw [e]; exact summable_zero
  have hd0 : deriv (0 : ℝ → EuclideanCliffordCoordinates n) = 0 := by
    funext s; simp
  have e1 := harmonicGeneralizedCK_eq_half (A₀ := A₀) (A₁ := 0) (f₀ := A₀) (g := 0)
    (t := p.1) (x := p.2) EventuallyEq.rfl (by rw [hd0]) h hz
  have e2 := harmonicGeneralizedCK_eq_half (A₀ := 0) (A₁ := deriv A₀) (f₀ := 0) (g := A₀)
    (t := p.1) (x := p.2) EventuallyEq.rfl EventuallyEq.rfl hz h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  apply (𝔈).injective
  rw [map_add, map_smul, e1, e2]
  simp only [generalizedCKAxisTerm_zero, tsum_zero, sub_self, smul_zero, add_zero, zero_add]
  rw [show 𝔈 (generalizedCKAnalytic A₀ p) = ∑' j, generalizedCKAxisTerm A₀ p.1 p.2 j by
    rw [generalizedCKAnalytic, LinearEquiv.apply_symm_apply]; rfl]
  have key : ∀ X : EuclideanCliffordCoordinates n,
      (1 / (n : ℝ)) • (((n : ℝ) / 2) • X) = (1 / 2 : ℝ) • X := fun X => by
    rw [smul_smul]; congr 1; field_simp
  rw [key]
  module

end CliffordAnalysis
