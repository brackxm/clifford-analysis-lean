/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.LaurentSplitting

/-!
# Traces on the sphere of functions monogenic in an annulus

[BDS82, 28.7, p. 218], with 28.4–28.5 read in the form proved here: the functions on the unit sphere
`S` that are traces of functions monogenic in an annulus about `S` are exactly the series
`∑ₖ (Pₖ + Qₖ)` of inner surface spherical monogenics `Pₖ = Aₖ|_S` and outer ones `Qₖ = (x Bₖ)|_S`,
`Aₖ`, `Bₖ ∈ M_k`, with `|Pₖ|, |Qₖ| ≤ C rᵏ` on `S` for some `r < 1`; `n + 1 ≥ 3`.

* `exists_hasSum_sphereRestrict_of_annulus` — **a trace decays geometrically**: the Laurent series
  of `f` in `R₁ < |x| < R₂` (`exists_hasSum_laurent_open_annulus`) restricted to `S`, its terms
  bounded on a sphere `ρ₀ > 1` (inner) and `ρ₁ < 1` (outer) by summable, hence bounded, sequences,
  and homogeneity `Aₖ(ρ₀ω) = ρ₀ᵏ Aₖ(ω)`, `x Bₖ/|x|^{n+1+2k} = ρ₁^{−(n+k)} Qₖ` at `ρ₁ω` (`outerTerm_eq`).
* `exists_monogenic_hasSum_sphereRestrict` — **conversely**, such a series is the trace of the
  function `∑ₖ (Aₖ + x Bₖ/|x|^{n+1+2k})`, monogenic in `r < |x| < 1/r`: the terms are monogenic there
  (`outerTerm_eq_smoothInversion`), and near each point the bounds `C (ρ₂ r)ᵏ` inside and
  `C ρ₁^{−n} (r/ρ₁)ᵏ` outside (`exists_norm_realize_le`, `exists_norm_outerTerm_le`) give local
  uniform convergence, so the sum is monogenic by the Weierstrass theorem
  (`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`).

The source reaches the sphere through its analytic Cauchy–Kowalewski theorem 28.4 for analytic
functions on `S`; here the representing monogenic function is the hypothesis or the conclusion,
and 28.7 for analytic functions on `S` is `AnalyticFunctional/SphereAnalyticExpansion.lean`.
The existence half of 28.4 is `CKSmooth/SphereCKExtension.lean` and, for functions analytic at
the points of `S`, `AnalyticFunctional/SphereAnalyticRestriction.lean`; the uniqueness half is
`Harmonic/SphereUniqueness.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- **The trace on the unit sphere of a function monogenic in an annulus about it** [BDS82, 28.7,
p. 218], `n + 1 ≥ 3`: `f|_S = ∑ₖ (Pₖ + Qₖ)` with `Pₖ = Aₖ|_S` and `Qₖ = (x Bₖ)|_S` the inner and outer
surface spherical monogenics, `|Pₖ|, |Qₖ| ≤ C rᵏ` on `S` for some `r < 1`. -/
theorem exists_hasSum_sphereRestrict_of_annulus (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h1' : R₁ < 1) (h2 : 1 < R₂) (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 R₁ R₂))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 R₁ R₂)) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ k (ω : unitSphere (n + 1)),
        ‖𝔈 (sphereRestrict (n + 1) (A k) ω)‖ ≤ C * r ^ k ∧
        ‖𝔈 (sphereRestrict (n + 1) (polynomialPosition (B k)) ω)‖ ≤ C * r ^ k) ∧
      ∀ ω : unitSphere (n + 1), HasSum (fun k => 𝔈 (sphereRestrict (n + 1) (A k) ω) +
        𝔈 (sphereRestrict (n + 1) (polynomialPosition (B k)) ω)) (cliffordCoordinates f (𝔢 ω)) := by
  obtain ⟨A, B, hAB, hC, hsum⟩ := exists_hasSum_laurent_open_annulus hn h1 (h1'.trans h2) hf hD
  have hAh : ∀ k, A k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).1
  have hBh : ∀ k, B k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1
  refine ⟨A, B, hAB, ?_, fun ω => ?_⟩
  · -- inner terms from a sphere outside `S`, outer terms from a sphere inside
    obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, ρ₀ = (1 + R₂) / 2 := ⟨_, rfl⟩
    obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁, ρ₁ = (R₁ + 1) / 2 := ⟨_, rfl⟩
    have hρ₀1 : 1 < ρ₀ := by rw [hρ₀]; linarith
    have hρ₁0 : 0 < ρ₁ := by rw [hρ₁]; linarith
    have hρ₁1 : ρ₁ < 1 := by rw [hρ₁]; linarith
    obtain ⟨C₀, hC₀s, hC₀⟩ := hC ρ₀ ⟨by rw [hρ₀]; linarith, by rw [hρ₀]; linarith⟩
    obtain ⟨C₁, hC₁s, hC₁⟩ := hC ρ₁ ⟨by rw [hρ₁]; linarith, by rw [hρ₁]; linarith⟩
    obtain ⟨ω₀, -⟩ := exists_eq_norm_smul_unitSphere (by omega : 1 ≤ n + 1)
      (0 : EuclideanSpace ℝ (Fin (n + 1)))
    have hC₀0 : ∀ k, 0 ≤ C₀ k := fun k => (norm_nonneg _).trans (hC₀ k ω₀).1
    have hC₁0 : ∀ k, 0 ≤ C₁ k := fun k => (norm_nonneg _).trans (hC₁ k ω₀).2
    refine ⟨max (∑' j, C₀ j) (∑' j, C₁ j), max ρ₀⁻¹ ρ₁, le_max_of_le_right hρ₁0.le,
      max_lt (inv_lt_one_of_one_lt₀ hρ₀1) hρ₁1, fun k ω => ⟨?_, ?_⟩⟩
    · have hb := (hC₀ k ω).1
      rw [realize_smul_eq_smul_sphereRestrict (hAh k), map_smul, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (by linarith) k)] at hb
      have hpos : 0 < ρ₀ ^ k := pow_pos (by linarith) k
      calc ‖𝔈 (sphereRestrict (n + 1) (A k) ω)‖ ≤ C₀ k * ρ₀⁻¹ ^ k := by
            rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hb
        _ ≤ max (∑' j, C₀ j) (∑' j, C₁ j) * max ρ₀⁻¹ ρ₁ ^ k :=
            mul_le_mul (le_max_of_le_left (hC₀s.le_tsum k fun j _ => hC₀0 j))
              (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (le_max_left _ _) k)
              (pow_nonneg (inv_nonneg.2 (by linarith)) k)
              ((hC₀0 k).trans (le_max_of_le_left (hC₀s.le_tsum k fun j _ => hC₀0 j)))
    · have hb := (hC₁ k ω).2
      rw [outerTerm_eq (hBh k) hρ₁0, map_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hρ₁0.le _))] at hb
      have hpos : 0 < ρ₁ ^ (n + k) := pow_pos hρ₁0 _
      have h3 : ‖𝔈 (sphereRestrict (n + 1) (polynomialPosition (B k)) ω)‖ ≤ C₁ k * ρ₁ ^ (n + k) := by
        have := mul_le_mul_of_nonneg_left hb hpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at this
      calc ‖𝔈 (sphereRestrict (n + 1) (polynomialPosition (B k)) ω)‖ ≤ C₁ k * ρ₁ ^ (n + k) := h3
        _ ≤ C₁ k * ρ₁ ^ k := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hρ₁0.le hρ₁1.le (by omega)) (hC₁0 k)
        _ ≤ max (∑' j, C₀ j) (∑' j, C₁ j) * max ρ₀⁻¹ ρ₁ ^ k :=
            mul_le_mul (le_max_of_le_right (hC₁s.le_tsum k fun j _ => hC₁0 j))
              (pow_le_pow_left₀ hρ₁0.le (le_max_right _ _) k) (pow_nonneg hρ₁0.le k)
              ((hC₁0 k).trans (le_max_of_le_right (hC₁s.le_tsum k fun j _ => hC₁0 j)))
  · -- the series on `S`
    have hx : 𝔢 ω ∈ euclideanAnnulus 0 R₁ R₂ := by
      show R₁ < euclideanNorm (𝔢 ω - 0) ∧ euclideanNorm (𝔢 ω - 0) < R₂
      rw [sub_zero, euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 ω.2]
      exact ⟨h1', h2⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hsum (𝔢 ω) hx
    rw [← hab]
    refine ha.add ?_
    convert hb using 2 with k
    rw [show 𝔢 ω = (1 : ℝ) • 𝔢 ω from (one_smul _ _).symm, outerTerm_eq (hBh k) one_pos, one_pow,
      inv_one, one_smul]

/-- **Conversely, decaying surface spherical monogenics are a trace** [BDS82, 28.7, p. 218],
`n + 1 ≥ 3`: if `|Aₖ|_S|, |(x Bₖ)|_S| ≤ C rᵏ` with `0 < r < 1`, then `∑ₖ (Aₖ + x Bₖ/|x|^{n+1+2k})`
converges to a function monogenic in `r < |x| < 1/r` whose trace on `S` is `∑ₖ (Aₖ + x Bₖ)|_S`. -/
theorem exists_monogenic_hasSum_sphereRestrict (hn : 2 ≤ n) {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    {C r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hb : ∀ k (ω : unitSphere (n + 1)), ‖𝔈 (sphereRestrict (n + 1) (A k) ω)‖ ≤ C * r ^ k ∧
      ‖𝔈 (sphereRestrict (n + 1) (polynomialPosition (B k)) ω)‖ ≤ C * r ^ k) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (CliffordContDiffOn 2 f (euclideanAnnulus 0 r r⁻¹) ∧
        EqOn (smoothDirac f) 0 (euclideanAnnulus 0 r r⁻¹)) ∧
      ∀ ω : unitSphere (n + 1), HasSum (fun k => 𝔈 (sphereRestrict (n + 1) (A k) ω) +
        𝔈 (sphereRestrict (n + 1) (polynomialPosition (B k)) ω)) (cliffordCoordinates f (𝔢 ω)) := by
  have hAh : ∀ k, A k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).1
  have hBh : ∀ k, B k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1
  obtain ⟨ω₀, -⟩ := exists_eq_norm_smul_unitSphere (by omega : 1 ≤ n + 1)
    (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0 ω₀).1
    simpa using this
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      F = fun k x => cliffordPolynomialRealize (n + 1) (A k) x +
        (euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) (B k) x) :=
    ⟨_, rfl⟩
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : Set (EuclideanPoint (n + 1)), Ω = euclideanAnnulus 0 r r⁻¹ := ⟨_, rfl⟩
  have hΩ : IsOpen Ω := hΩdef ▸ isOpen_euclideanAnnulus 0 r r⁻¹
  have hΩ0 : ∀ x ∈ Ω, x ≠ 0 := fun x hx h0 => by
    rw [hΩdef, h0] at hx
    have := hx.1
    simp [euclideanNorm, euclideanNormSq] at this
    linarith
  -- each term is monogenic on the annulus
  have hFm : ∀ k, CliffordContDiffOn 2 (F k) Ω ∧ EqOn (smoothDirac (F k)) 0 Ω := fun k => by
    have hA := polynomialMonogenic_realize_smoothMonogenic
      ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).2
    have hG := (polynomialMonogenic_realize_smoothMonogenic
      ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).2).smoothInversion
    have hmon : SmoothMonogenicOnNhd (F k) Ω := fun x hx => by
      have h1 : SmoothMonogenicAt (cliffordPolynomialRealize (n + 1) (A k)) x :=
        ⟨hA.1.cliffordSmoothAt x, by rw [hA.2]; rfl⟩
      have h2 := hG x (hΩ0 x hx)
      have h2' : SmoothMonogenicAt (fun y => (euclideanNorm y ^ (n + 1 + 2 * k))⁻¹ •
          (ι y * cliffordPolynomialRealize (n + 1) (B k) y)) x := by
        have he : (fun y => (euclideanNorm y ^ (n + 1 + 2 * k))⁻¹ •
            (ι y * cliffordPolynomialRealize (n + 1) (B k) y)) =
            smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) := by
          funext y; exact outerTerm_eq_smoothInversion (hBh k) y
        rw [he]; exact h2
      rw [hFdef]
      exact h1.add h2'
    obtain ⟨hs, hd⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hmon
    exact ⟨hs.cliffordContDiffOn 2, hd⟩
  -- the bounds
  have hin : ∀ (ρ : ℝ), 0 ≤ ρ → ∀ k (z : EuclideanSpace ℝ (Fin (n + 1))), ‖z‖ ≤ ρ →
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (𝔢 z))‖ ≤ C * (ρ * r) ^ k := by
    intro ρ hρ k z hz
    obtain ⟨ω, hω⟩ := exists_norm_realize_le (hAh k) hρ hz
    refine hω.trans ?_
    rw [realize_smul_eq_smul_sphereRestrict (hAh k), map_smul, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hρ k), mul_pow]
    calc ρ ^ k * ‖𝔈 (sphereRestrict (n + 1) (A k) ω)‖ ≤ ρ ^ k * (C * r ^ k) :=
          mul_le_mul_of_nonneg_left (hb k ω).1 (pow_nonneg hρ k)
      _ = C * (ρ ^ k * r ^ k) := by ring
  have hout : ∀ (ρ : ℝ), 0 < ρ → ∀ k (z : EuclideanSpace ℝ (Fin (n + 1))), ρ ≤ ‖z‖ →
      ‖𝔈 ((euclideanNorm (𝔢 z) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (𝔢 z) * cliffordPolynomialRealize (n + 1) (B k) (𝔢 z)))‖ ≤
        (C * (ρ ^ n)⁻¹) * (r / ρ) ^ k := by
    intro ρ hρ k z hz
    obtain ⟨ω, hω⟩ := exists_norm_outerTerm_le (hBh k) hρ hz
    refine hω.trans ?_
    rw [outerTerm_eq (hBh k) hρ, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hρ.le _))]
    have hq : (ρ / ‖z‖) ^ n ≤ 1 := pow_le_one₀ (div_nonneg hρ.le (norm_nonneg _))
      ((div_le_one (hρ.trans_le hz)).2 hz)
    calc (ρ / ‖z‖) ^ n * ((ρ ^ (n + k))⁻¹ * ‖𝔈 (sphereRestrict (n + 1) (polynomialPosition (B k)) ω)‖)
        ≤ 1 * ((ρ ^ (n + k))⁻¹ * (C * r ^ k)) := by
          gcongr
          exact (hb k ω).2
      _ = (C * (ρ ^ n)⁻¹) * (r / ρ) ^ k := by
          rw [div_pow, pow_add]
          field_simp
  -- the combined bound near a point of the annulus
  have hterm : ∀ k x, 𝔈 (F k x) = 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x) +
      𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) (B k) x)) :=
    fun k x => by rw [hFdef, map_add]
  have hloc : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), r < ‖y‖ → ‖y‖ < r⁻¹ →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ k,
        ∀ z ∈ {z : EuclideanSpace ℝ (Fin (n + 1)) | (r + ‖y‖) / 2 < ‖z‖ ∧ ‖z‖ < (‖y‖ + r⁻¹) / 2},
          ‖cliffordCoordinatesL2 (F k) z‖ ≤ M k := by
    intro y hy1 hy2
    obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁, ρ₁ = (r + ‖y‖) / 2 := ⟨_, rfl⟩
    obtain ⟨ρ₂, hρ₂⟩ : ∃ ρ₂, ρ₂ = (‖y‖ + r⁻¹) / 2 := ⟨_, rfl⟩
    have hρ₁0 : 0 < ρ₁ := by rw [hρ₁]; linarith
    have hρ₁r : r < ρ₁ := by rw [hρ₁]; linarith
    have hρ₂0 : 0 ≤ ρ₂ := by rw [hρ₂]; linarith [norm_nonneg y, inv_pos.2 hr0]
    have hρ₂r : ρ₂ * r < 1 := by
      have : ρ₂ < r⁻¹ := by rw [hρ₂]; linarith
      calc ρ₂ * r < r⁻¹ * r := mul_lt_mul_of_pos_right this hr0
        _ = 1 := inv_mul_cancel₀ hr0.ne'
    refine ⟨fun k => C * (ρ₂ * r) ^ k + (C * (ρ₁ ^ n)⁻¹) * (r / ρ₁) ^ k,
      ((summable_geometric_of_lt_one (by positivity) hρ₂r).mul_left C).add
        ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ₁0).2 hρ₁r)).mul_left _),
      fun k z hz => ?_⟩
    rw [← hρ₁, ← hρ₂] at hz
    rw [cliffordCoordinatesL2, cliffordCoordinates_apply, hterm]
    exact (norm_add_le _ _).trans (add_le_add (hin ρ₂ hρ₂0 k z hz.2.le) (hout ρ₁ hρ₁0 k z hz.1.le))
  obtain ⟨f, hfdef⟩ : ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      f = fun x => (𝔈).symm (∑' k, cliffordCoordinatesL2 (F k) ((𝔢).symm x)) := ⟨_, rfl⟩
  have hfL2 : cliffordCoordinatesL2 f = fun x => ∑' k, cliffordCoordinatesL2 (F k) x := by
    funext x
    rw [hfdef]
    simp [cliffordCoordinatesL2, cliffordCoordinates]
  have hpart : ∀ N, cliffordCoordinatesL2 (fun x => ∑ k ∈ Finset.range N, F k x) =
      fun y => ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (F k) y := fun N => by
    funext y
    simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  have hmemΩ : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y ∈ 𝔢 ⁻¹' Ω ↔ r < ‖y‖ ∧ ‖y‖ < r⁻¹ := fun y => by
    rw [hΩdef]
    show r < euclideanNorm (𝔢 y - 0) ∧ euclideanNorm (𝔢 y - 0) < r⁻¹ ↔ _
    rw [sub_zero, euclideanNorm_euclideanSpaceEquiv]
  have hconv : TendstoLocallyUniformlyOn
      (fun N => cliffordCoordinatesL2 (fun x => ∑ k ∈ Finset.range N, F k x))
      (cliffordCoordinatesL2 f) atTop (𝔢 ⁻¹' Ω) := by
    simp_rw [hpart]
    rw [hfL2]
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun y hy => ?_
    obtain ⟨hy1, hy2⟩ := (hmemΩ y).1 hy
    obtain ⟨M, hMs, hMb⟩ := hloc y hy1 hy2
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
      ⟨by show _ < ‖y‖; linarith, by show ‖y‖ < _; linarith⟩),
      tendstoUniformlyOn_tsum_nat hMs hMb⟩
  obtain ⟨hmono, -⟩ := smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum
    (by omega : 2 ≤ n + 1) hΩ hFm hconv
  rw [← hΩdef]
  refine ⟨f, hmono, fun ω => ?_⟩
  have hω1 : ‖(ω : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_unitSphere_iff.1 ω.2
  obtain ⟨M, hMs, hMb⟩ := hloc ω (by rw [hω1]; exact hr1) (by rw [hω1]; exact one_lt_inv₀ hr0 |>.2 hr1)
  have hsumm : Summable fun k => cliffordCoordinatesL2 (F k) ω :=
    Summable.of_norm_bounded hMs fun k => hMb k ω ⟨by rw [hω1]; linarith [one_lt_inv₀ hr0 |>.2 hr1],
      by rw [hω1]; linarith [one_lt_inv₀ hr0 |>.2 hr1]⟩
  have hval : cliffordCoordinates f (𝔢 ω) = ∑' k, cliffordCoordinatesL2 (F k) ω := by
    rw [cliffordCoordinates_apply, hfdef]
    simp only [LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hval]
  convert hsumm.hasSum using 2 with k
  rw [cliffordCoordinatesL2, cliffordCoordinates_apply, hterm,
    show 𝔢 ω = (1 : ℝ) • 𝔢 ω from (one_smul _ _).symm, outerTerm_eq (hBh k) one_pos, one_pow,
    inv_one, one_smul, one_smul]
  rfl

end CliffordAnalysis
