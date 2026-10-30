/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.LaurentAnnulus
public import CliffordAnalysis.Harmonic.SphericalMonogenicSeries
public import CliffordAnalysis.GeneralizedPower.PlaneWaveGlobal
public import CliffordAnalysis.Spherical.DiracSpherical
public import CliffordAnalysis.Harmonic.StarLikeAlmansi
public import CliffordAnalysis.Harmonic.Analyticity
public import CliffordAnalysis.Smooth.SphereReflection
public import CliffordAnalysis.Harmonic.Liouville

/-!
# Monogenic functions on the punctured space

[BDS82, 32.10.3, pp. 271–272; 12.3.2, p. 94], `n + 1 ≥ 3`. A function monogenic on
`ℝ^{n+1} ∖ {0}` is the sum of an entire monogenic function and the Kelvin inversion of another:

`f(x) = g₁(x) + x g₂(x/|x|²)/|x|^{n+1}`,   `g₁`, `g₂` entire monogenic
(`exists_entire_add_kelvin_of_punctured`).

With the Laurent series `f = ∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on the punctured space
(`exists_hasSum_laurent_punctured`, `FunctionTheory/LaurentAnnulus.lean`), `g₁ = ∑ Aₖ` and `g₂ = ∑
Bₖ`: both series converge on all of `ℝ^{n+1}`, uniformly on balls, by homogeneity from their bounds
on single spheres (`norm_realize_le_of_sphere`); for the `Bₖ` the bound on the sphere of radius `ρ`
comes back from the outer terms through `x² = −|x|²` (`exists_norm_realize_le_outerTerm`), and a
small `ρ` makes it summable on every ball. The sums are monogenic by Weierstrass' theorem and the
converse Taylor theorem (`monogenic_tsum_of_bound`), and `x Bₖ(x)/|x|^{n+1+2k} = x
Bₖ(x/|x|²)/|x|^{n+1}` by homogeneity. The source describes the monogenic functions on the punctured
space, `M_(r)(∞, 0)`, by the sequences `(Pₖf, Qₖf)` with `‖Pₖf‖, ‖Qₖf‖ ≤ C_ε εᵏ` for every `ε > 0`
(32.11.3), which is what makes both series converge everywhere. Its harmonic function on `ℝ^{n+1}`
(32.10.3) is `h = g₁ + x g₂`: smooth, `g₁`, `g₂` being real-analytic
(`cliffordSmoothOn_of_monogenic`), with `D² h = 0` by the Almansi decomposition on balls, and `h =
f` on the unit sphere (`exists_harmonic_eq_on_sphere_of_punctured`). Conversely, a harmonic `h = g₀
+ x g₁` (Almansi) gives `g₀ + I* g₁`, monogenic off the origin and equal to `h` on the unit sphere
(`exists_punctured_eq_on_sphere_of_harmonic`, `I*` of `Smooth/Inversion.lean`): the traces on the
unit sphere of the two classes coincide. Each function is determined by its trace
(`eq_zero_of_eq_zero_on_sphere_of_punctured`, through the Laurent coefficients on one sphere;
`eq_zero_of_eq_zero_on_sphere_of_harmonic`, through Liouville's theorem for `g₀ = −I* g₁`), so
matching traces is the source's bijection between the two classes.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- **A homogeneous polynomial bounded on the sphere of radius `ρ` is bounded on the ball of radius
`s` by `(s/ρ)ᵏ` times that bound.** -/
theorem norm_realize_le_of_sphere {k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (n + 1) k) {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ ω : unitSphere (n + 1), ‖𝔈 (cliffordPolynomialRealize (n + 1) P (ρ • 𝔢 ω))‖ ≤ M)
    {s : ℝ} {x : EuclideanPoint (n + 1)} (hx : euclideanNorm x ≤ s) :
    ‖𝔈 (cliffordPolynomialRealize (n + 1) P x)‖ ≤ (s / ρ) ^ k * M := by
  obtain ⟨ω₀⟩ : Nonempty (unitSphere (n + 1)) := by
    refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ω₀)
  have hs : 0 ≤ s := (Real.sqrt_nonneg _).trans hx
  by_cases hx0 : x = 0
  · subst hx0
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h := cliffordPolynomialRealize_smul_of_mem_homogeneous hP 0 (ρ • 𝔢 ω₀)
      rw [zero_smul, pow_zero, one_smul] at h
      rw [h, pow_zero, one_mul]
      exact hM ω₀
    · have h := cliffordPolynomialRealize_smul_of_mem_homogeneous hP 0 (0 : EuclideanPoint (n + 1))
      rw [zero_smul, zero_pow hk.ne', zero_smul] at h
      rw [h, map_zero, norm_zero]
      positivity
  · obtain ⟨ω, hω⟩ := exists_eq_euclideanNorm_smul x hx0
    have hxρ : x = (euclideanNorm x / ρ) • (ρ • 𝔢 ω) := by
      rw [smul_smul, div_mul_cancel₀ _ hρ.ne', ← hω]
    rw [hxρ, cliffordPolynomialRealize_smul_of_mem_homogeneous hP, map_smul, norm_smul,
      Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (div_nonneg (show 0 ≤ euclideanNorm x from Real.sqrt_nonneg _) hρ.le)]
    exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hρ.le)
      (div_le_div_of_nonneg_right hx hρ.le) k) (hM ω) (norm_nonneg _) (by positivity)

/-- From the outer term on the sphere of radius `ρ` back to the polynomial:
`‖B(ρω)‖ ≤ K ρ^{n+2k} ‖(ρω) B(ρω)/ρ^{n+1+2k}‖`, `K` independent of `ρ`, `k`, `B`. -/
theorem exists_norm_realize_le_outerTerm :
    ∃ K, 0 ≤ K ∧ ∀ (k : ℕ) (B : CliffordPolynomial (n + 1)) {ρ : ℝ}, 0 < ρ →
      ∀ ω : unitSphere (n + 1), ‖𝔈 (cliffordPolynomialRealize (n + 1) B (ρ • 𝔢 ω))‖ ≤
        K * ρ ^ (n + 2 * k) * ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) B (ρ • 𝔢 ω)))‖ := by
  set L : EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
    ckVectorCoordCLM (n + 1)
  set M : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) →L[ℝ]
      EuclideanCliffordCoordinates (n + 1) := cliffordMulCoord (n + 1)
  refine ⟨‖M‖ * ‖L‖, by positivity, fun k B ρ hρ ω => ?_⟩
  set y := ρ • 𝔢 ω
  have hy : euclideanNorm y = ρ := euclideanNorm_smul_euclideanSpaceEquiv hρ.le ω
  set b := cliffordPolynomialRealize (n + 1) B y
  set w := (euclideanNorm y ^ (n + 1 + 2 * k))⁻¹ • (ι y * b)
  have hιw : ι y * w = (-(ρ ^ 2 / ρ ^ (n + 1 + 2 * k))) • b := by
    simp only [w, hy, mul_smul_comm, ← mul_assoc, ι_mul_ι_self_eq_neg_sq_euclideanNorm,
      smul_mul_assoc,
      one_mul, smul_smul]
    congr 1
    ring
  have hb : b = (-(ρ ^ (n + 2 * k) / ρ)) • (ι y * w) := by
    rw [hιw, smul_smul]
    have hcoef : -(ρ ^ (n + 2 * k) / ρ) * -(ρ ^ 2 / ρ ^ (n + 1 + 2 * k)) = 1 := by
      rw [neg_mul_neg, div_mul_div_comm, show n + 1 + 2 * k = (n + 2 * k) + 1 by ring, pow_succ]
      field_simp
      ring
    rw [hcoef, one_smul]
  have hyn : ‖y‖ ≤ ρ := (norm_le_euclideanNorm y).trans hy.le
  have hιy : ‖𝔈 (ι y)‖ ≤ ‖L‖ * ρ :=
    (L.le_opNorm y).trans (mul_le_mul_of_nonneg_left hyn (norm_nonneg _))
  have hmul : ‖𝔈 (ι y * w)‖ ≤ ‖M‖ * ‖𝔈 (ι y)‖ * ‖𝔈 w‖ := by
    have h := M.le_opNorm₂ (𝔈 (ι y)) (𝔈 w)
    rwa [cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply] at h
  rw [hb, map_smul, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg (pow_nonneg hρ.le _) hρ.le)]
  calc ρ ^ (n + 2 * k) / ρ * ‖𝔈 (ι y * w)‖
      ≤ ρ ^ (n + 2 * k) / ρ * (‖M‖ * (‖L‖ * ρ) * ‖𝔈 w‖) := by
        gcongr
        exact hmul.trans (by gcongr)
    _ = ‖M‖ * ‖L‖ * ρ ^ (n + 2 * k) * ‖𝔈 w‖ := by field_simp

/-- A series of homogeneous monogenic polynomials bounded uniformly on every ball converges, and
its sum is monogenic on every ball: the M-test and the converse Taylor theorem. -/
theorem monogenic_tsum_of_bound (hn : 2 ≤ n) {P : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hb : ∀ r, 0 < r → ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, euclideanNorm x ≤ r →
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (P k) x)‖ ≤ u k) (R : ℝ) (hR : 0 < R) :
    CliffordContDiffOn 2 (fun x => (𝔈).symm (∑' k, 𝔈 (cliffordPolynomialRealize (n + 1) (P k) x)))
        ((𝔢).symm ⁻¹' ball 0 R) ∧
      EqOn (smoothDirac fun x => (𝔈).symm (∑' k, 𝔈 (cliffordPolynomialRealize (n + 1) (P k) x))) 0
        ((𝔢).symm ⁻¹' ball 0 R) := by
  obtain ⟨u, hu, hub⟩ := hb R hR
  have hconv : TendstoLocallyUniformlyOn
      (fun N v => ∑ k ∈ Finset.range N,
        cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (P k)) v)
      (cliffordCoordinatesL2 fun x =>
        (𝔈).symm (∑' k, 𝔈 (cliffordPolynomialRealize (n + 1) (P k) x)))
      atTop (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) := by
    have h := tendstoUniformlyOn_tsum_nat hu (s := ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)
      (f := fun k v => cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (P k)) v)
      fun k v hv => by
        refine hub k _ ?_
        rw [euclideanNorm_euclideanSpaceEquiv]
        exact (mem_ball_zero_iff.1 hv).le
    refine (h.congr_right fun v _ => ?_).tendstoLocallyUniformlyOn
    simp [cliffordCoordinatesL2, cliffordCoordinates]
  exact (monogenic_and_taylor_of_tendstoLocallyUniformlyOn (by omega) hP hR hconv).1

/-- **Monogenic functions on the punctured space** [BDS82, 32.10.3, pp. 271–272; 12.3.2]: for `f`
monogenic on `ℝ^{n+1} ∖ {0}`, `n + 1 ≥ 3`, there are entire monogenic `g₁`, `g₂` with
`f(x) = g₁(x) + x g₂(x/|x|²)/|x|^{n+1}`: the inner part of the Laurent series and the Kelvin
inversion of the entire function `∑ Bₖ` carried by its outer part. -/
theorem exists_entire_add_kelvin_of_punctured (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x}) :
    ∃ g₁ g₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ R, 0 < R →
        (CliffordContDiffOn 2 g₁ ((𝔢).symm ⁻¹' ball 0 R) ∧
          EqOn (smoothDirac g₁) 0 ((𝔢).symm ⁻¹' ball 0 R)) ∧
        (CliffordContDiffOn 2 g₂ ((𝔢).symm ⁻¹' ball 0 R) ∧
          EqOn (smoothDirac g₂) 0 ((𝔢).symm ⁻¹' ball 0 R))) ∧
      ∀ x, 0 < euclideanNorm x →
        f x = g₁ x + (euclideanNorm x ^ (n + 1))⁻¹ • (ι x * g₂ ((euclideanNorm x ^ 2)⁻¹ • x)) := by
  obtain ⟨A, B, hAB, hbd, hsum⟩ := exists_hasSum_laurent_punctured hn hf hD
  obtain ⟨K, hK0, hK⟩ := exists_norm_realize_le_outerTerm (n := n)
  have hAhom : ∀ k, A k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).1
  have hBhom : ∀ k, B k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1
  have hA : ∀ r, 0 < r → ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, euclideanNorm x ≤ r →
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)‖ ≤ u k := by
    intro r hr
    obtain ⟨C, hC, hCb⟩ := hbd r hr
    refine ⟨C, hC, fun k x hx => ?_⟩
    have h := norm_realize_le_of_sphere (hAhom k) hr (fun ω => (hCb k ω).1) hx
    rwa [div_self hr.ne', one_pow, one_mul] at h
  have hB : ∀ r, 0 < r → ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, euclideanNorm x ≤ r →
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (B k) x)‖ ≤ u k := by
    intro r hr
    set ρ := (r + 1)⁻¹
    have hρ : 0 < ρ := by positivity
    obtain ⟨C, hC, hCb⟩ := hbd ρ hρ
    refine ⟨fun k => K * ρ ^ n * C k, hC.mul_left _, fun k x hx => ?_⟩
    have hsph : ∀ ω : unitSphere (n + 1),
        ‖𝔈 (cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω))‖ ≤ K * ρ ^ (n + 2 * k) * C k :=
      fun ω => (hK k (B k) hρ ω).trans (mul_le_mul_of_nonneg_left (hCb k ω).2 (by positivity))
    have hC0 : 0 ≤ C k := by
      obtain ⟨ω₀⟩ : Nonempty (unitSphere (n + 1)) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
      exact (norm_nonneg _).trans (hCb k ω₀).2
    have h := norm_realize_le_of_sphere (hBhom k) hρ hsph hx
    have hrρ : r * ρ ≤ 1 := by
      rw [show ρ = (r + 1)⁻¹ from rfl, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith
    have heq : (r / ρ) ^ k * (K * ρ ^ (n + 2 * k) * C k) = K * ρ ^ n * C k * (r * ρ) ^ k := by
      rw [div_pow, pow_add, pow_mul, mul_pow]
      field_simp
      ring
    rw [heq] at h
    refine h.trans ?_
    have : (r * ρ) ^ k ≤ 1 := pow_le_one₀ (by positivity) hrρ
    have hKC : 0 ≤ K * ρ ^ n * C k := by positivity
    nlinarith
  have hsumm : ∀ (P : ℕ → CliffordPolynomial (n + 1)),
      (∀ r, 0 < r → ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, euclideanNorm x ≤ r →
        ‖𝔈 (cliffordPolynomialRealize (n + 1) (P k) x)‖ ≤ u k) →
      ∀ x, Summable fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (P k) x) := by
    intro P hP x
    obtain ⟨u, hu, hub⟩ := hP (euclideanNorm x + 1) (by
      have := Real.sqrt_nonneg (euclideanNormSq x)
      exact add_pos_of_nonneg_of_pos this one_pos)
    exact Summable.of_norm_bounded hu fun k => hub k x (by linarith)
  set g₁ := fun x => (𝔈).symm (∑' k, 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x))
  set g₂ := fun x => (𝔈).symm (∑' k, 𝔈 (cliffordPolynomialRealize (n + 1) (B k) x))
  refine ⟨g₁, g₂, fun R hR => ⟨monogenic_tsum_of_bound hn (fun k => (hAB k).1) hA R hR,
    monogenic_tsum_of_bound hn (fun k => (hAB k).2) hB R hR⟩, fun x hx => ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hsum x hx
  set ρx := euclideanNorm x
  set y := (ρx ^ 2)⁻¹ • x
  have hρx : ρx ≠ 0 := hx.ne'
  -- the outer terms through `B(x/|x|²)`
  have hterm : ∀ k, (ρx ^ (n + 1 + 2 * k))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) (B k) x) =
      (ρx ^ (n + 1))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) (B k) y) := fun k => by
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous (hBhom k), mul_smul_comm, smul_smul]
    congr 1
    rw [inv_pow, ← pow_mul, ← mul_inv, ← pow_add]
  set T : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
    (ρx ^ (n + 1))⁻¹ • cliffordMulCoord (n + 1) (𝔈 (ι x))
  have hT : ∀ c : EuclideanCliffordAlgebra (n + 1),
      T (𝔈 c) = 𝔈 ((ρx ^ (n + 1))⁻¹ • (ι x * c)) := fun c => by
    simp [T, cliffordMulCoord_apply_coords, map_smul]
  have hb' : HasSum
      (fun k => 𝔈 ((ρx ^ (n + 1))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) (B k) y)))
      (T (𝔈 (g₂ y))) := by
    have h := ((hsumm B hB y).hasSum).mapL T
    simp only [hT] at h
    simpa [g₂] using h
  have hb2 : HasSum (fun k => 𝔈 ((ρx ^ (n + 1 + 2 * k))⁻¹ •
      (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) (T (𝔈 (g₂ y))) := by
    simpa only [hterm] using hb'
  have hbeq : b = T (𝔈 (g₂ y)) := hb.unique hb2
  have haeq : a = 𝔈 (g₁ x) := by
    rw [show 𝔈 (g₁ x) = ∑' k, 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x) by
      simp [g₁]]
    exact ha.tsum_eq.symm
  apply (𝔈).injective
  rw [show 𝔈 (f x) = cliffordCoordinates f x from rfl, ← hab, haeq, hbeq, hT, map_add]

/-- A monogenic function of class `C²` is smooth, being real-analytic. -/
theorem cliffordSmoothOn_of_monogenic (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : EqOn (smoothDirac f) 0 Ω) : CliffordSmoothOn f Ω := by
  have hA := analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac (by omega) hΩ hf hD
  have hO : IsOpen ((𝔢) ⁻¹' Ω) := hΩ.preimage (𝔢).continuous
  have hc : ContDiffOn ℝ ⊤ (cliffordCoordinatesL2 f) ((𝔢) ⁻¹' Ω) := hA.contDiffOn hO.uniqueDiffOn
  have he : cliffordCoordinates f = cliffordCoordinatesL2 f ∘ (𝔢).symm := by
    funext x; simp [cliffordCoordinatesL2]
  unfold CliffordSmoothOn
  rw [he]
  exact (hc.of_le le_top).comp (𝔢).symm.contDiff.contDiffOn fun x hx => by simpa using hx

/-- **The harmonic function of a monogenic function on the punctured space** [BDS82, 32.10.3,
pp. 271–272]: for `f` monogenic on `ℝ^{n+1} ∖ {0}`, `n + 1 ≥ 3`, `h = g₁ + x g₂` is smooth with
`D² h = 0` on all of `ℝ^{n+1}`, harmonic, and `h = f` on the unit sphere. -/
theorem exists_harmonic_eq_on_sphere_of_punctured (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x}) :
    ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ R, 0 < R → CliffordSmoothOn h ((𝔢).symm ⁻¹' ball 0 R) ∧
        ∀ y ∈ (𝔢).symm ⁻¹' ball 0 R, (smoothDirac^[2] h) y = 0) ∧
      ∀ x, euclideanNorm x = 1 → h x = f x := by
  obtain ⟨g₁, g₂, hg, hfg⟩ := exists_entire_add_kelvin_of_punctured hn hf hD
  refine ⟨fun y => g₁ y + ι y * g₂ y, fun R hR => ?_, fun x hx => ?_⟩
  · set Ω := (𝔢).symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R
    have hΩo : IsOpen Ω := isOpen_ball.preimage (𝔢).symm.continuous
    have hΩs : StarConvex ℝ 0 Ω := by
      have h := (convex_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).starConvex
        (mem_ball_self hR)
      set L : EuclideanPoint (n + 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
        ((𝔢).symm : EuclideanPoint (n + 1) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearMap
      have hL : L 0 = 0 := map_zero L
      have h' : StarConvex ℝ (L 0) (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) := by
        rw [hL]; exact h
      exact StarConvex.linear_preimage (x := (0 : EuclideanPoint (n + 1))) L h'
    obtain ⟨⟨hg₁, hD₁⟩, ⟨hg₂, hD₂⟩⟩ := hg R hR
    have hs₁ := cliffordSmoothOn_of_monogenic hn hΩo hg₁ hD₁
    have hs₂ := cliffordSmoothOn_of_monogenic hn hΩo hg₂ hD₂
    set g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
      fun j => if j = 0 then g₁ else g₂
    have hgj : ∀ j < 2, CliffordSmoothOn (g j) Ω ∧ ∀ y ∈ Ω, smoothDirac (g j) y = 0 := by
      intro j hj
      rcases j with _ | _ | j
      · exact ⟨hs₁, fun y hy => hD₁ hy⟩
      · exact ⟨hs₂, fun y hy => hD₂ hy⟩
      · omega
    have hsum : ∀ y ∈ Ω, (fun y => g₁ y + ι y * g₂ y) y =
        ∑ j ∈ Finset.range 2, posPow j (g j) y := fun y _ => by
      simp [Finset.sum_range_succ, posPow, g]
    have hsm : CliffordSmoothOn (fun y => g₁ y + ι y * g₂ y) Ω := by
      have h1 := hs₂.posPow 1
      have h2 := hs₁.add h1
      refine h2.congr fun y _ => ?_
      simp [posPow]
    exact ⟨hsm, (smoothDirac_iterate_eqOn_zero_iff (by omega) hΩo hΩs 2 hsm).2 ⟨g, hgj, hsum⟩⟩
  · have hx0 : 0 < euclideanNorm x := by rw [hx]; exact one_pos
    rw [hfg x hx0, hx]
    simp

/-- **Conversely, every harmonic function on `ℝ^{n+1}` is, on the unit sphere, a monogenic function
on the punctured space** [BDS82, 32.10.3, pp. 271–272]: for `h` smooth with `D² h = 0`, the Almansi
decomposition `h = g₀ + x g₁` gives `f = g₀ + I* g₁`, `I* g(x) = x g(x/|x|²)/|x|^{n+1}`, monogenic
off the origin, with `f = h` on the unit sphere. -/
theorem exists_punctured_eq_on_sphere_of_harmonic
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hh : CliffordSmoothOn h univ)
    (hD2 : ∀ y, (smoothDirac^[2] h) y = 0) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd f {0}ᶜ ∧ ∀ x, euclideanNorm x = 1 → f x = h x := by
  obtain ⟨g, hg, hsum⟩ := (smoothDirac_iterate_eqOn_zero_iff (by omega) isOpen_univ
    (starConvex_univ 0) 2 hh).1 fun y _ => hD2 y
  have hm : ∀ j < 2, SmoothMonogenicOnNhd (g j) univ := fun j hj =>
    (smoothMonogenicOnNhd_iff_of_isOpen isOpen_univ).2 ⟨(hg j hj).1, fun y hy => (hg j hj).2 y hy⟩
  have hI := (hm 1 one_lt_two).smoothInversion
  rw [preimage_univ, inter_univ] at hI
  refine ⟨fun x => g 0 x + smoothInversion (g 1) x, fun x hx => ((hm 0 two_pos) x
    (mem_univ x)).add (hI x hx), fun x hx => ?_⟩
  have hs : ∑ k, x k ^ 2 = 1 := by
    have h1 : euclideanNorm x ^ 2 = 1 := by rw [hx, one_pow]
    rwa [sq_euclideanNorm] at h1
  have hinv : inversionMap x = x := by
    funext j
    simp [inversionMap, show euclideanNormSq x = 1 from hs]
  rw [hsum x (mem_univ x)]
  simp [Finset.sum_range_succ, posPow, smoothInversion, hinv, cauchyKernel_eq_ι_of_normSq_eq_one hs]

/-! ## The traces on the unit sphere determine the functions -/

/-- **A monogenic function on the punctured space vanishing on the unit sphere vanishes**: its
Laurent coefficients, determined on any sphere, are zero. -/
theorem eq_zero_of_eq_zero_on_sphere_of_punctured (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x})
    (h0 : ∀ x, euclideanNorm x = 1 → f x = 0) :
    ∀ x, 0 < euclideanNorm x → f x = 0 := by
  obtain ⟨A, B, hAB, hbd, hsum⟩ := exists_hasSum_laurent_punctured hn hf hD
  obtain ⟨C, hC, hCb⟩ := hbd 1 one_pos
  have hz : ∀ k, A k = 0 ∧ B k = 0 := by
    refine laurent_coeff_eq_zero (fun k => (hAB k).1) (fun k => (hAB k).2) one_pos hC hCb
      fun ω => ?_
    have h1 : euclideanNorm ((1 : ℝ) • 𝔢 ω) = 1 :=
      euclideanNorm_smul_euclideanSpaceEquiv zero_le_one ω
    obtain ⟨a, b, ha, hb, hab⟩ := hsum _ (by rw [h1]; exact one_pos)
    have hf0 : cliffordCoordinates f ((1 : ℝ) • 𝔢 ω) = 0 := by
      show 𝔈 (f ((1 : ℝ) • 𝔢 ω)) = 0
      rw [h0 _ h1, map_zero]
    rw [hf0] at hab
    rw [← hab]
    exact ha.add hb
  intro x hx
  obtain ⟨a, b, ha, hb, hab⟩ := hsum x hx
  have ha0 : a = 0 := ha.unique (by simp [(hz _).1])
  have hb0 : b = 0 := hb.unique (by simp [(hz _).2])
  apply (𝔈).injective
  rw [map_zero, show 𝔈 (f x) = cliffordCoordinates f x from rfl, ← hab, ha0, hb0, add_zero]

/-- **A harmonic function on `ℝ^{n+1}` vanishing on the unit sphere vanishes**, through the
punctured space: with `h = g₀ + x g₁`, `g₀ + I* g₁` vanishes off the origin, so `g₀ = −I* g₁` tends
to `0` at infinity and vanishes by Liouville's theorem, and then `g₁ = −I*(I* g₁) = 0`. -/
theorem eq_zero_of_eq_zero_on_sphere_of_harmonic (hn : 2 ≤ n)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hh : CliffordSmoothOn h univ)
    (hD2 : ∀ y, (smoothDirac^[2] h) y = 0) (h0 : ∀ x, euclideanNorm x = 1 → h x = 0) :
    ∀ x, h x = 0 := by
  obtain ⟨g, hg, hsum⟩ := (smoothDirac_iterate_eqOn_zero_iff (by omega) isOpen_univ
    (starConvex_univ 0) 2 hh).1 fun y _ => hD2 y
  have hm : ∀ j < 2, SmoothMonogenicOnNhd (g j) univ := fun j hj =>
    (smoothMonogenicOnNhd_iff_of_isOpen isOpen_univ).2 ⟨(hg j hj).1, fun y hy => (hg j hj).2 y hy⟩
  have hI := (hm 1 one_lt_two).smoothInversion
  rw [preimage_univ, inter_univ] at hI
  set f := fun x => g 0 x + smoothInversion (g 1) x
  have hfm : SmoothMonogenicOnNhd f {0}ᶜ := fun x hx =>
    ((hm 0 two_pos) x (mem_univ x)).add (hI x hx)
  have hset : {x : EuclideanPoint (n + 1) | 0 < euclideanNorm x} = {0}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_singleton_iff]
    show 0 < euclideanNorm x ↔ x ≠ 0
    constructor
    · intro hx h0'; rw [h0'] at hx; simp [euclideanNorm, euclideanNormSq] at hx
    · intro hx
      rcases (Real.sqrt_nonneg (euclideanNormSq x)).lt_or_eq with h | h
      · exact h
      · exfalso; apply hx
        have h2 : euclideanNormSq x = 0 := by
          have := Real.sqrt_eq_zero'.1 h.symm
          linarith [euclideanNormSq_nonneg x]
        funext j
        have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).1 h2 j
          (Finset.mem_univ _)
        simpa using hj
  obtain ⟨hfs, hfD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1 hfm
  have hf0 : ∀ x, 0 < euclideanNorm x → f x = 0 := by
    refine eq_zero_of_eq_zero_on_sphere_of_punctured hn ?_ ?_ fun x hx => ?_
    · rw [hset]; exact hfs.cliffordContDiffOn 1
    · rw [hset]; exact hfD
    · have hs : ∑ k, x k ^ 2 = 1 := by
        have h1 : euclideanNorm x ^ 2 = 1 := by rw [hx, one_pow]
        rwa [sq_euclideanNorm] at h1
      have hinv : inversionMap x = x := by
        funext j
        simp [inversionMap, show euclideanNormSq x = 1 from hs]
      have := h0 x hx
      rw [hsum x (mem_univ x)] at this
      simpa [f, Finset.sum_range_succ, posPow, smoothInversion, hinv,
        cauchyKernel_eq_ι_of_normSq_eq_one hs] using this
  -- `g₀ = −I* g₁` off the origin, hence `g₀ → 0` at infinity
  have hg0 : ∀ x, x ≠ 0 → g 0 x = -smoothInversion (g 1) x := fun x hx => by
    have hx' : x ∈ {x : EuclideanPoint (n + 1) | 0 < euclideanNorm x} := by rw [hset]; exact hx
    have := hf0 x hx'
    simpa [f, eq_neg_iff_add_eq_zero] using this
  have hsm0 : CliffordSmoothOn (g 0) univ := (hg 0 two_pos).1
  have hsm1 : CliffordSmoothOn (g 1) univ := (hg 1 one_lt_two).1
  have hc1 : ContinuousAt (cliffordCoordinates (g 1)) 0 :=
    (hsm1.continuousOn).continuousAt univ_mem
  have hlimI := tendsto_smoothInversion_cocompact (by omega) hc1
  have hlim0 : Tendsto (cliffordCoordinates (g 0)) (cocompact _) (𝓝 0) := by
    have h := hlimI.neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : EuclideanPoint (n + 1)))).compl_mem_cocompact]
      with x hx
    simp [cliffordCoordinates, hg0 x hx]
  have hC2 : CliffordContDiff 2 (g 0) := by
    have := hsm0.cliffordContDiffOn 2
    exact contDiffOn_univ.1 this
  have hDg0 : smoothDirac (g 0) = 0 := funext fun y => (hg 0 two_pos).2 y (mem_univ y)
  have hconst := eq_const_of_smoothDirac_eq_zero_of_tendsto (by omega) hC2 hDg0 hlim0
  have hg0z : ∀ x, g 0 x = 0 := by
    intro x
    have hlimc : Tendsto (cliffordCoordinates (g 0)) (cocompact _) (𝓝 (𝔈 (g 0 x))) := by
      refine tendsto_const_nhds.congr fun y => ?_
      simp [cliffordCoordinates, hconst x y]
    have := tendsto_nhds_unique hlimc hlim0
    exact (𝔈).injective (by rw [this, map_zero])
  -- then `I* g₁ = 0` off the origin, and `g₁ = −I*(I* g₁) = 0`
  have hI0 : ∀ x, x ≠ 0 → smoothInversion (g 1) x = 0 := fun x hx => by
    have := hg0 x hx; rw [hg0z x] at this; exact neg_eq_zero.1 this.symm
  have hg1 : ∀ x, x ≠ 0 → g 1 x = 0 := fun x hx => by
    have h2 := smoothInversion_smoothInversion (f := g 1) hx
    have hinv0 : inversionMap x ≠ 0 := fun h' => hx (by
      have := inversionMap_inversionMap hx
      rw [h'] at this
      have h00 : inversionMap (0 : EuclideanPoint (n + 1)) = 0 := by
        funext j; simp [inversionMap]
      rw [h00] at this
      exact this.symm)
    have : smoothInversion (smoothInversion (g 1)) x = 0 := by
      show cauchyKernel (n + 1) x * smoothInversion (g 1) (inversionMap x) = 0
      rw [hI0 _ hinv0, mul_zero]
    rw [this] at h2
    exact neg_eq_zero.1 h2.symm
  intro x
  rw [hsum x (mem_univ x)]
  by_cases hx : x = 0
  · subst hx
    have hc : ContinuousAt (cliffordCoordinates (g 1)) 0 := hc1
    have hg10 : g 1 0 = 0 := by
      have hev : cliffordCoordinates (g 1) =ᶠ[𝓝[≠] (0 : EuclideanPoint (n + 1))] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [cliffordCoordinates, hg1 y hy]
      have hl : Tendsto (cliffordCoordinates (g 1)) (𝓝[≠] (0 : EuclideanPoint (n + 1)))
          (𝓝 (cliffordCoordinates (g 1) 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
      have hl2 : Tendsto (cliffordCoordinates (g 1)) (𝓝[≠] (0 : EuclideanPoint (n + 1))) (𝓝 0) :=
        tendsto_const_nhds.congr' hev.symm
      exact (𝔈).injective (by rw [map_zero]; exact tendsto_nhds_unique hl hl2)
    simp [Finset.sum_range_succ, posPow, hg0z, hg10]
  · simp [Finset.sum_range_succ, posPow, hg0z, hg1 x hx]

end CliffordAnalysis
