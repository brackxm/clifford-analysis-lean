/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.BallPolynomialGreen
public import ClassicalAnalysis.Grid.PolynomialDifference
public import CliffordAnalysis.Spherical.LaplaceBeltramiL2
public import CliffordAnalysis.Spherical.HarmonicPolynomialInequivalence
public import CliffordAnalysis.Spherical.SupBound

/-!
# The Sobolev scales of the unit ball and of its boundary sphere on polynomials

The two scales of [ABBDeSMS14] on the ball, on their polynomial core, for real polynomials on the
unit ball `B` of `ℝᴺ`:

* `ballSobolevSq k p` — the square of the `W₂ᵏ(B)` norm, `∑_{|w| ≤ k} ∫_B (∂_w p)²` over the words
  `w` in the partial derivatives (each multi-index counted with its multiplicity, an equivalent
  norm), by the recursion `S₀ p = ∫_B p²`, `S_{k+1} p = ∫_B p² + ∑ᵢ S_k (∂ᵢ p)`;
* `traceWeight k j = (1 + j)^{2k−1}` — the weight of the spherical harmonics of degree `j` in the
  `W₂^{k−½}(S)` norm `∑ⱼ (1 + j)^{2k−1} ‖Yⱼ‖²_{L²(S)}`; a polynomial `p` is read on `S` through a
  harmonic `h` with `h = p` on `S` (`exists_harmonic_scalarSphereRestrict_eq`), whose homogeneous
  components `Yⱼ` are the spherical-harmonic components of `p|_S` (`sphericalHarmonicProjection_sphereRestrictLp`).

The comparison theorems:

* `ballSobolevSq_le_traceSum` — **the harmonic extension is bounded `W₂^{k−½}(S) → W₂ᵏ(B)`**, every
  `k ≥ 0`: `S_k h ≤ C ∑ⱼ (1 + j)^{2k−1} ‖Yⱼ‖²` for `h` harmonic. The components of `h` are orthogonal
  in `L²(B)` with `∫_B Yⱼ² = ‖Yⱼ‖²/(N + 2j)` (polar coordinates), and `∂ᵢ` maps them to harmonics of
  one degree less with `∑ᵢ ‖∂ᵢYⱼ‖² = j(N + 2j − 2)‖Yⱼ‖²` (Green's formula);
* `traceSum_le_ballSobolevSq` — **the trace is bounded `W₂ᵏ(B) → W₂^{k−½}(S)`**, every `k ≥ 1`,
  `N ≥ 2`: for `k = 1` by the trace inequality and the Dirichlet principle
  (`ClassicalAnalysis/Sphere/BallPolynomialGreen.lean`), and from `k` to `k + 1` by the angular
  derivatives `L_{ab} = x_a∂_b − x_b∂_a`, which are tangential, commute with `Δ` and with the
  homogeneous components, satisfy `∑_{a,b} ‖L_{ab}Yⱼ‖² = 2j(j + N − 2)‖Yⱼ‖²` and are bounded
  `W₂^{k+1}(B) → W₂ᵏ(B)`.

The boundary scale in `L²(S)`:

* `sphereSobolev N k` — **`W₂^{k−½}(S)` as a subspace of `L²(S)`**, the `f` with
  `∑ⱼ (1 + j)^{2k−1} ‖S(j) f‖² < ∞` (the domain of a diagonal operator,
  `ClassicalAnalysis/Operator/DiagonalOperator.lean`), with `sphereSobolevNormSq`;
* `sphereRestrictLp_mem_sphereSobolev`, `sphereSobolevNormSq_sphereRestrictLp` — the polynomial
  traces lie in every scale, with the norm read off the harmonic extension;
* `exists_sphereSobolevNormSq_sub_lt` — **the traces of harmonic polynomials are dense** in every
  scale;
* `sphereSobolevNormSq_le_ballSobolevSq`, `ballSobolevSq_scalarDirichletSolution_le` — the two
  comparison theorems in these norms: the trace bounded `W₂ᵏ(B) → W₂^{k−½}(S)` and the harmonic
  extension `scalarDirichletSolution`, a right inverse of the trace, bounded `W₂^{k−½}(S) → W₂ᵏ(B)`.

The completion of the ball scale and the trace on it are in `Spherical/BallSobolevCompletion.lean`.

Clifford-free in content; it lives here for the orthogonality of the spherical harmonics
(`Spherical/Orthogonality.lean`). See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory MvPolynomial

namespace CliffordAnalysis

open ClassicalAnalysis

variable {N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin N)
local notation "𝒫" => MvPolynomial (Fin N) ℝ

/-! ## Norms on the ball and on the sphere -/

/-- `∫_B p²`. -/
def ballSq (p : 𝒫) : ℝ := ∫ x in ball (0 : 𝔼) 1, ballPoly p x ^ 2

/-- `∫_S p²`. -/
def sphereSq (p : 𝒫) : ℝ := ∫ ω, scalarSphereRestrict N p ω ^ 2 ∂sphereMeasure N

/-- **The square of the `W₂ᵏ(B)` norm of a polynomial**: `S₀ p = ∫_B p²`,
`S_{k+1} p = ∫_B p² + ∑ᵢ S_k (∂ᵢ p)`. -/
def ballSobolevSq : ℕ → 𝒫 → ℝ
  | 0, p => ballSq p
  | k + 1, p => ballSq p + ∑ i, ballSobolevSq k (pderiv i p)

/-- The weight `(1 + j)^{2k−1}` of the degree-`j` spherical harmonics in `W₂^{k−½}(S)`. -/
def traceWeight (k j : ℕ) : ℝ := ((j : ℝ) + 1) ^ (2 * k) / ((j : ℝ) + 1)

/-- `∑_{j ≤ D} (1 + j)^{2k−1} ‖hⱼ‖²_{L²(S)}` over the homogeneous components of `h`. -/
def traceSum (k D : ℕ) (h : 𝒫) : ℝ :=
  ∑ j ∈ Finset.range (D + 1), traceWeight k j * sphereSq (homogeneousComponent j h)

theorem ballSq_nonneg (p : 𝒫) : 0 ≤ ballSq p :=
  setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _

theorem sphereSq_nonneg (p : 𝒫) : 0 ≤ sphereSq p :=
  integral_nonneg fun _ => sq_nonneg _

theorem traceWeight_pos (k j : ℕ) : 0 < traceWeight k j := by
  unfold traceWeight; positivity

private theorem traceSum_nonneg (k D : ℕ) (h : 𝒫) : 0 ≤ traceSum k D h :=
  Finset.sum_nonneg fun j _ => mul_nonneg (traceWeight_pos k j).le (sphereSq_nonneg _)

theorem ballSobolevSq_nonneg (k : ℕ) (p : 𝒫) : 0 ≤ ballSobolevSq k p := by
  induction k generalizing p with
  | zero => exact ballSq_nonneg p
  | succ k ih => exact add_nonneg (ballSq_nonneg p) (Finset.sum_nonneg fun i _ => ih _)

theorem ballSq_le_ballSobolevSq (k : ℕ) (p : 𝒫) : ballSq p ≤ ballSobolevSq k p := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ballSobolevSq_nonneg k _)

theorem ballSobolevSq_le_succ (k : ℕ) (p : 𝒫) : ballSobolevSq k p ≤ ballSobolevSq (k + 1) p := by
  induction k generalizing p with
  | zero => exact ballSq_le_ballSobolevSq 1 p
  | succ k ih =>
    show ballSq p + ∑ i, ballSobolevSq k (pderiv i p) ≤ ballSq p + ∑ i, ballSobolevSq (k + 1) (pderiv i p)
    gcongr with i
    exact ih _

/-- `S_k` increases with `k`. -/
theorem ballSobolevSq_mono {k l : ℕ} (h : k ≤ l) (p : 𝒫) : ballSobolevSq k p ≤ ballSobolevSq l p := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ballSobolevSq_le_succ _ p)

theorem ballSobolevSq_pderiv_le (k : ℕ) (p : 𝒫) (i : Fin N) :
    ballSobolevSq k (pderiv i p) ≤ ballSobolevSq (k + 1) p :=
  (Finset.single_le_sum (f := fun i => ballSobolevSq k (pderiv i p))
    (fun _ _ => ballSobolevSq_nonneg k _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (ballSq_nonneg p))

private theorem integrable_restrict_mul (p q : 𝒫) :
    Integrable (fun ω => scalarSphereRestrict N p ω * scalarSphereRestrict N q ω) (sphereMeasure N) :=
  integrable_sphereMeasure_of_continuous ((continuous_scalarSphereRestrict p).mul (continuous_scalarSphereRestrict q))

private theorem scalarSphereRestrict_mul (p q : 𝒫) (ω : unitSphere N) :
    scalarSphereRestrict N (p * q) ω = scalarSphereRestrict N p ω * scalarSphereRestrict N q ω := by
  simp [scalarSphereRestrict_apply]

/-! ## Orthogonality of the homogeneous components of a harmonic -/

private theorem integral_ball_mul_eq_zero (hN : 0 < N) {j l : ℕ} {Y Z : 𝒫}
    (hY : Y ∈ scalarHarmonicSubmodule N j) (hZ : Z ∈ scalarHarmonicSubmodule N l) (hjl : j ≠ l) :
    ∫ x in ball (0 : 𝔼) 1, ballPoly Y x * ballPoly Z x = 0 := by
  have h := integral_ball_of_isHomogeneous hN
    (((mem_scalarHarmonicSubmodule Y).1 hY).1.mul ((mem_scalarHarmonicSubmodule Z).1 hZ).1)
  simp only [scalarSphereRestrict_mul, integral_scalarSphereRestrict_mul_eq_zero_of_ne hY hZ hjl, ballPoly_mul] at h
  have hne : ((N + (j + l) : ℕ) : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.1 h).resolve_left hne

/-- The pairing of two finite sums of mutually orthogonal terms. -/
private theorem integral_sum_mul_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ℕ)
    (f : ℕ → α → ℝ) (c : ℕ → ℝ) (hf : ∀ j l, Integrable (fun x => f j x * f l x) μ)
    (horth : ∀ j l, j ≠ l → ∫ x, f j x * f l x ∂μ = 0) :
    ∫ x, (∑ j ∈ s, f j x) * ∑ l ∈ s, c l * f l x ∂μ = ∑ j ∈ s, c j * ∫ x, f j x ^ 2 ∂μ := by
  have e : ∀ j l x, f j x * (c l * f l x) = c l * (f j x * f l x) := fun j l x => by ring
  simp only [Finset.sum_mul_sum, e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hf j l).const_mul _]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun l _ => (hf j l).const_mul _, Finset.sum_eq_single j
    (fun l _ hlj => by rw [integral_const_mul, horth j l (Ne.symm hlj), mul_zero])
    (fun h => absurd hj h), integral_const_mul]
  simp only [sq]

/-- The square of a finite sum of mutually orthogonal terms. -/
private theorem integral_sum_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ℕ)
    (f : ℕ → α → ℝ) (hf : ∀ j l, Integrable (fun x => f j x * f l x) μ)
    (horth : ∀ j l, j ≠ l → ∫ x, f j x * f l x ∂μ = 0) :
    ∫ x, (∑ j ∈ s, f j x) ^ 2 ∂μ = ∑ j ∈ s, ∫ x, f j x ^ 2 ∂μ := by
  have h := integral_sum_mul_sum s f (fun _ => 1) hf horth
  simp only [one_mul] at h
  simpa [sq] using h

/-- A harmonic polynomial is the sum of its homogeneous components up to any `D` above them. -/
private theorem eq_sum_homogeneousComponent {D : ℕ} {h : 𝒫}
    (hD : ∀ j, D < j → homogeneousComponent j h = 0) :
    h = ∑ j ∈ Finset.range (D + 1), homogeneousComponent j h := by
  conv_lhs => rw [← sum_homogeneousComponent h]
  set M := max D h.totalDegree
  have e : ∀ T, T ≤ M → (∀ j, T < j → homogeneousComponent j h = 0) →
      ∑ j ∈ Finset.range (T + 1), homogeneousComponent j h =
        ∑ j ∈ Finset.range (M + 1), homogeneousComponent j h := fun T hT hz =>
    Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj =>
      hz j (by simp at hj; omega)
  rw [e _ (le_max_right _ _) fun j hj => homogeneousComponent_eq_zero j h hj, e _ (le_max_left _ _) hD]

private theorem mem_harmonic {h : 𝒫} (hΔ : scalarLaplacian h = 0) (j : ℕ) :
    homogeneousComponent j h ∈ scalarHarmonicSubmodule N j :=
  homogeneousComponent_mem_scalarHarmonicSubmodule hΔ j

/-- `∫_S h² = ∑ⱼ ‖hⱼ‖²` for `h` harmonic. -/
private theorem sphereSq_eq_sum {D : ℕ} {h : 𝒫} (hΔ : scalarLaplacian h = 0)
    (hD : ∀ j, D < j → homogeneousComponent j h = 0) :
    sphereSq h = ∑ j ∈ Finset.range (D + 1), sphereSq (homogeneousComponent j h) := by
  unfold sphereSq
  conv_lhs => rw [eq_sum_homogeneousComponent hD]
  simp only [map_sum, Finset.sum_apply]
  exact integral_sum_sq _ _ (fun j l => integrable_restrict_mul _ _)
    fun j l hjl => integral_scalarSphereRestrict_mul_eq_zero_of_ne (mem_harmonic hΔ j) (mem_harmonic hΔ l) hjl

/-- `∫_B h² = ∑ⱼ ‖hⱼ‖²/(N + 2j)` for `h` harmonic. -/
private theorem ballSq_eq_sum (hN : 0 < N) {D : ℕ} {h : 𝒫} (hΔ : scalarLaplacian h = 0)
    (hD : ∀ j, D < j → homogeneousComponent j h = 0) :
    ballSq h = ∑ j ∈ Finset.range (D + 1),
      sphereSq (homogeneousComponent j h) / ((N + (j + j) : ℕ) : ℝ) := by
  unfold ballSq
  conv_lhs => rw [eq_sum_homogeneousComponent hD]
  simp only [ballPoly_sum]
  rw [integral_sum_sq _ _ (fun j l => integrableOn_ball_of_continuous
    ((continuous_ballPoly _).mul (continuous_ballPoly _)))
    fun j l hjl => integral_ball_mul_eq_zero hN (mem_harmonic hΔ j) (mem_harmonic hΔ l) hjl]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpol := integral_ball_of_isHomogeneous hN
    ((homogeneousComponent_isHomogeneous j h).mul (homogeneousComponent_isHomogeneous j h))
  have hne : ((N + (j + j) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hne, mul_comm]
  simp only [ballPoly_mul, scalarSphereRestrict_mul] at hpol
  simpa only [sphereSq, sq] using hpol

/-- The Dirichlet energy of a harmonic: `∫_B |∇h|² = ∑ⱼ j ‖hⱼ‖²`. -/
private theorem energy_eq_sum (hN : 0 < N) {D : ℕ} {h : 𝒫} (hΔ : scalarLaplacian h = 0)
    (hD : ∀ j, D < j → homogeneousComponent j h = 0) :
    ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ i, pderiv i h * pderiv i h) x =
      ∑ j ∈ Finset.range (D + 1), (j : ℝ) * sphereSq (homogeneousComponent j h) := by
  have hg := integral_ball_green hN h h
  rw [hΔ, mul_zero, add_zero] at hg
  rw [hg]
  have hE : ∑ i, X i * pderiv i h =
      ∑ j ∈ Finset.range (D + 1), (j : ℝ) • homogeneousComponent j h := by
    conv_lhs => rw [eq_sum_homogeneousComponent hD]
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(homogeneousComponent_isHomogeneous j h).sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]
  rw [hE]
  have e : ∀ ω, scalarSphereRestrict N (h * ∑ j ∈ Finset.range (D + 1),
      (j : ℝ) • homogeneousComponent j h) ω =
      (∑ j ∈ Finset.range (D + 1), scalarSphereRestrict N (homogeneousComponent j h) ω) *
        ∑ l ∈ Finset.range (D + 1), (l : ℝ) * scalarSphereRestrict N (homogeneousComponent l h) ω :=
    fun ω => by
      have hh := eq_sum_homogeneousComponent hD
      rw [show scalarSphereRestrict N (h * ∑ j ∈ Finset.range (D + 1),
          (j : ℝ) • homogeneousComponent j h) ω = scalarSphereRestrict N
          ((∑ j ∈ Finset.range (D + 1), homogeneousComponent j h) * ∑ j ∈ Finset.range (D + 1),
          (j : ℝ) • homogeneousComponent j h) ω by rw [← hh]]
      simp only [scalarSphereRestrict_mul, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply,
        smul_eq_mul]
  simp only [e]
  exact integral_sum_mul_sum _ _ _ (fun j l => integrable_restrict_mul _ _)
    fun j l hjl => integral_scalarSphereRestrict_mul_eq_zero_of_ne (mem_harmonic hΔ j) (mem_harmonic hΔ l) hjl

/-! ## The gradient of a spherical harmonic -/

theorem scalarLaplacian_pderiv (a : Fin N) (p : 𝒫) :
    scalarLaplacian (pderiv a p) = pderiv a (scalarLaplacian p) := by
  simp only [scalarLaplacian_apply, map_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [mvPolynomial_pderiv_comm b a, mvPolynomial_pderiv_comm b a (pderiv b p)]

theorem sphereSq_eq_integral_mul (p : 𝒫) :
    sphereSq p = ∫ ω, scalarSphereRestrict N (p * p) ω ∂sphereMeasure N := by
  simp only [sphereSq, scalarSphereRestrict_mul, sq]

theorem ballSq_eq_integral_mul (p : 𝒫) :
    ballSq p = ∫ x in ball (0 : 𝔼) 1, ballPoly (p * p) x := by
  simp only [ballSq, ballPoly_mul, sq]

/-- **`∑ᵢ ‖∂ᵢY‖²_{L²(S)} = m(N + 2m − 2)‖Y‖²_{L²(S)}`** for a spherical harmonic `Y` of degree `m`. -/
theorem sum_sphereSq_pderiv (hN : 0 < N) {m : ℕ} {Y : 𝒫} (hY : Y ∈ scalarHarmonicSubmodule N m) :
    ∑ i, sphereSq (pderiv i Y) = ((N + (m - 1 + (m - 1)) : ℕ) : ℝ) * ((m : ℝ) * sphereSq Y) := by
  obtain ⟨hh, hΔ⟩ := (mem_scalarHarmonicSubmodule Y).1 hY
  have hen := integral_ball_grad_sq_of_harmonic hN hh hΔ
  have hpol : ∀ i, ((N + (m - 1 + (m - 1)) : ℕ) : ℝ) *
      ∫ x in ball (0 : 𝔼) 1, ballPoly (pderiv i Y * pderiv i Y) x =
        ∫ ω, scalarSphereRestrict N (pderiv i Y * pderiv i Y) ω ∂sphereMeasure N := fun i =>
    integral_ball_of_isHomogeneous hN (hh.pderiv.mul hh.pderiv)
  simp only [sphereSq_eq_integral_mul, ← hpol, ← Finset.mul_sum, ← integral_ball_ballPoly_sum, hen]

/-! ## The harmonic extension: `W₂^{k−½}(S) → W₂ᵏ(B)` -/

/-- The constant of the harmonic extension. -/
def extConst (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 1 + (N + 2) * extConst N k

theorem extConst_nonneg (k : ℕ) : 0 ≤ extConst N k := by
  induction k with
  | zero => simp [extConst]
  | succ k ih => simp only [extConst]; positivity

private theorem traceWeight_mul_succ (k j : ℕ) : traceWeight k j * ((j : ℝ) + 1) = ((j : ℝ) + 1) ^ (2 * k) := by
  unfold traceWeight; field_simp

private theorem one_div_le_traceWeight (hN : 0 < N) (k j : ℕ) :
    1 / ((N + (j + j) : ℕ) : ℝ) ≤ traceWeight k j := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc 1 / ((N + (j + j) : ℕ) : ℝ) ≤ 1 / ((j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
    _ ≤ traceWeight k j :=
        div_le_div_of_nonneg_right (one_le_pow₀ (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]))
          (by positivity)

private theorem ballSq_le_traceSum (hN : 0 < N) (k D : ℕ) {h : 𝒫} (hΔ : scalarLaplacian h = 0)
    (hD : ∀ j, D < j → homogeneousComponent j h = 0) : ballSq h ≤ traceSum k D h := by
  rw [ballSq_eq_sum hN hΔ hD, traceSum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right (one_div_le_traceWeight hN k j) (sphereSq_nonneg _)

private theorem traceWeight_step (k j : ℕ) :
    traceWeight k j * (((N + (j + j) : ℕ) : ℝ) * ((j : ℝ) + 1)) ≤
      ((N : ℝ) + 2) * traceWeight (k + 1) (j + 1) := by
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have e1 : traceWeight k j * (((N + (j + j) : ℕ) : ℝ) * ((j : ℝ) + 1)) =
      ((j : ℝ) + 1) ^ (2 * k) * ((N : ℝ) + 2 * j) := by
    rw [mul_comm (((N + (j + j) : ℕ) : ℝ)), ← mul_assoc, traceWeight_mul_succ]; push_cast; ring
  have e2 : traceWeight (k + 1) (j + 1) = ((j : ℝ) + 2) ^ (2 * k) * ((j : ℝ) + 2) := by
    unfold traceWeight; push_cast
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ, pow_succ]
    field_simp
    ring
  rw [e1, e2]
  have h1 : ((j : ℝ) + 1) ^ (2 * k) ≤ ((j : ℝ) + 2) ^ (2 * k) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : (N : ℝ) + 2 * j ≤ ((N : ℝ) + 2) * ((j : ℝ) + 2) := by
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  calc ((j : ℝ) + 1) ^ (2 * k) * ((N : ℝ) + 2 * j)
      ≤ ((j : ℝ) + 2) ^ (2 * k) * (((N : ℝ) + 2) * ((j : ℝ) + 2)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

private theorem sum_range_succ_shift_le {f : ℕ → ℝ} (D : ℕ) (hf : ∀ j, 0 ≤ f j) (hD : f (D + 1) = 0) :
    ∑ j ∈ Finset.range (D + 1), f (j + 1) ≤ ∑ j ∈ Finset.range (D + 1), f j := by
  have h1 := Finset.sum_range_succ' f (D + 1)
  have h2 := Finset.sum_range_succ f (D + 1)
  rw [hD, add_zero] at h2
  linarith [hf 0]

private theorem sum_traceSum_pderiv_le (hN : 0 < N) (k D : ℕ) {h : 𝒫} (hΔ : scalarLaplacian h = 0)
    (hD : ∀ j, D < j → homogeneousComponent j h = 0) :
    ∑ i, traceSum k D (pderiv i h) ≤ ((N : ℝ) + 2) * traceSum (k + 1) D h := by
  have e : ∑ i, traceSum k D (pderiv i h) = ∑ j ∈ Finset.range (D + 1), traceWeight k j *
      (((N + (j + j) : ℕ) : ℝ) * (((j : ℝ) + 1) * sphereSq (homogeneousComponent (j + 1) h))) := by
    simp only [traceSum, homogeneousComponent_pderiv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, sum_sphereSq_pderiv hN (mem_harmonic hΔ (j + 1)), Nat.add_sub_cancel]
    push_cast
    ring
  rw [e, traceSum, Finset.mul_sum]
  calc ∑ j ∈ Finset.range (D + 1), traceWeight k j *
        (((N + (j + j) : ℕ) : ℝ) * (((j : ℝ) + 1) * sphereSq (homogeneousComponent (j + 1) h)))
      ≤ ∑ j ∈ Finset.range (D + 1), ((N : ℝ) + 2) *
          (traceWeight (k + 1) (j + 1) * sphereSq (homogeneousComponent (j + 1) h)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using traceWeight_step (N := N) k j)
          (sphereSq_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (D + 1), ((N : ℝ) + 2) *
          (traceWeight (k + 1) j * sphereSq (homogeneousComponent j h)) :=
        sum_range_succ_shift_le (f := fun j => ((N : ℝ) + 2) *
          (traceWeight (k + 1) j * sphereSq (homogeneousComponent j h))) D
          (fun j => mul_nonneg (by positivity) (mul_nonneg (traceWeight_pos _ _).le (sphereSq_nonneg _)))
          (by simp [hD (D + 1) (by omega), sphereSq])

/-- **The harmonic extension is bounded `W₂^{k−½}(S) → W₂ᵏ(B)`** on polynomials, every `k ≥ 0`:
for `h` harmonic with homogeneous components `hⱼ` (`j ≤ D`),
`S_k h ≤ C ∑ⱼ (1 + j)^{2k−1} ‖hⱼ‖²_{L²(S)}`. -/
theorem ballSobolevSq_le_traceSum (hN : 0 < N) (k : ℕ) : ∀ (D : ℕ) (h : 𝒫),
    scalarLaplacian h = 0 → (∀ j, D < j → homogeneousComponent j h = 0) →
      ballSobolevSq k h ≤ extConst N k * traceSum k D h := by
  induction k with
  | zero =>
    intro D h hΔ hD
    simpa [ballSobolevSq, extConst] using ballSq_le_traceSum hN 0 D hΔ hD
  | succ k ih =>
    intro D h hΔ hD
    have hi : ∀ i, ballSobolevSq k (pderiv i h) ≤ extConst N k * traceSum k D (pderiv i h) :=
      fun i => ih D (pderiv i h) (by rw [scalarLaplacian_pderiv, hΔ, map_zero])
        fun j hj => by rw [homogeneousComponent_pderiv, hD (j + 1) (by omega), map_zero]
    have hs := sum_traceSum_pderiv_le hN k D hΔ hD
    have hb := ballSq_le_traceSum hN (k + 1) D hΔ hD
    have hsum : ∑ i, ballSobolevSq k (pderiv i h) ≤ extConst N k * ∑ i, traceSum k D (pderiv i h) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hi i
    have hC := extConst_nonneg (N := N) k
    show ballSq h + ∑ i, ballSobolevSq k (pderiv i h) ≤ (1 + (N + 2) * extConst N k) * traceSum (k + 1) D h
    nlinarith [mul_le_mul_of_nonneg_left hs hC]

/-! ## Bounds on the ball scale -/

theorem ballSobolevSq_zero (k : ℕ) : ballSobolevSq k (0 : 𝒫) = 0 := by
  induction k with
  | zero => simp [ballSobolevSq, ballSq]
  | succ k ih => simp [ballSobolevSq, ballSq, ih]

private theorem ballSobolevSq_neg (k : ℕ) (q : 𝒫) : ballSobolevSq k (-q) = ballSobolevSq k q := by
  induction k generalizing q with
  | zero => simp [ballSobolevSq, ballSq]
  | succ k ih => simp [ballSobolevSq, ballSq, ih]

private theorem ballSq_add_le (q r : 𝒫) : ballSq (q + r) ≤ 2 * ballSq q + 2 * ballSq r := by
  unfold ballSq
  have hi : ∀ p : 𝒫, IntegrableOn (fun x => ballPoly p x ^ 2) (ball (0 : 𝔼) 1) := fun p =>
    integrableOn_ball_of_continuous ((continuous_ballPoly p).pow 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi q).const_mul _) ((hi r).const_mul _)]
  refine setIntegral_mono_on (hi _) (((hi q).const_mul _).add ((hi r).const_mul _)) measurableSet_ball
    fun x _ => ?_
  simp only [ballPoly_add]
  nlinarith [sq_nonneg (ballPoly q x - ballPoly r x)]

theorem ballSobolevSq_add_le (k : ℕ) (q r : 𝒫) :
    ballSobolevSq k (q + r) ≤ 2 * ballSobolevSq k q + 2 * ballSobolevSq k r := by
  induction k generalizing q r with
  | zero => exact ballSq_add_le q r
  | succ k ih =>
    show ballSq (q + r) + ∑ i, ballSobolevSq k (pderiv i (q + r)) ≤
      2 * (ballSq q + ∑ i, ballSobolevSq k (pderiv i q)) + 2 * (ballSq r + ∑ i, ballSobolevSq k (pderiv i r))
    have hs : ∑ i, ballSobolevSq k (pderiv i (q + r)) ≤
        2 * ∑ i, ballSobolevSq k (pderiv i q) + 2 * ∑ i, ballSobolevSq k (pderiv i r) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by rw [map_add]; exact ih _ _
    linarith [ballSq_add_le q r]

theorem ballSobolevSq_sub_le (k : ℕ) (q r : 𝒫) :
    ballSobolevSq k (q - r) ≤ 2 * ballSobolevSq k q + 2 * ballSobolevSq k r := by
  rw [sub_eq_add_neg, ← ballSobolevSq_neg k r]; exact ballSobolevSq_add_le k q (-r)

private theorem ballSq_X_mul_le (a : Fin N) (q : 𝒫) : ballSq (X a * q) ≤ ballSq q := by
  unfold ballSq
  refine setIntegral_mono_on (integrableOn_ball_of_continuous ((continuous_ballPoly _).pow 2))
    (integrableOn_ball_of_continuous ((continuous_ballPoly _).pow 2)) measurableSet_ball fun x hx => ?_
  have ha : x a ^ 2 ≤ 1 := by
    have h1 : x a ^ 2 ≤ ∑ i, x i ^ 2 :=
      Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a)
    have h2 := EuclideanSpace.real_norm_sq_eq x
    have h3 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    nlinarith [norm_nonneg x]
  simp only [ballPoly_mul, ballPoly_X, mul_pow]
  nlinarith [sq_nonneg (ballPoly q x)]

/-- The constant of the multiplication by a coordinate. -/
def mulConst (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 * mulConst N k + 2 * N + 1

theorem mulConst_nonneg (k : ℕ) : 0 ≤ mulConst N k := by
  induction k with
  | zero => simp [mulConst]
  | succ k ih => simp only [mulConst]; positivity

/-- Multiplication by a coordinate is bounded on `W₂ᵏ(B)`. -/
private theorem ballSobolevSq_X_mul_le (k : ℕ) : ∀ (a : Fin N) (q : 𝒫),
    ballSobolevSq k (X a * q) ≤ mulConst N k * ballSobolevSq k q := by
  induction k with
  | zero => intro a q; simpa [ballSobolevSq, mulConst] using ballSq_X_mul_le a q
  | succ k ih =>
    intro a q
    have hd : ∀ i, ballSobolevSq k (pderiv i (X a * q)) ≤
        2 * (mulConst N k * ballSobolevSq k (pderiv i q)) + 2 * ballSobolevSq k q := fun i => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X]
      refine (ballSobolevSq_add_le k _ _).trans (add_le_add (by linarith [ih a (pderiv i q)]) ?_)
      by_cases h : i = a
      · subst h; simp
      · simp [Ne.symm h, ballSobolevSq_zero, ballSobolevSq_nonneg]
    have hs : ∑ i, ballSobolevSq k (pderiv i (X a * q)) ≤
        2 * mulConst N k * ballSobolevSq (k + 1) q + 2 * N * ballSobolevSq (k + 1) q := by
      refine (Finset.sum_le_sum fun i _ => hd i).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : ∑ i, ballSobolevSq k (pderiv i q) ≤ ballSobolevSq (k + 1) q :=
        le_add_of_nonneg_left (ballSq_nonneg q)
      have h2 := ballSobolevSq_le_succ k q
      have h3 := mulConst_nonneg (N := N) k
      have h4 := ballSobolevSq_nonneg k q
      have h5 : (0 : ℝ) ≤ N := N.cast_nonneg
      nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h5]
    have hb : ballSq (X a * q) ≤ ballSobolevSq (k + 1) q :=
      (ballSq_X_mul_le a q).trans (ballSq_le_ballSobolevSq _ q)
    show ballSq (X a * q) + ∑ i, ballSobolevSq k (pderiv i (X a * q)) ≤
      (2 * mulConst N k + 2 * N + 1) * ballSobolevSq (k + 1) q
    linarith

/-- The constant of the angular derivatives. -/
def angConst (N k : ℕ) : ℝ := 4 * mulConst N k

/-- **The angular derivatives are bounded `W₂^{k+1}(B) → W₂ᵏ(B)`.** -/
theorem ballSobolevSq_angular_le (k : ℕ) (a b : Fin N) (p : 𝒫) :
    ballSobolevSq k (scalarAngularMomentum a b p) ≤ angConst N k * ballSobolevSq (k + 1) p := by
  rw [scalarAngularMomentum_apply]
  have h1 := ballSobolevSq_X_mul_le k a (pderiv b p)
  have h2 := ballSobolevSq_X_mul_le k b (pderiv a p)
  have h3 := ballSobolevSq_pderiv_le k p b
  have h4 := ballSobolevSq_pderiv_le k p a
  have hm := mulConst_nonneg (N := N) k
  have := ballSobolevSq_sub_le k (X a * pderiv b p) (X b * pderiv a p)
  unfold angConst
  nlinarith [mul_le_mul_of_nonneg_left h3 hm, mul_le_mul_of_nonneg_left h4 hm]

/-! ## The angular derivatives -/

/-- **`L_{ab}` is tangential**: it maps a polynomial vanishing on `S` to one vanishing on `S`. -/
theorem scalarSphereRestrict_angular_eq_zero {q : 𝒫} (hq : scalarSphereRestrict N q = 0)
    (a b : Fin N) : scalarSphereRestrict N (scalarAngularMomentum a b q) = 0 := by
  by_cases hab : a = b
  · subst hab; simp [scalarAngularMomentum_apply]
  funext ω
  set γ : ℝ → 𝔼 := fun t => planeRotationLinear a b t (ω : 𝔼)
  have hγ : ∀ t, γ t ∈ unitSphere N := fun t => by
    rw [mem_unitSphere_iff, norm_planeRotationLinear hab, ← mem_unitSphere_iff]; exact ω.2
  have hg : (fun t => ballPoly q (γ t)) = fun _ => (0 : ℝ) := funext fun t =>
    congrFun hq ⟨γ t, hγ t⟩
  have hd := (hasFDerivAt_ballPoly q (γ 0)).comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_planeRotationLinear a b 0 (ω : 𝔼))
  have hd' : HasDerivAt (fun t => ballPoly q (γ t)) 0 0 := by rw [hg]; exact hasDerivAt_const _ _
  have h0 := hd.unique hd'
  have hγ0 : γ 0 = ω := planeRotationLinear_zero a b _
  rw [hγ0] at h0
  simp only [planeRotationDeriv, Real.sin_zero, Real.cos_zero, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, PiLp.proj_apply, map_add, map_smul,
    PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    neg_mul, zero_mul, one_mul, sub_zero, zero_sub, neg_zero] at h0
  rw [scalarSphereRestrict_eq_ballPoly, scalarAngularMomentum_apply, ballPoly_sub, ballPoly_mul,
    ballPoly_mul, ballPoly_X, ballPoly_X, Pi.zero_apply]
  linarith

/-- `L_{ab}` commutes with the homogeneous components. -/
theorem homogeneousComponent_angular (a b : Fin N) (j : ℕ) (h : 𝒫) :
    homogeneousComponent j (scalarAngularMomentum a b h) =
      scalarAngularMomentum a b (homogeneousComponent j h) := by
  simp only [scalarAngularMomentum_apply, map_sub]
  cases j with
  | zero =>
    rw [homogeneousComponent_zero_X_mul, homogeneousComponent_zero_X_mul, homogeneousComponent_zero]
    simp
  | succ m => rw [homogeneousComponent_succ_X_mul, homogeneousComponent_succ_X_mul,
      homogeneousComponent_pderiv, homogeneousComponent_pderiv]

private theorem sum_sq_sub_sq (u v : Fin N → ℝ) :
    ∑ a, ∑ b, (u a * v b - u b * v a) ^ 2 =
      2 * ((∑ a, u a ^ 2) * ∑ b, v b ^ 2) - 2 * (∑ a, u a * v a) ^ 2 := by
  have e : ∀ a b, (u a * v b - u b * v a) ^ 2 =
      u a ^ 2 * v b ^ 2 + u b ^ 2 * v a ^ 2 - 2 * ((u a * v a) * (u b * v b)) := fun a b => by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **`∑_{a,b} ‖L_{ab}Y‖² = 2j(j + N − 2)‖Y‖²`** for a spherical harmonic `Y` of degree `j`. -/
private theorem sum_sphereSq_angular (hN : 0 < N) {j : ℕ} {Y : 𝒫} (hY : Y ∈ scalarHarmonicSubmodule N j) :
    ∑ a, ∑ b, sphereSq (scalarAngularMomentum a b Y) =
      2 * ((j : ℝ) * ((N : ℝ) + j - 2)) * sphereSq Y := by
  have hh := ((mem_scalarHarmonicSubmodule Y).1 hY).1
  have hpt : ∀ ω : unitSphere N, ∑ a, ∑ b, scalarSphereRestrict N (scalarAngularMomentum a b Y) ω ^ 2 =
      2 * ∑ b, scalarSphereRestrict N (pderiv b Y) ω ^ 2 -
        2 * (j : ℝ) ^ 2 * scalarSphereRestrict N Y ω ^ 2 := fun ω => by
    have hu := sum_sq_euclideanSpaceEquiv ω
    have hE := congrArg (fun q => scalarSphereRestrict N q ω) hh.sum_X_mul_pderiv
    simp only [scalarSphereRestrict_apply, map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at hE
    simp only [scalarSphereRestrict_apply, scalarAngularMomentum_apply, map_sub, map_mul, eval_X]
    rw [sum_sq_sub_sq (fun a => euclideanSpaceEquiv N ω.1 a)
      (fun b => eval (euclideanSpaceEquiv N ω.1) (pderiv b Y)), hu, hE]
    ring
  have hint : ∀ q : 𝒫, Integrable (fun ω => scalarSphereRestrict N q ω ^ 2) (sphereMeasure N) :=
    fun q => integrable_sphereMeasure_of_continuous ((continuous_scalarSphereRestrict q).pow 2)
  have e1 : ∑ a, ∑ b, sphereSq (scalarAngularMomentum a b Y) =
      2 * ∑ b, sphereSq (pderiv b Y) - 2 * (j : ℝ) ^ 2 * sphereSq Y := by
    have hs : ∀ a, ∑ b, sphereSq (scalarAngularMomentum a b Y) =
        ∫ ω, ∑ b, scalarSphereRestrict N (scalarAngularMomentum a b Y) ω ^ 2 ∂sphereMeasure N :=
      fun a => (integral_finsetSum _ fun b _ => hint _).symm
    simp only [hs]
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint _]
    simp only [hpt]
    rw [integral_sub ((integrable_finsetSum _ fun b _ => hint _).const_mul _) ((hint Y).const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun b _ => hint _]
    rfl
  rw [e1, sum_sphereSq_pderiv hN hY]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hc : ((N + (j - 1 + (j - 1)) : ℕ) : ℝ) = (N : ℝ) + 2 * j - 2 := by
      rw [show N + (j - 1 + (j - 1)) = N + 2 * j - 2 by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hc]; ring

/-! ## The trace: `W₂ᵏ(B) → W₂^{k−½}(S)` -/

private theorem traceWeight_one (j : ℕ) : traceWeight 1 j = (j : ℝ) + 1 := by
  unfold traceWeight; field_simp

private theorem traceWeight_succ_succ (k j : ℕ) :
    traceWeight (k + 2) j = ((j : ℝ) + 1) ^ 2 * traceWeight (k + 1) j := by
  unfold traceWeight
  rw [show 2 * (k + 2) = 2 * (k + 1) + 2 by ring, pow_add]
  ring

theorem integral_ball_grad_sq_eq_sum (p : 𝒫) :
    ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ i, pderiv i p * pderiv i p) x = ∑ i, ballSq (pderiv i p) := by
  rw [integral_ball_ballPoly_sum]
  exact Finset.sum_congr rfl fun i _ => (ballSq_eq_integral_mul _).symm

/-- **The trace is bounded `W₂¹(B) → W₂^{½}(S)`**: `∑ⱼ (1 + j) ‖hⱼ‖² ≤ (N + 1) S₁ p` for a harmonic
`h` with `h = p` on `S`, by the trace inequality and the Dirichlet principle. -/
private theorem traceSum_one_le (hN : 0 < N) {D : ℕ} {p h : 𝒫} (hΔ : scalarLaplacian h = 0)
    (hD : ∀ j, D < j → homogeneousComponent j h = 0)
    (htr : scalarSphereRestrict N h = scalarSphereRestrict N p) :
    traceSum 1 D h ≤ ((N : ℝ) + 1) * ballSobolevSq 1 p := by
  have e : traceSum 1 D h = sphereSq h +
      ∫ x in ball (0 : 𝔼) 1, ballPoly (∑ i, pderiv i h * pderiv i h) x := by
    rw [sphereSq_eq_sum hΔ hD, energy_eq_sum hN hΔ hD, traceSum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [traceWeight_one]; ring
  have hs : sphereSq h = sphereSq p := by simp only [sphereSq, htr]
  have htrace := integral_sphere_sq_le hN p
  have hdir := integral_ball_grad_sq_le hN hΔ htr
  rw [← sphereSq_eq_integral_mul, ← ballSq_eq_integral_mul, integral_ball_grad_sq_eq_sum] at htrace
  rw [integral_ball_grad_sq_eq_sum, integral_ball_grad_sq_eq_sum] at hdir
  rw [e, hs, integral_ball_grad_sq_eq_sum]
  have hg : 0 ≤ ∑ i, ballSq (pderiv i p) := Finset.sum_nonneg fun i _ => ballSq_nonneg _
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  show _ ≤ ((N : ℝ) + 1) * (ballSq p + ∑ i, ballSq (pderiv i p))
  nlinarith

/-- **The step of the angular derivatives**: `‖h‖²_{k+3/2} ≤ 2‖h‖²_{k+1/2} + ∑_{a,b} ‖L_{ab}h‖²_{k+1/2}`
for `h` harmonic, `N ≥ 2`. -/
theorem traceSum_succ_succ_le (hN : 2 ≤ N) (k D : ℕ) {h : 𝒫} (hΔ : scalarLaplacian h = 0) :
    traceSum (k + 2) D h ≤ 2 * traceSum (k + 1) D h +
      ∑ a, ∑ b, traceSum (k + 1) D (scalarAngularMomentum a b h) := by
  have hN0 : 0 < N := by omega
  have e : ∑ a, ∑ b, traceSum (k + 1) D (scalarAngularMomentum a b h) =
      ∑ j ∈ Finset.range (D + 1), traceWeight (k + 1) j *
        (2 * ((j : ℝ) * ((N : ℝ) + j - 2)) * sphereSq (homogeneousComponent j h)) := by
    simp only [traceSum, homogeneousComponent_angular]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := Finset.univ) (t := Finset.range (D + 1))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm, sum_sphereSq_angular hN0 (mem_harmonic hΔ j)]
  rw [e, traceSum, traceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [traceWeight_succ_succ]
  have hw := traceWeight_pos (k + 1) j
  have hs := sphereSq_nonneg (homogeneousComponent j h)
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : ((j : ℝ) + 1) ^ 2 ≤ 2 + 2 * ((j : ℝ) * ((N : ℝ) + j - 2)) := by
    nlinarith [sq_nonneg ((j : ℝ) - 1), mul_le_mul_of_nonneg_left hN2 hj]
  have := mul_le_mul_of_nonneg_right hq (mul_nonneg hw.le hs)
  nlinarith

/-- The constant of the trace. -/
def trConst (N : ℕ) : ℕ → ℝ
  | 0 => N + 1
  | k + 1 => trConst N k * (2 + N ^ 2 * angConst N (k + 1))

theorem trConst_nonneg (k : ℕ) : 0 ≤ trConst N k := by
  induction k with
  | zero => simp only [trConst]; positivity
  | succ k ih =>
    simp only [trConst, angConst]
    have := mulConst_nonneg (N := N) (k + 1)
    positivity

/-- **The trace is bounded `W₂ᵏ(B) → W₂^{k−½}(S)`** on polynomials, every `k ≥ 1`, `N ≥ 2`: for `h`
harmonic with `h = p` on `S` and homogeneous components `hⱼ` (`j ≤ D`),
`∑ⱼ (1 + j)^{2k−1} ‖hⱼ‖²_{L²(S)} ≤ C S_k p`. -/
theorem traceSum_le_ballSobolevSq (hN : 2 ≤ N) (k : ℕ) : ∀ (D : ℕ) (p h : 𝒫),
    scalarLaplacian h = 0 → (∀ j, D < j → homogeneousComponent j h = 0) →
      scalarSphereRestrict N h = scalarSphereRestrict N p →
        traceSum (k + 1) D h ≤ trConst N k * ballSobolevSq (k + 1) p := by
  have hN0 : 0 < N := by omega
  induction k with
  | zero => exact fun D p h hΔ hD htr => traceSum_one_le hN0 hΔ hD htr
  | succ k ih =>
    intro D p h hΔ hD htr
    have hT : 0 ≤ trConst N k := trConst_nonneg k
    have hL : ∀ a b, traceSum (k + 1) D (scalarAngularMomentum a b h) ≤
        trConst N k * (angConst N (k + 1) * ballSobolevSq (k + 2) p) := fun a b => by
      have h1 := ih D (scalarAngularMomentum a b p) (scalarAngularMomentum a b h)
        (by rw [scalarLaplacian_scalarAngularMomentum, hΔ, map_zero])
        (fun j hj => by rw [homogeneousComponent_angular, hD j hj, map_zero])
        (by
          have h0 := scalarSphereRestrict_angular_eq_zero
            (q := h - p) (by rw [map_sub, htr, sub_self]) a b
          rwa [map_sub, map_sub, sub_eq_zero] at h0)
      exact h1.trans (mul_le_mul_of_nonneg_left (ballSobolevSq_angular_le (k + 1) a b p) hT)
    have hstep := traceSum_succ_succ_le hN k D hΔ
    have hprev := (ih D p h hΔ hD htr).trans
      (mul_le_mul_of_nonneg_left (ballSobolevSq_le_succ (k + 1) p) hT)
    have hsum : ∑ a, ∑ b, traceSum (k + 1) D (scalarAngularMomentum a b h) ≤
        (N : ℝ) ^ 2 * (trConst N k * (angConst N (k + 1) * ballSobolevSq (k + 2) p)) := by
      refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hL a b).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring_nf; rfl
    show _ ≤ trConst N k * (2 + N ^ 2 * angConst N (k + 1)) * ballSobolevSq (k + 2) p
    nlinarith

/-! ## The boundary scale `W₂^{k−½}(S)` in `L²(S)` -/

/-- **`W₂^{k−½}(S)` as a subspace of `L²(S)`**: the `f` with `∑ⱼ (1 + j)^{2k−1} ‖S(j) f‖² < ∞`,
`S(j)` the orthogonal projection onto the spherical harmonics of degree `j`. -/
def sphereSobolev (N k : ℕ) : Submodule ℝ (Lp ℝ 2 (sphereMeasure N)) :=
  diagonalDomain (sphericalHarmonicLp N) fun j => Real.sqrt (traceWeight k j)

/-- The square of the `W₂^{k−½}(S)` norm, `∑ⱼ (1 + j)^{2k−1} ‖S(j) f‖²`. -/
def sphereSobolevNormSq (k : ℕ) (f : Lp ℝ 2 (sphereMeasure N)) : ℝ :=
  ∑' j, traceWeight k j * ‖sphericalHarmonicProjection N j f‖ ^ 2

theorem sphereSobolevNormSq_nonneg (k : ℕ) (f : Lp ℝ 2 (sphereMeasure N)) :
    0 ≤ sphereSobolevNormSq k f :=
  tsum_nonneg fun j => mul_nonneg (traceWeight_pos k j).le (sq_nonneg _)

private theorem norm_sqrt_smul_sq (k j : ℕ) (v : Lp ℝ 2 (sphereMeasure N)) :
    ‖Real.sqrt (traceWeight k j) • v‖ ^ 2 = traceWeight k j * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (traceWeight_pos k j).le]

theorem mem_sphereSobolev {k : ℕ} {f : Lp ℝ 2 (sphereMeasure N)} :
    f ∈ sphereSobolev N k ↔
      Summable fun j => traceWeight k j * ‖sphericalHarmonicProjection N j f‖ ^ 2 := by
  simp only [sphereSobolev, mem_diagonalDomain, norm_sqrt_smul_sq]
  rfl

/-- `‖p|_S‖²_{L²(S)} = ∫_S p²`. -/
theorem norm_sphereRestrictLp_sq_eq_sphereSq (q : 𝒫) : ‖sphereRestrictLp N q‖ ^ 2 = sphereSq q :=
  norm_sphereRestrictLp_sq q

/-- **The spherical-harmonic components of a polynomial trace**: for `h` harmonic with `h = p` on
`S`, `S(j)(p|_S) = hⱼ|_S`. -/
theorem sphericalHarmonicProjection_sphereRestrictLp {D : ℕ} {p h : 𝒫} (hΔ : scalarLaplacian h = 0)
    (hD : ∀ j, D < j → homogeneousComponent j h = 0)
    (htr : scalarSphereRestrict N h = scalarSphereRestrict N p) (j : ℕ) :
    sphericalHarmonicProjection N j (sphereRestrictLp N p) =
      sphereRestrictLp N (homogeneousComponent j h) := by
  have hmem : ∀ m, sphereRestrictLp N (homogeneousComponent m h) ∈ sphericalHarmonicLp N m :=
    fun m => Submodule.mem_map_of_mem (mem_harmonic hΔ m)
  have hsum : sphereRestrictLp N h =
      ∑ m ∈ Finset.range (D + 1), sphereRestrictLp N (homogeneousComponent m h) := by
    conv_lhs => rw [eq_sum_homogeneousComponent hD]
    rw [map_sum]
  rw [← sphereRestrictLp_eq_of_scalarSphereRestrict_eq htr, hsum, map_sum]
  have e : ∀ m ∈ Finset.range (D + 1), sphericalHarmonicProjection N j
      (sphereRestrictLp N (homogeneousComponent m h)) =
      if m = j then sphereRestrictLp N (homogeneousComponent j h) else 0 := fun m _ => by
    split_ifs with hmj
    · subst hmj
      exact (Submodule.starProjection_eq_self_iff).2 (hmem m)
    · exact starProjection_eq_zero_of_mem sphericalHarmonicLp_orthogonalFamily hmj (hmem m)
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · rw [hD j (by simp at hj; omega), map_zero]

/-- The `W₂^{k−½}(S)` norm of a polynomial trace is the weighted sum over the components of its
harmonic extension. -/
theorem sphereSobolevNormSq_sphereRestrictLp (k : ℕ) {D : ℕ} {p h : 𝒫} (hΔ : scalarLaplacian h = 0)
    (hD : ∀ j, D < j → homogeneousComponent j h = 0)
    (htr : scalarSphereRestrict N h = scalarSphereRestrict N p) :
    sphereSobolevNormSq k (sphereRestrictLp N p) = traceSum k D h := by
  rw [sphereSobolevNormSq, traceSum, tsum_eq_sum (s := Finset.range (D + 1))]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [sphericalHarmonicProjection_sphereRestrictLp hΔ hD htr, norm_sphereRestrictLp_sq_eq_sphereSq]
  · intro j hj
    rw [sphericalHarmonicProjection_sphereRestrictLp hΔ hD htr, hD j (by simp at hj; omega), map_zero,
      norm_zero]
    simp

/-- **The polynomial traces lie in every `W₂^{k−½}(S)`.** -/
theorem sphereRestrictLp_mem_sphereSobolev (hN : 0 < N) (k : ℕ) (p : 𝒫) :
    sphereRestrictLp N p ∈ sphereSobolev N k := by
  set h := scalarDirichletSolution hN p
  have hD : ∀ j, h.totalDegree < j → homogeneousComponent j h = 0 := fun j hj =>
    homogeneousComponent_eq_zero j h hj
  rw [mem_sphereSobolev]
  refine summable_of_ne_finset_zero (s := Finset.range (h.totalDegree + 1)) fun j hj => ?_
  rw [sphericalHarmonicProjection_sphereRestrictLp (scalarHarmonic_scalarDirichletSolution hN p) hD
    (scalarSphereRestrict_scalarDirichletSolution hN p), hD j (by simp at hj; omega), map_zero, norm_zero]
  simp

/-- **The polynomial traces are dense in `W₂^{k−½}(S)`**: every `f` of the scale is approximated in its
norm by the trace of a harmonic polynomial (a finite sum of spherical harmonics). -/
theorem exists_sphereSobolevNormSq_sub_lt {k : ℕ} {f : Lp ℝ 2 (sphereMeasure N)}
    (hf : f ∈ sphereSobolev N k) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : 𝒫, scalarLaplacian p = 0 ∧ sphereSobolevNormSq k (f - sphereRestrictLp N p) < ε := by
  rw [mem_sphereSobolev] at hf
  set g := fun j => traceWeight k j * ‖sphericalHarmonicProjection N j f‖ ^ 2
  obtain ⟨J, hJ⟩ := ((tendsto_sum_nat_add g).eventually (gt_mem_nhds hε)).exists
  have hY : ∀ j, ∃ Y ∈ scalarHarmonicSubmodule N j,
      sphereRestrictLp N Y = sphericalHarmonicProjection N j f := fun j =>
    sphericalHarmonicProjection_mem j f
  choose Y hYm hYf using hY
  refine ⟨∑ j ∈ Finset.range J, Y j, ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => ((mem_scalarHarmonicSubmodule _).1 (hYm j)).2
  have hproj : ∀ m, sphericalHarmonicProjection N m (f - sphereRestrictLp N (∑ j ∈ Finset.range J, Y j)) =
      if m < J then 0 else sphericalHarmonicProjection N m f := fun m => by
    have e : ∀ j ∈ Finset.range J, sphericalHarmonicProjection N m (sphereRestrictLp N (Y j)) =
        if j = m then sphericalHarmonicProjection N m f else 0 := fun j _ => by
      split_ifs with hjm
      · subst hjm
        rw [hYf]
        exact Submodule.starProjection_eq_self_iff.2 (sphericalHarmonicProjection_mem j f)
      · exact starProjection_eq_zero_of_mem sphericalHarmonicLp_orthogonalFamily hjm
          (Submodule.mem_map_of_mem (hYm j))
    rw [map_sub, map_sum, map_sum, Finset.sum_congr rfl e, Finset.sum_ite_eq']
    split_ifs with h1 h2 h2 <;> simp_all
  have hzero : ∀ m < J, traceWeight k m *
      ‖sphericalHarmonicProjection N m (f - sphereRestrictLp N (∑ j ∈ Finset.range J, Y j))‖ ^ 2 = 0 :=
    fun m hm => by rw [hproj]; simp [hm]
  have hshift : ∀ i, traceWeight k (i + J) *
      ‖sphericalHarmonicProjection N (i + J) (f - sphereRestrictLp N (∑ j ∈ Finset.range J, Y j))‖ ^ 2 =
        g (i + J) := fun i => by rw [hproj]; simp [show ¬ (i + J < J) by omega, g]
  have hsum : Summable fun m => traceWeight k m *
      ‖sphericalHarmonicProjection N m (f - sphereRestrictLp N (∑ j ∈ Finset.range J, Y j))‖ ^ 2 := by
    refine hf.of_nonneg_of_le (fun m => mul_nonneg (traceWeight_pos _ _).le (sq_nonneg _)) fun m => ?_
    rw [hproj]
    split_ifs
    · simpa using mul_nonneg (traceWeight_pos k m).le (sq_nonneg _)
    · exact le_rfl
  rw [sphereSobolevNormSq, ← hsum.sum_add_tsum_nat_add J, Finset.sum_eq_zero fun m hm =>
    hzero m (Finset.mem_range.1 hm), zero_add]
  simp only [hshift]
  exact hJ

/-! ## The comparison theorems on the polynomial core -/

/-- **The trace `W₂ᵏ(B) → W₂^{k−½}(S)` is bounded on the polynomial core**, `k ≥ 1`, `N ≥ 2`:
`‖p|_S‖²_{W₂^{k−½}(S)} ≤ C ‖p‖²_{W₂ᵏ(B)}`. -/
theorem sphereSobolevNormSq_le_ballSobolevSq (hN : 2 ≤ N) (k : ℕ) (p : 𝒫) :
    sphereSobolevNormSq (k + 1) (sphereRestrictLp N p) ≤ trConst N k * ballSobolevSq (k + 1) p := by
  have hN0 : 0 < N := by omega
  set h := scalarDirichletSolution hN0 p
  have hD : ∀ j, h.totalDegree < j → homogeneousComponent j h = 0 := fun j hj =>
    homogeneousComponent_eq_zero j h hj
  rw [sphereSobolevNormSq_sphereRestrictLp (k + 1) (scalarHarmonic_scalarDirichletSolution hN0 p) hD
    (scalarSphereRestrict_scalarDirichletSolution hN0 p)]
  exact traceSum_le_ballSobolevSq hN k _ p h (scalarHarmonic_scalarDirichletSolution hN0 p) hD
    (scalarSphereRestrict_scalarDirichletSolution hN0 p)

/-- **The harmonic extension `W₂^{k−½}(S) → W₂ᵏ(B)` is bounded on the polynomial core**, every
`k ≥ 0`, and a right inverse of the trace (`scalarSphereRestrict_scalarDirichletSolution`):
`‖P[p|_S]‖²_{W₂ᵏ(B)} ≤ C ‖p|_S‖²_{W₂^{k−½}(S)}` for the harmonic polynomial `P[p|_S]` with the
trace of `p`. -/
theorem ballSobolevSq_scalarDirichletSolution_le (hN : 0 < N) (k : ℕ) (p : 𝒫) :
    ballSobolevSq k (scalarDirichletSolution hN p) ≤
      extConst N k * sphereSobolevNormSq k (sphereRestrictLp N p) := by
  set h := scalarDirichletSolution hN p
  have hD : ∀ j, h.totalDegree < j → homogeneousComponent j h = 0 := fun j hj =>
    homogeneousComponent_eq_zero j h hj
  rw [sphereSobolevNormSq_sphereRestrictLp k (scalarHarmonic_scalarDirichletSolution hN p) hD
    (scalarSphereRestrict_scalarDirichletSolution hN p)]
  exact ballSobolevSq_le_traceSum hN k _ h (scalarHarmonic_scalarDirichletSolution hN p) hD

end CliffordAnalysis
