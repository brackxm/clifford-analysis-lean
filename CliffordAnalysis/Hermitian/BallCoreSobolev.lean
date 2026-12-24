/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.BallDirichletCalculus
public import CliffordAnalysis.Hardy.BallCauchySobolev
public import CliffordAnalysis.Spherical.BallDirichletRegularity
public import CliffordAnalysis.Spherical.BallSobolevCompletion

/-!
# The operators of [ABBDeSMS14] on the polynomial core of the ball, in the Sobolev scales

The bounds of the operators of [ABBDeSMS14] on the polynomial core of
`Hermitian/BallDirichletCalculus.lean` (circulant matrix functions with polynomial entries on the
unit ball `B` of `ℝ^{2n}`, dimension `n + 1 + n + 1`), measured coordinatewise: `ballVSobolevSq k u`
is the sum of `S_k` (`ballSobolevSq`) over the real coordinates of both entries, real and imaginary
parts, in the Clifford basis; `ballVTraceSq k u` the sum of the `W₂^{k−½}(S)` norms of the traces of
the same coordinates.

* `ballVSobolevSq_ballD_le` — `𝒟` maps `W₂^{k+1}` into `W₂ᵏ` boundedly;
* `ballVTraceSq_le` — the trace is bounded `W₂^{k+1}(B) → W₂^{k+½}(S)`;
* `ballVSobolevSq_ballC_le` — **the matrix Cauchy integral is bounded `W₂^{k−½}(S) → W₂ᵏ(B)`**:
  `C_{∂B}[g] = ½c(C g + C| g, C| g − C g)` for `g = (g, 0)` (`hermCauchyB_eq`), `C (0, g)` the
  swap of `C (g, 0)`, the parts of `C g` and `C| g` Euclidean Cauchy integrals of (rotated) parts
  of `g`, bounded by `exists_hypersurfaceCauchy_unitBallDomain_sobolev`;
* `ballVSobolevSq_ballT_le` — **the matrix Teodorescu transform gains one derivative up to the
  boundary**, `S_{k+1}(T u) ≤ K S_k u`: `T u = c v − C(tr v)` with `v = 4𝒟 G(σu)`, `G` the polynomial
  Dirichlet solution operator lifted coefficientwise (`ballG`, `Δ G = 1`), by Borel–Pompeiu and
  `4𝒟² = σΔ`; the regularity of the Dirichlet problem (`ballSobolevSq_ballDirichletPoly_le`), the
  trace bound and the Cauchy bound conclude.

The constants are not tracked. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis MvPolynomial

open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "ℜ" => cliffordPolynomialRealize (n + 1 + n + 1)
local notation "𝔹" => unitBallDomain (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))
local notation "ℙ" => CliffordPolynomial (n + 1 + n + 1)
local notation "𝒫" => MvPolynomial (Fin (n + 1 + n + 1)) ℝ
local notation "κ" => cliffordPolynomialCoordinate (n + 1 + n + 1)
local notation "𝔟" => euclideanCliffordBasis (n + 1 + n + 1)
local notation "Ix" => Finset (Fin (n + 1 + n + 1))

/-! ## Quadratic bounds -/

/-- A nonnegative functional on polynomials with `F(p + q) ≤ 2F p + 2F q` and `F(c p) = c² F p`. -/
private structure QuadBound (F : 𝒫 → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ F p
  add_le : ∀ p q, F (p + q) ≤ 2 * F p + 2 * F q
  smul : ∀ (c : ℝ) p, F (c • p) = c ^ 2 * F p

private theorem QuadBound.zero {F : 𝒫 → ℝ} (hF : QuadBound F) : F 0 = 0 := by
  have h := hF.smul 0 0
  rwa [zero_smul, zero_pow two_ne_zero, zero_mul] at h

private theorem QuadBound.sum_le {F : 𝒫 → ℝ} (hF : QuadBound F) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (p : ι → 𝒫) :
    F (∑ i ∈ s, c i • p i) ≤ 2 ^ s.card * ∑ i ∈ s, c i ^ 2 * F (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hF.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 := hF.add_le (c a • p a) (∑ i ∈ s, c i • p i)
    rw [hF.smul] at h1
    have h2 : 0 ≤ c a ^ 2 * F (p a) := mul_nonneg (sq_nonneg _) (hF.nonneg _)
    have h3 : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
    nlinarith

private theorem QuadBound.add_le' {F : 𝒫 → ℝ} (hF : QuadBound F) (p q : 𝒫) :
    F (p - q) ≤ 2 * F p + 2 * F q := by
  have h := hF.add_le p ((-1 : ℝ) • q)
  rwa [hF.smul, neg_one_sq, one_mul, neg_one_smul, ← sub_eq_add_neg] at h

/-- `S_k` is a quadratic bound. -/
private theorem quadBound_ballSobolevSq (k : ℕ) : QuadBound (ballSobolevSq (N := n + 1 + n + 1) k) :=
  ⟨ballSobolevSq_nonneg k, ballSobolevSq_add_le k, ballSobolevSq_smul k⟩

/-- The `W₂^{k−½}(S)` norm of the trace is a quadratic bound. -/
private theorem quadBound_sphere (k : ℕ) :
    QuadBound (fun p : 𝒫 => sphereSobolevNormSq k (sphereRestrictLp (n + 1 + n + 1) p)) := by
  have hN : 0 < n + 1 + n + 1 := by omega
  refine ⟨fun p => sphereSobolevNormSq_nonneg k _, fun p q => ?_, fun c p => ?_⟩
  · have ha := mem_sphereSobolev.1 (sphereRestrictLp_mem_sphereSobolev hN k p)
    have hb := mem_sphereSobolev.1 (sphereRestrictLp_mem_sphereSobolev hN k q)
    have hab := mem_sphereSobolev.1 (sphereRestrictLp_mem_sphereSobolev hN k (p + q))
    rw [sphereSobolevNormSq, sphereSobolevNormSq, sphereSobolevNormSq, ← ha.tsum_mul_left,
      ← hb.tsum_mul_left, ← (ha.mul_left 2).tsum_add (hb.mul_left 2)]
    refine hab.tsum_le_tsum (fun j => ?_) ((ha.mul_left 2).add (hb.mul_left 2))
    rw [map_add, map_add]
    have hw := (traceWeight_pos k j).le
    set a := sphericalHarmonicProjection (n + 1 + n + 1) j (sphereRestrictLp (n + 1 + n + 1) p)
    set b := sphericalHarmonicProjection (n + 1 + n + 1) j (sphereRestrictLp (n + 1 + n + 1) q)
    have h : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have := norm_add_le a b
      nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]
    nlinarith [mul_le_mul_of_nonneg_left h hw]
  · simp only [sphereSobolevNormSq, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by ring

/-! ## Coordinates of Clifford polynomials under coefficient maps -/

theorem coord_rTensor (φ : ℛ →ₗ[ℝ] ℛ) (P : ℙ) (A : Ix) :
    κ (LinearMap.rTensor _ φ P) A = ∑ B, 𝔈 (φ (𝔟 B)) A • κ P B := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    rw [LinearMap.rTensor_tmul, show (φ a ⊗ₜ[ℝ] p : ℙ) = CliffordPolynomial.tmul (φ a) p from rfl,
      show (a ⊗ₜ[ℝ] p : ℙ) = CliffordPolynomial.tmul a p from rfl]
    simp only [CliffordPolynomial.tmul, cliffordPolynomialCoordinate_tmul, smul_smul, ← Finset.sum_smul]
    congr 1
    conv_lhs => rw [← (𝔟).sum_repr a]
    rw [map_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun B _ => by
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ, ← Finset.sum_add_distrib, smul_add]

/-- The constant of a coefficient map. -/
def ballCoefConst (φ : ℛ →ₗ[ℝ] ℛ) : ℝ :=
  2 ^ (Finset.univ : Finset Ix).card * ∑ A : Ix, ∑ B : Ix, 𝔈 (φ (𝔟 B)) A ^ 2

private theorem ballCoefConst_nonneg (φ : ℛ →ₗ[ℝ] ℛ) : 0 ≤ ballCoefConst φ := by
  unfold ballCoefConst; positivity

private theorem QuadBound.sum_rTensor_le {F : 𝒫 → ℝ} (hF : QuadBound F) (φ : ℛ →ₗ[ℝ] ℛ) (P : ℙ) :
    ∑ A, F (κ (LinearMap.rTensor _ φ P) A) ≤ ballCoefConst φ * ∑ B, F (κ P B) := by
  have hS : 0 ≤ ∑ B, F (κ P B) := Finset.sum_nonneg fun B _ => hF.nonneg _
  calc ∑ A, F (κ (LinearMap.rTensor _ φ P) A)
      ≤ ∑ A : Ix, 2 ^ (Finset.univ : Finset Ix).card * ∑ B, 𝔈 (φ (𝔟 B)) A ^ 2 * F (κ P B) :=
        Finset.sum_le_sum fun A _ => by rw [coord_rTensor]; exact hF.sum_le _ _ _
    _ ≤ ∑ A : Ix, 2 ^ (Finset.univ : Finset Ix).card *
          ((∑ B, 𝔈 (φ (𝔟 B)) A ^ 2) * ∑ B, F (κ P B)) := by
        gcongr with A
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun B => F (κ P B)) (fun B _ => hF.nonneg _) (Finset.mem_univ B))
          (sq_nonneg _)
    _ = ballCoefConst φ * ∑ B, F (κ P B) := by
        rw [ballCoefConst]; simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm

/-! ## The seminorms of Clifford polynomials -/

/-- `∑_A S_k(P_A)`. -/
private def cliffSobolevSq (k : ℕ) (P : ℙ) : ℝ := ∑ A, ballSobolevSq k (κ P A)

private theorem sum_quad_add_le {F : 𝒫 → ℝ} (hF : QuadBound F) (P Q : ℙ) :
    ∑ A, F (κ (P + Q) A) ≤ 2 * ∑ A, F (κ P A) + 2 * ∑ A, F (κ Q A) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun A _ => by rw [map_add, Pi.add_apply]; exact hF.add_le _ _

private theorem sum_quad_smul {F : 𝒫 → ℝ} (hF : QuadBound F) (c : ℝ) (P : ℙ) :
    ∑ A, F (κ (c • P) A) = c ^ 2 * ∑ A, F (κ P A) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => by rw [map_smul, Pi.smul_apply, hF.smul]

private theorem sum_quad_nonneg {F : 𝒫 → ℝ} (hF : QuadBound F) (P : ℙ) : 0 ≤ ∑ A, F (κ P A) :=
  Finset.sum_nonneg fun _ _ => hF.nonneg _

/-- `a • P` acts on the coefficients by the left multiplication. -/
theorem smul_eq_rTensor (a : ℛ) (P : ℙ) : a • P = LinearMap.rTensor _ (LinearMap.mulLeft ℝ a) P := by
  induction P using TensorProduct.inductionOn with
  | tmul b p => rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul]; rfl
  | add P Q hP hQ => rw [smul_add, map_add, hP, hQ]

/-- The constant of the Dirac operator. -/
def ballDiracConst (n : ℕ) : ℝ :=
  2 ^ (n + 1 + n + 1) * ∑ l : Fin (n + 1 + n + 1),
    ballCoefConst (LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1))
      (standardBasisVector l)))

/-- **`∂_X` maps `W₂^{k+1}` into `W₂ᵏ`** on the core. -/
private theorem cliffSobolevSq_dirac_le (k : ℕ) (P : ℙ) :
    cliffSobolevSq k (polynomialDirac P) ≤ ballDiracConst n * cliffSobolevSq (k + 1) P := by
  have hF := quadBound_ballSobolevSq (n := n) k
  set e := fun l : Fin (n + 1 + n + 1) =>
    CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) (standardBasisVector l)
  have hD : ∀ A, κ (polynomialDirac P) A =
      ∑ l, (1 : ℝ) • κ (LinearMap.rTensor _ (LinearMap.mulLeft ℝ (e l))
        (polynomialPartialDerivative l P)) A := fun A => by
    rw [polynomialDirac_eq_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [one_smul, smul_eq_rTensor]
  have hl : ∀ l, ∑ A, ballSobolevSq k (κ (LinearMap.rTensor _ (LinearMap.mulLeft ℝ (e l))
      (polynomialPartialDerivative l P)) A) ≤
        ballCoefConst (LinearMap.mulLeft ℝ (e l)) * ∑ B, ballSobolevSq k (pderiv l (κ P B)) := fun l => by
    have := hF.sum_rTensor_le (LinearMap.mulLeft ℝ (e l)) (polynomialPartialDerivative l P)
    simpa only [cliffordPolynomialCoordinate_polynomialPartialDerivative] using this
  have hX : ∀ l, ∑ B, ballSobolevSq k (pderiv l (κ P B)) ≤ cliffSobolevSq (k + 1) P := fun l =>
    Finset.sum_le_sum fun B _ => ballSobolevSq_pderiv_le k _ l
  have hC : ∀ l, 0 ≤ ballCoefConst (LinearMap.mulLeft ℝ (e l)) := fun l => ballCoefConst_nonneg _
  have hP : 0 ≤ cliffSobolevSq (k + 1) P := sum_quad_nonneg (quadBound_ballSobolevSq _) P
  calc cliffSobolevSq k (polynomialDirac P)
      ≤ ∑ A, 2 ^ (Finset.univ : Finset (Fin (n + 1 + n + 1))).card * ∑ l, (1 : ℝ) ^ 2 *
          ballSobolevSq k (κ (LinearMap.rTensor _ (LinearMap.mulLeft ℝ (e l))
            (polynomialPartialDerivative l P)) A) :=
        Finset.sum_le_sum fun A _ => by rw [hD]; exact hF.sum_le _ _ _
    _ = 2 ^ (n + 1 + n + 1) * ∑ l, ∑ A, ballSobolevSq k (κ (LinearMap.rTensor _
          (LinearMap.mulLeft ℝ (e l)) (polynomialPartialDerivative l P)) A) := by
        simp only [one_pow, one_mul, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ 2 ^ (n + 1 + n + 1) * ∑ l, ballCoefConst (LinearMap.mulLeft ℝ (e l)) * cliffSobolevSq (k + 1) P := by
        gcongr with l
        exact (hl l).trans (mul_le_mul_of_nonneg_left (hX l) (hC l))
    _ = ballDiracConst n * cliffSobolevSq (k + 1) P := by
        rw [ballDiracConst, ← Finset.sum_mul, mul_assoc]

/-! ## The seminorms of the polynomial core -/

/-- A quadratic functional summed over the real coordinates of a real polynomial function. -/
private def rq (F : 𝒫 → ℝ) (f : realPolyFun n) : ℝ := ∑ A, F (κ (polyEquiv.symm f) A)

/-- A quadratic functional summed over the real coordinates of both parts. -/
def polyQuad (F : 𝒫 → ℝ) (u : BallPoly n) : ℝ :=
  ∑ A, F (κ (polyEquiv.symm (reP u)) A) + ∑ A, F (κ (polyEquiv.symm (imP u)) A)

/-- A quadratic functional summed over the real coordinates of both entries. -/
def ballVQuad (F : 𝒫 → ℝ) (u : BallV n) : ℝ := polyQuad F u.1 + polyQuad F u.2

/-- **The square of the `W₂ᵏ(B)` norm on the core**: `∑ S_k` over the real coordinates of both
entries. -/
def ballVSobolevSq (k : ℕ) (u : BallV n) : ℝ := ballVQuad (ballSobolevSq k) u

/-- **The square of the `W₂^{k−½}(S)` norm of the trace on the core**, over the same coordinates. -/
def ballVTraceSq (k : ℕ) (u : BallV n) : ℝ :=
  ballVQuad (fun p => sphereSobolevNormSq k (sphereRestrictLp (n + 1 + n + 1) p)) u

private theorem polyQuad_eq (F : 𝒫 → ℝ) (u : BallPoly n) :
    polyQuad F u = rq F (reP u) + rq F (imP u) := rfl

section Quad

private theorem rq_nonneg {F : 𝒫 → ℝ} (hF : QuadBound F) (f : realPolyFun n) : 0 ≤ rq F f :=
  sum_quad_nonneg hF _

private theorem rq_add_le {F : 𝒫 → ℝ} (hF : QuadBound F) (f g : realPolyFun n) :
    rq F (f + g) ≤ 2 * rq F f + 2 * rq F g := by
  rw [rq, rq, rq, map_add]; exact sum_quad_add_le hF _ _

private theorem rq_smul {F : 𝒫 → ℝ} (hF : QuadBound F) (c : ℝ) (f : realPolyFun n) :
    rq F (c • f) = c ^ 2 * rq F f := by
  rw [rq, rq, map_smul]; exact sum_quad_smul hF _ _

private theorem rq_sub_le {F : 𝒫 → ℝ} (hF : QuadBound F) (f g : realPolyFun n) :
    rq F (f - g) ≤ 2 * rq F f + 2 * rq F g := by
  have h := rq_add_le hF f ((-1 : ℝ) • g)
  rwa [rq_smul hF, neg_one_sq, one_mul, neg_one_smul ℝ g, ← sub_eq_add_neg] at h

private theorem polyQuad_nonneg {F : 𝒫 → ℝ} (hF : QuadBound F) (u : BallPoly n) : 0 ≤ polyQuad F u :=
  add_nonneg (rq_nonneg hF _) (rq_nonneg hF _)

private theorem ballVQuad_nonneg {F : 𝒫 → ℝ} (hF : QuadBound F) (u : BallV n) : 0 ≤ ballVQuad F u :=
  add_nonneg (polyQuad_nonneg hF _) (polyQuad_nonneg hF _)

private theorem polyQuad_add_le {F : 𝒫 → ℝ} (hF : QuadBound F) (u v : BallPoly n) :
    polyQuad F (u + v) ≤ 2 * polyQuad F u + 2 * polyQuad F v := by
  simp only [polyQuad_eq, reP_add, imP_add]
  linarith [rq_add_le hF (reP u) (reP v), rq_add_le hF (imP u) (imP v)]

private theorem polyQuad_smul_le {F : 𝒫 → ℝ} (hF : QuadBound F) (c : ℂ) (u : BallPoly n) :
    polyQuad F (c • u) ≤ 2 * Complex.normSq c * polyQuad F u := by
  simp only [polyQuad_eq, reP_smul, imP_smul, Complex.normSq_apply]
  have h1 := rq_sub_le hF (c.re • reP u) (c.im • imP u)
  have h2 := rq_add_le hF (c.re • imP u) (c.im • reP u)
  rw [rq_smul hF, rq_smul hF] at h1 h2
  have := rq_nonneg hF (reP u)
  have := rq_nonneg hF (imP u)
  nlinarith

private theorem ballVQuad_add_le {F : 𝒫 → ℝ} (hF : QuadBound F) (u v : BallV n) :
    ballVQuad F (u + v) ≤ 2 * ballVQuad F u + 2 * ballVQuad F v := by
  simp only [ballVQuad, Prod.fst_add, Prod.snd_add]
  linarith [polyQuad_add_le hF u.1 v.1, polyQuad_add_le hF u.2 v.2]

private theorem ballVQuad_smul_le {F : 𝒫 → ℝ} (hF : QuadBound F) (c : ℂ) (u : BallV n) :
    ballVQuad F (c • u) ≤ 2 * Complex.normSq c * ballVQuad F u := by
  simp only [ballVQuad, Prod.smul_fst, Prod.smul_snd]
  linarith [polyQuad_smul_le hF c u.1, polyQuad_smul_le hF c u.2]

private theorem ballVQuad_sub_le {F : 𝒫 → ℝ} (hF : QuadBound F) (u v : BallV n) :
    ballVQuad F (u - v) ≤ 2 * ballVQuad F u + 4 * ballVQuad F v := by
  have h := ballVQuad_add_le hF u ((-1 : ℂ) • v)
  have h' := ballVQuad_smul_le hF (-1) v
  rw [neg_one_smul ℂ v, ← sub_eq_add_neg] at h
  rw [neg_one_smul ℂ v, Complex.normSq_neg, Complex.normSq_one] at h'
  linarith

private theorem ballVQuad_swap {F : 𝒫 → ℝ} (u : BallV n) : ballVQuad F (ballSwap u) = ballVQuad F u :=
  add_comm _ _

theorem reP_complexOp (L : realPolyFun n →ₗ[ℝ] realPolyFun n) (u : BallPoly n) :
    reP (complexOp L u) = L (reP u) :=
  Subtype.ext (funext fun x => by simp [reP, reF, complexOp])

theorem imP_complexOp (L : realPolyFun n →ₗ[ℝ] realPolyFun n) (u : BallPoly n) :
    imP (complexOp L u) = L (imP u) :=
  Subtype.ext (funext fun x => by simp [imP, imF, complexOp])

private theorem polyQuad_complexOp {F : 𝒫 → ℝ} (L : realPolyFun n →ₗ[ℝ] realPolyFun n) (u : BallPoly n) :
    polyQuad F (complexOp L u) = rq F (L (reP u)) + rq F (L (imP u)) := by
  rw [polyQuad_eq, reP_complexOp, imP_complexOp]

private theorem rq_liftOp {F : 𝒫 → ℝ} (L : ℙ →ₗ[ℝ] ℙ) (f : realPolyFun n) :
    rq F (liftOp L f) = ∑ A, F (κ (L (polyEquiv.symm f)) A) := by
  simp [rq, liftOp]

end Quad

/-! ## The Dirac operators -/

private theorem ballDiracConst_nonneg : 0 ≤ ballDiracConst n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ballCoefConst_nonneg _)

/-- The constant of the rotated Dirac operator `∂_{X|}`. -/
def ballRotDiracConst (n : ℕ) : ℝ :=
  ballCoefConst (spinAd (sJSpin n)) * (ballDiracConst n * ballCoefConst (spinAd (star (sJSpin n))))

private theorem rq_diracR_le (k : ℕ) (f : realPolyFun n) :
    rq (ballSobolevSq k) (diracR f) ≤ ballDiracConst n * rq (ballSobolevSq (k + 1)) f := by
  rw [diracR, rq_liftOp, polynomialDiracLinearMap_apply]
  exact cliffSobolevSq_dirac_le k _


private theorem rq_diracJR_le (k : ℕ) (f : realPolyFun n) :
    rq (ballSobolevSq k) (diracJR f) ≤ ballRotDiracConst n * rq (ballSobolevSq (k + 1)) f := by
  rw [diracJR, rq_liftOp]
  have hF := quadBound_ballSobolevSq (n := n)
  simp only [rotDiracP, LinearMap.comp_apply, polynomialDiracLinearMap_apply]
  have h1 := (hF k).sum_rTensor_le (spinAd (sJSpin n))
    (polynomialDirac (rotP (star (sJSpin n)) (polyEquiv.symm f)))
  have h2 := cliffSobolevSq_dirac_le k (rotP (star (sJSpin n)) (polyEquiv.symm f))
  have h3 := (hF (k + 1)).sum_rTensor_le (spinAd (star (sJSpin n))) (polyEquiv.symm f)
  have c2 := ballDiracConst_nonneg (n := n)
  unfold cliffSobolevSq at h2
  calc ∑ A, ballSobolevSq k (κ (rotP (sJSpin n) (polynomialDirac (rotP (star (sJSpin n))
        (polyEquiv.symm f)))) A)
      ≤ ballCoefConst (spinAd (sJSpin n)) * ∑ B, ballSobolevSq k (κ (polynomialDirac
          (rotP (star (sJSpin n)) (polyEquiv.symm f))) B) := h1
    _ ≤ ballCoefConst (spinAd (sJSpin n)) * (ballDiracConst n * (ballCoefConst (spinAd (star (sJSpin n))) *
          ∑ B, ballSobolevSq (k + 1) (κ (polyEquiv.symm f) B))) := by
        gcongr
        · exact ballCoefConst_nonneg _
        · exact h2.trans (mul_le_mul_of_nonneg_left h3 c2)
    _ = ballRotDiracConst n * rq (ballSobolevSq (k + 1)) f := by
        rw [ballRotDiracConst, rq]; ring

/-- The constant of `∂_Z`, `∂_{Z†}` and of `𝒟`. -/
def ballDConst (n : ℕ) : ℝ := ballDiracConst n + ballRotDiracConst n

private theorem polyQuad_dz_le (k : ℕ) (u : BallPoly n) :
    polyQuad (ballSobolevSq k) (ballDZ u) ≤ ballDConst n * polyQuad (ballSobolevSq (k + 1)) u ∧
      polyQuad (ballSobolevSq k) (ballDZd u) ≤ ballDConst n * polyQuad (ballSobolevSq (k + 1)) u := by
  have hF := quadBound_ballSobolevSq (n := n) k
  have hA : polyQuad (ballSobolevSq k) (ballCDirac u) ≤
      ballDiracConst n * polyQuad (ballSobolevSq (k + 1)) u := by
    rw [ballCDirac, polyQuad_complexOp, polyQuad_eq, mul_add]
    exact add_le_add (rq_diracR_le k _) (rq_diracR_le k _)
  have hB : polyQuad (ballSobolevSq k) (ballCDiracJ u) ≤
      ballRotDiracConst n * polyQuad (ballSobolevSq (k + 1)) u := by
    rw [ballCDiracJ, polyQuad_complexOp, polyQuad_eq, mul_add]
    exact add_le_add (rq_diracJR_le k _) (rq_diracJR_le k _)
  have e1 : ballDZ u = (-(1 / 4) : ℂ) • ballCDirac u + (Complex.I / 4) • ballCDiracJ u := by
    simp only [ballDZ, LinearMap.smul_apply, LinearMap.sub_apply]; module
  have e2 : ballDZd u = (1 / 4 : ℂ) • ballCDirac u + (Complex.I / 4) • ballCDiracJ u := by
    simp only [ballDZd, LinearMap.smul_apply, LinearMap.add_apply]; module
  have s1 := polyQuad_smul_le hF (-(1 / 4) : ℂ) (ballCDirac u)
  have s2 := polyQuad_smul_le hF (Complex.I / 4) (ballCDiracJ u)
  have s3 := polyQuad_smul_le hF (1 / 4 : ℂ) (ballCDirac u)
  have n1 : Complex.normSq (-(1 / 4) : ℂ) = 1 / 16 := by
    rw [Complex.normSq_neg, Complex.normSq_div, Complex.normSq_one]; norm_num [Complex.normSq_apply]
  have n2 : Complex.normSq (Complex.I / 4) = 1 / 16 := by
    rw [Complex.normSq_div, Complex.normSq_I]; norm_num [Complex.normSq_apply]
  have n3 : Complex.normSq (1 / 4 : ℂ) = 1 / 16 := by
    rw [Complex.normSq_div, Complex.normSq_one]; norm_num [Complex.normSq_apply]
  rw [n1] at s1; rw [n2] at s2; rw [n3] at s3
  have a1 := polyQuad_add_le hF ((-(1 / 4) : ℂ) • ballCDirac u) ((Complex.I / 4) • ballCDiracJ u)
  have a2 := polyQuad_add_le hF ((1 / 4 : ℂ) • ballCDirac u) ((Complex.I / 4) • ballCDiracJ u)
  have p0 := polyQuad_nonneg (quadBound_ballSobolevSq (k + 1)) u
  have q1 := polyQuad_nonneg hF (ballCDirac u)
  have q2 := polyQuad_nonneg hF (ballCDiracJ u)
  have c1 := ballDiracConst_nonneg (n := n)
  rw [← e1] at a1; rw [← e2] at a2
  constructor <;> · rw [ballDConst]; nlinarith

/-- **`𝒟` maps `W₂^{k+1}` into `W₂ᵏ` boundedly** on the core. -/
theorem ballVSobolevSq_ballD_le (k : ℕ) (u : BallV n) :
    ballVSobolevSq k (ballD u) ≤ 4 * ballDConst n * ballVSobolevSq (k + 1) u := by
  have hF := quadBound_ballSobolevSq (n := n) k
  obtain ⟨h1, h2⟩ := polyQuad_dz_le k u.1
  obtain ⟨h3, h4⟩ := polyQuad_dz_le k u.2
  have a1 := polyQuad_add_le hF (ballDZ u.1) (ballDZd u.2)
  have a2 := polyQuad_add_le hF (ballDZd u.1) (ballDZ u.2)
  change polyQuad (ballSobolevSq k) (ballDZ u.1 + ballDZd u.2) +
    polyQuad (ballSobolevSq k) (ballDZd u.1 + ballDZ u.2) ≤
      4 * ballDConst n * (polyQuad (ballSobolevSq (k + 1)) u.1 + polyQuad (ballSobolevSq (k + 1)) u.2)
  linarith

/-! ## The trace -/

/-- **The trace is bounded `W₂^{k+1}(B) → W₂^{k+½}(S)`** on the core. -/
theorem ballVTraceSq_le (k : ℕ) (u : BallV n) :
    ballVTraceSq (k + 1) u ≤ trConst (n + 1 + n + 1) k * ballVSobolevSq (k + 1) u := by
  have key : ∀ f : realPolyFun n, rq (fun p => sphereSobolevNormSq (k + 1)
      (sphereRestrictLp (n + 1 + n + 1) p)) f ≤
        trConst (n + 1 + n + 1) k * rq (ballSobolevSq (k + 1)) f := fun f => by
    rw [rq, rq, Finset.mul_sum]
    exact Finset.sum_le_sum fun A _ => sphereSobolevNormSq_le_ballSobolevSq (by omega) k _
  simp only [ballVTraceSq, ballVSobolevSq, ballVQuad, polyQuad_eq]
  linarith [key (reP u.1), key (imP u.1), key (reP u.2), key (imP u.2)]

private theorem ballDConst_nonneg : 0 ≤ ballDConst n :=
  add_nonneg ballDiracConst_nonneg (mul_nonneg (ballCoefConst_nonneg _)
    (mul_nonneg ballDiracConst_nonneg (ballCoefConst_nonneg _)))

/-! ## The Cauchy integral -/

private theorem coe_eq_realize (f : realPolyFun n) : (f : 𝔼 → ℛ) = ℜ (polyEquiv.symm f) := by
  conv_lhs => rw [← polyEquiv.apply_symm_apply f]
  rfl

private theorem cauchyConst_nonneg (k : ℕ) : 0 ≤ ballCauchyConst (n + 1 + n + 1) k :=
  mul_nonneg (extConst_nonneg k) (by positivity)

/-- The Euclidean Cauchy integral of the trace of a real polynomial function, with its bound. -/
private theorem exists_cauchy_real (k : ℕ) (f : realPolyFun n) :
    ∃ q : realPolyFun n, (∀ Y ∈ domainInner 𝔹,
      hypersurfaceCauchy 𝔹 (fun ζ => (f : 𝔼 → ℛ) (𝔢 ζ)) Y = (q : 𝔼 → ℛ) Y) ∧
      rq (ballSobolevSq k) q ≤ ballCauchyConst (n + 1 + n + 1) k *
        rq (fun p => sphereSobolevNormSq k (sphereRestrictLp (n + 1 + n + 1) p)) f := by
  obtain ⟨Q, -, hQ, hb⟩ := exists_hypersurfaceCauchy_unitBallDomain_sobolev (n := n + 1 + n)
    (by omega) k (polyEquiv.symm f)
  refine ⟨polyEquiv Q, fun Y hY => ?_, ?_⟩
  · rw [coe_eq_realize f, hQ Y hY]; rfl
  · simpa [rq] using hb

/-- The constant of the rotated Cauchy integral. -/
def ballRotCauchyConst (n k : ℕ) : ℝ :=
  ballCoefConst (spinAd (sJSpin n)) * (ballCauchyConst (n + 1 + n + 1) k *
    ballCoefConst (spinAd (star (sJSpin n))))

private theorem ballRotCauchyConst_nonneg (k : ℕ) : 0 ≤ ballRotCauchyConst n k :=
  mul_nonneg (ballCoefConst_nonneg _) (mul_nonneg (cauchyConst_nonneg k) (ballCoefConst_nonneg _))

/-- The rotated Cauchy integral `s_J C[s̄_J f s_J] s̄_J` of a polynomial trace, with its bound. -/
private theorem exists_cauchy_rot (k : ℕ) (f : realPolyFun n) :
    ∃ q : realPolyFun n, (∀ Y ∈ domainInner 𝔹, spinAd (sJSpin n) (hypersurfaceCauchy 𝔹
      (fun ζ => spinAd (star (sJSpin n)) ((f : 𝔼 → ℛ) (𝔢 ζ))) Y) = (q : 𝔼 → ℛ) Y) ∧
      rq (ballSobolevSq k) q ≤ ballRotCauchyConst n k *
        rq (fun p => sphereSobolevNormSq k (sphereRestrictLp (n + 1 + n + 1) p)) f := by
  obtain ⟨q', hq', hb⟩ := exists_cauchy_real k (liftOp (rotP (star (sJSpin n))) f)
  refine ⟨liftOp (rotP (sJSpin n)) q', fun Y hY => ?_, ?_⟩
  · have e : (fun ζ => spinAd (star (sJSpin n)) ((f : 𝔼 → ℛ) (𝔢 ζ))) =
        fun ζ => ((liftOp (rotP (star (sJSpin n))) f : realPolyFun n) : 𝔼 → ℛ) (𝔢 ζ) := by
      funext ζ
      rw [show ((liftOp (rotP (star (sJSpin n))) f : realPolyFun n) : 𝔼 → ℛ) =
        ℜ (rotP (star (sJSpin n)) (polyEquiv.symm f)) from rfl, realize_rotP, coe_eq_realize f]
    rw [e, hq' Y hY, show ((liftOp (rotP (sJSpin n)) q' : realPolyFun n) : 𝔼 → ℛ) =
      ℜ (rotP (sJSpin n) (polyEquiv.symm q')) from rfl, realize_rotP, ← coe_eq_realize]
  · have h1 := (quadBound_ballSobolevSq (n := n) k).sum_rTensor_le (spinAd (sJSpin n))
      (polyEquiv.symm q')
    have h2 := (quadBound_sphere (n := n) k).sum_rTensor_le (spinAd (star (sJSpin n)))
      (polyEquiv.symm f)
    rw [rq_liftOp]
    rw [rq_liftOp] at hb
    calc ∑ A, ballSobolevSq k (κ (rotP (sJSpin n) (polyEquiv.symm q')) A)
        ≤ ballCoefConst (spinAd (sJSpin n)) * rq (ballSobolevSq k) q' := h1
      _ ≤ ballCoefConst (spinAd (sJSpin n)) * (ballCauchyConst (n + 1 + n + 1) k *
            (ballCoefConst (spinAd (star (sJSpin n))) *
              rq (fun p => sphereSobolevNormSq k (sphereRestrictLp (n + 1 + n + 1) p)) f)) := by
          gcongr
          · exact ballCoefConst_nonneg _
          · exact hb.trans (mul_le_mul_of_nonneg_left h2 (cauchyConst_nonneg k))
      _ = _ := by rw [ballRotCauchyConst]; ring

/-- `C_{∂B}` on `ℂ_{2n}`-valued polynomial traces, with its bound. -/
private theorem exists_cCauchyB_bound (k : ℕ) (g : BallPoly n) :
    ∃ w : BallPoly n, (∀ Y ∈ domainInner 𝔹, cCauchyB 𝔹 g Y = (w : 𝔼 → 𝔸) Y) ∧
      polyQuad (ballSobolevSq k) w ≤ ballCauchyConst (n + 1 + n + 1) k *
        polyQuad (fun p => sphereSobolevNormSq k (sphereRestrictLp (n + 1 + n + 1) p)) g := by
  obtain ⟨q₁, h₁, b₁⟩ := exists_cauchy_real k (reP g)
  obtain ⟨q₂, h₂, b₂⟩ := exists_cauchy_real k (imP g)
  refine ⟨⟨fun x => cplx ((q₁ : 𝔼 → ℛ) x) ((q₂ : 𝔼 → ℛ) x), cplx_mem_hermPolyFun q₁.2 q₂.2⟩,
    fun Y hY => ?_, ?_⟩
  · rw [← cplx_re_im (cCauchyB 𝔹 g Y)]
    exact congrArg₂ cplx (((reF_cCauchyB 𝔹 g Y).1).trans (h₁ Y hY))
      (((reF_cCauchyB 𝔹 g Y).2).trans (h₂ Y hY))
  · have hre : reP (⟨fun x => cplx ((q₁ : 𝔼 → ℛ) x) ((q₂ : 𝔼 → ℛ) x),
        cplx_mem_hermPolyFun q₁.2 q₂.2⟩ : BallPoly n) = q₁ :=
      Subtype.ext (funext fun x => by simp [reP, reF])
    have him : imP (⟨fun x => cplx ((q₁ : 𝔼 → ℛ) x) ((q₂ : 𝔼 → ℛ) x),
        cplx_mem_hermPolyFun q₁.2 q₂.2⟩ : BallPoly n) = q₂ :=
      Subtype.ext (funext fun x => by simp [imP, imF])
    rw [polyQuad_eq, polyQuad_eq, hre, him, mul_add]
    exact add_le_add b₁ b₂

/-- `C|_{∂B}` on `ℂ_{2n}`-valued polynomial traces, with its bound. -/
private theorem exists_cCauchyBJ_bound (k : ℕ) (g : BallPoly n) :
    ∃ w : BallPoly n, (∀ Y ∈ domainInner 𝔹, cCauchyBJ 𝔹 g Y = (w : 𝔼 → 𝔸) Y) ∧
      polyQuad (ballSobolevSq k) w ≤ ballRotCauchyConst n k *
        polyQuad (fun p => sphereSobolevNormSq k (sphereRestrictLp (n + 1 + n + 1) p)) g := by
  obtain ⟨q₁, h₁, b₁⟩ := exists_cauchy_rot k (reP g)
  obtain ⟨q₂, h₂, b₂⟩ := exists_cauchy_rot k (imP g)
  refine ⟨⟨fun x => cplx ((q₁ : 𝔼 → ℛ) x) ((q₂ : 𝔼 → ℛ) x), cplx_mem_hermPolyFun q₁.2 q₂.2⟩,
    fun Y hY => ?_, ?_⟩
  · rw [← cplx_re_im (cCauchyBJ 𝔹 g Y)]
    exact congrArg₂ cplx (((reF_cCauchyBJ 𝔹 g Y).1).trans (h₁ Y hY))
      (((reF_cCauchyBJ 𝔹 g Y).2).trans (h₂ Y hY))
  · have hre : reP (⟨fun x => cplx ((q₁ : 𝔼 → ℛ) x) ((q₂ : 𝔼 → ℛ) x),
        cplx_mem_hermPolyFun q₁.2 q₂.2⟩ : BallPoly n) = q₁ :=
      Subtype.ext (funext fun x => by simp [reP, reF])
    have him : imP (⟨fun x => cplx ((q₁ : 𝔼 → ℛ) x) ((q₂ : 𝔼 → ℛ) x),
        cplx_mem_hermPolyFun q₁.2 q₂.2⟩ : BallPoly n) = q₂ :=
      Subtype.ext (funext fun x => by simp [imP, imF])
    rw [polyQuad_eq, polyQuad_eq, hre, him, mul_add]
    exact add_le_add b₁ b₂

/-- The constant of the matrix Cauchy integral of `(g, 0)`. -/
def ballCConst (n k : ℕ) : ℝ :=
  12 * Complex.normSq (hermConst n / 2) * (ballCauchyConst (n + 1 + n + 1) k + ballRotCauchyConst n k)

private theorem ballCConst_nonneg (k : ℕ) : 0 ≤ ballCConst n k :=
  mul_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
    (add_nonneg (cauchyConst_nonneg k) (ballRotCauchyConst_nonneg k))

/-- The matrix Cauchy integral of `(g, 0)`: `½c(C g + C| g, C| g − C g)`. -/
private theorem ballVSobolevSq_ballC_fst_le (k : ℕ) (g : BallPoly n) :
    ballVSobolevSq k (ballC (ballTr ((g, 0) : BallV n))) ≤ ballCConst n k *
      polyQuad (fun p => sphereSobolevNormSq k (sphereRestrictLp (n + 1 + n + 1) p)) g := by
  obtain ⟨w₁, hw₁, b₁⟩ := exists_cCauchyB_bound k g
  obtain ⟨w₂, hw₂, b₂⟩ := exists_cCauchyBJ_bound k g
  set c := hermConst n / 2 with hc
  have hC : ballC (ballTr ((g, 0) : BallV n)) = (c • (w₁ + w₂), c • (w₂ - w₁)) := by
    have hh := fun Y (hY : Y ∈ domainInner 𝔹) => hermCauchyB_eq (D := 𝔹) (U := univ)
      (subset_univ _) (partsContDiffOn_of_mem_hermPolyFun g.2 univ)
      (notMem_domainBoundary_of_mem_domainInner 𝔹 hY)
    refine Prod.ext (Subtype.ext (eq_of_eqOn_ball (ballC (ballTr ((g, 0) : BallV n))).1.2
      (c • (w₁ + w₂)).2 fun Y hY => ?_)) (Subtype.ext (eq_of_eqOn_ball
      (ballC (ballTr ((g, 0) : BallV n))).2.2 (c • (w₂ - w₁)).2 fun Y hY => ?_))
    · have hs := congrArg Prod.fst (ballC_spec ((g, 0) : BallV n) hY)
      have e : ((ballC (ballTr ((g, 0) : BallV n))).1 : 𝔼 → 𝔸) Y = hermCauchyB₁ 𝔹 g Y := hs.symm
      rw [e, (hh Y hY).1, hw₁ Y hY, hw₂ Y hY]
      rfl
    · have hs := congrArg Prod.snd (ballC_spec ((g, 0) : BallV n) hY)
      have e : ((ballC (ballTr ((g, 0) : BallV n))).2 : 𝔼 → 𝔸) Y = hermCauchyB₂ 𝔹 g Y := hs.symm
      rw [e, (hh Y hY).2, hw₁ Y hY, hw₂ Y hY]
      rfl
  have hF := quadBound_ballSobolevSq (n := n) k
  have hT := quadBound_sphere (n := n) k
  have s1 := polyQuad_smul_le hF c (w₁ + w₂)
  have s2 := polyQuad_smul_le hF c (w₂ - w₁)
  have a1 := polyQuad_add_le hF w₁ w₂
  have a2 := polyQuad_add_le hF w₂ ((-1 : ℂ) • w₁)
  have a3 := polyQuad_smul_le hF (-1 : ℂ) w₁
  rw [neg_one_smul ℂ w₁, ← sub_eq_add_neg] at a2
  rw [neg_one_smul ℂ w₁, Complex.normSq_neg, Complex.normSq_one] at a3
  have q1 := polyQuad_nonneg hF w₁
  have q2 := polyQuad_nonneg hF w₂
  have t0 := polyQuad_nonneg hT g
  have n0 := Complex.normSq_nonneg c
  have k1 := cauchyConst_nonneg (n := n) k
  have k2 := ballRotCauchyConst_nonneg (n := n) k
  rw [hC]
  change polyQuad (ballSobolevSq k) (c • (w₁ + w₂)) + polyQuad (ballSobolevSq k) (c • (w₂ - w₁)) ≤ _
  have hsum : polyQuad (ballSobolevSq k) (c • (w₁ + w₂)) + polyQuad (ballSobolevSq k) (c • (w₂ - w₁))
      ≤ 12 * Complex.normSq c * (polyQuad (ballSobolevSq k) w₁ + polyQuad (ballSobolevSq k) w₂) := by
    nlinarith
  calc _ ≤ _ := hsum
    _ ≤ 12 * Complex.normSq c * (ballCauchyConst (n + 1 + n + 1) k *
          polyQuad (fun p => sphereSobolevNormSq k (sphereRestrictLp (n + 1 + n + 1) p)) g +
        ballRotCauchyConst n k *
          polyQuad (fun p => sphereSobolevNormSq k (sphereRestrictLp (n + 1 + n + 1) p)) g) :=
        mul_le_mul_of_nonneg_left (add_le_add b₁ b₂) (by positivity)
    _ = _ := by rw [ballCConst, ← hc]; ring

private theorem matrixCauchy_zero_left (G : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) (Y : 𝔼) :
    matrixCauchy 𝔹 (fun _ => 0) G Y =
      ((matrixCauchy 𝔹 G (fun _ => 0) Y).2, (matrixCauchy 𝔹 G (fun _ => 0) Y).1) := by
  simp only [matrixCauchy, circMul, mul_zero, zero_add, add_zero]

/-- `C (0, g)` is the swap of `C (g, 0)`. -/
private theorem ballC_ballTr_snd (g : BallPoly n) :
    ballC (ballTr ((0, g) : BallV n)) = ballSwap (ballC (ballTr ((g, 0) : BallV n))) := by
  have key : ∀ Y ∈ domainInner 𝔹,
      (((ballC (ballTr ((0, g) : BallV n))).1 : 𝔼 → 𝔸) Y,
        ((ballC (ballTr ((0, g) : BallV n))).2 : 𝔼 → 𝔸) Y) =
      (((ballC (ballTr ((g, 0) : BallV n))).2 : 𝔼 → 𝔸) Y,
        ((ballC (ballTr ((g, 0) : BallV n))).1 : 𝔼 → 𝔸) Y) := fun Y hY => by
    rw [← ballC_spec ((0, g) : BallV n) hY]
    have h2 := ballC_spec ((g, 0) : BallV n) hY
    have e := matrixCauchy_zero_left (n := n) (fun ζ => (g : 𝔼 → 𝔸) (𝔢 ζ)) Y
    refine (show matrixCauchy 𝔹 (fun ζ => ((0 : BallPoly n) : 𝔼 → 𝔸) (𝔢 ζ))
      (fun ζ => (g : 𝔼 → 𝔸) (𝔢 ζ)) Y = _ from e).trans ?_
    rw [show (fun _ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) => (0 : 𝔸)) =
      fun ζ => ((0 : BallPoly n) : 𝔼 → 𝔸) (𝔢 ζ) from rfl, h2]
  exact Prod.ext (Subtype.ext (eq_of_eqOn_ball (ballC (ballTr ((0, g) : BallV n))).1.2
      (ballSwap (ballC (ballTr ((g, 0) : BallV n)))).1.2 fun Y hY => congrArg Prod.fst (key Y hY)))
    (Subtype.ext (eq_of_eqOn_ball (ballC (ballTr ((0, g) : BallV n))).2.2
      (ballSwap (ballC (ballTr ((g, 0) : BallV n)))).2.2 fun Y hY => congrArg Prod.snd (key Y hY)))

/-- **The matrix Cauchy integral is bounded `W₂^{k−½}(S) → W₂ᵏ(B)`** on the core, every `k ≥ 0`:
`∑ S_k((C tr u)_A) ≤ K ∑ ‖(u_A)|_S‖²_{W₂^{k−½}(S)}` over the real coordinates. -/
theorem ballVSobolevSq_ballC_le (k : ℕ) (u : BallV n) :
    ballVSobolevSq k (ballC (ballTr u)) ≤ 2 * ballCConst n k * ballVTraceSq k u := by
  have hu : u = ((u.1, 0) : BallV n) + ((0, u.2) : BallV n) := by
    refine Prod.ext ?_ ?_
    · change u.1 = u.1 + 0; rw [add_zero]
    · change u.2 = 0 + u.2; rw [zero_add]
  have e : ballC (ballTr u) = ballC (ballTr ((u.1, 0) : BallV n)) +
      ballSwap (ballC (ballTr ((u.2, 0) : BallV n))) := by
    conv_lhs => rw [hu]
    rw [map_add, map_add, ballC_ballTr_snd]
  have hF := quadBound_ballSobolevSq (n := n) k
  have h1 := ballVSobolevSq_ballC_fst_le k u.1
  have h2 := ballVSobolevSq_ballC_fst_le k u.2
  have ha := ballVQuad_add_le hF (ballC (ballTr ((u.1, 0) : BallV n)))
    (ballSwap (ballC (ballTr ((u.2, 0) : BallV n))))
  rw [← e, ballVQuad_swap] at ha
  change ballVQuad (ballSobolevSq k) (ballC (ballTr u)) ≤
    2 * ballCConst n k * (polyQuad _ u.1 + polyQuad _ u.2)
  unfold ballVSobolevSq at h1 h2
  linarith

/-! ## The Teodorescu transform -/

/-- **The polynomial Dirichlet solution operator** on Clifford polynomials, coefficientwise:
`Δ G P = P`, `G P = 0` on the sphere. -/
def ballDirP : ℙ →ₗ[ℝ] ℙ := LinearMap.lTensor ℛ (ballDirichletPoly (N := n + 1 + n + 1) (by omega))

private theorem coord_ballDirP (P : ℙ) (A : Ix) :
    κ (ballDirP P) A = ballDirichletPoly (N := n + 1 + n + 1) (by omega) (κ P A) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    rw [ballDirP, LinearMap.lTensor_tmul,
      show (a ⊗ₜ[ℝ] ballDirichletPoly (N := n + 1 + n + 1) (by omega) p : ℙ) =
        CliffordPolynomial.tmul a (ballDirichletPoly (N := n + 1 + n + 1) (by omega) p) from rfl,
      show (a ⊗ₜ[ℝ] p : ℙ) = CliffordPolynomial.tmul a p from rfl]
    simp only [CliffordPolynomial.tmul, cliffordPolynomialCoordinate_tmul, map_smul]
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ]

private theorem laplacian_ballDirP (P : ℙ) : polynomialLaplacian (ballDirP P) = P := by
  apply cliffordPolynomialCoordinate_injective
  funext A
  rw [cliffordPolynomialCoordinate_polynomialLaplacian, coord_ballDirP,
    scalarLaplacian_ballDirichletPoly]

/-- **The Dirichlet solution operator on the polynomial core**, entrywise and coefficientwise. -/
def ballG : BallV n →ₗ[ℂ] BallV n :=
  LinearMap.prodMap (complexOp (liftOp ballDirP)) (complexOp (liftOp ballDirP))

private theorem complexOp_id (u : BallPoly n) : complexOp LinearMap.id u = u :=
  Subtype.ext (funext fun x => cplx_re_im ((u : 𝔼 → 𝔸) x))

/-- **`Δ G = 1`** on the core. -/
private theorem ballLap_ballG (u : BallV n) : ballLap (ballG u) = u := by
  have hL : (lapR (n := n)) ∘ₗ liftOp ballDirP = LinearMap.id := LinearMap.ext fun f => by
    simp [lapR, liftOp, laplacian_ballDirP]
  refine Prod.ext ?_ ?_
  · change ballCLap (complexOp (liftOp ballDirP) u.1) = u.1
    rw [ballCLap, complexOp_comp, hL, complexOp_id]
  · change ballCLap (complexOp (liftOp ballDirP) u.2) = u.2
    rw [ballCLap, complexOp_comp, hL, complexOp_id]

/-- **The Teodorescu transform through the Dirichlet problem**: `T u = c v − C(tr v)` with
`v = 4𝒟 G(σu)` (`𝒟v = u` by `4𝒟² = σΔ`, then Borel–Pompeiu). -/
theorem ballT_eq (u : BallV n) :
    ballT u = hermConst n • ((4 : ℂ) • ballD (ballG (ballSwap u))) -
      ballC (ballTr ((4 : ℂ) • ballD (ballG (ballSwap u)))) := by
  have hv : ballD ((4 : ℂ) • ballD (ballG (ballSwap u))) = u := by
    rw [map_smul, four_ballD_ballD, ballLap_ballG]; rfl
  have h := ballBorelPompeiu ((4 : ℂ) • ballD (ballG (ballSwap u)))
  rw [hv] at h
  rw [← h]; abel

private theorem ballVSobolevSq_ballG_le (k : ℕ) (u : BallV n) :
    ballVSobolevSq (k + 2) (ballG u) ≤ dirConst (n + 1 + n + 1) k * ballVSobolevSq k u := by
  have key : ∀ f : realPolyFun n, rq (ballSobolevSq (k + 2)) (liftOp ballDirP f) ≤
      dirConst (n + 1 + n + 1) k * rq (ballSobolevSq k) f := fun f => by
    rw [rq_liftOp, rq, Finset.mul_sum]
    exact Finset.sum_le_sum fun A _ => by
      rw [coord_ballDirP]; exact ballSobolevSq_ballDirichletPoly_le (by omega) k _
  change polyQuad _ (complexOp (liftOp ballDirP) u.1) + polyQuad _ (complexOp (liftOp ballDirP) u.2) ≤
    dirConst (n + 1 + n + 1) k * (polyQuad _ u.1 + polyQuad _ u.2)
  rw [polyQuad_complexOp, polyQuad_complexOp, polyQuad_eq, polyQuad_eq]
  linarith [key (reP u.1), key (imP u.1), key (reP u.2), key (imP u.2)]

/-- The constant of the Teodorescu transform. -/
def ballTConst (n k : ℕ) : ℝ :=
  (4 * Complex.normSq (hermConst n) + 8 * ballCConst n (k + 1) * trConst (n + 1 + n + 1) k) *
    (128 * ballDConst n * dirConst (n + 1 + n + 1) k)

/-- **The matrix Teodorescu transform gains one derivative up to the boundary** on the core:
`∑ S_{k+1}((T u)_A) ≤ K ∑ S_k(u_A)` over the real coordinates, every `k ≥ 0`. -/
theorem ballVSobolevSq_ballT_le (k : ℕ) (u : BallV n) :
    ballVSobolevSq (k + 1) (ballT u) ≤ ballTConst n k * ballVSobolevSq k u := by
  obtain ⟨y, hyd⟩ : ∃ y, y = ballG (ballSwap u) := ⟨_, rfl⟩

  obtain ⟨v, hvd⟩ : ∃ v, v = (4 : ℂ) • ballD y := ⟨_, rfl⟩
  have hT : ballT u = hermConst n • v - ballC (ballTr v) := by rw [hvd, hyd]; exact ballT_eq u
  have hF := quadBound_ballSobolevSq (n := n) (k + 1)
  have hy : ballVSobolevSq (k + 2) y ≤ dirConst (n + 1 + n + 1) k * ballVSobolevSq k u := by
    have := ballVSobolevSq_ballG_le k (ballSwap u)
    rw [← hyd] at this
    unfold ballVSobolevSq at this ⊢
    rwa [ballVQuad_swap] at this
  have hDy : ballVSobolevSq (k + 1) (ballD y) ≤ 4 * ballDConst n * ballVSobolevSq (k + 2) y :=
    ballVSobolevSq_ballD_le (k + 1) y
  have hv1 : ballVSobolevSq (k + 1) v ≤ 32 * ballVSobolevSq (k + 1) (ballD y) := by
    have h := ballVQuad_smul_le hF (4 : ℂ) (ballD y)
    have n4 : Complex.normSq (4 : ℂ) = 16 := by norm_num [Complex.normSq_apply]
    rw [n4, ← hvd] at h
    unfold ballVSobolevSq
    linarith
  have c1 := ballDConst_nonneg (n := n)
  have hX : ballVSobolevSq (k + 1) v ≤
      128 * ballDConst n * dirConst (n + 1 + n + 1) k * ballVSobolevSq k u := by
    have h2 := mul_le_mul_of_nonneg_left hy c1
    nlinarith
  have c3 := ballCConst_nonneg (n := n) (k + 1)
  have c4 := trConst_nonneg (N := n + 1 + n + 1) k
  have c5 := Complex.normSq_nonneg (hermConst n)
  have c6 : 0 ≤ ballVSobolevSq (k + 1) v := ballVQuad_nonneg hF _
  have hCv : ballVSobolevSq (k + 1) (ballC (ballTr v)) ≤
      2 * ballCConst n (k + 1) * (trConst (n + 1 + n + 1) k * ballVSobolevSq (k + 1) v) :=
    (ballVSobolevSq_ballC_le (k + 1) v).trans
      (mul_le_mul_of_nonneg_left (ballVTraceSq_le k v) (by positivity))
  have hs : ballVSobolevSq (k + 1) (hermConst n • v - ballC (ballTr v)) ≤
      2 * ballVSobolevSq (k + 1) (hermConst n • v) + 4 * ballVSobolevSq (k + 1) (ballC (ballTr v)) :=
    ballVQuad_sub_le hF _ _
  have hc : ballVSobolevSq (k + 1) (hermConst n • v) ≤
      2 * Complex.normSq (hermConst n) * ballVSobolevSq (k + 1) v :=
    ballVQuad_smul_le hF _ _
  obtain ⟨K, hKd⟩ : ∃ K : ℝ,
      K = 4 * Complex.normSq (hermConst n) + 8 * ballCConst n (k + 1) * trConst (n + 1 + n + 1) k :=
    ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKd]; positivity
  have hfin : ballVSobolevSq (k + 1) (hermConst n • v - ballC (ballTr v)) ≤
      K * ballVSobolevSq (k + 1) v := by
    have e : K * ballVSobolevSq (k + 1) v = 4 * Complex.normSq (hermConst n) *
        ballVSobolevSq (k + 1) v + 4 * (2 * ballCConst n (k + 1) *
          (trConst (n + 1 + n + 1) k * ballVSobolevSq (k + 1) v)) := by rw [hKd]; ring
    rw [e]
    linarith
  rw [hT]
  calc ballVSobolevSq (k + 1) (hermConst n • v - ballC (ballTr v))
      ≤ K * ballVSobolevSq (k + 1) v := hfin
    _ ≤ K * (128 * ballDConst n * dirConst (n + 1 + n + 1) k * ballVSobolevSq k u) :=
        mul_le_mul_of_nonneg_left hX hK
    _ = ballTConst n k * ballVSobolevSq k u := by rw [ballTConst, ← hKd]; ring

end CliffordAnalysis
