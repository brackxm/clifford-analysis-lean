/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.BallPolynomialCauchy
public import CliffordAnalysis.Spherical.BallSobolevTrace
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The Cauchy integral of the unit ball in the Sobolev scales, on polynomials

On the unit ball `B` of `ℝᴺ`, `N = n + 1 ≥ 2`, the Cauchy integral of a polynomial trace gains
half a derivative: **`C : W₂^{k−½}(S) → W₂ᵏ(B)` is bounded on the polynomial core**, coordinatewise
(`exists_hypersurfaceCauchy_unitBallDomain_sobolev`):
`∑_A S_k((C P)_A) ≤ K ∑_A ‖P_A|_S‖²_{W₂^{k−½}(S)}` over the real coordinates `A` of
`ℝ_{0,N}`.

## The argument

Replace `P` by the Clifford polynomial `H` whose coordinates are the harmonic extensions of those of
`P` (same trace). The Cauchy integral of `H` is `∑ⱼ Mⱼ`, `Mⱼ = Hⱼ + x∂Hⱼ/(N + 2j − 2)` the inner
monogenic part of the component `Hⱼ` (`hypersurfaceCauchy_unitBallDomain_of_polynomialHarmonic`);
it is monogenic, so its coordinates are harmonic and `ballSobolevSq_le_traceSum` bounds them by
their traces, `∑ⱼ (1 + j)^{2k−1} ∑_A ‖(Mⱼ)_A‖²_{L²(S)}`. On the sphere `|x a| = |a|`, so
`∑_A ‖(x∂Hⱼ)_A‖² ≤ N ∑_{A,i} ‖∂ᵢ(Hⱼ)_A‖² = N j(N + 2j − 2) ∑_A ‖(Hⱼ)_A‖²` (`sum_sphereSq_pderiv`),
whence `∑_A ‖(Mⱼ)_A‖² ≤ (2 + 2N) ∑_A ‖(Hⱼ)_A‖²`, and the weighted sum over `j` is the
`W₂^{k−½}(S)` norm of the trace (`sphereSobolevNormSq_sphereRestrictLp`).

[ABBDeSMS14] on the ball; see the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis MvPolynomial

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔹" => unitBallDomain (n + 1)
local notation "ℜ" => cliffordPolynomialRealize (n + 1)
local notation "κ" => cliffordPolynomialCoordinate (n + 1)
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "𝔟" => euclideanCliffordBasis (n + 1)

/-! ## Coordinates of Clifford polynomials -/

private theorem coord_cliffordHomogeneousComponent (j : ℕ) (P : CliffordPolynomial (n + 1))
    (A : Finset (Fin (n + 1))) :
    κ (cliffordHomogeneousComponent j P) A = homogeneousComponent j (κ P A) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial (n + 1)) = CliffordPolynomial.tmul a p from rfl,
      cliffordHomogeneousComponent_tmul]
    simp only [CliffordPolynomial.tmul, cliffordPolynomialCoordinate_tmul, map_smul]
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ]

private theorem coord_sum_basis (p : Finset (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℝ)
    (A : Finset (Fin (n + 1))) :
    κ (∑ B, CliffordPolynomial.tmul (𝔟 B) (p B)) A = p A := by
  simp only [map_sum, Finset.sum_apply, CliffordPolynomial.tmul, cliffordPolynomialCoordinate_tmul,
    euclideanCliffordCoordinateEquiv_basis_apply, ite_smul, one_smul, zero_smul]
  simp

private theorem coord_laplacian_eq_zero {Q : CliffordPolynomial (n + 1)} (hQ : PolynomialHarmonic Q)
    (A : Finset (Fin (n + 1))) : scalarLaplacian (κ Q A) = 0 := by
  rw [← cliffordPolynomialCoordinate_polynomialLaplacian, show polynomialLaplacian Q = 0 from hQ,
    map_zero, Pi.zero_apply]

private theorem coord_mem_scalarHarmonicSubmodule {j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ homogeneousHarmonicSubmodule (n + 1) j) (A : Finset (Fin (n + 1))) :
    κ H A ∈ scalarHarmonicSubmodule (n + 1) j := by
  obtain ⟨hh, hΔ⟩ := (mem_homogeneousHarmonicSubmodule H).1 hH
  refine (mem_scalarHarmonicSubmodule _).2 ⟨?_, coord_laplacian_eq_zero hΔ A⟩
  have e := cliffordHomogeneousComponent_of_mem hh j
  simp only [↓reduceIte] at e
  rw [← e, coord_cliffordHomogeneousComponent]
  exact homogeneousComponent_isHomogeneous j _

/-! ## The coefficient norm -/

/-- `∑_A a_A²`, the square of the Euclidean norm of the coefficients. -/
private def cn (a : EuclideanCliffordAlgebra (n + 1)) : ℝ := ∑ S, ((𝔟).repr a S) ^ 2

private theorem cn_eq (a : EuclideanCliffordAlgebra (n + 1)) :
    cn a = cliffordScalarCoord (n + 1) (cliffordConj a * a) :=
  (cliffordScalarCoord_cliffordConj_mul_self a).symm

/-- `|x a|² = |x|² |a|²`. -/
private theorem cn_ι_mul (x : EuclideanPoint (n + 1)) (a : EuclideanCliffordAlgebra (n + 1)) :
    cn (ιₙ x * a) = euclideanNormSq x * cn a := by
  have hvv : cliffordConj (ιₙ x) * ιₙ x = euclideanNormSq x • (1 : EuclideanCliffordAlgebra (n + 1)) := by
    rw [cliffordConj_ι, neg_mul, ι_mul_ι_self, neg_smul, neg_neg]
  rw [cn_eq, cn_eq, cliffordConj_mul,
    show cliffordConj a * cliffordConj (ιₙ x) * (ιₙ x * a) =
      cliffordConj a * (cliffordConj (ιₙ x) * ιₙ x) * a by noncomm_ring, hvv, mul_smul_comm, mul_one,
    smul_mul_assoc, map_smul, smul_eq_mul]

private theorem cn_sum_le {ι : Type*} (s : Finset ι) (b : ι → EuclideanCliffordAlgebra (n + 1)) :
    cn (∑ i ∈ s, b i) ≤ s.card * ∑ i ∈ s, cn (b i) := by
  simp only [cn, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun S _ => sq_sum_le_card_mul_sum_sq

private theorem cn_realize (R : CliffordPolynomial (n + 1)) (y : EuclideanPoint (n + 1)) :
    cn (ℜ R y) = ∑ A, (eval y (κ R A)) ^ 2 :=
  Finset.sum_congr rfl fun A _ => by
    rw [← euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize]; rfl

/-- On the sphere, `∑_A ((x∂H)_A)² ≤ N ∑_{i,A} (∂ᵢH_A)²`. -/
private theorem sum_sq_position_dirac_le (H : CliffordPolynomial (n + 1)) {y : EuclideanPoint (n + 1)}
    (hy : euclideanNormSq y = 1) :
    ∑ A, (eval y (κ (polynomialPosition (polynomialDirac H)) A)) ^ 2 ≤
      ((n : ℝ) + 1) * ∑ A, ∑ i, (eval y (pderiv i (κ H A))) ^ 2 := by
  rw [← cn_realize, cliffordPolynomialRealize_polynomialPosition]
  change cn (ιₙ y * ℜ (polynomialDirac H) y) ≤ _
  rw [cn_ι_mul, hy, one_mul]
  have e : ℜ (polynomialDirac H) y =
      ∑ i, ιₙ (standardBasisVector i) * ℜ (polynomialPartialDerivative i H) y := by
    rw [polynomialDirac_eq_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [cliffordPolynomialRealize_clifford_smul]; rfl
  rw [e]
  refine (cn_sum_le _ _).trans (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : euclideanNormSq (standardBasisVector i : EuclideanPoint (n + 1)) = 1 := by
    simp [euclideanNormSq, standardBasisVector, Pi.single_apply]
  rw [cn_ι_mul, h1, one_mul, cn_realize]
  exact Finset.sum_congr rfl fun A _ => by rw [cliffordPolynomialCoordinate_polynomialPartialDerivative]

/-! ## Squares on the sphere -/

private theorem integrable_sq_sphere (p : MvPolynomial (Fin (n + 1)) ℝ) :
    Integrable (fun ω : unitSphere (n + 1) => (eval (𝔢 ω.1) p) ^ 2) (sphereMeasure (n + 1)) :=
  integrable_sphereMeasure_of_continuous ((continuous_scalarSphereRestrict p).pow 2)

private theorem sum_sphereSq_eq {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin (n + 1)) ℝ) :
    ∑ i ∈ s, sphereSq (p i) = ∫ ω, ∑ i ∈ s, (eval (𝔢 ω.1) (p i)) ^ 2 ∂sphereMeasure (n + 1) := by
  rw [integral_finsetSum _ fun i _ => integrable_sq_sphere (p i)]
  rfl

private theorem eNormSq_sphere (ω : unitSphere (n + 1)) : euclideanNormSq (𝔢 ω.1) = 1 := by
  rw [← norm_sq_euclideanSpaceEquiv_symm, ContinuousLinearEquiv.symm_apply_apply,
    norm_coe_unitSphere, one_pow]

private theorem sphereSq_add_smul_le (p q : MvPolynomial (Fin (n + 1)) ℝ) (c : ℝ) :
    sphereSq (p + c • q) ≤ 2 * sphereSq p + 2 * c ^ 2 * sphereSq q := by
  have hi : ∀ r : MvPolynomial (Fin (n + 1)) ℝ, sphereSq r =
      ∫ ω, (eval (𝔢 ω.1) r) ^ 2 ∂sphereMeasure (n + 1) := fun r => rfl
  rw [hi, hi, hi, ← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_sq_sphere p).const_mul _) ((integrable_sq_sphere q).const_mul _)]
  refine integral_mono (integrable_sq_sphere _)
    (((integrable_sq_sphere p).const_mul _).add ((integrable_sq_sphere q).const_mul _)) fun ω => ?_
  rw [map_add, MvPolynomial.smul_eval]
  nlinarith [sq_nonneg (eval (𝔢 ω.1) p - c * eval (𝔢 ω.1) q)]

/-! ## The inner monogenic part on the sphere -/

/-- **`∑_A ‖(Mⱼ)_A‖²_{L²(S)} ≤ (2 + 2N) ∑_A ‖(Hⱼ)_A‖²_{L²(S)}`** for the inner monogenic part of a
homogeneous harmonic. -/
private theorem sum_sphereSq_innerMonogenicPart_le {j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ homogeneousHarmonicSubmodule (n + 1) j) :
    ∑ A, sphereSq (κ (innerMonogenicPart j H) A) ≤ (2 + 2 * ((n : ℝ) + 1)) * ∑ A, sphereSq (κ H A) := by
  have h0 : 0 ≤ ∑ A, sphereSq (κ H A) := Finset.sum_nonneg fun A _ => sphereSq_nonneg _
  rcases j with _ | m
  · obtain ⟨hh, -⟩ := (mem_homogeneousHarmonicSubmodule H).1 hH
    have e : innerMonogenicPart 0 H = H := by
      rw [innerMonogenicPart, ((mem_homogeneousMonogenicSubmodule _).1
        (mem_homogeneousMonogenicSubmodule_zero hh)).2, polynomialPosition_eq_linearMap, map_zero,
        smul_zero, add_zero]
    rw [e]
    have : (1 : ℝ) ≤ 2 + 2 * ((n : ℝ) + 1) := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    nlinarith
  · set c : ℝ := ((n : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) - 1)⁻¹
    have hd : (n : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 + 2 * m := by push_cast; ring
    have hdpos : 0 < (n : ℝ) + 1 + 2 * m := by
      have := (n.cast_nonneg : (0 : ℝ) ≤ n); have := (m.cast_nonneg : (0 : ℝ) ≤ m); linarith
    have hc : c = ((n : ℝ) + 1 + 2 * m)⁻¹ := by simp only [c]; rw [hd]
    have hκ : ∀ A, κ (innerMonogenicPart (m + 1) H) A =
        κ H A + c • κ (polynomialPosition (polynomialDirac H)) A := fun A => by
      rw [innerMonogenicPart, map_add, map_smul]; rfl
    -- the position term
    have hpos : ∑ A, sphereSq (κ (polynomialPosition (polynomialDirac H)) A) ≤
        ((n : ℝ) + 1) * ∑ A, ∑ i, sphereSq (pderiv i (κ H A)) := by
      have e2 : ∑ A, ∑ i, sphereSq (pderiv i (κ H A)) =
          ∫ ω, ∑ A, ∑ i, (eval (𝔢 ω.1) (pderiv i (κ H A))) ^ 2 ∂sphereMeasure (n + 1) := by
        rw [integral_finsetSum _ fun A _ => integrable_finsetSum _ fun i _ => integrable_sq_sphere _]
        exact Finset.sum_congr rfl fun A _ => sum_sphereSq_eq _ _
      rw [sum_sphereSq_eq, e2, ← integral_const_mul]
      exact integral_mono (integrable_finsetSum _ fun A _ => integrable_sq_sphere _)
        ((integrable_finsetSum _ fun A _ =>
          integrable_finsetSum _ fun i _ => integrable_sq_sphere _).const_mul _)
        fun ω => sum_sq_position_dirac_le H (eNormSq_sphere ω)
    have hgrad : ∑ A, ∑ i, sphereSq (pderiv i (κ H A)) =
        ((n : ℝ) + 1 + 2 * m) * ((m + 1 : ℝ) * ∑ A, sphereSq (κ H A)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [sum_sphereSq_pderiv (by omega) (coord_mem_scalarHarmonicSubmodule hH A)]
      rw [Nat.add_sub_cancel]
      push_cast
      ring
    have hm : ((m : ℝ) + 1) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1 + 2 * m) * ((n : ℝ) + 1) := by
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    calc ∑ A, sphereSq (κ (innerMonogenicPart (m + 1) H) A)
        ≤ ∑ A, (2 * sphereSq (κ H A) +
            2 * c ^ 2 * sphereSq (κ (polynomialPosition (polynomialDirac H)) A)) :=
          Finset.sum_le_sum fun A _ => by rw [hκ]; exact sphereSq_add_smul_le _ _ c
      _ = 2 * ∑ A, sphereSq (κ H A) +
            2 * c ^ 2 * ∑ A, sphereSq (κ (polynomialPosition (polynomialDirac H)) A) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * ∑ A, sphereSq (κ H A) + 2 * c ^ 2 * (((n : ℝ) + 1) *
            (((n : ℝ) + 1 + 2 * m) * ((m + 1 : ℝ) * ∑ A, sphereSq (κ H A)))) := by
          rw [← hgrad]; gcongr
      _ = 2 * ∑ A, sphereSq (κ H A) +
            2 * (((m : ℝ) + 1) * ((n : ℝ) + 1) / ((n : ℝ) + 1 + 2 * m)) * ∑ A, sphereSq (κ H A) := by
          rw [hc]; field_simp
      _ ≤ (2 + 2 * ((n : ℝ) + 1)) * ∑ A, sphereSq (κ H A) := by
          have : ((m : ℝ) + 1) * ((n : ℝ) + 1) / ((n : ℝ) + 1 + 2 * m) ≤ (n : ℝ) + 1 := by
            rw [div_le_iff₀ hdpos]; linarith
          nlinarith

/-! ## The bound -/

/-- The constant of the Cauchy integral on the core. -/
def ballCauchyConst (N k : ℕ) : ℝ := extConst N k * (2 + 2 * N)

/-- **The Cauchy integral is bounded `W₂^{k−½}(S) → W₂ᵏ(B)` on polynomials**, coordinatewise, every
`k ≥ 0`, `N = n + 1 ≥ 2`: for every Clifford polynomial `P` there is a monogenic polynomial `Q`,
`C[P|_S] = Q` in the ball, with `∑_A S_k(Q_A) ≤ K ∑_A ‖P_A|_S‖²_{W₂^{k−½}(S)}`. -/
theorem exists_hypersurfaceCauchy_unitBallDomain_sobolev (hn : 2 ≤ n + 1) (k : ℕ)
    (P : CliffordPolynomial (n + 1)) :
    ∃ Q : CliffordPolynomial (n + 1), PolynomialMonogenic Q ∧
      (∀ x ∈ domainInner 𝔹, hypersurfaceCauchy 𝔹 (fun ζ => ℜ P (𝔢 ζ)) x = ℜ Q x) ∧
      ∑ A, ballSobolevSq k (κ Q A) ≤
        ballCauchyConst (n + 1) k * ∑ A, sphereSobolevNormSq k (sphereRestrictLp (n + 1) (κ P A)) := by
  have hN0 : 0 < n + 1 := by omega
  set h : Finset (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℝ :=
    fun A => scalarDirichletSolution hN0 (κ P A)
  set H : CliffordPolynomial (n + 1) := ∑ B, CliffordPolynomial.tmul (𝔟 B) (h B)
  have hκH : ∀ A, κ H A = h A := coord_sum_basis h
  have hhΔ : ∀ A, scalarLaplacian (h A) = 0 := fun A => scalarHarmonic_scalarDirichletSolution hN0 _
  have hHΔ : PolynomialHarmonic H := by
    apply cliffordPolynomialCoordinate_injective
    funext A
    rw [cliffordPolynomialCoordinate_polynomialLaplacian, hκH, hhΔ, map_zero, Pi.zero_apply]
  set D := Finset.univ.sup fun A => (h A).totalDegree
  have hDA : ∀ A j, D < j → homogeneousComponent j (h A) = 0 := fun A j hj =>
    homogeneousComponent_eq_zero j _ (lt_of_le_of_lt (Finset.le_sup (f := fun A => (h A).totalDegree)
      (Finset.mem_univ A)) hj)
  have hD : ∀ j, D < j → cliffordHomogeneousComponent j H = 0 := fun j hj => by
    apply cliffordPolynomialCoordinate_injective
    funext A
    rw [coord_cliffordHomogeneousComponent, hκH, hDA A j hj, map_zero, Pi.zero_apply]
  set Q := ∑ j ∈ Finset.range (D + 1), innerMonogenicPart j (cliffordHomogeneousComponent j H)
  have hHj : ∀ j, cliffordHomogeneousComponent j H ∈ homogeneousHarmonicSubmodule (n + 1) j :=
    cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule hHΔ
  have hQ : PolynomialMonogenic Q := by
    rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [polynomialDiracLinearMap_apply]; exact polynomialMonogenic_innerMonogenicPart (hHj j)
  have hcomp : ∀ j, cliffordHomogeneousComponent j Q =
      if j < D + 1 then innerMonogenicPart j (cliffordHomogeneousComponent j H) else 0 := fun j => by
    rw [map_sum]
    have e : ∀ i ∈ Finset.range (D + 1), cliffordHomogeneousComponent j
        (innerMonogenicPart i (cliffordHomogeneousComponent i H)) =
        if i = j then innerMonogenicPart j (cliffordHomogeneousComponent j H) else 0 := fun i _ => by
      rw [cliffordHomogeneousComponent_of_mem (innerMonogenicPart_mem
        (cliffordHomogeneousComponent_mem i H)) j]
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  refine ⟨Q, hQ, fun x hx => ?_, ?_⟩
  · have hb : ∀ ζ : EuclideanSpace ℝ (Fin (n + 1)), ‖ζ‖ = 1 → ℜ P (𝔢 ζ) = ℜ H (𝔢 ζ) := by
      intro ζ hζ
      apply (euclideanCliffordCoordinateEquiv (n + 1)).injective
      funext A
      rw [euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize,
        euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, hκH]
      have := congrFun (scalarSphereRestrict_scalarDirichletSolution hN0 (κ P A))
        ⟨ζ, mem_unitSphere_iff.2 hζ⟩
      simp only [scalarSphereRestrict_apply] at this
      exact this.symm
    rw [hypersurfaceCauchy_unitBallDomain_congr hb,
      hypersurfaceCauchy_unitBallDomain_of_polynomialHarmonic hn hHΔ hD hx]
  · have hQA : ∀ A, ballSobolevSq k (κ Q A) ≤ extConst (n + 1) k * traceSum k D (κ Q A) := fun A =>
      ballSobolevSq_le_traceSum hN0 k D _ (coord_laplacian_eq_zero hQ.polynomialHarmonic A)
        fun j hj => by
          rw [← coord_cliffordHomogeneousComponent, hcomp]
          simp only [show ¬ (j < D + 1) by omega, ↓reduceIte, map_zero, Pi.zero_apply]
    have hts : ∀ A, traceSum k D (κ Q A) = ∑ j ∈ Finset.range (D + 1), traceWeight k j *
        sphereSq (κ (innerMonogenicPart j (cliffordHomogeneousComponent j H)) A) := fun A =>
      Finset.sum_congr rfl fun j hj => by
        rw [← coord_cliffordHomogeneousComponent, hcomp]
        simp only [Finset.mem_range.1 hj, ↓reduceIte]
    have hth : ∀ A, sphereSobolevNormSq k (sphereRestrictLp (n + 1) (κ P A)) =
        ∑ j ∈ Finset.range (D + 1), traceWeight k j * sphereSq (κ (cliffordHomogeneousComponent j H) A) :=
      fun A => by
        rw [sphereSobolevNormSq_sphereRestrictLp k (hhΔ A) (hDA A)
          (scalarSphereRestrict_scalarDirichletSolution hN0 _), traceSum]
        exact Finset.sum_congr rfl fun j _ => by rw [coord_cliffordHomogeneousComponent, hκH]
    have hE := extConst_nonneg (N := n + 1) k
    calc ∑ A, ballSobolevSq k (κ Q A) ≤ ∑ A, extConst (n + 1) k * traceSum k D (κ Q A) :=
          Finset.sum_le_sum fun A _ => hQA A
      _ = extConst (n + 1) k * ∑ j ∈ Finset.range (D + 1), traceWeight k j *
            ∑ A, sphereSq (κ (innerMonogenicPart j (cliffordHomogeneousComponent j H)) A) := by
          simp only [hts, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ extConst (n + 1) k * ∑ j ∈ Finset.range (D + 1), traceWeight k j *
            ((2 + 2 * ((n : ℝ) + 1)) * ∑ A, sphereSq (κ (cliffordHomogeneousComponent j H) A)) := by
          gcongr with j
          · exact (traceWeight_pos k j).le
          · exact sum_sphereSq_innerMonogenicPart_le (hHj j)
      _ = ballCauchyConst (n + 1) k * ∑ A, sphereSobolevNormSq k (sphereRestrictLp (n + 1) (κ P A)) := by
          simp only [hth, ballCauchyConst, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A _ => ?_
          push_cast
          ring

end CliffordAnalysis
