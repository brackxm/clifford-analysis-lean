/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteTransformFourier
public import ClassicalAnalysis.Fourier.PlaneRotation

/-!
# The generalized Clifford–Hermite filters: polar Fourier transform, `σ = √2μ`, pattern functions

[BDeSS09b, §5.2.3–5.2.4] restates the generalized Clifford–Hermite transform of [BDeSS03, §7] in the
unitary normalization `F[f](ξ) = (2π)^{−m/2} ∫ e^{−i⟨x, ξ⟩} f(x) dx` and in spherical coordinates, and
compares it with the generalized Clifford–Hermite CWT of [BS01b] through the substitution `σ = √2μ`.

## Main results

* `unitaryFourierIntegral_genCliffordHermiteFilter_polar` — for `ξ = ρη`, `|η| = 1`,
  `F[D_{n,k}^σ](ρη) = i^{k+n} σⁿ/(γ_{n,k} 2^{n/2}) ηⁿ P_k(η) ρ^{n+k} e^{−σ²ρ²/4}`: the filters are
  polar separable;
* `genCliffordHermiteCoeff_eq_exp` — `c_{n,k}^σ(p) = 2^{(2k+m)/2}/(σ^{2k+m}γ_{n,k})
  ∫ e^{−|x−p|²/σ²} H_{n,k}(√2(x − p)/σ) P_k(x − p) f(x) dx`;
* `genCliffordHermiteCoeff_sqrt_two_mul_eq` — **[BDeSS09b, (5.9)]**
  `c_{n,k}^{√2μ}(p) = 1/(μ^{k+m}γ_{n,k}) ∫ e^{−|x−p|²/(2μ²)} H_{n,k}((x − p)/μ) P_k((x − p)/μ) f(x) dx`;
* `genCliffordHermitePattern`, `genCliffordHermitePattern_eq` — the pattern functions
  `Q_{j,ℓ}^σ(x) = (K_{j,ℓ}^σ(x))†/W^σ(x) = P_ℓ†(x) H̄_{j,ℓ}(√2x/σ) V^σ(x)/W^σ(x)`;
* `hasSum_genCliffordHermiteCoeff_mul_pattern` — **[BDeSS09b, (5.10)]**: where the filtered localized
  signals `(V^σ(x − p) f(x))_Fil` are expanded as in (5.5) and the weight is periodic,
  `f_Fil(x) = W^σ(x)⁻¹ ∑_p (V^σ(x − p) f(x))_Fil = ∑_p ∑_{j,ℓ} c_{j,ℓ}^σ(p) Q_{j,ℓ}^σ(x − p)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The Fourier transform in spherical coordinates -/

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)
include hP hPm

/-- **[BDeSS09b, §5.2.3]**, the Fourier transform of the generalized Clifford–Hermite filters in spherical
coordinates `ξ = ρη`, `|η| = 1`: `F[D_{n,k}^σ](ρη) = i^{k+n} σⁿ/(γ_{n,k} 2^{n/2}) ηⁿ P_k(η) ρ^{n+k} e^{−σ²ρ²/4}`,
`F` the unitary transform `(2π)^{−m/2} ∫ e^{−i⟨x, ξ⟩} f(x) dx`. -/
theorem unitaryFourierIntegral_genCliffordHermiteFilter_polar (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n : ℕ)
    (ρ : ℝ) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) :
    unitaryFourierIntegral (fun x : EuclideanSpace ℝ (Fin m) =>
        cliffordC m (genCliffordHermiteFilter σ P k n (WithLp.ofLp x))) (ρ • η) =
      (Complex.I ^ (k + n) * ((σ ^ n / (cliffordHermiteTransformConst m n k * 2 ^ ((n : ℝ) / 2)) *
          (ρ ^ (n + k) * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4)) : ℝ) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp η) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  rw [unitaryFourierIntegral, finrank_euclideanSpace_fin,
    integral_cexp_smul_genCliffordHermiteFilter hP hPm hm hσ n, WithLp.ofLp_smul, map_smul, smul_pow,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hP, smul_mul_smul_comm, map_smul, euclideanNormSq_smul,
    ← norm_sq_eq_euclideanNormSq_ofLp, hη, one_pow, mul_one, ← Complex.coe_smul, ← Complex.coe_smul,
    smul_smul, smul_smul]
  congr 1
  have hγ := (cliffordHermiteTransformConst_pos hm n k).ne'
  have h2n : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hπ : (2 * π) ^ (-(m : ℝ) / 2) * (2 * π) ^ ((m : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]; ring_nf; exact Real.rpow_zero _
  have h2 : (2 : ℝ) ^ (((2 * k : ℝ) - n) / 2) = 2 ^ k / 2 ^ ((n : ℝ) / 2) := by
    rw [sub_div, Real.rpow_sub two_pos, show (2 * (k : ℝ)) / 2 = (k : ℝ) by ring, Real.rpow_natCast]
  have h3 : σ ^ ((n : ℝ) - 2 * k) = σ ^ n / σ ^ (2 * k) := by
    rw [Real.rpow_sub hσ, Real.rpow_natCast, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hreal : (2 * π) ^ (-(m : ℝ) / 2) * (2 ^ (((2 * k : ℝ) - n) / 2) * σ ^ ((n : ℝ) - 2 * k) /
        cliffordHermiteTransformConst m n k * (-1) ^ k * (2 * π) ^ ((m : ℝ) / 2)) * (-(σ ^ 2 / 2)) ^ k =
      σ ^ n / (cliffordHermiteTransformConst m n k * 2 ^ ((n : ℝ) / 2)) := by
    have hσ' : σ ≠ 0 := hσ.ne'
    calc _ = ((2 * π) ^ (-(m : ℝ) / 2) * (2 * π) ^ ((m : ℝ) / 2)) * ((-1) ^ k * (-1) ^ k) *
          (2 ^ (((2 * k : ℝ) - n) / 2) * σ ^ ((n : ℝ) - 2 * k) / cliffordHermiteTransformConst m n k *
            (σ ^ 2 / 2) ^ k) := by rw [neg_pow (σ ^ 2 / 2)]; ring
      _ = _ := by
        rw [hπ, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, h2, h3, div_pow, ← pow_mul]
        field_simp
  have key := congrArg (fun r : ℝ => (r : ℂ) * Complex.I ^ (k + n) *
    ((ρ ^ (n + k) * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4) : ℝ) : ℂ)) hreal
  push_cast at key ⊢
  linear_combination key

end Monogenic

/-! ## The coefficients at `σ = √2μ` -/

/-- **[BDeSS09b, §5.2.4]**, the generalized Clifford–Hermite coefficients with the Gaussian written out:
`c_{n,k}^σ(p) = 2^{(2k+m)/2}/(σ^{2k+m}γ_{n,k}) ∫ e^{−|x−p|²/σ²} H_{n,k}(√2(x − p)/σ) P_k(x − p) f(x) dx`. -/
theorem genCliffordHermiteCoeff_eq_exp (σ : ℝ) (P : CliffordPolynomial m) (k : ℕ) (L : EuclideanPoint m → ℝ)
    (n : ℕ) (p : EuclideanPoint m) :
    genCliffordHermiteCoeff σ P k L n p =
      genCliffordHermiteFactor m σ k n • cliffordIntegral fun x =>
        (Real.exp (-euclideanNormSq (x - p) / σ ^ 2) * L x) •
          (cliffordHermiteRadial m k n ((√2 / σ) • (x - p)) * cliffordPolynomialRealize m P (x - p)) := by
  rw [genCliffordHermiteCoeff]
  congr 2
  funext x
  rw [cliffordHermiteWindow_sq, mul_comm]

/-- **[BDeSS09b, (5.9)]**, `σ = √2μ`: `c_{n,k}^{√2μ}(p) =
1/(μ^{k+m}γ_{n,k}) ∫ e^{−|x−p|²/(2μ²)} H_{n,k}((x − p)/μ) P_k((x − p)/μ) f(x) dx`. -/
theorem genCliffordHermiteCoeff_sqrt_two_mul_eq {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {μ : ℝ} (hμ : 0 < μ) (L : EuclideanPoint m → ℝ) (n : ℕ)
    (p : EuclideanPoint m) :
    genCliffordHermiteCoeff (√2 * μ) P k L n p =
      (1 / (μ ^ (k + m) * cliffordHermiteTransformConst m n k)) •
        cliffordIntegral fun x => (Real.exp (-euclideanNormSq (x - p) / (2 * μ ^ 2)) * L x) •
          (cliffordHermiteRadial m k n (μ⁻¹ • (x - p)) * cliffordPolynomialRealize m P (μ⁻¹ • (x - p))) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs : √2 / (√2 * μ) = μ⁻¹ := by field_simp
  have hx : ∀ x, (Real.exp (-euclideanNormSq (x - p) / (√2 * μ) ^ 2) * L x) •
      (cliffordHermiteRadial m k n ((√2 / (√2 * μ)) • (x - p)) * cliffordPolynomialRealize m P (x - p)) =
      μ ^ k • ((Real.exp (-euclideanNormSq (x - p) / (2 * μ ^ 2)) * L x) •
        (cliffordHermiteRadial m k n (μ⁻¹ • (x - p)) *
          cliffordPolynomialRealize m P (μ⁻¹ • (x - p)))) := fun x => by
    have hP' : cliffordPolynomialRealize m P (x - p) = μ ^ k • cliffordPolynomialRealize m P (μ⁻¹ • (x - p)) := by
      rw [← cliffordPolynomialRealize_smul_of_mem_homogeneous hP, smul_inv_smul₀ hμ.ne']
    rw [hP', hs, mul_pow, h2, mul_smul_comm, smul_comm]
  rw [genCliffordHermiteCoeff_eq_exp, funext hx, cliffordIntegral_real_smul, smul_smul, genCliffordHermiteFactor]
  congr 1
  have hm2 : ∀ j : ℕ, (√2 : ℝ) ^ j = 2 ^ ((j : ℝ) / 2) := fun j => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) j, ← Real.rpow_mul zero_le_two]
    ring_nf
  have h2k : (2 : ℝ) ^ ((2 * k + m : ℝ) / 2) = √2 ^ (2 * k + m) := by rw [hm2]; push_cast; ring
  have hγ : cliffordHermiteTransformConst m n k ≠ 0 ∨ cliffordHermiteTransformConst m n k = 0 := by tauto
  rw [h2k, mul_pow]
  rcases hγ with hγ | hγ
  · have hμ' : μ ≠ 0 := hμ.ne'
    have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    field_simp
    ring
  · simp [hγ]

/-! ## The pattern functions and the decomposition of the filtered signal -/

/-- **The pattern functions** `Q_{j,ℓ}^σ(x) = (K_{j,ℓ}^σ(x))†/W^σ(x)` of [BDeSS09b, §5.2.3], for the inner
spherical monogenic `Q` of degree `ℓ` (the dagger of a real Clifford number its conjugation). -/
def genCliffordHermitePattern (σ : ℝ) (G : Set (EuclideanPoint m)) (Q : CliffordPolynomial m) (ℓ j : ℕ)
    (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (cliffordHermiteWeight σ G x)⁻¹ • cliffordConj (genCliffordHermiteFunction σ Q ℓ j x)

/-- **[BDeSS09b, §5.2.3]**, the second form of the pattern functions:
`Q_{j,ℓ}^σ(x) = P_ℓ†(x) H̄_{j,ℓ}(√2x/σ) V^σ(x)/W^σ(x)`. -/
theorem genCliffordHermitePattern_eq (σ : ℝ) (G : Set (EuclideanPoint m)) (Q : CliffordPolynomial m) (ℓ j : ℕ)
    (x : EuclideanPoint m) :
    genCliffordHermitePattern σ G Q ℓ j x =
      (cliffordHermiteWindow σ x / cliffordHermiteWeight σ G x) •
        (cliffordConj (cliffordPolynomialRealize m Q x) *
          cliffordConj (cliffordHermiteRadial m ℓ j ((√2 / σ) • x))) := by
  rw [genCliffordHermitePattern, genCliffordHermiteFunction, genCliffordHermitePoly, map_smul, cliffordConj_mul,
    smul_smul]
  congr 1
  ring

/-- **[BDeSS09b, (5.10)]**, "combining (5.4) and (5.5)": if at every grid point `p` the filtered localized
signal `F_p(x) = (V^σ(x − p) f(x))_Fil` has the expansion (5.5) `∑_{j,ℓ} c_{j,ℓ}^σ(p) (K_{j,ℓ}^σ(x − p))†`, the
`F_p(x)` sum over the grid to `S`, and the weight is periodic, then
`f_Fil(x) = W^σ(x)⁻¹ S = ∑_p ∑_{j,ℓ} c_{j,ℓ}^σ(p) Q_{j,ℓ}^σ(x − p)`. -/
theorem hasSum_genCliffordHermiteCoeff_mul_pattern {σ : ℝ} {G : Set (EuclideanPoint m)}
    {Q : ℕ → CliffordPolynomial m} {L : EuclideanPoint m → ℝ} {x : EuclideanPoint m}
    {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {S : EuclideanCliffordAlgebra m}
    (h5 : ∀ p ∈ G, HasSum (fun i : ℕ × ℕ => euclideanCliffordCoordinateEquiv m
        (genCliffordHermiteCoeff σ (Q i.2) i.2 L i.1 p *
          cliffordConj (genCliffordHermiteFunction σ (Q i.2) i.2 i.1 (x - p))))
      (euclideanCliffordCoordinateEquiv m (F p)))
    (hF : HasSum (fun p : G => euclideanCliffordCoordinateEquiv m (F p)) (euclideanCliffordCoordinateEquiv m S))
    (hper : ∀ p ∈ G, cliffordHermiteWeight σ G (x - p) = cliffordHermiteWeight σ G x) :
    HasSum (fun p : G => ∑' i : ℕ × ℕ, euclideanCliffordCoordinateEquiv m
        (genCliffordHermiteCoeff σ (Q i.2) i.2 L i.1 p *
          genCliffordHermitePattern σ G (Q i.2) i.2 i.1 (x - (p : EuclideanPoint m))))
      (euclideanCliffordCoordinateEquiv m ((cliffordHermiteWeight σ G x)⁻¹ • S)) := by
  have hterm : ∀ p : G, ∑' i : ℕ × ℕ, euclideanCliffordCoordinateEquiv m
      (genCliffordHermiteCoeff σ (Q i.2) i.2 L i.1 p *
        genCliffordHermitePattern σ G (Q i.2) i.2 i.1 (x - (p : EuclideanPoint m))) =
      (cliffordHermiteWeight σ G x)⁻¹ • euclideanCliffordCoordinateEquiv m (F p) := by
    intro p
    simp only [genCliffordHermitePattern, hper p p.2, mul_smul_comm, map_smul]
    exact ((h5 p p.2).const_smul _).tsum_eq
  simp only [hterm, map_smul]
  exact hF.const_smul _

end CliffordAnalysis
