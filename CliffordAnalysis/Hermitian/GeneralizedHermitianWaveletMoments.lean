/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.GeneralizedHermitianCliffordHermiteCWT
public import CliffordAnalysis.Hermitian.PolynomialFischer

/-!
# The odd generalized Hermitean Clifford–Hermite polynomials: orthogonality and moments

[BDeSDeSS07b]: the odd types `H_{2p+1,k,ℓ}^{(1)} = (−1)ᵖ(−½)z H̃_{2p,k+ℓ}`, `H_{2p+1,k,ℓ}^{(2)} = (−1)ᵖ(−½)z† H̃_{2p,k+ℓ}`
of `Hermitian/GeneralizedCliffordHermite.lean` are radial multiples of `z`, `z†`:

* `a(½|z|²)` acts at `ξ` as the scalar `a(½|ξ|²)`, so `H_{2p+1,k,ℓ}^{(1)}P = h_p(|ξ|) zP`,
  `h_p(r) = (−1)^{p+1}2^{p−1}p! L_p^{n+k+ℓ}(½r²)`, and the same with `z†`;
* `integral_ghcOdd_orthogonal` — **the orthogonality** `∫ e^{−|ξ|²/2}(H_{2p+1}^{(i)}P)†H_{2q+1}^{(j)}P̃ dξ = 0` for
  `P`, `P̃` homogeneous of degree `k + ℓ` and `i ≠ j` or `p ≠ q`: for `i ≠ j` the integrand vanishes (`z z = 0`); for
  `i = j` the integral factors in polar coordinates, `(zP)†(zP̃)` homogeneous of degree `2(k + ℓ + 1)`, into a
  sphere integral and the Laguerre integral `∫₀^∞ t^{n+k+ℓ}e^{−t}L_p L_q dt = 0`;
* `hermBuildingBlocks`, `hermPoly_le_hermBuildingBlocks` — **the building blocks**: every `ℂ_{2n}`-valued polynomial of degree `≤ q` in
  `z`, `z^c` is a sum of `(z†z)ˢP_{k′,ℓ′}`, `(zz†)ˢP_{k′,ℓ′}` with `2s + k′ + ℓ′ ≤ q` and `z(z†z)ˢP_{k′,ℓ′}`,
  `z†(zz†)ˢP_{k′,ℓ′}` with `2s + k′ + ℓ′ < q`, `P_{k′,ℓ′}` `h`-monogenic, by the orthogonal Hermitean Fischer
  decomposition (`hermPoly_orthogonal`);
* `integral_buildingBlock_ghcWavelet` — the moments `∫ B†ψ = 0` of the building blocks of degree `< 2p + 1`
  against the mother wavelet `ψ_{2p+1,k,ℓ}^{(1)}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem Polynomial Set
open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))
local notation "V" => CliffordCoordVec (n + n)

/-- The radial factor `(−1)ᵖ(−½)2ᵖp! L_p^N(½r²)` of `H_{2p+1}^{(1)}`, `H_{2p+1}^{(2)}`. -/
private def ghcOddRadial (N p : ℕ) (r : ℝ) : ℝ :=
  (-1) ^ p * (-1 / 2) * (2 ^ p * p.factorial * (generalizedLaguerre (N : ℝ) p).eval (r ^ 2 / 2))

private theorem eval_hTildePoly (N p : ℕ) (u : ℝ) :
    (hTildePoly N p).eval (u : ℂ) = ((2 ^ p * p.factorial * (generalizedLaguerre (N : ℝ) p).eval u : ℝ) : ℂ) := by
  rw [hTildePoly, lagC, eval_mul, eval_C, eval_map, ← Complex.ofRealHom_eq_coe, eval₂_hom]
  simp

/-- **`H_{2p+1,k,ℓ}^{(1)}P = h_p(|ξ|) zP`, `H_{2p+1,k,ℓ}^{(2)}P = h_p(|ξ|) z†P`**, `h_p = ghcOddRadial (n + k + ℓ) p`. -/
private theorem ghcOdd_apply_eq (k ℓ p : ℕ) (P : cliffordSmoothFun (n + n)) (ξ : 𝔼) :
    (𝒮).ghcOdd₁ k ℓ p P ξ = ((ghcOddRadial (n + k + ℓ) p ‖ξ‖ : ℝ) : ℂ) • (𝒮).hz P ξ ∧
      (𝒮).ghcOdd₂ k ℓ p P ξ = ((ghcOddRadial (n + k + ℓ) p ‖ξ‖ : ℝ) : ℂ) • (𝒮).hzDagger P ξ := by
  have key : ∀ T : Module.End ℂ (cliffordSmoothFun (n + n)), IsLeftMulOp T →
      ((((-1 : ℂ) ^ p * (-1 / 2)) • (T * (𝒮).radOp (hTildePoly (n + k + ℓ) p))) P ξ =
        ((ghcOddRadial (n + k + ℓ) p ‖ξ‖ : ℝ) : ℂ) • T P ξ) := by
    intro T hT
    rw [LinearMap.smul_apply, mul_apply_eq_comp, cliffordSmoothFun.smul_apply, hT, radOp_apply_eval,
      cliffordCoordMul_smul_right, ← hT, smul_smul, eval_hTildePoly, ghcOddRadial]
    congr 1
    push_cast
    ring
  exact ⟨key _ isLeftMulOp_hz, key _ isLeftMulOp_hzDagger⟩

/-! ## The radial integral -/

/-- `∫₀^∞ r^{2N+1} F(½r²) dr = 2^N ∫₀^∞ t^N F(t) dt`. -/
private theorem integral_pow_mul_comp_half_sq (N : ℕ) (F : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * N + 1) * F (r ^ 2 / 2) = 2 ^ N * ∫ t in Ioi (0 : ℝ), t ^ N * F t := by
  have h1 := integral_comp_rpow_Ioi (fun y : ℝ => (1 / 2 : ℝ) * (y ^ N * F (y / 2))) (p := 2) two_ne_zero
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ (2 * N + 1) * F (r ^ 2 / 2) =
      ∫ x in Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • ((1 / 2 : ℝ) * ((x ^ (2 : ℝ)) ^ N * F (x ^ (2 : ℝ) / 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [smul_eq_mul, Real.rpow_two, abs_two]
    rw [show (2 : ℝ) - 1 = (1 : ℕ) by norm_num, Real.rpow_natCast, pow_one, ← pow_mul, pow_succ]
    ring
  have h3 := integral_comp_mul_left_Ioi (fun y : ℝ => y ^ N * F (y / 2)) 0 (two_pos (α := ℝ))
  have h4 : ∫ x in Ioi (0 : ℝ), (2 * x) ^ N * F (2 * x / 2) = 2 ^ N * ∫ t in Ioi (0 : ℝ), t ^ N * F t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [mul_pow, mul_div_cancel_left₀ _ two_ne_zero]; ring
  have h5 : ∫ y in Ioi (0 : ℝ), y ^ N * F (y / 2) = 2 * ∫ x in Ioi (0 : ℝ), (2 * x) ^ N * F (2 * x / 2) := by
    rw [h3, mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [h2, h1, integral_const_mul, h5, h4]
  ring

/-- **The Laguerre orthogonality in the radius**: `∫₀^∞ r^{2N+1} e^{−r²/2} h_p(r) h_q(r) dr = 0` for `p ≠ q`. -/
private theorem integral_radial_ghcOddRadial (N : ℕ) {p q : ℕ} (hpq : p ≠ q) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * N + 1) *
      (Real.exp (-r ^ 2 / 2) * ghcOddRadial N p r * ghcOddRadial N q r) = 0 := by
  set c : ℝ := ((-1) ^ p * (-1 / 2) * (2 ^ p * p.factorial)) * ((-1) ^ q * (-1 / 2) * (2 ^ q * q.factorial))
  have h := integral_pow_mul_comp_half_sq N
    (fun t => c * (Real.exp (-t) * (generalizedLaguerre (N : ℝ) p).eval t * (generalizedLaguerre (N : ℝ) q).eval t))
  have hL := integral_laguerre_mul_laguerre (α := (N : ℝ))
    (by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith) p q
  simp only [hpq, ↓reduceIte] at hL
  have e : ∫ r in Ioi (0 : ℝ), r ^ (2 * N + 1) * (Real.exp (-r ^ 2 / 2) * ghcOddRadial N p r * ghcOddRadial N q r) =
      ∫ r in Ioi (0 : ℝ), r ^ (2 * N + 1) * (c * (Real.exp (-(r ^ 2 / 2)) *
        (generalizedLaguerre (N : ℝ) p).eval (r ^ 2 / 2) * (generalizedLaguerre (N : ℝ) q).eval (r ^ 2 / 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [ghcOddRadial, c, neg_div]
    ring
  rw [e, h]
  have e2 : ∫ t in Ioi (0 : ℝ), t ^ N * (c * (Real.exp (-t) * (generalizedLaguerre (N : ℝ) p).eval t *
      (generalizedLaguerre (N : ℝ) q).eval t)) =
      c * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (N : ℝ) * (generalizedLaguerre (N : ℝ) p).eval t *
        (generalizedLaguerre (N : ℝ) q).eval t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Real.rpow_natCast]; ring
  rw [e2, hL, mul_zero, mul_zero]

/-! ## Orthogonality -/

/-- A Gaussian–Laguerre integral of `A†B`, `A`, `B` homogeneous of degree `e ≥ 1` on `ℝ^{2n}`, vanishes for `p ≠ q`. -/
private theorem integral_laguerre_homogeneous_eq_zero (hn : 0 < n) {A B : 𝔼 → V} {e : ℕ}
    (hA : ∀ t : ℝ, 0 < t → ∀ ξ, A (t • ξ) = ((t ^ e : ℝ) : ℂ) • A ξ)
    (hB : ∀ t : ℝ, 0 < t → ∀ ξ, B (t • ξ) = ((t ^ e : ℝ) : ℂ) • B ξ) {N : ℕ} (hN : n + n - 1 + (e + e) = 2 * N + 1)
    {p q : ℕ} (hpq : p ≠ q) :
    ∫ ξ, (Real.exp (-‖ξ‖ ^ 2 / 2) * ghcOddRadial N p ‖ξ‖ * ghcOddRadial N q ‖ξ‖) •
      cliffordCoordMul (cliffordDagger (n + n) (A ξ)) (B ξ) = 0 := by
  set g : ℝ → ℝ := fun r => Real.exp (-r ^ 2 / 2) * ghcOddRadial N p r * ghcOddRadial N q r
  set f : EuclideanPoint (n + n) → V := fun x =>
    cliffordCoordMul (cliffordDagger (n + n) (A ((euclideanSpaceEquiv (n + n)).symm x)))
      (B ((euclideanSpaceEquiv (n + n)).symm x))
  have h1 := integral_euclideanSpaceEquiv (n := n + n) fun x => g (euclideanNorm x) • f x
  have h2 : ∫ ξ : 𝔼, (Real.exp (-‖ξ‖ ^ 2 / 2) * ghcOddRadial N p ‖ξ‖ * ghcOddRadial N q ‖ξ‖) •
        cliffordCoordMul (cliffordDagger (n + n) (A ξ)) (B ξ) =
      ∫ y : 𝔼, g (euclideanNorm (euclideanSpaceEquiv (n + n) y)) • f (euclideanSpaceEquiv (n + n) y) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [g, f, euclideanNorm_euclideanSpaceEquiv, ContinuousLinearEquiv.symm_apply_apply])
  have hf : ∀ ω : unitSphere (n + n), ∀ r : ℝ, 0 < r →
      f (r • euclideanSpaceEquiv (n + n) ω) = r ^ (e + e) • f (euclideanSpaceEquiv (n + n) ω) := by
    intro ω r hr
    simp only [f, map_smul]
    rw [hA r hr, hB r hr, cliffordDagger_smul, Complex.conj_ofReal, cliffordCoordMul_smul_left,
      cliffordCoordMul_smul_right, smul_smul, ← Complex.ofReal_mul, ← pow_add, Complex.coe_smul]
  rw [h2, h1, integral_radial_smul_homogeneous (by omega) g f (e + e) hf, hN]
  simp only [g]
  rw [integral_radial_ghcOddRadial N hpq, zero_smul]

private theorem cliffordDagger_hz_apply (P : cliffordSmoothFun (n + n)) (ξ : 𝔼) :
    cliffordDagger (n + n) ((𝒮).hz P ξ) =
      cliffordCoordMul (cliffordDagger (n + n) (P ξ)) ((𝒮).hzDagger (smoothOneC (n + n)) ξ) := by
  have h1 : smoothOneC (n + n) ξ = coordOf 1 := by
    rw [smoothOneC_apply, show (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) = (1 : ℂ) ⊗ₜ 1 from rfl, coordOf_tmul,
      one_smul]
  rw [isLeftMulOp_hz, cliffordDagger_mul, hz_apply_of_eq h1, hzDagger_apply_of_eq h1, mul_one, mul_one,
    cliffordDagger_coordOf_hvec]

private theorem cliffordDagger_hzDagger_apply (P : cliffordSmoothFun (n + n)) (ξ : 𝔼) :
    cliffordDagger (n + n) ((𝒮).hzDagger P ξ) =
      cliffordCoordMul (cliffordDagger (n + n) (P ξ)) ((𝒮).hz (smoothOneC (n + n)) ξ) := by
  have h1 : smoothOneC (n + n) ξ = coordOf 1 := by
    rw [smoothOneC_apply, show (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) = (1 : ℂ) ⊗ₜ 1 from rfl, coordOf_tmul,
      one_smul]
  rw [isLeftMulOp_hzDagger, cliffordDagger_mul, hz_apply_of_eq h1, hzDagger_apply_of_eq h1, mul_one, mul_one,
    cliffordDagger_coordOf_hvecDagger]

/-- `(zP)†(z†Q) = P†(z†z†Q) = 0` and `(z†P)†(zQ) = 0` at every point. -/
private theorem cliffordCoordMul_dagger_cross (P Q : cliffordSmoothFun (n + n)) (ξ : 𝔼) :
    cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hz P ξ)) ((𝒮).hzDagger Q ξ) = 0 ∧
      cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hzDagger P ξ)) ((𝒮).hz Q ξ) = 0 := by
  constructor
  · rw [cliffordDagger_hz_apply, cliffordCoordMul_assoc, ← isLeftMulOp_hzDagger, ← mul_apply_eq_comp,
      (𝒮).hzDagger_mul_hzDagger, LinearMap.zero_apply, cliffordSmoothFun.zero_apply]
    simp [cliffordCoordMul]
  · rw [cliffordDagger_hzDagger_apply, cliffordCoordMul_assoc, ← isLeftMulOp_hz, ← mul_apply_eq_comp,
      (𝒮).hz_mul_hz, LinearMap.zero_apply, cliffordSmoothFun.zero_apply]
    simp [cliffordCoordMul]

variable {Q₁ Q₂ R₁ R₂ : CliffordPolynomial (n + n)} {k ℓ : ℕ}

private theorem leftMul_realizeC_smul {T : Module.End ℂ (cliffordSmoothFun (n + n))} (hT : IsLeftMulOp T)
    (hT1 : ∀ (r : ℝ) (ξ : 𝔼), T (smoothOneC (n + n)) (r • ξ) = ((r ^ 1 : ℝ) : ℂ) • T (smoothOneC (n + n)) ξ)
    (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ))
    (t : ℝ) (ξ : 𝔼) : T (realizeC Q₁ Q₂) (t • ξ) = ((t ^ (k + ℓ + 1) : ℝ) : ℂ) • T (realizeC Q₁ Q₂) ξ := by
  rw [hT, hT _ ξ, hT1, realizeC_smul hQ₁ hQ₂, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, smul_smul,
    ← Complex.ofReal_mul, ← pow_add, add_comm 1]

/-- **The orthogonality of the odd generalized Hermitean Clifford–Hermite polynomials** [BDeSDeSS07b, p. 723]:
for `n ≥ 1` and `P = Q₁ + iQ₂`, `P̃ = R₁ + iR₂` homogeneous of degree `k + ℓ`,
`∫ e^{−|ξ|²/2}(H_{2p+1,k,ℓ}^{(i)}P)†H_{2q+1,k,ℓ}^{(j)}P̃ dξ = 0` when `i ≠ j` (for all `p`, `q`) or `p ≠ q`. -/
theorem integral_ghcOdd_orthogonal (hn : 0 < n) (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ))
    (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hR₁ : R₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ))
    (hR₂ : R₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (p q : ℕ) :
    (p ≠ q → gaussPair ((𝒮).ghcOdd₁ k ℓ p (realizeC Q₁ Q₂)) ((𝒮).ghcOdd₁ k ℓ q (realizeC R₁ R₂)) = 0) ∧
      (p ≠ q → gaussPair ((𝒮).ghcOdd₂ k ℓ p (realizeC Q₁ Q₂)) ((𝒮).ghcOdd₂ k ℓ q (realizeC R₁ R₂)) = 0) ∧
      gaussPair ((𝒮).ghcOdd₁ k ℓ p (realizeC Q₁ Q₂)) ((𝒮).ghcOdd₂ k ℓ q (realizeC R₁ R₂)) = 0 ∧
      gaussPair ((𝒮).ghcOdd₂ k ℓ p (realizeC Q₁ Q₂)) ((𝒮).ghcOdd₁ k ℓ q (realizeC R₁ R₂)) = 0 := by
  have hN : n + n - 1 + (k + ℓ + 1 + (k + ℓ + 1)) = 2 * (n + k + ℓ) + 1 := by omega
  have hpt : ∀ (A B : 𝔼 → V) (ξ : 𝔼),
      Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordCoordMul (cliffordDagger (n + n)
        (((ghcOddRadial (n + k + ℓ) p ‖ξ‖ : ℝ) : ℂ) • A ξ)) (((ghcOddRadial (n + k + ℓ) q ‖ξ‖ : ℝ) : ℂ) • B ξ) =
      (Real.exp (-‖ξ‖ ^ 2 / 2) * ghcOddRadial (n + k + ℓ) p ‖ξ‖ * ghcOddRadial (n + k + ℓ) q ‖ξ‖) •
        cliffordCoordMul (cliffordDagger (n + n) (A ξ)) (B ξ) := fun A B ξ => by
    rw [cliffordDagger_smul, Complex.conj_ofReal, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, smul_smul,
      ← Complex.ofReal_mul, Complex.coe_smul, smul_smul, mul_assoc]
  refine ⟨fun hpq => ?_, fun hpq => ?_, ?_, ?_⟩
  · simp only [gaussPair, (ghcOdd_apply_eq _ _ _ _ _).1, hpt]
    exact integral_laguerre_homogeneous_eq_zero hn
      (fun t _ ξ => leftMul_realizeC_smul isLeftMulOp_hz hz_smoothOneC_smul hQ₁ hQ₂ t ξ)
      (fun t _ ξ => leftMul_realizeC_smul isLeftMulOp_hz hz_smoothOneC_smul hR₁ hR₂ t ξ) hN hpq
  · simp only [gaussPair, (ghcOdd_apply_eq _ _ _ _ _).2, hpt]
    exact integral_laguerre_homogeneous_eq_zero hn
      (fun t _ ξ => leftMul_realizeC_smul isLeftMulOp_hzDagger hzDagger_smoothOneC_smul hQ₁ hQ₂ t ξ)
      (fun t _ ξ => leftMul_realizeC_smul isLeftMulOp_hzDagger hzDagger_smoothOneC_smul hR₁ hR₂ t ξ) hN hpq
  · simp only [gaussPair, (ghcOdd_apply_eq _ _ _ _ _).1, (ghcOdd_apply_eq _ _ _ _ _).2, hpt,
      (cliffordCoordMul_dagger_cross _ _ _).1, smul_zero, integral_zero]
  · simp only [gaussPair, (ghcOdd_apply_eq _ _ _ _ _).1, (ghcOdd_apply_eq _ _ _ _ _).2, hpt,
      (cliffordCoordMul_dagger_cross _ _ _).2, smul_zero, integral_zero]

/-! ## The building blocks of the polynomials -/

/-- **The building blocks of degree `≤ q`** [BDeSDeSS07b, p. 723]: the sums of `(z†z)ˢP_{k′,ℓ′}`, `(zz†)ˢP_{k′,ℓ′}`
with `2s + k′ + ℓ′ ≤ q` and of `z(z†z)ˢP_{k′,ℓ′}`, `z†(zz†)ˢP_{k′,ℓ′}` with `2s + k′ + ℓ′ < q`, `P_{k′,ℓ′}` an
`h`-monogenic polynomial of degree `(k′, ℓ′)`. -/
def hermBuildingBlocks (n q : ℕ) : Submodule ℂ (HermPoly n) :=
  (⨆ (s : ℕ) (k' : ℕ) (l' : ℕ) (_ : 2 * s + k' + l' ≤ q),
      (hMonPoly (complexEucGens (n + n)) k' l').map (((hermPolyDW n).hzDagger * (hermPolyDW n).hz) ^ s) ⊔
        (hMonPoly (complexEucGens (n + n)) k' l').map (((hermPolyDW n).hz * (hermPolyDW n).hzDagger) ^ s)) ⊔
    ⨆ (s : ℕ) (k' : ℕ) (l' : ℕ) (_ : 2 * s + k' + l' < q),
      (hMonPoly (complexEucGens (n + n)) k' l').map
          ((hermPolyDW n).hz * ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) ^ s) ⊔
        (hMonPoly (complexEucGens (n + n)) k' l').map
          ((hermPolyDW n).hzDagger * ((hermPolyDW n).hz * (hermPolyDW n).hzDagger) ^ s)

/-- An `h`-monogenic piece of negative degree is `0`, otherwise its image lies in the blocks when it does for
natural degrees. -/
private theorem map_mem_hermBuildingBlocks {q : ℕ} {T : Module.End ℂ (HermPoly n)} {a b : ℤ} {v : HermPoly n}
    (hv : v ∈ hMonPoly (complexEucGens (n + n)) a b)
    (h : ∀ k' l' : ℕ, (k' : ℤ) = a → (l' : ℤ) = b → T v ∈ hermBuildingBlocks n q) : T v ∈ hermBuildingBlocks n q := by
  rcases lt_or_ge a 0 with ha | ha
  · have h0 := hMonPoly_le _ a b hv
    rw [hPolyHom_eq_bot_of_neg_left ha, Submodule.mem_bot] at h0
    rw [h0, map_zero]; exact zero_mem _
  rcases lt_or_ge b 0 with hb | hb
  · have h0 := hMonPoly_le _ a b hv
    rw [hPolyHom_eq_bot_of_neg_right hb, Submodule.mem_bot] at h0
    rw [h0, map_zero]; exact zero_mem _
  exact h a.toNat b.toNat (Int.toNat_of_nonneg ha) (Int.toNat_of_nonneg hb)

/-- **Every polynomial of degree `≤ q` in `z`, `z^c` is a sum of building blocks** [BDeSDeSS07b, p. 723], from the
orthogonal Hermitean Fischer decomposition `P_{a,b} = ⨁ₛ (wₛM⁺ + w′ₛM⁺)` (`hermPoly_orthogonal`). -/
theorem hermPoly_le_hermBuildingBlocks (q : ℕ) :
    (⨆ (a : ℕ) (b : ℕ) (_ : a + b ≤ q), hPolyHom _ n (a : ℤ) (b : ℤ)) ≤ hermBuildingBlocks n q := by
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  rw [← (hermPoly_orthogonal (n := n) a b).1]
  refine iSup_le fun s => ?_
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' s
  · refine sup_le ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩ <;> refine map_mem_hermBuildingBlocks hv fun k' l' hk hl => ?_
    · have hd : 2 * t + k' + l' ≤ q := by
        simp only [hzWordDeg, show (2 * t + 1) / 2 = t by omega, show 2 * t / 2 = t by omega] at hk hl; omega
      rw [hzWord_true_two_mul]
      exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem k'
        (Submodule.mem_iSup_of_mem l' (Submodule.mem_iSup_of_mem hd
          (Submodule.mem_sup_right ⟨v, by rw [hk, hl]; exact hv, rfl⟩)))))
    · have hd : 2 * t + k' + l' ≤ q := by
        simp only [hzWordDeg, show (2 * t + 1) / 2 = t by omega, show 2 * t / 2 = t by omega] at hk hl; omega
      rw [hzWord_false_two_mul]
      exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem k'
        (Submodule.mem_iSup_of_mem l' (Submodule.mem_iSup_of_mem hd
          (Submodule.mem_sup_left ⟨v, by rw [hk, hl]; exact hv, rfl⟩)))))
  · refine sup_le ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩ <;> refine map_mem_hermBuildingBlocks hv fun k' l' hk hl => ?_
    · have hd : 2 * t + k' + l' < q := by
        simp only [hzWordDeg, show (2 * t + 1) / 2 = t by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega] at hk hl
        omega
      rw [hzWord_true_two_mul_add_one]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem k'
        (Submodule.mem_iSup_of_mem l' (Submodule.mem_iSup_of_mem hd
          (Submodule.mem_sup_left ⟨v, by rw [hk, hl]; exact hv, rfl⟩)))))
    · have hd : 2 * t + k' + l' < q := by
        simp only [hzWordDeg, show (2 * t + 1) / 2 = t by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega] at hk hl
        omega
      rw [hzWord, hzWord_true_two_mul]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem k'
        (Submodule.mem_iSup_of_mem l' (Submodule.mem_iSup_of_mem hd
          (Submodule.mem_sup_right ⟨v, by rw [hk, hl]; exact hv, rfl⟩)))))

/-! ## The moments of the building blocks -/

private theorem PolyLE.pow_two_step {T : Module.End ℂ (cliffordSmoothFun (n + n))}
    (hT : ∀ {g : cliffordSmoothFun (n + n)} {d : ℕ}, PolyLE g d → PolyLE (T g) (d + 2)) (s : ℕ)
    {g : cliffordSmoothFun (n + n)} {d : ℕ} (hg : PolyLE g d) : PolyLE ((T ^ s) g) (d + 2 * s) := by
  induction s with
  | zero => simpa using hg
  | succ s ih => rw [pow_succ', mul_apply_eq_comp]; exact (hT ih).mono (by omega)

section Moments

variable (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₁m : PolynomialMonogenic Q₁)
  (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₂m : PolynomialMonogenic Q₂)
include hQ₁ hQ₁m hQ₂ hQ₂m

/-- **The moments of the building blocks** [BDeSDeSS07b, p. 723]: for a polynomial `f` of degree `≤ d`,
`∫ B†ψ_{2p+1,k,ℓ}^{(1)} = 0` for `B = (z†z)ˢf`, `(zz†)ˢf` with `2s + d < 2p + 1` and for `B = z(z†z)ˢf`, `z†(zz†)ˢf`
with `2s + 1 + d < 2p + 1`. -/
theorem integral_buildingBlock_ghcWavelet (p s : ℕ) {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : PolyLE f d) :
    (2 * s + d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((((𝒮).hzDagger * (𝒮).hz) ^ s) f x))
      (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0) ∧
    (2 * s + d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((((𝒮).hz * (𝒮).hzDagger) ^ s) f x))
      (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0) ∧
    (2 * s + 1 + d < 2 * p + 1 → ∫ x, cliffordCoordMul
      (cliffordDagger (n + n) (((𝒮).hz * ((𝒮).hzDagger * (𝒮).hz) ^ s) f x)) (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0) ∧
    (2 * s + 1 + d < 2 * p + 1 → ∫ x, cliffordCoordMul
      (cliffordDagger (n + n) (((𝒮).hzDagger * ((𝒮).hz * (𝒮).hzDagger) ^ s) f x)) (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0) := by
  have h1 := PolyLE.pow_two_step (T := (𝒮).hzDagger * (𝒮).hz)
    (fun hg => by rw [mul_apply_eq_comp]; exact (PolyLE.hzDagger (PolyLE.hz hg))) s hf
  have h2 := PolyLE.pow_two_step (T := (𝒮).hz * (𝒮).hzDagger)
    (fun hg => by rw [mul_apply_eq_comp]; exact (PolyLE.hz (PolyLE.hzDagger hg))) s hf
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (integral_ghcWavelet_moments hQ₁ hQ₁m hQ₂ hQ₂m p h1).1 (by omega)
  · exact (integral_ghcWavelet_moments hQ₁ hQ₁m hQ₂ hQ₂m p h2).1 (by omega)
  · rw [mul_apply_eq_comp]
    exact (integral_ghcWavelet_moments hQ₁ hQ₁m hQ₂ hQ₂m p (PolyLE.hz h1)).1 (by omega)
  · rw [mul_apply_eq_comp]
    exact (integral_ghcWavelet_moments hQ₁ hQ₁m hQ₂ hQ₂m p (PolyLE.hzDagger h2)).1 (by omega)

end Moments

end CliffordAnalysis
