/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordJacobiPolynomial
public import CliffordAnalysis.Transform.CliffordGegenbauerCWT
public import CliffordAnalysis.Spherical.GeneralizedCliffordHermiteExpansion
public import CliffordAnalysis.Spherical.Spin.PinSurjective
public import CliffordAnalysis.Euclidean.PlaneGeometricAlgebra

/-!
# The Clifford–Jacobi wavelets

[BDeSS06d, §§4.1–4.2, Remark 4.4]: **the (generalized) Clifford–Jacobi wavelets**

`ψ_{t,β,k}(x) = (1 + |x|²)^β (1 + x) J_{t,β+t,k}(x) P_k(x) = (−1)^t ∂^t((1 + |x|²)^{β+t} (1 + x) P_k(x))`

(`cliffordJacobiWavelet`, `cliffordJacobiWavelet_eq`; `P = 1`, `k = 0` gives `ψ_{t,β}`).  For `β + t + 1 ≠ 0` they are
combinations of two Clifford–Gegenbauer wavelets of [BDeSS04b] (`cliffordJacobiWavelet_eq_gegenbauer`):

`ψ_{t,β,k} = ψ^{G}_{t,k,β} − ψ^{G}_{t+1,k,β}/(2(β + t + 1))`,

since `x(1 + |x|²)^{β+t} P_k = ∂((1 + |x|²)^{β+t+1} P_k)/(2(β + t + 1))`.  So they are `L¹ ∩ L²`-functions, have zero
momentum and vanishing moments, and the orthogonality relations of Theorem 4.2 (and of the preprint's Theorem 6.1)
follow from the orthogonality behind the Clifford–Gegenbauer Propositions.

## Main results

* `integrable_cliffordJacobiWaveletC` — `ψ_{t,β,k} ∈ L¹ ∩ L²` for `2β + t + k + m + 1 < 0`;
* `cliffordIntegral_ι_pow_mul_cliffordJacobiWavelet` — **the vanishing moments** (Proposition 4.3);
* `cliffordIntegral_cliffordJacobiWavelet` — **zero momentum**;
* `cliffordIntegral_jacobi_orthogonal` — **the orthogonality relation** (Theorem 4.2, and Theorem 6.1 of the preprint);
* `cliffordSpinRotate_cliffordJacobiWavelet_radial` — the wavelets `ψ_{t,β}` are `Spin(m)`-invariant.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

variable (m) in
/-- **The (generalized) Clifford–Jacobi wavelet** [BDeSS06d, §4.2, Remark 4.4]
`ψ_{t,β,k}(x) = (1 + |x|²)^β (1 + x) J_{t,β+t,k}(x) P_k(x)`; `P = 1`, `k = 0` gives `ψ_{t,β}`. -/
def cliffordJacobiWavelet (P : CliffordPolynomial m) (k t : ℕ) (β : ℝ) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  gegenbauerWeight β x • ((1 + ιₘ x) * cliffordJacobiVec m k (β + t) t x * cliffordPolynomialRealize m P x)

/-- **`ψ_{t,β,k} = (−1)^t ∂^t((1 + |x|²)^{β+t} (1 + x) P_k)`** [BDeSS06d, p. 193, Remark 4.4]. -/
theorem cliffordJacobiWavelet_eq {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (t : ℕ) (β : ℝ)
    (x : EuclideanPoint m) :
    cliffordJacobiWavelet m M k t β x = (-1 : ℝ) ^ t •
      smoothDirac^[t] (fun y => gegenbauerWeight (β + t) y • ((1 + ιₘ y) * cliffordPolynomialRealize m M y)) x := by
  rw [iterate_smoothDirac_jacobiWeight hM hmono, smul_smul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul, add_sub_cancel_right]
  rfl

/-- **The Clifford–Gegenbauer form** of the wavelets: for `β + t + 1 ≠ 0`,
`ψ_{t,β,k} = ψ^{G}_{t,k,β} − ψ^{G}_{t+1,k,β}/(2(β + t + 1))`. -/
theorem cliffordJacobiWavelet_eq_gegenbauer (P : CliffordPolynomial m) (k t : ℕ) {β : ℝ} (hβ : β + t + 1 ≠ 0)
    (x : EuclideanPoint m) :
    cliffordJacobiWavelet m P k t β x = cliffordGegenbauerWavelet m P k t β x -
      (1 / (2 * (β + t + 1))) • cliffordGegenbauerWavelet m P k (t + 1) β x := by
  have hp := one_add_X_mul_jacobiVector_eq_gegenbauer ((m : ℝ) + 2 * k) (γ := β + t) hβ t
  have he : (1 + ιₘ x) * cliffordJacobiVec m k (β + t) t x =
      cliffordGegenbauerVec m k (β + t) t x - (1 / (2 * (β + t + 1))) • cliffordGegenbauerVec m k (β + t + 1) (t + 1) x := by
    have := congrArg (Polynomial.aeval (ιₘ x)) hp
    simp only [map_mul, map_sub, map_add, map_one, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul] at this
    simp only [cliffordJacobiVec, cliffordGegenbauerVec]
    exact this
  rw [cliffordJacobiWavelet, he, cliffordGegenbauerWavelet, cliffordGegenbauerWavelet,
    show β + ((t + 1 : ℕ) : ℝ) = β + t + 1 by push_cast; ring, sub_mul, smul_mul_assoc, smul_sub, smul_comm]

/-! ## `L¹ ∩ L²` -/

theorem cliffordCFun_sub_smul (F G : EuclideanPoint m → EuclideanCliffordAlgebra m) (c : ℝ) :
    cliffordCFun (fun x => F x - c • G x) = cliffordCFun F - (c : ℂ) • cliffordCFun G := by
  funext y
  simp only [cliffordCFun_apply, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, Complex.coe_smul]

/-- Under the standing assumption `2t < −2β − m − k`, `m ≥ 2`, the exponent `β + t + 1` is negative. -/
theorem add_add_one_neg {m k t : ℕ} (hm : 2 ≤ m) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k) : β + t + 1 < 0 := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  linarith

/-- **The Clifford–Jacobi wavelets are `L¹ ∩ L²`-functions** [BDeSS06d, p. 193], for `0 < t < (−2β − m − k)/2`,
`m ≥ 2`. -/
theorem integrable_cliffordJacobiWaveletC (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k) :
    Integrable (cliffordCFun (cliffordJacobiWavelet m P k t β)) ∧
      MemLp (cliffordCFun (cliffordJacobiWavelet m P k t β)) 2 := by
  have hβ : β + t + 1 ≠ 0 := (add_add_one_neg hm htβ).ne
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h : 2 * β + t + k + m + 1 < 0 := by linarith
  have e : cliffordJacobiWavelet m P k t β = fun x => cliffordGegenbauerWavelet m P k t β x -
      (1 / (2 * (β + t + 1))) • cliffordGegenbauerWavelet m P k (t + 1) β x :=
    funext (cliffordJacobiWavelet_eq_gegenbauer P k t hβ)
  have h1 := integrable_cliffordGegenbauerWaveletC hP (t := t) (α := β) (by linarith)
  have h2 := integrable_cliffordGegenbauerWaveletC hP (t := t + 1) (α := β) (by push_cast; linarith)
  rw [e, cliffordCFun_sub_smul]
  exact ⟨h1.1.sub (h2.1.smul _), h1.2.sub (h2.2.const_smul _)⟩

/-! ## Integrability and the moments -/

/-- `(1 + |x|²)^γ R(x)` is integrable (in coordinates) for `γ ≤ 0`, `R` of growth `e`, `2γ + e + m < 0`. -/
theorem integrable_coords_gegenbauerWeight_smul_realize {γ e : ℝ} (hγ : γ ≤ 0) {R : CliffordPolynomial m}
    (hR : RealizeGrowth m e R) (h : 2 * γ + e + m < 0) :
    Integrable fun x => 𝔈 (gegenbauerWeight γ x • cliffordPolynomialRealize m R x) := by
  obtain ⟨C, hC⟩ := norm_gegenbauerWeight_smul_le hγ hR
  refine ((integrable_one_add_norm_rpow_euclideanPoint (m := m) (r := -(2 * γ + e)) (by linarith)).const_mul C).mono'
    ?_ (Eventually.of_forall fun x => ?_)
  · exact (ContDiff.continuous (cliffordSmooth_gegenbauerWeight_smul_realize γ R)).aestronglyMeasurable
  · rw [neg_neg]; exact (hC x).1

/-- The wavelet as a weighted Clifford polynomial: `ψ_{t,β,k} = (1 + |x|²)^β R(x)` with `R = ((1 + X)J) P_k`. -/
theorem cliffordJacobiWavelet_eq_realize (P : CliffordPolynomial m) (k t : ℕ) (β : ℝ) (x : EuclideanPoint m) :
    cliffordJacobiWavelet m P k t β x = gegenbauerWeight β x •
      cliffordPolynomialRealize m (vecPolyAct ((1 + X) * jacobiVector ((m : ℝ) + 2 * k) (β + t) t) P) x := by
  rw [cliffordJacobiWavelet, realize_vecPolyAct_one_add_X_mul_jacobi]

/-- The pieces of the moments: `x^j ψ^{G}_{n,k,β}` is integrable for `j + 2β + n + k + m < 0`. -/
theorem integrable_coords_ι_pow_mul_cliffordGegenbauerWavelet {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {j n : ℕ} {β : ℝ} (h : (j : ℝ) + 2 * β + n + k + m < 0) :
    Integrable fun x => 𝔈 (ιₘ x ^ j * cliffordGegenbauerWavelet m P k n β x) := by
  have hβ : β ≤ 0 := by
    have : (0 : ℝ) ≤ j + n + k + m := by positivity
    linarith
  have e : (fun x => ιₘ x ^ j * cliffordGegenbauerWavelet m P k n β x) = fun x => gegenbauerWeight β x •
      cliffordPolynomialRealize m (vecPolyAct (X ^ j * gegenbauerVector ((m : ℝ) + 2 * k) (β + n) n) P) x := by
    funext x
    rw [cliffordGegenbauerWavelet, mul_smul_comm, cliffordPolynomialRealize_vecPolyAct, map_mul, map_pow, aeval_X,
      mul_assoc]
    rfl
  have e' : (fun x => 𝔈 (ιₘ x ^ j * cliffordGegenbauerWavelet m P k n β x)) = fun x => 𝔈 (gegenbauerWeight β x •
      cliffordPolynomialRealize m (vecPolyAct (X ^ j * gegenbauerVector ((m : ℝ) + 2 * k) (β + n) n) P) x) := by
    funext x; exact congrArg 𝔈 (congrFun e x)
  rw [e']
  refine integrable_coords_gegenbauerWeight_smul_realize hβ (e := (j + n : ℕ) + k)
    (realizeGrowth_vecPolyAct hP ((natDegree_mul_le).trans ?_)) (by push_cast; linarith)
  have := natDegree_gegenbauerVector_le ((m : ℝ) + 2 * k) (β + n) n
  have : (X ^ j : ℝ[X]).natDegree ≤ j := natDegree_pow_le.trans (by simp)
  omega

/-- **The vanishing moments** [BDeSS06d, Proposition 4.3, and the preprint's Proposition 6.1]:
`∫ xʲ ψ_{t,β,k}(x) dV(x) = 0` for `0 ≤ j < −m − t − 2β − k − 1` and `j < t`. -/
theorem cliffordIntegral_ι_pow_mul_cliffordJacobiWavelet (hm : 2 ≤ m) {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) {j t : ℕ} (hjt : j < t)
    {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m - k) (hj : (j : ℝ) < -m - t - 2 * β - k - 1) :
    cliffordIntegral (fun x => ιₘ x ^ j * cliffordJacobiWavelet m M k t β x) = 0 := by
  have hm0 : 0 < m := by omega
  have hβ : β + t + 1 ≠ 0 := (add_add_one_neg hm htβ).ne
  simp only [cliffordJacobiWavelet_eq_gegenbauer M k t hβ, mul_sub, mul_smul_comm]
  have i1 := integrable_coords_ι_pow_mul_cliffordGegenbauerWavelet hM (j := j) (n := t) (β := β) (by linarith)
  have i2 : Integrable fun x => (1 / (2 * (β + t + 1))) •
      𝔈 (ιₘ x ^ j * cliffordGegenbauerWavelet m M k (t + 1) β x) :=
    (integrable_coords_ι_pow_mul_cliffordGegenbauerWavelet hM (j := j) (n := t + 1) (β := β)
      (by push_cast; linarith)).smul (1 / (2 * (β + t + 1)))
  have hsub : cliffordIntegral (fun x => ιₘ x ^ j * cliffordGegenbauerWavelet m M k t β x -
      (1 / (2 * (β + t + 1))) • (ιₘ x ^ j * cliffordGegenbauerWavelet m M k (t + 1) β x)) =
      cliffordIntegral (fun x => ιₘ x ^ j * cliffordGegenbauerWavelet m M k t β x) -
        (1 / (2 * (β + t + 1))) • cliffordIntegral (fun x => ιₘ x ^ j * cliffordGegenbauerWavelet m M k (t + 1) β x) := by
    rw [← cliffordIntegral_real_smul, cliffordIntegral, cliffordIntegral, cliffordIntegral, ← map_sub,
      ← integral_sub i1 (by simpa only [map_smul] using i2)]
    simp only [map_sub, map_smul]
  rw [hsub, cliffordIntegral_ι_pow_mul_cliffordGegenbauerWavelet hm0 hM hmono hjt (by linarith),
    cliffordIntegral_ι_pow_mul_cliffordGegenbauerWavelet hm0 hM hmono (Nat.lt_succ_of_lt hjt) (by push_cast; linarith),
    smul_zero, sub_zero]

/-- **Zero momentum** [BDeSS06d, §4.2, Remark 4.4]: `∫ ψ_{t,β,k} = 0` for `0 < t < (−2β − m − k)/2`. -/
theorem cliffordIntegral_cliffordJacobiWavelet (hm : 2 ≤ m) {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) {t : ℕ} (ht : 0 < t)
    {β : ℝ} (htβ : (t : ℝ) < (-2 * β - m - k) / 2) :
    cliffordIntegral (cliffordJacobiWavelet m M k t β) = 0 := by
  have h := cliffordIntegral_ι_pow_mul_cliffordJacobiWavelet hm hM hmono ht (j := 0) (β := β) (by linarith)
    (by have : (1 : ℝ) ≤ t := by exact_mod_cast ht
        push_cast; linarith)
  simpa using h

/-- A product of smooth functions of growth `(1 + |x|)^a` and `(1 + |x|)^b` is integrable for `a + b + m < 0`. -/
theorem integrable_coords_mul_of_le {A B : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hA : CliffordSmooth A) (hB : CliffordSmooth B) {a b C D : ℝ}
    (hAb : ∀ x, ‖𝔈 (A x)‖ ≤ C * (1 + ‖x‖) ^ a) (hBb : ∀ x, ‖𝔈 (B x)‖ ≤ D * (1 + ‖x‖) ^ b) (h : a + b + m < 0) :
    Integrable fun x => 𝔈 (A x * B x) := by
  have hint : Integrable fun x : EuclideanPoint m => (1 + ‖x‖) ^ (a + b) := by
    have := integrable_one_add_norm_rpow_euclideanPoint (m := m) (r := -(a + b)) (by linarith)
    simpa using this
  refine (hint.const_mul (‖cliffordMulCoord m‖ * C * D)).mono'
    (ContDiff.continuous (hA.mul hB)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h1 := norm_euclideanCliffordCoordinateEquiv_mul_le (A x) (B x)
  have hC : 0 ≤ C := by have h0 := (norm_nonneg _).trans (hAb 0); simpa using h0
  calc ‖𝔈 (A x * B x)‖ ≤ ‖cliffordMulCoord m‖ * ‖𝔈 (A x)‖ * ‖𝔈 (B x)‖ := h1
    _ ≤ ‖cliffordMulCoord m‖ * (C * (1 + ‖x‖) ^ a) * (D * (1 + ‖x‖) ^ b) := by gcongr; exact hAb x; exact hBb x
    _ = ‖cliffordMulCoord m‖ * C * D * ((1 + ‖x‖) ^ a * (1 + ‖x‖) ^ b) := by ring
    _ = ‖cliffordMulCoord m‖ * C * D * (1 + ‖x‖) ^ (a + b) := by
      rw [← Real.rpow_add (by linarith [one_le_one_add_norm x])]

/-! ## The orthogonality relation -/

/-- **The orthogonality relation** [BDeSS06d, Theorem 4.2, and the preprint's Theorem 6.1]: for `ℓ < t` and
`2t < −2β − m − k₁ − k₂`, `∫ P̄_{k₁}(x) J̄_{ℓ,β+ℓ,k₁}(x) (1 + |x|²)^β (1 + x) J_{t,β+t,k₂}(x) P_{k₂}(x) dV(x) = 0`. -/
theorem cliffordIntegral_jacobi_orthogonal (hm : 2 ≤ m) {k₁ k₂ : ℕ} {P₁ P₂ : CliffordPolynomial m}
    (hP₁ : P₁ ∈ homogeneousCliffordSubmodule m k₁) (hP₁m : PolynomialMonogenic P₁)
    (hP₂ : P₂ ∈ homogeneousCliffordSubmodule m k₂) (hP₂m : PolynomialMonogenic P₂) {ℓ t : ℕ} (hℓt : ℓ < t)
    {β : ℝ} (hβ : 2 * (t : ℝ) < -2 * β - m - k₁ - k₂) :
    cliffordIntegral (fun x => cliffordConj (cliffordPolynomialRealize m P₁ x) *
      cliffordConj (cliffordJacobiVec m k₁ (β + ℓ) ℓ x) * cliffordJacobiWavelet m P₂ k₂ t β x) = 0 := by
  have hℓ : (ℓ : ℝ) + 1 ≤ t := by exact_mod_cast hℓt
  have hk : (0 : ℝ) ≤ k₁ := k₁.cast_nonneg
  have hm0 : 0 < m := by omega
  have hβ1 : β + t + 1 ≠ 0 := (add_add_one_neg (k := k₁ + k₂) hm (by push_cast; linarith)).ne
  set p := jacobiVector ((m : ℝ) + 2 * k₁) (β + ℓ) ℓ
  have hp : p.natDegree ≤ ℓ := natDegree_jacobiVector_le _ _ _
  have hA : ∀ x, cliffordConj (cliffordPolynomialRealize m P₁ x) * cliffordConj (cliffordJacobiVec m k₁ (β + ℓ) ℓ x) =
      cliffordConj (cliffordPolynomialRealize m (vecPolyAct p P₁) x) := fun x => by
    rw [cliffordPolynomialRealize_vecPolyAct, cliffordConj_mul]; rfl
  -- the two Clifford–Gegenbauer pieces
  have hG : ∀ n : ℕ, ∀ x, cliffordConj (cliffordPolynomialRealize m (vecPolyAct p P₁) x) *
      cliffordGegenbauerWavelet m P₂ k₂ n β x = (-1 : ℝ) ^ n • (cliffordConj (cliffordPolynomialRealize m (vecPolyAct p P₁) x) *
        smoothDirac^[n] (fun y => gegenbauerWeight (β + n) y • cliffordPolynomialRealize m P₂ y) x) := fun n x => by
    rw [cliffordGegenbauerWavelet_eq hP₂ hP₂m, mul_smul_comm]
  have z1 := cliffordIntegral_conj_vecPolyAct_mul_iterate_smoothDirac_eq_zero hm0 hP₁ hP₁m hP₂ hP₂m (β + t) t ℓ hℓt
    (by linarith) p hp
  have z2 := cliffordIntegral_conj_vecPolyAct_mul_iterate_smoothDirac_eq_zero hm0 hP₁ hP₁m hP₂ hP₂m (β + (t + 1 : ℕ))
    (t + 1) ℓ (by omega) (by push_cast; linarith) p hp
  have i : ∀ n : ℕ, (ℓ : ℝ) + k₁ + 2 * β + n + k₂ + m < 0 → Integrable fun x =>
      𝔈 (cliffordConj (cliffordPolynomialRealize m (vecPolyAct p P₁) x) * cliffordGegenbauerWavelet m P₂ k₂ n β x) := by
    intro n hn
    have hβ0 : β ≤ 0 := by
      have : (0 : ℝ) ≤ ℓ + k₁ + n + k₂ + m := by positivity
      linarith
    obtain ⟨Cc, hCc0, hCc⟩ := exists_norm_cliffordConj_le (m := m)
    obtain ⟨C₂, hC₂0, hC₂⟩ := realizeGrowth_vecPolyAct hP₁ hp
    have hR := realizeGrowth_vecPolyAct hP₂ (natDegree_gegenbauerVector_le ((m : ℝ) + 2 * k₂) (β + n) n)
    obtain ⟨C₁, hC₁⟩ := norm_gegenbauerWeight_smul_le hβ0 hR
    have hG' : cliffordGegenbauerWavelet m P₂ k₂ n β = fun y => gegenbauerWeight β y •
        cliffordPolynomialRealize m (vecPolyAct (gegenbauerVector ((m : ℝ) + 2 * k₂) (β + n) n) P₂) y := by
      funext y; rw [cliffordGegenbauerWavelet, cliffordPolynomialRealize_vecPolyAct_gegenbauer]
    rw [hG']
    refine integrable_coords_mul_of_le (cliffordSmooth_cliffordConj_realize _)
      (cliffordSmooth_gegenbauerWeight_smul_realize _ _)
      (a := (ℓ : ℝ) + k₁) (C := Cc * C₂) (fun x => (hCc _).trans ?_) (fun x => (hC₁ x).1) (by linarith)
    rw [mul_assoc]; gcongr; exact (hC₂ x).1
  have e : ∀ x, cliffordConj (cliffordPolynomialRealize m P₁ x) * cliffordConj (cliffordJacobiVec m k₁ (β + ℓ) ℓ x) *
      cliffordJacobiWavelet m P₂ k₂ t β x =
        cliffordConj (cliffordPolynomialRealize m (vecPolyAct p P₁) x) * cliffordGegenbauerWavelet m P₂ k₂ t β x -
          (1 / (2 * (β + t + 1))) • (cliffordConj (cliffordPolynomialRealize m (vecPolyAct p P₁) x) *
            cliffordGegenbauerWavelet m P₂ k₂ (t + 1) β x) := fun x => by
    rw [hA, cliffordJacobiWavelet_eq_gegenbauer P₂ k₂ t hβ1, mul_sub, mul_smul_comm]
  simp only [e]
  have i1 := i t (by linarith)
  have i2 : Integrable fun x => (1 / (2 * (β + t + 1))) • 𝔈 (cliffordConj (cliffordPolynomialRealize m
      (vecPolyAct p P₁) x) * cliffordGegenbauerWavelet m P₂ k₂ (t + 1) β x) :=
    (i (t + 1) (by push_cast; linarith)).smul (1 / (2 * (β + t + 1)))
  rw [cliffordIntegral, ← map_zero (𝔈).symm]
  congr 1
  simp only [map_sub, map_smul]
  rw [integral_sub i1 (by simpa only [map_smul] using i2), integral_smul]
  have j1 : ∫ x, 𝔈 (cliffordConj (cliffordPolynomialRealize m (vecPolyAct p P₁) x) *
      cliffordGegenbauerWavelet m P₂ k₂ t β x) = 0 := by
    simp only [hG t, map_smul, integral_smul]
    have := congrArg 𝔈 z1
    rw [cliffordIntegral, LinearEquiv.apply_symm_apply, map_zero] at this
    rw [show β + (t : ℝ) = β + t from rfl, this, smul_zero]
  have j2 : ∫ x, 𝔈 (cliffordConj (cliffordPolynomialRealize m (vecPolyAct p P₁) x) *
      cliffordGegenbauerWavelet m P₂ k₂ (t + 1) β x) = 0 := by
    simp only [hG (t + 1), map_smul, integral_smul]
    have := congrArg 𝔈 z2
    rw [cliffordIntegral, LinearEquiv.apply_symm_apply, map_zero] at this
    rw [this, smul_zero]
  rw [j1, j2, smul_zero, sub_zero]

/-! ## `Spin(m)`-invariance -/

theorem cliffordJacobiWavelet_radial_eq_aeval (t : ℕ) (β : ℝ) (x : EuclideanPoint m) :
    cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β x =
      gegenbauerWeight β x • Polynomial.aeval (ιₘ x) ((1 + X) * jacobiVector ((m : ℝ) + 2 * (0 : ℕ)) (β + t) t) := by
  simp [cliffordJacobiWavelet, cliffordJacobiVec, cliffordPolynomialRealize_ofClifford_one]

/-- `ψ_{t,β}(s x s̄) = s ψ_{t,β}(x) s̄`. -/
theorem cliffordJacobiWavelet_radial_spinSandwich (t : ℕ) (β : ℝ) (s : Spin) (x : E) :
    cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β (WithLp.ofLp (spinSandwich s x)) =
      (s : EuclideanCliffordAlgebra m) * cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β
        (WithLp.ofLp x) * star (s : EuclideanCliffordAlgebra m) := by
  rw [cliffordJacobiWavelet_radial_eq_aeval, cliffordJacobiWavelet_radial_eq_aeval, aeval_ι_spinSandwich]
  simp only [gegenbauerWeight, euclideanNormSq_spinSandwich, mul_smul_comm, smul_mul_assoc]

/-- **The Clifford–Jacobi wavelets are `Spin(m)`-invariant** [BDeSS06d, p. 193]: `s ψ_{t,β}(s̄ x s) s̄ = ψ_{t,β}(x)`. -/
theorem cliffordSpinRotate_cliffordJacobiWavelet_radial (t : ℕ) (β : ℝ) (s : Spin) :
    cliffordSpinRotate s (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) =
      cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β) := by
  funext y
  rw [cliffordSpinRotate, cliffordCFun_apply, cliffordSpinConj_cliffordC, cliffordCFun_apply]
  congr 1
  obtain ⟨x, rfl⟩ : ∃ x, y = spinSandwich s x := ⟨(spinSandwich s).symm y, by simp⟩
  rw [LinearIsometryEquiv.symm_apply_apply, cliffordJacobiWavelet_radial_spinSandwich]

/-! ## The generalized wavelets are not `Spin(m)`-invariant -/

/-- The element `e₁e₂` of `Spin(2)`. -/
def spinE12 : spinGroup (euclideanQuadraticForm 2) :=
  ⟨euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1, by
    have := list_prod_map_ι_mem_spinGroup (n := 2) (w := [standardBasisVector 0, standardBasisVector 1])
      (by simp) (by simp [standardBasisVector, Fin.sum_univ_two])
    simpa [euclideanCliffordGenerator] using this⟩

/-- `s e₂ s̄ = −e₂` for `s = e₁e₂`. -/
theorem spinE12_mul_generator_mul_star :
    (spinE12 : EuclideanCliffordAlgebra 2) * euclideanCliffordGenerator 1 * star (spinE12 : EuclideanCliffordAlgebra 2) =
      -euclideanCliffordGenerator 1 := by
  have hs : star (euclideanCliffordGenerator (n := 2) 0 * euclideanCliffordGenerator 1) =
      euclideanCliffordGenerator 1 * euclideanCliffordGenerator 0 := by
    simp [euclideanCliffordGenerator, CliffordAlgebra.star_ι]
  change euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1 * euclideanCliffordGenerator 1 *
    star (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) = _
  rw [hs]
  calc euclideanCliffordGenerator (n := 2) 0 * euclideanCliffordGenerator 1 * euclideanCliffordGenerator 1 *
        (euclideanCliffordGenerator 1 * euclideanCliffordGenerator 0)
      = euclideanCliffordGenerator 0 * (euclideanCliffordGenerator 1 * euclideanCliffordGenerator 1) *
        (euclideanCliffordGenerator 1 * euclideanCliffordGenerator 0) := by noncomm_ring
    _ = -(euclideanCliffordGenerator 0 * (euclideanCliffordGenerator 1 * euclideanCliffordGenerator 0)) := by
        rw [euclideanCliffordGenerator_sq]; noncomm_ring
    _ = euclideanCliffordGenerator 0 * euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1 := by
        rw [CliffordAnalysis.gen_one_mul_zero]; noncomm_ring
    _ = -euclideanCliffordGenerator 1 := by rw [euclideanCliffordGenerator_sq]; noncomm_ring

/-- The plane variable `x₂ + x₁e₁e₂` of `ℝ²` is `−e₂x`. -/
theorem realize_planeVarPolynomial_two (x : EuclideanPoint 2) :
    cliffordPolynomialRealize 2 (planeVarPolynomial 0 1) x =
      -(euclideanCliffordGenerator 1 * CliffordAlgebra.ι (euclideanQuadraticForm 2) x) := by
  rw [cliffordPolynomialRealize_planeVarPolynomial, ι_eq_sum_smul_generator, Fin.sum_univ_two]
  change _ = -(euclideanCliffordGenerator 1 * (x 0 • euclideanCliffordGenerator 0 + x 1 • euclideanCliffordGenerator 1))
  rw [mul_add, mul_smul_comm, mul_smul_comm, CliffordAnalysis.gen_one_mul_zero, euclideanCliffordGenerator_sq]
  module

/-- `ψ_{1,−3,1}` for `P₁ = x₂ + x₁e₁e₂` in `ℝ²`: `−4(1 + |x|²)^{−3}(1 + x)e₂x`. -/
theorem cliffordJacobiWavelet_planeVar_two (x : EuclideanPoint 2) :
    cliffordJacobiWavelet 2 (planeVarPolynomial 0 1) 1 1 (-3) x =
      (gegenbauerWeight (-3) x * 4) • -((1 + CliffordAlgebra.ι (euclideanQuadraticForm 2) x) *
        (euclideanCliffordGenerator 1 * CliffordAlgebra.ι (euclideanQuadraticForm 2) x)) := by
  rw [cliffordJacobiWavelet, cliffordJacobiVec, realize_planeVarPolynomial_two,
    show ((2 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ) = 4 by norm_num, show (-3 : ℝ) + ((1 : ℕ) : ℝ) = -2 by norm_num,
    jacobiVector_one]
  simp only [map_sub, aeval_C, aeval_X, map_mul, Algebra.algebraMap_eq_smul_one]
  norm_num
  rw [mul_smul, ← smul_add, smul_mul_assoc]

/-- **The generalized Clifford–Jacobi wavelets are not `Spin(m)`-invariant** [BDeSS06d, Remark 4.4]: for `m = 2`,
`k = 1`, `P₁ = x₂ + x₁e₁e₂`, `t = 1`, `β = −3` (so that `0 < t < (−2β − m − k)/2`) and `s = e₁e₂`,
`s ψ(s̄ x s) s̄ ≠ ψ(x)`. -/
theorem cliffordSpinRotate_cliffordJacobiWavelet_planeVar_ne :
    cliffordSpinRotate spinE12 (cliffordCFun (cliffordJacobiWavelet 2 (planeVarPolynomial 0 1) 1 1 (-3))) ≠
      cliffordCFun (cliffordJacobiWavelet 2 (planeVarPolynomial 0 1) 1 1 (-3)) := by
  intro h
  set s : EuclideanCliffordAlgebra 2 := ((spinE12 : spinGroup (euclideanQuadraticForm 2)) : EuclideanCliffordAlgebra 2)
  set x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set v : EuclideanPoint 2 := WithLp.ofLp (spinSandwich spinE12 x)
  set X := CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp x)
  set z := CliffordAlgebra.ι (euclideanQuadraticForm 2) v
  have hss : star s * s = 1 := spinGroup.star_mul_self_of_mem spinE12.2
  have hss' : s * star s = 1 := spinGroup.mul_star_self_of_mem spinE12.2
  have hz : z = s * X * star s := by simpa using aeval_ι_spinSandwich (m := 2) Polynomial.X spinE12 x
  have hmul : ∀ a b : EuclideanCliffordAlgebra 2, s * a * star s * (s * b * star s) = s * (a * b) * star s :=
    fun a b => by
      calc _ = s * a * (star s * s) * b * star s := by noncomm_ring
        _ = _ := by rw [hss, mul_one, mul_assoc s a b]
  have hconj : s * ((1 + X) * (euclideanCliffordGenerator 1 * X)) * star s =
      -((1 + z) * (euclideanCliffordGenerator 1 * z)) := by
    rw [← hmul (1 + X) (euclideanCliffordGenerator 1 * X), ← hmul (euclideanCliffordGenerator 1) X,
      spinE12_mul_generator_mul_star, mul_add, add_mul, mul_one, hss', ← hz]
    noncomm_ring
  have h1 := congrFun h (spinSandwich spinE12 x)
  rw [cliffordSpinRotate, LinearIsometryEquiv.symm_apply_apply, cliffordCFun_apply, cliffordSpinConj_cliffordC,
    cliffordCFun_apply] at h1
  have h2 := cliffordC_injective h1
  rw [cliffordJacobiWavelet_planeVar_two, cliffordJacobiWavelet_planeVar_two,
    show gegenbauerWeight (-3) v = gegenbauerWeight (-3) (WithLp.ofLp x) by
      simp only [gegenbauerWeight, v, euclideanNormSq_spinSandwich], mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul,
    hconj, neg_neg] at h2
  have hc : gegenbauerWeight (-3) (WithLp.ofLp x) * 4 ≠ 0 := (mul_pos (gegenbauerWeight_pos _ _) (by norm_num)).ne'
  have h4 : (1 + z) * (euclideanCliffordGenerator 1 * z) = 0 := by
    have h5 := smul_right_injective (EuclideanCliffordAlgebra 2) hc h2
    have h6 : (2 : ℝ) • ((1 + z) * (euclideanCliffordGenerator 1 * z)) = 0 := by
      rw [two_smul]; nth_rewrite 2 [h5]; exact add_neg_cancel _
    exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
  have hzz : z * z = (-euclideanNormSq v) • (1 : EuclideanCliffordAlgebra 2) := ι_mul_ι_self v
  have h7 : (1 + euclideanNormSq v) • (euclideanCliffordGenerator 1 * z) = 0 := by
    have h8 : (1 - z) * (1 + z) = (1 + euclideanNormSq v) • (1 : EuclideanCliffordAlgebra 2) := by
      calc (1 - z) * (1 + z) = 1 - z * z := by noncomm_ring
        _ = _ := by rw [hzz]; module
    have := congrArg ((1 - z) * ·) h4
    simp only [mul_zero, ← mul_assoc] at this
    rwa [h8, smul_mul_assoc, one_mul, smul_mul_assoc] at this
  have h9 : euclideanCliffordGenerator 1 * z = 0 :=
    (smul_eq_zero.1 h7).resolve_left (one_add_euclideanNormSq_pos v).ne'
  have h10 : z = 0 := by
    have := congrArg (euclideanCliffordGenerator 1 * ·) h9
    simpa only [mul_zero, ← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul, neg_eq_zero] using this
  have h11 : euclideanNormSq v = 1 := by
    rw [euclideanNormSq_spinSandwich, ← norm_sq_eq_euclideanNormSq_ofLp]
    simp [x]
  rw [h10, mul_zero, h11, eq_comm, smul_eq_zero] at hzz
  rcases hzz with h | h
  · norm_num at h
  · exact one_ne_zero h

end CliffordAnalysis
