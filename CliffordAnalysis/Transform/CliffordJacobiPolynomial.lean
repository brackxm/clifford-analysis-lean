/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordGegenbauerWavelet
public import ClassicalAnalysis.SpecialFunctions.JacobiVectorPolynomial

/-!
# The special Clifford–Jacobi polynomials

[BDeSS06d, §4.1, Remark 4.4]: for `α = β + 1` the Clifford–Jacobi weight is
`(1 + x)^{β+1}(1 − x)^β = (1 + x)(1 + |x|²)^β`, and with `P_k` a spherical monogenic of degree `k`

`∂^ℓ((1 + |x|²)^β (1 + x) P_k(x)) = (−1)^ℓ (1 + |x|²)^{β−ℓ} (1 + x) J_{ℓ,β,k}(x) P_k(x)`

with **the (generalized) special Clifford–Jacobi polynomials** `J_{ℓ,β,k}(x) = j(x)`,
`j = jacobiVector (m + 2k) β ℓ` (`cliffordJacobiVec`), real polynomials in the vector variable.  The paper prints
this display without the sign `(−1)^ℓ`; its CK series, recurrence, `J₁`–`J₃` and Rodrigues formula carry the sign
correctly.

* `iterate_neg_smoothDirac_gegenbauerWeight_vecPolyAct` — `(−∂)^ℓ((1 + |x|²)^γ p(x) P_k) = (1 + |x|²)^{γ−ℓ} p_ℓ(x) P_k`
  for every real polynomial `p`, with the weighted sequence `p_ℓ` of `JacobiVectorPolynomial.lean`;
* `iterate_smoothDirac_jacobiWeight` — the display above; `cliffordJacobiVec_mul_eq_rodrigues` — **the
  Rodrigues formula** `J_ℓ P_k = (−1)^ℓ (1 + |x|²)^{ℓ−β} (1 + x)^{−1} ∂^ℓ((1 + x)(1 + |x|²)^β P_k)`;
* `cliffordJacobiVec_succ`, `cliffordJacobiVec_mul_succ` — **the recurrence relations**
  `J_{ℓ+1} = 2(ℓ − β) x J_ℓ + (x − 1) ∂((1 + x) J_ℓ)` and `J_{ℓ+1} P_k = 2(ℓ − β) x J_ℓ P_k + (x − 1) ∂(J_ℓ (1 + x) P_k)`;
* `exists_jacobi_ckExtension` — the CK extension and its series
  `∑_ℓ x₀^ℓ/ℓ! (1 + |x|²)^{β−ℓ} (1 + x) J_{ℓ,β,k}(x) P_k(x)`;
* `exists_jacobi_pow_rodrigues` — [BDeSS06d, Remark 4.1], the weight `(1 + x)^n (1 + |x|²)^β`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## The weighted sequence on Clifford polynomials -/

/-- **One step**: `−∂((1 + |x|²)^γ p(x) P_k) = (1 + |x|²)^{γ−1} (−2γ X p − (1 − X²) D_μ p)(x) P_k`. -/
theorem neg_smoothDirac_gegenbauerWeight_vecPolyAct {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (γ : ℝ) (p : ℝ[X]) :
    (fun y => -smoothDirac (fun z => gegenbauerWeight γ z • cliffordPolynomialRealize m (vecPolyAct p M) z) y) =
      fun y => gegenbauerWeight (γ - 1) y • cliffordPolynomialRealize m
        (vecPolyAct (-(C (2 * γ) * X * p) - (1 - X ^ 2) * vectorDirac ((m : ℝ) + 2 * k) p) M) y := by
  funext y
  rw [smoothDirac_gegenbauerWeight_smul_realize, polynomialDirac_vecPolyAct hM hmono, vecPolyAct_sub, vecPolyAct_neg,
    mul_assoc, vecPolyAct_C_mul, vecPolyAct_X_mul, sub_mul, one_mul, vecPolyAct_sub,
    show (X : ℝ[X]) ^ 2 * vectorDirac ((m : ℝ) + 2 * k) p = X * (X * vectorDirac ((m : ℝ) + 2 * k) p) by ring,
    vecPolyAct_X_mul, vecPolyAct_X_mul]
  dsimp only
  rw [← smul_neg]
  congr 1
  simp only [map_sub, map_neg, map_add, Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
  abel

/-- **`(−∂)^ℓ((1 + |x|²)^γ p(x) P_k) = (1 + |x|²)^{γ−ℓ} p_ℓ(x) P_k`** for every real polynomial `p`. -/
theorem iterate_neg_smoothDirac_gegenbauerWeight_vecPolyAct {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (γ : ℝ) (p : ℝ[X]) (ℓ : ℕ) :
    (fun h => -smoothDirac h)^[ℓ] (fun y => gegenbauerWeight γ y • cliffordPolynomialRealize m (vecPolyAct p M) y) =
      fun y => gegenbauerWeight (γ - ℓ) y •
        cliffordPolynomialRealize m (vecPolyAct (weightedVectorSeq ((m : ℝ) + 2 * k) γ p ℓ) M) y := by
  induction ℓ with
  | zero => simp [weightedVectorSeq_zero]
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', ih]
    have h := neg_smoothDirac_gegenbauerWeight_vecPolyAct hM hmono (γ - ℓ)
      (weightedVectorSeq ((m : ℝ) + 2 * k) γ p ℓ)
    simp only [show γ - (ℓ : ℝ) - 1 = γ - ((ℓ + 1 : ℕ) : ℝ) by push_cast; ring] at h
    rw [weightedVectorSeq_succ]
    exact h

/-! ## The special Clifford–Jacobi polynomials -/

variable (m) in
/-- **The (generalized) special Clifford–Jacobi polynomial** `J_{ℓ,β,k}(x)` [BDeSS06d, §4.1, Remark 4.4], a polynomial
in the vector variable with the real coefficients of `jacobiVector (m + 2k) β ℓ`; `k = 0` gives `J_{ℓ,β}`. -/
def cliffordJacobiVec (k : ℕ) (β : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  Polynomial.aeval (ιₘ x) (jacobiVector ((m : ℝ) + 2 * k) β ℓ)

theorem realize_vecPolyAct_one_add_X (M : CliffordPolynomial m) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (vecPolyAct (1 + X) M) x = (1 + ιₘ x) * cliffordPolynomialRealize m M x := by
  rw [cliffordPolynomialRealize_vecPolyAct]; simp

theorem realize_vecPolyAct_one_add_X_mul_jacobi (k : ℕ) (β : ℝ) (ℓ : ℕ) (M : CliffordPolynomial m)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (vecPolyAct ((1 + X) * jacobiVector ((m : ℝ) + 2 * k) β ℓ) M) x =
      (1 + ιₘ x) * cliffordJacobiVec m k β ℓ x * cliffordPolynomialRealize m M x := by
  rw [cliffordPolynomialRealize_vecPolyAct, map_mul]; simp [cliffordJacobiVec]

/-- **`(−∂)^ℓ((1 + |x|²)^β (1 + x) P_k) = (1 + |x|²)^{β−ℓ} (1 + x) J_{ℓ,β,k}(x) P_k`**. -/
theorem iterate_neg_smoothDirac_jacobiWeight {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (β : ℝ) (ℓ : ℕ) :
    (fun h => -smoothDirac h)^[ℓ] (fun y => gegenbauerWeight β y • ((1 + ιₘ y) * cliffordPolynomialRealize m M y)) =
      fun y => gegenbauerWeight (β - ℓ) y • ((1 + ιₘ y) * cliffordJacobiVec m k β ℓ y * cliffordPolynomialRealize m M y) := by
  have h := iterate_neg_smoothDirac_gegenbauerWeight_vecPolyAct hM hmono β (1 + X) ℓ
  simp only [realize_vecPolyAct_one_add_X, ← one_add_X_mul_jacobiVector,
    realize_vecPolyAct_one_add_X_mul_jacobi] at h
  exact h

/-- **The derivatives of the weight** [BDeSS06d, p. 192], with the sign: for every `x`,
`∂^ℓ((1 + |x|²)^β (1 + x) P_k)(x) = (−1)^ℓ (1 + |x|²)^{β−ℓ} (1 + x) J_{ℓ,β,k}(x) P_k(x)`. -/
theorem iterate_smoothDirac_jacobiWeight {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (β : ℝ) (ℓ : ℕ)
    (x : EuclideanPoint m) :
    smoothDirac^[ℓ] (fun y => gegenbauerWeight β y • ((1 + ιₘ y) * cliffordPolynomialRealize m M y)) x =
      ((-1 : ℝ) ^ ℓ * gegenbauerWeight (β - ℓ) x) •
        ((1 + ιₘ x) * cliffordJacobiVec m k β ℓ x * cliffordPolynomialRealize m M x) := by
  have h := congrFun (iterate_neg_smoothDirac_jacobiWeight hM hmono β ℓ) x
  rw [CliffordAnalysis.iterate_neg_smoothDirac, Pi.smul_apply] at h
  rw [mul_smul, ← h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- **The Rodrigues formula** [BDeSS06d, p. 193]: `J_{ℓ,β,k}(x) P_k(x) = (−1)^ℓ (1 + |x|²)^{ℓ−β} (1 + x)^{−1}
∂^ℓ((1 + x)(1 + |x|²)^β P_k(x))`, with `(1 + x)^{−1} = (1 + |x|²)^{−1}(1 − x)`. -/
theorem cliffordJacobiVec_mul_eq_rodrigues {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (β : ℝ) (ℓ : ℕ)
    (x : EuclideanPoint m) :
    cliffordJacobiVec m k β ℓ x * cliffordPolynomialRealize m M x =
      ((-1 : ℝ) ^ ℓ * gegenbauerWeight (ℓ - β) x) • (((1 + euclideanNormSq x)⁻¹ • (1 - ιₘ x)) *
        smoothDirac^[ℓ] (fun y => gegenbauerWeight β y • ((1 + ιₘ y) * cliffordPolynomialRealize m M y)) x) := by
  rw [iterate_smoothDirac_jacobiWeight hM hmono]
  have hx : (1 - ιₘ x) * ((1 + ιₘ x) * cliffordJacobiVec m k β ℓ x * cliffordPolynomialRealize m M x) =
      (1 + euclideanNormSq x) • (cliffordJacobiVec m k β ℓ x * cliffordPolynomialRealize m M x) := by
    rw [← mul_assoc, ← mul_assoc, show (1 - ιₘ x) * (1 + ιₘ x) = (1 + euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) by
      rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, ι_mul_ι_self x]; module,
      smul_mul_assoc, smul_mul_assoc, one_mul]
  rw [smul_mul_assoc, mul_smul_comm, hx, smul_smul, smul_smul]
  have h1 := (one_add_euclideanNormSq_pos x).ne'
  have hw : gegenbauerWeight ((ℓ : ℝ) - β) x * gegenbauerWeight (β - ℓ) x = 1 := by
    rw [← gegenbauerWeight_add, show (ℓ : ℝ) - β + (β - ℓ) = 0 by ring]; simp [gegenbauerWeight]
  have hneg : (-1 : ℝ) ^ ℓ * (-1) ^ ℓ = 1 := by rw [← mul_pow]; norm_num
  rw [smul_smul, show (-1 : ℝ) ^ ℓ * gegenbauerWeight (ℓ - β) x * (1 + euclideanNormSq x)⁻¹ *
      ((-1) ^ ℓ * gegenbauerWeight (β - ℓ) x) * (1 + euclideanNormSq x) =
      ((-1 : ℝ) ^ ℓ * (-1) ^ ℓ) * (gegenbauerWeight (ℓ - β) x * gegenbauerWeight (β - ℓ) x) *
        ((1 + euclideanNormSq x)⁻¹ * (1 + euclideanNormSq x)) by ring, hneg, hw, inv_mul_cancel₀ h1]
  simp

/-- **The recurrence relation** [BDeSS06d, p. 192]: `J_{ℓ+1,β}(x) = 2(ℓ − β) x J_{ℓ,β}(x) + (x − 1) ∂((1 + x) J_{ℓ,β}(x))`. -/
theorem cliffordJacobiVec_succ (β : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordJacobiVec m 0 β (ℓ + 1) x =
      (2 * ((ℓ : ℝ) - β)) • (ιₘ x * cliffordJacobiVec m 0 β ℓ x) +
        (ιₘ x - 1) * smoothDirac (fun y => (1 + ιₘ y) * cliffordJacobiVec m 0 β ℓ y) x := by
  have h := smoothDirac_aeval_ι (m := m) ((1 + X) * jacobiVector (m : ℝ) β ℓ)
  have e : (fun y => (1 + ιₘ y) * cliffordJacobiVec m 0 β ℓ y) =
      fun y : EuclideanPoint m => Polynomial.aeval (ιₘ y) ((1 + X) * jacobiVector (m : ℝ) β ℓ) := by
    funext y; simp [cliffordJacobiVec]
  rw [e, h]
  simp only [cliffordJacobiVec, Nat.cast_zero, mul_zero, add_zero, jacobiVector_succ, map_add, map_mul, aeval_C,
    aeval_X, map_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_mul, add_mul, mul_assoc]
  module

/-- **The recurrence relation** [BDeSS06d, preprint, (18), p. 29]:
`J_{ℓ+1,β,k}(x) P_k(x) = 2(ℓ − β) x J_{ℓ,β,k}(x) P_k(x) + (x − 1) ∂(J_{ℓ,β,k}(x)(1 + x) P_k(x))`. -/
theorem cliffordJacobiVec_mul_succ {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (β : ℝ) (ℓ : ℕ)
    (x : EuclideanPoint m) :
    cliffordJacobiVec m k β (ℓ + 1) x * cliffordPolynomialRealize m M x =
      (2 * ((ℓ : ℝ) - β)) • (ιₘ x * cliffordJacobiVec m k β ℓ x * cliffordPolynomialRealize m M x) +
        (ιₘ x - 1) * smoothDirac (fun y => cliffordJacobiVec m k β ℓ y * (1 + ιₘ y) *
          cliffordPolynomialRealize m M y) x := by
  have e : (fun y => cliffordJacobiVec m k β ℓ y * (1 + ιₘ y) * cliffordPolynomialRealize m M y) =
      cliffordPolynomialRealize m (vecPolyAct ((1 + X) * jacobiVector ((m : ℝ) + 2 * k) β ℓ) M) := by
    funext y
    rw [cliffordPolynomialRealize_vecPolyAct, map_mul]
    simp only [cliffordJacobiVec, map_add, map_one, aeval_X]
    have h1 : (1 + ιₘ y) = Polynomial.aeval (ιₘ y) (1 + X : ℝ[X]) := by simp
    rw [h1, ← map_mul, ← map_mul, mul_comm (jacobiVector _ β ℓ)]
  rw [e, smoothDirac_cliffordPolynomialRealize, polynomialDirac_vecPolyAct hM hmono]
  simp only [cliffordPolynomialRealize_vecPolyAct, cliffordJacobiVec, jacobiVector_succ, map_add, map_mul, aeval_C,
    aeval_X, map_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, add_mul, sub_mul, mul_assoc]
  module

/-! ## The CK extension -/

/-- **The CK extension** [BDeSS06d, §4.1, Remark 4.4]: `(1 + x)(1 + |x|²)^β P_k(x)` has a CK extension `F*`, left
monogenic on an `x₀`-normal neighbourhood of `ℝᵐ` with `F*(0, x) = (1 + x)(1 + |x|²)^β P_k(x)`, and near each `(0, x)`
it is the series `∑_ℓ x₀^ℓ/ℓ! (1 + |x|²)^{β−ℓ} (1 + x) J_{ℓ,β,k}(x) P_k(x)`, in coordinates. -/
theorem exists_jacobi_ckExtension (hm : m ≠ 0) {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (β : ℝ) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ x, F (0, x) = gegenbauerWeight β x • ((1 + ιₘ x) * cliffordPolynomialRealize m M x)) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun ℓ : ℕ => (t ^ ℓ / ℓ.factorial) •
              𝔈 (gegenbauerWeight (β - ℓ) x • ((1 + ιₘ x) * cliffordJacobiVec m k β ℓ x * cliffordPolynomialRealize m M x)))
            (𝔈 (F (t, x))) := by
  set f : EuclideanPoint m → EuclideanCliffordAlgebra m :=
    fun x => gegenbauerWeight β x • ((1 + ιₘ x) * cliffordPolynomialRealize m M x) with hf
  have hf' : f = fun x => gegenbauerWeight β x • cliffordPolynomialRealize m (vecPolyAct (1 + X) M) x := by
    funext x; rw [hf, realize_vecPolyAct_one_add_X]
  have han : ∀ y ∈ (Set.univ : Set (EuclideanPoint m)), HasMultiPowerSeriesAt f y := fun y _ =>
    hasMultiPowerSeriesAt_of_analyticAt (by
      rw [hf']
      simp only [map_smul]
      exact (analyticAt_gegenbauerWeight β y).smul (analyticAt_cliffordCoordinates_realize _ y))
  obtain ⟨U, hU, F, hF, hF0⟩ := exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hm isOpen_univ han
  refine ⟨U, hU, F, hF, fun x => hF0 x trivial, fun x => ?_⟩
  obtain ⟨r, hr, h⟩ := hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU.1 hF isOpen_univ
    (fun y _ => hF0 y trivial) (Set.mem_univ x) (hU.2.1 x trivial)
  refine ⟨r, hr, fun t ht => ?_⟩
  have e' : ∀ ℓ : ℕ, (fun g => -smoothDirac g)^[ℓ] f x =
      gegenbauerWeight (β - ℓ) x • ((1 + ιₘ x) * cliffordJacobiVec m k β ℓ x * cliffordPolynomialRealize m M x) :=
    fun ℓ => by rw [hf, congrFun (iterate_neg_smoothDirac_jacobiWeight hM hmono β ℓ) x]
  simpa only [e'] using h t ht

/-- **The polynomials do not depend on the choice of `P_k`** [BDeSS06d, preprint, p. 30]: one real polynomial `j` in
the vector variable has `(−1)^ℓ (1 + |x|²)^{ℓ−β} ∂^ℓ((1 + |x|²)^β (1 + x) P_k) = (1 + x) j(x) P_k` for every `P_k`. -/
theorem exists_jacobi_independent (k : ℕ) (β : ℝ) (ℓ : ℕ) :
    ∃ j : ℝ[X], ∀ M : CliffordPolynomial m, M ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic M →
      ∀ x, ((-1) ^ ℓ * gegenbauerWeight (ℓ - β) x) •
        smoothDirac^[ℓ] (fun y => gegenbauerWeight β y • ((1 + ιₘ y) * cliffordPolynomialRealize m M y)) x =
          (1 + ιₘ x) * Polynomial.aeval (ιₘ x) j * cliffordPolynomialRealize m M x := by
  refine ⟨jacobiVector ((m : ℝ) + 2 * k) β ℓ, fun M hM hmono x => ?_⟩
  rw [iterate_smoothDirac_jacobiWeight hM hmono, smul_smul]
  have hw : gegenbauerWeight ((ℓ : ℝ) - β) x * gegenbauerWeight (β - ℓ) x = 1 := by
    rw [← gegenbauerWeight_add, show (ℓ : ℝ) - β + (β - ℓ) = 0 by ring]; simp [gegenbauerWeight]
  have hneg : (-1 : ℝ) ^ ℓ * (-1) ^ ℓ = 1 := by rw [← mul_pow]; norm_num
  rw [show (-1 : ℝ) ^ ℓ * gegenbauerWeight (ℓ - β) x * ((-1) ^ ℓ * gegenbauerWeight (β - ℓ) x) =
    ((-1 : ℝ) ^ ℓ * (-1) ^ ℓ) * (gegenbauerWeight (ℓ - β) x * gegenbauerWeight (β - ℓ) x) by ring, hneg, hw]
  simp [cliffordJacobiVec]

/-! ## [BDeSS06d, Remark 4.1]: the weight `(1 + x)^n (1 + |x|²)^β` -/

theorem realize_vecPolyAct_one_add_X_pow (n : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (vecPolyAct ((1 + X) ^ n) (CliffordPolynomial.ofClifford 1)) x = (1 + ιₘ x) ^ n := by
  rw [cliffordPolynomialRealize_vecPolyAct, cliffordPolynomialRealize_ofClifford_one, mul_one]; simp

/-- **[BDeSS06d, Remark 4.1]**: for `n ≥ 1`, `∂^ℓ((1 + |x|²)^β (1 + x)^n) = (1 + |x|²)^{β−ℓ} (1 + x) J_{ℓ,β,n}(x)` with
`J_{ℓ,β,n}` a real polynomial of degree at most `n + ℓ − 1` in the vector variable. -/
theorem exists_jacobi_pow_rodrigues {n : ℕ} (hn : 1 ≤ n) (β : ℝ) (ℓ : ℕ) :
    ∃ J : ℝ[X], J.natDegree ≤ n + ℓ - 1 ∧ ∀ x : EuclideanPoint m,
      smoothDirac^[ℓ] (fun y => gegenbauerWeight β y • (1 + ιₘ y) ^ n) x =
        gegenbauerWeight (β - ℓ) x • ((1 + ιₘ x) * Polynomial.aeval (ιₘ x) J) := by
  obtain ⟨J, hJ, hd⟩ := exists_weightedVectorSeq_one_add_X_pow ((m : ℝ) + 2 * (0 : ℕ)) β hn ℓ
  refine ⟨(-1 : ℝ) ^ ℓ • J, (natDegree_smul_le _ _).trans hd, fun x => ?_⟩
  have h := congrFun (iterate_neg_smoothDirac_gegenbauerWeight_vecPolyAct ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one β ((1 + X) ^ n) ℓ) x
  simp only [realize_vecPolyAct_one_add_X_pow] at h
  rw [CliffordAnalysis.iterate_neg_smoothDirac, Pi.smul_apply, hJ, cliffordPolynomialRealize_vecPolyAct,
    cliffordPolynomialRealize_ofClifford_one, mul_one] at h
  have h2 := congrArg (fun v => (-1 : ℝ) ^ ℓ • v) h
  simp only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h2
  rw [h2, map_smul, map_mul]
  simp only [map_add, map_one, aeval_X, mul_smul_comm]
  rw [smul_smul, mul_comm]

/-! ## The printed display without the sign -/

/-- **The display `∂^ℓ((1 + |x|²)^β(1 + x)) = (1 + |x|²)^{β−ℓ}(1 + x)J_{ℓ,β}(x)` of [BDeSS06d, p. 192] as printed (without
`(−1)^ℓ`) fails**: at `ℓ = 1`, `x = 0` the left side is `−m`, the right side `m`, `m ≥ 1`. -/
theorem not_forall_iterate_smoothDirac_jacobiWeight_printed (hm : 1 ≤ m) (β : ℝ) :
    ¬ ∀ (ℓ : ℕ) (x : EuclideanPoint m),
      smoothDirac^[ℓ] (fun y => gegenbauerWeight β y • ((1 + ιₘ y) * cliffordPolynomialRealize m
          (CliffordPolynomial.ofClifford 1) y)) x =
        gegenbauerWeight (β - ℓ) x • ((1 + ιₘ x) * cliffordJacobiVec m 0 β ℓ x *
          cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x) := by
  intro h
  have h1 := h 1 0
  rw [iterate_smoothDirac_jacobiWeight ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one β 1 0] at h1
  have hJ : cliffordJacobiVec m 0 β 1 0 = (m : ℝ) • (1 : EuclideanCliffordAlgebra m) := by
    rw [cliffordJacobiVec, jacobiVector_one]
    simp [Algebra.algebraMap_eq_smul_one]
    rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
  rw [hJ, cliffordPolynomialRealize_ofClifford_one, map_zero, add_zero, one_mul, mul_one, smul_smul,
    pow_one, smul_smul] at h1
  have h2 := sub_eq_zero.2 h1.symm
  rw [← sub_smul] at h2
  rcases smul_eq_zero.1 h2 with h3 | h3
  · have := gegenbauerWeight_pos (β - 1) (0 : EuclideanPoint m)
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at h3
    nlinarith
  · exact one_ne_zero h3

end CliffordAnalysis
