/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CliffordHeaviside

/-!
# Orthogonality on `ℝᵐ` through the Clifford–Heaviside functions

[BDeSS05, §3]: the integral over `ℝᵐ` of a `ℂ_m`-valued function `G(r) P⁺ + G(−r) P⁻`, `r = |x|`,
is a scalar integral over the real line,

`∫_{ℝᵐ} (G(r) P⁺ + G(−r) P⁻) dV = (A_m/2) ∫_{−∞}^{+∞} G(r) |r|^{m−1} dr`

(`complexCliffordIntegral_cliffordHeaviside`), and `∫_{ℝᵐ} G(r) P⁺ dV = (A_m/2) ∫₀^∞ G(r) r^{m−1} dr`
(`complexCliffordIntegral_smul_cliffordHeavisidePos`), `A_m` the area of `S^{m−1}`
(`sphereMeasure`). The vector part `½(G(r) − G(−r)) iω` is odd in `x` and integrates to `0`
(`complexCliffordIntegral_eq_zero_of_odd`), the paper's `∫_{S^{m−1}} ω dS(ω) = 0`; the scalar part is
radial (`integral_radial`).

Hence the paper's two constructions:

* **Type 1** (`complexCliffordIntegral_conj_aeval_mul_iVecSeries_mul_aeval`): for polynomials `p`,
  `q` with complex coefficients and a weight `W(r) = ∑ bⱼ rʲ` converging on the real line,
  `∫_{ℝᵐ} p̄(ix) W(ix) q(ix) dV = (A_m/2) ∫_ℝ p̄(r) W(r) |r|^{m−1} q(r) dr`, the integrand on the
  right integrable; so `{pₙ(ix)}` is orthogonal on `ℝᵐ` for `W(ix)` exactly when `{pₙ(r)}` is
  orthogonal on `ℝ` for `W(r)|r|^{m−1}`.
* **Type 2** (`complexCliffordIntegral_conj_aeval_mul_iVecSeries_mul_cliffordHeavisidePos_mul_aeval`):
  `∫_{ℝᵐ} p̄(ix) W(ix) P⁺ q(ix) dV = (A_m/2) ∫₀^∞ p̄(r) W(r) r^{m−1} q(r) dr`, and with `P⁻`,
  `(A_m/2)(−1)^{m−1} ∫_{−∞}^0` (`…_cliffordHeavisideNeg_mul_aeval`); no integrability is needed:
  both sides are then `0`.

The `ℂ_m`-valued integral is taken coordinatewise in the basis `1 ⊗ e_A`
(`complexCliffordIntegral`), as `cliffordIntegral` is for `ℝ_{0,m}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct Polynomial MeasureTheory Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℂₙ" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra n

/-! ### The integral -/

/-- The `ℂ ⊗ ℝ_{0,n}`-valued integral over `ℝⁿ` of a `ℂ ⊗ ℝ_{0,n}`-valued function, taken
coordinatewise in the basis `1 ⊗ e_A`. -/
def complexCliffordIntegral (F : EuclideanPoint n → ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  (complexCliffordBasis n).equivFun.symm
    (fun S => ∫ x, (complexCliffordBasis n).equivFun (F x) S)

theorem equivFun_complexCliffordIntegral (F : EuclideanPoint n → ℂₙ) (S : Finset (Fin n)) :
    (complexCliffordBasis n).equivFun (complexCliffordIntegral F) S =
      ∫ x, (complexCliffordBasis n).equivFun (F x) S := by
  rw [complexCliffordIntegral, LinearEquiv.apply_symm_apply]

theorem complexCliffordIntegral_congr_ae {F G : EuclideanPoint n → ℂₙ} (h : F =ᵐ[volume] G) :
    complexCliffordIntegral F = complexCliffordIntegral G := by
  rw [complexCliffordIntegral, complexCliffordIntegral]
  congr 1
  funext S
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- An odd function integrates to `0`; no integrability is needed. -/
theorem complexCliffordIntegral_eq_zero_of_odd {F : EuclideanPoint n → ℂₙ}
    (hF : ∀ x, F (-x) = -F x) : complexCliffordIntegral F = 0 := by
  apply (complexCliffordBasis n).equivFun.injective
  funext S
  rw [equivFun_complexCliffordIntegral, map_zero, Pi.zero_apply]
  have h := integral_neg_eq_self (fun x => (complexCliffordBasis n).equivFun (F x) S) volume
  simp only [hF, map_neg, Pi.neg_apply, integral_neg] at h
  exact CharZero.eq_neg_self_iff.1 h.symm

theorem complexCliffordBasis_equivFun_tmul (c : ℂ) (a : EuclideanCliffordAlgebra n)
    (S : Finset (Fin n)) :
    (complexCliffordBasis n).equivFun (c ⊗ₜ a) S = c * (euclideanCliffordBasis n).repr a S := by
  simp [complexCliffordBasis, Module.Basis.equivFun_apply, Algebra.TensorProduct.basis_repr_tmul]

/-- A vector has no scalar part. -/
theorem euclideanCliffordBasis_repr_ι_empty (v : Fin n → ℝ) :
    (euclideanCliffordBasis n).repr (CliffordAlgebra.ι (euclideanQuadraticForm n) v) ∅ = 0 := by
  classical
  have hv : v = ∑ j, v j • standardBasisVector j := by
    funext j
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, ← euclideanCliffordMonomial_singleton,
    ← euclideanCliffordBasis_eq_monomial, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun j _ => by simp

/-- **Radial scalar part, odd vector part**: for `0 < n`,
`∫ (g(|x|) + h(|x|) iω) dx = (A_n ∫₀^∞ r^{n−1} g(r) dr) · 1`, with no integrability hypothesis. -/
theorem complexCliffordIntegral_radial (hn : 0 < n) (g h : ℝ → ℂ) :
    complexCliffordIntegral (fun x : EuclideanPoint n =>
        g (euclideanNorm x) • (1 : ℂₙ) + h (euclideanNorm x) • iVec (unitDirection x)) =
      ((sphereMeasure n).real univ • ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • g r) • (1 : ℂₙ) := by
  apply (complexCliffordBasis n).equivFun.injective
  funext S
  rw [equivFun_complexCliffordIntegral]
  have h1 : ∀ T, (complexCliffordBasis n).equivFun (1 : ℂₙ) T = if T = ∅ then 1 else 0 := by
    intro T
    rw [Algebra.TensorProduct.one_def, complexCliffordBasis_equivFun_tmul, ←
      euclideanCliffordBasis_empty, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hT : T = ∅ <;> simp [hT, eq_comm]
  have hi : ∀ v T, (complexCliffordBasis n).equivFun (iVec v) T =
      Complex.I * (euclideanCliffordBasis n).repr (CliffordAlgebra.ι (euclideanQuadraticForm n) v) T :=
    fun v T => complexCliffordBasis_equivFun_tmul _ _ _
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, hi]
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, mul_one, euclideanCliffordBasis_repr_ι_empty, Complex.ofReal_zero,
      mul_zero, add_zero]
    exact integral_radial hn g
  · simp only [hS, ↓reduceIte, mul_zero, zero_add]
    have h := integral_neg_eq_self (fun x : EuclideanPoint n => h (euclideanNorm x) *
      (Complex.I * (euclideanCliffordBasis n).repr
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (unitDirection x)) S)) volume
    simp only [euclideanNorm_neg, unitDirection_neg, map_neg, Finsupp.coe_neg, Pi.neg_apply,
      Complex.ofReal_neg, mul_neg, integral_neg] at h
    exact CharZero.eq_neg_self_iff.1 h.symm

/-- `G(r) P⁺ + G(−r) P⁻ = ½(G(r) + G(−r)) + ½(G(r) − G(−r)) iω`. -/
theorem smul_cliffordHeavisidePos_add_smul_cliffordHeavisideNeg (a b : ℂ) (x : EuclideanPoint n) :
    a • cliffordHeavisidePos x + b • cliffordHeavisideNeg x =
      ((a + b) / 2) • (1 : ℂₙ) + ((a - b) / 2) • iVec (unitDirection x) := by
  rw [cliffordHeavisidePos, cliffordHeavisideNeg]
  module

/-- **The Type 1 reduction** [BDeSS05, §3.1]: for `0 < n` and `|r|^{n−1} G(r)` integrable on `ℝ`,
`∫_{ℝⁿ} (G(r) P⁺ + G(−r) P⁻) dV = (A_n/2) ∫_ℝ |r|^{n−1} G(r) dr`. -/
theorem complexCliffordIntegral_cliffordHeaviside (hn : 0 < n) {G : ℝ → ℂ}
    (hG : Integrable fun r : ℝ => |r| ^ (n - 1) • G r) :
    complexCliffordIntegral (fun x : EuclideanPoint n =>
        G (euclideanNorm x) • cliffordHeavisidePos x +
          G (-euclideanNorm x) • cliffordHeavisideNeg x) =
      (((sphereMeasure n).real univ / 2) • ∫ r, |r| ^ (n - 1) • G r) • (1 : ℂₙ) := by
  simp only [smul_cliffordHeavisidePos_add_smul_cliffordHeavisideNeg]
  rw [complexCliffordIntegral_radial hn (fun r => (G r + G (-r)) / 2)
    (fun r => (G r - G (-r)) / 2)]
  congr 1
  have hneg : Integrable fun r : ℝ => |r| ^ (n - 1) • G (-r) := by
    simpa using hG.comp_neg
  have hp : IntegrableOn (fun r : ℝ => r ^ (n - 1) • G r) (Ioi 0) :=
    (hG.integrableOn).congr_fun (fun r hr => by
      simp only [abs_of_pos (show (0 : ℝ) < r from hr)]) measurableSet_Ioi
  have hm : IntegrableOn (fun r : ℝ => r ^ (n - 1) • G (-r)) (Ioi 0) :=
    (hneg.integrableOn).congr_fun (fun r hr => by
      simp only [abs_of_pos (show (0 : ℝ) < r from hr)]) measurableSet_Ioi
  have hsplit : ∫ r, |r| ^ (n - 1) • G r =
      (∫ r in Ioi (0 : ℝ), r ^ (n - 1) • G (-r)) + ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • G r := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hG.integrableOn hG.integrableOn]
    have hc := integral_comp_neg_Ioi (0 : ℝ) (fun r => |r| ^ (n - 1) • G r)
    rw [neg_zero] at hc
    rw [← hc]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      simp only [abs_neg, abs_of_pos (show (0 : ℝ) < r from hr)]
    · exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by
        simp only [abs_of_pos (show (0 : ℝ) < r from hr)]
  have hint : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • ((G r + G (-r)) / 2) =
      (1 / 2 : ℝ) • ((∫ r in Ioi (0 : ℝ), r ^ (n - 1) • G r) +
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • G (-r)) := by
    rw [← integral_add hp hm, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [hint, hsplit, smul_smul, add_comm (∫ r in Ioi (0 : ℝ), r ^ (n - 1) • G (-r))]
  congr 1
  ring

/-- **The Type 2 reduction** [BDeSS05, §3.2]: for `0 < n`,
`∫_{ℝⁿ} G(r) P⁺ dV = (A_n/2) ∫₀^∞ r^{n−1} G(r) dr`, with no integrability hypothesis. -/
theorem complexCliffordIntegral_smul_cliffordHeavisidePos (hn : 0 < n) (G : ℝ → ℂ) :
    complexCliffordIntegral (fun x : EuclideanPoint n =>
        G (euclideanNorm x) • cliffordHeavisidePos x) =
      (((sphereMeasure n).real univ / 2) • ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • G r) • (1 : ℂₙ) := by
  have h : ∀ x : EuclideanPoint n, G (euclideanNorm x) • cliffordHeavisidePos x =
      (G (euclideanNorm x) / 2) • (1 : ℂₙ) + (G (euclideanNorm x) / 2) • iVec (unitDirection x) := by
    intro x
    rw [cliffordHeavisidePos]
    module
  simp only [h]
  rw [complexCliffordIntegral_radial hn (fun r => G r / 2) (fun r => G r / 2)]
  congr 1
  have : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • (G r / 2) =
      (1 / 2 : ℝ) • ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • G r := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [this, smul_smul]
  congr 1
  ring

/-- With `P⁻`: `∫_{ℝⁿ} G(−r) P⁻ dV = (A_n/2)(−1)^{n−1} ∫_{−∞}^0 r^{n−1} G(r) dr`, with no
integrability hypothesis. -/
theorem complexCliffordIntegral_smul_cliffordHeavisideNeg (hn : 0 < n) (G : ℝ → ℂ) :
    complexCliffordIntegral (fun x : EuclideanPoint n =>
        G (-euclideanNorm x) • cliffordHeavisideNeg x) =
      (((sphereMeasure n).real univ / 2 * (-1) ^ (n - 1)) •
        ∫ r in Iic (0 : ℝ), r ^ (n - 1) • G r) • (1 : ℂₙ) := by
  have h : ∀ x : EuclideanPoint n, G (-euclideanNorm x) • cliffordHeavisideNeg x =
      (G (-euclideanNorm x) / 2) • (1 : ℂₙ) +
        (-(G (-euclideanNorm x) / 2)) • iVec (unitDirection x) := by
    intro x
    rw [cliffordHeavisideNeg]
    module
  simp only [h]
  rw [complexCliffordIntegral_radial hn (fun r => G (-r) / 2) (fun r => -(G (-r) / 2))]
  congr 1
  have : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • (G (-r) / 2) =
      ((1 / 2 : ℝ) * (-1) ^ (n - 1)) • ∫ r in Iic (0 : ℝ), r ^ (n - 1) • G r := by
    have hc := integral_comp_neg_Ioi (0 : ℝ)
      (fun r => ((1 / 2 : ℝ) * (-1) ^ (n - 1)) • (r ^ (n - 1) • G r))
    rw [neg_zero] at hc
    rw [← integral_smul, ← hc]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have h1 : ((-1 : ℝ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simp only [Complex.real_smul, neg_pow r]
    push_cast
    linear_combination (norm := ring_nf) (-(r : ℂ) ^ (n - 1) * G (-r) / 2) *
      (congrArg (fun t : ℝ => (t : ℂ)) h1)
    push_cast
    ring
  rw [this, smul_smul]
  congr 1
  ring

/-! ### The paper's two types -/

/-- `x ≠ 0` almost everywhere in `ℝⁿ`, `0 < n`. -/
theorem ae_ne_zero_euclideanPoint (hn : 0 < n) : ∀ᵐ x : EuclideanPoint n, x ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact volume.ae_ne 0

/-- The integrand of Type 1, `p̄(ix) W(ix) q(ix) = G(r) P⁺ + G(−r) P⁻`, `G = p̄ W q`, `x ≠ 0`. -/
theorem conj_aeval_mul_iVecSeries {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p : ℂ[X]) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    complexCliffordConj n (aeval (iVec x) p) * iVecSeries b x =
      (starRingEnd ℂ (p.eval ((euclideanNorm x : ℝ) : ℂ)) * W (euclideanNorm x)) •
          cliffordHeavisidePos x +
        (starRingEnd ℂ (p.eval ((-euclideanNorm x : ℝ) : ℂ)) * W (-euclideanNorm x)) •
          cliffordHeavisideNeg x := by
  have hm := hW (-euclideanNorm x)
  push_cast at hm
  rw [complexCliffordConj_aeval_iVec, iVecSeries_eq x (hW _) hm, cliffordHeaviside_mul hx]
  push_cast
  rfl

/-- The integrand of Type 1, `p̄(ix) W(ix) q(ix) = G(r) P⁺ + G(−r) P⁻`, `G = p̄ W q`, `x ≠ 0`. -/
theorem conj_aeval_mul_iVecSeries_mul_aeval {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X]) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    complexCliffordConj n (aeval (iVec x) p) * iVecSeries b x * aeval (iVec x) q =
      (starRingEnd ℂ (p.eval ((euclideanNorm x : ℝ) : ℂ)) * W (euclideanNorm x) *
          q.eval ((euclideanNorm x : ℝ) : ℂ)) • cliffordHeavisidePos x +
        (starRingEnd ℂ (p.eval ((-euclideanNorm x : ℝ) : ℂ)) * W (-euclideanNorm x) *
          q.eval ((-euclideanNorm x : ℝ) : ℂ)) • cliffordHeavisideNeg x := by
  rw [conj_aeval_mul_iVecSeries hW p hx, aeval_iVec, cliffordHeaviside_mul hx]
  push_cast
  rfl

/-- **[BDeSS05, §3.1], Type 1**: for `0 < n`, polynomials `p`, `q` with complex coefficients and a
weight `W(r) = ∑ bⱼ rʲ` converging on `ℝ`, with `p̄(r) W(r) |r|^{n−1} q(r)` integrable,
`∫_{ℝⁿ} p̄(ix) W(ix) q(ix) dV = (A_n/2) ∫_ℝ p̄(r) W(r) |r|^{n−1} q(r) dr`. -/
theorem complexCliffordIntegral_conj_aeval_mul_iVecSeries_mul_aeval (hn : 0 < n) {b : ℕ → ℂ}
    {W : ℝ → ℂ} (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X])
    (hint : Integrable fun r : ℝ =>
      starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (n - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) :
    complexCliffordIntegral (fun x : EuclideanPoint n =>
        complexCliffordConj n (aeval (iVec x) p) * iVecSeries b x * aeval (iVec x) q) =
      (((sphereMeasure n).real univ / 2) • ∫ r : ℝ,
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (n - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂₙ) := by
  set G : ℝ → ℂ := fun r => starRingEnd ℂ (p.eval (r : ℂ)) * W r * q.eval (r : ℂ)
  have hG : (fun r : ℝ => starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (n - 1) : ℝ) : ℂ) *
      q.eval (r : ℂ)) = fun r => |r| ^ (n - 1) • G r := by
    funext r
    simp only [G, Complex.real_smul]
    ring
  rw [hG] at hint ⊢
  rw [← complexCliffordIntegral_cliffordHeaviside hn hint]
  exact complexCliffordIntegral_congr_ae ((ae_ne_zero_euclideanPoint hn).mono fun x hx =>
    conj_aeval_mul_iVecSeries_mul_aeval hW p q hx)

/-- `c • 1 = 0` in `ℂ ⊗ ℝ_{0,n}` only for `c = 0`. -/
theorem smul_one_eq_zero_iff_complexClifford (c : ℂ) : c • (1 : ℂₙ) = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h1 := congrArg (fun y => (complexCliffordBasis n).equivFun y ∅) h
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply,
    Algebra.TensorProduct.one_def, complexCliffordBasis_equivFun_tmul, ←
    euclideanCliffordBasis_empty, Module.Basis.repr_self, Finsupp.single_eq_same,
    Complex.ofReal_one, mul_one] at h1
  exact h1

/-- **[BDeSS05, §3.1]**: `p(ix)`, `q(ix)` are orthogonal on `ℝⁿ` for `W(ix)` exactly when `p(r)`, `q(r)`
are orthogonal on `ℝ` for `W(r)|r|^{n−1}`. -/
theorem complexCliffordIntegral_eq_zero_iff (hn : 0 < n) {b : ℕ → ℂ}
    {W : ℝ → ℂ} (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X])
    (hint : Integrable fun r : ℝ =>
      starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (n - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) :
    complexCliffordIntegral (fun x : EuclideanPoint n =>
        complexCliffordConj n (aeval (iVec x) p) * iVecSeries b x * aeval (iVec x) q) = 0 ↔
      ∫ r : ℝ, starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((|r| ^ (n - 1) : ℝ) : ℂ) *
        q.eval (r : ℂ) = 0 := by
  rw [complexCliffordIntegral_conj_aeval_mul_iVecSeries_mul_aeval hn hW p q hint,
    smul_one_eq_zero_iff_complexClifford, smul_eq_zero]
  have hA : ((sphereMeasure n).real univ / 2 : ℝ) ≠ 0 := by
    have := sphereMeasure_real_univ_pos (n := n) hn
    positivity
  simp [hA]

/-- **[BDeSS05, §3.1], p. 9**, `n` odd: `p(ix)`, `q(ix)` are orthogonal on `ℝⁿ` for `W(ix)` exactly
when `p(r)`, `q(r)` are orthogonal on `ℝ` for `W(r)r^{n−1}`, as `|r|^{n−1} = r^{n−1}`. -/
theorem complexCliffordIntegral_eq_zero_iff_of_odd (hn : Odd n) {b : ℕ → ℂ}
    {W : ℝ → ℂ} (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X])
    (hint : Integrable fun r : ℝ =>
      starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (n - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) :
    complexCliffordIntegral (fun x : EuclideanPoint n =>
        complexCliffordConj n (aeval (iVec x) p) * iVecSeries b x * aeval (iVec x) q) = 0 ↔
      ∫ r : ℝ, starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (n - 1) : ℝ) : ℂ) *
        q.eval (r : ℂ) = 0 := by
  have he : Even (n - 1) := by
    obtain ⟨k, hk⟩ := hn; exact ⟨k, by omega⟩
  have habs : ∀ r : ℝ, |r| ^ (n - 1) = r ^ (n - 1) := fun r => he.pow_abs r
  have key := complexCliffordIntegral_eq_zero_iff hn.pos hW p q (by simpa only [habs] using hint)
  simpa only [habs] using key

/-- The integrand of Type 2, `p̄(ix) W(ix) P⁺ q(ix) = G(r) P⁺`, `x ≠ 0`. -/
theorem conj_aeval_mul_iVecSeries_mul_cliffordHeavisidePos_mul_aeval {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X]) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    complexCliffordConj n (aeval (iVec x) p) * iVecSeries b x * cliffordHeavisidePos x *
        aeval (iVec x) q =
      (starRingEnd ℂ (p.eval ((euclideanNorm x : ℝ) : ℂ)) * W (euclideanNorm x) *
          q.eval ((euclideanNorm x : ℝ) : ℂ)) • cliffordHeavisidePos x := by
  rw [conj_aeval_mul_iVecSeries hW p hx, add_mul, smul_mul_assoc, smul_mul_assoc,
    cliffordHeavisidePos_mul_self hx, cliffordHeavisideNeg_mul_cliffordHeavisidePos hx, smul_zero,
    add_zero, smul_mul_assoc, cliffordHeavisidePos_mul_aeval_iVec q hx, smul_smul]

/-- The integrand with `P⁻`, `p̄(ix) W(ix) P⁻ q(ix) = G(−r) P⁻`, `x ≠ 0`. -/
theorem conj_aeval_mul_iVecSeries_mul_cliffordHeavisideNeg_mul_aeval {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X]) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    complexCliffordConj n (aeval (iVec x) p) * iVecSeries b x * cliffordHeavisideNeg x *
        aeval (iVec x) q =
      (starRingEnd ℂ (p.eval ((-euclideanNorm x : ℝ) : ℂ)) * W (-euclideanNorm x) *
          q.eval ((-euclideanNorm x : ℝ) : ℂ)) • cliffordHeavisideNeg x := by
  rw [conj_aeval_mul_iVecSeries hW p hx, add_mul, smul_mul_assoc, smul_mul_assoc,
    cliffordHeavisidePos_mul_cliffordHeavisideNeg hx, cliffordHeavisideNeg_mul_self hx, smul_zero,
    zero_add, smul_mul_assoc, cliffordHeavisideNeg_mul_aeval_iVec q hx, smul_smul]
  push_cast
  rfl

/-- **[BDeSS05, §3.2], Type 2**: for `0 < n`, polynomials `p`, `q` with complex coefficients and a
weight `W(r) = ∑ bⱼ rʲ` converging on `ℝ`,
`∫_{ℝⁿ} p̄(ix) W(ix) P⁺ q(ix) dV = (A_n/2) ∫₀^∞ p̄(r) W(r) r^{n−1} q(r) dr`. -/
theorem complexCliffordIntegral_conj_aeval_mul_iVecSeries_mul_cliffordHeavisidePos_mul_aeval
    (hn : 0 < n) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X]) :
    complexCliffordIntegral (fun x : EuclideanPoint n =>
        complexCliffordConj n (aeval (iVec x) p) * iVecSeries b x * cliffordHeavisidePos x *
          aeval (iVec x) q) =
      (((sphereMeasure n).real univ / 2) • ∫ r in Ioi (0 : ℝ),
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (n - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂₙ) := by
  have key := complexCliffordIntegral_smul_cliffordHeavisidePos hn
    (fun r => starRingEnd ℂ (p.eval (r : ℂ)) * W r * q.eval (r : ℂ))
  rw [complexCliffordIntegral_congr_ae ((ae_ne_zero_euclideanPoint hn).mono fun x hx =>
    conj_aeval_mul_iVecSeries_mul_cliffordHeavisidePos_mul_aeval hW p q hx), key]
  congr 3
  funext r
  simp only [Complex.real_smul]
  push_cast
  ring

/-- **[BDeSS05, §3.2]**, with `P⁻`: for `0 < n`,
`∫_{ℝⁿ} p̄(ix) W(ix) P⁻ q(ix) dV = (A_n/2)(−1)^{n−1} ∫_{−∞}^0 p̄(r) W(r) r^{n−1} q(r) dr`. -/
theorem complexCliffordIntegral_conj_aeval_mul_iVecSeries_mul_cliffordHeavisideNeg_mul_aeval
    (hn : 0 < n) {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (p q : ℂ[X]) :
    complexCliffordIntegral (fun x : EuclideanPoint n =>
        complexCliffordConj n (aeval (iVec x) p) * iVecSeries b x * cliffordHeavisideNeg x *
          aeval (iVec x) q) =
      (((sphereMeasure n).real univ / 2 * (-1) ^ (n - 1)) • ∫ r in Iic (0 : ℝ),
        starRingEnd ℂ (p.eval (r : ℂ)) * W r * ((r ^ (n - 1) : ℝ) : ℂ) * q.eval (r : ℂ)) •
        (1 : ℂₙ) := by
  have key := complexCliffordIntegral_smul_cliffordHeavisideNeg hn
    (fun r => starRingEnd ℂ (p.eval (r : ℂ)) * W r * q.eval (r : ℂ))
  rw [complexCliffordIntegral_congr_ae ((ae_ne_zero_euclideanPoint hn).mono fun x hx =>
    conj_aeval_mul_iVecSeries_mul_cliffordHeavisideNeg_mul_aeval hW p q hx), key]
  congr 3
  funext r
  simp only [Complex.real_smul]
  push_cast
  ring

end CliffordAnalysis
