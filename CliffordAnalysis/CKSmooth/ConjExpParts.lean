/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Exponential

/-!
# The lower and upper parts of the conjugate exponential function

[BDS82, 15.5, pp. 124–125]. The conjugate exponential function
`E̊(t, x) = K̄ cosh(|t| x₀) + (D K)‾ sinh(|t| x₀)/|t|` of `CKSmooth/Exponential.lean` splits as

`E̊ = E̊₂ − E̊₁`,   `E̊₂ = B̊ e^{−|t| x₀}`,   `E̊₁ = Å e^{|t| x₀}`   (`cliffordExpConj_eq_sub`),

`B̊ = ½ (K̄ − (D K)‾/|t|) = −Ā` and `Å = −½ (K̄ + (D K)‾/|t|) = −B̄`, `A`, `B` those of the
parts `E₁ = A e^{|t| x₀}`, `E₂ = B e^{−|t| x₀}` of `E`: `E̊₂(t, x) = −(E₁(t, x̃))‾` and
`E̊₁(t, x) = −(E₂(t, x̃))‾`, `x̃ = (−x₀, x)` (`cliffordExpConjUpper_eq`, `cliffordExpConjLower_eq`).
For `t ≠ 0` both parts are right entire (`smoothCKRightDirac_cliffordExpConjUpper`,
`smoothCKRightDirac_cliffordExpConjLower`): `e^{c x₀} ḡ(x)` is right monogenic when `D g = c g`
(`smoothCKRightDirac_exp_smul_conj`), as `D_r ḡ = −(D g)‾`, and `D² K = |t|² K` gives
`D(K ∓ D K/|t|) = ∓|t| (K ∓ D K/|t|)`. The source's factor `(2π)^{−n}` is left out, as for `E̊`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **`e^{c x₀} ḡ(x)` is right monogenic when `D g = c g`**: `∂₀` gives `c e^{c x₀} ḡ` and
`D_r ḡ = −(D g)‾ = −c ḡ`. -/
theorem smoothCKRightDirac_exp_smul_conj {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {c : ℝ}
    (hg : Differentiable ℝ (cliffordCoordinates g)) (hD : ∀ x, smoothDirac g x = c • g x)
    (p : ℝ × EuclideanPoint n) :
    smoothCKRightDirac (fun q : ℝ × EuclideanPoint n => Real.exp (c * q.1) • cliffordConj (g q.2))
      p = 0 := by
  have ht : smoothCKTimeDerivative (fun q : ℝ × EuclideanPoint n =>
      Real.exp (c * q.1) • cliffordConj (g q.2)) p =
      (c * Real.exp (c * p.1)) • cliffordConj (g p.2) := by
    apply (euclideanCliffordCoordinateEquiv n).injective
    simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
    funext s
    have he : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (Real.exp (c * p.1) * c) p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul c).exp
    have h : HasDerivAt (fun t => Real.exp (c * t) *
        euclideanCliffordCoordinateEquiv n (cliffordConj (g p.2)) s)
        (Real.exp (c * p.1) * c *
          euclideanCliffordCoordinateEquiv n (cliffordConj (g p.2)) s) p.1 :=
      he.mul_const _
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [h.deriv]
    ring
  have hx : smoothRightDirac (fun x => Real.exp (c * p.1) • cliffordConj (g x)) p.2 =
      -((c * Real.exp (c * p.1)) • cliffordConj (g p.2)) := by
    set h : EuclideanPoint n → EuclideanCliffordAlgebra n := fun y => Real.exp (c * p.1) • g y
    have hconj : (fun x => Real.exp (c * p.1) • cliffordConj (g x)) = smoothConj h := by
      funext y; simp [smoothConj, h, map_smul]
    have hh : DifferentiableAt ℝ (cliffordCoordinates h) p.2 := by
      have : cliffordCoordinates h = Real.exp (c * p.1) • cliffordCoordinates g := by
        funext y; simp [cliffordCoordinates, h]
      rw [this]; exact (hg p.2).const_smul _
    rw [hconj, smoothRightDirac_smoothConj_apply hh, smoothDirac_const_smul_apply (hg p.2), hD,
      smul_smul, map_smul, mul_comm]
  simp only [smoothCKRightDirac]
  rw [ht, hx]
  abel

/-- **The upper part of the conjugate exponential function** `E̊₂(t, x) = B̊(t, x) e^{−|t| x₀}`,
`B̊ = ½ (K̄ − (D K)‾/|t|)` [BDS82, 15.5, p. 124], without the source's factor `(2π)^{−n}`. -/
def cliffordExpConjUpper (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  Real.exp (-√(∑ i, t i ^ 2) * p.1) • cliffordConj ((1 / 2 : ℝ) • (cliffordExpBoundary t p.2 +
    (-(√(∑ i, t i ^ 2))⁻¹) • smoothDirac (cliffordExpBoundary t) p.2))

/-- **The lower part of the conjugate exponential function** `E̊₁(t, x) = Å(t, x) e^{|t| x₀}`,
`Å = −½ (K̄ + (D K)‾/|t|)` [BDS82, 15.5, p. 124], without the source's factor `(2π)^{−n}`. -/
def cliffordExpConjLower (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  Real.exp (√(∑ i, t i ^ 2) * p.1) • cliffordConj ((-(1 / 2) : ℝ) • (cliffordExpBoundary t p.2 +
    (√(∑ i, t i ^ 2))⁻¹ • smoothDirac (cliffordExpBoundary t) p.2))

/-- **`E̊ = E̊₂ − E̊₁`** [BDS82, 15.5, p. 124]. -/
theorem cliffordExpConj_eq_sub (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    cliffordExpConj t p = cliffordExpConjUpper t p - cliffordExpConjLower t p := by
  set a := √(∑ i, t i ^ 2)
  simp only [cliffordExpConj, cliffordExpConjUpper, cliffordExpConjLower, map_add, map_smul,
    Real.cosh_eq, Real.sinh_eq, div_eq_mul_inv]
  rw [show -a * p.1 = -(a * p.1) by ring]
  module

/-- **`B̊ = −Ā`**: `E̊₂(t, x) = −(E₁(t, x̃))‾`, `x̃ = (−x₀, x)` [BDS82, 15.5, p. 125]. -/
theorem cliffordExpConjUpper_eq (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    cliffordExpConjUpper t p = -cliffordConj (cliffordExpLower t (-p.1, p.2)) := by
  simp only [cliffordExpConjUpper, cliffordExpLower, map_add, map_smul, map_sub, mul_neg,
    neg_mul]
  module

/-- **`Å = −B̄`**: `E̊₁(t, x) = −(E₂(t, x̃))‾`, `x̃ = (−x₀, x)` [BDS82, 15.5, p. 125]. -/
theorem cliffordExpConjLower_eq (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    cliffordExpConjLower t p = -cliffordConj (cliffordExpUpper t (-p.1, p.2)) := by
  simp only [cliffordExpConjLower, cliffordExpUpper, map_add, map_smul, mul_neg, neg_neg]
  module

/-- **The upper part is right monogenic** [BDS82, 15.5, p. 124], `t ≠ 0`. -/
theorem smoothCKRightDirac_cliffordExpConjUpper {t : EuclideanPoint n} (ht : t ≠ 0)
    (p : ℝ × EuclideanPoint n) : smoothCKRightDirac (cliffordExpConjUpper t) p = 0 := by
  have hpos := sum_sq_pos_of_ne_zero ht
  set a := √(∑ i, t i ^ 2) with ha
  have ha0 : a ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have ha2 : a ^ 2 = ∑ i, t i ^ 2 := Real.sq_sqrt hpos.le
  have hK := cliffordSmooth_cliffordExpBoundary t
  have hL := cliffordSmooth_smoothDirac_cliffordExpBoundary t
  have hg : CliffordSmooth (fun y => (1 / 2 : ℝ) • (cliffordExpBoundary t y +
      (-a⁻¹) • smoothDirac (cliffordExpBoundary t) y)) := (hK.add (hL.real_smul _)).real_smul _
  refine smoothCKRightDirac_exp_smul_conj (c := -a) hg.differentiable_cliffordCoordinates
    (fun x => ?_) p
  rw [smoothDirac_half_add_smul_smoothDirac, ← ha2]
  have h : -a⁻¹ * a ^ 2 = -a := by field_simp
  rw [h]
  match_scalars <;> field_simp

/-- **The lower part is right monogenic** [BDS82, 15.5, p. 124], `t ≠ 0`. -/
theorem smoothCKRightDirac_cliffordExpConjLower {t : EuclideanPoint n} (ht : t ≠ 0)
    (p : ℝ × EuclideanPoint n) : smoothCKRightDirac (cliffordExpConjLower t) p = 0 := by
  have hpos := sum_sq_pos_of_ne_zero ht
  set a := √(∑ i, t i ^ 2) with ha
  have ha0 : a ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have ha2 : a ^ 2 = ∑ i, t i ^ 2 := Real.sq_sqrt hpos.le
  have hK := cliffordSmooth_cliffordExpBoundary t
  have hL := cliffordSmooth_smoothDirac_cliffordExpBoundary t
  have hg1 : CliffordSmooth (fun y => (1 / 2 : ℝ) • (cliffordExpBoundary t y +
      a⁻¹ • smoothDirac (cliffordExpBoundary t) y)) := (hK.add (hL.real_smul _)).real_smul _
  have hg : CliffordSmooth (fun y => (-(1 / 2) : ℝ) • (cliffordExpBoundary t y +
      a⁻¹ • smoothDirac (cliffordExpBoundary t) y)) := (hK.add (hL.real_smul _)).real_smul _
  refine smoothCKRightDirac_exp_smul_conj (c := a) hg.differentiable_cliffordCoordinates
    (fun x => ?_) p
  have hfun : (fun y => (-(1 / 2) : ℝ) • (cliffordExpBoundary t y +
      a⁻¹ • smoothDirac (cliffordExpBoundary t) y)) = fun y => (-1 : ℝ) • ((1 / 2 : ℝ) •
        (cliffordExpBoundary t y + a⁻¹ • smoothDirac (cliffordExpBoundary t) y)) := by
    funext y; rw [smul_smul]; norm_num
  rw [hfun, smoothDirac_const_smul_apply (hg1.differentiable_cliffordCoordinates x),
    smoothDirac_half_add_smul_smoothDirac, ← ha2]
  have h : a⁻¹ * a ^ 2 = a := by field_simp
  rw [h]
  match_scalars <;> field_simp

/-- **On `x₀ = 0`**, `E̊₂ − E̊₁ = ∏_{j=n}^{1} exp(−tⱼ xⱼ eⱼ)` [BDS82, 15.5, p. 124]. -/
theorem cliffordExpConjUpper_sub_cliffordExpConjLower_zero_fst (t x : EuclideanPoint n) :
    cliffordExpConjUpper t (0, x) - cliffordExpConjLower t (0, x) =
      cliffordExpProduct (-t) (List.finRange n).reverse x := by
  rw [← cliffordExpConj_eq_sub, cliffordExpConj_zero_fst]

end CliffordAnalysis
