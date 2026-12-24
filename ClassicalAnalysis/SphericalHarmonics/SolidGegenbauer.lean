/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.PoissonKernel
public import ClassicalAnalysis.Gegenbauer.Homogenization
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import ClassicalAnalysis.Gegenbauer.Rodrigues

/-!
# Solid Gegenbauer functions and the Laplacian of functions of `⟨x, y⟩` and `|x|²`

On a finite-dimensional real inner product space `E` of dimension `N`, the zonal harmonics of
[ADW21, (1.13), p. 6] are the two-point functions

`(|x||y|)ᵏ C_k^λ(w)`,   `w = ⟨x, y⟩/(|x||y|)`   (`solidGegenbauer`),

and `Z_k^λ(x, y) = (k + λ)/λ (|x||y|)ᵏ C_k^λ(w)` (`solidZonal`).  As functions they are the
weighted homogenization of `C_k^λ` at `q = ⟨x, y⟩`, `P = |x|²|y|²`
(`solidGegenbauer_eq_weightedHomogenization`), a polynomial in `x` and `y`, also where `x` or `y`
vanishes (with Lean's `0/0 = 0` the formula reads `C_k^λ(0) 0ᵏ` there, which is the value of the
polynomial).  For `λ = 1` and for `T_k` they satisfy the three-term recurrence
`G_{k+2} = 2⟨x, y⟩ G_{k+1} − |x|²|y|² G_k` (`solidGegenbauer_one_add_two`,
`solidChebyshev_add_two`), with `C¹_k = U_k` (`solidGegenbauer_one_eq_chebyshevU`).

The Laplacian of such functions is computed by one chain rule
(`laplacian_comp_innerNormSq`): for `G` of `(q, a)`, `C²` at `(⟨x, y⟩, |x|²)`,

`Δₓ G(⟨x, y⟩, |x|²) = |y|² G_qq + 4⟨x, y⟩ G_qa + 4|x|² G_aa + 2N G_a`,

through the gradient `G_q y + 2G_a x` and the trace of its derivative
(`laplacian_eq_sum_inner_of_hasFDerivAt`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Laplacian InnerProductSpace

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The solid Gegenbauer functions -/

/-- **The solid Gegenbauer function** `(|x||y|)ᵏ C_k^λ(⟨x, y⟩/(|x||y|))`. -/
def solidGegenbauer (μ : ℝ) (k : ℕ) (x y : E) : ℝ :=
  (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖) ^ k

/-- **The zonal harmonic** of [ADW21, (1.13)]: `Z_k^λ(x, y) = (k + λ)/λ (|x||y|)ᵏ C_k^λ(w)`. -/
def solidZonal (μ : ℝ) (k : ℕ) (x y : E) : ℝ :=
  (k + μ) / μ * solidGegenbauer μ k x y

/-- **The solid Chebyshev function** `(|x||y|)ᵖ T_p(⟨x, y⟩/(|x||y|))`; `2` times it is the planar
zonal harmonic `Z_p^0` of [ADW21, (1.14), p. 6]. -/
def solidChebyshev (p : ℕ) (x y : E) : ℝ :=
  (Polynomial.Chebyshev.T ℝ p).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖) ^ p

/-- The weighted homogenization of `C_k^μ` at `(q, P) = (ρt, ρ²)`. -/
theorem weightedHomogenization_gegenbauerPolynomial_mul_sq (μ : ℝ) (k : ℕ) (ρ t : ℝ) :
    weightedHomogenization k (gegenbauerPolynomial μ k) (ρ * t) (ρ ^ 2) =
      ρ ^ k * (gegenbauerPolynomial μ k).eval t :=
  weightedHomogenization_mul_sq (fun i hi => by
    by_contra h
    exact hi (by simp [coeff_gegenbauerPolynomial, h])) ρ t

/-- **The solid Gegenbauer function is a polynomial**: `(|x||y|)ᵏ C_k^μ(w)` is the weighted
homogenization `H_k C_k^μ(⟨x, y⟩, |x|²|y|²)`, for all `x`, `y`. -/
theorem solidGegenbauer_eq_weightedHomogenization (μ : ℝ) (k : ℕ) (x y : E) :
    solidGegenbauer μ k x y =
      weightedHomogenization k (gegenbauerPolynomial μ k) (inner ℝ x y) (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [show ‖x‖ ^ 2 * ‖y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 by ring]
  rcases eq_or_ne (‖x‖ * ‖y‖) 0 with hρ | hρ
  · have hxy : inner ℝ x y = 0 := by
      rcases mul_eq_zero.1 hρ with h | h
      · rw [norm_eq_zero.1 h, inner_zero_left]
      · rw [norm_eq_zero.1 h, inner_zero_right]
    have h0 := weightedHomogenization_gegenbauerPolynomial_mul_sq μ k 0 0
    rw [mul_zero] at h0
    rw [hρ, hxy, h0, solidGegenbauer, hρ, hxy, mul_comm, div_zero]
  · rw [show inner ℝ x y = (‖x‖ * ‖y‖) * (inner ℝ x y / (‖x‖ * ‖y‖)) by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hρ],
      weightedHomogenization_gegenbauerPolynomial_mul_sq, solidGegenbauer, mul_comm]

/-! ## Solid Gegenbauer and Chebyshev recurrences -/

section Recurrences

open Polynomial

/-- `w |x||y| = ⟨x, y⟩` for `w = ⟨x, y⟩/(|x||y|)`, also where `x` or `y` vanishes. -/
theorem inner_div_mul_norm_mul_norm (x y : E) :
    inner ℝ x y / (‖x‖ * ‖y‖) * (‖x‖ * ‖y‖) = inner ℝ x y := by
  rcases eq_or_ne (‖x‖ * ‖y‖) 0 with h | h
  · rw [h, mul_zero]
    rcases mul_eq_zero.1 h with h | h <;> simp [norm_eq_zero.1 h]
  · exact div_mul_cancel₀ _ h

private theorem solid_add_two {P : ℕ → ℝ[X]} (hP : ∀ k, P (k + 2) = 2 * X * P (k + 1) - P k)
    (x y : E) (k : ℕ) :
    (P (k + 2)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖) ^ (k + 2) =
      2 * inner ℝ x y * ((P (k + 1)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖) ^ (k + 1)) -
        ‖x‖ ^ 2 * ‖y‖ ^ 2 * ((P k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖) ^ k) := by
  have hs := inner_div_mul_norm_mul_norm x y
  set w := inner ℝ x y / (‖x‖ * ‖y‖)
  set r := ‖x‖ * ‖y‖
  rw [hP, ← hs, show ‖x‖ ^ 2 * ‖y‖ ^ 2 = r ^ 2 by ring]
  simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
  ring

/-- `C¹_k = U_k` read on the solid functions: `(|x||y|)ᵏ C¹_k(w) = (|x||y|)ᵏ U_k(w)`. -/
theorem solidGegenbauer_one_eq_chebyshevU (k : ℕ) (x y : E) :
    solidGegenbauer 1 k x y =
      (Chebyshev.U ℝ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖) ^ k := by
  rw [solidGegenbauer, gegenbauerPolynomial_one_eq_chebyshev_U]

/-- The three-term recurrence of `(|x||y|)ᵏ C¹_k(w)`:
`G_{k+2} = 2⟨x, y⟩ G_{k+1} − |x|²|y|² G_k`. -/
theorem solidGegenbauer_one_add_two (k : ℕ) (x y : E) :
    solidGegenbauer 1 (k + 2) x y =
      2 * inner ℝ x y * solidGegenbauer 1 (k + 1) x y -
        ‖x‖ ^ 2 * ‖y‖ ^ 2 * solidGegenbauer 1 k x y := by
  simp only [solidGegenbauer_one_eq_chebyshevU]
  refine solid_add_two (P := fun k : ℕ => Chebyshev.U ℝ (k : ℤ)) (fun k => ?_) x y k
  rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, Chebyshev.U_add_two]

/-- `(|x||y|)⁰ C¹_0(w) = 1`. -/
theorem solidGegenbauer_one_zero (x y : E) : solidGegenbauer 1 0 x y = 1 := by
  simp [solidGegenbauer]

/-- `(|x||y|) C¹_1(w) = 2⟨x, y⟩`. -/
theorem solidGegenbauer_one_one (x y : E) : solidGegenbauer 1 1 x y = 2 * inner ℝ x y := by
  have hs := inner_div_mul_norm_mul_norm x y
  rw [solidGegenbauer, gegenbauerPolynomial_one, pow_one]
  simp only [eval_mul, eval_C, eval_X]
  linear_combination 2 * hs

/-- The three-term recurrence of `(|x||y|)ᵏ T_k(w)`. -/
theorem solidChebyshev_add_two (k : ℕ) (x y : E) :
    solidChebyshev (k + 2) x y =
      2 * inner ℝ x y * solidChebyshev (k + 1) x y - ‖x‖ ^ 2 * ‖y‖ ^ 2 * solidChebyshev k x y := by
  refine solid_add_two (P := fun k : ℕ => Chebyshev.T ℝ (k : ℤ)) (fun k => ?_) x y k
  rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, Chebyshev.T_add_two]

/-- `(|x||y|)⁰ T_0(w) = 1`. -/
theorem solidChebyshev_zero (x y : E) : solidChebyshev 0 x y = 1 := by
  simp [solidChebyshev]

/-- `(|x||y|) T_1(w) = ⟨x, y⟩`. -/
theorem solidChebyshev_one (x y : E) : solidChebyshev 1 x y = inner ℝ x y := by
  rw [solidChebyshev, Nat.cast_one, Chebyshev.T_one, eval_X, pow_one, inner_div_mul_norm_mul_norm]

end Recurrences

/-! ## The Laplacian of `G(⟨x, y⟩, |x|²)` -/

/-- The map `x ↦ (⟨x, y⟩, |x|²)`. -/
def innerNormSqMap (y x : E) : ℝ × ℝ := (inner ℝ x y, ‖x‖ ^ 2)

/-- Its derivative `h ↦ (⟨y, h⟩, 2⟨x, h⟩)`. -/
def innerNormSqMapDeriv (y x : E) : E →L[ℝ] ℝ × ℝ :=
  (innerSL ℝ y).prod (2 • innerSL ℝ x)

theorem innerNormSqMapDeriv_apply (y x h : E) :
    innerNormSqMapDeriv y x h = (inner ℝ h y, 2 * inner ℝ h x) := by
  simp [innerNormSqMapDeriv, real_inner_comm]

theorem hasFDerivAt_innerNormSqMap (y x : E) :
    HasFDerivAt (innerNormSqMap y) (innerNormSqMapDeriv y x) x := by
  have h1 : HasFDerivAt (fun z : E => inner ℝ z y) (innerSL ℝ y) x := by
    have : (fun z : E => inner ℝ z y) = fun z => innerSL ℝ y z := by
      funext z; simp [real_inner_comm]
    rw [this]
    exact (innerSL ℝ y).hasFDerivAt
  exact h1.prodMk (hasStrictFDerivAt_norm_sq x).hasFDerivAt

theorem continuous_innerNormSqMap (y : E) : Continuous (innerNormSqMap y) := by
  unfold innerNormSqMap
  fun_prop

/-- The second partial derivatives of `G` at `p`, `D²G(p)(u, v)`. -/
private theorem fderiv_fderiv_pair (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (a b c d : ℝ) :
    fderiv ℝ (fderiv ℝ G) p (a, b) (c, d) =
      a * c * fderiv ℝ (fderiv ℝ G) p (1, 0) (1, 0) +
        a * d * fderiv ℝ (fderiv ℝ G) p (1, 0) (0, 1) +
        b * c * fderiv ℝ (fderiv ℝ G) p (0, 1) (1, 0) +
        b * d * fderiv ℝ (fderiv ℝ G) p (0, 1) (0, 1) := by
  have hab : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
  have hcd : ((c, d) : ℝ × ℝ) = c • ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hab, hcd]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  ring

private theorem fderiv_pair (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ G p (a, b) = a * fderiv ℝ G p (1, 0) + b * fderiv ℝ G p (0, 1) := by
  have hab : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

variable [FiniteDimensional ℝ E]

/-- **The two-point Laplacian** `Δ_y Δ_x` of [ADW21, §3], on functions `F(x, y)`:
`(Δ_y Δ_x F)(x, y) = Δ_y [y' ↦ Δ_x [x' ↦ F(x', y')](x)](y)`. -/
def laplacianXY (F : E → E → ℝ) : E → E → ℝ :=
  fun x y => Δ (fun y' => Δ (fun x' => F x' y') x) y


/-- **The Laplacian of a function of `⟨x, y⟩` and `|x|²`**: for `G` `C²` at
`p = (⟨x, y⟩, |x|²)`, with `N = dim E`,
`Δₓ G(⟨x, y⟩, |x|²) = |y|² G_qq(p) + 4⟨x, y⟩ G_qa(p) + 4|x|² G_aa(p) + 2N G_a(p)`. -/
theorem laplacian_comp_innerNormSqMap {G : ℝ × ℝ → ℝ} {x y : E}
    (hG : ContDiffAt ℝ 2 G (innerNormSqMap y x)) :
    Δ (fun z => G (innerNormSqMap y z)) x =
      ‖y‖ ^ 2 * fderiv ℝ (fderiv ℝ G) (innerNormSqMap y x) (1, 0) (1, 0) +
        4 * inner ℝ x y * fderiv ℝ (fderiv ℝ G) (innerNormSqMap y x) (1, 0) (0, 1) +
        4 * ‖x‖ ^ 2 * fderiv ℝ (fderiv ℝ G) (innerNormSqMap y x) (0, 1) (0, 1) +
        2 * Module.finrank ℝ E * fderiv ℝ G (innerNormSqMap y x) (0, 1) := by
  set p := innerNormSqMap y x with hp
  set A := fderiv ℝ (fderiv ℝ G) p with hA
  set Ga := fderiv ℝ G p (0, 1) with hGa
  -- the gradient `v(z) = G_q y + 2 G_a z`
  set v : E → E := fun z => fderiv ℝ G (innerNormSqMap y z) (1, 0) • y +
    (2 * fderiv ℝ G (innerNormSqMap y z) (0, 1)) • z with hv
  have hGd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ G q := by
    filter_upwards [hG.eventually (by simp)] with q (hq : ContDiffAt ℝ 2 G q)
    exact hq.differentiableAt (by norm_num)
  have hGd' : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ G (innerNormSqMap y z) :=
    (continuous_innerNormSqMap y).continuousAt.eventually hGd
  have h1 : ∀ᶠ z in 𝓝 x, HasFDerivAt (fun z => G (innerNormSqMap y z)) (innerSL ℝ (v z)) z := by
    filter_upwards [hGd'] with z hz
    have h := hz.hasFDerivAt.comp z (hasFDerivAt_innerNormSqMap y z)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun h' => ?_)
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerNormSqMapDeriv_apply,
      hv, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [fderiv_pair, real_inner_comm y h', real_inner_comm z h']
    ring
  -- the derivative of the gradient at `x`
  have hfd : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD : ∀ u : ℝ × ℝ, HasFDerivAt (fun z => fderiv ℝ G (innerNormSqMap y z) u)
      (A.flip u ∘L innerNormSqMapDeriv y x) x := by
    intro u
    have h := (hfd.hasFDerivAt.comp x (hasFDerivAt_innerNormSqMap y x))
    have h' := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x h
    exact h'.congr_fderiv (ContinuousLinearMap.ext fun h'' => rfl)
  set Dv : E →L[ℝ] E :=
    ContinuousLinearMap.smulRight (A.flip (1, 0) ∘L innerNormSqMapDeriv y x) y +
      ContinuousLinearMap.smulRight ((2 : ℝ) • (A.flip (0, 1) ∘L innerNormSqMapDeriv y x)) x +
      (2 * Ga) • ContinuousLinearMap.id ℝ E with hDv
  have hvd : HasFDerivAt v Dv x := by
    have hA' := (hD (1, 0)).smul_const y
    have hB := ((hD (0, 1)).const_mul (2 : ℝ)).smul (hasFDerivAt_id (𝕜 := ℝ) x)
    refine (hA'.add hB).congr_fderiv (ContinuousLinearMap.ext fun h' => ?_)
    simp only [hDv, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, id, hGa, hp]
    rw [add_assoc, add_comm (((2 : ℝ) * _) • h')]
  rw [laplacian_eq_sum_inner_of_hasFDerivAt h1 hvd (stdOrthonormalBasis ℝ E)]
  set b := stdOrthonormalBasis ℝ E
  have hsym : A (0, 1) (1, 0) = A (1, 0) (0, 1) :=
    hG.isSymmSndFDerivAt (by simp) _ _
  have hterm : ∀ i, inner ℝ (Dv (b i)) (b i) =
      A (1, 0) (1, 0) * (inner ℝ y (b i) * inner ℝ (b i) y) +
        4 * A (1, 0) (0, 1) * (inner ℝ x (b i) * inner ℝ (b i) y) +
        4 * A (0, 1) (0, 1) * (inner ℝ x (b i) * inner ℝ (b i) x) +
        2 * Ga * inner ℝ (b i) (b i) := by
    intro i
    simp only [hDv, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, innerNormSqMapDeriv_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    rw [fderiv_fderiv_pair G p (inner ℝ (b i) y) (2 * inner ℝ (b i) x) 1 0,
      fderiv_fderiv_pair G p (inner ℝ (b i) y) (2 * inner ℝ (b i) x) 0 1, ← hA, hsym,
      real_inner_comm (b i) y, real_inner_comm (b i) x, real_inner_comm x (b i)]
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_inner_mul_inner,
    real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, real_inner_comm y x]
  ring

end ClassicalAnalysis
