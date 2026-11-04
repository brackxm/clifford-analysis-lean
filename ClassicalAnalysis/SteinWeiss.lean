/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Stein–Weiss inequality and subharmonic powers of the modulus

Clifford-free statements on real inner product spaces.

* **The pointwise inequality** (`card_mul_sum_inner_sq_le`): for linear isometries `L₁, …, Lₙ` of
  `W` with `⟨Lᵢw, Lⱼw⟩ = 0` for `i ≠ j`, vectors `aᵢ` with `∑ Lᵢaᵢ = 0` and any `u`,
  `n ∑ ⟨u, aᵢ⟩² ≤ (n − 1) |u|² ∑ |aᵢ|²`. For the derivatives `aᵢ = ∂ᵢf` of a solution of a
  generalized Cauchy–Riemann system `∑ Lᵢ∂ᵢf = 0` this is the inequality
  `|∇|f||² ≤ (n − 1)/n |∇f|²` of Stein and Weiss.
* **Subharmonic powers** (`laplacian_rpow_normSq_add_nonneg`): for `F` harmonic and `C²` at `x`
  with `(2 − q) ∑ ⟨F, ∂ᵢF⟩² ≤ |F|² ∑ |∂ᵢF|²` there, `0 < q`, `0 < ε`, the Laplacian of
  `(|F|² + ε)^{q/2}` is `≥ 0` at `x`; with the pointwise inequality, `q ≥ (n − 2)/(n − 1)` will do.

## The argument

With `bᵢ = ⟨u, aᵢ⟩`, `N = |u|²`, `w = ∑ bᵢ Lᵢu` and `aᵢ' = aᵢ − (bᵢ/N) u ⊥ u`: `|w|² = N|b|²`,
`⟨w, Lᵢu⟩ = N bᵢ`, and `∑ Lᵢaᵢ = 0` gives `w = −N ∑ Lᵢaᵢ'`, so
`|b|² = −∑ ⟨w − bᵢLᵢu, Lᵢaᵢ'⟩` as `⟨Lᵢu, Lᵢaᵢ'⟩ = ⟨u, aᵢ'⟩ = 0`; Cauchy–Schwarz with
`∑ |w − bᵢLᵢu|² = (n − 1)N|b|²` and `∑ |aᵢ'|² = ∑ |aᵢ|² − |b|²/N` closes it. For the Laplacian,
the second derivative along each `bᵢ` of `S^{q/2}`, `S = |F|² + ε`, is
`q(q − 2) S^{q/2−2} ⟨F, ∂ᵢF⟩² + q S^{q/2−1} (|∂ᵢF|² + ⟨F, ∂ᵢ∂ᵢF⟩)`, and `∑ ∂ᵢ∂ᵢF = ΔF = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Laplacian InnerProductSpace

namespace ClassicalAnalysis

section Algebra

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]

/-- **The pointwise Stein–Weiss inequality**: for linear isometries `Lᵢ` with
`⟨Lᵢw, Lⱼw⟩ = 0`, `i ≠ j`, and `∑ Lᵢaᵢ = 0`, `n ∑ ⟨u, aᵢ⟩² ≤ (n − 1) |u|² ∑ |aᵢ|²`. -/
theorem card_mul_sum_inner_sq_le (L : ι → W →ₗᵢ[ℝ] W)
    (horth : ∀ i j w, i ≠ j → inner ℝ (L i w) (L j w) = 0) (a : ι → W)
    (ha : ∑ i, L i (a i) = 0) (u : W) :
    (Fintype.card ι : ℝ) * ∑ i, inner ℝ u (a i) ^ 2 ≤
      (Fintype.card ι - 1) * ‖u‖ ^ 2 * ∑ i, ‖a i‖ ^ 2 := by
  classical
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  set N := ‖u‖ ^ 2 with hNdef
  have hN : 0 < N := by positivity
  set b : ι → ℝ := fun i => inner ℝ u (a i)
  set B := ∑ i, b i ^ 2
  set S := ∑ i, ‖a i‖ ^ 2
  set n : ℝ := (Fintype.card ι : ℝ)
  set a' : ι → W := fun i => a i - (b i / N) • u
  set w : W := ∑ i, b i • L i u
  have hLL : ∀ i j, inner ℝ (L i u) (L j u) = if i = j then N else 0 := fun i j => by
    split_ifs with h
    · subst h; rw [LinearIsometry.inner_map_map, real_inner_self_eq_norm_sq]
    · exact horth i j u h
  have hwL : ∀ j, inner ℝ w (L j u) = b j * N := fun j => by
    simp only [w, sum_inner, real_inner_smul_left, hLL]
    simp
  have hww : ‖w‖ ^ 2 = N * B := by
    rw [← real_inner_self_eq_norm_sq]
    have e : inner ℝ w w = inner ℝ w (∑ i, b i • L i u) := rfl
    rw [e, inner_sum]
    simp only [real_inner_smul_right, hwL, B, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hua' : ∀ i, inner ℝ u (a' i) = 0 := fun i => by
    simp only [a', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, b]
    field_simp
    ring
  have hw : w = -N • ∑ i, L i (a' i) := by
    have : ∑ i, L i (a' i) = -(N⁻¹ • w) := by
      simp only [a', map_sub, map_smul, Finset.sum_sub_distrib, ha, zero_sub, w,
        Finset.smul_sum, smul_smul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul]
    rw [this, smul_neg, neg_smul, neg_neg, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
  -- `N B = −N ∑ ⟨w − bᵢ Lᵢ u, Lᵢ aᵢ'⟩`
  have hkey : B = -∑ i, inner ℝ (w - b i • L i u) (L i (a' i)) := by
    have h1 : ∀ i, inner ℝ (w - b i • L i u) (L i (a' i)) = inner ℝ w (L i (a' i)) := fun i => by
      rw [inner_sub_left, real_inner_smul_left, LinearIsometry.inner_map_map, hua', mul_zero,
        sub_zero]
    simp only [h1]
    have h2 : N * B = inner ℝ w w := by rw [real_inner_self_eq_norm_sq, hww]
    have h3 : inner ℝ w w = -N * ∑ i, inner ℝ w (L i (a' i)) := by
      calc inner ℝ w w = inner ℝ w (-N • ∑ i, L i (a' i)) := by rw [← hw]
        _ = -N * ∑ i, inner ℝ w (L i (a' i)) := by rw [real_inner_smul_right, inner_sum]
    have := h2.trans h3
    have : N * B = N * -∑ i, inner ℝ w (L i (a' i)) := by rw [this]; ring
    exact mul_left_cancel₀ hN.ne' this
  -- Cauchy–Schwarz
  have hx : ∀ i, ‖w - b i • L i u‖ ^ 2 = N * B - N * b i ^ 2 := fun i => by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, hww, real_inner_smul_right, hwL, real_inner_smul_left,
      real_inner_comm, hwL, real_inner_smul_left, real_inner_smul_right, hLL, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    ring
  have hy : ∀ i, ‖a' i‖ ^ 2 = ‖a i‖ ^ 2 - b i ^ 2 / N := fun i => by
    rw [← real_inner_self_eq_norm_sq, show a' i = a i - (b i / N) • u from rfl, inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    rw [← hNdef]
    field_simp
    have hc : inner ℝ (a i) u = b i := real_inner_comm u (a i)
    rw [hc]
    ring
  have hle : B ≤ ∑ i, ‖w - b i • L i u‖ * ‖a' i‖ := by
    rw [hkey, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [LinearIsometry.norm_map]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖w - b i • L i u‖)
    (fun i => ‖a' i‖)
  simp only [hx, hy, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hCS
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hCS
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq : B ^ 2 ≤ (N * (n * B) - N * B) * (S - B / N) :=
    (pow_le_pow_left₀ hB0 hle 2).trans hCS
  have hS : B / N ≤ S := by
    have : ∀ i, b i ^ 2 ≤ N * ‖a i‖ ^ 2 := fun i => by
      have := abs_real_inner_le_norm u (a i)
      have h := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs, mul_pow] at h
      exact h
    rw [div_le_iff₀ hN, mul_comm]
    simp only [B, S, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => this i
  rcases hB0.lt_or_eq with hBp | hB
  · have h1 : B ≤ (n - 1) * (N * S - B) := by
      have e : (N * (n * B) - N * B) * (S - B / N) = B * ((n - 1) * (N * S - B)) := by
        field_simp
      rw [e, pow_two] at hsq
      exact le_of_mul_le_mul_left hsq hBp
    nlinarith
  · rw [← hB, mul_zero]
    have : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases (Fintype.card ι).eq_zero_or_pos with h0 | hpos
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
      simp [S]
    · have : (1 : ℝ) ≤ n := by simp only [n]; exact_mod_cast hpos
      have : 0 ≤ n - 1 := by linarith
      positivity

end Algebra

section Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [FiniteDimensional ℝ E] in
/-- The derivative of `t ↦ ∂ₑF(x + te)` at `0` is `∂ₑ∂ₑF(x)`, `F` `C²` at `x`. -/
theorem hasDerivAt_fderiv_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V}
    {x : E} (hF : ContDiffAt ℝ 2 F x) (e : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ F (x + t • e) e) (fderiv ℝ (fderiv ℝ F) x e e) 0 := by
  have hline : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hL : HasDerivAt (fun t : ℝ => fderiv ℝ F (x + t • e)) (fderiv ℝ (fderiv ℝ F) x e) 0 :=
    hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  exact hL.clm_apply (hasDerivAt_const 0 e) |>.congr_deriv (by simp)

omit [FiniteDimensional ℝ E] in
/-- `(|F|² + ε)^{q/2}` is `C²` where `F` is, `ε > 0`. -/
theorem contDiffAt_rpow_normSq_add {F : E → W} {x : E} (hF : ContDiffAt ℝ 2 F x) {ε : ℝ}
    (hε : 0 < ε) (q : ℝ) : ContDiffAt ℝ 2 (fun y => (‖F y‖ ^ 2 + ε) ^ (q / 2)) x :=
  (hF.norm_sq ℝ |>.add contDiffAt_const).rpow_const_of_ne (by positivity)

/-- **Subharmonic powers of the modulus**: for `F` `C²` and harmonic at `x` with
`(2 − q) ∑ ⟨F, ∂ᵢF⟩² ≤ |F|² ∑ |∂ᵢF|²` there, `q > 0`, `ε > 0`,
`Δ (|F|² + ε)^{q/2} ≥ 0` at `x`. -/
theorem laplacian_rpow_normSq_add_nonneg {F : E → W} {x : E} (hF : ContDiffAt ℝ 2 F x)
    (hΔ : Δ F x = 0) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    (hSW : (2 - q) * ∑ i, inner ℝ (F x) (fderiv ℝ F x (b i)) ^ 2 ≤
      ‖F x‖ ^ 2 * ∑ i, ‖fderiv ℝ F x (b i)‖ ^ 2) :
    0 ≤ Δ (fun y => (‖F y‖ ^ 2 + ε) ^ (q / 2)) x := by
  set u : E → ℝ := fun y => (‖F y‖ ^ 2 + ε) ^ (q / 2)
  set S : E → ℝ := fun y => ‖F y‖ ^ 2 + ε
  have hS0 : ∀ y, 0 < S y := fun y => by positivity
  have hu2 : ContDiffAt ℝ 2 u x := contDiffAt_rpow_normSq_add hF hε q
  have hFd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    (hF.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  -- the first derivative of `u`
  have hu1 : ∀ y, DifferentiableAt ℝ F y → ∀ e, fderiv ℝ u y e =
      q / 2 * S y ^ (q / 2 - 1) * (2 * inner ℝ (F y) (fderiv ℝ F y e)) := fun y hy e => by
    have h := (hy.hasFDerivAt.norm_sq.add_const ε).rpow_const (p := q / 2) (Or.inl (hS0 y).ne')
    rw [h.fderiv]
    simp [S]
  -- the second derivative along `e`
  have hsec : ∀ e, fderiv ℝ (fderiv ℝ u) x e e =
      q * (q - 2) * S x ^ (q / 2 - 2) * inner ℝ (F x) (fderiv ℝ F x e) ^ 2 +
        q * S x ^ (q / 2 - 1) * (‖fderiv ℝ F x e‖ ^ 2 +
          inner ℝ (F x) (fderiv ℝ (fderiv ℝ F) x e e)) := fun e => by
    have hline : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hγ : HasDerivAt (fun t : ℝ => F (x + t • e)) (fderiv ℝ F x e) 0 := by
      have := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
        (by simp)
      exact this
    have hδ := hasDerivAt_fderiv_line hF e
    have hσ : HasDerivAt (fun t : ℝ => S (x + t • e)) (2 * inner ℝ (F x) (fderiv ℝ F x e)) 0 := by
      have := hγ.norm_sq.add_const ε
      simpa [S] using this
    have hpow : HasDerivAt (fun t : ℝ => S (x + t • e) ^ (q / 2 - 1))
        (2 * inner ℝ (F x) (fderiv ℝ F x e) * (q / 2 - 1) * S x ^ (q / 2 - 1 - 1)) 0 := by
      have := hσ.rpow_const (p := q / 2 - 1) (Or.inl (by simpa using (hS0 x).ne'))
      simpa using this
    have hin : HasDerivAt (fun t : ℝ => inner ℝ (F (x + t • e)) (fderiv ℝ F (x + t • e) e))
        (inner ℝ (F x) (fderiv ℝ (fderiv ℝ F) x e e) + inner ℝ (fderiv ℝ F x e) (fderiv ℝ F x e))
        0 := by
      have := hγ.inner ℝ hδ
      simpa using this
    have hg := (hpow.const_mul (q / 2)).mul (hin.const_mul 2)
    have hev : (fun t : ℝ => fderiv ℝ u (x + t • e) e) =ᶠ[𝓝 0] fun t =>
        q / 2 * S (x + t • e) ^ (q / 2 - 1) *
          (2 * inner ℝ (F (x + t • e)) (fderiv ℝ F (x + t • e) e)) := by
      have : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (x + t • e) :=
        hline.continuousAt.tendsto.eventually (by simpa using hFd)
      filter_upwards [this] with t ht
      exact hu1 _ ht e
    have h1 : HasDerivAt (fun t : ℝ => q / 2 * S (x + t • e) ^ (q / 2 - 1) *
          (2 * inner ℝ (F (x + t • e)) (fderiv ℝ F (x + t • e) e)))
        (fderiv ℝ (fderiv ℝ u) x e e) 0 :=
      (hasDerivAt_fderiv_line hu2 e).congr_of_eventuallyEq hev.symm
    have h2 := hg.unique h1
    rw [← h2]
    simp only [zero_smul, add_zero]
    rw [show q / 2 - 1 - 1 = q / 2 - 2 by ring, real_inner_self_eq_norm_sq]
    ring
  -- the sum over the basis
  have hΔF : ∑ i, fderiv ℝ (fderiv ℝ F) x (b i) (b i) = 0 := by
    rw [← hΔ, laplacian_eq_iteratedFDeriv_orthonormalBasis F b]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hB : ∑ i, inner ℝ (F x) (fderiv ℝ (fderiv ℝ F) x (b i) (b i)) = 0 := by
    rw [← inner_sum, hΔF, inner_zero_right]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsec]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, hB,
    add_zero]
  have hSx := hS0 x
  have hpow : S x ^ (q / 2 - 1) = S x ^ (q / 2 - 2) * S x := by
    rw [← Real.rpow_add_one hSx.ne']; ring_nf
  rw [hpow]
  have hP : 0 < S x ^ (q / 2 - 2) := Real.rpow_pos_of_pos hSx _
  have hFS : ‖F x‖ ^ 2 ≤ S x := by simp [S]; linarith
  have hA : 0 ≤ ∑ i, ‖fderiv ℝ F x (b i)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have : (2 - q) * ∑ i, inner ℝ (F x) (fderiv ℝ F x (b i)) ^ 2 ≤
      S x * ∑ i, ‖fderiv ℝ F x (b i)‖ ^ 2 := hSW.trans (mul_le_mul_of_nonneg_right hFS hA)
  have e : q * (q - 2) * S x ^ (q / 2 - 2) * ∑ i, inner ℝ (F x) (fderiv ℝ F x (b i)) ^ 2 +
      q * (S x ^ (q / 2 - 2) * S x) * ∑ i, ‖fderiv ℝ F x (b i)‖ ^ 2 =
      q * S x ^ (q / 2 - 2) * (S x * ∑ i, ‖fderiv ℝ F x (b i)‖ ^ 2 -
        (2 - q) * ∑ i, inner ℝ (F x) (fderiv ℝ F x (b i)) ^ 2) := by ring
  rw [e]
  exact mul_nonneg (mul_nonneg hq.le hP.le) (by linarith)

end Laplacian

end ClassicalAnalysis
