/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Scalar.FischerTheorem
public import Mathlib.RingTheory.Flat.Basic

/-!
# The pseudo-harmonic decomposition and the pseudo-Dirac operator

[BCRS89, §4, pp. 300–301] replaces the Euclidean `r² = ∑ xᵢ²` by its pseudo-Euclidean
counterpart `r̃² = ∑ βᵢ xᵢ²` (`pseudoRadiusSq`), the `βᵢ` real and non-zero, and the
Laplacian by the pseudo-Laplacian `Δ̃ = ∑ (1/βᵢ) ∂²_{xᵢ}` (`pseudoLaplacian`), and states the
decomposition of a homogeneous polynomial of degree `k`

`f_k = h̃_k + r̃² h̃_{k−2} + ⋯ + r̃^{2[k/2]} h̃_{k−2[k/2]}`,   `Δ̃ h̃_j = 0`,

(`exists_pseudoHarmonic_decomposition`, with `(r̃²)ⁱ` for `r̃^{2i}`), unique
(`pseudoHarmonic_decomposition_unique`), from the one-step splitting
`P_{j+2} = r̃² P_j ⊕ (ker Δ̃ ∩ P_{j+2})` (`exists_pseudoHarmonic_step`,
`pseudoHarmonic_step_unique`).  Of the "classical formulae … about Laplacians of homogeneous
polynomials" that the source says go through, the one its algorithm rests on
[BCRS89, §1, p. 298] is proved for `Δ̃`: `Δ̃(r̃² f) = (2n + 4d) f + r̃² Δ̃ f` for `f` of degree `d`
(`pseudoLaplacian_pseudoRadiusSq_mul`), hence
`Δ̃(r̃^{2l} h_{k−2l}) = 2l(2k − 2l + n − 2) r̃^{2l−2} h_{k−2l}` for `Δ̃ h = 0`
(`pseudoLaplacian_pseudoRadiusSq_pow_succ_mul`).  The source then introduces the Clifford
algebra `R_{p,q}` over `R^{p+q}` with `eᵢeⱼ + eⱼeᵢ = 2δᵢⱼβᵢ` — mathlib's `CliffordAlgebra` of
the weighted sum of squares `Q(x) = ∑ βᵢ xᵢ²` (`pseudoBasis_mul_self`,
`pseudoBasis_mul_add_swap`) — and observes that for `x = ∑ xᵢ eᵢ`,
`x² = r̃²` (`pseudoPosition_mul_self`), and that the pseudo-Dirac operator
`D̃ = ∑ eᵢ⁻¹ ∂_{xᵢ}` (`pseudoDirac`, `pseudoBasisInv_mul_pseudoBasis`) has `D̃² = Δ̃`
(`pseudoDirac_mul_self`).

## The argument

The source says only that "all classical formulae … go through".  Here the decomposition is
transported from Fischer's theorem (`Scalar/FischerTheorem.lean`) by the diagonal change of
variables `T xᵢ = cᵢ xᵢ`, `cᵢ = |βᵢ|^{−1/2}` (`diagonalScaling`): by the chain rule
`∂ᵢ (T p) = cᵢ T(∂ᵢ p)` (`pderiv_diagonalScaling`), `T r̃² = ∑ (sign βᵢ) xᵢ² =: q`
(`diagonalScaling_pseudoRadiusSq`), and `q(∂) T = T Δ̃` (`fischerOperator_signedForm`),
because `βᵢ cᵢ⁴ = 1/βᵢ`.  `T` is invertible (`diagonalScaling_inv_comp`) and keeps degrees, so
Fischer's splitting `P_{j+2} = q P_j ⊕ ker q(∂)` for the form `q ≠ 0` pulls back to the
pseudo-harmonic one.  The two squares `x²` and `D̃²` are one algebraic fact
(`sum_mul_sum_eq_of_anticommute`): if the `aᵢ` anticommute pairwise and commute with the
pairwise commuting `bᵢ`, then `(∑ aᵢbᵢ)² = ∑ aᵢ² bᵢ²`.

## Deviations from the source

* The source takes the `βᵢ` "of different signature", the `p` negative ones first; nothing here
  needs either, so every family of non-zero `βᵢ` is allowed, the Euclidean `βᵢ = 1` included.
* The source prints `D̃ = ∑_{i=1}^{p} eᵢ⁻¹ ∂_{xᵢ}` and then `= −∑_{i=1}^{p} (eᵢ/aᵢ)∂_{xᵢ}
  + ∑_{i=p+1}^{p+q} (eᵢ/aᵢ)∂_{xᵢ}`; the first upper limit `p` is a misprint for `p + q`, as the
  second expression and `D̃² = Δ̃` show.  The operator here sums over all `n = p + q` indices.
* Clifford-valued polynomials are `R_{p,q} ⊗ ℝ[x₁, …, xₙ]`, as `CliffordPolynomial` is for
  `Cl_{0,n}`; the pseudo-Dirac operator acts on the polynomial factor by `∂ᵢ` and on the
  Clifford factor by left multiplication.
* The pseudo-monogenic decompositions (a)–(d) on p. 301, and the inversions (b)–(c) of §5,
  p. 302, are `Polynomial/PseudoMonogenicFischer.lean`.
-/

@[expose] public section

open scoped BigOperators TensorProduct

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

/-! ### The pseudo-Euclidean radius and the pseudo-Laplacian -/

/-- The pseudo-Euclidean squared radius `r̃² = ∑ βᵢ xᵢ²` [BCRS89, §4, p. 301]. -/
def pseudoRadiusSq {n : ℕ} (β : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, C (β i) * X i ^ 2

@[deprecated (since := "2026-11-18")] alias pseudoRadiusSquared := pseudoRadiusSq

/-- The pseudo-Laplacian `Δ̃ = ∑ (1/βᵢ) ∂²_{xᵢ}` [BCRS89, §4, p. 301]. -/
def pseudoLaplacian {n : ℕ} (β : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ i, (β i)⁻¹ • ((pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap)

/-- `Δ̃ p = ∑ (1/βᵢ) ∂ᵢ∂ᵢ p`, unfolding the sum of linear maps. -/
theorem pseudoLaplacian_apply {n : ℕ} (β : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    pseudoLaplacian β p = ∑ i, (β i)⁻¹ • pderiv i (pderiv i p) := by
  simp [pseudoLaplacian, LinearMap.sum_apply]

/-- For `βᵢ = 1` the pseudo-Laplacian is the Laplacian. -/
theorem pseudoLaplacian_one {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    pseudoLaplacian (fun _ => (1 : ℝ)) p = scalarLaplacian p := by
  simp [pseudoLaplacian_apply, scalarLaplacian_apply]

/-- For `βᵢ = 1` the pseudo-Euclidean radius is the Euclidean one. -/
theorem pseudoRadiusSq_one (n : ℕ) :
    pseudoRadiusSq (fun _ : Fin n => (1 : ℝ)) = scalarRadiusSq n := by
  simp [pseudoRadiusSq, scalarRadiusSq, ClassicalAnalysis.polyRadiusSq]

@[deprecated (since := "2026-11-18")] alias pseudoRadiusSquared_one := pseudoRadiusSq_one

/-- `r̃²` is homogeneous of degree `2`. -/
theorem pseudoRadiusSq_isHomogeneous {n : ℕ} (β : Fin n → ℝ) :
    (pseudoRadiusSq β).IsHomogeneous 2 := by
  unfold pseudoRadiusSq
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X_pow i 2).C_mul _

@[deprecated (since := "2026-11-18")]
alias pseudoRadiusSquared_isHomogeneous := pseudoRadiusSq_isHomogeneous

/-- The coefficient of `xᵢ²` in `∑ γₖ xₖ²` is `γᵢ`. -/
theorem coeff_sum_C_mul_X_sq {n : ℕ} (γ : Fin n → ℝ) (i : Fin n) :
    (∑ k, C (γ k) * X k ^ 2).coeff (Finsupp.single i 2) = γ i := by
  classical
  rw [coeff_sum, Finset.sum_eq_single i]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro k _ hk
    have hne : Finsupp.single k 2 ≠ Finsupp.single i 2 := fun h =>
      hk (Finsupp.single_left_injective (by norm_num) h)
    simp [coeff_C_mul, coeff_X_pow, hne]
  · simp

/-- `∑ γₖ xₖ² ≠ 0` as soon as one `γᵢ ≠ 0`. -/
theorem sum_C_mul_X_sq_ne_zero {n : ℕ} {γ : Fin n → ℝ} {i : Fin n} (hγ : γ i ≠ 0) :
    ∑ k, C (γ k) * X k ^ 2 ≠ 0 := by
  intro h
  have := coeff_sum_C_mul_X_sq γ i
  rw [h] at this
  exact hγ (by simpa using this.symm)

/-! ### The diagonal change of variables -/

/-- The diagonal substitution `xᵢ ↦ cᵢ xᵢ`. -/
def diagonalScaling {n : ℕ} (c : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval fun i => C (c i) * X i

/-- `T xᵢ = cᵢ xᵢ`. -/
@[simp]
theorem diagonalScaling_X {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    diagonalScaling c (X i) = C (c i) * X i := by
  simp [diagonalScaling]

/-- **The chain rule for the diagonal substitution**: `∂ᵢ (T p) = cᵢ T(∂ᵢ p)`. -/
theorem pderiv_diagonalScaling {n : ℕ} (c : Fin n → ℝ) (i : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    pderiv i (diagonalScaling c p) = C (c i) * diagonalScaling c (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [diagonalScaling]
  | add p q hp hq => simp [hp, hq, mul_add]
  | mul_X p k hp =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, diagonalScaling_X, map_add,
        pderiv_C, mul_zero, add_zero]
      by_cases h : i = k
      · subst h
        simp only [pderiv_X_self, map_one]
        ring
      · simp only [pderiv_X_of_ne (Ne.symm h), map_zero]
        ring

/-- `T` keeps homogeneity. -/
theorem _root_.MvPolynomial.IsHomogeneous.diagonalScaling {n d : ℕ} (c : Fin n → ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    (CliffordAnalysis.diagonalScaling c p).IsHomogeneous d := by
  have h := hp.aeval (g := fun i => C (c i) * X i) (n := 1) fun i => by
    simpa using (isHomogeneous_C (Fin n) (c i)).mul (isHomogeneous_X ℝ i)
  simpa [CliffordAnalysis.diagonalScaling] using h

/-- `T_c ∘ T_{c⁻¹} = id` for non-zero `cᵢ`. -/
theorem diagonalScaling_inv_comp {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, c i ≠ 0)
    (p : MvPolynomial (Fin n) ℝ) :
    diagonalScaling c (diagonalScaling (fun i => (c i)⁻¹) p) = p := by
  have : (diagonalScaling c).comp (diagonalScaling fun i => (c i)⁻¹) = AlgHom.id ℝ _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, diagonalScaling_X, map_mul, algHom_C, AlgHom.id_apply,
      algebraMap_eq]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (hc i), C_1, one_mul]
  exact congrArg (fun F : MvPolynomial (Fin n) ℝ →ₐ[ℝ] _ => F p) this

/-- `T` is injective for non-zero `cᵢ`. -/
theorem diagonalScaling_injective {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, c i ≠ 0) :
    Function.Injective (diagonalScaling c) := by
  intro p q h
  have hc' : ∀ i, (c i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hc i)
  rw [← diagonalScaling_inv_comp hc' p, ← diagonalScaling_inv_comp hc' q]
  simp only [inv_inv] at *
  rw [h]

/-! ### Transport to Fischer's theorem -/

/-- The scaling factors `cᵢ = |βᵢ|^{−1/2}`. -/
def pseudoScaling {n : ℕ} (β : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (Real.sqrt |β i|)⁻¹

/-- The signed form `q = ∑ βᵢ cᵢ² xᵢ²`, whose coefficients are `sign βᵢ`. -/
def signedForm {n : ℕ} (β : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, C (β i * pseudoScaling β i ^ 2) * X i ^ 2

/-- `cᵢ ≠ 0`. -/
theorem pseudoScaling_ne_zero {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (i : Fin n) :
    pseudoScaling β i ≠ 0 :=
  inv_ne_zero (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hβ i)))

/-- `cᵢ² = 1/|βᵢ|`. -/
theorem pseudoScaling_sq {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    pseudoScaling β i ^ 2 = |β i|⁻¹ := by
  rw [pseudoScaling, inv_pow, Real.sq_sqrt (abs_nonneg _)]

/-- `βᵢ cᵢ⁴ = 1/βᵢ`. -/
theorem mul_pseudoScaling_pow_four {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (i : Fin n) :
    β i * pseudoScaling β i ^ 2 * pseudoScaling β i ^ 2 = (β i)⁻¹ := by
  rw [pseudoScaling_sq, mul_assoc, ← mul_inv, ← sq, sq_abs]
  field_simp [hβ i]

/-- `q` is homogeneous of degree `2`. -/
theorem signedForm_isHomogeneous {n : ℕ} (β : Fin n → ℝ) :
    (signedForm β).IsHomogeneous 2 := by
  unfold signedForm
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X_pow i 2).C_mul _

/-- `q ≠ 0` for `n ≥ 1`: its coefficient of `x₀²` is `β₀c₀² ≠ 0`. -/
theorem signedForm_ne_zero {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) :
    signedForm β ≠ 0 :=
  sum_C_mul_X_sq_ne_zero (i := ⟨0, hn⟩)
    (mul_ne_zero (hβ _) (pow_ne_zero _ (pseudoScaling_ne_zero hβ _)))

/-- `T r̃² = q`. -/
theorem diagonalScaling_pseudoRadiusSq {n : ℕ} (β : Fin n → ℝ) :
    diagonalScaling (pseudoScaling β) (pseudoRadiusSq β) = signedForm β := by
  simp only [pseudoRadiusSq, signedForm, map_sum, map_mul, map_pow, diagonalScaling_X,
    algHom_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul]

@[deprecated (since := "2026-11-18")]
alias diagonalScaling_pseudoRadiusSquared := diagonalScaling_pseudoRadiusSq

/-- **`q(∂) T = T Δ̃`.** -/
theorem fischerOperator_signedForm {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    (h : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (signedForm β) (diagonalScaling (pseudoScaling β) h) =
      diagonalScaling (pseudoScaling β) (pseudoLaplacian β h) := by
  rw [signedForm, fischerOperator_sum_apply, pseudoLaplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fischerOperator_mul_apply, fischerOperator_C,
    show (X i ^ 2 : MvPolynomial (Fin n) ℝ) = X i * X i from sq _, fischerOperator_mul_apply,
    fischerOperator_X, fischerOperator_X, pderiv_diagonalScaling, Derivation.leibniz,
    pderiv_C, smul_zero, add_zero, pderiv_diagonalScaling, map_smul,
    ← mul_pseudoScaling_pow_four hβ i]
  simp only [smul_eq_mul, smul_eq_C_mul]
  rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  ring

/-- `T` sends `ker Δ̃` into `ker q(∂)` and conversely. -/
theorem pseudoLaplacian_eq_zero_iff {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    (h : MvPolynomial (Fin n) ℝ) :
    pseudoLaplacian β h = 0 ↔
      fischerOperator n (signedForm β) (diagonalScaling (pseudoScaling β) h) = 0 := by
  rw [fischerOperator_signedForm hβ]
  exact ⟨fun h0 => by rw [h0, map_zero], fun h0 =>
    diagonalScaling_injective (pseudoScaling_ne_zero hβ) (by rw [h0, map_zero])⟩

/-! ### The radial identity for `Δ̃` -/

/-- `∂ᵢ r̃² = 2βᵢ xᵢ`. -/
theorem pderiv_pseudoRadiusSq {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    pderiv i (pseudoRadiusSq β) = C (2 * β i) * X i := by
  classical
  rw [pseudoRadiusSq, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_C_mul, Derivation.leibniz_pow, pderiv_X_self, C_mul]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    rw [map_ofNat]
    ring
  · intro k _ hk
    rw [pderiv_C_mul, Derivation.leibniz_pow, pderiv_X_of_ne hk, smul_zero, smul_zero,
      mul_zero]
  · simp

@[deprecated (since := "2026-11-18")] alias pderiv_pseudoRadiusSquared := pderiv_pseudoRadiusSq

/-- **`Δ̃(r̃² f) = (2n + 4d) f + r̃² Δ̃ f`** for `f` homogeneous of degree `d`: the first of the
"classical formulae … about Laplacians of homogeneous polynomials" that [BCRS89, §4, p. 301]
says go through for `Δ̃`. -/
theorem pseudoLaplacian_pseudoRadiusSq_mul {n d : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous d) :
    pseudoLaplacian β (pseudoRadiusSq β * f) =
      ((2 * n + 4 * d : ℕ) : ℝ) • f + pseudoRadiusSq β * pseudoLaplacian β f := by
  have h2 : ∀ i, (β i)⁻¹ • pderiv i (pderiv i (pseudoRadiusSq β * f)) =
      2 * f + 4 * (X i * pderiv i f) +
        pseudoRadiusSq β * ((β i)⁻¹ • pderiv i (pderiv i f)) := by
    intro i
    simp only [Derivation.leibniz, pderiv_pseudoRadiusSq, pderiv_C, pderiv_X_self,
      smul_eq_mul, mul_zero, add_zero, mul_one, map_add]
    simp only [smul_eq_C_mul]
    have hc2 : C (β i)⁻¹ * C (2 * β i) = (2 : MvPolynomial (Fin n) ℝ) := by
      rw [← C_mul, show (β i)⁻¹ * (2 * β i) = 2 by field_simp [hβ i], map_ofNat]
    linear_combination (f + (2 : MvPolynomial (Fin n) ℝ) * X i * pderiv i f) * hc2
  rw [pseudoLaplacian_apply, pseudoLaplacian_apply, Finset.sum_congr rfl fun i _ => h2 i,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hf.sum_X_mul_pderiv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul ℝ, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Finset.mul_sum]
  push_cast
  ring

@[deprecated (since := "2026-11-18")]
alias pseudoLaplacian_pseudoRadiusSquared_mul := pseudoLaplacian_pseudoRadiusSq_mul

/-- **`Δ̃(r̃^{2(l+1)} h) = 2(l+1)(2d + 2l + n) r̃^{2l} h`** for `h` homogeneous of degree `d`
with `Δ̃ h = 0`: the pseudo-Euclidean form of the identity
`Δ(r^{2l} h_{k−2l}) = 2l(2k − 2l + n − 2) r^{2l−2} h_{k−2l}` [BCRS89, §1, p. 298], with `l + 1`
for `l` and `k = d + 2l + 2`, which [BCRS89, §4, p. 301] says goes through for `Δ̃`. -/
theorem pseudoLaplacian_pseudoRadiusSq_pow_succ_mul {n d : ℕ} {β : Fin n → ℝ}
    (hβ : ∀ i, β i ≠ 0) {h : MvPolynomial (Fin n) ℝ} (hh : h.IsHomogeneous d)
    (hker : pseudoLaplacian β h = 0) (l : ℕ) :
    pseudoLaplacian β (pseudoRadiusSq β ^ (l + 1) * h) =
      ((2 * (l + 1) * (2 * d + 2 * l + n) : ℕ) : ℝ) • (pseudoRadiusSq β ^ l * h) := by
  induction l with
  | zero =>
      rw [zero_add, pow_one, pseudoLaplacian_pseudoRadiusSq_mul hβ hh, hker, mul_zero,
        add_zero, pow_zero, one_mul]
      congr 2
      ring
  | succ l ih =>
      have hdeg : (pseudoRadiusSq β ^ (l + 1) * h).IsHomogeneous (2 * (l + 1) + d) :=
        ((pseudoRadiusSq_isHomogeneous β).pow (l + 1)).mul hh
      rw [pow_succ', mul_assoc, pseudoLaplacian_pseudoRadiusSq_mul hβ hdeg, ih,
        mul_smul_comm, ← mul_assoc, ← pow_succ', ← add_smul]
      congr 1
      push_cast
      ring

@[deprecated (since := "2026-11-18")]
alias pseudoLaplacian_pseudoRadiusSquared_pow_succ_mul :=
  pseudoLaplacian_pseudoRadiusSq_pow_succ_mul

/-! ### The pseudo-harmonic decomposition -/

/-- **One step of the pseudo-harmonic decomposition** [BCRS89, §4, p. 301]: for non-zero `βᵢ`,
every `f` homogeneous of degree `j + 2` is `r̃² q + h` with `q` of degree `j`, `h` of degree
`j + 2` and `Δ̃ h = 0`. -/
theorem exists_pseudoHarmonic_step {n j : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous (j + 2)) :
    ∃ q h, q.IsHomogeneous j ∧ h.IsHomogeneous (j + 2) ∧ pseudoLaplacian β h = 0 ∧
      f = pseudoRadiusSq β * q + h := by
  set c := pseudoScaling β
  have hc : ∀ i, c i ≠ 0 := pseudoScaling_ne_zero hβ
  have hc' : ∀ i, (c i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hc i)
  set T' := diagonalScaling fun i => (c i)⁻¹
  have hTT' : ∀ p, diagonalScaling c (T' p) = p := diagonalScaling_inv_comp hc
  have hT'T : ∀ p, T' (diagonalScaling c p) = p := fun p => by
    simpa only [inv_inv] using diagonalScaling_inv_comp hc' p
  obtain ⟨q', h', hq', hh', hker, heq⟩ := exists_fischer_decomposition
    (signedForm_isHomogeneous β) (signedForm_ne_zero hβ hn) (hf.diagonalScaling c)
  refine ⟨T' q', T' h', hq'.diagonalScaling _, hh'.diagonalScaling _, ?_, ?_⟩
  · rw [pseudoLaplacian_eq_zero_iff hβ, hTT']
    exact hker
  · rw [← hT'T f, heq, map_add, map_mul, ← diagonalScaling_pseudoRadiusSq, hT'T]

/-- **Uniqueness of one step**: `r̃² q + h = r̃² q' + h'` with `Δ̃ h = Δ̃ h' = 0` forces `q = q'`
and `h = h'`; no degree is needed. -/
theorem pseudoHarmonic_step_unique {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    {q q' h h' : MvPolynomial (Fin n) ℝ} (hh : pseudoLaplacian β h = 0)
    (hh' : pseudoLaplacian β h' = 0)
    (heq : pseudoRadiusSq β * q + h = pseudoRadiusSq β * q' + h') :
    q = q' ∧ h = h' := by
  have hinj := diagonalScaling_injective (pseudoScaling_ne_zero hβ)
  have := congrArg (diagonalScaling (pseudoScaling β)) heq
  simp only [map_add, map_mul, diagonalScaling_pseudoRadiusSq] at this
  obtain ⟨h1, h2⟩ := fischer_decomposition_unique (signedForm_ne_zero hβ hn)
    ((pseudoLaplacian_eq_zero_iff hβ h).mp hh) ((pseudoLaplacian_eq_zero_iff hβ h').mp hh') this
  exact ⟨hinj h1, hinj h2⟩

/-- `Δ̃` kills the polynomials of degree below `2`. -/
theorem pseudoLaplacian_eq_zero_of_lt {n d : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous d) (hd : d < 2) :
    pseudoLaplacian β f = 0 :=
  (pseudoLaplacian_eq_zero_iff hβ f).mpr
    (fischerOperator_eq_zero_of_lt (signedForm_isHomogeneous β)
      (hf.diagonalScaling (pseudoScaling β)) hd)

/-- **The pseudo-harmonic decomposition** [BCRS89, §4, p. 301]: for non-zero `βᵢ`, a
homogeneous polynomial `f_k` of degree `k` is
`f_k = h̃_k + r̃² h̃_{k−2} + ⋯ + r̃^{2[k/2]} h̃_{k−2[k/2]}` with `h̃_{k−2i}` homogeneous of
degree `k − 2i` and `Δ̃ h̃_{k−2i} = 0`; here `h i` stands for `h̃_{k−2i}`. -/
theorem exists_pseudoHarmonic_decomposition {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    (hn : 0 < n) (k : ℕ) {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous k) :
    ∃ h : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ i, (h i).IsHomogeneous (k - 2 * i) ∧ pseudoLaplacian β (h i) = 0) ∧
        f = ∑ i ∈ Finset.range (k / 2 + 1), pseudoRadiusSq β ^ i * h i := by
  classical
  induction k using Nat.strong_induction_on generalizing f with
  | _ k ih =>
    by_cases hk : k < 2
    · refine ⟨fun i => if i = 0 then f else 0, fun i => ?_, ?_⟩
      · by_cases hi : i = 0
        · subst hi
          simpa using ⟨hf, pseudoLaplacian_eq_zero_of_lt hβ hf hk⟩
        · simp [hi, isHomogeneous_zero]
      · have : k / 2 = 0 := by omega
        simp [this]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      obtain ⟨q, h0, hq, hh0, hker, rfl⟩ := exists_pseudoHarmonic_step hβ hn hf
      obtain ⟨g, hg, rfl⟩ := ih j (by omega) hq
      refine ⟨fun i => if i = 0 then h0 else g (i - 1), fun i => ?_, ?_⟩
      · by_cases hi : i = 0
        · subst hi
          simpa using ⟨hh0, hker⟩
        · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          refine ⟨?_, (hg i).2⟩
          have := (hg i).1
          rwa [show j - 2 * i = j + 2 - 2 * (i + 1) by omega] at this
      · rw [show (j + 2) / 2 + 1 = (j / 2 + 1) + 1 by omega,
          Finset.sum_range_succ' _ (j / 2 + 1)]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, one_mul]
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- **Uniqueness of the pseudo-harmonic decomposition** [BCRS89, §4, p. 301]: if
`∑_{i<N} r̃^{2i} hᵢ = ∑_{i<N} r̃^{2i} h'ᵢ` with all `hᵢ`, `h'ᵢ` in `ker Δ̃`, then `hᵢ = h'ᵢ`
for `i < N`; no degree is needed. -/
theorem pseudoHarmonic_decomposition_unique {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    (hn : 0 < n) (N : ℕ) {h h' : ℕ → MvPolynomial (Fin n) ℝ}
    (hh : ∀ i, pseudoLaplacian β (h i) = 0) (hh' : ∀ i, pseudoLaplacian β (h' i) = 0)
    (heq : ∑ i ∈ Finset.range N, pseudoRadiusSq β ^ i * h i =
      ∑ i ∈ Finset.range N, pseudoRadiusSq β ^ i * h' i) :
    ∀ i < N, h i = h' i := by
  induction N generalizing h h' with
  | zero => intro i hi; omega
  | succ N ih =>
    have hsplit : ∀ g : ℕ → MvPolynomial (Fin n) ℝ,
        ∑ i ∈ Finset.range (N + 1), pseudoRadiusSq β ^ i * g i =
          pseudoRadiusSq β *
            (∑ i ∈ Finset.range N, pseudoRadiusSq β ^ i * g (i + 1)) + g 0 := by
      intro g
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsplit h, hsplit h'] at heq
    obtain ⟨hsum, h0⟩ := pseudoHarmonic_step_unique hβ hn (hh 0) (hh' 0) heq
    have ih' := ih (fun i => hh (i + 1)) (fun i => hh' (i + 1)) hsum
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact ih' i (by omega)

/-! ### The Clifford algebra `R_{p,q}`, `x² = r̃²` and `D̃² = Δ̃` -/

/-- `(∑ aᵢbᵢ)² = ∑ aᵢ² bᵢ²` when the `aᵢ` anticommute pairwise, the `bᵢ` commute pairwise, and
every `bᵢ` commutes with every `aⱼ`. -/
theorem sum_mul_sum_eq_of_anticommute {B ι : Type*} [Ring B] [Module ℝ B] [IsScalarTower ℝ B B]
    [Fintype ι] [DecidableEq ι] (a b : ι → B) (hba : ∀ i j, b i * a j = a j * b i)
    (hb : ∀ i j, b i * b j = b j * b i) (ha : ∀ i j, i ≠ j → a i * a j + a j * a i = 0) :
    (∑ i, a i * b i) * (∑ j, a j * b j) = ∑ i, a i * a i * (b i * b i) := by
  have hS : (∑ i, a i * b i) * (∑ j, a j * b j) = ∑ i, ∑ j, a i * a j * (b i * b j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← mul_assoc (b i), hba, mul_assoc, mul_assoc]
  have hswap : ∑ i, ∑ j, a i * a j * (b i * b j) = ∑ i, ∑ j, a j * a i * (b i * b j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hb]
  have hkey : ∀ i j, (a i * a j + a j * a i) * (b i * b j) =
      if i = j then (2 : ℝ) • (a i * a i * (b i * b i)) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      rw [← two_smul ℝ (a i * a i), smul_mul_assoc]
    · rw [ha i j hij, zero_mul]
  have h2 : (2 : ℝ) • ∑ i, ∑ j, a i * a j * (b i * b j) =
      (2 : ℝ) • ∑ i, a i * a i * (b i * b i) := by
    have hrow : ∀ i, ∑ j, a i * a j * (b i * b j) + ∑ j, a j * a i * (b i * b j) =
        (2 : ℝ) • (a i * a i * (b i * b i)) := by
      intro i
      rw [← Finset.sum_add_distrib]
      simp only [← add_mul, hkey, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [two_smul ℝ (∑ i, ∑ j, _)]
    conv_lhs => enter [2]; rw [hswap]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hrow i, ← Finset.smul_sum]
  rw [hS]
  exact smul_right_injective B (two_ne_zero : (2 : ℝ) ≠ 0) h2

/-- The quadratic form `Q(x) = ∑ βᵢ xᵢ²` on `ℝⁿ`; its Clifford algebra is the source's
`R_{p,q}` [BCRS89, §4, p. 301]. -/
abbrev pseudoQuadraticForm {n : ℕ} (β : Fin n → ℝ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ β

/-- The generators `eᵢ` of `R_{p,q}`. -/
def pseudoBasis {n : ℕ} (β : Fin n → ℝ) (i : Fin n) : CliffordAlgebra (pseudoQuadraticForm β) :=
  CliffordAlgebra.ι _ (Pi.single i 1)

/-- **`eᵢeⱼ + eⱼeᵢ = 2δᵢⱼβᵢ`** [BCRS89, §4, p. 301], the case `i = j`: `eᵢ² = βᵢ`. -/
theorem pseudoBasis_mul_self {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    pseudoBasis β i * pseudoBasis β i = algebraMap ℝ _ (β i) := by
  classical
  rw [pseudoBasis, CliffordAlgebra.ι_sq_scalar, QuadraticMap.weightedSumSquares_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- **`eᵢeⱼ + eⱼeᵢ = 2δᵢⱼβᵢ`** [BCRS89, §4, p. 301], the case `i ≠ j`. -/
theorem pseudoBasis_mul_add_swap {n : ℕ} (β : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    pseudoBasis β i * pseudoBasis β j + pseudoBasis β j * pseudoBasis β i = 0 := by
  classical
  refine CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho ?_
  rw [QuadraticMap.isOrtho_def]
  simp only [QuadraticMap.weightedSumSquares_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
    · simp [hki, hkj]

/-- The inverse `eᵢ⁻¹ = eᵢ / βᵢ`. -/
def pseudoBasisInv {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    CliffordAlgebra (pseudoQuadraticForm β) :=
  (β i)⁻¹ • pseudoBasis β i

/-- `eᵢ⁻¹ eᵢ = 1`. -/
theorem pseudoBasisInv_mul_pseudoBasis {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    (i : Fin n) : pseudoBasisInv β i * pseudoBasis β i = 1 := by
  rw [pseudoBasisInv, smul_mul_assoc, pseudoBasis_mul_self, Algebra.smul_def, ← map_mul,
    inv_mul_cancel₀ (hβ i), map_one]

/-- `eᵢ eᵢ⁻¹ = 1`. -/
theorem pseudoBasis_mul_pseudoBasisInv {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    (i : Fin n) : pseudoBasis β i * pseudoBasisInv β i = 1 := by
  rw [pseudoBasisInv, mul_smul_comm, pseudoBasis_mul_self, Algebra.smul_def, ← map_mul,
    inv_mul_cancel₀ (hβ i), map_one]

/-- `R_{p,q}`-valued polynomials, `R_{p,q} ⊗ ℝ[x₁, …, xₙ]`. -/
abbrev PseudoCliffordPolynomial {n : ℕ} (β : Fin n → ℝ) :=
  CliffordAlgebra (pseudoQuadraticForm β) ⊗[ℝ] MvPolynomial (Fin n) ℝ

/-- The vector variable `x = ∑ xᵢ eᵢ`. -/
def pseudoPosition {n : ℕ} (β : Fin n → ℝ) : PseudoCliffordPolynomial β :=
  ∑ i, pseudoBasis β i ⊗ₜ X i

/-- **`x² = r̃²`** [BCRS89, §4, p. 301]. -/
theorem pseudoPosition_mul_self {n : ℕ} (β : Fin n → ℝ) :
    pseudoPosition β * pseudoPosition β = 1 ⊗ₜ pseudoRadiusSq β := by
  classical
  have hx : pseudoPosition β = ∑ i, (pseudoBasis β i ⊗ₜ 1) * (1 ⊗ₜ X i) := by
    simp [pseudoPosition, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hx, sum_mul_sum_eq_of_anticommute]
  · simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, pseudoBasis_mul_self,
      pseudoRadiusSq, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_eq_C_mul, pow_two]
  · intro i j
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  · intro i j
    simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
  · intro i j hij
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ← TensorProduct.add_tmul, pseudoBasis_mul_add_swap β hij, TensorProduct.zero_tmul]

/-- The pseudo-Dirac operator `D̃ = ∑ eᵢ⁻¹ ∂_{xᵢ}` [BCRS89, §4, p. 301], acting by `∂ᵢ` on the
polynomial factor and by left multiplication by `eᵢ⁻¹` on the Clifford factor. -/
def pseudoDirac {n : ℕ} (β : Fin n → ℝ) : Module.End ℝ (PseudoCliffordPolynomial β) :=
  ∑ i, LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)) *
    LinearMap.lTensor _ (pderiv i).toLinearMap

/-- `eᵢ⁻¹ eᵢ⁻¹ = 1/βᵢ`. -/
theorem pseudoBasisInv_mul_self {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (i : Fin n) :
    pseudoBasisInv β i * pseudoBasisInv β i = algebraMap ℝ _ (β i)⁻¹ := by
  rw [pseudoBasisInv, smul_mul_smul_comm, pseudoBasis_mul_self, Algebra.smul_def, ← map_mul]
  congr 1
  field_simp [hβ i]

/-- The `eᵢ⁻¹` anticommute pairwise. -/
theorem pseudoBasisInv_mul_add_swap {n : ℕ} (β : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    pseudoBasisInv β i * pseudoBasisInv β j + pseudoBasisInv β j * pseudoBasisInv β i = 0 := by
  rw [pseudoBasisInv, pseudoBasisInv, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (β j)⁻¹,
    ← smul_add, pseudoBasis_mul_add_swap β hij, smul_zero]

/-- **`D̃² = Δ̃`** [BCRS89, §4, p. 301]: the pseudo-Dirac operator factorizes the
pseudo-Laplacian, acting on the polynomial factor. -/
theorem pseudoDirac_mul_self {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) :
    pseudoDirac β * pseudoDirac β = LinearMap.lTensor _ (pseudoLaplacian β) := by
  classical
  rw [pseudoDirac, sum_mul_sum_eq_of_anticommute
    (fun i => LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)))
    (fun i => LinearMap.lTensor _ (pderiv i).toLinearMap)]
  · refine TensorProduct.ext' fun a p => ?_
    rw [LinearMap.sum_apply, LinearMap.lTensor_tmul, pseudoLaplacian, LinearMap.sum_apply,
      TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_apply_eq_comp, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
      Derivation.coeFn_coe, ← mul_assoc, pseudoBasisInv_mul_self hβ,
      ← Algebra.smul_def]
    rw [TensorProduct.smul_tmul]
  · intro i j
    refine TensorProduct.ext' fun a p => ?_
    simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  · intro i j
    refine TensorProduct.ext' fun a p => ?_
    have := LinearMap.congr_fun (pderivEnd_commute n i j).eq p
    simp only [mul_apply_eq_comp, pderivEnd_apply] at this
    simp [LinearMap.lTensor_tmul, this]
  · intro i j hij
    refine TensorProduct.ext' fun a p => ?_
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.rTensor_tmul,
      LinearMap.mulLeft_apply, LinearMap.zero_apply, ← TensorProduct.add_tmul, ← mul_assoc,
      ← add_mul, pseudoBasisInv_mul_add_swap β hij, zero_mul, TensorProduct.zero_tmul]

/-- **The printed pseudo-Dirac operator fails** [BCRS89, §4, p. 301]: for `n = p + q`, `q ≥ 1`,
`∑_{i=1}^{p} eᵢ⁻¹∂_{xᵢ}`, the sum printed first on the line, does not square to `Δ̃`: it kills
`x_{p+1}²`, which `Δ̃` sends to `2/β_{p+1} ≠ 0`. -/
theorem pseudoDirac_printed_mul_self_ne {p q : ℕ} (hq : 0 < q) {β : Fin (p + q) → ℝ}
    (hβ : ∀ i, β i ≠ 0) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => (i : ℕ) < p),
        LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)) *
          LinearMap.lTensor _ (pderiv i).toLinearMap) *
      (∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => (i : ℕ) < p),
        LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)) *
          LinearMap.lTensor _ (pderiv i).toLinearMap) ≠
      LinearMap.lTensor _ (pseudoLaplacian β) := by
  classical
  intro h
  set j : Fin (p + q) := ⟨p, by omega⟩
  have hj := LinearMap.congr_fun h ((1 : CliffordAlgebra (pseudoQuadraticForm β)) ⊗ₜ (X j ^ 2))
  have h0 : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + q) => (i : ℕ) < p),
      pderiv i (X j ^ 2 : MvPolynomial (Fin (p + q)) ℝ) = 0 := fun i hi => by
    have hij : i ≠ j := fun hij => by
      have := (Finset.mem_filter.1 hi).2; rw [hij] at this; exact lt_irrefl _ this
    simp [pderiv_X, hij.symm]
  have hD : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => (i : ℕ) < p),
      LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)) *
        LinearMap.lTensor _ (pderiv i).toLinearMap : Module.End ℝ (PseudoCliffordPolynomial β))
      ((1 : CliffordAlgebra (pseudoQuadraticForm β)) ⊗ₜ (X j ^ 2)) = 0 := by
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by
      rw [mul_apply_eq_comp, LinearMap.lTensor_tmul, Derivation.coeFn_coe, h0 i hi,
        TensorProduct.tmul_zero, map_zero]
  rw [mul_apply_eq_comp, hD, map_zero, LinearMap.lTensor_tmul, pseudoLaplacian_apply] at hj
  have hL : ∑ i, (β i)⁻¹ • pderiv i (pderiv i (X j ^ 2 : MvPolynomial (Fin (p + q)) ℝ)) =
      2 * C (β j)⁻¹ := by
    have h2 : pderiv j (2 : MvPolynomial (Fin (p + q)) ℝ) = 0 := by
      rw [← map_ofNat C 2, pderiv_C]
    rw [Finset.sum_eq_single j]
    · simp [pderiv_X, smul_eq_C_mul, h2, mul_comm]
    · intro i _ hij; simp [pderiv_X, Ne.symm hij]
    · simp
  rw [hL] at hj
  have := Algebra.TensorProduct.includeRight_injective (A := CliffordAlgebra (pseudoQuadraticForm β))
    (B := MvPolynomial (Fin (p + q)) ℝ) (algebraMap ℝ _).injective
    (a₁ := 2 * C (β j)⁻¹) (a₂ := 0) (by simpa using hj.symm)
  simp [hβ j] at this

end CliffordAnalysis
