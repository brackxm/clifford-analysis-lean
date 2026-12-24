/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.BiaxialDirac
public import ClassicalAnalysis.Calculus.QuadrantVekua

/-!
# Fueter's theorem in biaxially symmetric domains

[PSS17, §2]: on `ℝ^{p+q} = ℝᵖ ⊕ ℝ^q`, `X = x + y`, `r = |x|`, `ρ = |y|`, `ω = x/r`, `ν = y/ρ`,
`Pₖ`, `Pℓ` homogeneous monogenic of degrees `k`, `ℓ` in `ℝᵖ`, `ℝ^q` and `Ξ` open in the quadrant
`r, ρ > 0`, `Ω = {(x, y) : (r, ρ) ∈ Ξ}`:

* `smoothLaplacian_biaxialMul_eqOn`, `smoothLaplacian_biaxialOddMul_eqOn` — **[PSS17, (5)]**:
  `Δ[(M + ωνN) Pₖ Pℓ] = ((Δ₂ + a r⁻¹∂ᵣ + b ρ⁻¹∂_ρ) M + ων (Δ₂ + a ∂ᵣr⁻¹ + b ∂_ρρ⁻¹) N) Pₖ Pℓ` and
  `Δ[(ωC + νD) Pₖ Pℓ] = (ω (Δ₂ + a ∂ᵣr⁻¹ + b ρ⁻¹∂_ρ) C + ν (Δ₂ + a r⁻¹∂ᵣ + b ∂_ρρ⁻¹) D) Pₖ Pℓ`,
  `a = 2k + p − 1`, `b = 2ℓ + q − 1`, read off `Δ = −∂²` and the Dirac operator on the two forms
  (`Polyaxial/BiaxialDirac.lean`) through `Calculus/QuadrantVekua.lean`;
* `smoothLaplacian_iterate_biaxialMonomial_eqOn` — **[PSS17, Lemma 2]**: the iterates
  `Δⁿ[h(r, ρ) ω^{s₁} ν^{s₂} Pₖ Pℓ]`, `s₁, s₂ ∈ {0, 1}`, as the sum (4) of
  `C(n; j₁, j₂, n − j₁ − j₂) D(j₁, j₂) W^{s₁,s₂}_{j₁,j₂}`;
* `smoothLaplacian_biaxialMonomial_invCoordDeriv_iterate_eqOn`,
  `smoothLaplacian_iterate_succ_biaxialMonomial_eqOn` — the induction of the paper's proof of
  Lemma 2 (`s₁ = s₂ = 0`): the step from (5) and Lemma 1 (i), and **(6)**,
  `Δⁿ⁺¹(h Pₖ Pℓ) = (T₁ + T₂ + T₃) Pₖ Pℓ`;
* `planarLaplacian_iterate_succ_eq_zero_of_antiCauchyRiemann_of_contDiffOn` — a solution of (2)
  of class `C^{2μ+1}` has `Δ₂^{μ+1} w = 0` (it is smooth,
  `contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate`);
* `smoothMonogenicOnNhd_biaxialFueterPlus`, `smoothMonogenicOnNhd_biaxialFueterMinus` —
  **[PSS17, Theorem 3]**: for `p`, `q` odd and `w = u + iv` a solution of `∂_z Δ^μ w = 0` (2),
  `Ft^{μ,±}_{p,q}[w, Pₖ, Pℓ] = Δ^{μ+k+ℓ+(m−2)/2} [(u + ωνv) Pₖ Pℓ]`, resp.
  `Δ^{μ+k+ℓ+(m−2)/2} [(ωu + νv) Pₖ Pℓ]`, is monogenic in `Ω`, for `u`, `v` of class `C^{2μ+1}`,
  with the closed forms of its proof;
* `smoothCKLaplacian_iterate_radialAxialMul_holomorphic_eqOn` — the closed form of
  [PSS17, Theorem 1]; `smoothMonogenicOnNhd_biaxialFueter_antiholomorphic` — **[PSS17, Theorem 2]**,
  the case `μ = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {p q : ℕ}

/-! ## Planar functions as functions of `(r, ρ)` -/

/-- `(t₁, t₂) = (t 0, t 1)`. -/
theorem radialPlanePoint_eta (s : Fin 2 → ℝ) : radialPlanePoint (s 0) (s 1) = s := by
  ext i; fin_cases i <;> rfl

private theorem curry_eta (g : (Fin 2 → ℝ) → ℝ) :
    (fun s : Fin 2 → ℝ => (fun r ρ => g (radialPlanePoint r ρ)) (s 0) (s 1)) = g := by
  funext s; simp only [radialPlanePoint_eta]

/-! ## The Dirac operator and the Laplacian on the biaxial forms -/

section Laplacian

variable {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {k ℓ : ℕ}
  {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
  {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
  {M N : (Fin 2 → ℝ) → ℝ} (hM : ContDiffOn ℝ ∞ M Ξ) (hN : ContDiffOn ℝ ∞ N Ξ)

include hΞ hpos hPk hPl hM hN

private theorem smoothDirac_biaxialMul_eqOn :
    EqOn (smoothDirac (biaxialMul q (fun r ρ => M (radialPlanePoint r ρ))
        (fun r ρ => N (radialPlanePoint r ρ)) (cliffordPolynomialRealize p Pk)
          (cliffordPolynomialRealize q Pl)))
      (biaxialOddMul q
        (fun r ρ => biaxialDiracFst (2 * ℓ + q - 1) M N (radialPlanePoint r ρ))
        (fun r ρ => biaxialDiracSnd (2 * k + p - 1) M N (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  intro X hX
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [smoothDirac_biaxialMul hΞ hpos (by rw [curry_eta]; exact hM.of_le h1)
    (by rw [curry_eta]; exact hN.of_le h1) hPk hPl hX rfl rfl, curry_eta, curry_eta]
  simp only [biaxialOddMul, biaxialDiracFst, biaxialDiracSnd, Matrix.cons_val_zero,
    Matrix.cons_val_one]

private theorem smoothDirac_biaxialOddMul_eqOn :
    EqOn (smoothDirac (biaxialOddMul q (fun r ρ => M (radialPlanePoint r ρ))
        (fun r ρ => N (radialPlanePoint r ρ)) (cliffordPolynomialRealize p Pk)
          (cliffordPolynomialRealize q Pl)))
      (biaxialMul q
        (fun r ρ => biaxialOddDiracFst (2 * k + p - 1) (2 * ℓ + q - 1) M N (radialPlanePoint r ρ))
        (fun r ρ => biaxialOddDiracSnd M N (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  intro X hX
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [smoothDirac_biaxialOddMul hΞ hpos (by rw [curry_eta]; exact hM.of_le h1)
    (by rw [curry_eta]; exact hN.of_le h1) hPk hPl hX rfl rfl, curry_eta, curry_eta]
  simp only [biaxialMul, biaxialOddDiracFst, biaxialOddDiracSnd, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- **[PSS17, (5)], the even form**: on `Ω`, `Δ[(M + ωνN) Pₖ Pℓ] =
((Δ₂ + a r⁻¹∂ᵣ + b ρ⁻¹∂_ρ) M + ων (Δ₂ + a ∂ᵣr⁻¹ + b ∂_ρρ⁻¹) N) Pₖ Pℓ`, `a = 2k + p − 1`,
`b = 2ℓ + q − 1`, for `M`, `N` smooth on `Ξ`. -/
theorem smoothLaplacian_biaxialMul_eqOn :
    EqOn (smoothLaplacian (biaxialMul q (fun r ρ => M (radialPlanePoint r ρ))
        (fun r ρ => N (radialPlanePoint r ρ)) (cliffordPolynomialRealize p Pk)
          (cliffordPolynomialRealize q Pl)))
      (biaxialMul q
        (fun r ρ => quadrantLaplacian (2 * k + p - 1) (2 * ℓ + q - 1) false false M
          (radialPlanePoint r ρ))
        (fun r ρ => quadrantLaplacian (2 * k + p - 1) (2 * ℓ + q - 1) true true N
          (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  have hU := isOpen_biaxialDomain (p := p) (q := q) hΞ
  have h₀ : ∀ t ∈ Ξ, t 0 ≠ 0 := fun t ht => (hpos t ht).1.ne'
  have h₁ : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).2.ne'
  obtain ⟨hα, hβ, -, -⟩ := contDiffOn_biaxialDirac hΞ h₀ h₁ hM hN (2 * k + p - 1) (2 * ℓ + q - 1)
  have hf := cliffordSmoothOn_biaxialMul (q := q) hpos
    (M := fun r ρ => M (radialPlanePoint r ρ)) (N := fun r ρ => N (radialPlanePoint r ρ))
    (by rw [curry_eta]; exact hM) (by rw [curry_eta]; exact hN) Pk Pl
  intro X hX
  have e1 := (hf.cliffordContDiffOn 2).smoothDirac_smoothDirac_eqOn hU hX
  rw [smoothDirac_eqOn_of_eqOn hU (smoothDirac_biaxialMul_eqOn hΞ hpos hPk hPl hM hN) hX,
    smoothDirac_biaxialOddMul_eqOn hΞ hpos hPk hPl hα hβ hX] at e1
  have hs : radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))) ∈ Ξ := hX
  have e2 := congrArg Neg.neg e1
  rw [Pi.neg_apply, neg_neg] at e2
  rw [← e2]
  simp only [biaxialMul, ← biaxialDirac_even_fst hΞ h₀ h₁ hM hN _ _ _ hs,
    ← biaxialDirac_even_snd hΞ h₀ h₁ hM hN _ _ _ hs, biaxialOddDiracFst, biaxialOddDiracSnd,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [add_mul, smul_mul_assoc, one_mul]
  module

/-- **[PSS17, (5)], the odd form**: on `Ω`, `Δ[(ωC + νD) Pₖ Pℓ] =
(ω (Δ₂ + a ∂ᵣr⁻¹ + b ρ⁻¹∂_ρ) C + ν (Δ₂ + a r⁻¹∂ᵣ + b ∂_ρρ⁻¹) D) Pₖ Pℓ`, for `C = M`, `D = N`
smooth on `Ξ`. -/
theorem smoothLaplacian_biaxialOddMul_eqOn :
    EqOn (smoothLaplacian (biaxialOddMul q (fun r ρ => M (radialPlanePoint r ρ))
        (fun r ρ => N (radialPlanePoint r ρ)) (cliffordPolynomialRealize p Pk)
          (cliffordPolynomialRealize q Pl)))
      (biaxialOddMul q
        (fun r ρ => quadrantLaplacian (2 * k + p - 1) (2 * ℓ + q - 1) true false M
          (radialPlanePoint r ρ))
        (fun r ρ => quadrantLaplacian (2 * k + p - 1) (2 * ℓ + q - 1) false true N
          (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  have hU := isOpen_biaxialDomain (p := p) (q := q) hΞ
  have h₀ : ∀ t ∈ Ξ, t 0 ≠ 0 := fun t ht => (hpos t ht).1.ne'
  have h₁ : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).2.ne'
  obtain ⟨-, -, hα, hβ⟩ := contDiffOn_biaxialDirac hΞ h₀ h₁ hM hN (2 * k + p - 1) (2 * ℓ + q - 1)
  have hf := cliffordSmoothOn_biaxialOddMul (q := q) hpos
    (C := fun r ρ => M (radialPlanePoint r ρ)) (D := fun r ρ => N (radialPlanePoint r ρ))
    (by rw [curry_eta]; exact hM) (by rw [curry_eta]; exact hN) Pk Pl
  intro X hX
  have e1 := (hf.cliffordContDiffOn 2).smoothDirac_smoothDirac_eqOn hU hX
  rw [smoothDirac_eqOn_of_eqOn hU (smoothDirac_biaxialOddMul_eqOn hΞ hpos hPk hPl hM hN) hX,
    smoothDirac_biaxialMul_eqOn hΞ hpos hPk hPl hα hβ hX] at e1
  have hs : radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))) ∈ Ξ := hX
  have e2 := congrArg Neg.neg e1
  rw [Pi.neg_apply, neg_neg] at e2
  rw [← e2]
  simp only [biaxialOddMul, ← biaxialDirac_odd_fst hΞ h₀ h₁ hM hN _ _ _ hs,
    ← biaxialDirac_odd_snd hΞ h₀ h₁ hM hN _ _ _ hs, biaxialDiracFst, biaxialDiracSnd,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [add_mul, smul_mul_assoc]
  module

omit hM hN in
/-- **The iterates of [PSS17, (5)], the even form**: on `Ω`,
`Δⁿ[(M + ωνN) Pₖ Pℓ] = ((Δ₂ + a r⁻¹∂ᵣ + b ρ⁻¹∂_ρ)ⁿ M + ων (Δ₂ + a ∂ᵣr⁻¹ + b ∂_ρρ⁻¹)ⁿ N) Pₖ Pℓ`. -/
theorem smoothLaplacian_iterate_biaxialMul_eqOn (hM : ContDiffOn ℝ ∞ M Ξ)
    (hN : ContDiffOn ℝ ∞ N Ξ) (n : ℕ) :
    EqOn (smoothLaplacian^[n] (biaxialMul q (fun r ρ => M (radialPlanePoint r ρ))
        (fun r ρ => N (radialPlanePoint r ρ)) (cliffordPolynomialRealize p Pk)
          (cliffordPolynomialRealize q Pl)))
      (biaxialMul q
        (fun r ρ => (quadrantLaplacian (2 * k + p - 1) (2 * ℓ + q - 1) false false)^[n] M
          (radialPlanePoint r ρ))
        (fun r ρ => (quadrantLaplacian (2 * k + p - 1) (2 * ℓ + q - 1) true true)^[n] N
          (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  have h₀ : ∀ t ∈ Ξ, t 0 ≠ 0 := fun t ht => (hpos t ht).1.ne'
  have h₁ : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).2.ne'
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro X hX
    rw [Function.iterate_succ_apply',
      smoothLaplacian_eqOn_of_eqOn (isOpen_biaxialDomain hΞ) ih hX,
      smoothLaplacian_biaxialMul_eqOn hΞ hpos hPk hPl
        (contDiffOn_quadrantLaplacian_iterate hΞ h₀ h₁ hM _ _ _ _ n)
        (contDiffOn_quadrantLaplacian_iterate hΞ h₀ h₁ hN _ _ _ _ n) hX]
    simp only [Function.iterate_succ_apply']

omit hM hN in
/-- **The iterates of [PSS17, (5)], the odd form**: on `Ω`,
`Δⁿ[(ωC + νD) Pₖ Pℓ] = (ω (Δ₂ + a ∂ᵣr⁻¹ + b ρ⁻¹∂_ρ)ⁿ C + ν (Δ₂ + a r⁻¹∂ᵣ + b ∂_ρρ⁻¹)ⁿ D) Pₖ Pℓ`. -/
theorem smoothLaplacian_iterate_biaxialOddMul_eqOn (hM : ContDiffOn ℝ ∞ M Ξ)
    (hN : ContDiffOn ℝ ∞ N Ξ) (n : ℕ) :
    EqOn (smoothLaplacian^[n] (biaxialOddMul q (fun r ρ => M (radialPlanePoint r ρ))
        (fun r ρ => N (radialPlanePoint r ρ)) (cliffordPolynomialRealize p Pk)
          (cliffordPolynomialRealize q Pl)))
      (biaxialOddMul q
        (fun r ρ => (quadrantLaplacian (2 * k + p - 1) (2 * ℓ + q - 1) true false)^[n] M
          (radialPlanePoint r ρ))
        (fun r ρ => (quadrantLaplacian (2 * k + p - 1) (2 * ℓ + q - 1) false true)^[n] N
          (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  have h₀ : ∀ t ∈ Ξ, t 0 ≠ 0 := fun t ht => (hpos t ht).1.ne'
  have h₁ : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).2.ne'
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro X hX
    rw [Function.iterate_succ_apply',
      smoothLaplacian_eqOn_of_eqOn (isOpen_biaxialDomain hΞ) ih hX,
      smoothLaplacian_biaxialOddMul_eqOn hΞ hpos hPk hPl
        (contDiffOn_quadrantLaplacian_iterate hΞ h₀ h₁ hM _ _ _ _ n)
        (contDiffOn_quadrantLaplacian_iterate hΞ h₀ h₁ hN _ _ _ _ n) hX]
    simp only [Function.iterate_succ_apply']

end Laplacian

/-! ## [PSS17, (5)] -/

/-- **[PSS17, (5)]**: on `Ω`, `Δ(h(r, ρ) Pₖ(x) Pℓ(y)) = (Δ₂h + ((2k + p − 1)/r) ∂ᵣh +
((2ℓ + q − 1)/ρ) ∂_ρh) Pₖ Pℓ`, for `h` smooth on `Ξ`. -/
theorem smoothLaplacian_biaxialMul_left_eqOn {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ) :
    EqOn (smoothLaplacian (biaxialMul q (fun r ρ => h (radialPlanePoint r ρ)) 0
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialMul q (fun r ρ => planarLaplacian h (radialPlanePoint r ρ) +
          (2 * k + p - 1) / r * coordDeriv 0 h (radialPlanePoint r ρ) +
          (2 * ℓ + q - 1) / ρ * coordDeriv 1 h (radialPlanePoint r ρ)) 0
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  intro X hX
  have e := smoothLaplacian_biaxialMul_eqOn hΞ hpos hPk hPl hh
    (N := (0 : (Fin 2 → ℝ) → ℝ)) contDiffOn_const hX
  rw [show (0 : ℝ → ℝ → ℝ) = fun r ρ => (0 : (Fin 2 → ℝ) → ℝ) (radialPlanePoint r ρ)
    from rfl, e, quadrantLaplacian_zero]
  simp only [biaxialMul, quadrantLaplacian, quadrantRadialDeriv_false, invCoordDeriv,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 4
  ring


/-! ## [PSS17, Lemma 2] -/

/-- **`h(r, ρ) ω^{s₁} ν^{s₂} Pₖ(x) Pℓ(y)`**, the functions of [PSS17, Lemma 2], for a planar
`h`. -/
def biaxialMonomial (q : ℕ) (s₁ s₂ : ℕ) (h : (Fin 2 → ℝ) → ℝ)
    (Pk : EuclideanPoint p → EuclideanCliffordAlgebra p)
    (Pl : EuclideanPoint q → EuclideanCliffordAlgebra q) (X : EuclideanPoint (p + q)) :
    EuclideanCliffordAlgebra (p + q) :=
  h (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X)))) •
    (firstBlockUnit q X ^ s₁ * secondBlockUnit p X ^ s₂) *
    firstBlockHom p q (Pk (firstBlockPart q X)) * secondBlockHom p q (Pl (secondBlockPart p X))

private theorem quadrantLaplacian_iterate_zero (a b : ℝ) (s₁ s₂ : Bool) (n : ℕ) :
    (quadrantLaplacian a b s₁ s₂)^[n] (0 : (Fin 2 → ℝ) → ℝ) = 0 := by
  exact Function.iterate_fixed (quadrantLaplacian_zero a b s₁ s₂) n

/-- `d(j) = c(c − 2)⋯(c − 2j + 2) = ∏_{s=1}^{j} (c + 1 − (2s − 1))`. -/
private theorem lemmaTwoCoeff_eq_prod_Icc (c : ℝ) (j : ℕ) :
    lemmaTwoCoeff c j = ∏ s ∈ Finset.Icc 1 j, (c + 1 - (2 * (s : ℝ) - 1)) := by
  induction j with
  | zero => simp [lemmaTwoCoeff]
  | succ j ih =>
    rw [lemmaTwoCoeff, Finset.prod_range_succ, ← lemmaTwoCoeff, ih,
      Finset.prod_Icc_succ_top (by omega)]
    push_cast
    ring

/-- `C(n, j₂) C(n − j₂, j₁) = C(n; j₁, j₂, n − j₁ − j₂)`. -/
private theorem choose_mul_choose_eq_multinomial {n j₁ j₂ : ℕ} (h : j₁ + j₂ ≤ n) :
    n.choose j₂ * (n - j₂).choose j₁ = Nat.multinomial Finset.univ ![j₁, j₂, n - j₁ - j₂] := by
  have hs := Nat.multinomial_spec Finset.univ ![j₁, j₂, n - j₁ - j₂]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hs
  rw [show j₁ + j₂ + (n - j₁ - j₂) = n by omega] at hs
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := n) (k := j₂) (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := n - j₂) (k := j₁) (by omega)
  rw [show n - j₂ - j₁ = n - j₁ - j₂ by omega] at h2
  have hpos : 0 < j₁.factorial * j₂.factorial * (n - j₁ - j₂).factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [hs, ← h1, ← h2]
  ring

/-- The sum over `j₁ + j₂ ≤ n` as an iterated sum. -/
private theorem sum_filter_add_le (n : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ j ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun j => j.1 + j.2 ≤ n),
      F j.1 j.2 = ∑ j₂ ∈ Finset.range (n + 1), ∑ j₁ ∈ Finset.range (n - j₂ + 1), F j₁ j₂ := by
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext j₁
  simp only [Finset.mem_filter, Finset.mem_range] at hj₂ ⊢
  omega

section Lemma2

variable {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {k ℓ : ℕ}
  {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
  {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
  {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ)

include hΞ hpos hh in
/-- The coefficient of [PSS17, (4)] from the expansion of `(Δ₂ + aEᵣ + bE_ρ)ⁿ`. -/
private theorem quadrantLaplacian_iterate_eq_paper (s₁ s₂ : Bool) (n : ℕ) {t : Fin 2 → ℝ}
    (ht : t ∈ Ξ) :
    (quadrantLaplacian (2 * k + p - 1) (2 * ℓ + q - 1) s₁ s₂)^[n] h t =
      ∑ j ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun j => j.1 + j.2 ≤ n),
        (Nat.multinomial Finset.univ ![j.1, j.2, n - j.1 - j.2] : ℝ) *
          ((∏ i ∈ Finset.Icc 1 j.1, ((2 * k + p : ℝ) - (2 * i - 1))) *
            ∏ i ∈ Finset.Icc 1 j.2, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
          (quadrantRadialDeriv 0 s₁)^[j.1] ((quadrantRadialDeriv 1 s₂)^[j.2]
            (planarLaplacian^[n - j.1 - j.2] h)) t := by
  rw [quadrantLaplacian_iterate_eqOn hΞ (fun t ht => (hpos t ht).1.ne')
    (fun t ht => (hpos t ht).2.ne') hh _ _ s₁ s₂ n ht,
    sum_filter_add_le n (fun j₁ j₂ => (Nat.multinomial Finset.univ ![j₁, j₂, n - j₁ - j₂] : ℝ) *
      ((∏ i ∈ Finset.Icc 1 j₁, ((2 * k + p : ℝ) - (2 * i - 1))) *
        ∏ i ∈ Finset.Icc 1 j₂, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
      (quadrantRadialDeriv 0 s₁)^[j₁]
          ((quadrantRadialDeriv 1 s₂)^[j₂] (planarLaplacian^[n - j₁ - j₂] h)) t)]
  refine Finset.sum_congr rfl fun j₂ hj₂ => Finset.sum_congr rfl fun j₁ hj₁ => ?_
  have hle : j₁ + j₂ ≤ n := by
    have := Finset.mem_range.1 hj₁; have := Finset.mem_range.1 hj₂; omega
  rw [← Nat.cast_mul, choose_mul_choose_eq_multinomial hle, lemmaTwoCoeff_eq_prod_Icc,
    lemmaTwoCoeff_eq_prod_Icc, show n - j₂ - j₁ = n - j₁ - j₂ by omega]
  have e1 : ∏ i ∈ Finset.Icc 1 j₁, ((2 * k + p - 1 : ℝ) + 1 - (2 * i - 1)) =
      ∏ i ∈ Finset.Icc 1 j₁, ((2 * k + p : ℝ) - (2 * i - 1)) :=
    Finset.prod_congr rfl fun _ _ => by ring
  have e2 : ∏ i ∈ Finset.Icc 1 j₂, ((2 * ℓ + q - 1 : ℝ) + 1 - (2 * i - 1)) =
      ∏ i ∈ Finset.Icc 1 j₂, ((2 * ℓ + q : ℝ) - (2 * i - 1)) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [e1, e2]
  ring

include hΞ hpos hh hPk hPl in
/-- **[PSS17, Lemma 2]**: for `h` smooth on an open `Ξ` of the quadrant, `s₁, s₂ ∈ {0, 1}` and
`n ∈ ℕ`, on `Ω`,
`Δⁿ[h(r, ρ) ω^{s₁} ν^{s₂} Pₖ Pℓ] = (∑_{j₁+j₂≤n} C(n; j₁, j₂, n − j₁ − j₂) D(j₁, j₂)
W^{s₁,s₂}_{j₁,j₂}(r, ρ)) ω^{s₁} ν^{s₂} Pₖ Pℓ` (4), `D(j₁, j₂) = ∏_{s=1}^{j₁} (2k + p − (2s − 1))
∏_{s=1}^{j₂} (2ℓ + q − (2s − 1))`, `W^{s₁,s₂}_{j₁,j₂} = Eᵣ^{j₁} E_ρ^{j₂} Δ₂^{n−j₁−j₂} h` with
`Eᵣ = r⁻¹∂ᵣ` for `s₁ = 0` and `∂ᵣr⁻¹` for `s₁ = 1`, the same in `ρ`. -/
theorem smoothLaplacian_iterate_biaxialMonomial_eqOn {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ 1) (hs₂ : s₂ ≤ 1)
    (n : ℕ) :
    EqOn (smoothLaplacian^[n] (biaxialMonomial q s₁ s₂ h (cliffordPolynomialRealize p Pk)
        (cliffordPolynomialRealize q Pl)))
      (biaxialMonomial q s₁ s₂ (fun t =>
        ∑ j ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun j => j.1 + j.2 ≤ n),
          (Nat.multinomial Finset.univ ![j.1, j.2, n - j.1 - j.2] : ℝ) *
            ((∏ i ∈ Finset.Icc 1 j.1, ((2 * k + p : ℝ) - (2 * i - 1))) *
              ∏ i ∈ Finset.Icc 1 j.2, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
            (quadrantRadialDeriv 0 (s₁ == 1))^[j.1] ((quadrantRadialDeriv 1 (s₂ == 1))^[j.2]
              (planarLaplacian^[n - j.1 - j.2] h)) t)
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  have h0 : ContDiffOn ℝ ∞ (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  intro X hX
  have hs : radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))) ∈ Ξ := hX
  interval_cases s₁ <;> interval_cases s₂
  · have e : biaxialMonomial q 0 0 h (cliffordPolynomialRealize p Pk)
        (cliffordPolynomialRealize q Pl) = biaxialMul q (fun r ρ => h (radialPlanePoint r ρ))
          (fun r ρ => (0 : (Fin 2 → ℝ) → ℝ) (radialPlanePoint r ρ))
          (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) := by
      funext Y; simp [biaxialMonomial, biaxialMul]
    rw [e, smoothLaplacian_iterate_biaxialMul_eqOn hΞ hpos hPk hPl hh h0 n hX,
      quadrantLaplacian_iterate_zero]
    simp [biaxialMonomial, biaxialMul, quadrantLaplacian_iterate_eq_paper hΞ hpos hh _ _ _ hs]
  · have e : biaxialMonomial q 0 1 h (cliffordPolynomialRealize p Pk)
        (cliffordPolynomialRealize q Pl) = biaxialOddMul q
          (fun r ρ => (0 : (Fin 2 → ℝ) → ℝ) (radialPlanePoint r ρ))
          (fun r ρ => h (radialPlanePoint r ρ))
          (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) := by
      funext Y; simp [biaxialMonomial, biaxialOddMul]
    rw [e, smoothLaplacian_iterate_biaxialOddMul_eqOn hΞ hpos hPk hPl h0 hh n hX,
      quadrantLaplacian_iterate_zero]
    simp [biaxialMonomial, biaxialOddMul, quadrantLaplacian_iterate_eq_paper hΞ hpos hh _ _ _ hs]
  · have e : biaxialMonomial q 1 0 h (cliffordPolynomialRealize p Pk)
        (cliffordPolynomialRealize q Pl) = biaxialOddMul q
          (fun r ρ => h (radialPlanePoint r ρ))
          (fun r ρ => (0 : (Fin 2 → ℝ) → ℝ) (radialPlanePoint r ρ))
          (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) := by
      funext Y; simp [biaxialMonomial, biaxialOddMul]
    rw [e, smoothLaplacian_iterate_biaxialOddMul_eqOn hΞ hpos hPk hPl hh h0 n hX,
      quadrantLaplacian_iterate_zero]
    simp [biaxialMonomial, biaxialOddMul, quadrantLaplacian_iterate_eq_paper hΞ hpos hh _ _ _ hs]
  · have e : biaxialMonomial q 1 1 h (cliffordPolynomialRealize p Pk)
        (cliffordPolynomialRealize q Pl) = biaxialMul q
          (fun r ρ => (0 : (Fin 2 → ℝ) → ℝ) (radialPlanePoint r ρ))
          (fun r ρ => h (radialPlanePoint r ρ))
          (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) := by
      funext Y; simp [biaxialMonomial, biaxialMul]
    rw [e, smoothLaplacian_iterate_biaxialMul_eqOn hΞ hpos hPk hPl h0 hh n hX,
      quadrantLaplacian_iterate_zero]
    simp [biaxialMonomial, biaxialMul, quadrantLaplacian_iterate_eq_paper hΞ hpos hh _ _ _ hs]


include hΞ hpos hh hPk hPl in
/-- **[PSS17, proof of Lemma 2], p. 5**, from (5) and Lemma 1 (i): for `j₁ + j₂ ≤ n`, on `Ω`,
`D(j₁, j₂) Δ[(r⁻¹∂ᵣ)^{j₁} (ρ⁻¹∂_ρ)^{j₂} Δ₂^{n−j₁−j₂} h Pₖ Pℓ] =
[D(j₁, j₂) (r⁻¹∂ᵣ)^{j₁} (ρ⁻¹∂_ρ)^{j₂} Δ₂^{n+1−j₁−j₂} h
+ D(j₁ + 1, j₂) (r⁻¹∂ᵣ)^{j₁+1} (ρ⁻¹∂_ρ)^{j₂} Δ₂^{n−j₁−j₂} h
+ D(j₁, j₂ + 1) (r⁻¹∂ᵣ)^{j₁} (ρ⁻¹∂_ρ)^{j₂+1} Δ₂^{n−j₁−j₂} h] Pₖ Pℓ`. -/
theorem smoothLaplacian_biaxialMonomial_invCoordDeriv_iterate_eqOn {n j₁ j₂ : ℕ}
    (hj : j₁ + j₂ ≤ n) :
    EqOn (fun X => ((∏ i ∈ Finset.Icc 1 j₁, ((2 * k + p : ℝ) - (2 * i - 1))) *
        ∏ i ∈ Finset.Icc 1 j₂, ((2 * ℓ + q : ℝ) - (2 * i - 1))) •
        smoothLaplacian (biaxialMonomial q 0 0 ((invCoordDeriv 0)^[j₁] ((invCoordDeriv 1)^[j₂]
          (planarLaplacian^[n - j₁ - j₂] h))) (cliffordPolynomialRealize p Pk)
          (cliffordPolynomialRealize q Pl)) X)
      (biaxialMonomial q 0 0 (fun t =>
        (∏ i ∈ Finset.Icc 1 j₁, ((2 * k + p : ℝ) - (2 * i - 1))) *
          (∏ i ∈ Finset.Icc 1 j₂, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
          (invCoordDeriv 0)^[j₁] ((invCoordDeriv 1)^[j₂] (planarLaplacian^[n + 1 - j₁ - j₂] h)) t +
        (∏ i ∈ Finset.Icc 1 (j₁ + 1), ((2 * k + p : ℝ) - (2 * i - 1))) *
          (∏ i ∈ Finset.Icc 1 j₂, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
          (invCoordDeriv 0)^[j₁ + 1] ((invCoordDeriv 1)^[j₂] (planarLaplacian^[n - j₁ - j₂] h)) t +
        (∏ i ∈ Finset.Icc 1 j₁, ((2 * k + p : ℝ) - (2 * i - 1))) *
          (∏ i ∈ Finset.Icc 1 (j₂ + 1), ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
          (invCoordDeriv 0)^[j₁] ((invCoordDeriv 1)^[j₂ + 1] (planarLaplacian^[n - j₁ - j₂] h)) t)
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  have h₀ : ∀ t ∈ Ξ, t 0 ≠ 0 := fun t ht => (hpos t ht).1.ne'
  have h₁ : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).2.ne'
  have h0 : ContDiffOn ℝ ∞ (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  have hW := contDiffOn_quadrantRadialDeriv_iterate hΞ h₀ h₁ hh false false j₁ j₂ (n - j₁ - j₂)
  intro X hX
  have hs : radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))) ∈ Ξ := hX
  have e : ∀ W : (Fin 2 → ℝ) → ℝ, biaxialMonomial q 0 0 W (cliffordPolynomialRealize p Pk)
      (cliffordPolynomialRealize q Pl) = biaxialMul q (fun r ρ => W (radialPlanePoint r ρ))
        (fun r ρ => (0 : (Fin 2 → ℝ) → ℝ) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) := fun W => by
    funext Y; simp [biaxialMonomial, biaxialMul]
  have hL := smoothLaplacian_iterate_biaxialMul_eqOn hΞ hpos hPk hPl hW h0 1 hX
  rw [quadrantLaplacian_iterate_zero] at hL
  simp only [Function.iterate_one] at hL
  have hq := quadrantLaplacian_quadrantRadialDeriv_iterate_eqOn hΞ h₀ h₁ hh
    (2 * k + p - 1) (2 * ℓ + q - 1) false false j₁ j₂ (n - j₁ - j₂) hs
  simp only [quadrantRadialDeriv_false] at hL hq
  rw [show n - j₁ - j₂ + 1 = n + 1 - j₁ - j₂ by omega] at hq
  dsimp only
  rw [e, hL, e]
  simp only [biaxialMul, hq, Finset.prod_Icc_succ_top (by omega : 1 ≤ j₁ + 1),
    Finset.prod_Icc_succ_top (by omega : 1 ≤ j₂ + 1)]
  push_cast
  simp only [Pi.zero_apply, zero_smul, add_zero]
  rw [← smul_mul_assoc, ← smul_mul_assoc, smul_smul]
  congr 3
  ring

include hΞ hpos hh hPk hPl in
/-- **[PSS17, (6)], p. 5**: on `Ω`, `Δⁿ⁺¹(h Pₖ Pℓ) = (T₁ + T₂ + T₃) Pₖ Pℓ` with
`T₁ = ∑_{j₁+j₂≤n} C(n; j₁, j₂, n − j₁ − j₂) D(j₁, j₂) (r⁻¹∂ᵣ)^{j₁} (ρ⁻¹∂_ρ)^{j₂}
Δ₂^{n+1−j₁−j₂} h`, `T₂ = ∑_{j₁+j₂≤n+1, j₁≥1} C(n; j₁ − 1, j₂, n + 1 − j₁ − j₂) D(j₁, j₂) ⋯`,
`T₃ = ∑_{j₁+j₂≤n+1, j₂≥1} C(n; j₁, j₂ − 1, n + 1 − j₁ − j₂) D(j₁, j₂) ⋯`: Lemma 2 for `n + 1`
regrouped by Pascal's rule (`sum_multinomial_three_succ`). -/
theorem smoothLaplacian_iterate_succ_biaxialMonomial_eqOn (n : ℕ) :
    EqOn (smoothLaplacian^[n + 1] (biaxialMonomial q 0 0 h (cliffordPolynomialRealize p Pk)
        (cliffordPolynomialRealize q Pl)))
      (biaxialMonomial q 0 0 (fun t =>
        (∑ j ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun j => j.1 + j.2 ≤ n),
          (Nat.multinomial Finset.univ ![j.1, j.2, n - j.1 - j.2] : ℝ) *
            ((∏ i ∈ Finset.Icc 1 j.1, ((2 * k + p : ℝ) - (2 * i - 1))) *
              ∏ i ∈ Finset.Icc 1 j.2, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
            (invCoordDeriv 0)^[j.1] ((invCoordDeriv 1)^[j.2]
              (planarLaplacian^[n + 1 - j.1 - j.2] h)) t) +
        (∑ j ∈ (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
            (fun j => j.1 + j.2 ≤ n + 1 ∧ 1 ≤ j.1),
          (Nat.multinomial Finset.univ ![j.1 - 1, j.2, n + 1 - j.1 - j.2] : ℝ) *
            ((∏ i ∈ Finset.Icc 1 j.1, ((2 * k + p : ℝ) - (2 * i - 1))) *
              ∏ i ∈ Finset.Icc 1 j.2, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
            (invCoordDeriv 0)^[j.1] ((invCoordDeriv 1)^[j.2]
              (planarLaplacian^[n + 1 - j.1 - j.2] h)) t) +
        (∑ j ∈ (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
            (fun j => j.1 + j.2 ≤ n + 1 ∧ 1 ≤ j.2),
          (Nat.multinomial Finset.univ ![j.1, j.2 - 1, n + 1 - j.1 - j.2] : ℝ) *
            ((∏ i ∈ Finset.Icc 1 j.1, ((2 * k + p : ℝ) - (2 * i - 1))) *
              ∏ i ∈ Finset.Icc 1 j.2, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
            (invCoordDeriv 0)^[j.1] ((invCoordDeriv 1)^[j.2]
              (planarLaplacian^[n + 1 - j.1 - j.2] h)) t))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  intro X hX
  rw [smoothLaplacian_iterate_biaxialMonomial_eqOn hΞ hpos hPk hPl hh (by norm_num) (by norm_num)
    (n + 1) hX]
  exact congrArg (fun F => biaxialMonomial q 0 0 F _ _ X) (funext fun t =>
    (sum_multinomial_three_succ n
      (fun a b => (∏ i ∈ Finset.Icc 1 a, ((2 * k + p : ℝ) - (2 * i - 1))) *
        ∏ i ∈ Finset.Icc 1 b, ((2 * ℓ + q : ℝ) - (2 * i - 1))) (fun a b =>
        (invCoordDeriv 0)^[a] ((invCoordDeriv 1)^[b] (planarLaplacian^[n + 1 - a - b] h)) t)).symm)


end Lemma2

/-! ## [PSS17, Theorem 3] -/

/-- `(2K)‼ = 2ᴷ K! = d(K)`. -/
private theorem doubleFactorial_eq_lemmaTwoCoeff (K : ℕ) :
    (((2 * K)‼ : ℕ) : ℝ) = lemmaTwoCoeff (2 * K) K := by
  rw [lemmaTwoCoeff_two_mul_self, Nat.doubleFactorial_two_mul]
  push_cast; ring

/-- **A solution of `∂_z Δ_zᵘ w = 0` of class `C^{2μ+1}` has `Δ_z^{μ+1} w = 0`** [PSS17, proof of
Theorem 3, p. 7]: it is smooth (`contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate`), and
`Δ_zᵘu`, `Δ_zᵘv` are then harmonic (`planarLaplacian_iterate_succ_eq_zero_of_antiCauchyRiemann`). -/
theorem planarLaplacian_iterate_succ_eq_zero_of_antiCauchyRiemann_of_contDiffOn
    {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) {μ : ℕ} {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ (2 * μ + 1 : ℕ) u Ξ) (hv : ContDiffOn ℝ (2 * μ + 1 : ℕ) v Ξ)
    (h₁ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] u) s +
      coordDeriv 1 (planarLaplacian^[μ] v) s = 0)
    (h₂ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] v) s -
      coordDeriv 1 (planarLaplacian^[μ] u) s = 0) :
    (∀ s ∈ Ξ, planarLaplacian^[μ + 1] u s = 0) ∧ ∀ s ∈ Ξ, planarLaplacian^[μ + 1] v s = 0 :=
  have h := contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate hΞ hu hv h₁ h₂
  planarLaplacian_iterate_succ_eq_zero_of_antiCauchyRiemann hΞ h.1 h.2 h₁ h₂

section Theorem3

variable {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {μ : ℕ}
  {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ (2 * μ + 1 : ℕ) u Ξ)
  (hv : ContDiffOn ℝ (2 * μ + 1 : ℕ) v Ξ)
  (h₁ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] u) s +
    coordDeriv 1 (planarLaplacian^[μ] v) s = 0)
  (h₂ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] v) s -
    coordDeriv 1 (planarLaplacian^[μ] u) s = 0)
  {k ℓ : ℕ} {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
  {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)

include hΞ hpos hu hv h₁ h₂

/-- The collapse of `(Δ₂ + aEᵣ + bE_ρ)^{μ+K₁+K₂}` on `u` and `v` for `a = 2K₁`, `b = 2K₂`, with the
constant of [PSS17, proof of Theorem 3]. -/
private theorem collapse (s₁ s₂ : Bool) {P Q : ℕ} (hp : p = 2 * P + 1) (hq : q = 2 * Q + 1)
    {g : (Fin 2 → ℝ) → ℝ} (hg : g = u ∨ g = v) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    (quadrantLaplacian (2 * k + p - 1) (2 * ℓ + q - 1) s₁ s₂)^[μ + k + ℓ + (p + q - 2) / 2] g t =
      ((2 * k + p - 1)‼ : ℝ) * (2 * ℓ + q - 1)‼ *
        Nat.multinomial Finset.univ ![k + (p - 1) / 2, ℓ + (q - 1) / 2, μ] *
          (quadrantRadialDeriv 0 s₁)^[k + (p - 1) / 2] ((quadrantRadialDeriv 1 s₂)^[ℓ + (q - 1) / 2]
            (planarLaplacian^[μ] g)) t := by
  subst hp hq
  obtain ⟨hu', hv'⟩ := contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate hΞ hu hv h₁ h₂
  have h₀' : ∀ t ∈ Ξ, t 0 ≠ 0 := fun t ht => (hpos t ht).1.ne'
  have h₁' : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).2.ne'
  obtain ⟨Lu, Lv⟩ := planarLaplacian_iterate_succ_eq_zero_of_antiCauchyRiemann hΞ hu' hv' h₁ h₂
  have hgs : ContDiffOn ℝ ∞ g Ξ := by rcases hg with rfl | rfl <;> assumption
  have hgL : ∀ s ∈ Ξ, planarLaplacian^[μ + 1] g s = 0 := by rcases hg with rfl | rfl <;> assumption
  have ea : (2 * k + ((2 * P + 1 : ℕ) : ℝ) - 1) = 2 * ((k + P : ℕ) : ℝ) := by push_cast; ring
  have eb : (2 * ℓ + ((2 * Q + 1 : ℕ) : ℝ) - 1) = 2 * ((ℓ + Q : ℕ) : ℝ) := by push_cast; ring
  have en : μ + k + ℓ + (2 * P + 1 + (2 * Q + 1) - 2) / 2 = μ + (k + P) + (ℓ + Q) := by omega
  rw [ea, eb, en, quadrantLaplacian_iterate_eqOn_of_laplacian_eq_zero hΞ h₀' h₁' hgs μ
    (k + P) (ℓ + Q) hgL s₁ s₂ ht]
  beta_reduce
  rw [show (2 * P + 1 - 1) / 2 = P by omega,
    show (2 * Q + 1 - 1) / 2 = Q by omega,
    show 2 * k + (2 * P + 1) - 1 = 2 * (k + P) by omega,
    show 2 * ℓ + (2 * Q + 1) - 1 = 2 * (ℓ + Q) by omega,
    doubleFactorial_eq_lemmaTwoCoeff, doubleFactorial_eq_lemmaTwoCoeff]
  have hm := choose_mul_choose_eq_multinomial (n := μ + (k + P) + (ℓ + Q)) (j₁ := k + P)
    (j₂ := ℓ + Q) (by omega)
  rw [show μ + (k + P) + (ℓ + Q) - (k + P) - (ℓ + Q) = μ by omega,
    show μ + (k + P) + (ℓ + Q) - (ℓ + Q) = μ + (k + P) by omega] at hm
  rw [← hm]
  push_cast
  ring

include hPk hPl in
/-- **[PSS17, proof of Theorem 3]**, `Ft^{μ,+}` in closed form: for `p`, `q` odd and `u + iv` a
solution of `∂_z Δ₂^μ (u + iv) = 0` (2) on `Ξ`, on `Ω`,
`Δ^{μ+k+ℓ+(m−2)/2} [(u + ωνv) Pₖ Pℓ] = (2k + p − 1)!! (2ℓ + q − 1)!!
C(μ + k + ℓ + (m−2)/2; k + (p−1)/2, ℓ + (q−1)/2, μ) (A + ωνB) Pₖ Pℓ`, with
`A = (r⁻¹∂ᵣ)^{k+(p−1)/2} (ρ⁻¹∂_ρ)^{ℓ+(q−1)/2} Δ₂^μ u`,
`B = (∂ᵣr⁻¹)^{k+(p−1)/2} (∂_ρρ⁻¹)^{ℓ+(q−1)/2} Δ₂^μ v`. -/
theorem smoothLaplacian_iterate_biaxialFueterPlus_eqOn (hp : Odd p) (hq : Odd q) :
    EqOn (smoothLaplacian^[μ + k + ℓ + (p + q - 2) / 2] (biaxialMul q
        (fun r ρ => u (radialPlanePoint r ρ)) (fun r ρ => v (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialMul q
        (fun r ρ => ((2 * k + p - 1)‼ : ℝ) * (2 * ℓ + q - 1)‼ *
          Nat.multinomial Finset.univ ![k + (p - 1) / 2, ℓ + (q - 1) / 2, μ] *
          (invCoordDeriv 0)^[k + (p - 1) / 2] ((invCoordDeriv 1)^[ℓ + (q - 1) / 2]
            (planarLaplacian^[μ] u)) (radialPlanePoint r ρ))
        (fun r ρ => ((2 * k + p - 1)‼ : ℝ) * (2 * ℓ + q - 1)‼ *
          Nat.multinomial Finset.univ ![k + (p - 1) / 2, ℓ + (q - 1) / 2, μ] *
          (derivInvCoord 0)^[k + (p - 1) / 2] ((derivInvCoord 1)^[ℓ + (q - 1) / 2]
            (planarLaplacian^[μ] v)) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hq
  intro X hX
  have hs : radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))) ∈ Ξ := hX
  obtain ⟨hu', hv'⟩ := contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate hΞ hu hv h₁ h₂
  rw [smoothLaplacian_iterate_biaxialMul_eqOn hΞ hpos hPk hPl hu' hv' _ hX]
  simp only [biaxialMul, collapse hΞ hpos hu hv h₁ h₂ _ _ hP hQ (Or.inl rfl) hs,
    collapse hΞ hpos hu hv h₁ h₂ _ _ hP hQ (Or.inr rfl) hs, quadrantRadialDeriv_false,
    quadrantRadialDeriv_true]

include hPk hPl in
/-- **[PSS17, proof of Theorem 3]**, `Ft^{μ,−}` in closed form: on `Ω`,
`Δ^{μ+k+ℓ+(m−2)/2} [(ωu + νv) Pₖ Pℓ] = (2k + p − 1)!! (2ℓ + q − 1)!!
C(μ + k + ℓ + (m−2)/2; k + (p−1)/2, ℓ + (q−1)/2, μ) (ωC + νD) Pₖ Pℓ`, with
`C = (∂ᵣr⁻¹)^{k+(p−1)/2} (ρ⁻¹∂_ρ)^{ℓ+(q−1)/2} Δ₂^μ u`,
`D = (r⁻¹∂ᵣ)^{k+(p−1)/2} (∂_ρρ⁻¹)^{ℓ+(q−1)/2} Δ₂^μ v`. -/
theorem smoothLaplacian_iterate_biaxialFueterMinus_eqOn (hp : Odd p) (hq : Odd q) :
    EqOn (smoothLaplacian^[μ + k + ℓ + (p + q - 2) / 2] (biaxialOddMul q
        (fun r ρ => u (radialPlanePoint r ρ)) (fun r ρ => v (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialOddMul q
        (fun r ρ => ((2 * k + p - 1)‼ : ℝ) * (2 * ℓ + q - 1)‼ *
          Nat.multinomial Finset.univ ![k + (p - 1) / 2, ℓ + (q - 1) / 2, μ] *
          (derivInvCoord 0)^[k + (p - 1) / 2] ((invCoordDeriv 1)^[ℓ + (q - 1) / 2]
            (planarLaplacian^[μ] u)) (radialPlanePoint r ρ))
        (fun r ρ => ((2 * k + p - 1)‼ : ℝ) * (2 * ℓ + q - 1)‼ *
          Nat.multinomial Finset.univ ![k + (p - 1) / 2, ℓ + (q - 1) / 2, μ] *
          (invCoordDeriv 0)^[k + (p - 1) / 2] ((derivInvCoord 1)^[ℓ + (q - 1) / 2]
            (planarLaplacian^[μ] v)) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) := by
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hq
  intro X hX
  have hs : radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))) ∈ Ξ := hX
  obtain ⟨hu', hv'⟩ := contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate hΞ hu hv h₁ h₂
  rw [smoothLaplacian_iterate_biaxialOddMul_eqOn hΞ hpos hPk hPl hu' hv' _ hX]
  simp only [biaxialOddMul, collapse hΞ hpos hu hv h₁ h₂ _ _ hP hQ (Or.inl rfl) hs,
    collapse hΞ hpos hu hv h₁ h₂ _ _ hP hQ (Or.inr rfl) hs, quadrantRadialDeriv_false,
    quadrantRadialDeriv_true]

include hPk hPl in
/-- **[PSS17, Theorem 3], `Ft^{μ,+}`**: for `p`, `q` odd and `w = u + iv` a solution of
`∂_z Δ₂^μ w = 0` (2) on an open `Ξ` of the quadrant, `u`, `v` of class `C^{2μ+1}` (smooth then by
`contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate`), and `Pₖ`, `Pℓ`
homogeneous monogenic, `Ft^{μ,+}_{p,q}[w, Pₖ, Pℓ] = Δ^{μ+k+ℓ+(m−2)/2} [(u + ωνv) Pₖ Pℓ]` is
monogenic in `Ω`: by the closed form, `(A, B)` solves the first system of [PSS17, Remark 2]. -/
theorem smoothMonogenicOnNhd_biaxialFueterPlus (hp : Odd p) (hq : Odd q) :
    SmoothMonogenicOnNhd (smoothLaplacian^[μ + k + ℓ + (p + q - 2) / 2] (biaxialMul q
        (fun r ρ => u (radialPlanePoint r ρ)) (fun r ρ => v (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialDomain p q Ξ) := by
  have hU := isOpen_biaxialDomain (p := p) (q := q) hΞ
  have h₀' : ∀ t ∈ Ξ, t 0 ≠ 0 := fun t ht => (hpos t ht).1.ne'
  have h₁' : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).2.ne'
  obtain ⟨hu', hv'⟩ := contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate hΞ hu hv h₁ h₂
  rw [smoothMonogenicOnNhd_congr hU
    (smoothLaplacian_iterate_biaxialFueterPlus_eqOn hΞ hpos hu hv h₁ h₂ hPk hPl hp hq),
    smoothMonogenicOnNhd_iff_of_isOpen hU]
  obtain ⟨P, rfl⟩ := hp
  obtain ⟨Q, rfl⟩ := hq
  rw [show (2 * P + 1 - 1) / 2 = P by omega, show (2 * Q + 1 - 1) / 2 = Q by omega]
  set c : ℝ := ((2 * k + (2 * P + 1) - 1)‼ : ℝ) * (2 * ℓ + (2 * Q + 1) - 1)‼ *
    Nat.multinomial Finset.univ ![k + P, ℓ + Q, μ]
  have hA : ContDiffOn ℝ ∞ ((invCoordDeriv 0)^[k + P] ((invCoordDeriv 1)^[ℓ + Q]
      (planarLaplacian^[μ] u))) Ξ := by
    simpa using contDiffOn_quadrantRadialDeriv_iterate hΞ h₀' h₁' hu' false false (k + P) (ℓ + Q) μ
  have hB : ContDiffOn ℝ ∞ ((derivInvCoord 0)^[k + P] ((derivInvCoord 1)^[ℓ + Q]
      (planarLaplacian^[μ] v))) Ξ := by
    simpa using contDiffOn_quadrantRadialDeriv_iterate hΞ h₀' h₁' hv' true true (k + P) (ℓ + Q) μ
  have hU' : ContDiffOn ℝ ∞ (planarLaplacian^[μ] u) Ξ := by
    simpa using contDiffOn_quadrantRadialDeriv_iterate hΞ h₀' h₁' hu' false false 0 0 μ
  have hV' : ContDiffOn ℝ ∞ (planarLaplacian^[μ] v) Ξ := by
    simpa using contDiffOn_quadrantRadialDeriv_iterate hΞ h₀' h₁' hv' false false 0 0 μ
  have hM : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => (fun r ρ => c * (invCoordDeriv 0)^[k + P]
      ((invCoordDeriv 1)^[ℓ + Q] (planarLaplacian^[μ] u)) (radialPlanePoint r ρ)) (s 0) (s 1)) Ξ :=
    by simpa only [radialPlanePoint_eta] using contDiffOn_const.mul hA
  have hN : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => (fun r ρ => c * (derivInvCoord 0)^[k + P]
      ((derivInvCoord 1)^[ℓ + Q] (planarLaplacian^[μ] v)) (radialPlanePoint r ρ)) (s 0) (s 1)) Ξ :=
    by simpa only [radialPlanePoint_eta] using contDiffOn_const.mul hB
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  refine ⟨cliffordSmoothOn_biaxialMul hpos hM hN Pk Pl, fun X hX =>
    smoothDirac_biaxialMul_eq_zero_of_vekua hΞ hpos (hM.of_le h1) (hN.of_le h1) hPk hPl
      (fun s hs => ?_) X hX⟩
  obtain ⟨e1, e2⟩ := quadrantVekua_even hΞ h₀' h₁' hU' hV' h₁ h₂ (k + P) (ℓ + Q)
  have dA := fun j => coordDeriv_const_mul_apply j c
    ((hA.contDiffAt (hΞ.mem_nhds hs)).differentiableAt (by simp))
  have dB := fun j => coordDeriv_const_mul_apply j c
    ((hB.contDiffAt (hΞ.mem_nhds hs)).differentiableAt (by simp))
  simp only [radialPlanePoint_eta, dA, dB]
  have e1 := e1 s hs
  have e2 := e2 s hs
  push_cast at e1 e2 ⊢
  constructor
  · linear_combination c * e1
  · linear_combination c * e2

include hPk hPl in
/-- **[PSS17, Theorem 3], `Ft^{μ,−}`**: under the hypotheses of
`smoothMonogenicOnNhd_biaxialFueterPlus`, `Ft^{μ,−}_{p,q}[w, Pₖ, Pℓ] =
Δ^{μ+k+ℓ+(m−2)/2} [(ωu + νv) Pₖ Pℓ]` is monogenic in `Ω`: `(C, D)` solves the second system of
[PSS17, Remark 2]. -/
theorem smoothMonogenicOnNhd_biaxialFueterMinus (hp : Odd p) (hq : Odd q) :
    SmoothMonogenicOnNhd (smoothLaplacian^[μ + k + ℓ + (p + q - 2) / 2] (biaxialOddMul q
        (fun r ρ => u (radialPlanePoint r ρ)) (fun r ρ => v (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialDomain p q Ξ) := by
  have hU := isOpen_biaxialDomain (p := p) (q := q) hΞ
  have h₀' : ∀ t ∈ Ξ, t 0 ≠ 0 := fun t ht => (hpos t ht).1.ne'
  have h₁' : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).2.ne'
  obtain ⟨hu', hv'⟩ := contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate hΞ hu hv h₁ h₂
  rw [smoothMonogenicOnNhd_congr hU
    (smoothLaplacian_iterate_biaxialFueterMinus_eqOn hΞ hpos hu hv h₁ h₂ hPk hPl hp hq),
    smoothMonogenicOnNhd_iff_of_isOpen hU]
  obtain ⟨P, rfl⟩ := hp
  obtain ⟨Q, rfl⟩ := hq
  rw [show (2 * P + 1 - 1) / 2 = P by omega, show (2 * Q + 1 - 1) / 2 = Q by omega]
  set c : ℝ := ((2 * k + (2 * P + 1) - 1)‼ : ℝ) * (2 * ℓ + (2 * Q + 1) - 1)‼ *
    Nat.multinomial Finset.univ ![k + P, ℓ + Q, μ]
  have hC : ContDiffOn ℝ ∞ ((derivInvCoord 0)^[k + P] ((invCoordDeriv 1)^[ℓ + Q]
      (planarLaplacian^[μ] u))) Ξ := by
    simpa using contDiffOn_quadrantRadialDeriv_iterate hΞ h₀' h₁' hu' true false (k + P) (ℓ + Q) μ
  have hD : ContDiffOn ℝ ∞ ((invCoordDeriv 0)^[k + P] ((derivInvCoord 1)^[ℓ + Q]
      (planarLaplacian^[μ] v))) Ξ := by
    simpa using contDiffOn_quadrantRadialDeriv_iterate hΞ h₀' h₁' hv' false true (k + P) (ℓ + Q) μ
  have hU' : ContDiffOn ℝ ∞ (planarLaplacian^[μ] u) Ξ := by
    simpa using contDiffOn_quadrantRadialDeriv_iterate hΞ h₀' h₁' hu' false false 0 0 μ
  have hV' : ContDiffOn ℝ ∞ (planarLaplacian^[μ] v) Ξ := by
    simpa using contDiffOn_quadrantRadialDeriv_iterate hΞ h₀' h₁' hv' false false 0 0 μ
  have hM : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => (fun r ρ => c * (derivInvCoord 0)^[k + P]
      ((invCoordDeriv 1)^[ℓ + Q] (planarLaplacian^[μ] u)) (radialPlanePoint r ρ)) (s 0) (s 1)) Ξ :=
    by simpa only [radialPlanePoint_eta] using contDiffOn_const.mul hC
  have hN : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => (fun r ρ => c * (invCoordDeriv 0)^[k + P]
      ((derivInvCoord 1)^[ℓ + Q] (planarLaplacian^[μ] v)) (radialPlanePoint r ρ)) (s 0) (s 1)) Ξ :=
    by simpa only [radialPlanePoint_eta] using contDiffOn_const.mul hD
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  refine ⟨cliffordSmoothOn_biaxialOddMul hpos hM hN Pk Pl, fun X hX =>
    smoothDirac_biaxialOddMul_eq_zero_of_vekua hΞ hpos (hM.of_le h1) (hN.of_le h1) hPk hPl
      (fun s hs => ?_) X hX⟩
  obtain ⟨e1, e2⟩ := quadrantVekua_odd hΞ h₀' h₁' hU' hV' h₁ h₂ (k + P) (ℓ + Q)
  have dC := fun j => coordDeriv_const_mul_apply j c
    ((hC.contDiffAt (hΞ.mem_nhds hs)).differentiableAt (by simp))
  have dD := fun j => coordDeriv_const_mul_apply j c
    ((hD.contDiffAt (hΞ.mem_nhds hs)).differentiableAt (by simp))
  simp only [radialPlanePoint_eta, dC, dD]
  have e1 := e1 s hs
  have e2 := e2 s hs
  push_cast at e1 e2 ⊢
  constructor
  · linear_combination c * e1
  · linear_combination c * e2

end Theorem3

/-! ## The closed form of [PSS17, Theorem 1] -/

/-- **[PSS17, p. 3]** ([PQS06], [PS09]): for odd `m`, `u + iv` holomorphic on an open `Ξ` of the
upper half plane and `P_K` homogeneous monogenic of degree `K`, the function (1)
`(∂²_{X₀} + Δ_X)^{K+(m−1)/2} [(u(X₀, R) + (X/R) v(X₀, R)) P_K(X)]` equals
`(2K + m − 1)!! ((R⁻¹∂_R)^{K+(m−1)/2} u + (X/R) (∂_R R⁻¹)^{K+(m−1)/2} v) P_K(X)` on
`Ω = {(X₀, X) : (X₀, R) ∈ Ξ}`, `R = |X|`. -/
theorem smoothCKLaplacian_iterate_radialAxialMul_holomorphic_eqOn {m : ℕ} (hm : Odd m) {K : ℕ}
    {Ξ : Set ℂ} (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ξ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m K) :
    EqOn (smoothCKLaplacian^[K + (m - 1) / 2]
        (radialAxialMul m (holPlaneRe f) (holPlaneIm f) (cliffordPolynomialRealize m P)))
      (radialAxialMul m
        (fun t => ((2 * K + m - 1)‼ : ℝ) * (invCoordDeriv 1)^[K + (m - 1) / 2] (holPlaneRe f) t)
        (fun t => ((2 * K + m - 1)‼ : ℝ) * (derivInvCoord 1)^[K + (m - 1) / 2] (holPlaneIm f) t)
        (cliffordPolynomialRealize m P)) (radialAxialDomain m (planeToC ⁻¹' Ξ)) := by
  obtain ⟨M, rfl⟩ := hm
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hpos : ∀ t ∈ planeToC ⁻¹' Ξ, 0 < t 1 := fun t ht => by simpa [planeToC] using hΞpos _ ht
  have e := smoothCKLaplacian_iterate_radialAxialMul_eqOn_of_cauchyRiemann (p := 0) hΞ' hpos hP
    (contDiffOn_holPlaneRe hΞ hf) (contDiffOn_holPlaneIm hΞ hf)
    (fun t ht => by simpa using (holPlane_cauchyRiemann hΞ hf ht).1)
    (fun t ht => by simpa using (holPlane_cauchyRiemann hΞ hf ht).2)
  rw [show (2 * M + 1 - 1) / 2 = M by omega, show 2 * K + (2 * M + 1) - 1 = 2 * (K + M) by omega,
    doubleFactorial_eq_lemmaTwoCoeff]
  simpa using e

/-! ## Antiholomorphic initial functions: [PSS17, Theorem 2] -/

section Antiholomorphic

variable {Ξc : Set ℂ} {w : ℂ → ℂ}

private theorem coordDeriv_neg (j : Fin 2) (g : (Fin 2 → ℝ) → ℝ) (t : Fin 2 → ℝ) :
    coordDeriv j (fun s => -g s) t = -coordDeriv j g t := by
  simp [coordDeriv]

/-- **The real and imaginary parts of an antiholomorphic function**: for `w̄` holomorphic on an open
`Ξ ⊂ ℂ`, `u = Re w(t₁ + it₂)`, `v = Im w(t₁ + it₂)` are smooth and `∂_z (u + iv) = 0`:
`∂ₜ₁u + ∂ₜ₂v = 0`, `∂ₜ₁v − ∂ₜ₂u = 0`. -/
theorem antiholomorphic_holPlane (hΞ : IsOpen Ξc)
    (hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ (w z)) Ξc) :
    ContDiffOn ℝ ∞ (holPlaneRe w) (planeToC ⁻¹' Ξc) ∧
      ContDiffOn ℝ ∞ (holPlaneIm w) (planeToC ⁻¹' Ξc) ∧
      (∀ s ∈ planeToC ⁻¹' Ξc, coordDeriv 0 (holPlaneRe w) s + coordDeriv 1 (holPlaneIm w) s = 0) ∧
      ∀ s ∈ planeToC ⁻¹' Ξc, coordDeriv 0 (holPlaneIm w) s - coordDeriv 1 (holPlaneRe w) s = 0 := by
  have eRe : holPlaneRe (fun z => starRingEnd ℂ (w z)) = holPlaneRe w := by
    funext s; simp [holPlaneRe]
  have eIm : holPlaneIm w = fun s => -holPlaneIm (fun z => starRingEnd ℂ (w z)) s := by
    funext s; simp [holPlaneIm]
  refine ⟨eRe ▸ contDiffOn_holPlaneRe hΞ hw, eIm ▸ (contDiffOn_holPlaneIm hΞ hw).neg,
    fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, -⟩ := holPlane_cauchyRiemann hΞ hw hs
    rw [eIm, coordDeriv_neg, ← eRe]; linarith
  · obtain ⟨-, h2⟩ := holPlane_cauchyRiemann hΞ hw hs
    rw [eIm, coordDeriv_neg, ← eRe]; linarith

/-- A point of `Ξ` in the open quadrant `Re, Im > 0` has positive coordinates. -/
theorem pos_of_mem_planeToC_preimage_quadrant (hΞpos : ∀ z ∈ Ξc, 0 < z.re ∧ 0 < z.im) :
    ∀ s ∈ planeToC ⁻¹' Ξc, 0 < s 0 ∧ 0 < s 1 := fun s hs => by
  simpa [planeToC] using hΞpos _ hs

/-- **[PSS17, Theorem 2]**: for `p`, `q` odd, `w = u + iv` antiholomorphic on an open `Ξ` of the
quadrant and `Pₖ`, `Pℓ` homogeneous monogenic, `Ft^±_{p,q}[w, Pₖ, Pℓ]`, i.e.
`Δ^{k+ℓ+(m−2)/2} [(u + ωνv) Pₖ Pℓ]` and `Δ^{k+ℓ+(m−2)/2} [(ωu + νv) Pₖ Pℓ]`, are monogenic in
`Ω`: the case `μ = 0` of [PSS17, Theorem 3]. -/
theorem smoothMonogenicOnNhd_biaxialFueter_antiholomorphic (hp : Odd p) (hq : Odd q)
    (hΞ : IsOpen Ξc) (hΞpos : ∀ z ∈ Ξc, 0 < z.re ∧ 0 < z.im)
    (hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ (w z)) Ξc) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    SmoothMonogenicOnNhd (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialMul q
        (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) ∧
    SmoothMonogenicOnNhd (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialOddMul q
        (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) := by
  obtain ⟨hu, hv, h₁, h₂⟩ := antiholomorphic_holPlane hΞ hw
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hpos := pos_of_mem_planeToC_preimage_quadrant hΞpos
  have e : k + ℓ + (p + q - 2) / 2 = 0 + k + ℓ + (p + q - 2) / 2 := by omega
  rw [e]
  have hu1 : ContDiffOn ℝ (2 * 0 + 1 : ℕ) _ _ := hu.of_le (WithTop.coe_le_coe.2 le_top)
  have hv1 : ContDiffOn ℝ (2 * 0 + 1 : ℕ) _ _ := hv.of_le (WithTop.coe_le_coe.2 le_top)
  exact ⟨smoothMonogenicOnNhd_biaxialFueterPlus hΞ' hpos hu1 hv1 h₁ h₂ hPk hPl hp hq,
    smoothMonogenicOnNhd_biaxialFueterMinus hΞ' hpos hu1 hv1 h₁ h₂ hPk hPl hp hq⟩

end Antiholomorphic

end CliffordAnalysis
