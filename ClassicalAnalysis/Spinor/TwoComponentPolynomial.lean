/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.HarmonicPolynomial
public import ClassicalAnalysis.Spinor.TwoComponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Vectors as spinors: `x_{AA'}` and `∇_{AA'}` on `ℝ⁴`

[BDeSKS18, §2.2, pp. 3–4]: a point `v = (v₀, v₁, v₂, v₃)` of `ℝ⁴` is the spinor
`x_{AA'} = (1/√2)[[v₀ + iv₃, v₁ + iv₂], [−v₁ + iv₂, v₀ − iv₃]]` (`spinX`) and the gradient is
`∇_{AA'} = (1/√2)[[∂₀ + i∂₃, ∂₁ + i∂₂], [−∂₁ + i∂₂, ∂₀ − i∂₃]]` (`spinNabla`), acting on complex
polynomials `MvPolynomial (Fin 4) ℂ`.  Both are built from linear forms: `linX c = ∑ₐ cₐxₐ` and
`linNabla c = ∑ₐ cₐ∂ₐ`, with the coefficients `σ_{AA'}^a` (`spinCoord`).  Raised indices are
`x^{AA'} = ε^{AB}ε^{A'B'}x_{BB'}` (`spinXUp`, `spinXUp_eq`) and `∇^{AA'}` (`spinNablaUp`); for
real `v`, `x^{AA'}` is the complex conjugate of `x_{AA'}`.

## Main results

* `spinNabla_spinX_mul`: the Weyl relation `∇_{AA'}(x_{BB'}p) = ε_{AB}ε_{A'B'}p + x_{BB'}∇_{AA'}p`.
* `hermFischer_spinX_mul`, `hermFischer_spinNabla`, `bilinFischer_spinX_mul`: `x_{AA'}` is adjoint
  to `∇^{AA'}` for the Hermitian Fischer form and to `∇_{AA'}` for the paper's bilinear one.
* `sum_spinX_mul_spinXUp`, `polyLaplacian_eq_sum_spinNabla`: `x_{AA'}x^{AA'} = |x|²`,
  `∇_{AA'}∇^{AA'} = Δ`; `sum_spinXUp_mul_spinNabla`: `x^{AA'}∇_{AA'}` is the Euler operator.
* `sum_spinX_mul_spinXUp_contract`, `sum_spinNabla_spinNablaUp_contract`: (7) as it holds,
  `x_{AA'}x^{BA'} = ½δ_A^B|x|²` and `∇_{AA'}∇^{BA'} = ½δ_A^BΔ`; `sum_spinX_mul_spinXUp_ne_printed`,
  `exists_sum_spinNabla_spinNablaUp_ne_printed`: the printed forms, without the `½`, fail.
-/

@[expose] public section

noncomputable section

open MvPolynomial Complex

namespace ClassicalAnalysis

/-- The factor `1/√2` of the coefficients `σ_{AA'}^a`. -/
def spinCoordScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem spinCoordScale_sq : spinCoordScale ^ 2 = 1 / 2 := by
  rw [spinCoordScale, ← ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

theorem conj_spinCoordScale : starRingEnd ℂ spinCoordScale = spinCoordScale := conj_ofReal _

/-- The coefficients `σ_{AA'}^a`: `x_{AA'} = ∑ₐ σ_{AA'}^a vₐ`. -/
def spinCoord (A A' : Fin 2) (a : Fin 4) : ℂ :=
  spinCoordScale * (![![![1, 0, 0, I], ![0, 1, I, 0]], ![![0, -1, I, 0], ![1, 0, 0, -I]]] A A' a)

theorem sum_spinCoord_mul_spinCoord (A A' B B' : Fin 2) :
    ∑ a, spinCoord A A' a * spinCoord B B' a = spinEps A B * spinEps A' B' := by
  fin_cases A <;> fin_cases A' <;> fin_cases B <;> fin_cases B' <;>
    simp [spinCoord, Fin.sum_univ_four] <;> ring_nf <;> simp [spinCoordScale_sq] <;> ring_nf

theorem conj_spinCoord (A A' : Fin 2) (a : Fin 4) :
    starRingEnd ℂ (spinCoord A A' a) =
      ∑ B, ∑ B', spinEps A B * spinEps A' B' * spinCoord B B' a := by
  fin_cases A <;> fin_cases A' <;> fin_cases a <;>
    simp [spinCoord, Fin.sum_univ_two, conj_spinCoordScale]

theorem sum_spinCoord_mul_conj (a b : Fin 4) :
    ∑ A, ∑ A', spinCoord A A' a * starRingEnd ℂ (spinCoord A A' b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [spinCoord, Fin.sum_univ_two, conj_spinCoordScale] <;> ring_nf <;> simp [spinCoordScale_sq]

theorem sum_conj_mul_spinCoord (a b : Fin 4) :
    ∑ A, ∑ A', starRingEnd ℂ (spinCoord A A' a) * spinCoord A A' b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [spinCoord, Fin.sum_univ_two, conj_spinCoordScale] <;> ring_nf <;> simp [spinCoordScale_sq]

theorem sum_spinCoord_contract (A B : Fin 2) (a b : Fin 4) :
    ∑ A', (spinCoord A A' a * starRingEnd ℂ (spinCoord B A' b) +
      spinCoord A A' b * starRingEnd ℂ (spinCoord B A' a)) = if A = B ∧ a = b then 1 else 0 := by
  fin_cases A <;> fin_cases B <;> fin_cases a <;> fin_cases b <;>
    simp [spinCoord, Fin.sum_univ_two, conj_spinCoordScale] <;> ring_nf <;> simp [spinCoordScale_sq]

/-- Moving two inner sums out. -/
theorem sum_sum_sum_sum_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-! ### Linear forms and directional derivatives -/

/-- The linear form `∑ₐ cₐxₐ`. -/
def linX (c : Fin 4 → ℂ) : MvPolynomial (Fin 4) ℂ := ∑ a, C (c a) * X a

/-- The directional derivative `∑ₐ cₐ∂ₐ`. -/
def linNabla (c : Fin 4 → ℂ) : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  ∑ a, c a • (pderiv a).toLinearMap

theorem linNabla_apply (c : Fin 4 → ℂ) (p : MvPolynomial (Fin 4) ℂ) :
    linNabla c p = ∑ a, c a • pderiv a p := by
  simp [linNabla, LinearMap.sum_apply]

theorem linNabla_mul (c : Fin 4 → ℂ) (p q : MvPolynomial (Fin 4) ℂ) :
    linNabla c (p * q) = linNabla c p * q + p * linNabla c q := by
  simp only [linNabla_apply, Derivation.leibniz, smul_eq_mul, smul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_comm q]
  rw [add_comm]

theorem linNabla_C (c : Fin 4 → ℂ) (z : ℂ) : linNabla c (C z) = 0 := by
  simp [linNabla_apply]

theorem linNabla_linX (c d : Fin 4 → ℂ) : linNabla c (linX d) = C (∑ a, c a * d a) := by
  simp only [linX, map_sum, linNabla_apply, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
    mul_zero, add_zero]
  simp [Pi.single_apply, Algebra.smul_def, mul_comm]

/-- The Weyl relation for linear forms. -/
theorem linNabla_linX_mul (c d : Fin 4 → ℂ) (p : MvPolynomial (Fin 4) ℂ) :
    linNabla c (linX d * p) = (∑ a, c a * d a) • p + linX d * linNabla c p := by
  rw [linNabla_mul, linNabla_linX, C_mul']

theorem linNabla_comm (c d : Fin 4 → ℂ) (p : MvPolynomial (Fin 4) ℂ) :
    linNabla c (linNabla d p) = linNabla d (linNabla c p) := by
  simp only [linNabla_apply, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pderiv_comm, smul_comm]

theorem isHomogeneous_linX (c : Fin 4 → ℂ) : (linX c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun a _ => by
    simpa using (isHomogeneous_C (Fin 4) (c a)).mul (isHomogeneous_X ℂ a)

theorem isHomogeneous_linNabla (c : Fin 4 → ℂ) {k : ℕ} {p : MvPolynomial (Fin 4) ℂ}
    (hp : p.IsHomogeneous k) : (linNabla c p).IsHomogeneous (k - 1) := by
  rw [linNabla_apply]
  exact IsHomogeneous.sum _ _ _ fun a _ => by
    have := hp.pderiv (i := a)
    rw [← mem_homogeneousSubmodule] at this ⊢
    exact Submodule.smul_mem _ _ this

theorem linX_mul_linX (c d : Fin 4 → ℂ) :
    linX c * linX d = ∑ a, ∑ b, C (c a * d b) * (X a * X b) := by
  simp only [linX, Finset.sum_mul, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem linNabla_linNabla (c d : Fin 4 → ℂ) (p : MvPolynomial (Fin 4) ℂ) :
    linNabla c (linNabla d p) = ∑ a, ∑ b, (c a * d b) • pderiv a (pderiv b p) := by
  simp only [linNabla_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

theorem linX_mul_linNabla (c d : Fin 4 → ℂ) (p : MvPolynomial (Fin 4) ℂ) :
    linX c * linNabla d p = ∑ a, ∑ b, C (c a * d b) * (X a * pderiv b p) := by
  simp only [linX, linNabla_apply, Finset.sum_mul, Finset.mul_sum, map_mul, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `(∑ cₐxₐ)p` is adjoint to `∑ f(cₐ)∂ₐ` for the weighted Fischer form `f`. -/
theorem weightedFischer_linX_mul (f : ℂ →+* ℂ) (c : Fin 4 → ℂ) (p q : MvPolynomial (Fin 4) ℂ) :
    weightedFischer f (linX c * p) q = weightedFischer f p (linNabla (fun a => f (c a)) q) := by
  simp only [linX, Finset.sum_mul, weightedFischer_sum_left, linNabla_apply,
    weightedFischer_sum_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, C_mul', weightedFischer_smul_left, weightedFischer_X_mul,
    weightedFischer_smul_right]

/-! ### The spinor coordinates -/

/-- `x_{AA'}`. -/
def spinX (A A' : Fin 2) : MvPolynomial (Fin 4) ℂ := linX (spinCoord A A')

/-- `∇_{AA'}`. -/
def spinNabla (A A' : Fin 2) : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  linNabla (spinCoord A A')

/-- `x^{AA'}`, the conjugate of `x_{AA'}`. -/
def spinXUp (A A' : Fin 2) : MvPolynomial (Fin 4) ℂ :=
  linX fun a => starRingEnd ℂ (spinCoord A A' a)

/-- `∇^{AA'}`. -/
def spinNablaUp (A A' : Fin 2) : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  linNabla fun a => starRingEnd ℂ (spinCoord A A' a)

theorem linX_sum_smul {ι : Type*} (s : Finset ι) (w : ι → ℂ) (c : ι → Fin 4 → ℂ) :
    linX (fun a => ∑ i ∈ s, w i * c i a) = ∑ i ∈ s, w i • linX (c i) := by
  simp only [linX, map_sum, Finset.sum_mul, Finset.smul_sum, map_mul, smul_eq_C_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

theorem linNabla_sum_smul {ι : Type*} (s : Finset ι) (w : ι → ℂ) (c : ι → Fin 4 → ℂ)
    (p : MvPolynomial (Fin 4) ℂ) :
    linNabla (fun a => ∑ i ∈ s, w i * c i a) p = ∑ i ∈ s, w i • linNabla (c i) p := by
  simp only [linNabla_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- `x^{AA'} = ε^{AB}ε^{A'B'}x_{BB'}`. -/
theorem spinXUp_eq (A A' : Fin 2) :
    spinXUp A A' = ∑ B, ∑ B', (spinEps A B * spinEps A' B') • spinX B B' := by
  rw [spinXUp]
  simp_rw [conj_spinCoord]
  have : ∀ a, ∑ B, ∑ B', spinEps A B * spinEps A' B' * spinCoord B B' a =
      ∑ BB' : Fin 2 × Fin 2, (spinEps A BB'.1 * spinEps A' BB'.2) * spinCoord BB'.1 BB'.2 a :=
    fun a => (Fintype.sum_prod_type' _).symm
  simp_rw [this]
  rw [linX_sum_smul, Fintype.sum_prod_type]
  rfl

/-- `∇^{AA'} = ε^{AB}ε^{A'B'}∇_{BB'}`. -/
theorem spinNablaUp_eq (A A' : Fin 2) (p : MvPolynomial (Fin 4) ℂ) :
    spinNablaUp A A' p = ∑ B, ∑ B', (spinEps A B * spinEps A' B') • spinNabla B B' p := by
  rw [spinNablaUp]
  simp_rw [conj_spinCoord]
  have : ∀ a, ∑ B, ∑ B', spinEps A B * spinEps A' B' * spinCoord B B' a =
      ∑ BB' : Fin 2 × Fin 2, (spinEps A BB'.1 * spinEps A' BB'.2) * spinCoord BB'.1 BB'.2 a :=
    fun a => (Fintype.sum_prod_type' _).symm
  simp_rw [this]
  rw [linNabla_sum_smul, Fintype.sum_prod_type]
  rfl

/-- **The Weyl relation** `∇_{AA'}(x_{BB'}p) = ε_{AB}ε_{A'B'}p + x_{BB'}∇_{AA'}p`. -/
theorem spinNabla_spinX_mul (A A' B B' : Fin 2) (p : MvPolynomial (Fin 4) ℂ) :
    spinNabla A A' (spinX B B' * p) =
      (spinEps A B * spinEps A' B') • p + spinX B B' * spinNabla A A' p := by
  rw [spinNabla, spinX, linNabla_linX_mul, sum_spinCoord_mul_spinCoord]

theorem spinNabla_spinX (A A' B B' : Fin 2) :
    spinNabla A A' (spinX B B') = C (spinEps A B * spinEps A' B') := by
  rw [spinNabla, spinX, linNabla_linX, sum_spinCoord_mul_spinCoord]

theorem spinNabla_mul (A A' : Fin 2) (p q : MvPolynomial (Fin 4) ℂ) :
    spinNabla A A' (p * q) = spinNabla A A' p * q + p * spinNabla A A' q :=
  linNabla_mul _ p q

theorem spinNabla_comm (A A' B B' : Fin 2) (p : MvPolynomial (Fin 4) ℂ) :
    spinNabla A A' (spinNabla B B' p) = spinNabla B B' (spinNabla A A' p) :=
  linNabla_comm _ _ p

/-- `x_{AA'}` is adjoint to `∇^{AA'}` for the Hermitian Fischer form. -/
theorem hermFischer_spinX_mul (A A' : Fin 2) (p q : MvPolynomial (Fin 4) ℂ) :
    hermFischer (spinX A A' * p) q = hermFischer p (spinNablaUp A A' q) :=
  weightedFischer_linX_mul _ _ p q

/-- `∇_{AA'}` is adjoint to `x^{AA'}` for the Hermitian Fischer form. -/
theorem hermFischer_spinNabla (A A' : Fin 2) (p q : MvPolynomial (Fin 4) ℂ) :
    hermFischer (spinNabla A A' p) q = hermFischer p (spinXUp A A' * q) := by
  have h := weightedFischer_linX_mul (starRingEnd ℂ) (fun a => starRingEnd ℂ (spinCoord A A' a)) q p
  simp only [Complex.conj_conj] at h
  calc hermFischer (spinNabla A A' p) q = starRingEnd ℂ (hermFischer q (spinNabla A A' p)) :=
        (hermFischer_conj _ _).symm
    _ = starRingEnd ℂ (hermFischer (spinXUp A A' * q) p) := congrArg _ h.symm
    _ = hermFischer p (spinXUp A A' * q) := hermFischer_conj _ _

/-- `∇^{AA'}` is adjoint to `x_{AA'}` for the Hermitian Fischer form. -/
theorem hermFischer_spinNablaUp (A A' : Fin 2) (p q : MvPolynomial (Fin 4) ℂ) :
    hermFischer (spinNablaUp A A' p) q = hermFischer p (spinX A A' * q) := by
  rw [← hermFischer_conj, ← hermFischer_spinX_mul, hermFischer_conj]

/-- **`x_{AA'}` is adjoint to `∇_{AA'}`** for the paper's bilinear Fischer product. -/
theorem bilinFischer_spinX_mul (A A' : Fin 2) (p q : MvPolynomial (Fin 4) ℂ) :
    bilinFischer (spinX A A' * p) q = bilinFischer p (spinNabla A A' q) :=
  weightedFischer_linX_mul _ _ p q

/-! ### `|x|²`, `Δ` and the Euler operator -/

/-- `x_{AA'}x^{AA'} = |x|²`. -/
theorem sum_spinX_mul_spinXUp :
    ∑ A, ∑ A', spinX A A' * spinXUp A A' = polyRadiusSq ℂ 4 := by
  simp only [spinX, spinXUp, linX_mul_linX]
  rw [sum_sum_sum_sum_comm (fun A A' a b => C (spinCoord A A' a *
    starRingEnd ℂ (spinCoord A A' b)) * (X a * X b))]
  simp only [← Finset.sum_mul, ← map_sum, sum_spinCoord_mul_conj, polyRadiusSq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [pow_two]

/-- `∇_{AA'}∇^{AA'} = Δ`. -/
theorem polyLaplacian_eq_sum_spinNabla (p : MvPolynomial (Fin 4) ℂ) :
    polyLaplacian ℂ 4 p = ∑ A, ∑ A', spinNabla A A' (spinNablaUp A A' p) := by
  simp only [spinNabla, spinNablaUp, linNabla_linNabla]
  rw [sum_sum_sum_sum_comm (fun A A' a b => (spinCoord A A' a *
    starRingEnd ℂ (spinCoord A A' b)) • pderiv a (pderiv b p))]
  simp only [← Finset.sum_smul, sum_spinCoord_mul_conj, polyLaplacian_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- `x^{AA'}∇_{AA'} = ∑ₐ vₐ∂ₐ`, the Euler operator. -/
theorem sum_spinXUp_mul_spinNabla (p : MvPolynomial (Fin 4) ℂ) :
    ∑ A, ∑ A', spinXUp A A' * spinNabla A A' p = ∑ a, X a * pderiv a p := by
  simp only [spinNabla, spinXUp, linX_mul_linNabla]
  rw [sum_sum_sum_sum_comm (fun A A' a b => C (starRingEnd ℂ (spinCoord A A' a) *
    spinCoord A A' b) * (X a * pderiv b p))]
  simp only [← Finset.sum_mul, ← map_sum, sum_conj_mul_spinCoord]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem sum_C_mul_X_mul_X_symm (M : Fin 4 → Fin 4 → ℂ) :
    ∑ a, ∑ b, C (M a b) * (X a * X b : MvPolynomial (Fin 4) ℂ) =
      ∑ a, ∑ b, C ((M a b + M b a) / 2) * (X a * X b) := by
  have h : ∑ a, ∑ b, C (M a b) * (X a * X b : MvPolynomial (Fin 4) ℂ) =
      ∑ a, ∑ b, C (M b a) * (X a * X b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm (X b)]
  have e : ∀ a b, C ((M a b + M b a) / 2) * (X a * X b : MvPolynomial (Fin 4) ℂ) =
      C (1 / 2 : ℂ) * (C (M a b) * (X a * X b)) + C (1 / 2 : ℂ) * (C (M b a) * (X a * X b)) := by
    intro a b
    rw [show (M a b + M b a) / 2 = 1 / 2 * M a b + 1 / 2 * M b a by ring, map_add, map_mul,
      map_mul]
    ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← h, ← add_mul, ← map_add]
  norm_num

theorem sum_smul_pderiv_pderiv_symm (M : Fin 4 → Fin 4 → ℂ) (p : MvPolynomial (Fin 4) ℂ) :
    ∑ a, ∑ b, M a b • pderiv a (pderiv b p) =
      ∑ a, ∑ b, ((M a b + M b a) / 2) • pderiv a (pderiv b p) := by
  have h : ∑ a, ∑ b, M a b • pderiv a (pderiv b p) = ∑ a, ∑ b, M b a • pderiv a (pderiv b p) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [pderiv_comm]
  have e : ∀ a b, ((M a b + M b a) / 2) • pderiv a (pderiv b p) =
      (1 / 2 : ℂ) • (M a b • pderiv a (pderiv b p)) +
        (1 / 2 : ℂ) • (M b a • pderiv a (pderiv b p)) := by
    intro a b
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.smul_sum, ← h, ← add_smul]
  norm_num

/-- `∇_{AA'}` commutes with `Δ`. -/
theorem spinNabla_polyLaplacian (A A' : Fin 2) (p : MvPolynomial (Fin 4) ℂ) :
    spinNabla A A' (polyLaplacian ℂ 4 p) = polyLaplacian ℂ 4 (spinNabla A A' p) := by
  simp only [spinNabla, linNabla_apply, polyLaplacian_apply, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pderiv_comm b a, pderiv_comm b a]

/-- (7), as it holds: `x_{AA'}x^{BA'} = ½δ_A^B|x|²`. -/
theorem sum_spinX_mul_spinXUp_contract (A B : Fin 2) :
    ∑ A', spinX A A' * spinXUp B A' = C (if A = B then 1 / 2 else 0) * polyRadiusSq ℂ 4 := by
  have h1 : ∑ A', spinX A A' * spinXUp B A' = ∑ a, ∑ b,
      C (∑ A', spinCoord A A' a * starRingEnd ℂ (spinCoord B A' b)) * (X a * X b) := by
    simp only [spinX, spinXUp, linX_mul_linX, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h1, sum_C_mul_X_mul_X_symm]
  simp_rw [← Finset.sum_add_distrib, sum_spinCoord_contract, polyRadiusSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  by_cases hAB : A = B <;> simp [hAB, pow_two]

/-- (7), as it holds: `∇_{AA'}∇^{BA'} = ½δ_A^BΔ`. -/
theorem sum_spinNabla_spinNablaUp_contract (A B : Fin 2) (p : MvPolynomial (Fin 4) ℂ) :
    ∑ A', spinNabla A A' (spinNablaUp B A' p) =
      (if A = B then (1 / 2 : ℂ) else 0) • polyLaplacian ℂ 4 p := by
  have h1 : ∑ A', spinNabla A A' (spinNablaUp B A' p) = ∑ a, ∑ b,
      (∑ A', spinCoord A A' a * starRingEnd ℂ (spinCoord B A' b)) • pderiv a (pderiv b p) := by
    simp only [spinNabla, spinNablaUp, linNabla_linNabla, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h1, sum_smul_pderiv_pderiv_symm]
  simp_rw [← Finset.sum_add_distrib, sum_spinCoord_contract, polyLaplacian_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  by_cases hAB : A = B <;> simp [hAB]

/-- The printed `x_{AA'}x^{BA'} = ε_A{}^B|x|²` of (7), `ε_A{}^B = δ_A^B` by (3), fails: at
`A = B = 0` the left side is `½|x|²`. -/
theorem sum_spinX_mul_spinXUp_ne_printed : ∑ A', spinX 0 A' * spinXUp 0 A' ≠ polyRadiusSq ℂ 4 := by
  rw [sum_spinX_mul_spinXUp_contract]
  intro h
  have h' : (C (1 / 2 : ℂ) - 1) * polyRadiusSq ℂ 4 = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]; simpa using h
  rcases mul_eq_zero.mp h' with h1 | h1
  · rw [sub_eq_zero, ← map_one C] at h1
    have := C_injective (Fin 4) ℂ h1
    norm_num at this
  · exact polyRadiusSq_ne_zero (by norm_num) h1

/-- The printed `∇_{AA'}∇^{BA'} = ε_A{}^BΔ` of (7) fails: at `A = B = 0`, on `v₀²`, the left side
is `1` and `Δv₀² = 2`. -/
theorem exists_sum_spinNabla_spinNablaUp_ne_printed :
    ∃ p : MvPolynomial (Fin 4) ℂ,
      ∑ A', spinNabla 0 A' (spinNablaUp 0 A' p) ≠ polyLaplacian ℂ 4 p := by
  refine ⟨X 0 ^ 2, ?_⟩
  rw [sum_spinNabla_spinNablaUp_contract]
  intro h
  have hΔ : polyLaplacian ℂ 4 (X 0 ^ 2 : MvPolynomial (Fin 4) ℂ) = 2 := by
    rw [polyLaplacian_apply, Fin.sum_univ_four]
    simp [Derivation.leibniz_pow, pderiv_X]
    rw [← map_ofNat C 2, pderiv_C]
  rw [hΔ] at h
  have := congrArg (fun q : MvPolynomial (Fin 4) ℂ => q.coeff 0) h
  simp at this

end ClassicalAnalysis
