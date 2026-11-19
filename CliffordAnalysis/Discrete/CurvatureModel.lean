/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Discrete.FundamentalSolution
public import ClassicalAnalysis.Grid.UmbrellaVectors

/-!
# The Witt basis and the curvature model of the forward and backward basis vectors

[BDeSSV09b, §§3, 7]: models of `eⱼ^±` in `ℂ_{2m} = ℂ ⊗ Cl_{0,2m}`, with generators `eⱼ`
(`wittGen 0 j`) and `e_{m+j}` (`wittGen 1 j`). Here:

* `wittVec_anticomm` — `xy + yx = −2⟨x, y⟩` for vectors `x = ∑ₐ xₐeₐ`, through the Fock model;
* `sumVec`, `wittPlus_eq_complexStructure`, `wittMinus_eq_complexStructure` — **the Witt basis is
  `𝔣ⱼ = ½(eⱼ + iJ[eⱼ])`, `𝔣ⱼᶜ = ½(eⱼ − iJ[eⱼ])`** for the complex structure `J` (p. 62);
  `wittPlus_add_wittMinus` — `𝔣ⱼ + 𝔣ⱼᶜ = eⱼ`;
* `curvVec` — **the curvature vectors `Bⱼ = ∑ₗ bⱼ⁽ˡ⁾ εₗ`, `εₗ = i e_{m+l}`** (p. 68):
  `epsilonVec_mul_self` — `εₗ² = 1`; `curvVec_anticomm` — `{Bⱼ, Bₖ} = 2⟨bⱼ, bₖ⟩`, the Clifford dot
  product of two curvature vectors is the Euclidean inner product; `isForwardBackwardBasis_curv`
  — for an umbrella `bⱼ` with `⟨bⱼ, bₖ⟩ = −4g`, `eⱼ^± = ½(eⱼ ± Bⱼ)` is a forward and backward
  basis; `exists_curvModel` — one exists for `−1/4 ≤ g ≤ 1/(4(m − 1))`;
* `gridSymbolDenom_eq_zero_iff` — **in the model the denominator of `Ê(ξ)` vanishes exactly
  where `G(ξ) = 0`** (Remark 1, p. 70).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis CliffordAlgebra TensorProduct Complex Matrix Finset

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## The generators of `ℂ_{2m}` -/

/-- `e_{(s,j)}² = −1`. -/
theorem wittGen_mul_self (s : Fin 2) (j : Fin m) : wittGen s j * wittGen s j = -1 := by
  rw [wittGen, Algebra.TensorProduct.tmul_mul_tmul, one_mul, gen_mul_gen_self, tmul_neg,
    ← Algebra.TensorProduct.one_def]

/-- A vector `∑ₐ xₐ eₐ` of `ℂ_{2m}` with complex coordinates `x`. -/
def wittVec (x : Fin 2 × Fin m → ℂ) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) :=
  ∑ a, x a • wittGen a.1 a.2

/-- The Fock image of a vector: `∑ₐ xₐ eₐ ↦ ∑ₐ xₐ γₐ`. -/
theorem complexFockHom_wittVec (x : Fin 2 × Fin m → ℂ) :
    complexFockHom m (wittVec x) = fockVector x := by
  simp only [wittVec, fockVector, map_sum, map_smul, complexFockHom_wittGen]

/-- **`xy + yx = −2⟨x, y⟩`** for vectors of `ℂ_{2m}` (bilinear, without conjugation), transported
from `fockVector_anticomm` through the Fock isomorphism. -/
theorem wittVec_anticomm (x y : Fin 2 × Fin m → ℂ) :
    wittVec x * wittVec y + wittVec y * wittVec x =
      (-2 * ∑ a, x a * y a) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m)) := by
  apply (complexFockHom_bijective m).1
  rw [map_add, map_mul, map_mul, complexFockHom_wittVec, complexFockHom_wittVec,
    fockVector_anticomm, map_smul, map_one]

theorem wittVec_mul_self (x : Fin 2 × Fin m → ℂ) :
    wittVec x * wittVec x = (-∑ a, x a * x a) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m)) := by
  have h := wittVec_anticomm x x
  rw [← two_smul ℂ] at h
  have := congrArg ((2⁻¹ : ℂ) • ·) h
  simp only [smul_smul] at this
  rw [show (2⁻¹ : ℂ) * 2 = 1 by norm_num, one_smul] at this
  rw [this]; congr 1; ring

theorem wittGen_eq_wittVec (s : Fin 2) (j : Fin m) :
    wittGen s j = wittVec (Pi.single (s, j) 1) := by
  classical
  rw [wittVec, sum_eq_single (s, j) (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-! ## The Witt basis and the complex structure -/

/-- The labelling `inl j ↦ eⱼ`, `inr j ↦ e_{m+j}` of the generators of `ℂ_{2m}`. -/
def sumFinEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)

theorem sumFinEquiv_inl (j : Fin m) : sumFinEquiv m (Sum.inl j) = finProdFinEquiv (0, j) := by
  ext; simp [sumFinEquiv, finProdFinEquiv]

theorem sumFinEquiv_inr (j : Fin m) : sumFinEquiv m (Sum.inr j) = finProdFinEquiv (1, j) := by
  ext; simp [sumFinEquiv, finProdFinEquiv, add_comm]

/-- **The vector of `ℂ_{2m}` with real coordinates `v`** on `e₁, …, e_{2m}`. -/
def sumVec (v : Fin m ⊕ Fin m → ℝ) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) :=
  1 ⊗ₜ ι (euclideanQuadraticForm (2 * m)) fun i => v ((sumFinEquiv m).symm i)

theorem sumVec_neg (v : Fin m ⊕ Fin m → ℝ) : sumVec (-v) = -sumVec v := by
  rw [sumVec, sumVec, ← tmul_neg, ← map_neg]; rfl

theorem sumVec_single_inl (j : Fin m) : sumVec (Pi.single (Sum.inl j) 1) = wittGen 0 j := by
  rw [sumVec, wittGen]
  congr 2
  funext i
  simp only [standardBasisVector, Pi.single_apply, ← sumFinEquiv_inl, Equiv.symm_apply_eq]

theorem sumVec_single_inr (j : Fin m) : sumVec (Pi.single (Sum.inr j) 1) = wittGen 1 j := by
  rw [sumVec, wittGen]
  congr 2
  funext i
  simp only [standardBasisVector, Pi.single_apply, ← sumFinEquiv_inr, Equiv.symm_apply_eq]

/-- **[BDeSSV09b, §3], p. 62**: the Witt basis vector `𝔣ⱼ = ½(eⱼ + iJ[eⱼ]) = ½(eⱼ − ie_{m+j})`. -/
theorem wittPlus_eq_complexStructure (j : Fin m) :
    wittPlus j = (1 / 2 : ℂ) • (sumVec (Pi.single (Sum.inl j) 1) +
      I • sumVec (complexStructure m *ᵥ Pi.single (Sum.inl j) 1)) := by
  rw [complexStructure_mulVec_inl, sumVec_neg, sumVec_single_inl, sumVec_single_inr, wittPlus]
  module

/-- **[BDeSSV09b, §3], p. 62**: `𝔣ⱼᶜ = ½(eⱼ − iJ[eⱼ]) = ½(eⱼ + ie_{m+j})`. -/
theorem wittMinus_eq_complexStructure (j : Fin m) :
    wittMinus j = (1 / 2 : ℂ) • (sumVec (Pi.single (Sum.inl j) 1) -
      I • sumVec (complexStructure m *ᵥ Pi.single (Sum.inl j) 1)) := by
  rw [complexStructure_mulVec_inl, sumVec_neg, sumVec_single_inl, sumVec_single_inr, wittMinus]
  module

/-- **[BDeSSV09b, §3], p. 62**: `𝔣ⱼ + 𝔣ⱼᶜ = eⱼ`. -/
theorem wittPlus_add_wittMinus (j : Fin m) : wittPlus j + wittMinus j = wittGen 0 j := by
  rw [wittPlus, wittMinus]
  module

theorem wittVec_add (x y : Fin 2 × Fin m → ℂ) : wittVec (x + y) = wittVec x + wittVec y := by
  simp [wittVec, add_smul, sum_add_distrib]

theorem wittVec_smul (c : ℂ) (x : Fin 2 × Fin m → ℂ) : wittVec (c • x) = c • wittVec x := by
  simp [wittVec, smul_sum, smul_smul]

theorem wittVec_sum {ι : Type*} (s : Finset ι) (x : ι → Fin 2 × Fin m → ℂ) :
    wittVec (∑ i ∈ s, x i) = ∑ i ∈ s, wittVec (x i) := by
  simp only [wittVec, Finset.sum_apply, sum_smul]
  exact sum_comm

/-! ## The curvature model -/

/-- **`εₗ = i e_{m+l}`** [BDeSSV09b, §7, p. 68]. -/
def epsilonVec (l : Fin m) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) := I • wittGen 1 l

/-- **`εₗ² = +1`** [BDeSSV09b, §7, p. 68]. -/
theorem epsilonVec_mul_self (l : Fin m) : epsilonVec l * epsilonVec l = 1 := by
  rw [epsilonVec, smul_mul_smul_comm, wittGen_mul_self, I_mul_I, smul_neg, neg_one_smul, neg_neg]

/-- **The curvature vectors** `Bⱼ = ∑ₗ bⱼ⁽ˡ⁾ εₗ` [BDeSSV09b, §7, p. 68], for `bⱼ ∈ ℝᵐ`. -/
def curvVec (b : Fin m → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) :=
  ∑ l, ((b j l : ℝ) : ℂ) • epsilonVec l

/-- **The forward vector** `eⱼ⁺ = ½(eⱼ + Bⱼ)` of the curvature model [BDeSSV09b, §7, p. 68]. -/
def curvPlus (b : Fin m → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) :=
  (2⁻¹ : ℂ) • (wittGen 0 j + curvVec b j)

/-- **The backward vector** `eⱼ⁻ = ½(eⱼ − Bⱼ)` of the curvature model [BDeSSV09b, §7, p. 68]. -/
def curvMinus (b : Fin m → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) :=
  (2⁻¹ : ℂ) • (wittGen 0 j - curvVec b j)

/-- **`eⱼ⁺ + eⱼ⁻ = eⱼ`** [BDeSSV09b, §7, p. 68]. -/
theorem curvPlus_add_curvMinus (b : Fin m → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    curvPlus b j + curvMinus b j = wittGen 0 j := by
  rw [curvPlus, curvMinus]; module

/-- `eⱼ⁺ − eⱼ⁻ = Bⱼ`. -/
theorem curvPlus_sub_curvMinus (b : Fin m → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    curvPlus b j - curvMinus b j = curvVec b j := by
  rw [curvPlus, curvMinus]; module

/-- The coordinates of `eⱼ`. -/
def genCoord (j : Fin m) : Fin 2 × Fin m → ℂ := Pi.single (0, j) 1

/-- The coordinates of `Bⱼ`. -/
def curvCoord (b : Fin m → EuclideanSpace ℝ (Fin m)) (j : Fin m) : Fin 2 × Fin m → ℂ :=
  fun a => if a.1 = 1 then I * (b j a.2 : ℂ) else 0

theorem wittGen_zero_eq (j : Fin m) : wittGen 0 j = wittVec (genCoord j) :=
  wittGen_eq_wittVec 0 j

theorem curvVec_eq (b : Fin m → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    curvVec b j = wittVec (curvCoord b j) := by
  rw [curvVec, wittVec, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [curvCoord, epsilonVec, smul_smul, mul_comm]

/-- The bilinear pairing of the coordinates of `αeⱼ + βBⱼ` and `γeₖ + δBₖ`. -/
theorem sum_coord (b : Fin m → EuclideanSpace ℝ (Fin m)) (j k : Fin m) (α β γ δ : ℂ) :
    ∑ a, (α • genCoord j + β • curvCoord b j) a * (γ • genCoord k + δ • curvCoord b k) a =
      α * γ * (if j = k then 1 else 0) - β * δ * (inner ℝ (b j) (b k) : ℂ) := by
  classical
  rw [Fintype.sum_prod_type, Fin.sum_univ_two,
    show inner ℝ (b j) (b k) = ∑ l, b j l * b k l by simp [PiLp.inner_apply, mul_comm]]
  simp only [genCoord, curvCoord, Pi.add_apply, Pi.smul_apply, Pi.single_apply, Prod.mk.injEq,
    smul_eq_mul]
  simp only [true_and, Fin.isValue, zero_ne_one, false_and, ite_false, mul_zero, add_zero,
    one_ne_zero, ite_true, zero_add]
  have e1 : ∑ x : Fin m, (α * if x = j then 1 else 0) * (γ * if x = k then 1 else 0) =
      α * γ * (if j = k then 1 else 0) := by
    rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
    by_cases h : j = k <;> simp [h]
  have e2 : ∑ x : Fin m, β * (I * ((b j) x : ℂ)) * (δ * (I * ((b k) x : ℂ))) =
      -(β * δ * ∑ x : Fin m, ((b j) x : ℂ) * ((b k) x : ℂ)) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    linear_combination (β * δ * (b j x) * (b k x)) * I_mul_I
  rw [e1, e2]
  push_cast
  ring

theorem curvPlus_eq (b : Fin m → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    curvPlus b j = wittVec ((2⁻¹ : ℂ) • genCoord j + (2⁻¹ : ℂ) • curvCoord b j) := by
  rw [curvPlus, wittGen_zero_eq, curvVec_eq, wittVec_add, wittVec_smul, wittVec_smul, smul_add]

theorem curvMinus_eq (b : Fin m → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    curvMinus b j = wittVec ((2⁻¹ : ℂ) • genCoord j + (-2⁻¹ : ℂ) • curvCoord b j) := by
  rw [curvMinus, wittGen_zero_eq, curvVec_eq, wittVec_add, wittVec_smul, wittVec_smul, smul_sub,
    neg_smul, sub_eq_add_neg]

/-- **The Clifford dot product of two curvature vectors is their Euclidean inner product**
[BDeSSV09b, §7, p. 68]: `{Bⱼ, Bₖ} = 2⟨bⱼ, bₖ⟩`. -/
theorem curvVec_anticomm (b : Fin m → EuclideanSpace ℝ (Fin m)) (j k : Fin m) :
    curvVec b j * curvVec b k + curvVec b k * curvVec b j =
      algebraMap ℂ _ (2 * (inner ℝ (b j) (b k) : ℂ)) := by
  rw [curvVec_eq, curvVec_eq, wittVec_anticomm, Algebra.algebraMap_eq_smul_one]
  congr 1
  have := sum_coord b j k 0 1 0 1
  simp only [zero_smul, one_smul, zero_add, zero_mul, one_mul] at this
  rw [this]; ring

/-- **The curvature model** [BDeSSV09b, §7, pp. 68–69]: for unit vectors `bⱼ` with
`⟨bⱼ, bₖ⟩ = −4g` (`j ≠ k`), `eⱼ^± = ½(eⱼ ± Bⱼ)` are forward and backward vectors. -/
theorem isForwardBackwardBasis_curv {b : Fin m → EuclideanSpace ℝ (Fin m)} {g : ℝ}
    (h1 : ∀ j, ‖b j‖ = 1) (h2 : ∀ j k, j ≠ k → inner ℝ (b j) (b k) = -4 * g) :
    IsForwardBackwardBasis (g : ℂ) (curvPlus b) (curvMinus b) := by
  have hn : ∀ j, (inner ℝ (b j) (b j) : ℂ) = 1 := fun j => by
    rw [real_inner_self_eq_norm_sq, h1]; simp
  constructor
  · intro j
    rw [curvPlus_eq, wittVec_mul_self, sum_coord, hn]; simp
  · intro j
    rw [curvMinus_eq, wittVec_mul_self, sum_coord, hn]; simp
  · intro j
    rw [curvPlus_eq, curvMinus_eq, wittVec_anticomm, sum_coord, hn]
    simp only [ite_true]
    rw [show (-2 * (2⁻¹ * 2⁻¹ * 1 - 2⁻¹ * -2⁻¹ * 1) : ℂ) = -1 by ring, neg_one_smul]
  · intro j k hjk
    rw [curvPlus_eq, curvPlus_eq, wittVec_anticomm, sum_coord, h2 j k hjk,
      Algebra.algebraMap_eq_smul_one]
    simp only [hjk, ite_false]
    congr 1; push_cast; ring
  · intro j k hjk
    rw [curvMinus_eq, curvMinus_eq, wittVec_anticomm, sum_coord, h2 j k hjk,
      Algebra.algebraMap_eq_smul_one]
    simp only [hjk, ite_false]
    congr 1; push_cast; ring
  · intro j k hjk
    rw [curvPlus_eq, curvMinus_eq, wittVec_anticomm, sum_coord, h2 j k hjk,
      Algebra.algebraMap_eq_smul_one]
    simp only [hjk, ite_false]
    congr 1; push_cast; ring

/-- **A feasible model** [BDeSSV09b, §7, p. 68]: for `−1/4 ≤ g ≤ 1/(4(m − 1))` the curvature model
gives forward and backward vectors with metric scalar `g`. -/
theorem exists_curvModel (hm : 0 < m) {g : ℝ} (hg1 : -1 / 4 ≤ g)
    (hg2 : 4 * ((m : ℝ) - 1) * g ≤ 1) :
    ∃ b : Fin m → EuclideanSpace ℝ (Fin m), (∀ j, ‖b j‖ = 1) ∧
      (∀ j k, j ≠ k → inner ℝ (b j) (b k) = -4 * g) ∧
        IsForwardBackwardBasis (g : ℂ) (curvPlus b) (curvMinus b) := by
  obtain ⟨b, h1, h2⟩ := exists_umbrella hm hg1 hg2
  exact ⟨b, h1, h2, isForwardBackwardBasis_curv h1 h2⟩

/-! ## The symbol in the curvature model -/

/-- The real coordinates `y` with `G(ξ) = i ∑ yₐ eₐ` in the curvature model. -/
def symbolCoord (b : Fin m → EuclideanSpace ℝ (Fin m)) (ξ : Fin m → ℝ) : Fin 2 × Fin m → ℝ :=
  fun a => if a.1 = 0 then Real.sin (ξ a.2) else ∑ j, (1 - Real.cos (ξ j)) * b j a.2

theorem frequencySymbol_curv (b : Fin m → EuclideanSpace ℝ (Fin m)) (ξ : Fin m → ℝ) :
    frequencySymbol (curvPlus b) (curvMinus b) ξ =
      wittVec fun a => I * (symbolCoord b ξ a : ℂ) := by
  rw [frequencySymbol_eq_curvature]
  simp only [curvPlus_sub_curvMinus, curvPlus_add_curvMinus, wittGen_zero_eq, curvVec_eq,
    ← wittVec_smul, ← wittVec_add, ← wittVec_sum]
  congr 1
  funext a
  rcases a with ⟨s, l⟩
  fin_cases s
  · simp [symbolCoord, genCoord, curvCoord, Pi.single_apply, Finset.sum_apply]
  · simp [symbolCoord, genCoord, curvCoord, Finset.sum_apply, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring

instance : Nontrivial (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m)) :=
  ⟨⟨1, 0, fun h => by
    have := congrArg complexTensorRe h
    rw [Algebra.TensorProduct.one_def, show (1 : ℂ) ⊗ₜ[ℝ] (1 : EuclideanCliffordAlgebra (2 * m)) =
      (1 : ℂ) ⊗ₜ 1 + I ⊗ₜ 0 by simp, complexTensorRe_apply, map_zero] at this
    exact one_ne_zero this⟩⟩

/-- **[BDeSSV09b, Remark 1], p. 70**: in the curvature model the denominator of `Ê(ξ)` vanishes
exactly where `G(ξ) = 0`. -/
theorem gridSymbolDenom_eq_zero_iff {b : Fin m → EuclideanSpace ℝ (Fin m)} {g : ℝ}
    (h1 : ∀ j, ‖b j‖ = 1) (h2 : ∀ j k, j ≠ k → inner ℝ (b j) (b k) = -4 * g) (ξ : Fin m → ℝ) :
    gridSymbolDenom g ξ = 0 ↔ frequencySymbol (curvPlus b) (curvMinus b) ξ = 0 := by
  have hsq := frequencySymbol_mul_self (isForwardBackwardBasis_curv h1 h2) ξ
  constructor
  · intro hD
    rw [hD, mul_zero, Complex.ofReal_zero, map_zero, frequencySymbol_curv,
      wittVec_mul_self] at hsq
    have hy : ∑ a, symbolCoord b ξ a ^ 2 = 0 := by
      have h0 := (smul_eq_zero.1 hsq).resolve_right one_ne_zero
      have : -∑ a, I * (symbolCoord b ξ a : ℂ) * (I * (symbolCoord b ξ a : ℂ)) =
          ((∑ a, symbolCoord b ξ a ^ 2 : ℝ) : ℂ) := by
        push_cast
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun a _ => ?_
        linear_combination (-(symbolCoord b ξ a : ℂ) ^ 2) * I_mul_I
      rw [this] at h0
      exact_mod_cast h0
    have hz : ∀ a, symbolCoord b ξ a = 0 := fun a =>
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 <|
        (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 hy a (mem_univ a)
    rw [frequencySymbol_curv]
    simp [hz, wittVec]
  · intro hG
    rw [hG, zero_mul] at hsq
    have := (algebraMap ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m))).injective
      (hsq.symm.trans (map_zero _).symm)
    have : (4 * gridSymbolDenom g ξ : ℝ) = 0 := by exact_mod_cast this
    linarith

end CliffordAnalysis
