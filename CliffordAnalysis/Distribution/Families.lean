/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Clifford-valued distributions are families of real distributions

[BDS82, 2.12–2.13, p. 21, as used in 4.3]. A Clifford-valued distribution, a continuous real-linear
map from real test functions to the coordinate space `ℝ^{2ⁿ}` of `Cl_{0,n}`, is the same as a family
`(T_B)_B` of real distributions, one for each basis monomial `e_B`, as topological vector spaces
(`cliffordDistributionEquiv`, through mathlib's `CompactConvergenceCLM.piEquivL`).

The source's Proposition 2.13 is stated for left `A`-linear functionals on `A`-valued test
functions, `X = ∏_A Y`, `φ = ∑_A e_A φ_A`: such a `T` is `⟨T, φ⟩ = ∑_{A,B} e_A e_B ⟨T_B, φ_A⟩` for a
unique family of real functionals `T_B` on `Y`. Algebraically, with `X = Cl_{0,n} ⊗ Y`: a left
`Cl_{0,n}`-linear `Φ : Cl_{0,n} ⊗ Y → Cl_{0,n}` is the left-linear extension `a ⊗ y ↦ a · l(y)` of a
real-linear `l : Y → Cl_{0,n}` (`eq_cliffordLeftExtension`), and the family `T_B = [l(·)]_B` is
unique (`existsUnique_cliffordLeftExtension_family`). Continuity, the source's boundedness, is the
topological statement of the first paragraph for `Y` the real test functions.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct Distributions

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Clifford-valued distributions as families -/

/-- **A Clifford-valued distribution is a family of real distributions** [BDS82, 2.12–2.13, p. 21]:
`T ↦ (T_B)_B`, `T_B = [T(·)]_B`, a continuous linear equivalence. -/
def cliffordDistributionEquiv (n : ℕ) :
    CliffordDistribution n ≃L[ℝ] (Finset (Fin n) → 𝓓'(euclideanOpens n, ℝ)) :=
  (CompactConvergenceCLM.piEquivL ℝ _ fun _ : Finset (Fin n) => ℝ).symm

theorem cliffordDistributionEquiv_apply (T : CliffordDistribution n) (S : Finset (Fin n))
    (φ : 𝓓(euclideanOpens n, ℝ)) : cliffordDistributionEquiv n T S φ = T φ S :=
  rfl

theorem cliffordDistributionEquiv_symm_apply
    (T : Finset (Fin n) → 𝓓'(euclideanOpens n, ℝ)) (φ : 𝓓(euclideanOpens n, ℝ))
    (S : Finset (Fin n)) : (cliffordDistributionEquiv n).symm T φ S = T S φ :=
  rfl

/-! ## Left `Cl_{0,n}`-linear functionals on `Cl_{0,n} ⊗ Y` -/

section Left

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- The left `Cl_{0,n}`-linear extension `a ⊗ y ↦ a · l(y)` of a real-linear `l : Y → Cl_{0,n}`. -/
def cliffordLeftExtension (l : Y →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n ⊗[ℝ] Y →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n where
  toFun := TensorProduct.lift ((LinearMap.mul ℝ (EuclideanCliffordAlgebra n)).compl₂ l)
  map_add' := map_add _
  map_smul' a t := by
    induction t using TensorProduct.inductionOn with
    | tmul b y =>
        rw [TensorProduct.smul_tmul', TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        simp [mul_assoc]
    | add t t' ht ht' => simp only [smul_add, map_add, ht, ht', RingHom.id_apply]

theorem cliffordLeftExtension_tmul (l : Y →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (a : EuclideanCliffordAlgebra n) (y : Y) : cliffordLeftExtension l (a ⊗ₜ y) = a * l y := by
  simp [cliffordLeftExtension]

/-- **Every left `Cl_{0,n}`-linear `Φ : Cl_{0,n} ⊗ Y → Cl_{0,n}` is a left-linear extension**, of
`y ↦ Φ(1 ⊗ y)`. -/
theorem eq_cliffordLeftExtension
    (Φ : EuclideanCliffordAlgebra n ⊗[ℝ] Y →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n) :
    Φ = cliffordLeftExtension (Φ.restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ _ Y 1) := by
  apply LinearMap.restrictScalars_injective ℝ
  apply TensorProduct.ext'
  intro a y
  simp only [LinearMap.coe_restrictScalars, cliffordLeftExtension_tmul, LinearMap.coe_comp,
    Function.comp_apply, TensorProduct.mk_apply]
  rw [← smul_eq_mul, ← Φ.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **The formula of [BDS82, 2.13, p. 21]**: `Φ_l(∑_A e_A ⊗ φ_A) = ∑_{A,B} [l(φ_A)]_B e_A e_B`. -/
theorem cliffordLeftExtension_sum (l : Y →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (φ : Finset (Fin n) → Y) :
    cliffordLeftExtension l (∑ A, euclideanCliffordBasis n A ⊗ₜ φ A) =
      ∑ A, ∑ B, (euclideanCliffordBasis n).repr (l (φ A)) B •
        (euclideanCliffordBasis n A * euclideanCliffordBasis n B) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [cliffordLeftExtension_tmul]
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr (l (φ A))]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => mul_smul_comm _ _ _

/-- **[BDS82, 2.13, Proposition, p. 21]**: a left `Cl_{0,n}`-linear `Φ : Cl_{0,n} ⊗ Y → Cl_{0,n}` is
`Φ(∑_A e_A ⊗ φ_A) = ∑_{A,B} T_B(φ_A) e_A e_B` for a unique family `(T_B)_B` of real-linear
functionals on `Y`; conversely every family arises (`cliffordLeftExtension`). -/
theorem existsUnique_cliffordLeftExtension_family
    (Φ : EuclideanCliffordAlgebra n ⊗[ℝ] Y →ₗ[EuclideanCliffordAlgebra n]
      EuclideanCliffordAlgebra n) :
    ∃! T : Finset (Fin n) → (Y →ₗ[ℝ] ℝ), ∀ φ : Finset (Fin n) → Y,
      Φ (∑ A, euclideanCliffordBasis n A ⊗ₜ φ A) =
        ∑ A, ∑ B, T B (φ A) • (euclideanCliffordBasis n A * euclideanCliffordBasis n B) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : Y →ₗ[ℝ] EuclideanCliffordAlgebra n,
      l = Φ.restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ _ Y 1 := ⟨_, rfl⟩
  have hΦ : Φ = cliffordLeftExtension l := hl ▸ eq_cliffordLeftExtension Φ
  refine ⟨fun B => (euclideanCliffordBasis n).coord B ∘ₗ l, fun φ => ?_, fun T hT => ?_⟩
  · rw [hΦ, cliffordLeftExtension_sum]
    rfl
  · obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset (Fin n) → (Y →ₗ[ℝ] ℝ),
        T₀ = fun B => (euclideanCliffordBasis n).coord B ∘ₗ l := ⟨_, rfl⟩
    funext B
    apply LinearMap.ext
    intro y
    have key : ∀ T' : Finset (Fin n) → (Y →ₗ[ℝ] ℝ),
        ∑ A, ∑ C, T' C (Pi.single (M := fun _ => Y) ∅ y A) •
          (euclideanCliffordBasis n A * euclideanCliffordBasis n C) =
        ∑ C, T' C y • euclideanCliffordBasis n C := fun T' => by
      rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
      · simp [euclideanCliffordBasis_empty]
      · intro A _ hA
        simp [hA]
      · simp
    have h1 := hT (Pi.single ∅ y)
    have h2 : Φ (∑ A, euclideanCliffordBasis n A ⊗ₜ Pi.single (M := fun _ => Y) ∅ y A) =
        ∑ A, ∑ C, T₀ C (Pi.single (M := fun _ => Y) ∅ y A) •
          (euclideanCliffordBasis n A * euclideanCliffordBasis n C) := by
      rw [hΦ, cliffordLeftExtension_sum, hT₀]
      rfl
    rw [key] at h1 h2
    have h := congrArg (fun x => (euclideanCliffordBasis n).repr x B) (h1.symm.trans h2)
    simp only [Module.Basis.repr_sum_self] at h
    rw [h, hT₀]

end Left

end CliffordAnalysis
