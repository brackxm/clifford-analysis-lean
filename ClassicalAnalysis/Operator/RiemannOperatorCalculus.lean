/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The operator calculus of a perturbed Dirac operator and its Riemann boundary value problems

The Clifford-free skeleton of R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and
F. Sommen, *Boundary value problems associated to a Hermitian Helmholtz equation* [ABBDeSS12b],
§§3–5. The paper works with circulant matrix functions on a Jordan domain `Ω⁺ ⊂ ℝ²ⁿ` and its
exterior `Ω⁻`, with common boundary `Γ`, the perturbed Hermitian Dirac operator
`𝒟^𝒦 = 𝒟 + 𝒦`, its Cauchy integral `C^K_Γ`, Teodorescu transform `T^K_Ω` and Hilbert transform
`H^K_Γ`, on the Hölder space `C^{0,ν}(Γ)`. It quotes the analytic facts of the unperturbed case
(the Plemelj–Sokhotski formulae and the boundedness of `H_Γ`, its Theorems 3–4), the theory of
weakly singular integral operators (Mikhlin–Prößdorf) and the function theory of the perturbed
operator that "proceeds along well-known lines" (its Propositions 1 and 3, here in their operator form on
`C^{0,ν}(Γ)`; for smooth functions they are proved); `RiemannCalculus`
records exactly those facts, with the paper's constant `c = (−1)^{n(n+1)/2}(2i)ⁿ`, and this file
proves the paper's own statements from them:

* the constants `K = −¼(k − ik)`, `K† = −¼(k + ik)` (`helmholtzK`, `helmholtzKDagger`):
  `K† = K̄`, `8KK† = k²`, `K² + K†² = 0`, `K² − K†² ≠ 0` for `k ≠ 0`; the component systems of
  Definitions 3–4 in the Hermitean and in the Euclidean form (`helmholtz_system_iff`,
  `helmholtz_system_single_iff`), for any `ℂ`-module;
* Proposition 2 from Proposition 1 (`cauchy_of_dom`);
* Proposition 5 (`pPlus_eq`, `pMinus_eq`): the Plemelj–Sokhotski formulae of `C^K_Γ` with
  `H^K_Γ = H_Γ + (2/c)W`, `W` the weakly singular part (`hilbert`);
* Theorem 5 (`hilbert_hilbert`, `exists_norm_hilbert_le`): `H^K_Γ` bounded and an involution;
  `P⁺ − P⁻ = c`, `(P⁺)² = cP⁺`, `(P⁻)² = −cP⁻`, `P^±P^∓ = 0`, `P^±` onto the traces of the
  null solutions (`pPlus_sub_pMinus`, `pPlus_pPlus`, …); Corollary 2 (`exists_norm_pMinus_le`);
  Theorem 6 for any normed space (`exists_norm_perturbedHilbert_le`);
* Theorem 7 (`helmholtz_eq_zero_iff`): `(Δ + k²)(T^K G + F) = 0` iff `(𝒟^𝒦)† G = 0`;
* Theorem 8 (`existsUnique_riemann_const`): for a constant invertible `G` the transmission problem
  `[Φ]⁺ = G[Φ]⁻ + F` has the unique solution `Φ = c⁻¹ X C^K_Γ[G⁻¹F]`;
* the reduction (13)–(15) (`riemann_cauchy_iff`, `eq_cauchy_of_riemann`, `sie_iff`) and Theorem 9
  (`existsUnique_riemann`): for `c_Γ ‖G − 1‖ < 1` the problem has a unique solution, by the
  contraction principle;
* the printed normalizations refuted for `c ≠ 1` (`riemann_const_printed`, `jump_printed`,
  `sie_printed`) and the printed Proposition 1 (`borelPompeiu_printed`); a model of the hypotheses
  (`RiemannCalculus.model`).

The elements of `Vp` (`Vm`) are the paper's matrix functions on `Ω⁺` (on `Ω⁻`, vanishing at
infinity), those of `B` the ones on `Γ`; `A` is the commutative ring of the constant circulant
matrices with complex entries, which commute with the operators.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open Function Set

/-! ## The constants `K`, `K†` ([ABBDeSS12b, (3)]) -/

/-- **`K = −¼(k − ik)`**. -/
def helmholtzK (k : ℝ) : ℂ := -(1 / 4 : ℂ) * (k - k * Complex.I)

/-- **`K† = −¼(k + ik)`**. -/
def helmholtzKDagger (k : ℝ) : ℂ := -(1 / 4 : ℂ) * (k + k * Complex.I)

/-- `K†` is the complex conjugate of `K`. -/
theorem helmholtzKDagger_eq_conj (k : ℝ) :
    helmholtzKDagger k = (starRingEnd ℂ) (helmholtzK k) := by
  apply Complex.ext <;> simp [helmholtzK, helmholtzKDagger]

/-- **`8KK† = k²`**, which makes `4[(∂_Z + K)(∂_{Z†} + K†) + (∂_{Z†} − K†)(∂_Z − K)] = Δ + k²`. -/
theorem eight_helmholtzK_mul (k : ℝ) : 8 * (helmholtzK k * helmholtzKDagger k) = (k : ℂ) ^ 2 := by
  simp only [helmholtzK, helmholtzKDagger]
  ring_nf; simp only [Complex.I_sq]; ring

/-- **`K² + K†² = 0`**, which makes the off-diagonal entries of the matrix factorization vanish. -/
theorem helmholtzK_sq_add (k : ℝ) : helmholtzK k ^ 2 + helmholtzKDagger k ^ 2 = 0 := by
  simp only [helmholtzK, helmholtzKDagger]
  ring_nf; simp only [Complex.I_sq]; ring

/-- `K² − K†² = −ik²/4`. -/
private theorem helmholtzK_sq_sub (k : ℝ) :
    helmholtzK k ^ 2 - helmholtzKDagger k ^ 2 = -(Complex.I * (k : ℂ) ^ 2 / 4) := by
  simp only [helmholtzK, helmholtzKDagger]
  ring_nf

/-- `𝒦 = [[K, −K†], [−K†, K]]` is invertible for `k ≠ 0`: `K² − K†² ≠ 0`. -/
theorem helmholtzK_sq_sub_ne_zero {k : ℝ} (hk : k ≠ 0) :
    helmholtzK k ^ 2 - helmholtzKDagger k ^ 2 ≠ 0 := by
  rw [helmholtzK_sq_sub, neg_ne_zero]
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ (by exact_mod_cast hk)))
    (by norm_num)

@[simp] theorem helmholtzK_zero : helmholtzK 0 = 0 := by simp [helmholtzK]

@[simp] theorem helmholtzKDagger_zero : helmholtzKDagger 0 = 0 := by simp [helmholtzKDagger]

/-- **The component systems of Definition 3** ([ABBDeSS12b, §4, p. 10]), in any `ℂ`-module: with
`x_i = ∂_X g_i`, `y_i = ∂_{X|} g_i`, `∂_Z = −¼(∂_X − i∂_{X|})` and `∂_{Z†} = ¼(∂_X + i∂_{X|})`,
`(∂_Z + K)g₁ + (∂_{Z†} − K†)g₂ = 0 = (∂_{Z†} − K†)g₁ + (∂_Z + K)g₂` iff
`(∂_X + k)g₁ − (∂_X + k)g₂ = 0 = (∂_{X|} + k)g₁ + (∂_{X|} + k)g₂`. -/
theorem helmholtz_system_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (k : ℝ)
    (x₁ y₁ g₁ x₂ y₂ g₂ : M) :
    ((-(1 / 4 : ℂ)) • (x₁ - Complex.I • y₁) + helmholtzK k • g₁ +
          ((1 / 4 : ℂ) • (x₂ + Complex.I • y₂) - helmholtzKDagger k • g₂) = 0 ∧
        ((1 / 4 : ℂ) • (x₁ + Complex.I • y₁) - helmholtzKDagger k • g₁) +
          ((-(1 / 4 : ℂ)) • (x₂ - Complex.I • y₂) + helmholtzK k • g₂) = 0) ↔
      ((x₁ + (k : ℂ) • g₁) - (x₂ + (k : ℂ) • g₂) = 0 ∧
        (y₁ + (k : ℂ) • g₁) + (y₂ + (k : ℂ) • g₂) = 0) := by
  simp only [helmholtzK, helmholtzKDagger]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination (norm := skip) (-2 : ℂ) • h1 + (2 : ℂ) • h2
      match_scalars <;> ring_nf
    · linear_combination (norm := skip) (-2 * Complex.I) • h1 + (-2 * Complex.I) • h2
      match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination (norm := skip) (-(1 / 4 : ℂ)) • h1 + (Complex.I / 4) • h2
      match_scalars <;> ring_nf
    · linear_combination (norm := skip) (1 / 4 : ℂ) • h1 + (Complex.I / 4) • h2
      match_scalars <;> ring_nf

/-- **The system of Definition 4** ([ABBDeSS12b, §4, p. 11]):
`(∂_Z + K)g = 0 = (∂_{Z†} − K†)g` iff `(∂_X + k)g = 0 = (∂_{X|} + k)g`. -/
theorem helmholtz_system_single_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (k : ℝ)
    (x y g : M) :
    ((-(1 / 4 : ℂ)) • (x - Complex.I • y) + helmholtzK k • g = 0 ∧
        (1 / 4 : ℂ) • (x + Complex.I • y) - helmholtzKDagger k • g = 0) ↔
      (x + (k : ℂ) • g = 0 ∧ y + (k : ℂ) • g = 0) := by
  have h := helmholtz_system_iff k x y g (0 : M) 0 0
  simp only [smul_zero, sub_zero, add_zero] at h
  rw [h]

/-! ## The calculus -/

/-- **The operator calculus of [ABBDeSS12b, §§4–5]**: the perturbed Dirac operator `𝒟^𝒦 = 𝒟 + 𝒦`
on `Ω⁺` (`Dp`, with `D0p` and `Kp`) and on `Ω⁻` (`Dm`), its conjugate `(𝒟^𝒦)†` and the Helmholtz
operator `Δ + k²` on `Ω⁺` with `4(𝒟^𝒦)†𝒟^𝒦 = Δ + k²` (the factorization (4)–(5), proved for the
matrix operators on distributions in `CliffordAnalysis/Hermitian/HelmholtzRiemann.lean`), the
boundary values `[·]^±` (`bvp`, `bvm`) on the Hölder space `B = C^{0,ν}(Γ)`, the Cauchy integrals
`C^K_Γ` (`Cp`, `Cm`) and `C_Γ` (`C0p`, `C0m`) in `Ω^±`, the Hilbert transform `H_Γ` (`H0`), the
weakly singular boundary operator `W[g] = ∫_Γ (𝓔_K − 𝓔)N g` (`Wb`), the Teodorescu transform
`T^K_Ω` evaluated in `Ω^±` (`Tp`, `Tm`), the class `C¹(Ω̄)` (`dom`), the functions continuous up to
`Γ` with a boundary value in `C^{0,ν}(Γ)` in `Ω⁺` (`domp`) and, under the radiation condition, in
`Ω⁻` (`domm`), and the constant `c`, with the properties the paper quotes or takes from the
unperturbed case: Theorems 3–4 for `C_Γ`, `H_Γ`; the continuity of the weakly singular part across
`Γ`; the operator forms on `C^{0,ν}(Γ)` of Proposition 1 (corrected) and Proposition 3, which hold
for smooth functions (`CliffordAnalysis/Hermitian/HelmholtzPompeiu.lean`), on `C¹(Ω̄)`; the
factorization (4)–(5) for `u` with `𝒟^𝒦 u ∈ C¹(Ω̄)` (the functions `T^K G + F` of Theorem 7);
`C^K_Γ[g]` continuous up to `Γ` from both sides (Proposition 5), and the Cauchy formulae for null
solutions of `𝒟^𝒦` continuous up to `Γ`, in `Ω⁺` and, under the radiation condition, in `Ω⁻`;
the commutation with the constants `A`. Each identity holds on the class on which the paper uses
it, not on all of `Vp`, `Vm`: in a concrete calculus `Vp` must be closed under `𝒟^𝒦`, `T^K_Ω` and
`C^K_Γ`, which no single class of functions continuous up to `Γ` is. -/
structure RiemannCalculus (A B Vp Vm : Type*) [CommRing A] [Algebra ℂ A] [NormedRing B]
    [NormedAlgebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B] [AddCommGroup Vp] [Module ℂ Vp]
    [Module A Vp] [AddCommGroup Vm] [Module ℂ Vm] [Module A Vm] where
  /-- The perturbed Dirac operator `𝒟^𝒦` in `Ω⁺`. -/
  Dp : Vp →ₗ[ℂ] Vp
  /-- The Dirac operator `𝒟_{(Z,Z†)}` in `Ω⁺`. -/
  D0p : Vp →ₗ[ℂ] Vp
  /-- The multiplication by `𝒦` in `Ω⁺`. -/
  Kp : Vp →ₗ[ℂ] Vp
  /-- The perturbed Dirac operator `𝒟^𝒦` in `Ω⁻`. -/
  Dm : Vm →ₗ[ℂ] Vm
  /-- The conjugate `(𝒟^𝒦)† = 𝒟† + 𝒦†` in `Ω⁺`. -/
  Ddp : Vp →ₗ[ℂ] Vp
  /-- The Helmholtz operator `Δ + k²` in `Ω⁺`. -/
  Lp : Vp →ₗ[ℂ] Vp
  /-- The interior boundary value `[·]⁺`. -/
  bvp : Vp →ₗ[ℂ] B
  /-- The exterior boundary value `[·]⁻`. -/
  bvm : Vm →ₗ[ℂ] B
  /-- The Helmholtz Hermitean Cauchy integral `C^K_Γ` in `Ω⁺`. -/
  Cp : B →ₗ[ℂ] Vp
  /-- The Helmholtz Hermitean Cauchy integral `C^K_Γ` in `Ω⁻`. -/
  Cm : B →ₗ[ℂ] Vm
  /-- The Hermitean Cauchy integral `C_Γ` in `Ω⁺`. -/
  C0p : B →ₗ[ℂ] Vp
  /-- The Hermitean Cauchy integral `C_Γ` in `Ω⁻`. -/
  C0m : B →ₗ[ℂ] Vm
  /-- The Hermitean Hilbert transform `H_Γ`. -/
  H0 : B →L[ℂ] B
  /-- The weakly singular boundary operator `g ↦ ∫_Γ (𝓔_K − 𝓔)(Z − U) N g d𝓗^{2n−1}`. -/
  Wb : B →L[ℂ] B
  /-- The Teodorescu transform `T^K_Ω` in `Ω⁺`. -/
  Tp : Vp →ₗ[ℂ] Vp
  /-- The Teodorescu transform `T^K_Ω` in `Ω⁻`. -/
  Tm : Vp →ₗ[ℂ] Vm
  /-- `C¹(Ω̄)`: the class of the Borel–Pompeiu formula and of `T^K_Ω`. -/
  dom : Submodule ℂ Vp
  /-- The functions in `Ω⁺` continuous up to `Γ` with a boundary value in `C^{0,ν}(Γ)`: the class of
  the Cauchy formula in `Ω⁺`. -/
  domp : Submodule ℂ Vp
  /-- The functions in `Ω⁻` continuous up to `Γ` with a boundary value in `C^{0,ν}(Γ)` that satisfy
  the radiation condition: the class of the Cauchy formula in `Ω⁻`. -/
  domm : Submodule ℂ Vm
  /-- The constant `(−1)^{n(n+1)/2}(2i)ⁿ`. -/
  c : ℂ
  c_ne_zero : c ≠ 0
  one_le_norm_c : 1 ≤ ‖c‖
  Dp_eq : Dp = D0p + Kp
  four_Ddp_Dp : ∀ u, Dp u ∈ dom → (4 : ℂ) • Ddp (Dp u) = Lp u
  Kp_mem : ∀ u ∈ dom, Kp u ∈ dom
  Cp_mem : ∀ g, Cp g ∈ domp
  Cm_mem : ∀ g, Cm g ∈ domm
  Wb_compact : IsCompactOperator Wb
  plemelj0_plus : ∀ g, bvp (C0p g) = c • ((1 / 2 : ℂ) • g + (1 / 2 : ℂ) • H0 g)
  plemelj0_minus : ∀ g, bvm (C0m g) = c • (-(1 / 2 : ℂ) • g + (1 / 2 : ℂ) • H0 g)
  weak_plus : ∀ g, bvp (Cp g - C0p g) = Wb g
  weak_minus : ∀ g, bvm (Cm g - C0m g) = Wb g
  Dp_Cp : ∀ g, Dp (Cp g) = 0
  Dm_Cm : ∀ g, Dm (Cm g) = 0
  borelPompeiu_plus : ∀ u ∈ dom, Cp (bvp u) + Tp (Dp u) = c • u
  borelPompeiu_minus : ∀ u ∈ dom, Cm (bvp u) + Tm (Dp u) = 0
  Dp_Tp : ∀ u ∈ dom, Dp (Tp u) = c • u
  Dm_Tm : ∀ u ∈ dom, Dm (Tm u) = 0
  cauchy_plus : ∀ u ∈ domp, Dp u = 0 → Cp (bvp u) = c • u ∧ Cm (bvp u) = 0
  cauchy_minus : ∀ v ∈ domm, Dm v = 0 → Cp (bvm v) = 0 ∧ Cm (bvm v) = -(c • v)
  Dp_smul : ∀ (a : A) u, Dp (a • u) = a • Dp u
  Dm_smul : ∀ (a : A) v, Dm (a • v) = a • Dm v
  bvp_smul : ∀ (a : A) u, bvp (a • u) = a • bvp u
  bvm_smul : ∀ (a : A) v, bvm (a • v) = a • bvm v
  Cp_smul : ∀ (a : A) g, Cp (a • g) = a • Cp g
  Cm_smul : ∀ (a : A) g, Cm (a • g) = a • Cm g

namespace RiemannCalculus

variable {A B Vp Vm : Type*} [CommRing A] [Algebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [AddCommGroup Vp] [Module ℂ Vp] [Module A Vp]
  [AddCommGroup Vm] [Module ℂ Vm] [Module A Vm] (S : RiemannCalculus A B Vp Vm)

/-! ## Propositions 2 and 5 -/

/-- **[ABBDeSS12b, Proposition 2]**: for `G ∈ C¹(Ω̄)` with `𝒟^𝒦 G = 0`, `C^K_Γ[G] = cG` in `Ω⁺` and
`0` in `Ω⁻` (from Proposition 1). -/
theorem cauchy_of_dom {u : Vp} (hu : u ∈ S.dom) (hD : S.Dp u = 0) :
    S.Cp (S.bvp u) = S.c • u ∧ S.Cm (S.bvp u) = 0 := by
  have h1 := S.borelPompeiu_plus u hu
  have h2 := S.borelPompeiu_minus u hu
  rw [hD, map_zero, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- **The perturbed Hermitean Hilbert transform** `H^K_Γ = H_Γ + (2/c)W`, i.e.
`(2/c) ∫_Γ 𝓔_K(Z − U) N g d𝓗^{2n−1}` read as `(2/c)(p.v. ∫_Γ 𝓔 N g + ∫_Γ (𝓔_K − 𝓔) N g)`. -/
def hilbert : B →L[ℂ] B := S.H0 + (2 / S.c) • S.Wb

private theorem hilbert_apply (g : B) : S.hilbert g = S.H0 g + (2 / S.c) • S.Wb g := rfl

/-- `P⁺_K[g] = lim_{Y → U, Y ∈ Ω⁺} C^K_Γ[g](Y)`. -/
def pPlus : B →ₗ[ℂ] B := S.bvp ∘ₗ S.Cp

/-- `P⁻_K[g] = lim_{Y → U, Y ∈ Ω⁻} C^K_Γ[g](Y)`. -/
def pMinus : B →ₗ[ℂ] B := S.bvm ∘ₗ S.Cm

private theorem pPlus_apply (g : B) : S.pPlus g = S.bvp (S.Cp g) := rfl

private theorem pMinus_apply (g : B) : S.pMinus g = S.bvm (S.Cm g) := rfl

private theorem two_div_smul (g : B) : S.c • ((1 / 2 : ℂ) • ((2 / S.c) • g)) = g := by
  rw [smul_smul, smul_smul]
  field_simp [S.c_ne_zero]
  rw [one_smul]

/-- **[ABBDeSS12b, Proposition 5]** (Plemelj–Sokhotski, `Ω⁺`):
`lim_{Y → U, Y ∈ Ω⁺} C^K_Γ[g](Y) = c(½g(U) + ½H^K_Γ[g](U))`. -/
theorem pPlus_eq (g : B) :
    S.pPlus g = S.c • ((1 / 2 : ℂ) • g + (1 / 2 : ℂ) • S.hilbert g) := by
  have h := S.weak_plus g
  rw [map_sub, S.plemelj0_plus, sub_eq_iff_eq_add] at h
  have h2 := S.two_div_smul (S.Wb g)
  rw [pPlus_apply, h, hilbert_apply]
  linear_combination (norm := module) (-1 : ℂ) • h2

/-- **[ABBDeSS12b, Proposition 5]** (Plemelj–Sokhotski, `Ω⁻`):
`lim_{Y → U, Y ∈ Ω⁻} C^K_Γ[g](Y) = c(−½g(U) + ½H^K_Γ[g](U))`. -/
theorem pMinus_eq (g : B) :
    S.pMinus g = S.c • (-(1 / 2 : ℂ) • g + (1 / 2 : ℂ) • S.hilbert g) := by
  have h := S.weak_minus g
  rw [map_sub, S.plemelj0_minus, sub_eq_iff_eq_add] at h
  have h2 := S.two_div_smul (S.Wb g)
  rw [pMinus_apply, h, hilbert_apply]
  linear_combination (norm := module) (-1 : ℂ) • h2

/-- **The jump**: `P⁺_K − P⁻_K = c`. -/
theorem pPlus_sub_pMinus (g : B) : S.pPlus g - S.pMinus g = S.c • g := by
  rw [pPlus_eq, pMinus_eq, ← smul_sub]
  congr 1
  module

/-- `P⁺_K` reproduces `c` times the traces of the null solutions of `𝒟^𝒦` in `Ω⁺` continuous up
to `Γ`. -/
theorem pPlus_bvp {u : Vp} (hmem : u ∈ S.domp) (hu : S.Dp u = 0) :
    S.pPlus (S.bvp u) = S.c • S.bvp u := by
  rw [pPlus_apply, (S.cauchy_plus u hmem hu).1, map_smul]

/-- `P⁻_K` reproduces `−c` times the traces of the null solutions of `𝒟^𝒦` in `Ω⁻` continuous up
to `Γ` under the radiation condition. -/
theorem pMinus_bvm {v : Vm} (hmem : v ∈ S.domm) (hv : S.Dm v = 0) :
    S.pMinus (S.bvm v) = -(S.c • S.bvm v) := by
  rw [pMinus_apply, (S.cauchy_minus v hmem hv).2, map_neg, map_smul]

/-- `P⁺_K` annihilates the traces of the null solutions of `𝒟^𝒦` in `Ω⁻` continuous up to `Γ`
under the radiation condition. -/
theorem pPlus_bvm {v : Vm} (hmem : v ∈ S.domm) (hv : S.Dm v = 0) : S.pPlus (S.bvm v) = 0 := by
  rw [pPlus_apply, (S.cauchy_minus v hmem hv).1, map_zero]

/-- `P⁻_K` annihilates the traces of the null solutions of `𝒟^𝒦` in `Ω⁺` continuous up to `Γ`. -/
theorem pMinus_bvp {u : Vp} (hmem : u ∈ S.domp) (hu : S.Dp u = 0) : S.pMinus (S.bvp u) = 0 := by
  rw [pMinus_apply, (S.cauchy_plus u hmem hu).2, map_zero]

/-- **`(P⁺_K)² = cP⁺_K`**. -/
theorem pPlus_pPlus (g : B) : S.pPlus (S.pPlus g) = S.c • S.pPlus g :=
  S.pPlus_bvp (S.Cp_mem g) (S.Dp_Cp g)

/-- **`(P⁻_K)² = −cP⁻_K`**. -/
theorem pMinus_pMinus (g : B) : S.pMinus (S.pMinus g) = -(S.c • S.pMinus g) :=
  S.pMinus_bvm (S.Cm_mem g) (S.Dm_Cm g)

/-- **`P⁻_K P⁺_K = 0`**. -/
theorem pMinus_pPlus (g : B) : S.pMinus (S.pPlus g) = 0 := S.pMinus_bvp (S.Cp_mem g) (S.Dp_Cp g)

/-- **`P⁺_K P⁻_K = 0`**. -/
theorem pPlus_pMinus (g : B) : S.pPlus (S.pMinus g) = 0 := S.pPlus_bvm (S.Cm_mem g) (S.Dm_Cm g)

/-! ## Theorem 5 and Corollary 2 -/

/-- **[ABBDeSS12b, Theorem 5]**: `H^K_Γ` is an involution, `(H^K_Γ)² = 1`: from `(P⁺_K)² = cP⁺_K`
and Proposition 5. -/
theorem hilbert_hilbert (g : B) : S.hilbert (S.hilbert g) = g := by
  have h := S.pPlus_pPlus g
  simp only [pPlus_eq, map_smul, map_add, smul_add] at h
  have hc : S.c * (1 / 2) ≠ 0 := mul_ne_zero S.c_ne_zero (by norm_num)
  have h2 : (S.c * (1 / 2)) • ((S.c * (1 / 2)) • (S.hilbert (S.hilbert g) - g)) = 0 := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
    linear_combination (norm := module) h
  exact sub_eq_zero.1 ((smul_eq_zero_iff_right hc).1 ((smul_eq_zero_iff_right hc).1 h2))

/-- **[ABBDeSS12b, Theorem 5]**: `H^K_Γ` is bounded on `C^{0,ν}(Γ)`:
`‖H^K_Γ[g]‖ ≤ c_Γ ‖g‖`, since `H_Γ` and `W` are continuous (data of the calculus). -/
theorem exists_norm_hilbert_le : ∃ C : ℝ, ∀ g, ‖S.hilbert g‖ ≤ C * ‖g‖ :=
  ⟨‖S.hilbert‖, S.hilbert.le_opNorm⟩

/-- `P⁻_K = c(−½ + ½H^K_Γ)` as a bounded operator. -/
private def pMinusL : B →L[ℂ] B := S.c • (-(1 / 2 : ℂ) • ContinuousLinearMap.id ℂ B + (1 / 2 : ℂ) • S.hilbert)

private theorem pMinusL_apply (g : B) : S.pMinusL g = S.pMinus g := by
  rw [pMinus_eq]; rfl

/-- **[ABBDeSS12b, Corollary 2]**: `P⁻_K` is bounded on `C^{0,ν}(Γ)`, (10):
`‖P⁻_K[g]‖ ≤ c_Γ ‖g‖`. -/
theorem exists_norm_pMinus_le : ∃ C : ℝ, ∀ g, ‖S.pMinus g‖ ≤ C * ‖g‖ :=
  ⟨‖S.pMinusL‖, fun g => S.pMinusL_apply g ▸ S.pMinusL.le_opNorm g⟩

/-! ## Theorem 7 -/

/-- **[ABBDeSS12b, Theorem 7]**: for `F` with `𝒟^𝒦 F = 0` and `G ∈ C¹(Ω̄)`, `J = T^K_Ω G + F` solves
the Helmholtz equation `(Δ + k²)J = 0` in `Ω` iff `(𝒟^𝒦)† G = 0` (Proposition 3 and the
factorization (4)–(5)). -/
theorem helmholtz_eq_zero_iff {F : Vp} (hF : S.Dp F = 0) (G : Vp) (hG : G ∈ S.dom) :
    S.Lp (S.Tp G + F) = 0 ↔ S.Ddp G = 0 := by
  have hJ : S.Dp (S.Tp G + F) ∈ S.dom := by
    rw [map_add, S.Dp_Tp G hG, hF, add_zero]; exact S.dom.smul_mem _ hG
  rw [← S.four_Ddp_Dp _ hJ, map_add, S.Dp_Tp G hG, hF, add_zero, map_smul, smul_smul]
  exact ⟨fun h => (smul_eq_zero_iff_right (mul_ne_zero (by norm_num) S.c_ne_zero)).1 h,
    fun h => by rw [h, smul_zero]⟩

/-! ## The Riemann boundary value problem (11) -/

/-- **The transmission problem (11)**: `Φ` is a null solution of `𝒟^𝒦` in `Ω⁺` and in `Ω⁻`
(under the radiation condition), continuous up to `Γ` from both sides, with `[Φ]⁺ = G[Φ]⁻ + F`
on `Γ`. -/
def IsRiemannSolution (G F : B) (Φp : Vp) (Φm : Vm) : Prop :=
  Φp ∈ S.domp ∧ Φm ∈ S.domm ∧ S.Dp Φp = 0 ∧ S.Dm Φm = 0 ∧ S.bvp Φp = G * S.bvm Φm + F

/-- **Every solution is a Cauchy integral, (13)**: a null solution of `𝒟^𝒦` in `Ω^±` continuous
up to `Γ` (in `Ω⁻` under the radiation condition) is `C^K_Γ[φ]` with `φ = c⁻¹([Φ]⁺ − [Φ]⁻)`. -/
theorem eq_cauchy {Φp : Vp} {Φm : Vm} (hpm : Φp ∈ S.domp) (hmm : Φm ∈ S.domm)
    (hp : S.Dp Φp = 0) (hm : S.Dm Φm = 0) :
    S.Cp (S.c⁻¹ • (S.bvp Φp - S.bvm Φm)) = Φp ∧
      S.Cm (S.c⁻¹ • (S.bvp Φp - S.bvm Φm)) = Φm := by
  obtain ⟨h1, h2⟩ := S.cauchy_plus Φp hpm hp
  obtain ⟨h3, h4⟩ := S.cauchy_minus Φm hmm hm
  simp only [map_smul, map_sub, h1, h2, h3, h4, sub_zero, zero_sub, neg_neg,
    inv_smul_smul₀ S.c_ne_zero, and_self]

/-- **[ABBDeSS12b, §5, p. 15]**: the jump of `C^K_Γ[φ]` across `Γ` is `cφ`. -/
theorem jump (φ : B) : S.bvp (S.Cp φ) - S.bvm (S.Cm φ) = S.c • φ := S.pPlus_sub_pMinus φ

/-- **[ABBDeSS12b, (13)–(14)]**: `Φ = C^K_Γ[φ]` solves (11) iff `φ` solves the singular integral
equation `P⁺_K[φ] = G P⁻_K[φ] + F`. -/
theorem riemann_cauchy_iff (G F φ : B) :
    S.IsRiemannSolution G F (S.Cp φ) (S.Cm φ) ↔ S.pPlus φ = G * S.pMinus φ + F := by
  simp only [IsRiemannSolution, S.Cp_mem, S.Cm_mem, S.Dp_Cp, S.Dm_Cm, true_and]; rfl

/-- **[ABBDeSS12b, (15)]**: (14) is `cφ = (G − 1)P⁻_K[φ] + F`. -/
theorem sie_iff (G F φ : B) :
    S.pPlus φ = G * S.pMinus φ + F ↔ S.c • φ = (G - 1) * S.pMinus φ + F := by
  rw [← S.pPlus_sub_pMinus, sub_mul, one_mul]
  exact ⟨fun h => by rw [h]; abel,
    fun h => by rw [← sub_add_cancel (S.pPlus φ) (S.pMinus φ), h]; abel⟩

/-- Two solutions with the same data agree: the boundary value of their difference in `Ω⁺` is `G`
times that in `Ω⁻`, and the Cauchy formulae in `Ω^±` make both parts vanish. -/
theorem riemann_unique_const (G : Aˣ) {F : B} {Φp Ψp : Vp} {Φm Ψm : Vm}
    (hΦ : S.IsRiemannSolution (algebraMap A B G) F Φp Φm)
    (hΨ : S.IsRiemannSolution (algebraMap A B G) F Ψp Ψm) : Φp = Ψp ∧ Φm = Ψm := by
  obtain ⟨hΦp', hΦm', hΦp, hΦm, hΦb⟩ := hΦ
  obtain ⟨hΨp', hΨm', hΨp, hΨm, hΨb⟩ := hΨ
  have hθp : S.Dp (Φp - Ψp) = 0 := by rw [map_sub, hΦp, hΨp, sub_self]
  have hθm : S.Dm (Φm - Ψm) = 0 := by rw [map_sub, hΦm, hΨm, sub_self]
  have hbv : S.bvp (Φp - Ψp) = ((G : Aˣ) : A) • S.bvm (Φm - Ψm) := by
    rw [map_sub, hΦb, hΨb, add_sub_add_right_eq_sub, ← mul_sub, ← map_sub, Algebra.smul_def]
  obtain ⟨h1, h2⟩ := S.cauchy_plus _ (sub_mem hΦp' hΨp') hθp
  obtain ⟨h3, h4⟩ := S.cauchy_minus _ (sub_mem hΦm' hΨm') hθm
  rw [hbv, S.Cp_smul, h3, smul_zero] at h1
  rw [hbv, S.Cm_smul, h4] at h2
  refine ⟨sub_eq_zero.1 ((smul_eq_zero_iff_right S.c_ne_zero).1 h1.symm), ?_⟩
  have h5 := congrArg (((G⁻¹ : Aˣ) : A) • ·) h2
  simp only [smul_smul, Units.inv_mul, one_smul, smul_zero, neg_eq_zero] at h5
  exact sub_eq_zero.1 ((smul_eq_zero_iff_right S.c_ne_zero).1 h5)

/-- **[ABBDeSS12b, Theorem 8]**: for a constant invertible `G`, the problem (11) has the unique
solution `Φ = c⁻¹ X C^K_Γ[G⁻¹F]`, `X = G` in `Ω⁺`, `X = 1` in `Ω⁻` (12). -/
theorem riemann_const (G : Aˣ) (F : B) :
    S.IsRiemannSolution (algebraMap A B G) F
      (S.c⁻¹ • ((G : A) • S.Cp (((G⁻¹ : Aˣ) : A) • F)))
      (S.c⁻¹ • S.Cm (((G⁻¹ : Aˣ) : A) • F)) := by
  refine ⟨S.domp.smul_mem _ (by rw [← S.Cp_smul]; exact S.Cp_mem _),
    S.domm.smul_mem _ (S.Cm_mem _), ?_, ?_, ?_⟩
  · rw [map_smul, S.Dp_smul, S.Dp_Cp, smul_zero, smul_zero]
  · rw [map_smul, S.Dm_Cm, smul_zero]
  · have h := S.pPlus_sub_pMinus (((G⁻¹ : Aˣ) : A) • F)
    rw [pPlus_apply, pMinus_apply] at h
    rw [map_smul S.bvp S.c⁻¹, S.bvp_smul, map_smul S.bvm S.c⁻¹, ← Algebra.smul_def,
      smul_comm (G : A) S.c⁻¹, ← sub_eq_iff_eq_add', ← smul_sub, ← smul_sub, h,
      smul_comm (G : A) S.c, inv_smul_smul₀ S.c_ne_zero, smul_smul, Units.mul_inv, one_smul]

/-- **[ABBDeSS12b, Theorem 8]**, existence and uniqueness. -/
theorem existsUnique_riemann_const (G : Aˣ) (F : B) :
    ∃! p : Vp × Vm, S.IsRiemannSolution (algebraMap A B G) F p.1 p.2 :=
  ⟨(S.c⁻¹ • ((G : A) • S.Cp (((G⁻¹ : Aˣ) : A) • F)), S.c⁻¹ • S.Cm (((G⁻¹ : Aˣ) : A) • F)),
    S.riemann_const G F, fun p hp => by
      obtain ⟨h1, h2⟩ := S.riemann_unique_const G hp (S.riemann_const G F)
      exact Prod.ext h1 h2⟩

/-! ## Theorem 9 -/

/-- The operator `χ_K[φ] = c⁻¹((G − 1)P⁻_K[φ] + F)` of the proof of Theorem 9. -/
def chi (G F : B) (φ : B) : B := S.c⁻¹ • ((G - 1) * S.pMinus φ + F)

private theorem chi_fixed_iff (G F φ : B) :
    S.chi G F φ = φ ↔ S.pPlus φ = G * S.pMinus φ + F := by
  rw [sie_iff, chi, inv_smul_eq_iff₀ S.c_ne_zero, eq_comm]

private theorem dist_chi_le (G F : B) {cΓ : ℝ} (hcΓ : ∀ g, ‖S.pMinus g‖ ≤ cΓ * ‖g‖) (φ ψ : B) :
    dist (S.chi G F φ) (S.chi G F ψ) ≤ ‖S.c‖⁻¹ * (cΓ * ‖G - 1‖) * dist φ ψ := by
  rw [dist_eq_norm, dist_eq_norm, chi, chi, ← smul_sub, add_sub_add_right_eq_sub, ← mul_sub,
    ← map_sub, norm_smul, norm_inv, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (norm_nonneg _))
  calc ‖(G - 1) * S.pMinus (φ - ψ)‖ ≤ ‖G - 1‖ * ‖S.pMinus (φ - ψ)‖ := norm_mul_le _ _
    _ ≤ ‖G - 1‖ * (cΓ * ‖φ - ψ‖) := mul_le_mul_of_nonneg_left (hcΓ _) (norm_nonneg _)
    _ = cΓ * (‖G - 1‖ * ‖φ - ψ‖) := by ring

/-- **[ABBDeSS12b, Theorem 9]**: if `c_Γ` bounds `P⁻_K` as in (10) and `c_Γ ‖G − 1‖ < 1` (16), the
Riemann problem (11) has a unique solution: `χ_K` is a contraction of the complete space
`C^{0,ν}(Γ)`, its fixed point solves (14), and every solution is the Cauchy integral (13) of a
solution of (14). -/
theorem existsUnique_riemann [CompleteSpace B] (G F : B) {cΓ : ℝ}
    (hcΓ : ∀ g, ‖S.pMinus g‖ ≤ cΓ * ‖g‖) (h : cΓ * ‖G - 1‖ < 1) :
    ∃! p : Vp × Vm, S.IsRiemannSolution G F p.1 p.2 := by
  set q : ℝ := ‖S.c‖⁻¹ * (cΓ * ‖G - 1‖)
  have hq : q < 1 := by
    rcases le_or_gt (cΓ * ‖G - 1‖) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) h0).trans_lt one_pos
    · calc q ≤ 1 * (cΓ * ‖G - 1‖) :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ S.one_le_norm_c) h0.le
        _ < 1 := by rw [one_mul]; exact h
  have hK : ContractingWith q.toNNReal (S.chi G F) := by
    refine ⟨by rwa [Real.toNNReal_lt_one], LipschitzWith.of_dist_le_mul fun φ ψ => ?_⟩
    exact (S.dist_chi_le G F hcΓ φ ψ).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal q) dist_nonneg)
  set φ₀ := ContractingWith.fixedPoint (S.chi G F) hK
  have hφ₀ : S.chi G F φ₀ = φ₀ := ContractingWith.fixedPoint_isFixedPt hK
  refine ⟨(S.Cp φ₀, S.Cm φ₀), (S.riemann_cauchy_iff G F φ₀).2 ((S.chi_fixed_iff G F φ₀).1 hφ₀),
    fun p hp => ?_⟩
  have ⟨hp1, hp2, hpp, hpm, _⟩ := hp
  obtain ⟨e1, e2⟩ := S.eq_cauchy hp1 hp2 hpp hpm
  set φ := S.c⁻¹ • (S.bvp p.1 - S.bvm p.2)
  have hsol : S.IsRiemannSolution G F (S.Cp φ) (S.Cm φ) := by rw [e1, e2]; exact hp
  have hfix : S.chi G F φ = φ := (S.chi_fixed_iff G F φ).2 ((S.riemann_cauchy_iff G F φ).1 hsol)
  have : φ = φ₀ := ContractingWith.fixedPoint_unique' hK hfix hφ₀
  rw [← this]
  exact Prod.ext e1.symm e2.symm

/-! ## Errata -/

/-- **[ABBDeSS12b, Proposition 1], as printed fails**: `C^K_Γ[G] + T^K_Ω[𝒟_{(Z,Z†)} G] = cG` in `Ω⁺`
(with `𝒟` for `𝒟^𝒦`) holds only for `G = 0` when `𝒦` is injective (`k ≠ 0`): it is
`C^K_Γ[G] + T^K_Ω[𝒟^𝒦 G] = cG` (`borelPompeiu_plus`). -/
theorem borelPompeiu_printed (hK : ∀ u, S.Kp u = 0 → u = 0) {u : Vp} (hu : u ∈ S.dom)
    (h : S.Cp (S.bvp u) + S.Tp (S.D0p u) = S.c • u) : u = 0 := by
  have h1 := S.borelPompeiu_plus u hu
  rw [S.Dp_eq, LinearMap.add_apply, map_add, ← add_assoc, h, add_eq_left] at h1
  have h2 := S.Dp_Tp (S.Kp u) (S.Kp_mem u hu)
  rw [h1, map_zero] at h2
  exact hK u ((smul_eq_zero_iff_right S.c_ne_zero).1 h2.symm)

/-- **[ABBDeSS12b, Theorem 8, (12)], as printed fails**: for `c ≠ 1`, `Φ = X C^K_Γ[G⁻¹F]` solves the
problem (11) only for `F = 0` (its jump condition reads `[Φ]⁺ − G[Φ]⁻ = cF`; the solution is
`c⁻¹ X C^K_Γ[G⁻¹F]`, `riemann_const`). -/
theorem riemann_const_printed (hc : S.c ≠ 1) (G : Aˣ) (F : B)
    (h : S.IsRiemannSolution (algebraMap A B G) F ((G : A) • S.Cp (((G⁻¹ : Aˣ) : A) • F))
      (S.Cm (((G⁻¹ : Aˣ) : A) • F))) : F = 0 := by
  obtain ⟨-, -, -, -, h2⟩ := S.riemann_const G F
  obtain ⟨-, -, -, -, h1⟩ := h
  rw [← Algebra.smul_def] at h1
  rw [map_smul S.bvp S.c⁻¹, map_smul S.bvm S.c⁻¹, ← Algebra.smul_def, smul_comm (G : A) S.c⁻¹,
    h1, smul_add, add_right_inj] at h2
  have : (S.c⁻¹ - 1) • F = 0 := by rw [sub_smul, h2, one_smul, sub_self]
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 fun h => hc (inv_eq_one.1 h))).1 this

/-- **[ABBDeSS12b, §5, p. 15], as printed fails**: for `c ≠ 1`, the printed jump
`φ = [Φ]⁺ − [Φ]⁻` of `Φ = C^K_Γ[φ]` holds only for `φ = 0` (it is `cφ`, `jump`). -/
theorem jump_printed (hc : S.c ≠ 1) {φ : B} (h : φ = S.bvp (S.Cp φ) - S.bvm (S.Cm φ)) : φ = 0 := by
  rw [S.jump] at h
  have : (S.c - 1) • φ = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 hc)).1 this

/-- **[ABBDeSS12b, (15)], as printed fails**: for `c ≠ 1`, a solution `φ` of (14) satisfies the
printed rewriting `φ = (G − 1)P⁻_K[φ] + F` only for `φ = 0` (it is `cφ = …`, `sie_iff`). -/
theorem sie_printed (hc : S.c ≠ 1) {G F φ : B} (h14 : S.pPlus φ = G * S.pMinus φ + F)
    (h15 : φ = (G - 1) * S.pMinus φ + F) : φ = 0 := by
  rw [sie_iff, ← h15] at h14
  have : (S.c - 1) • φ = 0 := by rw [sub_smul, h14, one_smul, sub_self]
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 hc)).1 this

end RiemannCalculus

/-! ## A model of the hypotheses -/

/-- The left shift `u ↦ (u₁, u₂, …)` of a sequence. -/
def seqShiftL : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun u k := u (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The right shift `u ↦ (0, u₀, u₁, …)` of a sequence. -/
def seqShiftR : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun u k := Nat.casesOn k 0 u
  map_add' u v := by funext k; cases k <;> simp
  map_smul' a u := by funext k; cases k <;> simp

/-- `g ↦ (cg, 0, 0, …)`. -/
def seqHead (c : ℂ) : ℂ →ₗ[ℂ] (ℕ → ℂ) := c • LinearMap.single ℂ (fun _ : ℕ => ℂ) 0

theorem seqHead_apply (c g : ℂ) (k : ℕ) : seqHead c g k = if k = 0 then c * g else 0 := by
  rcases k with _ | k <;> simp [seqHead]

/-- **The hypotheses of the calculus are consistent with any constant `‖c‖ ≥ 1`**: `B = A = ℂ`,
`Ω⁺`-functions the sequences with `𝒟^𝒦` the left shift, `[u]⁺ = u₀`, `C^K_Γ[g] = (cg, 0, …)`,
`T^K_Ω = c` times the right shift, `H^K_Γ = 1`, and no `Ω⁻`-functions. -/
def RiemannCalculus.model (c : ℂ) (hc : 1 ≤ ‖c‖) : RiemannCalculus ℂ ℂ (ℕ → ℂ) Unit where
  Dp := seqShiftL
  D0p := seqShiftL
  Kp := 0
  Dm := 0
  Ddp := 0
  Lp := 0
  bvp := LinearMap.proj 0
  bvm := 0
  Cp := seqHead c
  Cm := 0
  C0p := seqHead c
  C0m := 0
  H0 := ContinuousLinearMap.id ℂ ℂ
  Wb := 0
  Tp := c • seqShiftR
  Tm := 0
  dom := ⊤
  domp := ⊤
  domm := ⊤
  c := c
  c_ne_zero := norm_pos_iff.1 (one_pos.trans_le hc)
  one_le_norm_c := hc
  Dp_eq := (add_zero _).symm
  four_Ddp_Dp _ _ := by simp
  Kp_mem _ _ := trivial
  Cp_mem _ := trivial
  Cm_mem _ := trivial
  Wb_compact := isCompactOperator_zero
  plemelj0_plus g := by
    simp only [LinearMap.proj_apply, seqHead_apply, ContinuousLinearMap.id_apply, ite_true,
      smul_eq_mul]
    ring
  plemelj0_minus g := by simp
  weak_plus g := by simp
  weak_minus g := by simp
  Dp_Cp g := by funext k; simp [seqShiftL, seqHead_apply]
  Dm_Cm _ := rfl
  borelPompeiu_plus u _ := by
    funext k
    rcases k with _ | k <;> simp [seqShiftL, seqShiftR, seqHead_apply]
  borelPompeiu_minus _ _ := rfl
  Dp_Tp u _ := by funext k; simp [seqShiftL, seqShiftR]
  Dm_Tm _ _ := rfl
  cauchy_plus u _ hu := by
    refine ⟨funext fun k => ?_, rfl⟩
    rcases k with _ | k
    · simp [seqHead_apply]
    · have := congrFun hu k
      simp only [seqShiftL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      simp [seqHead_apply, this]
  cauchy_minus _ _ _ := ⟨by simp, rfl⟩
  Dp_smul a u := map_smul _ a u
  Dm_smul a v := map_smul _ a v
  bvp_smul a u := map_smul _ a u
  bvm_smul a v := map_smul _ a v
  Cp_smul a g := map_smul _ a g
  Cm_smul a g := map_smul _ a g

/-- **In the model, the printed solution (12) of Theorem 8 fails** for `c ≠ 1` (with `G = 1`,
`F = 1`), while `c⁻¹ X C^K_Γ[G⁻¹F]` solves (11) (`RiemannCalculus.riemann_const`). -/
theorem RiemannCalculus.model_riemann_printed {c : ℂ} (hc : 1 ≤ ‖c‖) (hc1 : c ≠ 1) :
    ¬ (RiemannCalculus.model c hc).IsRiemannSolution (algebraMap ℂ ℂ ((1 : ℂˣ) : ℂ)) 1
        (((1 : ℂˣ) : ℂ) • (RiemannCalculus.model c hc).Cp ((((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) • 1))
        ((RiemannCalculus.model c hc).Cm ((((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) • 1)) :=
  fun h => one_ne_zero (RiemannCalculus.riemann_const_printed _ hc1 1 1 h)


/-- **[ABBDeSS12b, Theorem 6]** (and the boundedness half of Theorem 5): on any normed space
(`L^p(Γ)`, `1 < p < ∞`, with `H_Γ` bounded by Calderón–Zygmund theory and the weakly singular part
bounded), `H^K_Γ = H_Γ + (2/c)W` and `P^±_K = c(±½ + ½H^K_Γ)` are bounded. -/
theorem exists_norm_perturbedHilbert_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (H0 W : X →L[ℂ] X) (c : ℂ) :
    ∃ C : ℝ, ∀ g, ‖(H0 + (2 / c) • W) g‖ ≤ C * ‖g‖ ∧
      ‖c • ((1 / 2 : ℂ) • g + (1 / 2 : ℂ) • (H0 + (2 / c) • W) g)‖ ≤ C * ‖g‖ ∧
      ‖c • (-(1 / 2 : ℂ) • g + (1 / 2 : ℂ) • (H0 + (2 / c) • W) g)‖ ≤ C * ‖g‖ := by
  set H := H0 + (2 / c) • W
  set Pp : X →L[ℂ] X := c • ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ X + (1 / 2 : ℂ) • H)
  set Pm : X →L[ℂ] X := c • (-(1 / 2 : ℂ) • ContinuousLinearMap.id ℂ X + (1 / 2 : ℂ) • H)
  refine ⟨max ‖H‖ (max ‖Pp‖ ‖Pm‖), fun g => ⟨?_, ?_, ?_⟩⟩
  · exact (H.le_opNorm g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (Pp.le_opNorm g).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · exact (Pm.le_opNorm g).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

end ClassicalAnalysis
