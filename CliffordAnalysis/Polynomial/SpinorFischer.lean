/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Algebra.Complexification
public import CliffordAnalysis.Polynomial.FischerDirectSum
public import CliffordAnalysis.Polynomial.RightModule
public import Mathlib.RingTheory.Flat.Basic
public import ClassicalAnalysis.PotentialTheory.HarmonicPolynomial

/-!
# The Fischer decomposition of complex Clifford and spinor valued polynomials

[Bra10, p. 2, (2)]: with `q(X) = X`, `q(D) = ∂`, the Fischer decomposition of the spinor-valued
polynomials, `P(ℝ^m; S) = ⨁_k ⨁_p X^p M_k(ℝ^m; S)`, and the splitting `H_k = M_k + X M_{k−1}`,
"be it real, complex or spinor valued", reflecting `∂² = −Δ`.  The spinor space `S` is a minimal
left ideal `ℂ_m I` of the complex Clifford algebra `ℂ_m = ℂ ⊗ Cl_{0,m}`, `I` a primitive
idempotent.

* `ComplexCliffordPolynomial n` — **`ℂ_n`-valued polynomials** `ℂ ⊗ (Cl_{0,n} ⊗ ℝ[x])`, with the
  operators `∂`, `Δ`, `X`, `X^s` complexified (`complexPolynomialDirac`, …), and
  `complexPolynomialDirac_sq` — **`∂² = −Δ`**.
* `complexHomogeneousSubmodule`, `complexMonogenicSubmodule`, `complexHarmonicSubmodule` — the
  complexified `P_k`, `M_k`, `H_k`; `mem_complexMonogenicSubmodule` — they are cut out by `∂`
  (resp. `Δ`) on the complex homogeneous polynomials.
* `complexCliffordFischer_internal_directSum` — **(2) for `ℂ_n`-valued polynomials**,
  `P_d(ℂ_n) = ⨁_s X^s M_{d−s}(ℂ_n)`; `complexHarmonic_fischer_directSum` —
  `H_{k+1}(ℂ_n) = M_{k+1}(ℂ_n) ⊕ X M_k(ℂ_n)`.
* `complexRightMul` — right multiplication by `ℂ_n`, an anti-homomorphism
  (`complexRightMul_mul`) commuting with `∂`, `X` and `X^s`.
* `spinorPolynomialSubmodule I` — **the spinor-valued polynomials** `{f : f I = f}`, the
  polynomials with values in `S = ℂ_n I`, for an idempotent `I` (primitivity is not needed here);
  `spinorHomogeneousSubmodule`, `spinorMonogenicSubmodule`, `spinorHarmonicSubmodule` — `P_k(S)`,
  `M_k(S)`, `H_k(S)`; `spinorPositionMonogenicPiece` — `X^s M_{d−s}(S)`
  (`spinorPositionMonogenicPiece_eq_inf`).
* `spinorFischer_internal_directSum` — **[Bra10, (2)]**: `P_d(S) = ⨁_s X^s M_{d−s}(S)`, an
  internal direct sum of complex subspaces; `spinorHarmonic_fischer_directSum` —
  **`H_{k+1}(S) = M_{k+1}(S) ⊕ X M_k(S)`**; `complexPolynomialDirac_mem_spinorPolynomialSubmodule`
  — `∂` keeps spinor values, so `∂² = −Δ` holds on them (`spinorPolynomialDirac_sq`).
* `planeMonogenicPower` — `P_k + eᵢ eⱼ Q_k`, `P_k + i Q_k = (x_i − i x_j)^k`, **a monogenic of
  every degree** (`planeMonogenicPower_mem`, by the Cauchy–Riemann equations
  `planePowerPair_pderiv`) with value `1` at `eᵢ`; `spinorMonogenicSubmodule_ne_bot` —
  **`M_k(S) ≠ 0`** for `n ≥ 2` and `I ≠ 0`; `|x|²` and `X` are injective on Clifford polynomials
  (`polynomialRadiusSqLinearMap_injective`, `polynomialPositionLinearMap_injective`), hence so is
  `X^p` (`eq_zero_of_polynomialPositionPower_eq_zero`).

## The argument

The complexified real decompositions are again decompositions
(`ClassicalAnalysis/Algebra/Complexification.lean`).  Right multiplication by `I` commutes with
`X` and `∂` and keeps every piece, and `f ↦ f I` is the identity on spinor values, so it carries a
decomposition of `f` into one of `f I = f` with spinor-valued pieces.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **`ℂ_n`-valued polynomials** `ℂ ⊗_ℝ (Cl_{0,n} ⊗ ℝ[x₁, …, xₙ])`, the complexification of the
Clifford-valued polynomials; `ℂ ⊗ Cl_{0,n} = ℂ_n`. -/
abbrev ComplexCliffordPolynomial (n : ℕ) := ℂ ⊗[ℝ] CliffordPolynomial n

/-! ### The operators -/

/-- The Dirac operator `∂ = ∑ eᵢ ∂ᵢ` on `ℂ_n`-valued polynomials. -/
def complexPolynomialDirac (n : ℕ) :
    ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n :=
  (polynomialDiracLinearMap (n := n)).baseChange ℂ

/-- The Laplacian `Δ = ∑ ∂ᵢ²` on `ℂ_n`-valued polynomials. -/
def complexPolynomialLaplacian (n : ℕ) :
    ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n :=
  ((polynomialLaplacianLinearMap (n := n)).restrictScalars ℝ).baseChange ℂ

/-- The position operator `X = ∑ eᵢ xᵢ` on `ℂ_n`-valued polynomials. -/
def complexPolynomialPosition (n : ℕ) :
    ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n :=
  (polynomialPositionLinearMap (n := n)).baseChange ℂ

/-- The powers `X^s` on `ℂ_n`-valued polynomials. -/
def complexPolynomialPositionPower (n s : ℕ) :
    ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n :=
  (polynomialPositionPowerLinearMap (n := n) s).baseChange ℂ

/-- **`∂² = −Δ`** on `ℂ_n`-valued polynomials. -/
theorem complexPolynomialDirac_sq (f : ComplexCliffordPolynomial n) :
    complexPolynomialDirac n (complexPolynomialDirac n f) = -complexPolynomialLaplacian n f := by
  refine complexify_ext ?_ ?_ <;>
    simp [complexPolynomialDirac, complexPolynomialLaplacian, polynomialDirac_sq]

/-! ### The complexified pieces -/

/-- The degree-`k` homogeneous `ℂ_n`-valued polynomials. -/
def complexHomogeneousSubmodule (n k : ℕ) : Submodule ℂ (ComplexCliffordPolynomial n) :=
  complexifySubmodule ((homogeneousCliffordSubmodule n k).restrictScalars ℝ)

/-- The degree-`k` homogeneous monogenic `ℂ_n`-valued polynomials `M_k(ℂ_n)`. -/
def complexMonogenicSubmodule (n k : ℕ) : Submodule ℂ (ComplexCliffordPolynomial n) :=
  complexifySubmodule (homogeneousMonogenicSubmodule n k)

/-- The degree-`k` homogeneous harmonic `ℂ_n`-valued polynomials `H_k(ℂ_n)`. -/
def complexHarmonicSubmodule (n k : ℕ) : Submodule ℂ (ComplexCliffordPolynomial n) :=
  complexifySubmodule (homogeneousHarmonicSubmodule n k)

/-- `M_k(ℂ_n)` is the kernel of `∂` on the degree-`k` homogeneous polynomials. -/
theorem mem_complexMonogenicSubmodule {k : ℕ} {f : ComplexCliffordPolynomial n} :
    f ∈ complexMonogenicSubmodule n k ↔
      f ∈ complexHomogeneousSubmodule n k ∧ complexPolynomialDirac n f = 0 := by
  rw [complexMonogenicSubmodule, homogeneousMonogenicSubmodule, complexifySubmodule_inf,
    complexifySubmodule_ker]
  rfl

/-- The `s`-th complex Fischer piece `X^s M_{d−s}(ℂ_n)`. -/
def complexPositionMonogenicPiece (n d : ℕ) (s : Fin (d + 1)) :
    Submodule ℂ (ComplexCliffordPolynomial n) :=
  complexifySubmodule (positionMonogenicPiece n d s)

/-- The complex Fischer piece is `X^s M_{d−s}(ℂ_n)`. -/
theorem complexPositionMonogenicPiece_eq (d : ℕ) (s : Fin (d + 1)) :
    complexPositionMonogenicPiece n d s =
      (complexMonogenicSubmodule n (d - s)).map (complexPolynomialPositionPower n s) :=
  complexifySubmodule_map _ _

/-- **The Fischer decomposition of `ℂ_n`-valued polynomials**, `0 < n`:
`P_d(ℂ_n) = ⨁_s X^s M_{d−s}(ℂ_n)`, the pieces independent with supremum `P_d(ℂ_n)`. -/
theorem complexCliffordFischer_internal_directSum (hn : 0 < n) (d : ℕ) :
    iSupIndep (complexPositionMonogenicPiece n d) ∧
      ⨆ s, complexPositionMonogenicPiece n d s = complexHomogeneousSubmodule n d := by
  obtain ⟨h1, h2⟩ := cliffordFischer_internal_directSum hn d
  exact ⟨h1.complexifySubmodule, by
    rw [complexHomogeneousSubmodule, ← h2, complexifySubmodule_iSup]; rfl⟩

/-- The image `X M_k(ℂ_n)`. -/
def complexMonogenicPositionSubmodule (n k : ℕ) : Submodule ℂ (ComplexCliffordPolynomial n) :=
  (complexMonogenicSubmodule n k).map (complexPolynomialPosition n)

/-- **`H_{k+1}(ℂ_n) = M_{k+1}(ℂ_n) ⊕ X M_k(ℂ_n)`**, `0 < n`. -/
theorem complexHarmonic_fischer_directSum (hn : 0 < n) (k : ℕ) :
    complexHarmonicSubmodule n (k + 1) =
        complexMonogenicSubmodule n (k + 1) ⊔ complexMonogenicPositionSubmodule n k ∧
      Disjoint (complexMonogenicSubmodule n (k + 1)) (complexMonogenicPositionSubmodule n k) := by
  obtain ⟨h1, h2⟩ := homogeneousHarmonic_fischer_directSum (k := k) hn
  have hpos : complexMonogenicPositionSubmodule n k =
      complexifySubmodule (homogeneousMonogenicPositionSubmodule n k) :=
    (complexifySubmodule_map _ _).symm
  rw [hpos, complexHarmonicSubmodule, complexMonogenicSubmodule, h1, complexifySubmodule_sup]
  exact ⟨rfl, h2.complexifySubmodule⟩

/-! ### Right multiplication by `ℂ_n` -/

/-- Right multiplication by `Cl_{0,n}` as a real-linear family of complexified maps. -/
def complexRightMulAux (n : ℕ) :
    EuclideanCliffordAlgebra n →ₗ[ℝ] Module.End ℂ (ComplexCliffordPolynomial n) :=
  LinearMap.baseChangeHom ℝ ℂ (CliffordPolynomial n) (CliffordPolynomial n) ∘ₗ
    LinearMap.rTensorHom (MvPolynomial (Fin n) ℝ) ∘ₗ
      (LinearMap.mul ℝ (EuclideanCliffordAlgebra n)).flip

/-- **Right multiplication by `c ∈ ℂ_n = ℂ ⊗ Cl_{0,n}`** on `ℂ_n`-valued polynomials:
`f (z ⊗ a) = z (f a)`. -/
def complexRightMul (n : ℕ) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra n →ₗ[ℝ] Module.End ℂ (ComplexCliffordPolynomial n) :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun z a => z • complexRightMulAux n a)
    (fun z₁ z₂ a => add_smul _ _ _) (fun r z a => smul_assoc _ _ _)
    (fun z a b => by rw [map_add, smul_add])
    (fun r z a => by rw [map_smul, smul_comm]))

@[simp]
theorem complexRightMul_tmul (z : ℂ) (a : EuclideanCliffordAlgebra n)
    (f : ComplexCliffordPolynomial n) :
    complexRightMul n (z ⊗ₜ[ℝ] a) f = z • (polynomialRightMul a).baseChange ℂ f :=
  rfl

/-- Right multiplication by `1 ⊗ a` is the complexified right multiplication by `a`. -/
theorem complexRightMul_one_tmul (a : EuclideanCliffordAlgebra n)
    (f : ComplexCliffordPolynomial n) :
    complexRightMul n ((1 : ℂ) ⊗ₜ[ℝ] a) f = (polynomialRightMul a).baseChange ℂ f := by
  rw [complexRightMul_tmul, one_smul]

/-- Right multiplication is complex-linear in the multiplier: `f (z c) = z (f c)`. -/
theorem complexRightMul_smul (z : ℂ) (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n)
    (f : ComplexCliffordPolynomial n) :
    complexRightMul n (z • c) f = z • complexRightMul n c f := by
  induction c using TensorProduct.inductionOn with
  | tmul w a => rw [TensorProduct.smul_tmul', complexRightMul_tmul, complexRightMul_tmul,
      smul_eq_mul, mul_smul]
  | add c₁ c₂ h₁ h₂ => simp only [smul_add, map_add, LinearMap.add_apply, h₁, h₂]

/-- Right multiplication by `1` is the identity. -/
@[simp]
theorem complexRightMul_one (f : ComplexCliffordPolynomial n) :
    complexRightMul n 1 f = f := by
  rw [Algebra.TensorProduct.one_def, complexRightMul_one_tmul]
  induction f using TensorProduct.inductionOn with
  | tmul z g => rw [LinearMap.baseChange_tmul, polynomialRightMul_one]
  | add f g hf hg => rw [map_add, hf, hg]

/-- **Right multiplication is an anti-homomorphism**: `f (c c') = (f c) c'`. -/
theorem complexRightMul_mul (c c' : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n)
    (f : ComplexCliffordPolynomial n) :
    complexRightMul n (c * c') f = complexRightMul n c' (complexRightMul n c f) := by
  induction c using TensorProduct.inductionOn with
  | add c₁ c₂ h₁ h₂ => simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂]
  | tmul z a =>
    induction c' using TensorProduct.inductionOn with
    | add c₁ c₂ h₁ h₂ => simp only [mul_add, map_add, LinearMap.add_apply, h₁, h₂]
    | tmul w b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, complexRightMul_tmul, complexRightMul_tmul,
        complexRightMul_tmul, map_smul, smul_smul, mul_comm w z]
      congr 1
      induction f using TensorProduct.inductionOn with
      | tmul u g => simp only [LinearMap.baseChange_tmul, polynomialRightMul_mul]
      | add f g hf hg => simp only [map_add, hf, hg]

/-- Right multiplication commutes with the complexification of a real map that commutes with
every real right multiplication. -/
theorem complexRightMul_baseChange {T : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n}
    (hT : ∀ a f, T (polynomialRightMul a f) = polynomialRightMul a (T f))
    (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) (f : ComplexCliffordPolynomial n) :
    complexRightMul n c (T.baseChange ℂ f) = T.baseChange ℂ (complexRightMul n c f) := by
  induction c using TensorProduct.inductionOn with
  | add c₁ c₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul z a =>
    rw [complexRightMul_tmul, complexRightMul_tmul, map_smul]
    congr 1
    induction f using TensorProduct.inductionOn with
    | tmul u g => simp only [LinearMap.baseChange_tmul, hT]
    | add f g hf hg => simp only [map_add, hf, hg]

/-- Right multiplication keeps the complexification of a real subspace closed under every real
right multiplication. -/
theorem complexRightMul_mem_complexifySubmodule {U : Submodule ℝ (CliffordPolynomial n)}
    (hU : ∀ a, ∀ f ∈ U, polynomialRightMul a f ∈ U) (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n)
    {f : ComplexCliffordPolynomial n} (hf : f ∈ complexifySubmodule U) :
    complexRightMul n c f ∈ complexifySubmodule U := by
  induction c using TensorProduct.inductionOn with
  | add c₁ c₂ h₁ h₂ => rw [map_add, LinearMap.add_apply]; exact add_mem h₁ h₂
  | tmul z a =>
    rw [complexRightMul_tmul]
    refine Submodule.smul_mem _ _ ⟨?_, ?_⟩
    · rw [complexifyRe_baseChange]; exact hU a _ hf.1
    · rw [complexifyIm_baseChange]; exact hU a _ hf.2

theorem polynomialRightMul_mem_homogeneousMonogenicSubmodule {k : ℕ}
    (a : EuclideanCliffordAlgebra n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousMonogenicSubmodule n k) :
    polynomialRightMul a f ∈ homogeneousMonogenicSubmodule n k :=
  (homogeneousMonogenicRightSubmodule n k).smul_mem (MulOpposite.op a) hf

theorem polynomialRightMul_polynomialPositionPowerLinearMap (a : EuclideanCliffordAlgebra n)
    (s : ℕ) (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialPositionPowerLinearMap s f) =
      polynomialPositionPowerLinearMap s (polynomialRightMul a f) := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    change polynomialRightMul a (polynomialPosition (polynomialPositionPowerLinearMap s f)) =
      polynomialPosition (polynomialPositionPowerLinearMap s (polynomialRightMul a f))
    rw [polynomialRightMul_polynomialPosition, ih]

/-- Right multiplication commutes with `∂`. -/
theorem complexRightMul_complexPolynomialDirac (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n)
    (f : ComplexCliffordPolynomial n) :
    complexRightMul n c (complexPolynomialDirac n f) =
      complexPolynomialDirac n (complexRightMul n c f) :=
  complexRightMul_baseChange (fun a f => by
    simp only [polynomialDiracLinearMap_apply, polynomialRightMul_polynomialDirac]) c f

/-- Right multiplication commutes with `X`. -/
theorem complexRightMul_complexPolynomialPosition (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n)
    (f : ComplexCliffordPolynomial n) :
    complexRightMul n c (complexPolynomialPosition n f) =
      complexPolynomialPosition n (complexRightMul n c f) :=
  complexRightMul_baseChange (fun a f => (polynomialRightMul_polynomialPosition a f).symm) c f

/-- Right multiplication commutes with `X^s`. -/
theorem complexRightMul_complexPolynomialPositionPower (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n)
    (s : ℕ) (f : ComplexCliffordPolynomial n) :
    complexRightMul n c (complexPolynomialPositionPower n s f) =
      complexPolynomialPositionPower n s (complexRightMul n c f) :=
  complexRightMul_baseChange
    (fun a f => (polynomialRightMul_polynomialPositionPowerLinearMap a s f).symm) c f

/-- Right multiplication keeps `M_k(ℂ_n)`. -/
theorem complexRightMul_mem_complexMonogenicSubmodule {k : ℕ}
    (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) {f : ComplexCliffordPolynomial n}
    (hf : f ∈ complexMonogenicSubmodule n k) :
    complexRightMul n c f ∈ complexMonogenicSubmodule n k :=
  complexRightMul_mem_complexifySubmodule
    (fun a _ hg => polynomialRightMul_mem_homogeneousMonogenicSubmodule a hg) c hf

/-- Right multiplication keeps `P_k(ℂ_n)`. -/
theorem complexRightMul_mem_complexHomogeneousSubmodule {k : ℕ}
    (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) {f : ComplexCliffordPolynomial n}
    (hf : f ∈ complexHomogeneousSubmodule n k) :
    complexRightMul n c f ∈ complexHomogeneousSubmodule n k :=
  complexRightMul_mem_complexifySubmodule
    (fun a _ hg => polynomialRightMul_mem_homogeneous a hg) c hf

/-- Right multiplication keeps `H_k(ℂ_n)`. -/
theorem complexRightMul_mem_complexHarmonicSubmodule {k : ℕ}
    (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) {f : ComplexCliffordPolynomial n}
    (hf : f ∈ complexHarmonicSubmodule n k) :
    complexRightMul n c f ∈ complexHarmonicSubmodule n k :=
  complexRightMul_mem_complexifySubmodule
    (fun a _ hg => (homogeneousHarmonicRightSubmodule n k).smul_mem (MulOpposite.op a) hg) c hf

/-- Right multiplication keeps each complex Fischer piece. -/
theorem complexRightMul_mem_complexPositionMonogenicPiece {d : ℕ} {s : Fin (d + 1)}
    (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) {f : ComplexCliffordPolynomial n}
    (hf : f ∈ complexPositionMonogenicPiece n d s) :
    complexRightMul n c f ∈ complexPositionMonogenicPiece n d s := by
  refine complexRightMul_mem_complexifySubmodule (fun a g hg => ?_) c hf
  obtain ⟨M, hM, rfl⟩ := mem_positionMonogenicPiece.mp hg
  rw [← polynomialPositionPowerLinearMap_apply, polynomialRightMul_polynomialPositionPowerLinearMap]
  exact mem_positionMonogenicPiece.mpr
    ⟨_, polynomialRightMul_mem_homogeneousMonogenicSubmodule a hM,
      (polynomialPositionPowerLinearMap_apply _ _).symm⟩

/-! ### Spinor-valued polynomials -/

/-- **The spinor-valued polynomials** `P(ℝ^n; S)`, `S = ℂ_n I` the left ideal of an idempotent
`I`: the `ℂ_n`-valued polynomials with `f I = f`, i.e. with values in `ℂ_n I`. -/
def spinorPolynomialSubmodule (I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    Submodule ℂ (ComplexCliffordPolynomial n) :=
  LinearMap.ker (complexRightMul n I - LinearMap.id)

theorem mem_spinorPolynomialSubmodule {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    {f : ComplexCliffordPolynomial n} :
    f ∈ spinorPolynomialSubmodule I ↔ complexRightMul n I f = f := by
  rw [spinorPolynomialSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]

/-- For an idempotent `I`, `f ↦ f I` lands in the spinor values. -/
theorem complexRightMul_mem_spinorPolynomialSubmodule {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (f : ComplexCliffordPolynomial n) :
    complexRightMul n I f ∈ spinorPolynomialSubmodule I := by
  rw [mem_spinorPolynomialSubmodule, ← complexRightMul_mul, hI]

/-- `∂` keeps spinor values. -/
theorem complexPolynomialDirac_mem_spinorPolynomialSubmodule
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} {f : ComplexCliffordPolynomial n}
    (hf : f ∈ spinorPolynomialSubmodule I) :
    complexPolynomialDirac n f ∈ spinorPolynomialSubmodule I := by
  rw [mem_spinorPolynomialSubmodule] at hf ⊢
  rw [complexRightMul_complexPolynomialDirac, hf]

/-- `X` keeps spinor values. -/
theorem complexPolynomialPosition_mem_spinorPolynomialSubmodule
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} {f : ComplexCliffordPolynomial n}
    (hf : f ∈ spinorPolynomialSubmodule I) :
    complexPolynomialPosition n f ∈ spinorPolynomialSubmodule I := by
  rw [mem_spinorPolynomialSubmodule] at hf ⊢
  rw [complexRightMul_complexPolynomialPosition, hf]

/-- The degree-`k` homogeneous spinor-valued polynomials `P_k(S)`. -/
def spinorHomogeneousSubmodule (I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) (k : ℕ) :
    Submodule ℂ (ComplexCliffordPolynomial n) :=
  complexHomogeneousSubmodule n k ⊓ spinorPolynomialSubmodule I

/-- **The spinor-valued spherical monogenics** `M_k(S)`: degree-`k` homogeneous spinor-valued
null solutions of `∂`. -/
def spinorMonogenicSubmodule (I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) (k : ℕ) :
    Submodule ℂ (ComplexCliffordPolynomial n) :=
  complexMonogenicSubmodule n k ⊓ spinorPolynomialSubmodule I

/-- The spinor-valued spherical harmonics `H_k(S)`. -/
def spinorHarmonicSubmodule (I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) (k : ℕ) :
    Submodule ℂ (ComplexCliffordPolynomial n) :=
  complexHarmonicSubmodule n k ⊓ spinorPolynomialSubmodule I

/-- The `s`-th spinor Fischer piece `X^s M_{d−s}(S)`. -/
def spinorPositionMonogenicPiece (I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) (d : ℕ)
    (s : Fin (d + 1)) : Submodule ℂ (ComplexCliffordPolynomial n) :=
  (spinorMonogenicSubmodule I (d - s)).map (complexPolynomialPositionPower n s)

/-- `X^s M_{d−s}(S)` is the spinor-valued part of `X^s M_{d−s}(ℂ_n)`. -/
theorem spinorPositionMonogenicPiece_eq_inf {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (d : ℕ) (s : Fin (d + 1)) :
    spinorPositionMonogenicPiece I d s =
      complexPositionMonogenicPiece n d s ⊓ spinorPolynomialSubmodule I := by
  rw [complexPositionMonogenicPiece_eq]
  apply le_antisymm
  · intro x hx
    obtain ⟨f, hf', rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨hf, hfS⟩ := Submodule.mem_inf.1 hf'
    refine Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem hf, ?_⟩
    rw [mem_spinorPolynomialSubmodule] at hfS ⊢
    rw [complexRightMul_complexPolynomialPositionPower, hfS]
  · intro x hx'
    obtain ⟨hx, hS⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hx
    rw [mem_spinorPolynomialSubmodule, complexRightMul_complexPolynomialPositionPower] at hS
    exact Submodule.mem_map.2 ⟨_, ⟨complexRightMul_mem_complexMonogenicSubmodule I hf,
      complexRightMul_mem_spinorPolynomialSubmodule hI f⟩, hS⟩

/-- If `f I = f` and `f` lies in the supremum of a family kept by `g ↦ g I`, then `f` lies in the
supremum of the spinor-valued parts. -/
theorem mem_iSup_inf_spinorPolynomialSubmodule {ι : Sort*} {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) {U : ι → Submodule ℂ (ComplexCliffordPolynomial n)}
    (hU : ∀ i, ∀ g ∈ U i, complexRightMul n I g ∈ U i) {f : ComplexCliffordPolynomial n}
    (hf : f ∈ ⨆ i, U i) (hfS : f ∈ spinorPolynomialSubmodule I) :
    f ∈ ⨆ i, U i ⊓ spinorPolynomialSubmodule I := by
  rw [mem_spinorPolynomialSubmodule] at hfS
  rw [← hfS]
  refine Submodule.iSup_induction U (motive := fun g =>
    complexRightMul n I g ∈ ⨆ i, U i ⊓ spinorPolynomialSubmodule I) hf
    (fun i g hg => Submodule.mem_iSup_of_mem i
      ⟨hU i g hg, complexRightMul_mem_spinorPolynomialSubmodule hI g⟩)
    (by rw [map_zero]; exact zero_mem _) (fun g h hg hh => by rw [map_add]; exact add_mem hg hh)

/-- **[Bra10, (2)]: the Fischer decomposition of spinor-valued polynomials**, `0 < n`, `I` an
idempotent: `P_d(S) = ⨁_s X^s M_{d−s}(S)`, the pieces independent with supremum `P_d(S)`. -/
theorem spinorFischer_internal_directSum (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (d : ℕ) :
    iSupIndep (spinorPositionMonogenicPiece I d) ∧
      ⨆ s, spinorPositionMonogenicPiece I d s = spinorHomogeneousSubmodule I d := by
  obtain ⟨h1, h2⟩ := complexCliffordFischer_internal_directSum hn d
  have heq : spinorPositionMonogenicPiece I d =
      fun s => complexPositionMonogenicPiece n d s ⊓ spinorPolynomialSubmodule I :=
    funext (spinorPositionMonogenicPiece_eq_inf hI d)
  rw [heq]
  refine ⟨h1.mono fun s => inf_le_left, le_antisymm ?_ fun f hf => ?_⟩
  · rw [spinorHomogeneousSubmodule, ← h2]
    exact iSup_le fun s => inf_le_inf_right _ (le_iSup _ s)
  · exact mem_iSup_inf_spinorPolynomialSubmodule hI
      (fun s g hg => complexRightMul_mem_complexPositionMonogenicPiece I hg) (h2 ▸ hf.1) hf.2

/-- The image `X M_k(S)`. -/
def spinorMonogenicPositionSubmodule (I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) (k : ℕ) :
    Submodule ℂ (ComplexCliffordPolynomial n) :=
  (spinorMonogenicSubmodule I k).map (complexPolynomialPosition n)

/-- **`H_{k+1}(S) = M_{k+1}(S) ⊕ X M_k(S)`** [Bra10, p. 2], `0 < n`, `I` an idempotent. -/
theorem spinorHarmonic_fischer_directSum (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (k : ℕ) :
    spinorHarmonicSubmodule I (k + 1) =
        spinorMonogenicSubmodule I (k + 1) ⊔ spinorMonogenicPositionSubmodule I k ∧
      Disjoint (spinorMonogenicSubmodule I (k + 1)) (spinorMonogenicPositionSubmodule I k) := by
  obtain ⟨h1, h2⟩ := complexHarmonic_fischer_directSum hn k
  have hpos : spinorMonogenicPositionSubmodule I k ≤ complexMonogenicPositionSubmodule n k :=
    Submodule.map_mono inf_le_left
  refine ⟨le_antisymm (fun f hf => ?_) (sup_le ?_ ?_),
    Disjoint.mono inf_le_left hpos h2⟩
  · obtain ⟨hfH, hfS⟩ := Submodule.mem_inf.1 hf
    rw [h1] at hfH
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hfH
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hb
    rw [mem_spinorPolynomialSubmodule] at hfS
    rw [← hfS, map_add, complexRightMul_complexPolynomialPosition]
    exact Submodule.add_mem_sup
      ⟨complexRightMul_mem_complexMonogenicSubmodule I ha,
        complexRightMul_mem_spinorPolynomialSubmodule hI a⟩
      ⟨_, ⟨complexRightMul_mem_complexMonogenicSubmodule I hg,
        complexRightMul_mem_spinorPolynomialSubmodule hI g⟩, rfl⟩
  · exact inf_le_inf_right _ (h1 ▸ le_sup_left)
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨h1 ▸ Submodule.mem_sup_right ⟨g, hg.1, rfl⟩,
      complexPolynomialPosition_mem_spinorPolynomialSubmodule hg.2⟩

/-- **`∂² = −Δ` on spinor-valued polynomials**, with `∂ f` again spinor-valued. -/
theorem spinorPolynomialDirac_sq {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    {f : ComplexCliffordPolynomial n} (hf : f ∈ spinorPolynomialSubmodule I) :
    complexPolynomialDirac n f ∈ spinorPolynomialSubmodule I ∧
      complexPolynomialDirac n (complexPolynomialDirac n f) = -complexPolynomialLaplacian n f :=
  ⟨complexPolynomialDirac_mem_spinorPolynomialSubmodule hf, complexPolynomialDirac_sq f⟩

/-! ### The pieces are nonzero -/

open MvPolynomial in
/-- The real and imaginary parts `(P_k, Q_k)` of `(x_i − i x_j)^k`, by the recursion
`(x_i − i x_j)(P + i Q) = (x_i P + x_j Q) + i (x_i Q − x_j P)`. -/
def planePowerPair (i j : Fin n) : ℕ → MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ
  | 0 => (1, 0)
  | k + 1 => (X i * (planePowerPair i j k).1 + X j * (planePowerPair i j k).2,
      X i * (planePowerPair i j k).2 - X j * (planePowerPair i j k).1)

open MvPolynomial in
/-- **The Cauchy–Riemann equations** for `(P_k, Q_k)`, and independence of the other variables. -/
theorem planePowerPair_pderiv {i j : Fin n} (hij : i ≠ j) (k : ℕ) :
    pderiv i (planePowerPair i j k).1 + pderiv j (planePowerPair i j k).2 = 0 ∧
      pderiv j (planePowerPair i j k).1 - pderiv i (planePowerPair i j k).2 = 0 ∧
      ∀ l, l ≠ i → l ≠ j →
        pderiv l (planePowerPair i j k).1 = 0 ∧ pderiv l (planePowerPair i j k).2 = 0 := by
  induction k with
  | zero => simp [planePowerPair]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [planePowerPair, map_add, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul,
      Pi.single_apply, hij, hij.symm, ↓reduceIte]
    refine ⟨?_, ?_, fun l hli hlj => ?_⟩
    · linear_combination (X i : MvPolynomial (Fin n) ℝ) * h1 - (X j : MvPolynomial (Fin n) ℝ) * h2
    · linear_combination (X i : MvPolynomial (Fin n) ℝ) * h2 + (X j : MvPolynomial (Fin n) ℝ) * h1
    · obtain ⟨h4, h5⟩ := h3 l hli hlj
      simp only [h4, h5, ite_eq_right (Ne.symm hli), ite_eq_right (Ne.symm hlj)]
      constructor <;> ring

open MvPolynomial in
/-- `P_k`, `Q_k` are homogeneous of degree `k`. -/
theorem planePowerPair_isHomogeneous (i j : Fin n) (k : ℕ) :
    (planePowerPair i j k).1.IsHomogeneous k ∧ (planePowerPair i j k).2.IsHomogeneous k := by
  induction k with
  | zero => exact ⟨isHomogeneous_one _ _, isHomogeneous_zero _ _ _⟩
  | succ k ih =>
    have hX : ∀ l : Fin n, (X l : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 :=
      fun l => isHomogeneous_X _ l
    have h1 := ((hX i).mul ih.1).add ((hX j).mul ih.2)
    have h2 := ((hX i).mul ih.2).sub ((hX j).mul ih.1)
    rw [add_comm 1 k] at h1 h2
    exact ⟨h1, h2⟩

open MvPolynomial in
/-- At the point `eᵢ`, `P_k = 1` and `Q_k = 0`. -/
theorem planePowerPair_eval {i j : Fin n} (hij : i ≠ j) (k : ℕ) :
    eval (Pi.single i 1) (planePowerPair i j k).1 = 1 ∧
      eval (Pi.single i 1) (planePowerPair i j k).2 = 0 := by
  induction k with
  | zero => simp [planePowerPair]
  | succ k ih => simp [planePowerPair, ih.1, ih.2, hij.symm]

/-- **A monogenic polynomial of every degree**, `P_k + eᵢ eⱼ Q_k`, the plane power
`(x_i − x_j eᵢ eⱼ)^k`. -/
def planeMonogenicPower (i j : Fin n) (k : ℕ) : CliffordPolynomial n :=
  CliffordPolynomial.tmul 1 (planePowerPair i j k).1 +
    CliffordPolynomial.tmul (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
      (planePowerPair i j k).2

/-- **`P_k + eᵢ eⱼ Q_k ∈ M_k`**, `i ≠ j`. -/
theorem planeMonogenicPower_mem {i j : Fin n} (hij : i ≠ j) (k : ℕ) :
    planeMonogenicPower i j k ∈ homogeneousMonogenicSubmodule n k := by
  classical
  obtain ⟨h1, h2, h3⟩ := planePowerPair_pderiv hij k
  obtain ⟨hP, hQ⟩ := planePowerPair_isHomogeneous i j k
  rw [mem_homogeneousMonogenicSubmodule]
  refine ⟨add_mem (CliffordPolynomial.tmul_mem_homogeneous _ hP)
    (CliffordPolynomial.tmul_mem_homogeneous _ hQ), ?_⟩
  unfold PolynomialMonogenic
  set P := (planePowerPair i j k).1
  set Q := (planePowerPair i j k).2
  have hterm : ∀ l : Fin n, euclideanCliffordGenerator l • polynomialPartialDerivative l
      (planeMonogenicPower i j k) =
        CliffordPolynomial.tmul (euclideanCliffordGenerator l) (MvPolynomial.pderiv l P) +
          CliffordPolynomial.tmul (euclideanCliffordGenerator l *
            (euclideanCliffordGenerator i * euclideanCliffordGenerator j))
            (MvPolynomial.pderiv l Q) := by
    intro l
    rw [planeMonogenicPower, map_add, polynomialPartialDerivative_tmul,
      polynomialPartialDerivative_tmul, smul_add, CliffordPolynomial.tmul, CliffordPolynomial.tmul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one]
  rw [polynomialDirac_eq_sum]
  change ∑ l, euclideanCliffordGenerator l • polynomialPartialDerivative l
    (planeMonogenicPower i j k) = 0
  rw [Fintype.sum_eq_add i j hij fun l ⟨hli, hlj⟩ => by
    rw [hterm, (h3 l hli hlj).1, (h3 l hli hlj).2, CliffordPolynomial.tmul_zero,
      CliffordPolynomial.tmul_zero, add_zero], hterm, hterm]
  have hii : euclideanCliffordGenerator i *
      (euclideanCliffordGenerator i * euclideanCliffordGenerator j) =
        -euclideanCliffordGenerator j := by
    rw [← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul]
  have hji : euclideanCliffordGenerator j *
      (euclideanCliffordGenerator i * euclideanCliffordGenerator j) =
        euclideanCliffordGenerator i := by
    rw [← mul_assoc, show euclideanCliffordGenerator j * euclideanCliffordGenerator i =
      -(euclideanCliffordGenerator i * euclideanCliffordGenerator j) from
        ι_standardBasisVector_mul_comm hij.symm, neg_mul, mul_assoc,
      euclideanCliffordGenerator_sq, mul_neg, mul_one, neg_neg]
  rw [hii, hji, show MvPolynomial.pderiv j Q = -MvPolynomial.pderiv i P from
      eq_neg_of_add_eq_zero_right h1,
    show MvPolynomial.pderiv i Q = MvPolynomial.pderiv j P from (sub_eq_zero.1 h2).symm]
  simp only [CliffordPolynomial.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

/-- Evaluation of a Clifford polynomial at a point `v ∈ ℝⁿ`: the value at `v` of
`cliffordPolynomialRealize` (`Smooth/PolynomialRealization.lean`, a layer above this one), and for
`n = 2` the linear map underlying `planeEvalAt v`. -/
def cliffordPolynomialEval (v : Fin n → ℝ) :
    CliffordPolynomial n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  TensorProduct.lift ((LinearMap.lsmul ℝ (EuclideanCliffordAlgebra n)).flip.compl₂
    (MvPolynomial.aeval v).toLinearMap)

@[simp]
theorem cliffordPolynomialEval_tmul (v : Fin n → ℝ) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    cliffordPolynomialEval v (a ⊗ₜ[ℝ] p) = MvPolynomial.eval v p • a := by
  simp [cliffordPolynomialEval]

/-- Evaluation commutes with right multiplication. -/
theorem cliffordPolynomialEval_polynomialRightMul (v : Fin n → ℝ) (b : EuclideanCliffordAlgebra n)
    (f : CliffordPolynomial n) :
    cliffordPolynomialEval v (polynomialRightMul b f) = cliffordPolynomialEval v f * b := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
    rw [show polynomialRightMul b (a ⊗ₜ[ℝ] p) = (a * b) ⊗ₜ[ℝ] p from rfl,
      cliffordPolynomialEval_tmul, cliffordPolynomialEval_tmul, smul_mul_assoc]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, add_mul]

/-- `P_k + eᵢ eⱼ Q_k` takes the value `1` at `eᵢ`. -/
theorem cliffordPolynomialEval_planeMonogenicPower {i j : Fin n} (hij : i ≠ j) (k : ℕ) :
    cliffordPolynomialEval (Pi.single i 1) (planeMonogenicPower i j k) = 1 := by
  obtain ⟨h1, h2⟩ := planePowerPair_eval hij k
  rw [planeMonogenicPower, map_add, CliffordPolynomial.tmul, CliffordPolynomial.tmul,
    cliffordPolynomialEval_tmul, cliffordPolynomialEval_tmul, h1, h2, one_smul, zero_smul,
    add_zero]

/-- The complexified evaluation intertwines right multiplication by `ℂ_n` with multiplication in
`ℂ_n`. -/
theorem baseChange_cliffordPolynomialEval_complexRightMul (v : Fin n → ℝ)
    (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) (f : ComplexCliffordPolynomial n) :
    (cliffordPolynomialEval v).baseChange ℂ (complexRightMul n c f) =
      (cliffordPolynomialEval v).baseChange ℂ f * c := by
  induction c using TensorProduct.inductionOn with
  | add c₁ c₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, mul_add]
  | tmul z b =>
    rw [complexRightMul_tmul, map_smul]
    have h : (cliffordPolynomialEval v).baseChange ℂ ((polynomialRightMul b).baseChange ℂ f) =
        (cliffordPolynomialEval v).baseChange ℂ f * ((1 : ℂ) ⊗ₜ[ℝ] b) := by
      induction f using TensorProduct.inductionOn with
      | tmul w g => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
          LinearMap.baseChange_tmul, cliffordPolynomialEval_polynomialRightMul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, add_mul]
    rw [h, ← mul_smul_comm, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **`M_k(S) ≠ 0`** for `n ≥ 2` and a nonzero idempotent `I`: `(P_k + e₀ e₁ Q_k) I` is a nonzero
spinor-valued spherical monogenic, its value at `e₀` being `I`. -/
theorem spinorMonogenicSubmodule_ne_bot (hn : 2 ≤ n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (hI0 : I ≠ 0) (k : ℕ) : spinorMonogenicSubmodule I k ≠ ⊥ := by
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  set x := complexRightMul n I ((1 : ℂ) ⊗ₜ[ℝ] planeMonogenicPower i j k)
  have hx : x ∈ spinorMonogenicSubmodule I k :=
    ⟨complexRightMul_mem_complexMonogenicSubmodule I
      (tmul_mem_complexifySubmodule 1 (planeMonogenicPower_mem hij k)),
      complexRightMul_mem_spinorPolynomialSubmodule hI _⟩
  have hval : (cliffordPolynomialEval (Pi.single i 1)).baseChange ℂ x = I := by
    rw [baseChange_cliffordPolynomialEval_complexRightMul, LinearMap.baseChange_tmul,
      cliffordPolynomialEval_planeMonogenicPower hij, ← Algebra.TensorProduct.one_def, one_mul]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hx
  rw [hx, map_zero] at hval
  exact hI0 hval.symm

/-- Multiplication by `|x|²` is injective on Clifford polynomials, `n ≥ 1`. -/
theorem polynomialRadiusSqLinearMap_injective (hn : 0 < n) :
    Function.Injective (polynomialRadiusSqLinearMap (n := n)) := by
  have h : polynomialRadiusSqLinearMap (n := n) =
      (LinearMap.mulLeft ℝ (polyRadiusSq ℝ n)).lTensor (EuclideanCliffordAlgebra n) :=
    TensorProduct.ext' fun a p => polynomialRadiusSq_tmul a p
  rw [h]
  exact Module.Flat.lTensor_preserves_injective_linearMap _
    (mul_right_injective₀ (polyRadiusSq_ne_zero hn))

/-- `X` is injective on Clifford polynomials, `n ≥ 1`: `X² = −|x|²`. -/
theorem polynomialPositionLinearMap_injective (hn : 0 < n) :
    Function.Injective (polynomialPositionLinearMap (n := n)) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => polynomialRadiusSqLinearMap_injective hn ?_
  rw [map_zero, polynomialRadiusSqLinearMap, LinearMap.neg_apply, LinearMap.comp_apply, hf,
    map_zero, neg_zero]

/-- `X^p` is injective on Clifford polynomials, `0 < n`. -/
theorem eq_zero_of_polynomialPositionPower_eq_zero (hn : 0 < n) {p : ℕ} {g : CliffordPolynomial n}
    (h : polynomialPositionPower p g = 0) : g = 0 := by
  induction p with
  | zero => simpa using h
  | succ p ih =>
    refine ih (polynomialPositionLinearMap_injective hn ?_)
    rw [map_zero]
    exact h

/-- `X^p` is injective on `ℂ_n`-valued polynomials, `0 < n`. -/
theorem eq_zero_of_complexPolynomialPositionPower_eq_zero (hn : 0 < n) {p : ℕ}
    {f : ComplexCliffordPolynomial n} (h : complexPolynomialPositionPower n p f = 0) : f = 0 := by
  have hre : complexifyRe (complexPolynomialPositionPower n p f) = 0 := by rw [h, map_zero]
  have him : complexifyIm (complexPolynomialPositionPower n p f) = 0 := by rw [h, map_zero]
  rw [complexPolynomialPositionPower, complexifyRe_baseChange,
    polynomialPositionPowerLinearMap_apply] at hre
  rw [complexPolynomialPositionPower, complexifyIm_baseChange,
    polynomialPositionPowerLinearMap_apply] at him
  exact eq_zero_of_complexifyRe_of_complexifyIm
    (eq_zero_of_polynomialPositionPower_eq_zero hn hre)
    (eq_zero_of_polynomialPositionPower_eq_zero hn him)

/-! ## Evaluation and partial derivatives of Clifford polynomials -/

/-- Evaluation is left `Cl_{0,n}`-linear: `(a f)(v) = a f(v)`. -/
theorem cliffordPolynomialEval_smul (v : Fin n → ℝ) (a : EuclideanCliffordAlgebra n)
    (f : CliffordPolynomial n) :
    cliffordPolynomialEval v (a • f) = a * cliffordPolynomialEval v f := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
    rw [TensorProduct.smul_tmul', cliffordPolynomialEval_tmul, cliffordPolynomialEval_tmul,
      smul_eq_mul, mul_smul_comm]
  | add f g hf hg => rw [smul_add, map_add, map_add, hf, hg, mul_add]

/-- **Homogeneity**: `f(c v) = c^k f(v)` for `f ∈ P_k`. -/
theorem cliffordPolynomialEval_smul_point {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) (c : ℝ) (v : Fin n → ℝ) :
    cliffordPolynomialEval (c • v) f = c ^ k • cliffordPolynomialEval v f := by
  obtain ⟨z, rfl⟩ := hf
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
    rw [homogeneousCliffordInclusion_tmul, CliffordPolynomial.tmul, cliffordPolynomialEval_tmul,
      cliffordPolynomialEval_tmul, ((MvPolynomial.mem_homogeneousSubmodule _ _).1 p.2).eval_smul,
      mul_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, smul_add]

/-- `(xᵢ f)(v) = vᵢ f(v)`. -/
theorem cliffordPolynomialEval_polynomialCoordinateMultiplication (v : Fin n → ℝ) (i : Fin n)
    (f : CliffordPolynomial n) :
    cliffordPolynomialEval v (polynomialCoordinateMultiplication i f) =
      v i • cliffordPolynomialEval v f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
    rw [← CliffordPolynomial.tmul, polynomialCoordinateMultiplication_tmul, CliffordPolynomial.tmul,
      cliffordPolynomialEval_tmul, cliffordPolynomialEval_tmul, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, mul_smul]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, smul_add]

/-- Euler's operator at `e_{i₀}`: `(E f)(e_{i₀}) = (∂_{i₀} f)(e_{i₀})`. -/
theorem cliffordPolynomialEval_single_polynomialEuler (i₀ : Fin n) (f : CliffordPolynomial n) :
    cliffordPolynomialEval (Pi.single i₀ 1) (polynomialEuler f) =
      cliffordPolynomialEval (Pi.single i₀ 1) (polynomialPartialDerivative i₀ f) := by
  rw [polynomialEuler_eq_sum, map_sum, Finset.sum_eq_single i₀]
  · rw [cliffordPolynomialEval_polynomialCoordinateMultiplication, Pi.single_eq_same, one_smul]
  · intro i _ hi
    rw [cliffordPolynomialEval_polynomialCoordinateMultiplication, Pi.single_eq_of_ne hi,
      zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- A degree-`0` homogeneous polynomial is the constant `f(v)`, for any `v`. -/
theorem eq_tmul_one_of_mem_homogeneous_zero {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n 0) (v : Fin n → ℝ) :
    f = CliffordPolynomial.tmul (cliffordPolynomialEval v f) 1 := by
  obtain ⟨z, rfl⟩ := hf
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
    have hp : (p : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (p.1.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 ((MvPolynomial.totalDegree_zero_iff_isHomogeneous
        _).2 ((MvPolynomial.mem_homogeneousSubmodule _ _).1 p.2))
    rw [homogeneousCliffordInclusion_tmul, CliffordPolynomial.tmul, cliffordPolynomialEval_tmul,
      CliffordPolynomial.tmul, hp, MvPolynomial.eval_C, TensorProduct.smul_tmul,
      MvPolynomial.smul_eq_C_mul, mul_one]
  | add x y hx hy =>
    rw [map_add, map_add, CliffordPolynomial.tmul, TensorProduct.add_tmul]
    exact congrArg₂ (· + ·) hx hy

/-- `[∂, ∂ᵢ] = 0`. -/
theorem polynomialDirac_polynomialPartialDerivative (i : Fin n) (f : CliffordPolynomial n) :
    polynomialDirac (polynomialPartialDerivative i f) =
      polynomialPartialDerivative i (polynomialDirac f) := by
  rw [polynomialDirac_eq_sum, polynomialDirac_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, polynomialPartialDerivative_comm_apply i j]

/-- A homogeneous polynomial of degree `k ≥ 1` with vanishing partial derivatives is zero
(Euler's identity). -/
theorem eq_zero_of_polynomialPartialDerivative_eq_zero {k : ℕ} (hk : k ≠ 0)
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousCliffordSubmodule n k)
    (h : ∀ i, polynomialPartialDerivative i f = 0) : f = 0 := by
  have hE := polynomialEuler_eq_nsmul_of_mem_homogeneous hf
  rw [polynomialEuler_eq_sum] at hE
  simp only [h, map_zero, Finset.sum_const_zero] at hE
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hE
  exact (smul_eq_zero.1 hE.symm).resolve_left (Nat.cast_ne_zero.2 hk)

end CliffordAnalysis
