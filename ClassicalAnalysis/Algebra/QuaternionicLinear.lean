/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.UnitaryComplexStructure
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Quaternionic linear real matrices

[BDeSELS14, §3], the matrix half. `ℝ^{4p} ≅ ℂ^{2p} ≅ ℍ^p` through `α_{2p}` (`complexToRealVec`),
`β_p` (`quaternionToComplexVec`) and `γ_p = α_{2p} ∘ β_p` (`quaternionToRealVec`); matrices act on
row vectors, `T_B X = X B` (`Matrix.vecMul`). `φ_{2p}` (`complexToRealBlock`, `a + bi ↦
[[a, b], [−b, a]]`) and `ψ_p` (`quaternionicToComplex`, `z + wj ↦ [[z, w], [−w̄, z̄]]`, an
`ℝ`-algebra map with `ψ_p(A*) = ψ_p(A)*`) make the diagrams commute (`complexToRealVec_vecMul`,
`quaternionToComplexVec_vecMul`, `quaternionToRealVec_vecMul`).

* §3.1: `I_{4p} = φ_{2p}(iE)` (`complexToRealBlock_I_smul_one`), `I² = −1`, `I ∈ SO(4p)`;
  Remark 1, `exp(t I) = cos t + sin t I` (`exp_smul_standardComplexStructure`); Proposition 1
  (`complexLinear_tfae`), Proposition 2 (`complexToRealBlock_image_unitaryGroup`), Proposition 3
  (`complexToRealBlock_image_skewHermitian`).
* §3.2: `J_{4p}` (`quaternionicJ`, left multiplication by `j`), `K_{4p} = I J` (`quaternionicK`,
  left multiplication by `−k = ji`), their relations and the three commutative schemes
  (`quaternionToRealVec_i_smul`, `quaternionToRealVec_j_smul`, `quaternionToRealVec_neg_k_smul`);
  Proposition 4 (`quaternionicLinear_tfae`); Proposition 5, `SO_Q(4p)` (`specialOrthogonalQ`) and
  `Sp(p) ≅ SO_Q(4p)` (`symplecticEquivSpecialOrthogonalQ`), `ψ_p(Sp(p)) = φ_{2p}⁻¹(SO_Q(4p))`
  (`quaternionicToComplex_image_unitaryGroup`) inside `SU(2p)`
  (`quaternionicToComplex_mem_specialUnitaryGroup`); (4), Proposition 6 and the decomposition of
  `sp_{2p}(ℂ)` (`quaternionicToComplex_transpose_mul_omega_add`, `quaternionicToComplex_image_sp`,
  `complexSymplecticLie_decomposition`); `φ_{2p}(ψ_p(sp(p))) = so_Q(4p)`
  (`complexToRealBlock_quaternionicToComplex_image_sp`).

Departures. The paper interleaves the coordinates: `z_{2j−1}, z_{2j}` are the two complex
coordinates of `q_j = z_j + w_j j`, and `(q₀, q₁, q₂, q₃)` of `q_j` are `X_{4j−3}, …, X_{4j}`. Here
`ℂ^{2p}` is `Fin (p + p) → ℂ` with `z_j` at `Fin.castAdd p j` and `w_j` at `Fin.natAdd p j`, and
`ℝ^{4p}` is `Fin 2 × Fin (p + p) → ℝ` with real parts at `(0, k)` and imaginary parts at `(1, k)`,
so `(q₀, q₁, q₂, q₃)` sit at `(0, castAdd j)`, `(1, castAdd j)`, `(0, natAdd j)`, `(1, natAdd j)`;
every matrix of the paper is read in this re-ordered basis (`I_{4p}` is
`standardComplexStructure (p + p)`, the paper's `I_{2p}` of (4) is `quaternionicOmega ℂ p`). `Sp(p)`
is `unitary (Matrix (Fin p) (Fin p) ℍ[ℝ])` (`A A* = A* A = 1`; mathlib's `Matrix.unitaryGroup`
needs a commutative ring), and `sp(p)`, `sp_{2p}(ℂ)` are taken in all matrices, not in `GL`. The
paper's reason for `ψ_p(Sp(p)) ⊆ SU(2p)`, `det A = det ψ_p(A)`, has no meaning over `ℍ`; here
`ψ_p(A)ᵀ Ω ψ_p(A) = Ω` and a symplectic matrix has determinant `1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix Quaternion

namespace ClassicalAnalysis

variable {m p : ℕ}

attribute [-simp] Fin.natAdd_eq_addNat

/-! ### The bijections `α`, `β`, `γ` -/

/-- **`α_m : ℂ^m → ℝ^{2m}`**, `(a₁ + b₁ i, …) ↦ (a₁, b₁, …)` [BDeSELS14, §3.1]: the real part of
`z_k` sits at `(0, k)`, the imaginary part at `(1, k)`. -/
def complexToRealVec (m : ℕ) : (Fin m → ℂ) ≃ₗ[ℝ] (Fin 2 × Fin m → ℝ) where
  toFun z x := if x.1 = 0 then (z x.2).re else (z x.2).im
  map_add' z w := by ext x; split_ifs <;> simp [*]
  map_smul' c z := by ext x; split_ifs <;> simp [*]
  invFun X k := ⟨X (0, k), X (1, k)⟩
  left_inv z := by funext k; simp
  right_inv X := by
    funext ⟨a, k⟩
    fin_cases a <;> simp

@[simp]
theorem complexToRealVec_apply_zero (z : Fin m → ℂ) (k : Fin m) :
    complexToRealVec m z (0, k) = (z k).re := by
  simp [complexToRealVec]

@[simp]
theorem complexToRealVec_apply_one (z : Fin m → ℂ) (k : Fin m) :
    complexToRealVec m z (1, k) = (z k).im := by
  simp [complexToRealVec]

/-- The part `z` of `q = z + w j`, `z = q₀ + q₁ i`. -/
def quaternionZPart : ℍ[ℝ] →ₗ[ℝ] ℂ where
  toFun q := ⟨q.re, q.imI⟩
  map_add' _ _ := by apply Complex.ext <;> simp
  map_smul' _ _ := by apply Complex.ext <;> simp

/-- The part `w` of `q = z + w j`, `w = q₂ + q₃ i`. -/
def quaternionWPart : ℍ[ℝ] →ₗ[ℝ] ℂ where
  toFun q := ⟨q.imJ, q.imK⟩
  map_add' _ _ := by apply Complex.ext <;> simp
  map_smul' _ _ := by apply Complex.ext <;> simp

@[simp] theorem quaternionZPart_re (q : ℍ[ℝ]) : (quaternionZPart q).re = q.re := rfl
@[simp] theorem quaternionZPart_im (q : ℍ[ℝ]) : (quaternionZPart q).im = q.imI := rfl
@[simp] theorem quaternionWPart_re (q : ℍ[ℝ]) : (quaternionWPart q).re = q.imJ := rfl
@[simp] theorem quaternionWPart_im (q : ℍ[ℝ]) : (quaternionWPart q).im = q.imK := rfl

/-- **`β_p : ℍ^p → ℂ^{2p}`**, `(z₁ + w₁ j, …) ↦ (z₁, w₁, …)` [BDeSELS14, §3.1], with `z_j` at
`Fin.castAdd p j` and `w_j` at `Fin.natAdd p j`. -/
def quaternionToComplexVec (p : ℕ) : (Fin p → ℍ[ℝ]) ≃ₗ[ℝ] (Fin (p + p) → ℂ) where
  toFun q := Fin.append (fun j => quaternionZPart (q j)) (fun j => quaternionWPart (q j))
  map_add' q q' := by funext r; induction r using Fin.addCases <;> simp
  map_smul' c q := by funext r; induction r using Fin.addCases <;> simp
  invFun z j := ⟨(z (Fin.castAdd p j)).re, (z (Fin.castAdd p j)).im, (z (Fin.natAdd p j)).re,
    (z (Fin.natAdd p j)).im⟩
  left_inv q := by funext j; ext <;> simp
  right_inv z := by
    funext r; induction r using Fin.addCases <;> apply Complex.ext <;> simp

@[simp]
private theorem quaternionToComplexVec_castAdd (q : Fin p → ℍ[ℝ]) (j : Fin p) :
    quaternionToComplexVec p q (Fin.castAdd p j) = quaternionZPart (q j) := by
  simp [quaternionToComplexVec]

private theorem quaternionToComplexVec_natAdd (q : Fin p → ℍ[ℝ]) (j : Fin p) :
    quaternionToComplexVec p q (Fin.natAdd p j) = quaternionWPart (q j) := by
  simp [quaternionToComplexVec]

attribute [local simp] quaternionToComplexVec_natAdd

/-- **`γ_p = α_{2p} ∘ β_p : ℍ^p → ℝ^{4p}`** [BDeSELS14, §3.1]: `(q₀, q₁, q₂, q₃)` of `q_j` sit at
`(0, castAdd j)`, `(1, castAdd j)`, `(0, natAdd j)`, `(1, natAdd j)`. -/
def quaternionToRealVec (p : ℕ) : (Fin p → ℍ[ℝ]) ≃ₗ[ℝ] (Fin 2 × Fin (p + p) → ℝ) :=
  (quaternionToComplexVec p).trans (complexToRealVec (p + p))

theorem quaternionToRealVec_apply (q : Fin p → ℍ[ℝ]) (j : Fin p) :
    quaternionToRealVec p q (0, Fin.castAdd p j) = (q j).re ∧
      quaternionToRealVec p q (1, Fin.castAdd p j) = (q j).imI ∧
      quaternionToRealVec p q (0, Fin.natAdd p j) = (q j).imJ ∧
      quaternionToRealVec p q (1, Fin.natAdd p j) = (q j).imK := by
  simp [quaternionToRealVec]

/-! ### `ψ_p : M_p(ℍ) → M_{2p}(ℂ)` -/

/-- `q = z + w j ↦ [[z, w], [−w̄, z̄]]`. -/
def quaternionBlock : ℍ[ℝ] →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![quaternionZPart q, quaternionWPart q;
    -starRingEnd ℂ (quaternionWPart q), starRingEnd ℂ (quaternionZPart q)]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_mul' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_add' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.algebraMap_matrix_apply]

/-- `Fin p × Fin 2 ≃ Fin (p + p)`, `(j, 0) ↦ castAdd j`, `(j, 1) ↦ natAdd j`. -/
def blockIndexEquiv (p : ℕ) : Fin p × Fin 2 ≃ Fin (p + p) where
  toFun x := if x.2 = 0 then Fin.castAdd p x.1 else Fin.natAdd p x.1
  invFun r := Fin.addCases (fun j => (j, 0)) (fun j => (j, 1)) r
  left_inv x := by obtain ⟨j, a⟩ := x; fin_cases a <;> simp
  right_inv r := by induction r using Fin.addCases <;> simp

/-- **`ψ_p : M_p(ℍ) → M_{2p}(ℂ)`** [BDeSELS14, §3.1]: substitutes for each entry `z + w j` the block
`[[z, w], [−w̄, z̄]]`, rows and columns `castAdd` carrying the `z`-parts; an `ℝ`-algebra map. -/
def quaternionicToComplex (p : ℕ) :
    Matrix (Fin p) (Fin p) ℍ[ℝ] →ₐ[ℝ] Matrix (Fin (p + p)) (Fin (p + p)) ℂ :=
  ((reindexAlgEquiv ℝ ℂ (blockIndexEquiv p)).toAlgHom.comp
    (compAlgEquiv (Fin p) (Fin 2) ℂ ℝ).toAlgHom).comp quaternionBlock.mapMatrix

private theorem quaternionicToComplex_apply' (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) (r s : Fin (p + p)) :
    quaternionicToComplex p A r s = quaternionBlock (A ((blockIndexEquiv p).symm r).1
      ((blockIndexEquiv p).symm s).1) ((blockIndexEquiv p).symm r).2
      ((blockIndexEquiv p).symm s).2 := by
  simp [quaternionicToComplex]

@[simp]
private theorem quaternionicToComplex_castAdd_castAdd (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) (j k : Fin p) :
    quaternionicToComplex p A (Fin.castAdd p j) (Fin.castAdd p k) = quaternionZPart (A j k) := by
  simp [quaternionicToComplex_apply', blockIndexEquiv, quaternionBlock]

private theorem quaternionicToComplex_castAdd_natAdd (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) (j k : Fin p) :
    quaternionicToComplex p A (Fin.castAdd p j) (Fin.natAdd p k) = quaternionWPart (A j k) := by
  simp [quaternionicToComplex_apply', blockIndexEquiv, quaternionBlock]

attribute [local simp] quaternionicToComplex_castAdd_natAdd

private theorem quaternionicToComplex_natAdd_castAdd (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) (j k : Fin p) :
    quaternionicToComplex p A (Fin.natAdd p j) (Fin.castAdd p k) =
      -starRingEnd ℂ (quaternionWPart (A j k)) := by
  simp [quaternionicToComplex_apply', blockIndexEquiv, quaternionBlock]

attribute [local simp] quaternionicToComplex_natAdd_castAdd

private theorem quaternionicToComplex_natAdd_natAdd (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) (j k : Fin p) :
    quaternionicToComplex p A (Fin.natAdd p j) (Fin.natAdd p k) =
      starRingEnd ℂ (quaternionZPart (A j k)) := by
  simp [quaternionicToComplex_apply', blockIndexEquiv, quaternionBlock]

attribute [local simp] quaternionicToComplex_natAdd_natAdd

/-! ### `φ_{2p}` and the complex structure `I` -/

/-- A matrix is determined by its action `x ↦ x M` on row vectors. -/
private theorem ext_of_vecMul {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] {M N : Matrix n n R}
    (h : ∀ x, x ᵥ* M = x ᵥ* N) : M = N := by
  ext i j
  simpa using congrFun (h (Pi.single i 1)) j

private theorem complexToRealBlock_injective :
    Function.Injective (complexToRealBlock : Matrix (Fin m) (Fin m) ℂ → _) :=
  Function.LeftInverse.injective realBlockToComplex_complexToRealBlock

/-- **`φ_{2p}` is multiplicative** [BDeSELS14, §3.1]. -/
theorem complexToRealBlock_mul (U V : Matrix (Fin m) (Fin m) ℂ) :
    complexToRealBlock (U * V) = complexToRealBlock U * complexToRealBlock V := by
  have hc : complexToRealBlock U * complexToRealBlock V * standardComplexStructure m =
      standardComplexStructure m * (complexToRealBlock U * complexToRealBlock V) := by
    rw [Matrix.mul_assoc, complexToRealBlock_commute, ← Matrix.mul_assoc, complexToRealBlock_commute,
      Matrix.mul_assoc]
  rw [← complexToRealBlock_realBlockToComplex hc, realBlockToComplex_mul (complexToRealBlock_commute V),
    realBlockToComplex_complexToRealBlock, realBlockToComplex_complexToRealBlock]

private theorem complexToRealBlock_one :
    complexToRealBlock (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext ⟨a, j⟩ ⟨b, k⟩
  fin_cases a <;> fin_cases b <;> by_cases h : j = k <;> simp [complexToRealBlock, Matrix.one_apply, h]

private theorem complexToRealBlock_neg (U : Matrix (Fin m) (Fin m) ℂ) :
    complexToRealBlock (-U) = -complexToRealBlock U := by
  ext ⟨a, j⟩ ⟨b, k⟩
  fin_cases a <;> fin_cases b <;> simp [complexToRealBlock]

private theorem complexToRealBlock_conjTranspose (U : Matrix (Fin m) (Fin m) ℂ) :
    complexToRealBlock Uᴴ = (complexToRealBlock U)ᵀ := by
  ext ⟨a, j⟩ ⟨b, k⟩
  fin_cases a <;> fin_cases b <;> simp [complexToRealBlock]

/-- **The diagram of `φ_{2p}`** [BDeSELS14, §3.1, p. 3]: `α(z A) = α(z) φ(A)` for row vectors. -/
theorem complexToRealVec_vecMul (z : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    complexToRealVec m (z ᵥ* A) = complexToRealVec m z ᵥ* complexToRealBlock A := by
  ext ⟨a, k⟩
  fin_cases a <;>
    simp [vecMul, dotProduct, Fintype.sum_prod_type, complexToRealBlock, Complex.re_sum,
      Complex.im_sum] <;>
    simp [Finset.sum_add_distrib, sub_eq_add_neg]

/-- **[BDeSELS14, §3.1, Definition 1]**: the standard complex structure is `I_{4p} = φ_{2p}(i E)`. -/
theorem complexToRealBlock_I_smul_one :
    complexToRealBlock (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) = standardComplexStructure m := by
  ext ⟨a, j⟩ ⟨b, k⟩
  fin_cases a <;> fin_cases b <;> by_cases h : j = k <;>
    simp [complexToRealBlock, standardComplexStructure, h]

/-- **[BDeSELS14, §3.1, Definition 1]**: `I² = −E`. -/
theorem standardComplexStructure_mul_self :
    standardComplexStructure m * standardComplexStructure m = -1 := by
  rw [← complexToRealBlock_I_smul_one, ← complexToRealBlock_mul, smul_mul_smul_comm,
    Complex.I_mul_I, Matrix.one_mul, neg_one_smul, complexToRealBlock_neg, complexToRealBlock_one]

private theorem standardComplexStructure_transpose :
    (standardComplexStructure m)ᵀ = -standardComplexStructure m := by
  rw [← complexToRealBlock_I_smul_one, ← complexToRealBlock_conjTranspose, conjTranspose_smul,
    conjTranspose_one, Complex.star_def, Complex.conj_I, neg_smul, complexToRealBlock_neg]

/-- **[BDeSELS14, §3.1, Definition 1]**: `I_{4p} ∈ SO(4p)`. -/
theorem standardComplexStructure_mem_specialOrthogonalGroup :
    standardComplexStructure m ∈ specialOrthogonalGroup (Fin 2 × Fin m) ℝ :=
  mem_specialOrthogonalGroup_of_complexStructure standardComplexStructure_mul_self
    (by rw [standardComplexStructure_transpose, neg_mul, standardComplexStructure_mul_self, neg_neg])

/-- `exp(t X) = cos t + sin t X` for a real matrix with `X² = −1`. -/
private theorem exp_smul_of_mul_self_eq_neg_one {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X * X = -1) (t : ℝ) :
    NormedSpace.exp (t • X) = Real.cos t • (1 : Matrix n n ℝ) + Real.sin t • X := by
  let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  let f : ℂ →ₐ[ℝ] Matrix n n ℝ := Complex.lift ⟨X, hX⟩
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have hI : f Complex.I = X := by simp [f]
  have hr : ∀ r : ℝ, f r = r • 1 := fun r => by
    rw [show ((r : ℂ)) = algebraMap ℝ ℂ r from rfl, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]
  have h1 : f ((t : ℂ) * Complex.I) = t • X := by
    rw [map_mul, hI, hr, smul_one_mul]
  have h := NormedSpace.map_exp f hf ((t : ℂ) * Complex.I)
  rw [h1] at h
  refine h.symm.trans ?_
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    map_add, map_mul, hI, hr, hr, smul_one_mul]

/-- **[BDeSELS14, §3.1, Remark 1]**: `exp(t I_{4p}) = diag [[cos t, sin t], [−sin t, cos t]]`,
i.e. `cos t E + sin t I_{4p}`. -/
theorem exp_smul_standardComplexStructure (t : ℝ) :
    NormedSpace.exp (t • standardComplexStructure m) =
      Real.cos t • (1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) +
        Real.sin t • standardComplexStructure m :=
  exp_smul_of_mul_self_eq_neg_one standardComplexStructure_mul_self t

/-- **[BDeSELS14, §3.1, Remark 1]**: `exp((π/2) I_{4p}) = I_{4p}`, the meaning of
`log I_{4p} = (π/2) I_{4p}`. -/
theorem exp_pi_div_two_smul_standardComplexStructure :
    NormedSpace.exp ((Real.pi / 2) • standardComplexStructure m) = standardComplexStructure m := by
  rw [exp_smul_standardComplexStructure, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul,
    one_smul, zero_add]

private theorem complexToRealVec_I_smul (z : Fin m → ℂ) :
    complexToRealVec m (Complex.I • z) = complexToRealVec m z ᵥ* standardComplexStructure m := by
  rw [← complexToRealBlock_I_smul_one, ← complexToRealVec_vecMul, vecMul_smul, vecMul_one]

/-- **[BDeSELS14, §3.1, Proposition 1]**: for a real `4p × 4p` matrix `B` the following are
equivalent: (i) `B` is complex linear, `B ∈ φ_{2p}(M_{2p}(ℂ))`; (ii) `α⁻¹ ∘ T_B ∘ α` is `ℂ`-linear;
(iii) `B I_{4p} = I_{4p} B`. -/
theorem complexLinear_tfae (B : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) :
    [B ∈ Set.range complexToRealBlock,
      ∀ (c : ℂ) (z : Fin m → ℂ), (complexToRealVec m).symm (complexToRealVec m (c • z) ᵥ* B) =
        c • (complexToRealVec m).symm (complexToRealVec m z ᵥ* B),
      B * standardComplexStructure m = standardComplexStructure m * B].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨A, rfl⟩ c z
    rw [← complexToRealVec_vecMul, ← complexToRealVec_vecMul, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, smul_vecMul]
  tfae_have 2 → 3 := by
    intro h
    apply ext_of_vecMul
    intro x
    obtain ⟨z, rfl⟩ := (complexToRealVec m).surjective x
    have h' := congrArg (complexToRealVec m) (h Complex.I z)
    rw [LinearEquiv.apply_symm_apply, complexToRealVec_I_smul, complexToRealVec_I_smul,
      LinearEquiv.apply_symm_apply] at h'
    rw [← vecMul_vecMul, ← vecMul_vecMul, h']
  tfae_have 3 → 1 := fun h => ⟨_, complexToRealBlock_realBlockToComplex h⟩
  tfae_finish

/-- **[BDeSELS14, §3.1, Proposition 2]**: the rotations commuting with `I_{4p}` form the subgroup
`SO_I(4p)` (`specialOrthogonalJ`), and `φ_{2p}(U(2p)) = SO_I(4p)`. -/
theorem complexToRealBlock_image_unitaryGroup :
    complexToRealBlock '' (unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) =
      {B | ∃ A ∈ specialOrthogonalJ (standardComplexStructure m), A.1 = B} := by
  ext B
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨⟨_, complexToRealBlock_mem_specialOrthogonalGroup hU⟩, complexToRealBlock_commute U, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, realBlockToComplex_mem_unitaryGroup hA, complexToRealBlock_realBlockToComplex hA⟩

/-- **[BDeSELS14, §3.1, Proposition 3]**, the matrix half: `φ_{2p}(u(2p)) = so_I(4p)`, the
skew-Hermitian matrices going onto the skew-symmetric real matrices commuting with `I_{4p}`. -/
theorem complexToRealBlock_image_skewHermitian :
    complexToRealBlock '' {U : Matrix (Fin m) (Fin m) ℂ | Uᴴ = -U} =
      {B | Bᵀ = -B ∧ B * standardComplexStructure m = standardComplexStructure m * B} := by
  ext B
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨?_, complexToRealBlock_commute U⟩
    rw [← complexToRealBlock_conjTranspose, hU, complexToRealBlock_neg]
  · rintro ⟨hT, hc⟩
    refine ⟨realBlockToComplex B, ?_, complexToRealBlock_realBlockToComplex hc⟩
    apply complexToRealBlock_injective
    rw [complexToRealBlock_conjTranspose, complexToRealBlock_neg,
      complexToRealBlock_realBlockToComplex hc, hT]

/-! ### The quaternionic structure `(I, J, K)` -/

/-- **`Ω`**, the paper's `I_{2p}` of (4) in the block order: `Ω (castAdd j) (natAdd j) = 1`,
`Ω (natAdd j) (castAdd j) = −1`, all other entries `0` [BDeSELS14, §3.2, (4)]. -/
def quaternionicOmega (R : Type*) [Ring R] (p : ℕ) : Matrix (Fin (p + p)) (Fin (p + p)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 1 (-1) 0)

section Omega

variable {R : Type*} [Ring R]

@[simp]
theorem quaternionicOmega_castAdd_castAdd (j k : Fin p) :
    quaternionicOmega R p (Fin.castAdd p j) (Fin.castAdd p k) = 0 := by
  simp [quaternionicOmega]

theorem quaternionicOmega_castAdd_natAdd (j k : Fin p) :
    quaternionicOmega R p (Fin.castAdd p j) (Fin.natAdd p k) = (1 : Matrix (Fin p) (Fin p) R) j k := by
  simp [quaternionicOmega]

theorem quaternionicOmega_natAdd_castAdd (j k : Fin p) :
    quaternionicOmega R p (Fin.natAdd p j) (Fin.castAdd p k) =
      -(1 : Matrix (Fin p) (Fin p) R) j k := by
  simp [quaternionicOmega]

theorem quaternionicOmega_natAdd_natAdd (j k : Fin p) :
    quaternionicOmega R p (Fin.natAdd p j) (Fin.natAdd p k) = 0 := by
  simp [quaternionicOmega]

attribute [local simp] quaternionicOmega_castAdd_natAdd quaternionicOmega_natAdd_castAdd
  quaternionicOmega_natAdd_natAdd

private theorem quaternionicOmega_mul_apply (M : Matrix (Fin (p + p)) (Fin (p + p)) R) (j : Fin p)
    (s : Fin (p + p)) :
    (quaternionicOmega R p * M) (Fin.castAdd p j) s = M (Fin.natAdd p j) s ∧
      (quaternionicOmega R p * M) (Fin.natAdd p j) s = -M (Fin.castAdd p j) s := by
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]

private theorem mul_quaternionicOmega_apply (M : Matrix (Fin (p + p)) (Fin (p + p)) R) (r : Fin (p + p))
    (k : Fin p) :
    (M * quaternionicOmega R p) r (Fin.castAdd p k) = -M r (Fin.natAdd p k) ∧
      (M * quaternionicOmega R p) r (Fin.natAdd p k) = M r (Fin.castAdd p k) := by
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]

private theorem quaternionicOmega_mul_self : quaternionicOmega R p * quaternionicOmega R p = -1 := by
  ext r s
  induction s using Fin.addCases <;>
    simp only [(mul_quaternionicOmega_apply _ _ _).1, (mul_quaternionicOmega_apply _ _ _).2] <;>
    induction r using Fin.addCases <;> simp [Matrix.one_apply, Fin.ext_iff] <;> omega

private theorem quaternionicOmega_transpose : (quaternionicOmega R p)ᵀ = -quaternionicOmega R p := by
  ext r s
  induction r using Fin.addCases <;> induction s using Fin.addCases <;>
    simp [Matrix.one_apply, eq_comm]

end Omega
attribute [local simp] quaternionicOmega_castAdd_natAdd quaternionicOmega_natAdd_castAdd
  quaternionicOmega_natAdd_natAdd

/-- **`J_{4p}`** [BDeSELS14, §3.2, p. 7]: the real matrix of the left multiplication `q ↦ j q` on
`ℍ^p` transported by `γ_p` (row convention), `(q₀, q₁, q₂, q₃) ↦ (−q₂, q₃, q₀, −q₁)`. -/
def quaternionicJ (p : ℕ) : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ :=
  Matrix.of fun x y =>
    if x.1 = y.1 then (if x.1 = 0 then 1 else -1) * quaternionicOmega ℝ p x.2 y.2 else 0

/-- **`K_{4p} = I_{4p} J_{4p}`** [BDeSELS14, §3.2, Remark 2]. -/
def quaternionicK (p : ℕ) : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ :=
  standardComplexStructure (p + p) * quaternionicJ p

private theorem vecMul_standardComplexStructure (x : Fin 2 × Fin m → ℝ) (k : Fin m) :
    (x ᵥ* standardComplexStructure m) (0, k) = -x (1, k) ∧
      (x ᵥ* standardComplexStructure m) (1, k) = x (0, k) := by
  constructor <;> simp [vecMul, dotProduct, standardComplexStructure, Fintype.sum_prod_type]

private theorem vecMul_quaternionicJ (x : Fin 2 × Fin (p + p) → ℝ) (j : Fin p) :
    (x ᵥ* quaternionicJ p) (0, Fin.castAdd p j) = -x (0, Fin.natAdd p j) ∧
      (x ᵥ* quaternionicJ p) (1, Fin.castAdd p j) = x (1, Fin.natAdd p j) ∧
      (x ᵥ* quaternionicJ p) (0, Fin.natAdd p j) = x (0, Fin.castAdd p j) ∧
      (x ᵥ* quaternionicJ p) (1, Fin.natAdd p j) = -x (1, Fin.castAdd p j) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [vecMul, dotProduct, quaternionicJ, Fintype.sum_prod_type, Fin.sum_univ_add,
      Matrix.one_apply]

private theorem quaternionicJ_mul_apply (B : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ)
    (j : Fin p) (y : Fin 2 × Fin (p + p)) :
    (quaternionicJ p * B) (0, Fin.castAdd p j) y = B (0, Fin.natAdd p j) y ∧
      (quaternionicJ p * B) (1, Fin.castAdd p j) y = -B (1, Fin.natAdd p j) y ∧
      (quaternionicJ p * B) (0, Fin.natAdd p j) y = -B (0, Fin.castAdd p j) y ∧
      (quaternionicJ p * B) (1, Fin.natAdd p j) y = B (1, Fin.castAdd p j) y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, quaternionicJ, Fintype.sum_prod_type, Fin.sum_univ_add,
      Matrix.one_apply]

/-- **[BDeSELS14, §3.2]**, the first commutative scheme: `γ_p(i q) = γ_p(q) I_{4p}`, the left
multiplication by `i` on `ℍ^p` is `T_{I_{4p}}`. -/
theorem quaternionToRealVec_i_smul (q : Fin p → ℍ[ℝ]) :
    quaternionToRealVec p ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) • q) =
      quaternionToRealVec p q ᵥ* standardComplexStructure (p + p) := by
  ext ⟨a, r⟩
  fin_cases a <;> induction r using Fin.addCases <;>
    simp [quaternionToRealVec, (vecMul_standardComplexStructure _ _).1,
      (vecMul_standardComplexStructure _ _).2]

/-- **[BDeSELS14, §3.2]**, the second commutative scheme: `γ_p(j q) = γ_p(q) J_{4p}`. -/
theorem quaternionToRealVec_j_smul (q : Fin p → ℍ[ℝ]) :
    quaternionToRealVec p ((⟨0, 0, 1, 0⟩ : ℍ[ℝ]) • q) = quaternionToRealVec p q ᵥ* quaternionicJ p := by
  ext ⟨a, r⟩
  fin_cases a <;> induction r using Fin.addCases <;>
    simp [quaternionToRealVec, (vecMul_quaternionicJ _ _).1, (vecMul_quaternionicJ _ _).2.1,
      (vecMul_quaternionicJ _ _).2.2.1, (vecMul_quaternionicJ _ _).2.2.2]

/-- **`T_{K_{4p}} = T_{J_{4p}} ∘ T_{I_{4p}}`** [BDeSELS14, §3.2, p. 8]. -/
theorem vecMul_quaternionicK (x : Fin 2 × Fin (p + p) → ℝ) :
    x ᵥ* quaternionicK p = x ᵥ* standardComplexStructure (p + p) ᵥ* quaternionicJ p := by
  rw [quaternionicK, vecMul_vecMul]

/-- **[BDeSELS14, §3.2, Remark 2]**, the third commutative scheme: `γ_p((−k) q) = γ_p(q) K_{4p}`,
`−k = j i`. -/
theorem quaternionToRealVec_neg_k_smul (q : Fin p → ℍ[ℝ]) :
    quaternionToRealVec p ((⟨0, 0, 0, -1⟩ : ℍ[ℝ]) • q) = quaternionToRealVec p q ᵥ* quaternionicK p := by
  rw [vecMul_quaternionicK, ← quaternionToRealVec_i_smul, ← quaternionToRealVec_j_smul, smul_smul]
  congr 2
  ext <;> simp

/-- A matrix is determined by its action on the row vectors `γ_p(q)`. -/
private theorem ext_of_quaternionToRealVec_vecMul
    {M N : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ}
    (h : ∀ q, quaternionToRealVec p q ᵥ* M = quaternionToRealVec p q ᵥ* N) : M = N :=
  ext_of_vecMul fun x => by
    obtain ⟨q, rfl⟩ := (quaternionToRealVec p).surjective x
    exact h q

private theorem quaternionToRealVec_smul_smul (a b : ℍ[ℝ]) (q : Fin p → ℍ[ℝ]) :
    quaternionToRealVec p (a • b • q) = quaternionToRealVec p ((a * b) • q) := by
  rw [smul_smul]

/-- **[BDeSELS14, §3.2]**: `J_{4p}² = −E_{4p}`. -/
theorem quaternionicJ_mul_self : quaternionicJ p * quaternionicJ p = -1 := by
  refine ext_of_quaternionToRealVec_vecMul fun q => ?_
  rw [← vecMul_vecMul, ← quaternionToRealVec_j_smul, ← quaternionToRealVec_j_smul,
    quaternionToRealVec_smul_smul,
    show (⟨0, 0, 1, 0⟩ * ⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = -1 by ext <;> simp, neg_smul, one_smul, map_neg,
    vecMul_neg, vecMul_one]

/-- **[BDeSELS14, §3.2]**: `I_{4p} J_{4p} = −J_{4p} I_{4p}`. -/
theorem standardComplexStructure_mul_quaternionicJ :
    standardComplexStructure (p + p) * quaternionicJ p =
      -(quaternionicJ p * standardComplexStructure (p + p)) := by
  refine ext_of_quaternionToRealVec_vecMul fun q => ?_
  rw [vecMul_neg, ← vecMul_vecMul, ← vecMul_vecMul, ← quaternionToRealVec_i_smul,
    ← quaternionToRealVec_j_smul, ← quaternionToRealVec_j_smul, ← quaternionToRealVec_i_smul,
    quaternionToRealVec_smul_smul, quaternionToRealVec_smul_smul, ← map_neg, ← neg_smul]
  congr 2
  ext <;> simp

private theorem quaternionicJ_transpose : (quaternionicJ p)ᵀ = -quaternionicJ p := by
  ext ⟨a, r⟩ ⟨b, s⟩
  have h := congrFun (congrFun (quaternionicOmega_transpose (R := ℝ) (p := p)) s) r
  simp only [transpose_apply] at h
  fin_cases a <;> fin_cases b <;> simp [quaternionicJ, h]

/-- **[BDeSELS14, §3.2]**: `J_{4p} ∈ SO(4p)`. -/
theorem quaternionicJ_mem_specialOrthogonalGroup :
    quaternionicJ p ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ :=
  mem_specialOrthogonalGroup_of_complexStructure quaternionicJ_mul_self
    (by rw [quaternionicJ_transpose, neg_mul, quaternionicJ_mul_self, neg_neg])

/-- **[BDeSELS14, §3.2, Remark 2]**: `K_{4p} = I_{4p} J_{4p} = −J_{4p} I_{4p}`. -/
theorem quaternionicK_eq :
    quaternionicK p = standardComplexStructure (p + p) * quaternionicJ p ∧
      quaternionicK p = -(quaternionicJ p * standardComplexStructure (p + p)) :=
  ⟨rfl, standardComplexStructure_mul_quaternionicJ⟩

/-- **[BDeSELS14, §3.2, Remark 2]**: `K_{4p}² = −E_{4p}`. -/
theorem quaternionicK_mul_self : quaternionicK p * quaternionicK p = -1 := by
  have h := standardComplexStructure_mul_quaternionicJ (p := p)
  calc quaternionicK p * quaternionicK p
      = standardComplexStructure (p + p) *
          (quaternionicJ p * standardComplexStructure (p + p)) * quaternionicJ p := by
        simp only [quaternionicK, Matrix.mul_assoc]
    _ = -(standardComplexStructure (p + p) * standardComplexStructure (p + p) *
          (quaternionicJ p * quaternionicJ p)) := by
        rw [← neg_neg (quaternionicJ p * standardComplexStructure (p + p)), ← h]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -1 := by
        rw [standardComplexStructure_mul_self, quaternionicJ_mul_self, neg_mul_neg, Matrix.one_mul]

/-- **[BDeSELS14, §3.2, Remark 2]**: `K_{4p}` anti-commutes with `I_{4p}` and with `J_{4p}`. -/
theorem quaternionicK_anticommute :
    quaternionicK p * standardComplexStructure (p + p) =
        -(standardComplexStructure (p + p) * quaternionicK p) ∧
      quaternionicK p * quaternionicJ p = -(quaternionicJ p * quaternionicK p) := by
  have h := standardComplexStructure_mul_quaternionicJ (p := p)
  constructor
  · rw [quaternionicK, Matrix.mul_assoc, ← neg_neg (quaternionicJ p * _), ← h]
    simp only [Matrix.mul_neg]
  · have hJI : quaternionicJ p * standardComplexStructure (p + p) =
        -(standardComplexStructure (p + p) * quaternionicJ p) := by rw [h, neg_neg]
    rw [quaternionicK, Matrix.mul_assoc, quaternionicJ_mul_self, ← Matrix.mul_assoc, hJI,
      Matrix.neg_mul, Matrix.mul_assoc, quaternionicJ_mul_self, neg_neg]

/-- **[BDeSELS14, §3.2, Remark 2]**: `K_{4p} ∈ SO(4p)`. -/
theorem quaternionicK_mem_specialOrthogonalGroup :
    quaternionicK p ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ :=
  Submonoid.mul_mem _ standardComplexStructure_mem_specialOrthogonalGroup
    quaternionicJ_mem_specialOrthogonalGroup

/-- **[BDeSELS14, §3.2]**: `I_{4p}` and `J_{4p}` do not commute (`p ≠ 0`); hence neither is
quaternionic linear, and `J_{4p}` is not complex linear (`quaternionicLinear_tfae`,
`complexLinear_tfae`). -/
private theorem standardComplexStructure_mul_quaternionicJ_ne (hp : p ≠ 0) :
    standardComplexStructure (p + p) * quaternionicJ p ≠
      quaternionicJ p * standardComplexStructure (p + p) := by
  intro h
  have hK : quaternionicK p = 0 := by
    have h2 := standardComplexStructure_mul_quaternionicJ (p := p)
    rw [← h] at h2
    have : (2 : ℝ) • quaternionicK p = 0 := by
      rw [two_smul]; nth_rewrite 1 [quaternionicK, h2]; rw [quaternionicK, neg_add_cancel]
    simpa using this
  have h1 := quaternionicK_mul_self (p := p)
  rw [hK, Matrix.zero_mul] at h1
  have := congrFun (congrFun h1 (0, Fin.castAdd p ⟨0, Nat.pos_of_ne_zero hp⟩))
    (0, Fin.castAdd p ⟨0, Nat.pos_of_ne_zero hp⟩)
  simp at this

/-! ### `ψ_p` and the quaternionic linear matrices -/

/-- **The diagram of `ψ_p`** [BDeSELS14, §3.1, p. 3]: `β_p(q A) = β_p(q) ψ_p(A)` for row vectors. -/
theorem quaternionToComplexVec_vecMul (q : Fin p → ℍ[ℝ]) (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) :
    quaternionToComplexVec p (q ᵥ* A) = quaternionToComplexVec p q ᵥ* quaternionicToComplex p A := by
  funext r
  induction r using Fin.addCases <;>
    simp only [quaternionToComplexVec_castAdd, quaternionToComplexVec_natAdd, vecMul, dotProduct,
      map_sum, Fin.sum_univ_add, quaternionicToComplex_castAdd_castAdd,
      quaternionicToComplex_natAdd_castAdd, quaternionicToComplex_castAdd_natAdd,
      quaternionicToComplex_natAdd_natAdd, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun j _ => ?_ <;>
    apply Complex.ext <;> simp <;> ring

/-- **The diagram of `φ_{2p} ∘ ψ_p`** [BDeSELS14, §3.1, p. 3]: `γ_p(q A) = γ_p(q) φ_{2p}(ψ_p(A))`. -/
theorem quaternionToRealVec_vecMul (q : Fin p → ℍ[ℝ]) (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) :
    quaternionToRealVec p (q ᵥ* A) =
      quaternionToRealVec p q ᵥ* complexToRealBlock (quaternionicToComplex p A) := by
  simp only [quaternionToRealVec, LinearEquiv.trans_apply, quaternionToComplexVec_vecMul,
    complexToRealVec_vecMul]

/-- **`ψ_p(A*) = ψ_p(A)*`**. -/
private theorem quaternionicToComplex_star (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) :
    quaternionicToComplex p (star A) = (quaternionicToComplex p A)ᴴ := by
  ext r s
  induction r using Fin.addCases <;> induction s using Fin.addCases <;>
    apply Complex.ext <;> simp [Matrix.star_apply]

/-- **`ψ_p` is injective** [BDeSELS14, §3.1]. -/
theorem quaternionicToComplex_injective : Function.Injective (quaternionicToComplex p) := by
  intro A B h
  refine Matrix.ext fun j k => ?_
  have h1 := congrFun (congrFun h (Fin.castAdd p j)) (Fin.castAdd p k)
  have h2 := congrFun (congrFun h (Fin.castAdd p j)) (Fin.natAdd p k)
  simp only [quaternionicToComplex_castAdd_castAdd, quaternionicToComplex_castAdd_natAdd,
    Complex.ext_iff, quaternionZPart_re, quaternionZPart_im, quaternionWPart_re,
    quaternionWPart_im] at h1 h2
  exact Quaternion.ext _ _ h1.1 h1.2 h2.1 h2.2

/-- **The quaternionic linear complex matrices** are those with blocks `[[z, w], [−w̄, z̄]]`. -/
private theorem mem_range_quaternionicToComplex_iff (U : Matrix (Fin (p + p)) (Fin (p + p)) ℂ) :
    U ∈ Set.range (quaternionicToComplex p) ↔ ∀ j k,
      U (Fin.natAdd p j) (Fin.castAdd p k) = -starRingEnd ℂ (U (Fin.castAdd p j) (Fin.natAdd p k)) ∧
        U (Fin.natAdd p j) (Fin.natAdd p k) =
          starRingEnd ℂ (U (Fin.castAdd p j) (Fin.castAdd p k)) := by
  constructor
  · rintro ⟨A, rfl⟩ j k
    simp
  · intro h
    refine ⟨Matrix.of fun j k => ⟨(U (Fin.castAdd p j) (Fin.castAdd p k)).re,
      (U (Fin.castAdd p j) (Fin.castAdd p k)).im, (U (Fin.castAdd p j) (Fin.natAdd p k)).re,
      (U (Fin.castAdd p j) (Fin.natAdd p k)).im⟩, ?_⟩
    ext r s
    induction r using Fin.addCases <;> induction s using Fin.addCases <;>
      apply Complex.ext <;> simp [(h _ _).1, (h _ _).2]

private theorem quaternionicOmega_mul_quaternionicToComplex (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) :
    quaternionicOmega ℂ p * quaternionicToComplex p A =
      (quaternionicToComplex p A).map (starRingEnd ℂ) * quaternionicOmega ℂ p := by
  ext r s
  induction r using Fin.addCases <;> induction s using Fin.addCases <;>
    simp [(quaternionicOmega_mul_apply _ _ _).1, (quaternionicOmega_mul_apply _ _ _).2,
      (mul_quaternionicOmega_apply _ _ _).1, (mul_quaternionicOmega_apply _ _ _).2]

/-- **The quaternionic linear complex matrices** are those with `Ω U = Ū Ω`. -/
private theorem mem_range_quaternionicToComplex_iff_omega (U : Matrix (Fin (p + p)) (Fin (p + p)) ℂ) :
    U ∈ Set.range (quaternionicToComplex p) ↔
      quaternionicOmega ℂ p * U = U.map (starRingEnd ℂ) * quaternionicOmega ℂ p := by
  constructor
  · rintro ⟨A, rfl⟩
    exact quaternionicOmega_mul_quaternionicToComplex A
  · intro h
    rw [mem_range_quaternionicToComplex_iff]
    intro j k
    have h1 := congrFun (congrFun h (Fin.castAdd p j)) (Fin.castAdd p k)
    have h2 := congrFun (congrFun h (Fin.castAdd p j)) (Fin.natAdd p k)
    rw [(quaternionicOmega_mul_apply _ _ _).1, (mul_quaternionicOmega_apply _ _ _).1] at h1
    rw [(quaternionicOmega_mul_apply _ _ _).1, (mul_quaternionicOmega_apply _ _ _).2] at h2
    simp only [Matrix.map_apply] at h1 h2
    exact ⟨h1, h2⟩

private theorem mul_quaternionicJ_apply' (B : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ)
    (y z : Fin 2 × Fin (p + p)) : (B * quaternionicJ p) y z = (B y ᵥ* quaternionicJ p) z := rfl

/-- **[BDeSELS14, §3.2, Proposition 4]**, (iii) ⇒ (i): a real matrix commuting with `I_{4p}` and
`J_{4p}` is quaternionic linear. -/
private theorem exists_complexToRealBlock_quaternionicToComplex_eq
    {B : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ}
    (hI : B * standardComplexStructure (p + p) = standardComplexStructure (p + p) * B)
    (hJ : B * quaternionicJ p = quaternionicJ p * B) :
    ∃ A, complexToRealBlock (quaternionicToComplex p A) = B := by
  have hJ' : ∀ y z, (B y ᵥ* quaternionicJ p) z = (quaternionicJ p * B) y z := fun y z => by
    rw [← mul_quaternionicJ_apply', hJ]
  have R1 : ∀ j k, B (0, Fin.natAdd p j) (0, Fin.castAdd p k) =
      -B (0, Fin.castAdd p j) (0, Fin.natAdd p k) := fun j k => by
    have := hJ' (0, Fin.castAdd p j) (0, Fin.castAdd p k)
    rw [(vecMul_quaternionicJ _ _).1, (quaternionicJ_mul_apply _ _ _).1] at this
    exact this.symm
  have R2 : ∀ j k, B (0, Fin.natAdd p j) (1, Fin.castAdd p k) =
      B (0, Fin.castAdd p j) (1, Fin.natAdd p k) := fun j k => by
    have := hJ' (0, Fin.castAdd p j) (1, Fin.castAdd p k)
    rw [(vecMul_quaternionicJ _ _).2.1, (quaternionicJ_mul_apply _ _ _).1] at this
    exact this.symm
  have R3 : ∀ j k, B (0, Fin.natAdd p j) (0, Fin.natAdd p k) =
      B (0, Fin.castAdd p j) (0, Fin.castAdd p k) := fun j k => by
    have := hJ' (0, Fin.castAdd p j) (0, Fin.natAdd p k)
    rw [(vecMul_quaternionicJ _ _).2.2.1, (quaternionicJ_mul_apply _ _ _).1] at this
    exact this.symm
  have R4 : ∀ j k, B (0, Fin.natAdd p j) (1, Fin.natAdd p k) =
      -B (0, Fin.castAdd p j) (1, Fin.castAdd p k) := fun j k => by
    have := hJ' (0, Fin.castAdd p j) (1, Fin.natAdd p k)
    rw [(vecMul_quaternionicJ _ _).2.2.2, (quaternionicJ_mul_apply _ _ _).1] at this
    exact this.symm
  obtain ⟨A, hA⟩ := (mem_range_quaternionicToComplex_iff (realBlockToComplex B)).mpr
    fun j k => ⟨by apply Complex.ext <;> simp [realBlockToComplex, R1, R2],
      by apply Complex.ext <;> simp [realBlockToComplex, R3, R4]⟩
  exact ⟨A, by rw [hA, complexToRealBlock_realBlockToComplex hI]⟩

private theorem commute_of_smul_eq_vecMul (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) (a : ℍ[ℝ])
    {M : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ}
    (hM : ∀ q, quaternionToRealVec p (a • q) = quaternionToRealVec p q ᵥ* M) :
    complexToRealBlock (quaternionicToComplex p A) * M =
      M * complexToRealBlock (quaternionicToComplex p A) := by
  refine ext_of_quaternionToRealVec_vecMul fun q => ?_
  rw [← vecMul_vecMul, ← vecMul_vecMul, ← quaternionToRealVec_vecMul, ← hM, ← hM,
    ← quaternionToRealVec_vecMul, smul_vecMul]

/-- **[BDeSELS14, §3.2, Proposition 4]**, (i) ⇒ (iii): a quaternionic linear real matrix commutes
with `I_{4p}`, `J_{4p}` and `K_{4p}`. -/
private theorem complexToRealBlock_quaternionicToComplex_commute (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) :
    complexToRealBlock (quaternionicToComplex p A) * standardComplexStructure (p + p) =
        standardComplexStructure (p + p) * complexToRealBlock (quaternionicToComplex p A) ∧
      complexToRealBlock (quaternionicToComplex p A) * quaternionicJ p =
        quaternionicJ p * complexToRealBlock (quaternionicToComplex p A) ∧
      complexToRealBlock (quaternionicToComplex p A) * quaternionicK p =
        quaternionicK p * complexToRealBlock (quaternionicToComplex p A) :=
  ⟨commute_of_smul_eq_vecMul A _ quaternionToRealVec_i_smul,
    commute_of_smul_eq_vecMul A _ quaternionToRealVec_j_smul,
    commute_of_smul_eq_vecMul A _ quaternionToRealVec_neg_k_smul⟩

/-- **[BDeSELS14, §3.2, Proposition 4]**: for a real `4p × 4p` matrix `B` the following are
equivalent: (i) `B` is quaternionic linear, `B ∈ φ_{2p}(ψ_p(M_p(ℍ)))`; (ii) `γ_p⁻¹ ∘ T_B ∘ γ_p` is
left `ℍ`-linear; (iii) `B` commutes with `I_{4p}`, `J_{4p}` and `K_{4p}`. -/
theorem quaternionicLinear_tfae (B : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ) :
    [∃ A, complexToRealBlock (quaternionicToComplex p A) = B,
      ∀ (a : ℍ[ℝ]) (q : Fin p → ℍ[ℝ]),
        (quaternionToRealVec p).symm (quaternionToRealVec p (a • q) ᵥ* B) =
          a • (quaternionToRealVec p).symm (quaternionToRealVec p q ᵥ* B),
      B * standardComplexStructure (p + p) = standardComplexStructure (p + p) * B ∧
        B * quaternionicJ p = quaternionicJ p * B ∧
        B * quaternionicK p = quaternionicK p * B].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨A, rfl⟩ a q
    rw [← quaternionToRealVec_vecMul, ← quaternionToRealVec_vecMul, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, smul_vecMul]
  tfae_have 2 → 3 := by
    intro h
    have key : ∀ (a : ℍ[ℝ]) (M : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ),
        (∀ q, quaternionToRealVec p (a • q) = quaternionToRealVec p q ᵥ* M) → B * M = M * B := by
      intro a M hM
      refine ext_of_quaternionToRealVec_vecMul fun q => ?_
      have h' := congrArg (quaternionToRealVec p) (h a q)
      rw [LinearEquiv.apply_symm_apply, hM, hM, LinearEquiv.apply_symm_apply] at h'
      rw [← vecMul_vecMul, ← vecMul_vecMul, h']
    exact ⟨key _ _ quaternionToRealVec_i_smul, key _ _ quaternionToRealVec_j_smul,
      key _ _ quaternionToRealVec_neg_k_smul⟩
  tfae_have 3 → 1 := fun h => exists_complexToRealBlock_quaternionicToComplex_eq h.1 h.2.1
  tfae_finish

/-! ### `Sp(p) ≅ SO_Q(4p)` -/

/-- **`SO_Q(4p)`** [BDeSELS14, §3.2, Proposition 5]: the rotations commuting with `I_{4p}`,
`J_{4p}` and `K_{4p}`. -/
def specialOrthogonalQ (p : ℕ) : Subgroup (specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ) :=
  specialOrthogonalJ (standardComplexStructure (p + p)) ⊓ specialOrthogonalJ (quaternionicJ p) ⊓
    specialOrthogonalJ (quaternionicK p)

theorem mem_specialOrthogonalQ {A : specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ} :
    A ∈ specialOrthogonalQ p ↔
      A.1 * standardComplexStructure (p + p) = standardComplexStructure (p + p) * A.1 ∧
        A.1 * quaternionicJ p = quaternionicJ p * A.1 ∧
          A.1 * quaternionicK p = quaternionicK p * A.1 := by
  simp only [specialOrthogonalQ, Subgroup.mem_inf, mem_specialOrthogonalJ, and_assoc]

/-- **[BDeSELS14, §3.2, Proposition 5]**: `SO_Q(4p)` is a subgroup of `SO_I(4p)`. -/
theorem specialOrthogonalQ_le :
    specialOrthogonalQ p ≤ specialOrthogonalJ (standardComplexStructure (p + p)) :=
  fun _ h => h.1.1

/-- **`ψ_p(Sp(p)) ⊆ U(2p)`**. -/
theorem quaternionicToComplex_mem_unitaryGroup {A : Matrix (Fin p) (Fin p) ℍ[ℝ]}
    (hA : A ∈ unitary (Matrix (Fin p) (Fin p) ℍ[ℝ])) :
    quaternionicToComplex p A ∈ unitaryGroup (Fin (p + p)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← quaternionicToComplex_star, ← map_mul,
    Unitary.mul_star_self_of_mem hA, map_one]

/-- `φ_{2p}(ψ_p(A)) ∈ SO_Q(4p)` for `A ∈ Sp(p)`. -/
theorem quaternionicToComplex_mem_specialOrthogonalQ {A : Matrix (Fin p) (Fin p) ℍ[ℝ]}
    (hA : A ∈ unitary (Matrix (Fin p) (Fin p) ℍ[ℝ])) :
    (⟨complexToRealBlock (quaternionicToComplex p A),
        complexToRealBlock_mem_specialOrthogonalGroup (quaternionicToComplex_mem_unitaryGroup hA)⟩ :
      specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ) ∈ specialOrthogonalQ p :=
  mem_specialOrthogonalQ.mpr (complexToRealBlock_quaternionicToComplex_commute A)

/-- `A ↦ φ_{2p}(ψ_p(A))` as a group homomorphism `Sp(p) → SO_Q(4p)`. -/
def symplecticToSpecialOrthogonalQ (p : ℕ) :
    unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]) →* specialOrthogonalQ p where
  toFun A := ⟨_, quaternionicToComplex_mem_specialOrthogonalQ A.2⟩
  map_one' := Subtype.ext (Subtype.ext (by simp [complexToRealBlock_one]))
  map_mul' A B := Subtype.ext (Subtype.ext (by simp [complexToRealBlock_mul]))

/-- `A ↦ φ_{2p}(ψ_p(A))`, `Sp(p) → SO_Q(4p)`, is bijective. -/
theorem symplecticToSpecialOrthogonalQ_bijective :
    Function.Bijective (symplecticToSpecialOrthogonalQ p) := by
  constructor
  · intro A B h
    have h' := congrArg (fun x : specialOrthogonalQ p => x.1.1) h
    exact Subtype.ext (quaternionicToComplex_injective (complexToRealBlock_injective h'))
  · rintro ⟨B, hB⟩
    obtain ⟨A, hA⟩ := ((quaternionicLinear_tfae B.1).out 3 1).mp (mem_specialOrthogonalQ.mp hB)
    have hBB : B.1 * star B.1 = 1 := mem_unitaryGroup_iff.mp B.2.1
    have hBB' : star B.1 * B.1 = 1 := mem_unitaryGroup_iff'.mp B.2.1
    have hU : A ∈ unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]) := by
      refine Unitary.mem_iff.mpr ⟨?_, ?_⟩ <;>
        apply quaternionicToComplex_injective <;> apply complexToRealBlock_injective
      · rw [map_mul, complexToRealBlock_mul, quaternionicToComplex_star,
          complexToRealBlock_conjTranspose, hA, map_one, complexToRealBlock_one, ← hBB',
          star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      · rw [map_mul, complexToRealBlock_mul, quaternionicToComplex_star,
          complexToRealBlock_conjTranspose, hA, map_one, complexToRealBlock_one, ← hBB,
          star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact ⟨⟨A, hU⟩, Subtype.ext (Subtype.ext hA)⟩

/-- **[BDeSELS14, §3.2, Proposition 5]**: `φ_{2p} ∘ ψ_p` is an isomorphism `Sp(p) ≅ SO_Q(4p)`,
`φ_{2p}(ψ_p(Sp(p))) = SO_Q(4p)`. -/
def symplecticEquivSpecialOrthogonalQ (p : ℕ) :
    unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]) ≃* specialOrthogonalQ p :=
  MulEquiv.ofBijective _ symplecticToSpecialOrthogonalQ_bijective

private theorem symplecticEquivSpecialOrthogonalQ_apply (A : unitary (Matrix (Fin p) (Fin p) ℍ[ℝ])) :
    ((symplecticEquivSpecialOrthogonalQ p A : specialOrthogonalQ p) :
        Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ) =
      complexToRealBlock (quaternionicToComplex p A.1) := rfl

/-- **[BDeSELS14, §3.2, p. 8]**: `ψ_p(Sp(p)) = φ_{2p}⁻¹(SO_Q(4p))`. -/
theorem quaternionicToComplex_image_unitaryGroup :
    quaternionicToComplex p ''
        (unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]) : Set (Matrix (Fin p) (Fin p) ℍ[ℝ])) =
      complexToRealBlock ⁻¹' {B | ∃ A ∈ specialOrthogonalQ p, A.1 = B} := by
  ext U
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, (symplecticEquivSpecialOrthogonalQ p ⟨A, hA⟩).2, rfl⟩
  · rintro ⟨A, hA, hAU⟩
    obtain ⟨A', hA'⟩ := (symplecticEquivSpecialOrthogonalQ p).surjective ⟨A, hA⟩
    refine ⟨A'.1, A'.2, complexToRealBlock_injective ?_⟩
    rw [← symplecticEquivSpecialOrthogonalQ_apply, hA', ← hAU]

/-- `ψ_p(A)ᵀ Ω ψ_p(A) = Ω` for `A ∈ Sp(p)`: `ψ_p(A)` is complex symplectic. -/
private theorem quaternionicToComplex_transpose_mul_omega_mul {A : Matrix (Fin p) (Fin p) ℍ[ℝ]}
    (hA : A ∈ unitary (Matrix (Fin p) (Fin p) ℍ[ℝ])) :
    (quaternionicToComplex p A)ᵀ * quaternionicOmega ℂ p * quaternionicToComplex p A =
      quaternionicOmega ℂ p := by
  have h1 : (quaternionicToComplex p A)ᴴ * quaternionicToComplex p A = 1 := by
    rw [← quaternionicToComplex_star, ← map_mul, Unitary.star_mul_self_of_mem hA, map_one]
  have e : (quaternionicToComplex p A)ᵀ = ((quaternionicToComplex p A)ᴴ).map (starRingEnd ℂ) := by
    ext; simp
  rw [Matrix.mul_assoc, quaternionicOmega_mul_quaternionicToComplex, ← Matrix.mul_assoc, e,
    ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

/-- **[BDeSELS14, §3.2, p. 8]**: `ψ_p(Sp(p))` lies in `SU(2p)`. The paper's argument
`det A = det ψ_p(A)` has no meaning for quaternion matrices; here `ψ_p(A)` is complex symplectic,
`ψ_p(A)ᵀ Ω ψ_p(A) = Ω`, and a symplectic matrix has determinant `1`. -/
theorem quaternionicToComplex_mem_specialUnitaryGroup {A : Matrix (Fin p) (Fin p) ℍ[ℝ]}
    (hA : A ∈ unitary (Matrix (Fin p) (Fin p) ℍ[ℝ])) :
    quaternionicToComplex p A ∈ specialUnitaryGroup (Fin (p + p)) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨quaternionicToComplex_mem_unitaryGroup hA, ?_⟩
  let e : Fin p ⊕ Fin p ≃ Fin (p + p) := finSumFinEquiv
  have hΩ : (quaternionicOmega ℂ p).submatrix e e = fromBlocks 0 1 (-1) 0 := by
    simp [quaternionicOmega, e]
  have hJ : J (Fin p) ℂ = -(quaternionicOmega ℂ p).submatrix e e := by
    rw [hΩ, J, fromBlocks_neg]; simp
  have hM : (quaternionicToComplex p A).submatrix e e ∈ symplecticGroup (Fin p) ℂ := by
    rw [SymplecticGroup.mem_iff', hJ, transpose_submatrix, Matrix.mul_neg, submatrix_mul_equiv,
      Matrix.neg_mul, submatrix_mul_equiv, quaternionicToComplex_transpose_mul_omega_mul hA]
  rw [← det_submatrix_equiv_self e]
  exact SymplecticGroup.det_eq_one hM

/-! ### The Lie algebras -/

/-- **[BDeSELS14, §3.2, (4)]**: `ψ_p(A)ᵀ Ω + Ω ψ_p(A) = 0` for `A ∈ sp(p)`, `A + A* = 0`. -/
theorem quaternionicToComplex_transpose_mul_omega_add {A : Matrix (Fin p) (Fin p) ℍ[ℝ]}
    (hA : A + star A = 0) :
    (quaternionicToComplex p A)ᵀ * quaternionicOmega ℂ p +
      quaternionicOmega ℂ p * quaternionicToComplex p A = 0 := by
  have h1 : (quaternionicToComplex p A)ᵀ * quaternionicOmega ℂ p =
      quaternionicOmega ℂ p * quaternionicToComplex p (star A) := by
    rw [quaternionicOmega_mul_quaternionicToComplex, quaternionicToComplex_star]
    congr 1
    ext; simp
  rw [h1, ← Matrix.mul_add, ← map_add, add_comm (star A), hA, map_zero, Matrix.mul_zero]

/-- **[BDeSELS14, §3.2, Proposition 6]**: `ψ_p(sp(p)) = sp_{2p}(ℂ) ∩ u(2p)`, with
`sp_{2p}(ℂ) = {U : Uᵀ Ω + Ω U = 0}`. -/
theorem quaternionicToComplex_image_sp :
    quaternionicToComplex p '' {A | A + star A = 0} =
      {U | Uᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U = 0 ∧ Uᴴ = -U} := by
  ext U
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨quaternionicToComplex_transpose_mul_omega_add hA, ?_⟩
    rw [← quaternionicToComplex_star, eq_neg_of_add_eq_zero_right hA, map_neg]
  · rintro ⟨hU, hH⟩
    have hT : Uᵀ = -U.map (starRingEnd ℂ) := by
      ext r s
      have : Uᴴ s r = (-U) s r := by rw [hH]
      rw [conjTranspose_apply, Matrix.neg_apply, RCLike.star_def] at this
      rw [transpose_apply, Matrix.neg_apply, Matrix.map_apply, this, neg_neg]
    obtain ⟨A, rfl⟩ := (mem_range_quaternionicToComplex_iff_omega U).mpr (by
      rw [hT, Matrix.neg_mul] at hU
      exact (neg_add_eq_zero.mp hU).symm)
    refine ⟨A, quaternionicToComplex_injective ?_, rfl⟩
    rw [map_add, quaternionicToComplex_star, hH, add_neg_cancel, map_zero]

private theorem skew_add_I_smul_eq_zero {V₁ V₂ : Matrix (Fin (p + p)) (Fin (p + p)) ℂ}
    (h₁ : V₁ᴴ = -V₁) (h₂ : V₂ᴴ = -V₂) (h : V₁ + Complex.I • V₂ = 0) : V₁ = 0 ∧ V₂ = 0 := by
  have hc := congrArg conjTranspose h
  rw [conjTranspose_add, conjTranspose_smul, h₁, h₂, conjTranspose_zero, Complex.star_def,
    Complex.conj_I, neg_smul_neg] at hc
  have h1 : V₁ = 0 := by
    have : (2 : ℂ) • V₁ = 0 := by rw [two_smul]; linear_combination (norm := module) h - hc
    simpa using this
  refine ⟨h1, ?_⟩
  rw [h1, zero_add] at h
  simpa [Complex.I_ne_zero] using h

private theorem conjTranspose_mem_complexSymplecticLie {U : Matrix (Fin (p + p)) (Fin (p + p)) ℂ}
    (hU : Uᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U = 0) :
    Uᴴᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * Uᴴ = 0 := by
  have hΩc : (quaternionicOmega ℂ p).map (starRingEnd ℂ) = quaternionicOmega ℂ p := by
    ext r s
    induction r using Fin.addCases <;> induction s using Fin.addCases <;>
      simp [Matrix.one_apply, apply_ite]
  have hTc : Uᵀ.map (starRingEnd ℂ) = Uᴴ := by ext; simp
  have hc : Uᴴ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U.map (starRingEnd ℂ) = 0 := by
    have := congrArg (starRingEnd ℂ).mapMatrix hU
    simpa only [map_add, map_mul, map_zero, RingHom.mapMatrix_apply, hΩc, hTc] using this
  have hTT : Uᴴᵀ = U.map (starRingEnd ℂ) := by ext; simp
  have hΩΩ := quaternionicOmega_mul_self (R := ℂ) (p := p)
  have := congrArg (fun X => quaternionicOmega ℂ p * X * quaternionicOmega ℂ p) hc
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
  rw [hTT]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hΩΩ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΩΩ,
    Matrix.mul_assoc] at this
  simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul] at this
  rw [← neg_eq_zero, ← this]
  abel

/-- **[BDeSELS14, §3.2, p. 9]**: `sp_{2p}(ℂ) = (sp_{2p}(ℂ) ∩ u(2p)) ⊕ i (sp_{2p}(ℂ) ∩ u(2p))`: every
`U ∈ sp_{2p}(ℂ)` is uniquely `U₁ + i U₂` with `U₁, U₂ ∈ sp_{2p}(ℂ) ∩ u(2p)`
(and conversely, `add_I_smul_mem_complexSymplecticLie`). -/
theorem complexSymplecticLie_decomposition {U : Matrix (Fin (p + p)) (Fin (p + p)) ℂ}
    (hU : Uᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U = 0) :
    ∃! V : Matrix (Fin (p + p)) (Fin (p + p)) ℂ × Matrix (Fin (p + p)) (Fin (p + p)) ℂ,
      (V.1ᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * V.1 = 0 ∧ V.1ᴴ = -V.1) ∧
        (V.2ᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * V.2 = 0 ∧ V.2ᴴ = -V.2) ∧
        U = V.1 + Complex.I • V.2 := by
  have hUH := conjTranspose_mem_complexSymplecticLie hU
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hs' : star (-Complex.I / 2) = Complex.I / 2 := by simp
  have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    ring_nf; rw [Complex.I_sq]; ring
  refine ⟨((1 / 2 : ℂ) • (U - Uᴴ), (-Complex.I / 2) • (U + Uᴴ)), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [transpose_smul, transpose_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_sub]
    linear_combination (norm := module) (1 / 2 : ℂ) • hU - (1 / 2 : ℂ) • hUH
  · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, hs]
    module
  · simp only [transpose_smul, transpose_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add]
    linear_combination (norm := module) (-Complex.I / 2) • hU + (-Complex.I / 2) • hUH
  · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, hs']
    module
  · rw [smul_smul, hI]
    module
  · rintro ⟨W₁, W₂⟩ ⟨⟨_, hW₁⟩, ⟨_, hW₂⟩, hW⟩
    dsimp only at hW₁ hW₂ hW
    have hd₁ : (W₁ - (1 / 2 : ℂ) • (U - Uᴴ))ᴴ = -(W₁ - (1 / 2 : ℂ) • (U - Uᴴ)) := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, hs,
        hW₁]
      module
    have hd₂ : (W₂ - (-Complex.I / 2) • (U + Uᴴ))ᴴ = -(W₂ - (-Complex.I / 2) • (U + Uᴴ)) := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, hs',
        hW₂]
      module
    have hsum : (W₁ - (1 / 2 : ℂ) • (U - Uᴴ)) + Complex.I • (W₂ - (-Complex.I / 2) • (U + Uᴴ)) =
        0 := by
      have e : Complex.I • (W₂ - (-Complex.I / 2) • (U + Uᴴ)) =
          Complex.I • W₂ - (1 / 2 : ℂ) • (U + Uᴴ) := by
        rw [smul_sub, smul_smul, hI]
      rw [e]
      linear_combination (norm := module) -hW
    obtain ⟨h1, h2⟩ := skew_add_I_smul_eq_zero hd₁ hd₂ hsum
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-- The converse half of the decomposition of `sp_{2p}(ℂ)`: `U₁ + i U₂ ∈ sp_{2p}(ℂ)` for
`U₁, U₂ ∈ sp_{2p}(ℂ)`. -/
private theorem add_I_smul_mem_complexSymplecticLie {U₁ U₂ : Matrix (Fin (p + p)) (Fin (p + p)) ℂ}
    (h₁ : U₁ᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U₁ = 0)
    (h₂ : U₂ᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U₂ = 0) :
    (U₁ + Complex.I • U₂)ᵀ * quaternionicOmega ℂ p +
      quaternionicOmega ℂ p * (U₁ + Complex.I • U₂) = 0 := by
  simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul]
  linear_combination (norm := module) h₁ + Complex.I • h₂

/-- **[BDeSELS14, §3.2, p. 10]**: `φ_{2p}(ψ_p(sp(p))) = so_Q(4p)`, the skew-symmetric real
matrices commuting with `I_{4p}` and `J_{4p}`. -/
theorem complexToRealBlock_quaternionicToComplex_image_sp :
    (fun A => complexToRealBlock (quaternionicToComplex p A)) '' {A | A + star A = 0} =
      {B | Bᵀ = -B ∧ B * standardComplexStructure (p + p) = standardComplexStructure (p + p) * B ∧
        B * quaternionicJ p = quaternionicJ p * B} := by
  ext B
  constructor
  · rintro ⟨A, hA, rfl⟩
    have h := complexToRealBlock_quaternionicToComplex_commute A
    refine ⟨?_, h.1, h.2.1⟩
    rw [← complexToRealBlock_conjTranspose, ← quaternionicToComplex_star,
      eq_neg_of_add_eq_zero_right hA, map_neg, complexToRealBlock_neg]
  · rintro ⟨hT, hI, hJ⟩
    obtain ⟨A, rfl⟩ := exists_complexToRealBlock_quaternionicToComplex_eq hI hJ
    refine ⟨A, ?_, rfl⟩
    have : star A = -A := by
      apply quaternionicToComplex_injective
      apply complexToRealBlock_injective
      rw [quaternionicToComplex_star, complexToRealBlock_conjTranspose, hT, map_neg,
        complexToRealBlock_neg]
    show A + star A = 0
    rw [this, add_neg_cancel]

/-- **[BDeSELS14, §3.2, p. 7]**: neither `I_{4p}` nor `J_{4p}` is quaternionic linear, and
`J_{4p}` is not even complex linear (`p ≠ 0`). -/
theorem not_quaternionicLinear_standardComplexStructure_quaternionicJ (hp : p ≠ 0) :
    (¬∃ A, complexToRealBlock (quaternionicToComplex p A) = standardComplexStructure (p + p)) ∧
      (¬∃ A, complexToRealBlock (quaternionicToComplex p A) = quaternionicJ p) ∧
      quaternionicJ p ∉ Set.range complexToRealBlock := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, hA⟩
    have h := (complexToRealBlock_quaternionicToComplex_commute A).2.1
    rw [hA] at h
    exact standardComplexStructure_mul_quaternionicJ_ne hp h
  · rintro ⟨A, hA⟩
    have h := (complexToRealBlock_quaternionicToComplex_commute A).1
    rw [hA] at h
    exact standardComplexStructure_mul_quaternionicJ_ne hp h.symm
  · rintro ⟨U, hU⟩
    have h := complexToRealBlock_commute U
    rw [hU] at h
    exact standardComplexStructure_mul_quaternionicJ_ne hp h.symm

end ClassicalAnalysis
