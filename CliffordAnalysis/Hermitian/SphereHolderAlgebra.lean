/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Topology.HolderAlgebra
public import CliffordAnalysis.Hermitian.HolderHilbertTransform

/-!
# The Hölder algebra `C^{0,ν}(S)` of circulant matrix functions on the sphere

The space of boundary data of R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and
F. Sommen, *Boundary value problems associated to a Hermitian Helmholtz equation* [ABBDeSS12b],
on the unit sphere `S` of `ℝ^{2n}` (the paper's `n ≥ 1` written `n + 1`): the circulant matrix
functions `G₁₂ = [[g₁, g₂], [g₂, g₁]]` with `ν`-Hölder entries, a complete normed algebra (the
proof of the paper's Theorem 9 uses `‖GΦ‖ ≤ ‖G‖‖Φ‖` and the contraction principle), with the
constant complex circulant matrices acting on it (the ring `A` of `RiemannCalculus`).

* `ℂ_m = ℂ ⊗ ℝ_{0,m}` with a submultiplicative norm (`CliffordOpAlg m`): the `ℓ^∞` operator norm
  of the matrix of left multiplication in the basis `1 ⊗ e_A`, so a complete normed `ℂ`-algebra;
* on `ℂ_{2n}` this norm is equivalent to the coordinate norm `hAbs` of [ABBDeSS12]
  (`Hermitian/HolderHilbertTransform.lean`), `‖λ‖ ≤ C|λ|` and `|λ| ≤ C‖λ‖`
  (`exists_norm_le_hAbs`, `exists_hAbs_le_norm`), and `‖λ‖ ≤ C(‖Re λ‖ + ‖Im λ‖)` in coordinates
  (`exists_norm_le_coord`), both real-linear maps between finite-dimensional
  spaces being continuous; so Hölder estimates in `hAbs` are Hölder estimates in `C^{0,ν}(S)`;
* circulant matrices `[[a₁, a₂], [a₂, a₁]]` in the diagonal coordinates `(a₁ + a₂, a₁ − a₂)`
  (`circDiag`, `circRow`): the product of circulant matrices (`circMul`) becomes the product in
  `ℂ_m × ℂ_m` (`circDiag_circMul`), so the circulant matrices over `ℂ_m` form the complete normed
  algebra `CircVal m = ℂ_m × ℂ_m` (sup norm); the constant complex circulant matrices are
  `ℂ × ℂ` acting componentwise (`circDiag_algebraMap`);
* `C^{0,ν}(S)` (`SphereHolder n ν`): the Hölder space of `ClassicalAnalysis.HolderSpace` on the
  unit sphere with values in `CircVal (2n)`, a complete normed `ℂ`-algebra and a
  `ℂ × ℂ`-algebra, the product of matrix functions the pointwise `circMul` of first rows
  (`SphereHolder.row_mul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct NNReal

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## `ℂ_m` with a submultiplicative norm -/

/-- **`ℂ_m = ℂ ⊗ ℝ_{0,m}` as a normed algebra**: a type synonym carrying the operator norm of left
multiplication (the library's `ℂ ⊗ ℝ_{0,m}` carries only the coordinate topology). -/
def CliffordOpAlg (m : ℕ) : Type := ℂ ⊗[ℝ] EuclideanCliffordAlgebra m

namespace CliffordOpAlg

variable {m : ℕ}

instance : Ring (CliffordOpAlg m) :=
  inferInstanceAs (Ring (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m))

instance : Algebra ℂ (CliffordOpAlg m) :=
  inferInstanceAs (Algebra ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m))

/-- The identity `ℂ ⊗ ℝ_{0,m} ≃ ℂ_m`. -/
def equiv (m : ℕ) : (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ≃ₐ[ℂ] CliffordOpAlg m := AlgEquiv.refl

/-- The basis `1 ⊗ e_A` of `ℂ_m` over `ℂ`. -/
def basis (m : ℕ) : Module.Basis (Finset (Fin m)) ℂ (CliffordOpAlg m) :=
  Algebra.TensorProduct.basis ℂ (euclideanCliffordBasis m)

instance : FiniteDimensional ℂ (CliffordOpAlg m) := Module.Finite.of_basis (basis m)

/-- The matrix of left multiplication, the regular representation. -/
def lmulMatrix (m : ℕ) : CliffordOpAlg m →ₐ[ℂ] Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ :=
  Algebra.leftMulMatrix (basis m)

theorem lmulMatrix_injective : Function.Injective (lmulMatrix m) :=
  Algebra.leftMulMatrix_injective (basis m)

/-- **The norm of `ℂ_m`**: the `ℓ^∞` operator norm of the matrix of left multiplication. -/
instance instNormedRing : NormedRing (CliffordOpAlg m) :=
  letI : NormedRing (Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) := Matrix.linftyOpNormedRing
  NormedRing.induced _ _ (lmulMatrix m) lmulMatrix_injective

instance instNormedAlgebra : NormedAlgebra ℂ (CliffordOpAlg m) :=
  letI : NormedRing (Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) :=
    Matrix.linftyOpNormedAlgebra
  NormedAlgebra.induced ℂ _ _ (lmulMatrix m)

instance instCompleteSpace : CompleteSpace (CliffordOpAlg m) :=
  FiniteDimensional.completeSpace ℂ _

end CliffordOpAlg

/-! ## The norm of `ℂ_{2n}` against the coordinate norm `hAbs` -/

section HAbs

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝕎" => EuclideanSpace ℝ (Finset (Fin (n + 1 + n + 1)))

private theorem hCoord_ofReal_smul (r : ℝ) (a : 𝔸) : hCoord n ((r : ℂ) • a) = r • hCoord n a := by
  simp only [hCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, complexifyRe_smul, complexifyIm_smul,
    Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, add_zero, map_smul]
  rfl

/-- `hCoord` as a real-linear map on `ℂ_{2n}`. -/
private def hCoordL : CliffordOpAlg (n + 1 + n + 1) →ₗ[ℝ] WithLp 2 (𝕎 × 𝕎) where
  toFun a := hCoord n a
  map_add' a b := map_add (hCoord n) a b
  map_smul' r a := hCoord_ofReal_smul r a

/-- The inverse of `hCoord`, real-linear. -/
private def hCoordInvL : WithLp 2 (𝕎 × 𝕎) →ₗ[ℝ] CliffordOpAlg (n + 1 + n + 1) where
  toFun v := cplx ((𝔈).symm (WithLp.ofLp (WithLp.ofLp v).1))
    ((𝔈).symm (WithLp.ofLp (WithLp.ofLp v).2))
  map_add' v w := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add]
    exact (cplx_add_cplx _ _ _ _).symm
  map_smul' r v := by
    change _ = (r : ℂ) • (cplx _ _ : 𝔸)
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_cplx,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, add_zero]

private theorem hCoordInvL_hCoord (a : 𝔸) : hCoordInvL (hCoord n a) = CliffordOpAlg.equiv _ a := by
  change cplx _ _ = a
  simp only [hCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearEquiv.symm_apply_apply]
  exact cplx_re_im a

/-- **`‖λ‖ ≤ C |λ|`**: the operator norm of `ℂ_{2n}` is bounded by the coordinate norm `hAbs`. -/
theorem exists_norm_le_hAbs : ∃ C, ∀ a : 𝔸, ‖CliffordOpAlg.equiv (n + 1 + n + 1) a‖ ≤ C * hAbs a := by
  let T := LinearMap.toContinuousLinearMap (hCoordInvL (n := n))
  refine ⟨‖T‖, fun a => ?_⟩
  rw [← hCoordInvL_hCoord a]
  exact T.le_opNorm _

/-- **`|λ| ≤ C ‖λ‖`**: the coordinate norm `hAbs` is bounded by the operator norm of `ℂ_{2n}`; the
two norms are equivalent. -/
theorem exists_hAbs_le_norm : ∃ C, ∀ a : 𝔸, hAbs a ≤ C * ‖CliffordOpAlg.equiv (n + 1 + n + 1) a‖ := by
  let T := LinearMap.toContinuousLinearMap (hCoordL (n := n))
  exact ⟨‖T‖, fun a => T.le_opNorm (CliffordOpAlg.equiv _ a)⟩

/-- The inverse of the coordinates of both parts, on the product with the sup norm. -/
def coordInvL : (EuclideanCliffordCoordinates (n + 1 + n + 1) ×
    EuclideanCliffordCoordinates (n + 1 + n + 1)) →ₗ[ℝ] CliffordOpAlg (n + 1 + n + 1) where
  toFun v := cplx ((𝔈).symm v.1) ((𝔈).symm v.2)
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    exact (cplx_add_cplx _ _ _ _).symm
  map_smul' r v := by
    change _ = (r : ℂ) • (cplx _ _ : 𝔸)
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_cplx, Complex.ofReal_re,
      Complex.ofReal_im, zero_smul, sub_zero, add_zero]

/-- **`‖λ‖ ≤ C (‖Re λ‖ + ‖Im λ‖)`**: the operator norm of `ℂ_{2n}` is bounded by the sum of the
coordinate norms of the real and imaginary parts. -/
theorem exists_norm_le_coord : ∃ C, 0 ≤ C ∧ ∀ a : 𝔸,
    ‖CliffordOpAlg.equiv (n + 1 + n + 1) a‖ ≤ C * (‖𝔈 (complexifyRe a)‖ + ‖𝔈 (complexifyIm a)‖) := by
  let T := LinearMap.toContinuousLinearMap (coordInvL (n := n))
  refine ⟨‖T‖, norm_nonneg _, fun a => ?_⟩
  have e : T (𝔈 (complexifyRe a), 𝔈 (complexifyIm a)) = CliffordOpAlg.equiv _ a := by
    change cplx _ _ = a
    simp only [LinearEquiv.symm_apply_apply]
    exact cplx_re_im a
  rw [← e]
  refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Prod.norm_mk]
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

theorem coordInvL_coord (a : 𝔸) :
    coordInvL (n := n) (𝔈 (complexifyRe a), 𝔈 (complexifyIm a)) = CliffordOpAlg.equiv _ a := by
  change cplx _ _ = a
  simp only [LinearEquiv.symm_apply_apply]
  exact cplx_re_im a

end HAbs

/-! ## Circulant matrices in diagonal coordinates -/

/-- **The circulant matrices over `ℂ_m`** `[[a₁, a₂], [a₂, a₁]]`, in the diagonal coordinates
`(a₁ + a₂, a₁ − a₂)`: a complete normed `ℂ`-algebra with the sup norm. -/
abbrev CircVal (m : ℕ) : Type := CliffordOpAlg m × CliffordOpAlg m

/-- **The constant complex circulant matrices** `[[c₁, c₂], [c₂, c₁]]`, in diagonal coordinates
`(c₁ + c₂, c₁ − c₂) ∈ ℂ × ℂ`, acting componentwise on `CircVal m`. -/
instance instAlgebraCircVal (m : ℕ) : Algebra (ℂ × ℂ) (CircVal m) :=
  (RingHom.prodMap (algebraMap ℂ (CliffordOpAlg m)) (algebraMap ℂ (CliffordOpAlg m))).toAlgebra'
    fun c x => by ext <;> simp [Algebra.commutes]

instance (m : ℕ) : IsScalarTower ℂ (ℂ × ℂ) (CircVal m) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {m : ℕ}

theorem circVal_smul_def (c : ℂ × ℂ) (x : CircVal m) :
    c • x = (algebraMap ℂ (CliffordOpAlg m) c.1 * x.1, algebraMap ℂ (CliffordOpAlg m) c.2 * x.2) :=
  Algebra.smul_def c x

/-- The diagonal coordinates `(a₁ + a₂, a₁ − a₂)` of the circulant matrix with first row
`(a₁, a₂)`. -/
def circDiag (a : (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) × (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) :
    CircVal m :=
  (CliffordOpAlg.equiv m (a.1 + a.2), CliffordOpAlg.equiv m (a.1 - a.2))

/-- The first row `((p + q)/2, (p − q)/2)` of the circulant matrix with diagonal coordinates
`(p, q)`. -/
def circRow (x : CircVal m) :
    (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) × (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  ((1 / 2 : ℂ) • ((CliffordOpAlg.equiv m).symm x.1 + (CliffordOpAlg.equiv m).symm x.2),
    (1 / 2 : ℂ) • ((CliffordOpAlg.equiv m).symm x.1 - (CliffordOpAlg.equiv m).symm x.2))

private theorem half_smul_add {M : Type*} [AddCommGroup M] [Module ℂ M] (a : M) :
    (1 / 2 : ℂ) • (a + a) = a := by
  rw [← two_smul ℂ a, smul_smul]; norm_num

theorem circRow_circDiag
    (a : (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) × (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) :
    circRow (circDiag a) = a := by
  obtain ⟨a₁, a₂⟩ := a
  simp only [circRow, circDiag, AlgEquiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · change (1 / 2 : ℂ) • (a₁ + a₂ + (a₁ - a₂)) = a₁
    rw [show a₁ + a₂ + (a₁ - a₂) = a₁ + a₁ by abel, half_smul_add]
  · change (1 / 2 : ℂ) • (a₁ + a₂ - (a₁ - a₂)) = a₂
    rw [show a₁ + a₂ - (a₁ - a₂) = a₂ + a₂ by abel, half_smul_add]

theorem circDiag_circRow (x : CircVal m) : circDiag (circRow x) = x := by
  obtain ⟨p, q⟩ := x
  simp only [circRow, circDiag]
  refine Prod.ext ?_ ?_
  · change (CliffordOpAlg.equiv m) ((1 / 2 : ℂ) • ((CliffordOpAlg.equiv m).symm p +
      (CliffordOpAlg.equiv m).symm q) + (1 / 2 : ℂ) • ((CliffordOpAlg.equiv m).symm p -
      (CliffordOpAlg.equiv m).symm q)) = p
    rw [← smul_add, show (CliffordOpAlg.equiv m).symm p + (CliffordOpAlg.equiv m).symm q +
      ((CliffordOpAlg.equiv m).symm p - (CliffordOpAlg.equiv m).symm q) =
      (CliffordOpAlg.equiv m).symm p + (CliffordOpAlg.equiv m).symm p by abel, half_smul_add,
      AlgEquiv.apply_symm_apply]
  · change (CliffordOpAlg.equiv m) ((1 / 2 : ℂ) • ((CliffordOpAlg.equiv m).symm p +
      (CliffordOpAlg.equiv m).symm q) - (1 / 2 : ℂ) • ((CliffordOpAlg.equiv m).symm p -
      (CliffordOpAlg.equiv m).symm q)) = q
    rw [← smul_sub, show (CliffordOpAlg.equiv m).symm p + (CliffordOpAlg.equiv m).symm q -
      ((CliffordOpAlg.equiv m).symm p - (CliffordOpAlg.equiv m).symm q) =
      (CliffordOpAlg.equiv m).symm q + (CliffordOpAlg.equiv m).symm q by abel, half_smul_add,
      AlgEquiv.apply_symm_apply]

/-- **The product of circulant matrices is the product of the diagonal coordinates**:
`(a₁ + a₂)(b₁ + b₂)` and `(a₁ − a₂)(b₁ − b₂)` are the diagonal coordinates of `circMul a b`. -/
theorem circDiag_circMul
    (a b : (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) × (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) :
    circDiag (circMul a b) = circDiag a * circDiag b := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  refine Prod.ext ?_ ?_
  · change CliffordOpAlg.equiv m _ = CliffordOpAlg.equiv m (a₁ + a₂) * CliffordOpAlg.equiv m (b₁ + b₂)
    rw [← map_mul]; congr 1; simp only [circMul]; rw [add_mul, mul_add, mul_add]; abel
  · change CliffordOpAlg.equiv m _ = CliffordOpAlg.equiv m (a₁ - a₂) * CliffordOpAlg.equiv m (b₁ - b₂)
    rw [← map_mul]; congr 1; simp only [circMul]; rw [sub_mul, mul_sub, mul_sub]; abel

theorem circDiag_add
    (a b : (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) × (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) :
    circDiag (a + b) = circDiag a + circDiag b := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp only [circDiag, Prod.mk_add_mk, ← map_add]
  refine Prod.ext (congrArg _ ?_) (congrArg _ ?_) <;> abel_nf

/-- **The constant complex circulant matrix** `[[c₁, c₂], [c₂, c₁]]` acts as `(c₁ + c₂, c₁ − c₂)`. -/
theorem circDiag_algebraMap (c₁ c₂ : ℂ) :
    circDiag (algebraMap ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) c₁,
        algebraMap ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) c₂) =
      algebraMap (ℂ × ℂ) (CircVal m) (c₁ + c₂, c₁ - c₂) := by
  simp only [circDiag, ← map_add, ← map_sub, AlgEquiv.commutes]
  rfl

/-! ## The Hölder algebra of the sphere -/

/-- **`C^{0,ν}(S)`** ([ABBDeSS12b, §4]): the circulant matrix functions with `ν`-Hölder entries on
the unit sphere `S` of `ℝ^{2n}` (the paper's `n` written `n + 1`), in diagonal coordinates, with
the norm `sup_S ‖G‖ + |G|_ν`. -/
abbrev SphereHolder (n : ℕ) (ν : ℝ≥0) : Type :=
  HolderSpace ν (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) 1)
    (CircVal (n + 1 + n + 1))

namespace SphereHolder

variable {n : ℕ} {ν : ℝ≥0}

/-- The first row `(g₁(U), g₂(U))` of `G₁₂ ∈ C^{0,ν}(S)` at `U ∈ S`. -/
def row (f : SphereHolder n ν) (U : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) 1) :
    (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)) ×
      (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)) :=
  circRow (f U)

/-- **The product in `C^{0,ν}(S)` is the product of circulant matrices**, pointwise. -/
theorem row_mul (f g : SphereHolder n ν)
    (U : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) 1) :
    row (f * g) U = circMul (row f U) (row g U) := by
  rw [row, row, row, HolderSpace.mul_apply, ← circRow_circDiag (circMul _ _), circDiag_circMul,
    circDiag_circRow, circDiag_circRow]

/-- `row` is injective: an element of `C^{0,ν}(S)` is determined by its first rows. -/
theorem row_injective : Function.Injective (row : SphereHolder n ν → _) := fun f g h =>
  HolderSpace.ext fun U => by
    rw [← circDiag_circRow (f U), ← circDiag_circRow (g U)]
    exact congrArg circDiag (congrFun h U)

/-- **The constants**: `algebraMap (c₁ + c₂, c₁ − c₂)` has the first row `(c₁, c₂)`. -/
theorem row_algebraMap (c₁ c₂ : ℂ)
    (U : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) 1) :
    row (algebraMap (ℂ × ℂ) (SphereHolder n ν) (c₁ + c₂, c₁ - c₂)) U =
      (algebraMap ℂ _ c₁, algebraMap ℂ _ c₂) := by
  rw [row, HolderSpace.algebraMap_apply, ← circDiag_algebraMap, circRow_circDiag]

end SphereHolder

end CliffordAnalysis
