/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.GegenbauerHermiteExpansion
public import CliffordAnalysis.CK.RieszPotentialClosedForm

/-!
# Harmonic potentials of homogeneous conjugate harmonics

[BD03, §4] as corrected by its corrigendum: for a `Cl_{0,n}`-valued homogeneous harmonic
polynomial `U` of degree `k` on `ℝ^{n+1}`, `n ≥ 1`, the Poisson equation `Δₓh̃ = ∂₀U(0, x)` has
exactly one solution of the form `h̃ = x²u′` with `u′` homogeneous of degree `k − 1`
(`existsUnique_cliffordFischerCorrection`), and

`H̃(x₀, x) = ∫₀^{x₀} U(t, x) dt − x²u′(x)`   (`ckFischerPotential_eq`)

is a homogeneous harmonic polynomial of degree `k + 1` with `∂₀H̃ = U` whose `Ṽ = −∂ₓH̃` is a
homogeneous conjugate harmonic of degree `k` (`ckFischerPotential_spec`).  Every homogeneous
conjugate of degree `k` is `−∂ₓ(H̃ − h)` for a homogeneous harmonic `h` of degree `k + 1` in `ℝⁿ`
(`conjugate_iff_eq_neg_ckSpatialDirac_ckFischerPotential_sub`), and every homogeneous monogenic
polynomial `P` of degree `k` is `D̄H` for a homogeneous harmonic `H` of degree `k + 1`
(`exists_ckConjugateDirac_eq_of_ckDirac_eq_zero`).  For a real solid harmonic `u` the potential is
real and the conjugate vector-valued (`fischerPotential_spec`), every vector-valued conjugate is
`−∂ₓ(H̃ − h)` with `h` real (`paravector_monogenic_iff_eq_neg_pderiv_fischerPotential_sub`), and
`ṽ = −∫₀^{x₀} ∂ₓu dt − 2xu′ + x²∂ₓu′` (`neg_ckSpatialDirac_fischerPotential_eq`), the corrected
form of the corrigendum's (4.9).

The paper's own (4.2), `h̃ = x²h̃_{k−1}/(2(2 − m − 2k))` with `h̃_{k−1} = ∂₀U(0, x)`, solves
`Δₓh̃ = h̃_{k−1}` only when `h̃_{k−1}` is harmonic, which the paper asserts and which fails:
`x₀³ − 3x₀x₁²` on `ℝ²` has `h̃₂ = −3x₁²` (`scalarLaplacian_timeRestriction_cubic_ne_zero`,
`scalarLaplacian_printed_correction_cubic_ne`).

## The argument

`q ↦ Δ(x²q)` is injective (`eq_zero_of_scalarLaplacian_scalarRadiusSquared_mul`) and onto each
homogeneous degree (`exists_isHomogeneous_scalarLaplacian_scalarRadiusSquared_mul_eq`), so it is a
linear bijection of the real polynomials in `n ≥ 1` variables; its inverse `fischerCorrection`,
coefficientwise on Clifford-valued polynomials, gives `u′`, and `G = x² · fischerCorrection` is a
right inverse of `Δₓ`, so that `H̃` is the potential `ckConjugatePotential G` of
`CK/ConjugatePotential.lean` ([BDS02, Theorem 1]).  Two homogeneous conjugates differ by `W` with
`∂₀W = 0` and `∂ₓW = 0`: `W` is the lift of a homogeneous monogenic `w` of degree `k`, and
`w = ∂ₓh` with `h = −xw/(n + 2k)` harmonic, since `∂ₓ(xw) = −(n + 2k)w`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-! ### The correction `u′`: the inverse of `q ↦ Δ(x²q)` -/

/-- `q ↦ Δₓ(x²q)`, `x² = −|x|²`. -/
def radiusLaplacian (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  scalarLaplacian ∘ₗ LinearMap.mulLeft ℝ (-scalarRadiusSquared n)

theorem radiusLaplacian_apply (q : MvPolynomial (Fin n) ℝ) :
    radiusLaplacian n q = scalarLaplacian (-scalarRadiusSquared n * q) :=
  rfl

theorem radiusLaplacian_injective (hn : 0 < n) : Function.Injective (radiusLaplacian n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  rw [radiusLaplacian_apply, neg_mul, map_neg, neg_eq_zero] at hq
  exact eq_zero_of_scalarLaplacian_scalarRadiusSquared_mul hn hq

/-- `Δ(x² ·)` is onto, degree by degree. -/
theorem exists_isHomogeneous_radiusLaplacian_eq (hn : 0 < n) {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous d) : ∃ u : MvPolynomial (Fin n) ℝ, u.IsHomogeneous d ∧
      radiusLaplacian n u = f := by
  obtain ⟨u, hu, h⟩ := exists_isHomogeneous_scalarLaplacian_scalarRadiusSquared_mul_eq hn hf
  exact ⟨-u, hu.neg, by rw [radiusLaplacian_apply, neg_mul_neg, h]⟩

theorem radiusLaplacian_surjective (hn : 0 < n) : Function.Surjective (radiusLaplacian n) := by
  intro f
  choose u _ hΔ using fun d => exists_isHomogeneous_radiusLaplacian_eq hn
    (homogeneousComponent_isHomogeneous d f)
  exact ⟨∑ d ∈ Finset.range (f.totalDegree + 1), u d, by
    rw [map_sum]; simp only [hΔ]; exact sum_homogeneousComponent f⟩

/-- **The correction `u′`** of [BD03, Corrigendum, (4.2)]: the inverse of `q ↦ Δₓ(x²q)` on the
real polynomials in `n ≥ 1` variables (`0` for `n = 0`). -/
def fischerCorrection (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  if hn : 0 < n then
    (LinearEquiv.ofBijective (radiusLaplacian n)
      ⟨radiusLaplacian_injective hn, radiusLaplacian_surjective hn⟩).symm.toLinearMap
  else 0

theorem radiusLaplacian_fischerCorrection (hn : 0 < n) (f : MvPolynomial (Fin n) ℝ) :
    radiusLaplacian n (fischerCorrection n f) = f := by
  simp only [fischerCorrection, hn, ↓reduceDIte, LinearEquiv.coe_coe]
  exact (LinearEquiv.ofBijective (radiusLaplacian n) _).apply_symm_apply f

theorem fischerCorrection_radiusLaplacian (hn : 0 < n) (q : MvPolynomial (Fin n) ℝ) :
    fischerCorrection n (radiusLaplacian n q) = q :=
  radiusLaplacian_injective hn (radiusLaplacian_fischerCorrection hn _)

/-- `u′` is homogeneous of the degree of its datum. -/
theorem isHomogeneous_fischerCorrection {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous d) : (fischerCorrection n f).IsHomogeneous d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [fischerCorrection, lt_irrefl, ↓reduceDIte, LinearMap.zero_apply]
    exact isHomogeneous_zero _ _ _
  obtain ⟨u, hu, h⟩ := exists_isHomogeneous_radiusLaplacian_eq hn hf
  rwa [← h, fischerCorrection_radiusLaplacian hn]

/-- `G = x² · u′`, the right inverse of `Δₓ` that the corrigendum's `ũ_{k+1} = x²u′_{k−1}` is. -/
def fischerRadiusCorrection (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  LinearMap.mulLeft ℝ (-scalarRadiusSquared n) ∘ₗ fischerCorrection n

theorem fischerRadiusCorrection_apply (f : MvPolynomial (Fin n) ℝ) :
    fischerRadiusCorrection n f = -scalarRadiusSquared n * fischerCorrection n f :=
  rfl

theorem scalarLaplacian_fischerRadiusCorrection (hn : 0 < n) (f : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian (fischerRadiusCorrection n f) = f :=
  radiusLaplacian_fischerCorrection hn f

/-- The correction is the unique `u′` of each homogeneous degree solving `Δₓ(x²u′) = f`. -/
theorem eq_fischerCorrection_of_scalarLaplacian (hn : 0 < n) {f q : MvPolynomial (Fin n) ℝ}
    (h : scalarLaplacian (-scalarRadiusSquared n * q) = f) : q = fischerCorrection n f := by
  rw [← h, ← radiusLaplacian_apply, fischerCorrection_radiusLaplacian hn]

/-! ### Clifford-valued `u′` -/

/-- `x²` on a pure tensor: `x(x(a ⊗ p)) = a ⊗ (−|x|²p)`. -/
theorem polynomialPosition_polynomialPosition_tmul (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialPosition (polynomialPosition (CliffordPolynomial.tmul a p)) =
      CliffordPolynomial.tmul a (-scalarRadiusSquared n * p) := by
  have h : polynomialPosition (polynomialPosition (CliffordPolynomial.tmul a p)) =
      -polynomialRadiusSquared (CliffordPolynomial.tmul a p) := by
    simp [polynomialRadiusSquared, polynomialRadiusSquaredLinearMap, polynomialPosition]
  rw [h, polynomialRadiusSquared_tmul, neg_mul]
  exact (TensorProduct.tmul_neg _ _).symm

/-- `x²` is additive. -/
theorem polynomialPosition_polynomialPosition_add (f g : CliffordPolynomial n) :
    polynomialPosition (polynomialPosition (f + g)) =
      polynomialPosition (polynomialPosition f) + polynomialPosition (polynomialPosition g) := by
  show polynomialPositionLinearMap (polynomialPositionLinearMap (f + g)) = _
  rw [map_add, map_add]
  rfl

/-- `x²` raises the degree by two. -/
theorem polynomialPosition_polynomialPosition_mem_homogeneous {d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    polynomialPosition (polynomialPosition f) ∈ homogeneousCliffordSubmodule n (d + 2) :=
  polynomialPosition_mem_homogeneous (polynomialPosition_mem_homogeneous hf)

/-- The correction `u′` of [BD03, Corrigendum, (4.2)], coefficientwise on Clifford-valued
polynomials. -/
def cliffordFischerCorrection (n : ℕ) :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor _ _ (fischerCorrection n)

/-- True by `rfl`: `cliffordFischerCorrection` is `lTensor` of `fischerCorrection`. -/
@[simp]
theorem cliffordFischerCorrection_tmul (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    cliffordFischerCorrection n (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul a (fischerCorrection n p) :=
  rfl

/-- `Δₓ(x²u′) = f` for the Clifford-valued correction, `n ≥ 1`. -/
theorem polynomialLaplacian_polynomialPosition_cliffordFischerCorrection (hn : 0 < n)
    (f : CliffordPolynomial n) :
    polynomialLaplacian (polynomialPosition (polynomialPosition (cliffordFischerCorrection n f))) =
      f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change polynomialLaplacian (polynomialPosition (polynomialPosition
        (cliffordFischerCorrection n (CliffordPolynomial.tmul a p)))) = CliffordPolynomial.tmul a p
      rw [cliffordFischerCorrection_tmul, polynomialPosition_polynomialPosition_tmul,
        polynomialLaplacian_tmul, ← radiusLaplacian_apply, radiusLaplacian_fischerCorrection hn]
  | add f g hf hg =>
      rw [map_add, polynomialPosition_polynomialPosition_add, polynomialLaplacian_add, hf, hg]

/-- `u′(Δₓ(x²g)) = g`, `n ≥ 1`. -/
theorem cliffordFischerCorrection_polynomialLaplacian (hn : 0 < n) (g : CliffordPolynomial n) :
    cliffordFischerCorrection n (polynomialLaplacian (polynomialPosition (polynomialPosition g))) =
      g := by
  induction g using TensorProduct.inductionOn with
  | tmul a p =>
      change cliffordFischerCorrection n (polynomialLaplacian (polynomialPosition
        (polynomialPosition (CliffordPolynomial.tmul a p)))) = CliffordPolynomial.tmul a p
      rw [polynomialPosition_polynomialPosition_tmul, polynomialLaplacian_tmul,
        cliffordFischerCorrection_tmul, ← radiusLaplacian_apply,
        fischerCorrection_radiusLaplacian hn]
  | add f g hf hg =>
      rw [polynomialPosition_polynomialPosition_add, polynomialLaplacian_add, map_add, hf, hg]

/-- The Clifford-valued correction keeps the degree. -/
theorem cliffordFischerCorrection_mem_homogeneous {d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    cliffordFischerCorrection n f ∈ homogeneousCliffordSubmodule n d := by
  obtain ⟨z, rfl⟩ := hf
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul, cliffordFischerCorrection_tmul]
      exact CliffordPolynomial.tmul_mem_homogeneous a
        (isHomogeneous_fischerCorrection ((mem_homogeneousSubmodule _ _).mp p.2))
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

/-- **[BD03, Corrigendum, (4.2)]**: for `n ≥ 1` and `f` homogeneous of degree `d`, there is exactly
one homogeneous `u′` of degree `d` with `Δₓ(x²u′) = f`, namely `cliffordFischerCorrection n f`. -/
theorem existsUnique_cliffordFischerCorrection (hn : 0 < n) {d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    ∃! u : CliffordPolynomial n, u ∈ homogeneousCliffordSubmodule n d ∧
      polynomialLaplacian (polynomialPosition (polynomialPosition u)) = f := by
  refine ⟨cliffordFischerCorrection n f, ⟨cliffordFischerCorrection_mem_homogeneous hf,
    polynomialLaplacian_polynomialPosition_cliffordFischerCorrection hn f⟩, ?_⟩
  rintro u ⟨-, hu⟩
  rw [← hu, cliffordFischerCorrection_polynomialLaplacian hn]

/-! ### Degrees of the CK operations -/

/-- A coefficientwise map that sends degree `d` to degree `e` maps the homogeneous CK polynomials
of degree `d` to those of degree `e`. -/
theorem lTensor_mem_homogeneousCKSubmodule {d e : ℕ}
    (φ : MvPolynomial (Option (Fin n)) ℝ →ₗ[ℝ] MvPolynomial (Option (Fin n)) ℝ)
    (hφ : ∀ p : MvPolynomial (Option (Fin n)) ℝ, p.IsHomogeneous d → (φ p).IsHomogeneous e)
    {F : CKPolynomial n} (hF : F ∈ homogeneousCKSubmodule n d) :
    TensorProduct.AlgebraTensorModule.lTensor (EuclideanCliffordAlgebra n)
      (EuclideanCliffordAlgebra n) φ F ∈ homogeneousCKSubmodule n e := by
  obtain ⟨z, rfl⟩ := hF
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
      rw [homogeneousCKInclusion_tmul]
      exact CKPolynomial.tmul_mem_homogeneous a (hφ _ ((mem_homogeneousSubmodule _ _).mp p.2))
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

theorem ckPartialDerivative_mem_homogeneous {d : ℕ} (v : Option (Fin n)) {F : CKPolynomial n}
    (hF : F ∈ homogeneousCKSubmodule n d) :
    ckPartialDerivative v F ∈ homogeneousCKSubmodule n (d - 1) :=
  lTensor_mem_homogeneousCKSubmodule (pderiv v).toLinearMap (fun _ hp => hp.pderiv) hF

theorem ckTimePrimitive_mem_homogeneous {d : ℕ} {F : CKPolynomial n}
    (hF : F ∈ homogeneousCKSubmodule n d) :
    ckTimePrimitive n F ∈ homogeneousCKSubmodule n (d + 1) :=
  lTensor_mem_homogeneousCKSubmodule (timePrimitive n) (fun _ hp => isHomogeneous_timePrimitive hp)
    hF

theorem ckSpatialDirac_mem_homogeneous {d : ℕ} {F : CKPolynomial n}
    (hF : F ∈ homogeneousCKSubmodule n d) :
    ckSpatialDirac F ∈ homogeneousCKSubmodule n (d - 1) := by
  rw [ckSpatialDirac_eq_sum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (ckPartialDerivative_mem_homogeneous (some i) hF)

/-- The restriction to `x₀ = 0` is the boundary evaluation. -/
theorem ckBoundaryScalarEval_eq_timeRestriction (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckBoundaryScalarEval n p = timeRestriction n p := by
  have h : ckBoundaryScalarAssignment n = fun v => Option.elim v 0 X := by
    funext v
    rcases v with _ | i <;> rfl
  change aeval (ckBoundaryScalarAssignment n) p = aeval (fun v => Option.elim v 0 X) p
  rw [h]

/-- `F(0, x)` lifted back is `F − ∫₀^{x₀} ∂₀F`. -/
theorem ckBoundaryLift_ckBoundaryEval (F : CKPolynomial n) :
    ckBoundaryLift (ckBoundaryEval F) = F - ckTimePrimitive n (ckTimeDerivative F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      change ckBoundaryLift (ckBoundaryEval (CKPolynomial.tmul a p)) =
        CKPolynomial.tmul a p - ckTimePrimitive n (ckTimeDerivative (CKPolynomial.tmul a p))
      rw [ckBoundaryEval_tmul, ckBoundaryLift_tmul, ckTimeDerivative_tmul, ckTimePrimitive_tmul,
        ckBoundaryScalarEval_eq_timeRestriction, rename_timeRestriction]
      exact TensorProduct.tmul_sub _ _ _
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add]; abel

/-- A CK polynomial with `∂₀F = 0` is the lift of `F(0, x)`. -/
theorem ckBoundaryLift_ckBoundaryEval_of_ckTimeDerivative_eq_zero {F : CKPolynomial n}
    (hF : ckTimeDerivative F = 0) : ckBoundaryLift (ckBoundaryEval F) = F := by
  rw [ckBoundaryLift_ckBoundaryEval, hF, map_zero, sub_zero]

theorem ckBoundaryLift_injective : Function.Injective (ckBoundaryLift (n := n)) :=
  fun f g h => by rw [← ckBoundaryEval_boundaryLift f, h, ckBoundaryEval_boundaryLift]

/-! ### [BD03, Corrigendum, (4.4)]: the potential `H̃ = ∫₀^{x₀} U − x²u′` -/

/-- The potential `H̃_{k+1}(x₀, x) = ∫₀^{x₀} U(t, x) dt − x²u′(x)` of [BD03, Corrigendum, (4.4)]:
the potential of [BDS02, Theorem 1] with `x₀* = 0` and `h̃ = x²u′`. -/
def ckFischerPotential (n : ℕ) : CKPolynomial n →ₗ[EuclideanCliffordAlgebra n] CKPolynomial n :=
  ckConjugatePotential (fischerRadiusCorrection n)

/-- **[BD03, Corrigendum, (4.4)]**: `H̃ = ∫₀^{x₀} U − x²u′`, `u′` the correction of `∂₀U(0, x)`. -/
theorem ckFischerPotential_eq (U : CKPolynomial n) :
    ckFischerPotential n U = ckTimePrimitive n U - ckBoundaryLift (polynomialPosition
      (polynomialPosition (cliffordFischerCorrection n (ckBoundaryEval (ckTimeDerivative U))))) := by
  induction U using TensorProduct.inductionOn with
  | tmul a p =>
      change ckConjugatePotential (fischerRadiusCorrection n) (CKPolynomial.tmul a p) =
        ckTimePrimitive n (CKPolynomial.tmul a p) - ckBoundaryLift (polynomialPosition
          (polynomialPosition (cliffordFischerCorrection n
            (ckBoundaryEval (ckTimeDerivative (CKPolynomial.tmul a p))))))
      rw [ckConjugatePotential_tmul, ckTimePrimitive_tmul, ckTimeDerivative_tmul, ckBoundaryEval_tmul,
        cliffordFischerCorrection_tmul, polynomialPosition_polynomialPosition_tmul, ckBoundaryLift_tmul,
        conjugatePotential_apply, fischerRadiusCorrection_apply,
        ckBoundaryScalarEval_eq_timeRestriction]
      exact TensorProduct.tmul_sub _ _ _
  | add U V hU hV =>
      rw [map_add, hU, hV, map_add, map_add, map_add, map_add,
        polynomialPosition_polynomialPosition_add, map_add]
      abel

variable {k : ℕ} {U : CKPolynomial n}

theorem ckTimeDerivative_ckFischerPotential (U : CKPolynomial n) :
    ckTimeDerivative (ckFischerPotential n U) = U :=
  ckTimeDerivative_ckConjugatePotential _ U

theorem ckLaplacian_ckFischerPotential (hn : 0 < n) (hU : ckLaplacian U = 0) :
    ckLaplacian (ckFischerPotential n U) = 0 :=
  ckLaplacian_ckConjugatePotential_eq_zero (scalarLaplacian_fischerRadiusCorrection hn) hU

theorem ckFischerPotential_mem_homogeneous (hk : 1 ≤ k) (hU : U ∈ homogeneousCKSubmodule n k) :
    ckFischerPotential n U ∈ homogeneousCKSubmodule n (k + 1) := by
  rw [ckFischerPotential_eq]
  refine sub_mem (ckTimePrimitive_mem_homogeneous hU) (ckBoundaryLift_mem_homogeneous ?_)
  have h := polynomialPosition_polynomialPosition_mem_homogeneous
    (cliffordFischerCorrection_mem_homogeneous
      (ckBoundaryEval_mem_homogeneous (ckPartialDerivative_mem_homogeneous none hU)))
  rwa [show k - 1 + 2 = k + 1 by omega] at h

/-- `Ṽ = −∂ₓH̃` solves the system [BD03, (2.1)] with `U`: `∂₀Ṽ + ∂ₓU = 0`. -/
theorem ckTimeDerivative_neg_ckSpatialDirac_ckFischerPotential_add (U : CKPolynomial n) :
    ckTimeDerivative (-ckSpatialDirac (ckFischerPotential n U)) + ckSpatialDirac U = 0 :=
  ckTimeDerivative_ckConjugateHarmonic_add _ U

/-- `Ṽ = −∂ₓH̃` solves the system [BD03, (2.1)] with `U`: `∂ₓṼ + ∂₀U = 0`. -/
theorem ckSpatialDirac_neg_ckSpatialDirac_ckFischerPotential_add (hn : 0 < n)
    (hU : ckLaplacian U = 0) :
    ckSpatialDirac (-ckSpatialDirac (ckFischerPotential n U)) + ckTimeDerivative U = 0 :=
  ckSpatialDirac_ckConjugateHarmonic_add (scalarLaplacian_fischerRadiusCorrection hn) hU

theorem ckLaplacian_neg_ckSpatialDirac_ckFischerPotential (hn : 0 < n) (hU : ckLaplacian U = 0) :
    ckLaplacian (-ckSpatialDirac (ckFischerPotential n U)) = 0 :=
  ckLaplacian_ckConjugateHarmonic (scalarLaplacian_fischerRadiusCorrection hn) hU

theorem neg_ckSpatialDirac_ckFischerPotential_mem_homogeneous (hk : 1 ≤ k)
    (hU : U ∈ homogeneousCKSubmodule n k) :
    -ckSpatialDirac (ckFischerPotential n U) ∈ homogeneousCKSubmodule n k := by
  have h := ckSpatialDirac_mem_homogeneous (ckFischerPotential_mem_homogeneous hk hU)
  rw [Nat.add_sub_cancel] at h
  exact neg_mem h

/-! ### [BD03, (4.5)–(4.6)]: every homogeneous conjugate -/

/-- `Δ` of a lift is the lift of `Δₓ`. -/
theorem ckLaplacian_ckBoundaryLift (f : CliffordPolynomial n) :
    ckLaplacian (ckBoundaryLift f) = ckBoundaryLift (polynomialLaplacian f) := by
  have h := ckSpatialDirac_sq (ckBoundaryLift f)
  rw [ckSpatialDirac_boundaryLift, ckSpatialDirac_boundaryLift, polynomialDirac_sq, map_neg,
    neg_inj] at h
  rw [ckLaplacian_eq_time_add_spatial, ckTimeDerivative_boundaryLift, map_zero, zero_add, ← h]

theorem ckLaplacian_real_smul (c : ℝ) (F : CKPolynomial n) :
    ckLaplacian (c • F) = c • ckLaplacian F := by
  simp only [ckLaplacian, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]

/-- For a harmonic `h`, the lift of `∂ₓh` is harmonic, independent of `x₀` and monogenic in `x`. -/
theorem ckBoundaryLift_polynomialDirac_of_harmonic {h : CliffordPolynomial n}
    (hh : polynomialLaplacian h = 0) :
    ckLaplacian (ckBoundaryLift (polynomialDirac h)) = 0 ∧
      ckTimeDerivative (ckBoundaryLift (polynomialDirac h)) = 0 ∧
        ckSpatialDirac (ckBoundaryLift (polynomialDirac h)) = 0 := by
  refine ⟨?_, ckTimeDerivative_boundaryLift _, ?_⟩
  · have h3 := polynomialDirac_sq (polynomialDirac h)
    rw [polynomialDirac_sq h, hh, neg_zero, polynomialDirac_zero, eq_comm, neg_eq_zero] at h3
    rw [ckLaplacian_ckBoundaryLift, h3, map_zero]
  · rw [ckSpatialDirac_boundaryLift, polynomialDirac_sq, hh, neg_zero, map_zero]

/-- A homogeneous monogenic `w` of degree `k` is `∂ₓh` for the homogeneous harmonic
`h = −xw/(n + 2k)` of degree `k + 1`, `n ≥ 1`. -/
theorem exists_mem_homogeneousHarmonicSubmodule_polynomialDirac_eq (hn : 0 < n)
    {w : CliffordPolynomial n} (hw : w ∈ homogeneousCliffordSubmodule n k)
    (hD : polynomialDirac w = 0) :
    ∃ h ∈ homogeneousHarmonicSubmodule n (k + 1), polynomialDirac h = w := by
  have hc : (2 * (k : ℝ) + n) ≠ 0 := by positivity
  have hxw := polynomialDirac_polynomialPosition_of_homogeneous_monogenic hw hD
  have hDh : polynomialDirac (-(2 * (k : ℝ) + n)⁻¹ • polynomialPosition w) = w := by
    rw [← polynomialDiracLinearMap_apply, map_smul, polynomialDiracLinearMap_apply, hxw,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg]
    push_cast
    rw [inv_mul_cancel₀ hc, one_smul]
  refine ⟨_, (mem_homogeneousHarmonicSubmodule _).mpr ⟨Submodule.smul_of_tower_mem _ _
    (polynomialPosition_mem_homogeneous hw), ?_⟩, hDh⟩
  have h2 := polynomialDirac_sq (-(2 * (k : ℝ) + n)⁻¹ • polynomialPosition w)
  rw [hDh, hD, eq_comm, neg_eq_zero] at h2
  exact h2

/-- **[BD03, (4.5)–(4.6), p. 270]** (corrigendum p. 2): for `n ≥ 1` and `U` homogeneous harmonic of
degree `k ≥ 1`, the homogeneous conjugate harmonics `V` of degree `k` — harmonic and solving
`∂₀V + ∂ₓU = 0`, `∂ₓV + ∂₀U = 0` — are exactly `−∂ₓ(H̃ − h)`, `h` homogeneous harmonic of degree
`k + 1` in `ℝⁿ`. -/
theorem conjugate_iff_eq_neg_ckSpatialDirac_ckFischerPotential_sub (hn : 0 < n) (hk : 1 ≤ k)
    (hU : U ∈ homogeneousCKSubmodule n k) (hΔ : ckLaplacian U = 0) {V : CKPolynomial n} :
    (V ∈ homogeneousCKSubmodule n k ∧ ckLaplacian V = 0 ∧
      ckTimeDerivative V + ckSpatialDirac U = 0 ∧ ckSpatialDirac V + ckTimeDerivative U = 0) ↔
    ∃ h ∈ homogeneousHarmonicSubmodule n (k + 1),
      V = -ckSpatialDirac (ckFischerPotential n U - ckBoundaryLift h) := by
  have hT1 := ckTimeDerivative_neg_ckSpatialDirac_ckFischerPotential_add (n := n) U
  have hT2 := ckSpatialDirac_neg_ckSpatialDirac_ckFischerPotential_add hn hΔ
  have hsplit : ∀ h : CliffordPolynomial n,
      -ckSpatialDirac (ckFischerPotential n U - ckBoundaryLift h) =
        -ckSpatialDirac (ckFischerPotential n U) + ckBoundaryLift (polynomialDirac h) := by
    intro h
    rw [ckSpatialDirac_sub, ckSpatialDirac_boundaryLift, neg_sub, sub_eq_neg_add, add_comm]
  constructor
  · rintro ⟨hV, -, h1, h2⟩
    set W := V - -ckSpatialDirac (ckFischerPotential n U) with hW
    have hW0 : ckTimeDerivative W = 0 := by
      rw [hW, map_sub, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left hT1, sub_self]
    have hWD : ckSpatialDirac W = 0 := by
      rw [hW, ckSpatialDirac_sub, eq_neg_of_add_eq_zero_left h2, eq_neg_of_add_eq_zero_left hT2,
        sub_self]
    have hWk : W ∈ homogeneousCKSubmodule n k :=
      sub_mem hV (neg_ckSpatialDirac_ckFischerPotential_mem_homogeneous hk hU)
    have hWl := ckBoundaryLift_ckBoundaryEval_of_ckTimeDerivative_eq_zero hW0
    have hwD : polynomialDirac (ckBoundaryEval W) = 0 := ckBoundaryLift_injective (by
      rw [← ckSpatialDirac_boundaryLift, hWl, hWD, map_zero])
    obtain ⟨h, hh, hDh⟩ := exists_mem_homogeneousHarmonicSubmodule_polynomialDirac_eq hn
      (ckBoundaryEval_mem_homogeneous hWk) hwD
    refine ⟨h, hh, ?_⟩
    rw [hsplit, hDh, hWl, hW]
    abel
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨hhk, hhΔ⟩ := (mem_homogeneousHarmonicSubmodule h).mp hh
    obtain ⟨hL, hT, hS⟩ := ckBoundaryLift_polynomialDirac_of_harmonic hhΔ
    rw [hsplit]
    refine ⟨add_mem (neg_ckSpatialDirac_ckFischerPotential_mem_homogeneous hk hU)
      (ckBoundaryLift_mem_homogeneous ?_), ?_, ?_, ?_⟩
    · simpa using polynomialDirac_mem_homogeneous hhk
    · rw [ckLaplacian_add, ckLaplacian_neg_ckSpatialDirac_ckFischerPotential hn hΔ, hL, add_zero]
    · rw [map_add, hT, add_zero, hT1]
    · rw [ckSpatialDirac_add, hS, add_zero, hT2]

/-- **[BD03, Theorem 4.1, p. 271]**: for `n ≥ 1`, every homogeneous monogenic `P` of degree
`k ≥ 1` is `D̄H` for a homogeneous harmonic `H` of degree `k + 1`. -/
theorem exists_ckConjugateDirac_eq_of_ckDirac_eq_zero (hn : 0 < n) (hk : 1 ≤ k)
    {P : CKPolynomial n} (hP : P ∈ homogeneousCKSubmodule n k) (hD : ckDirac P = 0) :
    ∃ H ∈ homogeneousCKSubmodule n (k + 1), ckLaplacian H = 0 ∧ ckConjugateDirac H = P := by
  have hΔ := ckLaplacian_eq_zero_of_ckDirac_eq_zero hD
  obtain ⟨h, hh, hV⟩ := (conjugate_iff_eq_neg_ckSpatialDirac_ckFischerPotential_sub hn hk hP hΔ).mp
    ⟨hP, hΔ, hD, by rw [add_comm]; exact hD⟩
  obtain ⟨hhk, hhΔ⟩ := (mem_homogeneousHarmonicSubmodule h).mp hh
  set H' := ckFischerPotential n P - ckBoundaryLift h with hH'
  have hT : ckTimeDerivative H' = P := by
    rw [hH', map_sub, ckTimeDerivative_ckFischerPotential, ckTimeDerivative_boundaryLift, sub_zero]
  refine ⟨(1 / 2 : ℝ) • H', Submodule.smul_of_tower_mem _ _ (sub_mem
    (ckFischerPotential_mem_homogeneous hk hP) (ckBoundaryLift_mem_homogeneous hhk)), ?_, ?_⟩
  · rw [ckLaplacian_real_smul, hH', ckLaplacian_sub, ckLaplacian_ckFischerPotential hn hΔ,
      ckLaplacian_ckBoundaryLift, hhΔ, map_zero, sub_zero, smul_zero]
  · have hS : ckSpatialDirac H' = -P := by rw [hV, neg_neg]
    rw [ckConjugateDirac, LinearMap.map_smul_of_tower, ckSpatialDirac_real_smul, hT, hS]
    module

/-! ### [BD03, §4.2]: the scalar case -/

/-- The real potential `H̃_{k+1} = ∫₀^{x₀} u − x²u′` of [BD03, Corrigendum, (4.8)]. -/
def fischerPotential (n : ℕ) :
    MvPolynomial (Option (Fin n)) ℝ →ₗ[ℝ] MvPolynomial (Option (Fin n)) ℝ :=
  conjugatePotential (fischerRadiusCorrection n)

theorem fischerPotential_eq (u : MvPolynomial (Option (Fin n)) ℝ) :
    fischerPotential n u = timePrimitive n u -
      rename some (-scalarRadiusSquared n * fischerCorrection n (timeRestriction n (pderiv none u))) :=
  rfl

/-- The CK potential of a real polynomial is the real potential. -/
theorem ckFischerPotential_ofMvPolynomial (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckFischerPotential n (CKPolynomial.ofMvPolynomial u) =
      CKPolynomial.ofMvPolynomial (fischerPotential n u) :=
  rfl

theorem pderiv_none_fischerPotential (u : MvPolynomial (Option (Fin n)) ℝ) :
    pderiv none (fischerPotential n u) = u :=
  pderiv_none_conjugatePotential _ u

/-- The correction of `∂₀u(0, x)` for a homogeneous `u` of degree `k` is homogeneous of degree
`k − 1`. -/
theorem isHomogeneous_fischerCorrection_timeRestriction {k : ℕ}
    {u : MvPolynomial (Option (Fin n)) ℝ} (hu : u.IsHomogeneous k) :
    (fischerCorrection n (timeRestriction n (pderiv none u))).IsHomogeneous (k - 1) := by
  refine isHomogeneous_fischerCorrection ?_
  have h := (hu.pderiv (i := none)).aeval (fun v : Option (Fin n) => Option.elim v
    (0 : MvPolynomial (Fin n) ℝ) X) (n := 1)
    (fun v => by cases v <;> simp [isHomogeneous_zero, isHomogeneous_X])
  rwa [one_mul] at h

/-- **[BD03, Corrigendum, Theorem 4.2]**: for `n ≥ 1` and a solid harmonic `u` of degree `k ≥ 1`,
`H̃ = ∫₀^{x₀} u − x²u′` is a solid harmonic of degree `k + 1` with `∂₀H̃ = u`. -/
theorem fischerPotential_mem_solidHarmonicSubmodule (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    {u : MvPolynomial (Option (Fin n)) ℝ} (hu : u ∈ solidHarmonicSubmodule n k) :
    fischerPotential n u ∈ solidHarmonicSubmodule n (k + 1) := by
  obtain ⟨hhom, hΔ⟩ := mem_solidHarmonicSubmodule.mp hu
  refine mem_solidHarmonicSubmodule.mpr ⟨?_, ?_⟩
  · rw [fischerPotential_eq]
    refine (isHomogeneous_timePrimitive hhom).sub ?_
    have hr : (-scalarRadiusSquared n).IsHomogeneous 2 :=
      (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2).neg
    have h := hr.mul (isHomogeneous_fischerCorrection_timeRestriction hhom)
    rw [show 2 + (k - 1) = k + 1 by omega] at h
    exact h.rename_isHomogeneous
  · rw [fischerPotential, laplacian_conjugatePotential (scalarLaplacian_fischerRadiusCorrection hn),
      hΔ, map_zero]

/-- `D̄H̃` is the paravector `u + ∑ⱼ eⱼṽⱼ`, `ṽⱼ = −∂ⱼH̃`. -/
theorem ckConjugateDirac_fischerPotential (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckConjugateDirac (CKPolynomial.ofMvPolynomial (fischerPotential n u)) =
      ckParavectorField (fun v => Option.elim v u fun j => -pderiv (some j) (fischerPotential n u)) := by
  rw [ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField]
  congr 1
  funext v
  rcases v with _ | j
  · exact pderiv_none_fischerPotential u
  · rfl

/-- **[BD03, Corrigendum, Theorem 4.2 and Remark 4.4]**: the conjugate `ṽ = −∂ₓH̃ = ∑ⱼ eⱼṽⱼ` is
vector-valued, each `ṽⱼ = −∂ⱼH̃` a solid harmonic of degree `k`, and `u + ṽ` is monogenic. -/
theorem fischerPotential_spec (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    {u : MvPolynomial (Option (Fin n)) ℝ} (hu : u ∈ solidHarmonicSubmodule n k) :
    -ckSpatialDirac (CKPolynomial.ofMvPolynomial (fischerPotential n u)) =
        ∑ j, CKPolynomial.tmul (euclideanCliffordGenerator j)
          (-pderiv (some j) (fischerPotential n u)) ∧
      (∀ j, -pderiv (some j) (fischerPotential n u) ∈ solidHarmonicSubmodule n k) ∧
      ckDirac (CKPolynomial.ofMvPolynomial u +
        -ckSpatialDirac (CKPolynomial.ofMvPolynomial (fischerPotential n u))) = 0 := by
  have hH := fischerPotential_mem_solidHarmonicSubmodule hn hk hu
  refine ⟨?_, fun j => neg_mem (pderiv_mem_solidHarmonicSubmodule (some j) hH), ?_⟩
  · rw [ckSpatialDirac_ofMvPolynomial, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (TensorProduct.tmul_neg _ _).symm
  · have h := ckConjugateDirac_ofMvPolynomial (fischerPotential n u)
    rw [pderiv_none_fischerPotential, ← ckSpatialDirac_ofMvPolynomial] at h
    rw [← sub_eq_add_neg, ← h, ckDirac_ckConjugateDirac, ckLaplacian_ofMvPolynomial,
      (mem_solidHarmonicSubmodule.mp hH).2]
    simp [CKPolynomial.ofMvPolynomial]

/-- **[BD03, Corrigendum, Remark 4.4]**: `F*_k = (u, −ṽ₁, …, −ṽₘ)` is the gradient of `H̃` and a
real Stein–Weiß field: it solves the Riesz system. -/
theorem rieszField_fischerPotential (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    {u : MvPolynomial (Option (Fin n)) ℝ} (hu : u ∈ solidHarmonicSubmodule n k) :
    rieszField (fun v => Option.elim v u fun j => -pderiv (some j) (fischerPotential n u)) =
        ckGradient (fischerPotential n u) ∧
      RieszSystem (ckGradient (fischerPotential n u)) := by
  refine ⟨?_, rieszSystem_ckGradient (mem_solidHarmonicSubmodule.mp
    (fischerPotential_mem_solidHarmonicSubmodule hn hk hu)).2⟩
  funext v
  rcases v with _ | j
  · exact (pderiv_none_fischerPotential u).symm
  · simp [rieszField, ckGradient]

/-- The paravector `ckParavectorField f` determines `f`. -/
theorem ckParavectorField_injective :
    Function.Injective (ckParavectorField (n := n)) := by
  intro f g h
  funext v
  rcases v with _ | j
  · rw [← ckCoord_empty_ckParavectorField f, h, ckCoord_empty_ckParavectorField]
  · rw [← ckCoord_singleton_ckParavectorField f, h, ckCoord_singleton_ckParavectorField]

/-- **[BD03, Remark 4.1, p. 271]** (Corrigendum, Remark 4.3): for `n ≥ 1` and a solid harmonic `u`
of degree `k ≥ 1`, the vector-valued `v = ∑ⱼ eⱼvⱼ`, `vⱼ` homogeneous of degree `k`, is conjugate to
`u` — `u + v` monogenic — exactly when `v = −∂ₓ(H̃ − h)` for a real homogeneous harmonic `h` of
degree `k + 1` in `ℝⁿ`. -/
theorem paravector_monogenic_iff_eq_neg_pderiv_fischerPotential_sub (hn : 0 < n) {k : ℕ}
    (hk : 1 ≤ k) {u : MvPolynomial (Option (Fin n)) ℝ} (hu : u ∈ solidHarmonicSubmodule n k)
    {v : Fin n → MvPolynomial (Option (Fin n)) ℝ} (hv : ∀ j, (v j).IsHomogeneous k) :
    ckDirac (ckParavectorField (fun w => Option.elim w u v)) = 0 ↔
      ∃ h ∈ scalarHarmonicSubmodule n (k + 1),
        ∀ j, v j = -pderiv (some j) (fischerPotential n u - rename some h) := by
  have hH := fischerPotential_mem_solidHarmonicSubmodule hn hk hu
  constructor
  · intro hD
    obtain ⟨H, hHk, hHΔ, hHD⟩ := exists_ckConjugateDirac_eq_ckParavectorField
      (fun w => by rcases w with _ | j; exacts [(mem_solidHarmonicSubmodule.mp hu).1, hv j]) hD
    rw [ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField] at hHD
    have hf := ckParavectorField_injective hHD
    have h0 : pderiv none H = u := congrFun hf none
    have hj : ∀ j, -pderiv (some j) H = v j := fun j => congrFun hf (some j)
    have hD0 : pderiv none (H - fischerPotential n u) = 0 := by
      rw [map_sub, h0, pderiv_none_fischerPotential, sub_self]
    obtain ⟨h, hh, hhH⟩ := (pderiv_none_eq_zero_iff (sub_mem
      (mem_solidHarmonicSubmodule.mpr ⟨hHk, hHΔ⟩) hH)).mp hD0
    refine ⟨-h, neg_mem hh, fun j => ?_⟩
    rw [map_neg, sub_neg_eq_add, hhH, add_sub_cancel, hj]
  · rintro ⟨h, hh, hv⟩
    have hf : (fun w => Option.elim w u v) =
        rieszField (ckGradient (fischerPotential n u - rename some h)) := by
      funext w
      rcases w with _ | j
      · simp [rieszField, ckGradient, pderiv_none_fischerPotential, pderiv_none_rename_some]
      · simp [rieszField, ckGradient, hv j]
    rw [hf, ← ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField, ckDirac_ckConjugateDirac,
      ckLaplacian_ofMvPolynomial]
    have hΔ : ∑ w, pderiv w (pderiv w (fischerPotential n u - rename some h)) = 0 := by
      have h1 := (mem_solidHarmonicSubmodule.mp hH).2
      have h2 := (mem_solidHarmonicSubmodule.mp
        (rename_some_mem_solidHarmonicSubmodule_iff.mpr hh)).2
      simp only [map_sub, Finset.sum_sub_distrib, h1, h2, sub_zero]
    rw [hΔ]
    simp [CKPolynomial.ofMvPolynomial]

/-! ### [BD03, Corrigendum, Remark 4.5, (4.9)] -/

theorem ckSpatialPartialDerivative_ckTimePrimitive (i : Fin n) (F : CKPolynomial n) :
    ckSpatialPartialDerivative i (ckTimePrimitive n F) =
      ckTimePrimitive n (ckSpatialPartialDerivative i F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      change ckSpatialPartialDerivative i (ckTimePrimitive n (CKPolynomial.tmul a p)) =
        ckTimePrimitive n (ckSpatialPartialDerivative i (CKPolynomial.tmul a p))
      rw [ckTimePrimitive_tmul, ckSpatialPartialDerivative_tmul, ckSpatialPartialDerivative_tmul,
        ckTimePrimitive_tmul, pderiv_some_timePrimitive]
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add]

/-- `∂ₓ ∫₀^{x₀} = ∫₀^{x₀} ∂ₓ`. -/
theorem ckSpatialDirac_ckTimePrimitive (F : CKPolynomial n) :
    ckSpatialDirac (ckTimePrimitive n F) = ckTimePrimitive n (ckSpatialDirac F) := by
  rw [ckSpatialDirac_eq_sum, ckSpatialDirac_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ckSpatialPartialDerivative_ckTimePrimitive]

/-- **[BD03, Corrigendum, (4.9)], corrected**: `Ṽ = −∂ₓH̃ = −∫₀^{x₀} ∂ₓU dt + x(−2u′) + x²(∂ₓu′)`,
`u′` the correction of `∂₀U(0, x)`. -/
theorem neg_ckSpatialDirac_ckFischerPotential_eq (U : CKPolynomial n) :
    -ckSpatialDirac (ckFischerPotential n U) =
      -ckTimePrimitive n (ckSpatialDirac U) +
        ckBoundaryLift (polynomialPosition
          ((-2 : ℝ) • cliffordFischerCorrection n (ckBoundaryEval (ckTimeDerivative U)))) +
        ckBoundaryLift (polynomialPosition (polynomialPosition
          (polynomialDirac (cliffordFischerCorrection n (ckBoundaryEval (ckTimeDerivative U)))))) := by
  set u' := cliffordFischerCorrection n (ckBoundaryEval (ckTimeDerivative U))
  have hx : polynomialPosition ((-2 : ℝ) • u') = -((2 : ℝ) • polynomialPosition u') := by
    change polynomialPositionLinearMap ((-2 : ℝ) • u') = -((2 : ℝ) • polynomialPositionLinearMap u')
    rw [map_smul]
    module
  rw [ckFischerPotential_eq, ckSpatialDirac_sub, ckSpatialDirac_ckTimePrimitive,
    ckSpatialDirac_boundaryLift, polynomialDirac_polynomialPosition_polynomialPosition, hx,
    map_sub, map_neg, LinearMap.map_smul_of_tower]
  abel

/-- [BD03, Corrigendum, (4.9)] for a real `u`, `u′` given by its defining property. -/
theorem neg_ckSpatialDirac_fischerPotential_eq (hn : 0 < n) {u : MvPolynomial (Option (Fin n)) ℝ}
    {u' : MvPolynomial (Fin n) ℝ}
    (hu' : scalarLaplacian (-(∑ j, X j ^ 2) * u') = timeRestriction n (pderiv none u)) :
    -ckSpatialDirac (CKPolynomial.ofMvPolynomial
        (timePrimitive n u - rename some (-(∑ j, X j ^ 2) * u'))) =
      -ckTimePrimitive n (ckSpatialDirac (CKPolynomial.ofMvPolynomial u)) +
        ckBoundaryLift (polynomialPosition (CliffordPolynomial.ofMvPolynomial ((-2 : ℝ) • u'))) +
        ckBoundaryLift (polynomialPosition (polynomialPosition
          (polynomialDirac (CliffordPolynomial.ofMvPolynomial u')))) := by
  have hu : u' = fischerCorrection n (timeRestriction n (pderiv none u)) :=
    eq_fischerCorrection_of_scalarLaplacian hn hu'
  have hc : cliffordFischerCorrection n (ckBoundaryEval (ckTimeDerivative
      (CKPolynomial.ofMvPolynomial u))) = CliffordPolynomial.ofMvPolynomial u' := by
    rw [CKPolynomial.ofMvPolynomial, ckTimeDerivative_tmul, ckBoundaryEval_tmul,
      cliffordFischerCorrection_tmul, ckBoundaryScalarEval_eq_timeRestriction, ← hu]
    rfl
  have h := neg_ckSpatialDirac_ckFischerPotential_eq (CKPolynomial.ofMvPolynomial u)
  rw [hc, ckFischerPotential_ofMvPolynomial, fischerPotential_eq, ← hu] at h
  rw [show CliffordPolynomial.ofMvPolynomial ((-2 : ℝ) • u') =
      (-2 : ℝ) • CliffordPolynomial.ofMvPolynomial u' from TensorProduct.tmul_smul _ _ _]
  exact h

/-! ### Witnesses against the printed forms -/

/-- `Δ ∫₀^{x₀} U = U_{x₀}(0, x) + ∫₀^{x₀} ΔU`, lifted to the CK variables. -/
theorem sum_pderiv_pderiv_timePrimitive (U : MvPolynomial (Option (Fin n)) ℝ) :
    ∑ v, pderiv v (pderiv v (timePrimitive n U)) =
      rename some (timeRestriction n (pderiv none U)) +
        timePrimitive n (∑ v, pderiv v (pderiv v U)) := by
  rw [rename_timeRestriction]
  simp only [Fintype.sum_option, map_add, map_sum, pderiv_none_timePrimitive,
    pderiv_some_timePrimitive]
  abel

theorem mvPolynomial_pderiv_ofNat {σ : Type*} (i : σ) (c : ℕ) [c.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat c) : MvPolynomial σ ℝ) = 0 := by
  have h := (pderiv (R := ℝ) i).map_natCast c
  exact h

/-- The solid harmonic `x₀x₁` of degree `2` on `ℝ²`. -/
theorem mem_solidHarmonicSubmodule_X_none_mul_X :
    (X none * X (some 0) : MvPolynomial (Option (Fin 1)) ℝ) ∈ solidHarmonicSubmodule 1 2 := by
  refine mem_solidHarmonicSubmodule.mpr ⟨(isHomogeneous_X ℝ _).mul (isHomogeneous_X ℝ _), ?_⟩
  simp [Fintype.sum_option, Derivation.leibniz, pderiv_X]

/-- The solid harmonic `x₀³ − 3x₀x₁²` of degree `3` on `ℝ²`. -/
theorem mem_solidHarmonicSubmodule_cubic :
    (X none ^ 3 - C 3 * X none * X (some 0) ^ 2 : MvPolynomial (Option (Fin 1)) ℝ) ∈
      solidHarmonicSubmodule 1 3 := by
  refine mem_solidHarmonicSubmodule.mpr ⟨?_, ?_⟩
  · refine (isHomogeneous_X_pow _ 3).sub ?_
    have h := ((isHomogeneous_C _ (3 : ℝ)).mul (isHomogeneous_X ℝ (none : Option (Fin 1)))).mul
      (isHomogeneous_X_pow (some 0 : Option (Fin 1)) 2)
    simpa using h
  · simp [Fintype.sum_option, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, mvPolynomial_pderiv_ofNat,
      map_ofNat]
    ring

/-- `∂₀(x₀³ − 3x₀x₁²)(0, x₁) = −3x₁²`. -/
theorem timeRestriction_pderiv_none_cubic :
    timeRestriction 1 (pderiv none
      (X none ^ 3 - C 3 * X none * X (some 0) ^ 2 : MvPolynomial (Option (Fin 1)) ℝ)) =
      -(C 3 * X 0 ^ 2) := by
  simp [timeRestriction, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  ring

/-- **The paper's claim that `h̃_{k−1} = ∂₀U(0, x)` is harmonic fails**: for `U = x₀³ − 3x₀x₁²`,
`Δₓh̃₂ = −6`. -/
theorem scalarLaplacian_timeRestriction_cubic_ne_zero :
    scalarLaplacian (timeRestriction 1 (pderiv none
      (X none ^ 3 - C 3 * X none * X (some 0) ^ 2 : MvPolynomial (Option (Fin 1)) ℝ))) ≠ 0 := by
  rw [timeRestriction_pderiv_none_cubic]
  intro h
  have := congrArg (eval fun _ => (1 : ℝ)) h
  simp [scalarLaplacian_apply, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
    mvPolynomial_pderiv_ofNat] at this

/-- **The paper's (4.2) fails**: for `U = x₀³ − 3x₀x₁²` (`m = 1`, `k = 3`),
`h̃₄ = x²h̃₂/(2(2 − m − 2k))` has `Δₓh̃₄ = −(18/5)x₁² ≠ −3x₁² = h̃₂`. -/
theorem scalarLaplacian_printed_correction_cubic_ne :
    scalarLaplacian ((1 / (2 * (2 - (1 : ℝ) - 2 * 3))) • (-(∑ j, X j ^ 2) * timeRestriction 1
        (pderiv none (X none ^ 3 - C 3 * X none * X (some 0) ^ 2 :
          MvPolynomial (Option (Fin 1)) ℝ)))) ≠
      timeRestriction 1 (pderiv none
        (X none ^ 3 - C 3 * X none * X (some 0) ^ 2 : MvPolynomial (Option (Fin 1)) ℝ)) := by
  rw [timeRestriction_pderiv_none_cubic]
  intro h
  have := congrArg (eval fun _ => (1 : ℝ)) h
  simp [scalarLaplacian_apply, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
    mvPolynomial_pderiv_ofNat] at this
  norm_num at this

/-- **The first formula of [BD03, p. 272] fails**: for `u = x₀x₁` (`m = 1`, `k = 2`), the printed
`H̃₃ = ∫₀^{x₀} u(t, x₁) dt + ∂₀u(0, x₁)/(2(1 − 2k))` has `ΔH̃₃ = x₁ ≠ 0`. -/
theorem sum_pderiv_pderiv_printed_potential_ne_zero :
    ∑ v, pderiv v (pderiv v (timePrimitive 1 (X none * X (some 0)) +
      C (1 / (2 * (1 - 2 * 2 : ℝ))) * rename some (timeRestriction 1
        (pderiv none (X none * X (some 0) : MvPolynomial (Option (Fin 1)) ℝ))))) ≠ 0 := by
  have hΔ := (mem_solidHarmonicSubmodule.mp mem_solidHarmonicSubmodule_X_none_mul_X).2
  have hT := sum_pderiv_pderiv_timePrimitive (n := 1) (X none * X (some 0))
  rw [hΔ, map_zero, add_zero] at hT
  simp only [map_add, Finset.sum_add_distrib, hT]
  simp [timeRestriction, Derivation.leibniz, pderiv_X, Fintype.sum_option]

/-- **The corrigendum's (4.9) fails as printed**: with `ṽ_k^{(1)} = ∫₀^{x₀} ∂ₓu dt`,
`w^{(1)} = 2u′` and `w^{(2)} = −∂ₓu′`, the right side of (4.9) is `−ṽ`, and `ṽ ≠ 0` for
`u = x₀x₁` (`m = 1`, `k = 2`). -/
theorem exists_neg_ckSpatialDirac_ne_printed :
    ∃ u ∈ solidHarmonicSubmodule 1 2, ∃ u' : MvPolynomial (Fin 1) ℝ, u'.IsHomogeneous 1 ∧
      scalarLaplacian (-(∑ j, X j ^ 2) * u') = timeRestriction 1 (pderiv none u) ∧
      -ckSpatialDirac (CKPolynomial.ofMvPolynomial
          (timePrimitive 1 u - rename some (-(∑ j, X j ^ 2) * u'))) ≠
        ckTimePrimitive 1 (ckSpatialDirac (CKPolynomial.ofMvPolynomial u)) +
          ckBoundaryLift (polynomialPosition (CliffordPolynomial.ofMvPolynomial ((2 : ℝ) • u'))) +
          ckBoundaryLift (polynomialPosition (polynomialPosition
            (-polynomialDirac (CliffordPolynomial.ofMvPolynomial u')))) := by
  set u : MvPolynomial (Option (Fin 1)) ℝ := X none * X (some 0) with hu
  set u' := fischerCorrection 1 (timeRestriction 1 (pderiv none u)) with hu'
  have hΔ : scalarLaplacian (-(∑ j, X j ^ 2) * u') = timeRestriction 1 (pderiv none u) :=
    scalarLaplacian_fischerRadiusCorrection one_pos _
  refine ⟨u, mem_solidHarmonicSubmodule_X_none_mul_X, u',
    isHomogeneous_fischerCorrection_timeRestriction
      (mem_solidHarmonicSubmodule.mp mem_solidHarmonicSubmodule_X_none_mul_X).1, hΔ, ?_⟩
  have hc := neg_ckSpatialDirac_fischerPotential_eq one_pos hΔ
  set vt := -ckSpatialDirac (CKPolynomial.ofMvPolynomial
    (timePrimitive 1 u - rename some (-(∑ j, X j ^ 2) * u'))) with hvt
  have hsm : ∀ c : ℝ, polynomialPosition (CliffordPolynomial.ofMvPolynomial (c • u')) =
      c • polynomialPosition (CliffordPolynomial.ofMvPolynomial u') := fun c => by
    change polynomialPositionLinearMap (CliffordPolynomial.tmul 1 (c • u')) =
      c • polynomialPositionLinearMap (CliffordPolynomial.tmul 1 u')
    rw [CliffordPolynomial.tmul, TensorProduct.tmul_smul, map_smul]
  have hneg : ∀ f : CliffordPolynomial 1, polynomialPosition (polynomialPosition (-f)) =
      -polynomialPosition (polynomialPosition f) := fun f => by
    change polynomialPositionLinearMap (polynomialPositionLinearMap (-f)) =
      -polynomialPositionLinearMap (polynomialPositionLinearMap f)
    rw [map_neg, map_neg]
  intro h
  rw [hsm, hneg, map_neg, LinearMap.map_smul_of_tower] at h
  rw [hsm, LinearMap.map_smul_of_tower] at hc
  have h0 : vt = 0 := by
    have h2 : (2 : ℝ) • vt = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      rw [hc]
      module
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hsys := ckSpatialDirac_neg_ckSpatialDirac_ckFischerPotential_add (n := 1)
    (U := CKPolynomial.ofMvPolynomial u) one_pos (by
      rw [ckLaplacian_ofMvPolynomial,
        (mem_solidHarmonicSubmodule.mp mem_solidHarmonicSubmodule_X_none_mul_X).2]
      simp [CKPolynomial.ofMvPolynomial])
  rw [ckFischerPotential_ofMvPolynomial, fischerPotential_eq] at hsys
  change ckSpatialDirac vt + _ = 0 at hsys
  rw [h0, ckSpatialDirac_zero, zero_add, CKPolynomial.ofMvPolynomial, ckTimeDerivative_tmul] at hsys
  have := congrArg (ckScalarPart 1) hsys
  rw [← CKPolynomial.ofMvPolynomial, ckScalarPart_ofMvPolynomial, map_zero, hu] at this
  simp [Derivation.leibniz, pderiv_X] at this

/-! ### [BD03, Corrigendum, Remark 4.6]: the plane -/

/-- **[BD03, Corrigendum, Remark 4.6]**: for `m = 1` and a solid harmonic `u` of degree `k ≥ 1` in
`ℝ²`, the conjugate is `ṽ = −e₁∂₁H̃`, and `P = D̄H̃ = u − e₁∂₁H̃` is a homogeneous monogenic
polynomial of degree `k` whose components `a = u`, `b = −∂₁H̃` solve the Cauchy–Riemann system
`∂₀a = ∂₁b`, `∂₁a = −∂₀b`: `a + ib` is holomorphic in `x₀ + ix₁`. -/
theorem fischerPotential_spec_one {k : ℕ} (hk : 1 ≤ k) {u : MvPolynomial (Option (Fin 1)) ℝ}
    (hu : u ∈ solidHarmonicSubmodule 1 k) :
    -ckSpatialDirac (CKPolynomial.ofMvPolynomial (fischerPotential 1 u)) =
        -CKPolynomial.tmul (euclideanCliffordGenerator 0) (pderiv (some 0) (fischerPotential 1 u)) ∧
      ckConjugateDirac (CKPolynomial.ofMvPolynomial (fischerPotential 1 u)) =
        CKPolynomial.ofMvPolynomial u -
          CKPolynomial.tmul (euclideanCliffordGenerator 0) (pderiv (some 0) (fischerPotential 1 u)) ∧
      ckConjugateDirac (CKPolynomial.ofMvPolynomial (fischerPotential 1 u)) ∈
        homogeneousCKSubmodule 1 k ∧
      ckDirac (ckConjugateDirac (CKPolynomial.ofMvPolynomial (fischerPotential 1 u))) = 0 ∧
      pderiv none u = pderiv (some 0) (-pderiv (some 0) (fischerPotential 1 u)) ∧
      pderiv (some 0) u = -pderiv none (-pderiv (some 0) (fischerPotential 1 u)) := by
  have hH := fischerPotential_mem_solidHarmonicSubmodule one_pos hk hu
  obtain ⟨hHk, hHΔ⟩ := mem_solidHarmonicSubmodule.mp hH
  have hD := ckConjugateDirac_ofMvPolynomial (fischerPotential 1 u)
  rw [pderiv_none_fischerPotential, Fin.sum_univ_one] at hD
  refine ⟨?_, hD, ?_, ?_, ?_, ?_⟩
  · rw [ckSpatialDirac_ofMvPolynomial, Fin.sum_univ_one]
  · have h := ckConjugateDirac_ofMvPolynomial (fischerPotential 1 u)
    rw [pderiv_none_fischerPotential] at h
    rw [h]
    refine sub_mem (CKPolynomial.tmul_mem_homogeneous _ (mem_solidHarmonicSubmodule.mp hu).1)
      (Submodule.sum_mem _ fun j _ => CKPolynomial.tmul_mem_homogeneous _ ?_)
    simpa using hHk.pderiv (i := some j)
  · rw [ckDirac_ckConjugateDirac, ckLaplacian_ofMvPolynomial, hHΔ]
    simp [CKPolynomial.ofMvPolynomial]
  · rw [Fintype.sum_option, Fin.sum_univ_one, pderiv_none_fischerPotential] at hHΔ
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hHΔ
  · rw [map_neg, neg_neg, mvPolynomial_pderiv_comm, pderiv_none_fischerPotential]

/-! ### [BD03, §4.3]: the polynomials `V_α` -/

/-- `∂₀u_α(0, x) = 0`. -/
theorem timeRestriction_pderiv_none_rieszScalarClosedForm (k : ℕ) (α : Fin n →₀ ℕ) :
    timeRestriction n (pderiv none (rieszScalarClosedForm k α)) = 0 := by
  rw [← ckBoundaryScalarEval_eq_timeRestriction, pderiv_none_rieszScalarClosedForm, map_neg,
    map_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [ckBoundaryScalarEval_mul, ckBoundaryScalarEval_mul, ckBoundaryScalarEval_X_none_pow_succ,
    mul_zero, zero_mul]

/-- `∫₀^{x₀}` vanishes at `x₀ = 0`. -/
theorem timeRestriction_timePrimitive (p : MvPolynomial (Option (Fin n)) ℝ) :
    timeRestriction n (timePrimitive n p) = 0 := by
  have h := rename_timeRestriction (timePrimitive n p)
  rw [pderiv_none_timePrimitive, sub_self, ← map_zero (rename (R := ℝ) (some : Fin n → Option (Fin n)))] at h
  exact rename_injective _ (Option.some_injective _) h

/-- **[BD03, §4.3, p. 272]**: the potential (4.7)–(4.8) of `u_α`, `|α| = k ≥ 1`, is
`H̃_α = ∫₀^{x₀} u_α(t, x) dt = ∑ₗ x₀^{2l+1}/(2l+1)! (−Δₓ)ˡ x^α`, since `∂₀u_α(0, x) = 0`. -/
theorem fischerPotential_rieszScalarClosedForm {k : ℕ} (α : HomogeneousExponent n k) :
    fischerPotential n (rieszScalarClosedForm k α.1) = timePrimitive n (rieszScalarClosedForm k α.1) ∧
      fischerPotential n (rieszScalarClosedForm k α.1) = rieszPotentialClosedForm k α.1 := by
  have h1 : fischerPotential n (rieszScalarClosedForm k α.1) =
      timePrimitive n (rieszScalarClosedForm k α.1) := by
    rw [fischerPotential_eq, timeRestriction_pderiv_none_rieszScalarClosedForm, map_zero, mul_zero,
      map_zero, sub_zero]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hD0 : pderiv none (rieszPotentialClosedForm k α.1 -
      timePrimitive n (rieszScalarClosedForm k α.1)) = 0 := by
    rw [map_sub, pderiv_none_rieszPotentialClosedForm, pderiv_none_timePrimitive, sub_self]
  obtain ⟨h, hh⟩ := exists_rename_some_eq_of_pderiv_none_eq_zero hD0
  have hR : timeRestriction n (rieszPotentialClosedForm k α.1) = 0 := by
    rw [← ckBoundaryScalarEval_eq_timeRestriction, rieszPotentialClosedForm, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ckBoundaryScalarEval_mul, ckBoundaryScalarEval_mul, ckBoundaryScalarEval_X_none_pow_succ,
      mul_zero, zero_mul]
  have h0 : h = 0 := by
    have := congrArg (timeRestriction n) hh
    rw [← ckBoundaryScalarEval_eq_timeRestriction (rename some h), ckBoundaryScalarEval_rename_some,
      map_sub, hR, timeRestriction_timePrimitive, sub_zero] at this
    exact this
  rw [h0, map_zero, eq_comm, sub_eq_zero] at hh
  exact hh.symm

/-! ### Summaries in the source's form -/

/-- **[BD03, Corrigendum, (4.1)–(4.2)]**: for `n ≥ 1` and `U` homogeneous of degree `k`, there is
exactly one homogeneous `u′` of degree `k − 1` with `Δₓ(x²u′) = ∂₀U(0, x)`. -/
theorem existsUnique_polynomialLaplacian_eq_ckBoundaryEval (hn : 0 < n) {k : ℕ} {U : CKPolynomial n}
    (hU : U ∈ homogeneousCKSubmodule n k) :
    ∃! u : CliffordPolynomial n, u ∈ homogeneousCliffordSubmodule n (k - 1) ∧
      polynomialLaplacian (polynomialPosition (polynomialPosition u)) =
        ckBoundaryEval (ckTimeDerivative U) :=
  existsUnique_cliffordFischerCorrection hn
    (ckBoundaryEval_mem_homogeneous (ckPartialDerivative_mem_homogeneous none hU))

/-- **[BD03, Corrigendum, (4.3)–(4.4)]**: for `n ≥ 1` and `U` homogeneous harmonic of degree
`k ≥ 1`, `H̃ = ∫₀^{x₀} U − x²u′` is homogeneous harmonic of degree `k + 1` with `∂₀H̃ = U`, and
`Ṽ = −∂ₓH̃` is homogeneous harmonic of degree `k`, conjugate to `U` — `∂₀Ṽ + ∂ₓU = 0`,
`∂ₓṼ + ∂₀U = 0` — with `U + Ṽ = D̄H̃` monogenic. -/
theorem ckFischerPotential_spec (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) {U : CKPolynomial n}
    (hU : U ∈ homogeneousCKSubmodule n k) (hΔ : ckLaplacian U = 0) :
    ckFischerPotential n U ∈ homogeneousCKSubmodule n (k + 1) ∧
      ckLaplacian (ckFischerPotential n U) = 0 ∧ ckTimeDerivative (ckFischerPotential n U) = U ∧
      -ckSpatialDirac (ckFischerPotential n U) ∈ homogeneousCKSubmodule n k ∧
      ckLaplacian (-ckSpatialDirac (ckFischerPotential n U)) = 0 ∧
      ckTimeDerivative (-ckSpatialDirac (ckFischerPotential n U)) + ckSpatialDirac U = 0 ∧
      ckSpatialDirac (-ckSpatialDirac (ckFischerPotential n U)) + ckTimeDerivative U = 0 ∧
      U + -ckSpatialDirac (ckFischerPotential n U) = ckConjugateDirac (ckFischerPotential n U) ∧
      ckDirac (U + -ckSpatialDirac (ckFischerPotential n U)) = 0 :=
  ⟨ckFischerPotential_mem_homogeneous hk hU, ckLaplacian_ckFischerPotential hn hΔ,
    ckTimeDerivative_ckFischerPotential U, neg_ckSpatialDirac_ckFischerPotential_mem_homogeneous hk hU,
    ckLaplacian_neg_ckSpatialDirac_ckFischerPotential hn hΔ,
    ckTimeDerivative_neg_ckSpatialDirac_ckFischerPotential_add U,
    ckSpatialDirac_neg_ckSpatialDirac_ckFischerPotential_add hn hΔ,
    add_ckConjugateHarmonic _ U,
    ckDirac_add_ckConjugateHarmonic (scalarLaplacian_fischerRadiusCorrection hn) hΔ⟩

/-- **[BD03, Corrigendum, (4.8)]**: for `n ≥ 1` and the `u′` of (4.2), the real potential is
`H̃ = ∫₀^{x₀} u − x²u′`. -/
theorem fischerPotential_eq_timePrimitive_sub (hn : 0 < n) {u : MvPolynomial (Option (Fin n)) ℝ}
    {u' : MvPolynomial (Fin n) ℝ}
    (hu' : scalarLaplacian (-(∑ j, X j ^ 2) * u') = timeRestriction n (pderiv none u)) :
    fischerPotential n u = timePrimitive n u - rename some (-(∑ j, X j ^ 2) * u') := by
  rw [fischerPotential_eq, eq_fischerCorrection_of_scalarLaplacian hn hu']
  rfl

/-- **[BD03, Theorem 4.3, p. 273]** (with [Del07, (3.5)]): `H̃_α = ∑ₗ x₀^{2l+1}/(2l+1)! (−Δₓ)ˡ x^α`
is a real solid harmonic of degree `k + 1` with `D̄H̃_α = V_α`. -/
theorem rieszPotentialClosedForm_spec {k : ℕ} (α : HomogeneousExponent n k) :
    rieszPotentialClosedForm k α.1 ∈ solidHarmonicSubmodule n (k + 1) ∧
      ckConjugateDirac (CKPolynomial.ofMvPolynomial (rieszPotentialClosedForm k α.1)) =
        ckFueterMonomial 1 α.1 :=
  ⟨rieszPotentialClosedForm_mem_solidHarmonicSubmodule α, ckConjugateDirac_rieszPotentialClosedForm α⟩

/-- The paper's (4.2) fails: some solid harmonic `U` of degree `3` on `ℝ²` has
`Δₓ(x²h̃₂/(2(2 − m − 2k))) ≠ h̃₂`, `h̃₂ = ∂₀U(0, x)`. -/
theorem exists_scalarLaplacian_printed_correction_ne :
    ∃ U ∈ solidHarmonicSubmodule 1 3,
      scalarLaplacian ((1 / (2 * (2 - (1 : ℝ) - 2 * 3))) •
          (-(∑ j, X j ^ 2) * timeRestriction 1 (pderiv none U))) ≠
        timeRestriction 1 (pderiv none U) :=
  ⟨_, mem_solidHarmonicSubmodule_cubic, scalarLaplacian_printed_correction_cubic_ne⟩

/-- The paper's `h̃_{k−1} = ∂₀U(0, x)` need not be harmonic. -/
theorem exists_scalarLaplacian_timeRestriction_ne_zero :
    ∃ U ∈ solidHarmonicSubmodule 1 3, scalarLaplacian (timeRestriction 1 (pderiv none U)) ≠ 0 :=
  ⟨_, mem_solidHarmonicSubmodule_cubic, scalarLaplacian_timeRestriction_cubic_ne_zero⟩

/-- The first formula of [BD03, p. 272] gives a potential that is not harmonic. -/
theorem exists_printed_potential_not_harmonic :
    ∃ u ∈ solidHarmonicSubmodule 1 2,
      ∑ v, pderiv v (pderiv v (timePrimitive 1 u +
        C (1 / (2 * (1 - 2 * 2 : ℝ))) * rename some (timeRestriction 1 (pderiv none u)))) ≠ 0 :=
  ⟨_, mem_solidHarmonicSubmodule_X_none_mul_X, sum_pderiv_pderiv_printed_potential_ne_zero⟩

end CliffordAnalysis
