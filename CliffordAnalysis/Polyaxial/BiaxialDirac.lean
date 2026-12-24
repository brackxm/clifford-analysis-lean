/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.FueterFunkHecke
public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicProductBasis
public import CliffordAnalysis.FunctionTheory.CK.CKGoursat
public import CliffordAnalysis.GeneralizedTaylor.LaurentOrderTerms

/-!
# The Dirac operator on biaxial functions and the Vekua-type system

[PS15, Remark 2]: on `ℝ^{p+q} = ℝᵖ ⊕ ℝ^q`, `X = x + y`, `r = |x|`, `ρ = |y|`, `ω = x/r`,
`ν = y/ρ`, for `Pₖ` homogeneous monogenic of degree `k` in `ℝᵖ`, `Pℓ`
homogeneous monogenic of degree `ℓ` in `ℝ^q`, and `M`, `N` real functions of `(r, ρ)` of class
`C¹` on an open `Ξ` of the quadrant `r, ρ > 0`:

* `smoothDirac_biaxialMul` — `∂[(M + ωνN) Pₖ Pℓ] = ((∂_rM + ∂_ρN + ((2ℓ + q − 1)/ρ) N) ω +
  (∂_ρM − ∂_rN − ((2k + p − 1)/r) N) ν) Pₖ(x) Pℓ(y)` on `Ω = {(x, y) : (r, ρ) ∈ Ξ}`: the function
  is `M Pₖ Pℓ + N (rρ)⁻¹ (xPₖ)(yPℓ)`, the polynomial factors are realized on `ℝ^{p+q}` through
  the block embeddings (`∂(F(x)G(y)) = (∂ₓF)(x) G(y) + F̂(x) (∂_y G)(y)`), and
  `∂ g(r, ρ) = (∂_r g) ω + (∂_ρ g) ν`;
* `vekua_of_smoothDirac_biaxialMul_eq_zero` — **the Vekua-type system**: if the function is
  monogenic on `Ω` and `Pₖ, Pℓ ≠ 0`, then `∂_rM + ∂_ρN = −((2ℓ + q − 1)/ρ) N` and
  `∂_ρM − ∂_rN = ((2k + p − 1)/r) N` on `Ξ`, as `(aω + bν)² = −(a² + b²)` and `Pₖ(x) Pℓ(y) ≠ 0`
  at some point of each product of spheres;
* `exists_vekua_fueterFunkHecke` — **[PS15, Remark 2]**: the functions `Ft[h, Pₖ, Pℓ]` of
  [PS15, Theorem 4] are of this form, `M = A[𝒜]`, `N = −B[ℬ]` (`fueterFunkHecke_eqOn`), with
  `M`, `N` smooth where `r > 0` (differentiation under `∫_{−1}^{1}`), and satisfy the system there.

## Deviations from the source

`vekua_of_smoothDirac_biaxialMul_eq_zero` assumes `p, q ≥ 1`, implicit in the source (`p ≥ 3`,
`q` odd). The system of Remark 2 is stated where `r > 0`, where `∂_r` and `N/r` are defined.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex MeasureTheory
open scoped ContDiff TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

variable {p q : ℕ}

local notation "Lₚ" => polyEmbed (Fin.castAddEmb q)
local notation "Rₚ" => polyEmbed (Fin.natAddEmb p)

private theorem polynomialDirac_polyEmbed_mul (F : CliffordPolynomial p)
    (G : CliffordPolynomial q) :
    polynomialDirac (Lₚ F * Rₚ G) =
      Lₚ (polynomialDirac F) * Rₚ G + Lₚ (polyInvolute p F) * Rₚ (polynomialDirac G) := by
  have hR0 : ∀ i ∈ firstBlock p q, polynomialPartialDerivative i (Rₚ G) = 0 := fun i hi =>
    polynomialPartialDerivative_polyEmbed_of_notMem _
      (notMem_range_natAddEmb_of_mem_firstBlock hi) G
  have hL0 : ∀ j ∈ secondBlock p q, polynomialPartialDerivative j (Lₚ F) = 0 := fun j hj =>
    polynomialPartialDerivative_polyEmbed_of_notMem _
      (notMem_range_castAddEmb_of_mem_secondBlock hj) F
  have h1 : blockDirac (firstBlock p q) (Lₚ F * Rₚ G) =
      blockDirac (firstBlock p q) (Lₚ F) * Rₚ G := by
    rw [blockDirac_apply, blockDirac_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [polynomialPartialDerivative_mul, hR0 i hi, mul_zero, add_zero, cliffordSmul_mul]
  have h2 : blockDirac (secondBlock p q) (Lₚ F * Rₚ G) =
      Lₚ (polyInvolute p F) * blockDirac (secondBlock p q) (Rₚ G) := by
    rw [blockDirac_apply, blockDirac_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [polynomialPartialDerivative_mul, hL0 j hj, zero_mul, zero_add,
      generator_smul_polyEmbed_mul _ (notMem_range_castAddEmb_of_mem_secondBlock hj)]
  rw [polynomialDirac_eq_blockDirac_add firstBlock_disjoint_secondBlock
    firstBlock_union_secondBlock, h1, h2, firstBlock_eq_map, secondBlock_eq_map,
    blockDirac_map_polyEmbed, blockDirac_map_polyEmbed]

private theorem realize_polyInvolute {n : ℕ} (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polyInvolute n P) x =
      CliffordAlgebra.involute (cliffordPolynomialRealize n P x) :=
  cliffordPolynomialRealize_involuteCoeff P x

private theorem realize_polyEmbed_mul (F : CliffordPolynomial p) (G : CliffordPolynomial q)
    (X : EuclideanPoint (p + q)) :
    cliffordPolynomialRealize (p + q) (Lₚ F * Rₚ G) X =
      firstBlockHom p q (cliffordPolynomialRealize p F (firstBlockPart q X)) *
        secondBlockHom p q (cliffordPolynomialRealize q G (secondBlockPart p X)) := by
  rw [cliffordPolynomialRealize_mul, cliffordPolynomialRealize_polyEmbed,
    cliffordPolynomialRealize_polyEmbed]
  rfl

/-- `∂(F(x) G(y)) = (∂ₓF)(x) G(y) + F̂(x) (∂_y G)(y)` for polynomials on the two blocks. -/
private theorem smoothDirac_blockMul (F : CliffordPolynomial p) (G : CliffordPolynomial q)
    (X : EuclideanPoint (p + q)) :
    smoothDirac (fun Y => firstBlockHom p q (cliffordPolynomialRealize p F (firstBlockPart q Y)) *
        secondBlockHom p q (cliffordPolynomialRealize q G (secondBlockPart p Y))) X =
      firstBlockHom p q (cliffordPolynomialRealize p (polynomialDirac F) (firstBlockPart q X)) *
          secondBlockHom p q (cliffordPolynomialRealize q G (secondBlockPart p X)) +
        firstBlockHom p q (CliffordAlgebra.involute
            (cliffordPolynomialRealize p F (firstBlockPart q X))) *
          secondBlockHom p q (cliffordPolynomialRealize q (polynomialDirac G)
            (secondBlockPart p X)) := by
  have e : (fun Y => firstBlockHom p q (cliffordPolynomialRealize p F (firstBlockPart q Y)) *
      secondBlockHom p q (cliffordPolynomialRealize q G (secondBlockPart p Y))) =
      cliffordPolynomialRealize (p + q) (Lₚ F * Rₚ G) := by
    funext Y; rw [realize_polyEmbed_mul]
  rw [e, smoothDirac_cliffordPolynomialRealize, polynomialDirac_polyEmbed_mul, map_add,
    Pi.add_apply, realize_polyEmbed_mul, realize_polyEmbed_mul, realize_polyInvolute]

/-! ## The radii `r = |x|`, `ρ = |y|` -/

/-- `(r, ρ) = (|x|, |y|)`. -/
private def blockRadii (X : EuclideanPoint (p + q)) : Fin 2 → ℝ :=
  radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
    (Real.sqrt (euclideanNormSq (secondBlockPart p X)))

private theorem coordExtend_castAdd_natAdd (a : Fin p) (v : EuclideanPoint q) :
    coordExtend (Fin.natAddEmb p) v (Fin.castAdd q a) = 0 :=
  coordExtend_apply_of_notMem _ v fun ⟨j, hj⟩ => natAdd_ne_castAdd a j hj

private theorem coordExtend_natAdd_castAdd (b : Fin q) (v : EuclideanPoint p) :
    coordExtend (Fin.castAddEmb q) v (Fin.natAdd p b) = 0 :=
  coordExtend_apply_of_notMem _ v fun ⟨i, hi⟩ => natAdd_ne_castAdd i b hi.symm

private theorem firstBlockPart_update_castAdd (X : EuclideanPoint (p + q)) (a : Fin p) (t : ℝ) :
    firstBlockPart q (Function.update X (Fin.castAdd q a) t) =
      Function.update (firstBlockPart q X) a t := by
  funext j
  by_cases h : j = a
  · subst h; simp [firstBlockPart]
  · simp [firstBlockPart, h]

private theorem secondBlockPart_update_castAdd (X : EuclideanPoint (p + q)) (a : Fin p) (t : ℝ) :
    secondBlockPart p (Function.update X (Fin.castAdd q a) t) = secondBlockPart p X := by
  funext j
  simp [secondBlockPart, natAdd_ne_castAdd a j]

private theorem firstBlockPart_update_natAdd (X : EuclideanPoint (p + q)) (b : Fin q) (t : ℝ) :
    firstBlockPart q (Function.update X (Fin.natAdd p b) t) = firstBlockPart q X := by
  funext j
  simp [firstBlockPart, (natAdd_ne_castAdd j b).symm]

private theorem secondBlockPart_update_natAdd (X : EuclideanPoint (p + q)) (b : Fin q) (t : ℝ) :
    secondBlockPart p (Function.update X (Fin.natAdd p b) t) =
      Function.update (secondBlockPart p X) b t := by
  funext j
  by_cases h : j = b
  · subst h; simp [secondBlockPart]
  · simp [secondBlockPart, h]

/-- `t ↦ |x + (t − xₐ)eₐ|` has derivative `xₐ/|x|` at `xₐ`. -/
private theorem hasDerivAt_sqrt_update {n : ℕ} (x : EuclideanPoint n) (a : Fin n)
    (hx : 0 < euclideanNormSq x) :
    HasDerivAt (fun t => Real.sqrt (euclideanNormSq (Function.update x a t)))
      (x a / Real.sqrt (euclideanNormSq x)) (x a) := by
  have h := (hasDerivAt_euclideanNormSq_update x a).sqrt (by
    rw [Function.update_eq_self]; exact hx.ne')
  rw [Function.update_eq_self] at h
  convert h using 1
  have : Real.sqrt (euclideanNormSq x) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  field_simp

/-- **The gradient of `g(r, ρ)`**: `∂ g(r, ρ) = (∂_r g) ω + (∂_ρ g) ν` off `x = 0`, `y = 0`. -/
private theorem smoothDirac_comp_blockRadii {g : (Fin 2 → ℝ) → ℝ} {g' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {X : EuclideanPoint (p + q)} (hg : HasFDerivAt g g' (blockRadii X))
    (hx : 0 < euclideanNormSq (firstBlockPart q X))
    (hy : 0 < euclideanNormSq (secondBlockPart p X)) :
    smoothDirac (fun Y => g (blockRadii Y) • (1 : EuclideanCliffordAlgebra (p + q))) X =
      g' (Pi.single 0 1) • firstBlockUnit q X + g' (Pi.single 1 1) • secondBlockUnit p X := by
  set r := Real.sqrt (euclideanNormSq (firstBlockPart q X))
  set ρ := Real.sqrt (euclideanNormSq (secondBlockPart p X))
  have hv : (fun i => deriv (fun t => g (blockRadii (Function.update X i t))) (X i)) =
      (g' (Pi.single 0 1) * r⁻¹) • coordExtend (Fin.castAddEmb q) (firstBlockPart q X) +
        (g' (Pi.single 1 1) * ρ⁻¹) • coordExtend (Fin.natAddEmb p) (secondBlockPart p X) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · have hc : HasDerivAt (fun t => radialPlanePoint
          (Real.sqrt (euclideanNormSq (Function.update (firstBlockPart q X) a t))) ρ)
          (radialPlanePoint (firstBlockPart q X a / r) 0) (firstBlockPart q X a) := by
        refine hasDerivAt_pi.2 fun j => ?_
        fin_cases j
        · exact hasDerivAt_sqrt_update _ a hx
        · exact hasDerivAt_const _ _
      have h := hg.comp_hasDerivAt_of_eq _ hc (by simp only [Function.update_eq_self]; rfl)
      have e : (fun t => g (blockRadii (Function.update X (Fin.castAdd q a) t))) =
          g ∘ fun t => radialPlanePoint
            (Real.sqrt (euclideanNormSq (Function.update (firstBlockPart q X) a t))) ρ := by
        funext t
        simp only [Function.comp_apply, blockRadii, firstBlockPart_update_castAdd,
          secondBlockPart_update_castAdd, ρ]
      rw [e, show X (Fin.castAdd q a) = firstBlockPart q X a from rfl,
        h.deriv]
      have hs : radialPlanePoint (firstBlockPart q X a / r) 0 =
          (firstBlockPart q X a / r) • (Pi.single 0 1 : Fin 2 → ℝ) := by
        ext j; fin_cases j <;> simp
      rw [hs, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        show Fin.castAdd q a = Fin.castAddEmb q a from rfl, coordExtend_apply_self,
        show Fin.castAddEmb q a = Fin.castAdd q a from rfl, coordExtend_castAdd_natAdd,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    · have hc : HasDerivAt (fun t => radialPlanePoint r
          (Real.sqrt (euclideanNormSq (Function.update (secondBlockPart p X) b t))))
          (radialPlanePoint 0 (secondBlockPart p X b / ρ)) (secondBlockPart p X b) := by
        refine hasDerivAt_pi.2 fun j => ?_
        fin_cases j
        · exact hasDerivAt_const _ _
        · exact hasDerivAt_sqrt_update _ b hy
      have h := hg.comp_hasDerivAt_of_eq _ hc (by simp only [Function.update_eq_self]; rfl)
      have e : (fun t => g (blockRadii (Function.update X (Fin.natAdd p b) t))) =
          g ∘ fun t => radialPlanePoint r
            (Real.sqrt (euclideanNormSq (Function.update (secondBlockPart p X) b t))) := by
        funext t
        simp only [Function.comp_apply, blockRadii, firstBlockPart_update_natAdd,
          secondBlockPart_update_natAdd, r]
      rw [e, show X (Fin.natAdd p b) = secondBlockPart p X b from rfl,
        h.deriv]
      have hs : radialPlanePoint 0 (secondBlockPart p X b / ρ) =
          (secondBlockPart p X b / ρ) • (Pi.single 1 1 : Fin 2 → ℝ) := by
        ext j; fin_cases j <;> simp
      rw [hs, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        show Fin.natAdd p b = Fin.natAddEmb p b from rfl, coordExtend_apply_self,
        show Fin.natAddEmb p b = Fin.natAdd p b from rfl, coordExtend_natAdd_castAdd,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
  rw [smoothDirac_smul_one_eq_ι, hv, map_add, map_smul, map_smul, firstBlockUnit,
    secondBlockUnit, firstBlockHom_ι, secondBlockHom_ι, smul_smul, smul_smul]

private theorem differentiableAt_blockRadii {X : EuclideanPoint (p + q)}
    (hx : 0 < euclideanNormSq (firstBlockPart q X))
    (hy : 0 < euclideanNormSq (secondBlockPart p X)) : DifferentiableAt ℝ blockRadii X := by
  have h1 : Differentiable ℝ fun Y : EuclideanPoint (p + q) =>
      euclideanNormSq (firstBlockPart q Y) := by
    unfold euclideanNormSq firstBlockPart; fun_prop
  have h2 : Differentiable ℝ fun Y : EuclideanPoint (p + q) =>
      euclideanNormSq (secondBlockPart p Y) := by
    unfold euclideanNormSq secondBlockPart; fun_prop
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact (h1 X).sqrt hx.ne'
  · exact (h2 X).sqrt hy.ne'

/-! ## The algebra of `ω` and `ν` -/

/-- `ω² = −1` off `x = 0`. -/
theorem firstBlockUnit_mul_self {X : EuclideanPoint (p + q)}
    (hX : euclideanNormSq (firstBlockPart q X) ≠ 0) :
    firstBlockUnit q X * firstBlockUnit q X = -1 := by
  have h0 := euclideanNormSq_nonneg (firstBlockPart q X)
  have hι : firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) *
      firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) =
        algebraMap ℝ _ (-euclideanNormSq (firstBlockPart q X)) := by
    rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes, euclideanQuadraticForm_eq_neg_sum]
    rfl
  rw [firstBlockUnit, smul_mul_smul_comm, hι, ← mul_inv, Real.mul_self_sqrt h0,
    Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_eq_div, neg_div, div_self hX, neg_one_smul]

/-- `ων = −νω`. -/
theorem firstBlockUnit_mul_secondBlockUnit (X : EuclideanPoint (p + q)) :
    firstBlockUnit q X * secondBlockUnit p X = -(secondBlockUnit p X * firstBlockUnit q X) := by
  rw [firstBlockUnit, secondBlockUnit, firstBlockHom_ι, secondBlockHom_ι, smul_mul_smul_comm,
    smul_mul_smul_comm, ι_firstBlock_mul_ι_secondBlock, smul_neg, mul_comm]

/-- `x = r ω` in the first block. -/
theorem firstBlockHom_ι_eq {X : EuclideanPoint (p + q)}
    (hX : 0 < euclideanNormSq (firstBlockPart q X)) :
    firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) =
      Real.sqrt (euclideanNormSq (firstBlockPart q X)) • firstBlockUnit q X := by
  rw [firstBlockUnit, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hX).ne', one_smul]

/-- `y = ρ ν` in the second block. -/
theorem secondBlockHom_ι_eq {X : EuclideanPoint (p + q)}
    (hX : 0 < euclideanNormSq (secondBlockPart p X)) :
    secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) =
      Real.sqrt (euclideanNormSq (secondBlockPart p X)) • secondBlockUnit p X := by
  rw [secondBlockUnit, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hX).ne', one_smul]

/-- `ν a = â ν` for `a` in the first block, `â` its grade involution. -/
theorem secondBlockUnit_mul_firstBlockHom (a : EuclideanCliffordAlgebra p)
    (X : EuclideanPoint (p + q)) :
    secondBlockUnit p X * firstBlockHom p q a =
      firstBlockHom p q (CliffordAlgebra.involute a) * secondBlockUnit p X := by
  rw [secondBlockUnit, smul_mul_assoc, secondBlockHom_ι, ι_secondBlock_mul_firstBlockHom,
    ← secondBlockHom_ι, mul_smul_comm]

/-- **`(M + ων N) Pₖ Pℓ = M Pₖ Pℓ + N (rρ)⁻¹ (x P̂ₖ)(y Pℓ)`**, `P̂ₖ` the grade involution of `Pₖ`:
`ν Pₖ = P̂ₖ ν`. -/
private theorem biaxialMul_eq_add (M N : ℝ → ℝ → ℝ)
    (Pk : EuclideanPoint p → EuclideanCliffordAlgebra p)
    (Pl : EuclideanPoint q → EuclideanCliffordAlgebra q) (X : EuclideanPoint (p + q)) :
    biaxialMul q M N Pk Pl X =
      M (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
          (Real.sqrt (euclideanNormSq (secondBlockPart p X))) •
          (firstBlockHom p q (Pk (firstBlockPart q X)) *
            secondBlockHom p q (Pl (secondBlockPart p X))) +
        (N (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
            (Real.sqrt (euclideanNormSq (secondBlockPart p X))) *
          ((Real.sqrt (euclideanNormSq (firstBlockPart q X)))⁻¹ *
            (Real.sqrt (euclideanNormSq (secondBlockPart p X)))⁻¹)) •
          (firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X) *
              CliffordAlgebra.involute (Pk (firstBlockPart q X))) *
            secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X) *
              Pl (secondBlockPart p X))) := by
  have hc : secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) *
      firstBlockHom p q (Pk (firstBlockPart q X)) =
        firstBlockHom p q (CliffordAlgebra.involute (Pk (firstBlockPart q X))) *
          secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) := by
    rw [secondBlockHom_ι, ι_secondBlock_mul_firstBlockHom]
  simp only [biaxialMul, firstBlockUnit, secondBlockUnit, map_mul, add_mul, smul_mul_assoc,
    one_mul, mul_smul_comm, smul_smul, mul_assoc]
  rw [← mul_assoc (secondBlockHom p q _) (firstBlockHom p q _), hc]
  congr 2
  · ring
  · simp only [mul_assoc]

private theorem differentiableAt_coords_smul {n : ℕ} {c : EuclideanPoint n → ℝ}
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n} {X : EuclideanPoint n}
    (hc : DifferentiableAt ℝ c X) (hu : DifferentiableAt ℝ (cliffordCoordinates u) X) :
    DifferentiableAt ℝ (cliffordCoordinates fun Y => c Y • u Y) X := by
  have e : cliffordCoordinates (fun Y => c Y • u Y) = fun Y => c Y • cliffordCoordinates u Y := by
    funext Y; simp [cliffordCoordinates, map_smul]
  rw [e]; exact hc.smul hu

/-! ## Products of the two blocks -/

/-- `a ⊗ b ↦ a b`, the product of the two embedded blocks. -/
private def blockMul : EuclideanCliffordAlgebra p ⊗[ℝ] EuclideanCliffordAlgebra q →ₗ[ℝ]
    EuclideanCliffordAlgebra (p + q) :=
  TensorProduct.lift ((LinearMap.mul ℝ _).compl₁₂ (firstBlockHom p q).toLinearMap
    (secondBlockHom p q).toLinearMap)

private theorem blockMul_injective : Function.Injective (blockMul (p := p) (q := q)) := by
  let B := (euclideanCliffordBasis p).tensorProduct (euclideanCliffordBasis q)
  have hinj : Function.Injective fun ST : Finset (Fin p) × Finset (Fin q) =>
      ST.1.map (Fin.castAddEmb q) ∪ ST.2.map (Fin.natAddEmb p) := by
    rintro ⟨S, T⟩ ⟨S', T'⟩ h
    simp only at h
    refine Prod.ext ?_ ?_
    · ext i; rw [← castAdd_mem_union_iff S T, h, castAdd_mem_union_iff]
    · ext j; rw [← natAdd_mem_union_iff S T, h, natAdd_mem_union_iff]
  refine LinearMap.injective_of_linearIndependent (v := B) B.span_eq ?_
  convert (euclideanCliffordBasis (p + q)).linearIndependent.comp _ hinj
  ext1 ⟨S, T⟩
  simp only [Function.comp_apply, B, Module.Basis.tensorProduct_apply, blockMul,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    AlgHom.toLinearMap_apply, cliffordMap_basis_mul_cliffordMap_basis]

/-- **The product of nonzero elements of the two blocks is nonzero.** -/
private theorem firstBlockHom_mul_secondBlockHom_ne_zero {a : EuclideanCliffordAlgebra p}
    {b : EuclideanCliffordAlgebra q} (ha : a ≠ 0) (hb : b ≠ 0) :
    firstBlockHom p q a * secondBlockHom p q b ≠ 0 := by
  intro h
  have h0 : a ⊗ₜ[ℝ] b = 0 := blockMul_injective (by rw [map_zero]; exact h)
  obtain ⟨S, hS⟩ : ∃ S, (euclideanCliffordBasis p).repr a S ≠ 0 := by
    by_contra hc; push Not at hc
    exact ha ((euclideanCliffordBasis p).repr.map_eq_zero_iff.1 (Finsupp.ext hc))
  obtain ⟨T, hT⟩ : ∃ T, (euclideanCliffordBasis q).repr b T ≠ 0 := by
    by_contra hc; push Not at hc
    exact hb ((euclideanCliffordBasis q).repr.map_eq_zero_iff.1 (Finsupp.ext hc))
  have := Module.Basis.tensorProduct_repr_tmul_apply (euclideanCliffordBasis p)
    (euclideanCliffordBasis q) a b S T
  rw [h0, map_zero, Finsupp.zero_apply, smul_eq_mul] at this
  exact mul_ne_zero hT hS this.symm

/-! ## The Dirac operator on `(M + ωνN) Pₖ Pℓ` -/

/-- **The Dirac operator on `(M(r, ρ) + ων N(r, ρ)) Pₖ(x) Pℓ(y)`** ([PS15, Remark 2]): for `M`,
`N` of class `C¹` on an open `Ξ` of the quadrant `r, ρ > 0`, `Pₖ` homogeneous monogenic of degree
`k` in `ℝᵖ` and `Pℓ` homogeneous monogenic of degree `ℓ` in `ℝ^q`, at
`X = x + y ∈ Ω`, `r = |x|`, `ρ = |y|`,
`∂[(M + ωνN) Pₖ Pℓ] = ((∂_rM + ∂_ρN + ((2ℓ + q − 1)/ρ) N) ω +
(∂_ρM − ∂_rN − ((2k + p − 1)/r) N) ν) Pₖ(x) Pℓ(y)`. -/
theorem smoothDirac_biaxialMul {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {M N : ℝ → ℝ → ℝ}
    (hM : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => M (s 0) (s 1)) Ξ)
    (hN : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => N (s 0) (s 1)) Ξ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    {X : EuclideanPoint (p + q)} (hX : X ∈ biaxialDomain p q Ξ) {r ρ : ℝ}
    (hr : Real.sqrt (euclideanNormSq (firstBlockPart q X)) = r)
    (hρ : Real.sqrt (euclideanNormSq (secondBlockPart p X)) = ρ) :
    smoothDirac (biaxialMul q M N (cliffordPolynomialRealize p Pk)
        (cliffordPolynomialRealize q Pl)) X =
      ((coordDeriv 0 (fun s => M (s 0) (s 1)) (radialPlanePoint r ρ) +
            coordDeriv 1 (fun s => N (s 0) (s 1)) (radialPlanePoint r ρ) +
            (2 * ℓ + q - 1) / ρ * N r ρ) • firstBlockUnit q X +
          (coordDeriv 1 (fun s => M (s 0) (s 1)) (radialPlanePoint r ρ) -
            coordDeriv 0 (fun s => N (s 0) (s 1)) (radialPlanePoint r ρ) -
            (2 * k + p - 1) / r * N r ρ) • secondBlockUnit p X) *
        firstBlockHom p q (cliffordPolynomialRealize p Pk (firstBlockPart q X)) *
        secondBlockHom p q (cliffordPolynomialRealize q Pl (secondBlockPart p X)) := by
  have hXΞ : blockRadii X ∈ Ξ := hX
  obtain ⟨hr0, hρ0⟩ := hpos _ hXΞ
  have hx : 0 < euclideanNormSq (firstBlockPart q X) := Real.sqrt_pos.1 hr0
  have hy : 0 < euclideanNormSq (secondBlockPart p X) := Real.sqrt_pos.1 hρ0
  have hR : blockRadii X = radialPlanePoint r ρ := by rw [← hr, ← hρ]; rfl
  obtain ⟨hPkh, hPkD⟩ := (mem_homogeneousMonogenicSubmodule Pk).1 hPk
  obtain ⟨hPkhα, hPkDα⟩ := (mem_homogeneousMonogenicSubmodule (polyInvolute p Pk)).1
    (involuteCoeff_mem_homogeneousMonogenicSubmodule hPk)
  obtain ⟨hPlh, hPlD⟩ := (mem_homogeneousMonogenicSubmodule Pl).1 hPl
  -- the radial factors
  have hMd : HasFDerivAt (fun s : Fin 2 → ℝ => M (s 0) (s 1))
      (fderiv ℝ (fun s : Fin 2 → ℝ => M (s 0) (s 1)) (blockRadii X)) (blockRadii X) :=
    ((hM.contDiffAt (hΞ.mem_nhds hXΞ)).differentiableAt one_ne_zero).hasFDerivAt
  have hNd : HasFDerivAt (fun s : Fin 2 → ℝ => N (s 0) (s 1))
      (fderiv ℝ (fun s : Fin 2 → ℝ => N (s 0) (s 1)) (blockRadii X)) (blockRadii X) :=
    ((hN.contDiffAt (hΞ.mem_nhds hXΞ)).differentiableAt one_ne_zero).hasFDerivAt
  have hNd' : HasFDerivAt (fun s : Fin 2 → ℝ => N (s 0) (s 1) * ((s 0)⁻¹ * (s 1)⁻¹)) _
      (blockRadii X) := hNd.mul
    (((hasFDerivAt_inv hr0.ne').comp (blockRadii X) (hasFDerivAt_apply 0 (blockRadii X))).mul
      ((hasFDerivAt_inv hρ0.ne').comp (blockRadii X) (hasFDerivAt_apply 1 (blockRadii X))))
  have hbR := differentiableAt_blockRadii hx hy
  have hcM : DifferentiableAt ℝ (fun Y => M (blockRadii Y 0) (blockRadii Y 1)) X :=
    hMd.differentiableAt.comp X hbR
  have hcN : DifferentiableAt ℝ (fun Y => N (blockRadii Y 0) (blockRadii Y 1) *
      ((blockRadii Y 0)⁻¹ * (blockRadii Y 1)⁻¹)) X := hNd'.differentiableAt.comp X hbR
  -- the polynomial factors
  have hA : (fun Y => firstBlockHom p q (cliffordPolynomialRealize p Pk (firstBlockPart q Y)) *
      secondBlockHom p q (cliffordPolynomialRealize q Pl (secondBlockPart p Y))) =
      cliffordPolynomialRealize (p + q) (Lₚ Pk * Rₚ Pl) := by
    funext Y; rw [realize_polyEmbed_mul]
  have hB : (fun Y => firstBlockHom p q (cliffordPolynomialRealize p
      (polynomialPosition (polyInvolute p Pk)) (firstBlockPart q Y)) *
        secondBlockHom p q (cliffordPolynomialRealize q
          (polynomialPosition Pl) (secondBlockPart p Y))) =
      cliffordPolynomialRealize (p + q)
        (Lₚ (polynomialPosition (polyInvolute p Pk)) * Rₚ (polynomialPosition Pl)) := by
    funext Y; rw [realize_polyEmbed_mul]
  have hAd : DifferentiableAt ℝ (cliffordCoordinates fun Y =>
      firstBlockHom p q (cliffordPolynomialRealize p Pk (firstBlockPart q Y)) *
        secondBlockHom p q (cliffordPolynomialRealize q Pl (secondBlockPart p Y))) X := by
    rw [hA]; exact (cliffordPolynomialRealize_smooth _).differentiable (by simp) X
  have hBd : DifferentiableAt ℝ (cliffordCoordinates fun Y =>
      firstBlockHom p q (cliffordPolynomialRealize p (polynomialPosition (polyInvolute p Pk))
        (firstBlockPart q Y)) * secondBlockHom p q (cliffordPolynomialRealize q
          (polynomialPosition Pl) (secondBlockPart p Y))) X := by
    rw [hB]; exact (cliffordPolynomialRealize_smooth _).differentiable (by simp) X
  have hF : biaxialMul q M N (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) =
      fun Y => (fun Y => (fun s : Fin 2 → ℝ => M (s 0) (s 1)) (blockRadii Y)) Y •
        (firstBlockHom p q (cliffordPolynomialRealize p Pk (firstBlockPart q Y)) *
          secondBlockHom p q (cliffordPolynomialRealize q Pl (secondBlockPart p Y))) +
        (fun Y => (fun s : Fin 2 → ℝ => N (s 0) (s 1) * ((s 0)⁻¹ * (s 1)⁻¹)) (blockRadii Y)) Y •
        (firstBlockHom p q (cliffordPolynomialRealize p (polynomialPosition (polyInvolute p Pk))
          (firstBlockPart q Y)) * secondBlockHom p q (cliffordPolynomialRealize q
            (polynomialPosition Pl) (secondBlockPart p Y))) := by
    funext Y
    rw [biaxialMul_eq_add, cliffordPolynomialRealize_polynomialPosition,
      cliffordPolynomialRealize_polynomialPosition]
    simp only [smoothPosition, realize_polyInvolute]
    rfl
  have e1 := smoothDirac_add_apply (differentiableAt_coords_smul hcM hAd)
    (differentiableAt_coords_smul hcN hBd)
  have h1 := smoothDirac_smul_apply hcM hAd
  have h2 := smoothDirac_smul_apply hcN hBd
  have h3 := smoothDirac_comp_blockRadii hMd hx hy
  have h4 := smoothDirac_comp_blockRadii hNd' hx hy
  rw [hF]
  beta_reduce at e1 h1 h2 h3 h4 ⊢
  rw [e1, h1, h2, h3, h4, smoothDirac_blockMul, smoothDirac_blockMul]
  -- the algebra
  have hPkD' : polynomialDirac Pk = 0 := hPkD
  have hPlD' : polynomialDirac Pl = 0 := hPlD
  rw [hPkD', hPlD', polynomialDirac_polynomialPosition_of_homogeneous_monogenic hPkhα hPkDα,
    polynomialDirac_polynomialPosition_of_homogeneous_monogenic hPlh hPlD,
    cliffordPolynomialRealize_polynomialPosition, cliffordPolynomialRealize_polynomialPosition]
  simp only [smoothPosition, map_zero, Pi.zero_apply, map_neg, Pi.neg_apply, map_nsmul,
    Pi.smul_apply, map_mul, CliffordAlgebra.involute_ι, realize_polyInvolute,
    CliffordAlgebra.involute_involute, zero_mul, mul_zero, add_zero, smul_zero]
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, hR]
  rw [firstBlockHom_ι_eq hx, secondBlockHom_ι_eq hy, hr, hρ]
  set w := firstBlockUnit q X
  set v := secondBlockUnit p X
  set A := firstBlockHom p q (cliffordPolynomialRealize p Pk (firstBlockPart q X))
  set A' := firstBlockHom p q
    (CliffordAlgebra.involute (cliffordPolynomialRealize p Pk (firstBlockPart q X)))
  set B := secondBlockHom p q (cliffordPolynomialRealize q Pl (secondBlockPart p X))
  have hvA : v * A = A' * v := secondBlockUnit_mul_firstBlockHom _ X
  have hww : w * w = -1 := firstBlockUnit_mul_self hx.ne'
  have hvv : v * v = -1 := secondBlockUnit_mul_self hy.ne'
  have hwv : w * v = -(v * w) := firstBlockUnit_mul_secondBlockUnit X
  have q1 : ∀ Z, A' * (v * Z) = v * (A * Z) := fun Z => by rw [← mul_assoc, ← hvA, mul_assoc]
  have q2 : ∀ Z, w * (w * Z) = -Z := fun Z => by rw [← mul_assoc, hww, neg_one_mul]
  have q3 : ∀ Z, v * (v * Z) = -Z := fun Z => by rw [← mul_assoc, hvv, neg_one_mul]
  have q4 : ∀ Z, v * (w * Z) = -(w * (v * Z)) := fun Z => by
    rw [← mul_assoc, ← mul_assoc, hwv, neg_mul, neg_neg]
  simp only [add_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_add,
    smul_neg, mul_assoc, q1, q2, q3, q4, neg_neg]
  simp only [coordDeriv, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.proj_apply, Function.comp_apply, Pi.single_eq_same,
    radialPlanePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.single_eq_of_ne (zero_ne_one' (Fin 2)), Pi.single_eq_of_ne (zero_ne_one' (Fin 2)).symm,
    smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hr' : r ≠ 0 := by rw [← hr]; exact (Real.sqrt_pos.2 hx).ne'
  have hρ' : ρ ≠ 0 := by rw [← hρ]; exact (Real.sqrt_pos.2 hy).ne'
  match_scalars <;> field_simp <;> ring

/-! ## The Dirac operator on `(ω C + ν D) Pₖ Pℓ` -/

/-- **`(ω C(r, ρ) + ν D(r, ρ)) Pₖ(x) Pℓ(y)`**, the odd biaxial functions of [PSS17, Remark 2]. -/
def biaxialOddMul (q : ℕ) (C D : ℝ → ℝ → ℝ) (Pk : EuclideanPoint p → EuclideanCliffordAlgebra p)
    (Pl : EuclideanPoint q → EuclideanCliffordAlgebra q) (X : EuclideanPoint (p + q)) :
    EuclideanCliffordAlgebra (p + q) :=
  (C (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))) • firstBlockUnit q X +
    D (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))) • secondBlockUnit p X) *
    firstBlockHom p q (Pk (firstBlockPart q X)) * secondBlockHom p q (Pl (secondBlockPart p X))

/-- **`(ωC + νD) Pₖ Pℓ = C r⁻¹ (x Pₖ) Pℓ + D ρ⁻¹ P̂ₖ (y Pℓ)`**. -/
private theorem biaxialOddMul_eq_add (C D : ℝ → ℝ → ℝ)
    (Pk : EuclideanPoint p → EuclideanCliffordAlgebra p)
    (Pl : EuclideanPoint q → EuclideanCliffordAlgebra q) (X : EuclideanPoint (p + q)) :
    biaxialOddMul q C D Pk Pl X =
      (C (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
          (Real.sqrt (euclideanNormSq (secondBlockPart p X))) *
          (Real.sqrt (euclideanNormSq (firstBlockPart q X)))⁻¹) •
          (firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X) *
              Pk (firstBlockPart q X)) * secondBlockHom p q (Pl (secondBlockPart p X))) +
        (D (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
            (Real.sqrt (euclideanNormSq (secondBlockPart p X))) *
          (Real.sqrt (euclideanNormSq (secondBlockPart p X)))⁻¹) •
          (firstBlockHom p q (CliffordAlgebra.involute (Pk (firstBlockPart q X))) *
            secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X) *
              Pl (secondBlockPart p X))) := by
  have hc : secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) *
      firstBlockHom p q (Pk (firstBlockPart q X)) =
        firstBlockHom p q (CliffordAlgebra.involute (Pk (firstBlockPart q X))) *
          secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) := by
    rw [secondBlockHom_ι, ι_secondBlock_mul_firstBlockHom]
  simp only [biaxialOddMul, firstBlockUnit, secondBlockUnit, map_mul, add_mul, smul_mul_assoc,
    smul_smul, mul_assoc]
  rw [← mul_assoc (secondBlockHom p q _) (firstBlockHom p q _), hc]
  congr 2
  simp only [mul_assoc]

/-- **The Dirac operator on `(ω C(r, ρ) + ν D(r, ρ)) Pₖ(x) Pℓ(y)`** ([PSS17, Remark 2]): for `C`,
`D` of class `C¹` on an open `Ξ` of the quadrant `r, ρ > 0`, `Pₖ`, `Pℓ` homogeneous monogenic
of degrees `k`, `ℓ`, at `X = x + y ∈ Ω`,
`∂[(ωC + νD) Pₖ Pℓ] = (−(∂_rC + ((2k + p − 1)/r) C + ∂_ρD + ((2ℓ + q − 1)/ρ) D) +
ων (∂_rD − ∂_ρC)) Pₖ(x) Pℓ(y)`. -/
theorem smoothDirac_biaxialOddMul {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {C D : ℝ → ℝ → ℝ}
    (hC : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => C (s 0) (s 1)) Ξ)
    (hD : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => D (s 0) (s 1)) Ξ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    {X : EuclideanPoint (p + q)} (hX : X ∈ biaxialDomain p q Ξ) {r ρ : ℝ}
    (hr : Real.sqrt (euclideanNormSq (firstBlockPart q X)) = r)
    (hρ : Real.sqrt (euclideanNormSq (secondBlockPart p X)) = ρ) :
    smoothDirac (biaxialOddMul q C D (cliffordPolynomialRealize p Pk)
        (cliffordPolynomialRealize q Pl)) X =
      ((-(coordDeriv 0 (fun s => C (s 0) (s 1)) (radialPlanePoint r ρ) +
            (2 * k + p - 1) / r * C r ρ + coordDeriv 1 (fun s => D (s 0) (s 1))
              (radialPlanePoint r ρ) + (2 * ℓ + q - 1) / ρ * D r ρ)) • 1 +
          (coordDeriv 0 (fun s => D (s 0) (s 1)) (radialPlanePoint r ρ) -
            coordDeriv 1 (fun s => C (s 0) (s 1)) (radialPlanePoint r ρ)) •
            (firstBlockUnit q X * secondBlockUnit p X)) *
        firstBlockHom p q (cliffordPolynomialRealize p Pk (firstBlockPart q X)) *
        secondBlockHom p q (cliffordPolynomialRealize q Pl (secondBlockPart p X)) := by
  have hXΞ : blockRadii X ∈ Ξ := hX
  obtain ⟨hr0, hρ0⟩ := hpos _ hXΞ
  have hx : 0 < euclideanNormSq (firstBlockPart q X) := Real.sqrt_pos.1 hr0
  have hy : 0 < euclideanNormSq (secondBlockPart p X) := Real.sqrt_pos.1 hρ0
  have hR : blockRadii X = radialPlanePoint r ρ := by rw [← hr, ← hρ]; rfl
  obtain ⟨hPkh, hPkD⟩ := (mem_homogeneousMonogenicSubmodule Pk).1 hPk
  obtain ⟨hPkhα, hPkDα⟩ := (mem_homogeneousMonogenicSubmodule (polyInvolute p Pk)).1
    (involuteCoeff_mem_homogeneousMonogenicSubmodule hPk)
  obtain ⟨hPlh, hPlD⟩ := (mem_homogeneousMonogenicSubmodule Pl).1 hPl
  -- the radial factors
  have hCd : HasFDerivAt (fun s : Fin 2 → ℝ => C (s 0) (s 1))
      (fderiv ℝ (fun s : Fin 2 → ℝ => C (s 0) (s 1)) (blockRadii X)) (blockRadii X) :=
    ((hC.contDiffAt (hΞ.mem_nhds hXΞ)).differentiableAt one_ne_zero).hasFDerivAt
  have hDd : HasFDerivAt (fun s : Fin 2 → ℝ => D (s 0) (s 1))
      (fderiv ℝ (fun s : Fin 2 → ℝ => D (s 0) (s 1)) (blockRadii X)) (blockRadii X) :=
    ((hD.contDiffAt (hΞ.mem_nhds hXΞ)).differentiableAt one_ne_zero).hasFDerivAt
  have hCd' : HasFDerivAt (fun s : Fin 2 → ℝ => C (s 0) (s 1) * (s 0)⁻¹) _ (blockRadii X) :=
    hCd.mul ((hasFDerivAt_inv hr0.ne').comp (blockRadii X) (hasFDerivAt_apply 0 (blockRadii X)))
  have hDd' : HasFDerivAt (fun s : Fin 2 → ℝ => D (s 0) (s 1) * (s 1)⁻¹) _ (blockRadii X) :=
    hDd.mul ((hasFDerivAt_inv hρ0.ne').comp (blockRadii X) (hasFDerivAt_apply 1 (blockRadii X)))
  have hbR := differentiableAt_blockRadii hx hy
  have hcC : DifferentiableAt ℝ (fun Y => C (blockRadii Y 0) (blockRadii Y 1) *
      (blockRadii Y 0)⁻¹) X := hCd'.differentiableAt.comp X hbR
  have hcD : DifferentiableAt ℝ (fun Y => D (blockRadii Y 0) (blockRadii Y 1) *
      (blockRadii Y 1)⁻¹) X := hDd'.differentiableAt.comp X hbR
  -- the polynomial factors
  have hA : (fun Y => firstBlockHom p q (cliffordPolynomialRealize p (polynomialPosition Pk)
      (firstBlockPart q Y)) * secondBlockHom p q (cliffordPolynomialRealize q Pl
        (secondBlockPart p Y))) =
      cliffordPolynomialRealize (p + q) (Lₚ (polynomialPosition Pk) * Rₚ Pl) := by
    funext Y; rw [realize_polyEmbed_mul]
  have hB : (fun Y => firstBlockHom p q (cliffordPolynomialRealize p (polyInvolute p Pk)
      (firstBlockPart q Y)) * secondBlockHom p q (cliffordPolynomialRealize q
        (polynomialPosition Pl) (secondBlockPart p Y))) =
      cliffordPolynomialRealize (p + q) (Lₚ (polyInvolute p Pk) * Rₚ (polynomialPosition Pl)) := by
    funext Y; rw [realize_polyEmbed_mul]
  have hAd : DifferentiableAt ℝ (cliffordCoordinates fun Y =>
      firstBlockHom p q (cliffordPolynomialRealize p (polynomialPosition Pk)
        (firstBlockPart q Y)) * secondBlockHom p q (cliffordPolynomialRealize q Pl
          (secondBlockPart p Y))) X := by
    rw [hA]; exact (cliffordPolynomialRealize_smooth _).differentiable (by simp) X
  have hBd : DifferentiableAt ℝ (cliffordCoordinates fun Y =>
      firstBlockHom p q (cliffordPolynomialRealize p (polyInvolute p Pk)
        (firstBlockPart q Y)) * secondBlockHom p q (cliffordPolynomialRealize q
          (polynomialPosition Pl) (secondBlockPart p Y))) X := by
    rw [hB]; exact (cliffordPolynomialRealize_smooth _).differentiable (by simp) X
  have hF : biaxialOddMul q C D (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) =
      fun Y => (fun Y => (fun s : Fin 2 → ℝ => C (s 0) (s 1) * (s 0)⁻¹) (blockRadii Y)) Y •
        (firstBlockHom p q (cliffordPolynomialRealize p (polynomialPosition Pk)
          (firstBlockPart q Y)) * secondBlockHom p q (cliffordPolynomialRealize q Pl
            (secondBlockPart p Y))) +
        (fun Y => (fun s : Fin 2 → ℝ => D (s 0) (s 1) * (s 1)⁻¹) (blockRadii Y)) Y •
        (firstBlockHom p q (cliffordPolynomialRealize p (polyInvolute p Pk)
          (firstBlockPart q Y)) * secondBlockHom p q (cliffordPolynomialRealize q
            (polynomialPosition Pl) (secondBlockPart p Y))) := by
    funext Y
    rw [biaxialOddMul_eq_add, cliffordPolynomialRealize_polynomialPosition,
      cliffordPolynomialRealize_polynomialPosition]
    simp only [smoothPosition, realize_polyInvolute]
    rfl
  have e1 := smoothDirac_add_apply (differentiableAt_coords_smul hcC hAd)
    (differentiableAt_coords_smul hcD hBd)
  have h1 := smoothDirac_smul_apply hcC hAd
  have h2 := smoothDirac_smul_apply hcD hBd
  have h3 := smoothDirac_comp_blockRadii hCd' hx hy
  have h4 := smoothDirac_comp_blockRadii hDd' hx hy
  rw [hF]
  beta_reduce at e1 h1 h2 h3 h4 ⊢
  rw [e1, h1, h2, h3, h4, smoothDirac_blockMul, smoothDirac_blockMul]
  -- the algebra
  have hPlD' : polynomialDirac Pl = 0 := hPlD
  have hPkDα' : polynomialDirac (polyInvolute p Pk) = 0 := hPkDα
  rw [hPlD', hPkDα', polynomialDirac_polynomialPosition_of_homogeneous_monogenic hPkh hPkD,
    polynomialDirac_polynomialPosition_of_homogeneous_monogenic hPlh hPlD,
    cliffordPolynomialRealize_polynomialPosition, cliffordPolynomialRealize_polynomialPosition]
  simp only [smoothPosition, map_zero, Pi.zero_apply, map_neg, Pi.neg_apply, map_nsmul,
    Pi.smul_apply, map_mul, CliffordAlgebra.involute_ι, realize_polyInvolute,
    CliffordAlgebra.involute_involute, zero_mul, mul_zero, add_zero, zero_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, hR]
  rw [firstBlockHom_ι_eq hx, secondBlockHom_ι_eq hy, hr, hρ]
  set w := firstBlockUnit q X
  set v := secondBlockUnit p X
  set A := firstBlockHom p q (cliffordPolynomialRealize p Pk (firstBlockPart q X))
  set A' := firstBlockHom p q
    (CliffordAlgebra.involute (cliffordPolynomialRealize p Pk (firstBlockPart q X)))
  set B := secondBlockHom p q (cliffordPolynomialRealize q Pl (secondBlockPart p X))
  have hvA : v * A = A' * v := secondBlockUnit_mul_firstBlockHom _ X
  have hww : w * w = -1 := firstBlockUnit_mul_self hx.ne'
  have hvv : v * v = -1 := secondBlockUnit_mul_self hy.ne'
  have hwv : w * v = -(v * w) := firstBlockUnit_mul_secondBlockUnit X
  have q1 : ∀ Z, A' * (v * Z) = v * (A * Z) := fun Z => by rw [← mul_assoc, ← hvA, mul_assoc]
  have q2 : ∀ Z, w * (w * Z) = -Z := fun Z => by rw [← mul_assoc, hww, neg_one_mul]
  have q3 : ∀ Z, v * (v * Z) = -Z := fun Z => by rw [← mul_assoc, hvv, neg_one_mul]
  have q4 : ∀ Z, v * (w * Z) = -(w * (v * Z)) := fun Z => by
    rw [← mul_assoc, ← mul_assoc, hwv, neg_mul, neg_neg]
  simp only [add_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_add,
    smul_neg, mul_assoc, q1, q2, q3, q4, one_mul]
  simp only [coordDeriv, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    radialPlanePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.single_eq_of_ne (zero_ne_one' (Fin 2)), Pi.single_eq_of_ne (zero_ne_one' (Fin 2)).symm,
    smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hr' : r ≠ 0 := by rw [← hr]; exact (Real.sqrt_pos.2 hx).ne'
  have hρ' : ρ ≠ 0 := by rw [← hρ]; exact (Real.sqrt_pos.2 hy).ne'
  match_scalars <;> field_simp <;> ring

private theorem blockParts_append (x : EuclideanPoint p) (y : EuclideanPoint q) :
    firstBlockPart q (Fin.append x y : EuclideanPoint (p + q)) = x ∧
      secondBlockPart p (Fin.append x y : EuclideanPoint (p + q)) = y := by
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩ <;> simp [firstBlockPart, secondBlockPart]

/-- `(aω + bν) c = 0` with `c ≠ 0` forces `a = b = 0`: `(aω + bν)² = −(a² + b²)`. -/
private theorem eq_zero_of_smul_add_smul_mul_eq_zero {X : EuclideanPoint (p + q)}
    (hx : 0 < euclideanNormSq (firstBlockPart q X))
    (hy : 0 < euclideanNormSq (secondBlockPart p X)) {a b : ℝ}
    {c : EuclideanCliffordAlgebra (p + q)} (hc : c ≠ 0)
    (h : (a • firstBlockUnit q X + b • secondBlockUnit p X) * c = 0) : a = 0 ∧ b = 0 := by
  set w := firstBlockUnit q X
  set v := secondBlockUnit p X
  have hww : w * w = -1 := firstBlockUnit_mul_self hx.ne'
  have hvv : v * v = -1 := secondBlockUnit_mul_self hy.ne'
  have hwv : w * v = -(v * w) := firstBlockUnit_mul_secondBlockUnit X
  have key : (a • w + b • v) * (a • w + b • v) =
      (-(a ^ 2 + b ^ 2)) • (1 : EuclideanCliffordAlgebra (p + q)) := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, hww, hvv, hwv]
    module
  have h2 : (-(a ^ 2 + b ^ 2)) • c = 0 := by
    rw [← one_mul c, ← smul_mul_assoc, ← key, mul_assoc, h, mul_zero]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  · exact absurd h3 hc

/-- **The Vekua-type system** [PS15, Remark 2]: if `(M(r, ρ) + ων N(r, ρ)) Pₖ(x) Pℓ(y)` is
monogenic on `Ω`, for `M`, `N` of class `C¹` on an open `Ξ` of the quadrant `r, ρ > 0` and
`Pₖ ≠ 0`, `Pℓ ≠ 0` as in `smoothDirac_biaxialMul`, then on `Ξ`
`∂_rM + ∂_ρN = −((2ℓ + q − 1)/ρ) N` and `∂_ρM − ∂_rN = ((2k + p − 1)/r) N`. -/
theorem vekua_of_smoothDirac_biaxialMul_eq_zero (hp : 0 < p) (hq : 0 < q)
    {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {M N : ℝ → ℝ → ℝ}
    (hM : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => M (s 0) (s 1)) Ξ)
    (hN : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => N (s 0) (s 1)) Ξ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k) (hPk0 : Pk ≠ 0)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) (hPl0 : Pl ≠ 0)
    (hmono : ∀ X ∈ biaxialDomain p q Ξ, smoothDirac (biaxialMul q M N
      (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)) X = 0) :
    ∀ s ∈ Ξ, coordDeriv 0 (fun s => M (s 0) (s 1)) s + coordDeriv 1 (fun s => N (s 0) (s 1)) s =
        -((2 * ℓ + q - 1) / s 1 * N (s 0) (s 1)) ∧
      coordDeriv 1 (fun s => M (s 0) (s 1)) s - coordDeriv 0 (fun s => N (s 0) (s 1)) s =
        (2 * k + p - 1) / s 0 * N (s 0) (s 1) := by
  intro s hs
  obtain ⟨hs0, hs1⟩ := hpos s hs
  obtain ⟨x, hx, hPx⟩ := exists_euclideanNormSq_eq_realize_ne_zero hp
    ((mem_homogeneousMonogenicSubmodule _).1 hPk).1 hPk0 hs0
  obtain ⟨y, hy, hPy⟩ := exists_euclideanNormSq_eq_realize_ne_zero hq
    ((mem_homogeneousMonogenicSubmodule _).1 hPl).1 hPl0 hs1
  set X : EuclideanPoint (p + q) := Fin.append x y
  obtain ⟨hXx, hXy⟩ := blockParts_append x y
  have hr : Real.sqrt (euclideanNormSq (firstBlockPart q X)) = s 0 := by
    rw [hXx, hx, Real.sqrt_sq hs0.le]
  have hρ : Real.sqrt (euclideanNormSq (secondBlockPart p X)) = s 1 := by
    rw [hXy, hy, Real.sqrt_sq hs1.le]
  have hss : radialPlanePoint (s 0) (s 1) = s := by ext i; fin_cases i <;> rfl
  have hX : X ∈ biaxialDomain p q Ξ := by
    show radialPlanePoint _ _ ∈ Ξ
    rw [hr, hρ, hss]; exact hs
  have e := hmono X hX
  rw [smoothDirac_biaxialMul hΞ hpos hM hN hPk hPl hX hr hρ, hss, mul_assoc] at e
  have hx0 : 0 < euclideanNormSq (firstBlockPart q X) := by
    rw [hXx, hx]; positivity
  have hy0 : 0 < euclideanNormSq (secondBlockPart p X) := by
    rw [hXy, hy]; positivity
  have hc := firstBlockHom_mul_secondBlockHom_ne_zero (p := p) (q := q) hPx hPy
  rw [hXx, hXy] at e
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_add_smul_mul_eq_zero hx0 hy0 hc e
  constructor <;> linarith


/-- `(a + b ων) c = 0` with `c ≠ 0` forces `a = b = 0`: `(a + bων)(a − bων) = a² + b²`. -/
private theorem eq_zero_of_smul_one_add_smul_mul_eq_zero {X : EuclideanPoint (p + q)}
    (hx : 0 < euclideanNormSq (firstBlockPart q X))
    (hy : 0 < euclideanNormSq (secondBlockPart p X)) {a b : ℝ}
    {c : EuclideanCliffordAlgebra (p + q)} (hc : c ≠ 0)
    (h : (a • (1 : EuclideanCliffordAlgebra (p + q)) +
      b • (firstBlockUnit q X * secondBlockUnit p X)) * c = 0) : a = 0 ∧ b = 0 := by
  set w := firstBlockUnit q X
  set v := secondBlockUnit p X
  have hww : w * w = -1 := firstBlockUnit_mul_self hx.ne'
  have hvv : v * v = -1 := secondBlockUnit_mul_self hy.ne'
  have hwv : w * v = -(v * w) := firstBlockUnit_mul_secondBlockUnit X
  have hvw : v * w = -(w * v) := by rw [hwv, neg_neg]
  have hsq : w * v * (w * v) = -1 := by
    calc w * v * (w * v) = w * (v * w) * v := by simp only [mul_assoc]
      _ = -(w * w * (v * v)) := by rw [hvw]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [hww, hvv]; simp
  have key : (a • (1 : EuclideanCliffordAlgebra (p + q)) - b • (w * v)) *
      (a • 1 + b • (w * v)) = (a ^ 2 + b ^ 2) • (1 : EuclideanCliffordAlgebra (p + q)) := by
    simp only [sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hsq]
    module
  have h2 : (a ^ 2 + b ^ 2) • c = 0 := by
    rw [← one_mul c, ← smul_mul_assoc, ← key, mul_assoc, h, mul_zero]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  · exact absurd h3 hc

/-- **The second Vekua-type system** [PSS17, Remark 2]: if `(ω C(r, ρ) + ν D(r, ρ)) Pₖ(x) Pℓ(y)`
is monogenic on `Ω`, for `C`, `D` of class `C¹` on an open `Ξ` of the quadrant and `Pₖ ≠ 0`,
`Pℓ ≠ 0` homogeneous monogenic, then on `Ξ`
`∂_rC + ∂_ρD = −((2k + p − 1)/r) C − ((2ℓ + q − 1)/ρ) D` and `∂_ρC − ∂_rD = 0`. -/
theorem vekua_of_smoothDirac_biaxialOddMul_eq_zero (hp : 0 < p) (hq : 0 < q)
    {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {C D : ℝ → ℝ → ℝ}
    (hC : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => C (s 0) (s 1)) Ξ)
    (hD : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => D (s 0) (s 1)) Ξ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k) (hPk0 : Pk ≠ 0)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) (hPl0 : Pl ≠ 0)
    (hmono : ∀ X ∈ biaxialDomain p q Ξ, smoothDirac (biaxialOddMul q C D
      (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)) X = 0) :
    ∀ s ∈ Ξ, coordDeriv 0 (fun s => C (s 0) (s 1)) s + coordDeriv 1 (fun s => D (s 0) (s 1)) s =
        -((2 * k + p - 1) / s 0 * C (s 0) (s 1)) - (2 * ℓ + q - 1) / s 1 * D (s 0) (s 1) ∧
      coordDeriv 1 (fun s => C (s 0) (s 1)) s - coordDeriv 0 (fun s => D (s 0) (s 1)) s = 0 := by
  intro s hs
  obtain ⟨hs0, hs1⟩ := hpos s hs
  obtain ⟨x, hx, hPx⟩ := exists_euclideanNormSq_eq_realize_ne_zero hp
    ((mem_homogeneousMonogenicSubmodule _).1 hPk).1 hPk0 hs0
  obtain ⟨y, hy, hPy⟩ := exists_euclideanNormSq_eq_realize_ne_zero hq
    ((mem_homogeneousMonogenicSubmodule _).1 hPl).1 hPl0 hs1
  set X : EuclideanPoint (p + q) := Fin.append x y
  obtain ⟨hXx, hXy⟩ := blockParts_append x y
  have hr : Real.sqrt (euclideanNormSq (firstBlockPart q X)) = s 0 := by
    rw [hXx, hx, Real.sqrt_sq hs0.le]
  have hρ : Real.sqrt (euclideanNormSq (secondBlockPart p X)) = s 1 := by
    rw [hXy, hy, Real.sqrt_sq hs1.le]
  have hss : radialPlanePoint (s 0) (s 1) = s := by ext i; fin_cases i <;> rfl
  have hX : X ∈ biaxialDomain p q Ξ := by
    show radialPlanePoint _ _ ∈ Ξ
    rw [hr, hρ, hss]; exact hs
  have e := hmono X hX
  rw [smoothDirac_biaxialOddMul hΞ hpos hC hD hPk hPl hX hr hρ, hss, mul_assoc] at e
  have hx0 : 0 < euclideanNormSq (firstBlockPart q X) := by
    rw [hXx, hx]; positivity
  have hy0 : 0 < euclideanNormSq (secondBlockPart p X) := by
    rw [hXy, hy]; positivity
  have hc := firstBlockHom_mul_secondBlockHom_ne_zero (p := p) (q := q) hPx hPy
  rw [hXx, hXy] at e
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_one_add_smul_mul_eq_zero hx0 hy0 hc e
  constructor <;> linarith

private theorem smul_add_smul_mul_eq_zero {a b : ℝ} (ha : a = 0) (hb : b = 0)
    (u v c d : EuclideanCliffordAlgebra (p + q)) : (a • u + b • v) * c * d = 0 := by
  simp [ha, hb]

/-- **The converse of the first Vekua-type system** [PSS17, Remark 2]: for `M`, `N` of class `C¹`
on an open `Ξ` of the quadrant solving `∂_rM + ∂_ρN = −((2ℓ + q − 1)/ρ) N`,
`∂_ρM − ∂_rN = ((2k + p − 1)/r) N`, `(M + ων N) Pₖ Pℓ` is a null solution of `∂` on `Ω`. -/
theorem smoothDirac_biaxialMul_eq_zero_of_vekua {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {M N : ℝ → ℝ → ℝ}
    (hM : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => M (s 0) (s 1)) Ξ)
    (hN : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => N (s 0) (s 1)) Ξ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    (h : ∀ s ∈ Ξ, coordDeriv 0 (fun s => M (s 0) (s 1)) s +
        coordDeriv 1 (fun s => N (s 0) (s 1)) s = -((2 * ℓ + q - 1) / s 1 * N (s 0) (s 1)) ∧
      coordDeriv 1 (fun s => M (s 0) (s 1)) s - coordDeriv 0 (fun s => N (s 0) (s 1)) s =
        (2 * k + p - 1) / s 0 * N (s 0) (s 1)) :
    ∀ X ∈ biaxialDomain p q Ξ, smoothDirac (biaxialMul q M N (cliffordPolynomialRealize p Pk)
      (cliffordPolynomialRealize q Pl)) X = 0 := by
  intro X hX
  obtain ⟨h1, h2⟩ := h _ hX
  rw [smoothDirac_biaxialMul hΞ hpos hM hN hPk hPl hX rfl rfl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  refine smul_add_smul_mul_eq_zero ?_ ?_ _ _ _ _ <;> linarith

/-- **The converse of the second Vekua-type system** [PSS17, Remark 2]: for `C`, `D` of class
`C¹` on an open `Ξ` of the quadrant solving `∂_rC + ∂_ρD = −((2k + p − 1)/r) C −
((2ℓ + q − 1)/ρ) D`, `∂_ρC − ∂_rD = 0`, `(ωC + νD) Pₖ Pℓ` is a null solution of `∂` on `Ω`. -/
theorem smoothDirac_biaxialOddMul_eq_zero_of_vekua {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {C D : ℝ → ℝ → ℝ}
    (hC : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => C (s 0) (s 1)) Ξ)
    (hD : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => D (s 0) (s 1)) Ξ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    (h : ∀ s ∈ Ξ, coordDeriv 0 (fun s => C (s 0) (s 1)) s +
        coordDeriv 1 (fun s => D (s 0) (s 1)) s =
          -((2 * k + p - 1) / s 0 * C (s 0) (s 1)) - (2 * ℓ + q - 1) / s 1 * D (s 0) (s 1) ∧
      coordDeriv 1 (fun s => C (s 0) (s 1)) s - coordDeriv 0 (fun s => D (s 0) (s 1)) s = 0) :
    ∀ X ∈ biaxialDomain p q Ξ, smoothDirac (biaxialOddMul q C D (cliffordPolynomialRealize p Pk)
      (cliffordPolynomialRealize q Pl)) X = 0 := by
  intro X hX
  obtain ⟨h1, h2⟩ := h _ hX
  rw [smoothDirac_biaxialOddMul hΞ hpos hC hD hPk hPl hX rfl rfl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  refine smul_add_smul_mul_eq_zero ?_ ?_ _ _ _ _ <;> linarith

/-! ## Smoothness of the biaxial functions -/

/-- `(r, ρ) = (|x|, |y|)` is smooth on `Ω`. -/
private theorem contDiffOn_blockRadii {Ξ : Set (Fin 2 → ℝ)}
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) :
    ContDiffOn ℝ ∞ (blockRadii (p := p) (q := q)) (biaxialDomain p q Ξ) := by
  have h1 : ContDiff ℝ ∞ fun Y : EuclideanPoint (p + q) =>
      euclideanNormSq (firstBlockPart q Y) := by
    unfold euclideanNormSq firstBlockPart; fun_prop
  have h2 : ContDiff ℝ ∞ fun Y : EuclideanPoint (p + q) =>
      euclideanNormSq (secondBlockPart p Y) := by
    unfold euclideanNormSq secondBlockPart; fun_prop
  intro Y hY
  obtain ⟨hr, hρ⟩ := hpos _ hY
  refine ContDiffAt.contDiffWithinAt (contDiffAt_pi.2 fun i => ?_)
  fin_cases i
  · exact h1.contDiffAt.sqrt (Real.sqrt_pos.1 hr).ne'
  · exact h2.contDiffAt.sqrt (Real.sqrt_pos.1 hρ).ne'

private theorem contDiffOn_comp_blockRadii {Ξ : Set (Fin 2 → ℝ)}
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) :
    ContDiffOn ℝ ∞ (fun Y : EuclideanPoint (p + q) => g (blockRadii Y)) (biaxialDomain p q Ξ) :=
  hg.comp (contDiffOn_blockRadii hpos) fun _ hY => hY

/-- A sum `c Y • F(Y) + d Y • G(Y)` of polynomials with coefficients smooth in `(r, ρ)`. -/
private theorem cliffordSmoothOn_radial_smul_add {Ξ : Set (Fin 2 → ℝ)}
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {g h : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ)
    (hh : ContDiffOn ℝ ∞ h Ξ) (F G : CliffordPolynomial (p + q)) :
    CliffordSmoothOn (fun Y => g (blockRadii Y) • cliffordPolynomialRealize (p + q) F Y +
      h (blockRadii Y) • cliffordPolynomialRealize (p + q) G Y) (biaxialDomain p q Ξ) := by
  have e : cliffordCoordinates (fun Y => g (blockRadii Y) • cliffordPolynomialRealize (p + q) F Y +
      h (blockRadii Y) • cliffordPolynomialRealize (p + q) G Y) =
      fun Y => g (blockRadii Y) • cliffordCoordinates (cliffordPolynomialRealize (p + q) F) Y +
        h (blockRadii Y) • cliffordCoordinates (cliffordPolynomialRealize (p + q) G) Y := by
    funext Y; simp [cliffordCoordinates, map_smul]
  show ContDiffOn ℝ ∞ _ _
  rw [e]
  exact ((contDiffOn_comp_blockRadii hpos hg).smul
    (cliffordPolynomialRealize_smooth F).contDiffOn).add
      ((contDiffOn_comp_blockRadii hpos hh).smul (cliffordPolynomialRealize_smooth G).contDiffOn)

/-- **`(M + ων N) Pₖ Pℓ` is smooth on `Ω`** for `M`, `N` smooth on `Ξ`. -/
theorem cliffordSmoothOn_biaxialMul {Ξ : Set (Fin 2 → ℝ)}
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {M N : ℝ → ℝ → ℝ}
    (hM : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => M (s 0) (s 1)) Ξ)
    (hN : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => N (s 0) (s 1)) Ξ) (Pk : CliffordPolynomial p)
    (Pl : CliffordPolynomial q) :
    CliffordSmoothOn (biaxialMul q M N (cliffordPolynomialRealize p Pk)
      (cliffordPolynomialRealize q Pl)) (biaxialDomain p q Ξ) := by
  have hN' : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => N (s 0) (s 1) * ((s 0)⁻¹ * (s 1)⁻¹)) Ξ :=
    hN.mul (((contDiffOn_coord 0).inv fun s hs => (hpos s hs).1.ne').mul
      ((contDiffOn_coord 1).inv fun s hs => (hpos s hs).2.ne'))
  have e : biaxialMul q M N (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) =
      fun Y => (fun s : Fin 2 → ℝ => M (s 0) (s 1)) (blockRadii Y) •
          cliffordPolynomialRealize (p + q) (Lₚ Pk * Rₚ Pl) Y +
        (fun s : Fin 2 → ℝ => N (s 0) (s 1) * ((s 0)⁻¹ * (s 1)⁻¹)) (blockRadii Y) •
          cliffordPolynomialRealize (p + q)
            (Lₚ (polynomialPosition (polyInvolute p Pk)) * Rₚ (polynomialPosition Pl)) Y := by
    funext Y
    rw [biaxialMul_eq_add, realize_polyEmbed_mul, realize_polyEmbed_mul,
      cliffordPolynomialRealize_polynomialPosition, cliffordPolynomialRealize_polynomialPosition]
    simp only [smoothPosition, realize_polyInvolute]
    rfl
  rw [e]
  exact cliffordSmoothOn_radial_smul_add hpos hM hN' _ _

/-- **`(ωC + νD) Pₖ Pℓ` is smooth on `Ω`** for `C`, `D` smooth on `Ξ`. -/
theorem cliffordSmoothOn_biaxialOddMul {Ξ : Set (Fin 2 → ℝ)}
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {C D : ℝ → ℝ → ℝ}
    (hC : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => C (s 0) (s 1)) Ξ)
    (hD : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => D (s 0) (s 1)) Ξ) (Pk : CliffordPolynomial p)
    (Pl : CliffordPolynomial q) :
    CliffordSmoothOn (biaxialOddMul q C D (cliffordPolynomialRealize p Pk)
      (cliffordPolynomialRealize q Pl)) (biaxialDomain p q Ξ) := by
  have hC' : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => C (s 0) (s 1) * (s 0)⁻¹) Ξ :=
    hC.mul ((contDiffOn_coord 0).inv fun s hs => (hpos s hs).1.ne')
  have hD' : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => D (s 0) (s 1) * (s 1)⁻¹) Ξ :=
    hD.mul ((contDiffOn_coord 1).inv fun s hs => (hpos s hs).2.ne')
  have e : biaxialOddMul q C D (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) =
      fun Y => (fun s : Fin 2 → ℝ => C (s 0) (s 1) * (s 0)⁻¹) (blockRadii Y) •
          cliffordPolynomialRealize (p + q) (Lₚ (polynomialPosition Pk) * Rₚ Pl) Y +
        (fun s : Fin 2 → ℝ => D (s 0) (s 1) * (s 1)⁻¹) (blockRadii Y) •
          cliffordPolynomialRealize (p + q)
            (Lₚ (polyInvolute p Pk) * Rₚ (polynomialPosition Pl)) Y := by
    funext Y
    rw [biaxialOddMul_eq_add, realize_polyEmbed_mul, realize_polyEmbed_mul,
      cliffordPolynomialRealize_polynomialPosition, cliffordPolynomialRealize_polynomialPosition]
    simp only [smoothPosition, realize_polyInvolute]
    rfl
  rw [e]
  exact cliffordSmoothOn_radial_smul_add hpos hC' hD' _ _

/-! ## The regularity of `A` and `B` -/

/-- **`∫_{−1}^{1} u(rt, ρ) Cⱼ(t) (1 − t²)^{(p−3)/2} dt` is smooth in `(r, ρ)`** on an open `Ξ`
invariant under `(r, ρ) ↦ (ar, ρ)`, `a ∈ [−1, 1]`, for `u` smooth on `Ξ` and `p ≥ 3`. -/
private theorem contDiffOn_gegenbauerIntegral (hp : 3 ≤ p) {Ξ : Set (Fin 2 → ℝ)}
    (hΞ : IsOpen Ξ)
    (hinv : ∀ s ∈ Ξ, ∀ a ∈ Icc (-1 : ℝ) 1, radialPlanePoint (a * s 0) (s 1) ∈ Ξ)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => ∫ t in (-1 : ℝ)..1, u (radialPlanePoint (s 0 * t) (s 1)) *
      (gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval t *
        (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2)) Ξ := by
  have : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  set μ : Measure (Icc (-1 : ℝ) 1) := Measure.comap Subtype.val volume
  have hme := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
  have : IsFiniteMeasure μ := ⟨by
    rw [hme.comap_apply, image_univ, Subtype.range_coe]
    exact measure_Icc_lt_top⟩
  set L : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ := fun z => radialPlanePoint (z.1 0 * z.2) (z.1 1)
  have hL : ContDiff ℝ ∞ L := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact ((contDiff_apply ℝ (fun _ => ℝ) 0).comp contDiff_fst).mul contDiff_snd
    · exact show ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × ℝ => z.1 1 from
        (contDiff_apply ℝ (fun _ => ℝ) 1).comp contDiff_fst
  have hW : IsOpen (L ⁻¹' Ξ) := hΞ.preimage hL.continuous
  have hK : ContDiffOn ℝ ∞ (u ∘ L) (L ⁻¹' Ξ) := hu.comp hL.contDiffOn (mapsTo_preimage _ _)
  have hc : Continuous fun a : Icc (-1 : ℝ) 1 =>
      (gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval (a : ℝ) *
        (1 - (a : ℝ) ^ 2) ^ (((p : ℝ) - 3) / 2) := by
    have he : (0 : ℝ) ≤ ((p : ℝ) - 3) / 2 := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    exact ((Polynomial.continuous _).comp continuous_subtype_val).mul
      ((Real.continuous_rpow_const he).comp (by fun_prop))
  have h := contDiffOn_integral_of_contDiffOn (μ := μ) hW hK (j := Subtype.val)
    continuous_subtype_val hc hΞ fun s hs a => by
      show radialPlanePoint _ _ ∈ Ξ
      rw [mul_comm]; exact hinv s hs a a.2
  refine h.congr fun s _ => ?_
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype_comap measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [Function.comp_apply, L]
  ring

/-- `C r⁻ᵏ ∫_{−1}^{1} u(rt, ρ) Cⱼ(t) (1 − t²)^{(p−3)/2} dt` is smooth on `Ξ ∩ {r > 0}`. -/
private theorem contDiffOn_funkHecke (hp : 3 ≤ p) {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hinv : ∀ s ∈ Ξ, ∀ a ∈ Icc (-1 : ℝ) 1, radialPlanePoint (a * s 0) (s 1) ∈ Ξ)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ) (j k : ℕ) (C : ℝ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => C * (s 0 ^ k)⁻¹ *
      ∫ t in (-1 : ℝ)..1, u (radialPlanePoint (s 0 * t) (s 1)) *
        (gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval t *
          (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2)) (Ξ ∩ {s | 0 < s 0}) := by
  refine (contDiffOn_const.mul ?_).mul ((contDiffOn_gegenbauerIntegral hp hΞ hinv hu j).mono
    inter_subset_left)
  exact (((contDiff_apply ℝ (fun _ => ℝ) 0).pow k).contDiffOn).inv fun s hs =>
    pow_ne_zero _ hs.2.ne'


/-! ## [PS15, Remark 2] -/

private theorem biaxialMul_eq_zero_of_eq_zero (M N : ℝ → ℝ → ℝ) {Pk : CliffordPolynomial p}
    {Pl : CliffordPolynomial q} (h0 : Pk = 0 ∨ Pl = 0) :
    biaxialMul q M N (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) = 0 := by
  funext X
  rcases h0 with rfl | rfl <;> simp [biaxialMul]

/-- **[PS15, Remark 2]**: under the hypotheses of `smoothMonogenicOnNhd_fueterFunkHecke`
([PS15, Theorem 4]), `Ft[h, Pₖ, Pℓ] = (M(r, ρ) + ων N(r, ρ)) Pₖ(x) Pℓ(y)` on `Ω` with `M`, `N`
real-valued, of class `C¹` (indeed `C^∞`) on `Ξ ∩ {r > 0}`, satisfying the Vekua-type system
`∂_rM + ∂_ρN = −((2ℓ + q − 1)/ρ) N`, `∂_ρM − ∂_rN = ((2k + p − 1)/r) N` there. For `Pₖ, Pℓ ≠ 0`,
`M = A[𝒜]`, `N = −B[ℬ]` of `fueterFunkHecke_eqOn`; for `Pₖ = 0` or `Pℓ = 0`, `M = N = 0`. -/
theorem exists_vekua_fueterFunkHecke (hp : 3 ≤ p) {M' ℓ k : ℕ} (hqM : q = 2 * M' + 1)
    {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im)
    (hinv : ∀ z ∈ Ξc, ∀ a ∈ Icc (-1 : ℝ) 1, ((a * z.re : ℝ) : ℂ) + z.im * I ∈ Ξc)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) {Pk : CliffordPolynomial p}
    (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    (hev : ∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize p Pk x) =
      cliffordPolynomialRealize p Pk x)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    ∃ M N : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => M (s 0) (s 1)) (planeToC ⁻¹' Ξc ∩ {s | 0 < s 0}) ∧
      ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => N (s 0) (s 1)) (planeToC ⁻¹' Ξc ∩ {s | 0 < s 0}) ∧
      EqOn (fueterFunkHecke p q ℓ k h Pk Pl)
        (biaxialMul q M N (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
        (biaxialDomain p q (planeToC ⁻¹' Ξc)) ∧
      ∀ s ∈ planeToC ⁻¹' Ξc, 0 < s 0 →
        coordDeriv 0 (fun s => M (s 0) (s 1)) s + coordDeriv 1 (fun s => N (s 0) (s 1)) s =
            -((2 * ℓ + q - 1) / s 1 * N (s 0) (s 1)) ∧
          coordDeriv 1 (fun s => M (s 0) (s 1)) s - coordDeriv 0 (fun s => N (s 0) (s 1)) s =
            (2 * k + p - 1) / s 0 * N (s 0) (s 1) := by
  have heq := fueterFunkHecke_eqOn hp hqM hΞ hΞc hinv hh hPk hev hPl
  by_cases h0 : Pk = 0 ∨ Pl = 0
  · refine ⟨0, 0, contDiffOn_const, contDiffOn_const, ?_, fun s _ _ => ?_⟩
    · intro X hX
      rw [heq hX, biaxialMul_eq_zero_of_eq_zero _ _ h0, biaxialMul_eq_zero_of_eq_zero _ _ h0]
    · simp [coordDeriv]
  push Not at h0
  set Ξ := planeToC ⁻¹' Ξc
  have hΞ' : IsOpen Ξ := isOpen_preimage_planeToC hΞ
  have hpos1 : ∀ s ∈ Ξ, 0 < s 1 := fun s hs => by simpa [Ξ, planeToC] using hΞc _ hs
  have hinv' : ∀ s ∈ Ξ, ∀ a ∈ Icc (-1 : ℝ) 1, radialPlanePoint (a * s 0) (s 1) ∈ Ξ :=
    fun s hs a ha => by simpa [Ξ, planeToC] using hinv _ hs a ha
  have hu := contDiffOn_holPlaneRe hΞ hh
  have hv := contDiffOn_holPlaneIm hΞ hh
  obtain ⟨hA, -⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ'
    (fun s hs => (hpos1 s hs).ne') hu (ℓ + M') 0
  obtain ⟨-, hB⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ'
    (fun s hs => (hpos1 s hs).ne') hv (ℓ + M') 0
  simp only [Function.iterate_zero, id_eq] at hA hB
  set Ξ' := Ξ ∩ {s : Fin 2 → ℝ | 0 < s 0}
  have hΞ'' : IsOpen Ξ' := hΞ'.inter (isOpen_lt continuous_const (continuous_apply 0))
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hMs : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => funkHeckeA p k (fun s =>
      lemmaTwoCoeff (2 * (ℓ + M' : ℕ)) (ℓ + M') * (invCoordDeriv 1)^[ℓ + M'] (holPlaneRe h) s)
        (s 0) (s 1)) Ξ' :=
    (contDiffOn_funkHecke hp hΞ' hinv' ((contDiffOn_const
      (c := lemmaTwoCoeff (2 * (ℓ + M' : ℕ)) (ℓ + M'))).mul hA) k k
        ((gegenbauerPolynomial (((p : ℝ) - 2) / 2) k).eval 1)⁻¹).of_le h1
  have hNs : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => -funkHeckeB p k (fun s =>
      lemmaTwoCoeff (2 * (ℓ + M' : ℕ)) (ℓ + M') * (derivInvCoord 1)^[ℓ + M'] (holPlaneIm h) s)
        (s 0) (s 1)) Ξ' :=
    (contDiffOn_funkHecke hp hΞ' hinv' ((contDiffOn_const
      (c := lemmaTwoCoeff (2 * (ℓ + M' : ℕ)) (ℓ + M'))).mul hB) (k + 1) k
        ((gegenbauerPolynomial (((p : ℝ) - 2) / 2) (k + 1)).eval 1)⁻¹).neg.of_le h1
  refine ⟨_, fun r ρ => -funkHeckeB p k (fun s => lemmaTwoCoeff (2 * (ℓ + M' : ℕ)) (ℓ + M') *
    (derivInvCoord 1)^[ℓ + M'] (holPlaneIm h) s) r ρ, hMs, hNs, heq, fun s hs hs0 => ?_⟩
  have hU : IsOpen (biaxialDomain p q Ξ) := isOpen_biaxialDomain hΞ'
  have hmono := smoothMonogenicOnNhd_fueterFunkHecke hp hqM hΞ hΞc hinv hh hPk hev hPl
  refine vekua_of_smoothDirac_biaxialMul_eq_zero (by omega) (by omega) hΞ''
    (N := fun r ρ => -funkHeckeB p k (fun s => lemmaTwoCoeff (2 * (ℓ + M' : ℕ)) (ℓ + M') *
      (derivInvCoord 1)^[ℓ + M'] (holPlaneIm h) s) r ρ)
    (fun s hs => ⟨hs.2, hpos1 s hs.1⟩) hMs hNs hPk h0.1 hPl h0.2
    (fun X hX => ?_) s ⟨hs, hs0⟩
  have hX' : X ∈ biaxialDomain p q Ξ := hX.1
  rw [← smoothDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hX') heq)]
  exact (hmono X hX').2

end CliffordAnalysis
