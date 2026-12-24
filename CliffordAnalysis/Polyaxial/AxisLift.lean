/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterHigherOrder
public import CliffordAnalysis.FunctionTheory.CK.CKSpatialPrimitive
public import CliffordAnalysis.FunctionTheory.FueterQuaternion
public import CliffordAnalysis.FunctionTheory.MetricAngularDirac

/-!
# Axial functions of `ℝ^{1+q}` lifted to `ℝ^{p+q}` along a unit vector `t ∈ S^{p−1}`

For the biaxial splitting `ℝ^{p+q} = ℝᵖ ⊕ ℝ^q`, `X = x + y`, and a unit vector `t ∈ S^{p−1}`,
[PS15, §2] studies the functions of `(θ, y) = (⟨x, t⟩, y)` and the operator `⟨t, ∂ₓ⟩ − t ∂_y`.
They are the functions of `ℝ^{1+q} = ℝ × ℝ^q` read through

* the linear map `X ↦ (⟨x, t⟩, y)` (`axisProj`), and
* the algebra map `Cl_{0,q} → Cl_{0,p+q}`, `e_j ↦ e_{p+j} t = −t e_{p+j}` (`axisHom`): the
  `e_{p+j} t` anticommute and square to `−1`.

On `axisPull t F = axisHom t ∘ F ∘ axisProj t`, the coordinate derivatives are those of `F`
(`smoothPartial_axisPull`), so

* `(⟨t, ∂ₓ⟩ − t ∂_y)(axisPull t F) = axisPull t ((∂₀ + D) F)` (`axisDirac_axisPull`),
* `(∂ₓ + ∂_y)(axisPull t F) = t · axisPull t ((∂₀ + D) F)` (`smoothDirac_axisPull`),
* `(⟨t, ∂ₓ⟩² + Δ_y)(axisPull t F) = (Δₓ + Δ_y)(axisPull t F) = axisPull t (Δ F)`
  (`axisLaplacian_axisPull`, `smoothLaplacian_axisPull`).

The CK-side axial functions `(u + ωv) Q` of `Axial/RadialVariable.lean` go to
`(u(θ, ρ) − t ν v(θ, ρ)) Ψ(Q(y))`. For `Pℓ` with values in `Cl_{0,q}`, embedded by
`e_j ↦ e_{p+j}`, `Ψ(a) = a` on even `a` and `Ψ(a) = a t` on odd `a` (`axisHom_eq`), so
`(u − tνv) Pℓ = Ψ((u + ωv) Pℓ⁺) − Ψ((u + ωv) Pℓ⁻) t` with the even and odd parts `Pℓ^±` of `Pℓ`
(`axisMul_eq_sub`), each again a homogeneous monogenic polynomial.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {p q : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## The algebra -/

/-- The embedding `Cl_{0,q} → Cl_{0,p+q}` of the second block, `e_j ↦ e_{p+j}`. -/
abbrev secondBlockHom (p q : ℕ) : EuclideanCliffordAlgebra q →ₐ[ℝ] EuclideanCliffordAlgebra
    (p + q) :=
  CliffordAlgebra.map (coordExtendIsometry (Fin.natAddEmb p))

/-- The embedding `Cl_{0,p} → Cl_{0,p+q}` of the first block, `e_i ↦ e_i`. -/
abbrev firstBlockHom (p q : ℕ) : EuclideanCliffordAlgebra p →ₐ[ℝ] EuclideanCliffordAlgebra
    (p + q) :=
  CliffordAlgebra.map (coordExtendIsometry (Fin.castAddEmb q))

/-- The unit vector `t ∈ S^{p−1}` of the first block, in `Cl_{0,p+q}`. -/
def axisVector (q : ℕ) (t : unitSphere p) : EuclideanCliffordAlgebra (p + q) :=
  CliffordAlgebra.ι (euclideanQuadraticForm (p + q))
      (coordExtend (Fin.castAddEmb q) (spherePoint t))

private theorem natAdd_ne_castAdd' (i : Fin p) (j : Fin q) : Fin.natAdd p j ≠ Fin.castAdd q i := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  have := i.2
  omega

private theorem coordExtend_castAdd_natAdd (i : Fin p) (v : EuclideanPoint q) :
    coordExtend (Fin.natAddEmb p) v (Fin.castAdd q i) = 0 :=
  coordExtend_apply_of_notMem _ v fun ⟨j, hj⟩ => natAdd_ne_castAdd' i j hj

private theorem coordExtend_natAdd_castAdd (j : Fin q) (v : EuclideanPoint p) :
    coordExtend (Fin.castAddEmb q) v (Fin.natAdd p j) = 0 :=
  coordExtend_apply_of_notMem _ v fun ⟨i, hi⟩ => natAdd_ne_castAdd' i j hi.symm

private theorem dotProduct_coordExtend (v : EuclideanPoint p) (w : EuclideanPoint q) :
    dotProduct (coordExtend (Fin.castAddEmb q) v) (coordExtend (Fin.natAddEmb p) w) = 0 := by
  simp only [dotProduct, Fin.sum_univ_add, coordExtend_castAdd_natAdd,
    coordExtend_natAdd_castAdd, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- A vector of the first block anticommutes with a vector of the second. -/
theorem ι_firstBlock_mul_ι_secondBlock (v : EuclideanPoint p) (w : EuclideanPoint q) :
    CliffordAlgebra.ι _ (coordExtend (Fin.castAddEmb q) v) *
        CliffordAlgebra.ι (euclideanQuadraticForm (p + q)) (coordExtend (Fin.natAddEmb p) w) =
      -(CliffordAlgebra.ι _ (coordExtend (Fin.natAddEmb p) w) *
        CliffordAlgebra.ι _ (coordExtend (Fin.castAddEmb q) v)) := by
  have h := ι_mul_ι_add_ι_mul_ι (coordExtend (Fin.castAddEmb q) v)
    (coordExtend (Fin.natAddEmb p) w)
  rw [dotProduct_coordExtend, mul_zero, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem axisVector_mul_self (t : unitSphere p) : axisVector q t * axisVector q t = -1 := by
  refine ι_mul_ι_self_of_unit ?_
  rw [← sum_sq_of_mem_unitSphere t.2, Fin.sum_univ_add]
  simp only [coordExtend_natAdd_castAdd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show Fin.castAdd q i = Fin.castAddEmb q i from rfl, coordExtend_apply_self]; rfl

theorem secondBlockHom_ι (v : EuclideanPoint q) :
    secondBlockHom p q (CliffordAlgebra.ι _ v) =
      CliffordAlgebra.ι _ (coordExtend (Fin.natAddEmb p) v) :=
  CliffordAlgebra.map_apply_ι _ _

/-- `t a = α(a) t` for `a` in the second block, `α` the grade involution. -/
theorem axisVector_mul_secondBlockHom (t : unitSphere p) (a : EuclideanCliffordAlgebra q) :
    axisVector q t * secondBlockHom p q a =
      secondBlockHom p q (CliffordAlgebra.involute a) * axisVector q t := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι v =>
      rw [CliffordAlgebra.involute_ι, map_neg, neg_mul, secondBlockHom_ι, axisVector,
        ι_firstBlock_mul_ι_secondBlock]
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul, map_mul]
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]

/-- **The lift `Ψ_t : Cl_{0,q} → Cl_{0,p+q}`**, `e_j ↦ e_{p+j} t`. -/
def axisHom (t : unitSphere p) : EuclideanCliffordAlgebra q →ₐ[ℝ] EuclideanCliffordAlgebra
    (p + q) :=
  CliffordAlgebra.lift (euclideanQuadraticForm q)
    ⟨LinearMap.mulRight ℝ (axisVector q t) ∘ₗ (secondBlockHom p q).toLinearMap ∘ₗ
      CliffordAlgebra.ι (euclideanQuadraticForm q), fun v => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.mulRight_apply]
      have hTa : axisVector q t * secondBlockHom p q (CliffordAlgebra.ι _ v) =
          -(secondBlockHom p q (CliffordAlgebra.ι _ v) * axisVector q t) := by
        rw [axisVector_mul_secondBlockHom, CliffordAlgebra.involute_ι, map_neg, neg_mul]
      calc secondBlockHom p q (CliffordAlgebra.ι _ v) * axisVector q t *
            (secondBlockHom p q (CliffordAlgebra.ι _ v) * axisVector q t)
          = secondBlockHom p q (CliffordAlgebra.ι _ v) *
            (axisVector q t * secondBlockHom p q (CliffordAlgebra.ι _ v)) * axisVector q t := by
            noncomm_ring
        _ = -(secondBlockHom p q (CliffordAlgebra.ι _ v * CliffordAlgebra.ι _ v) *
            (axisVector q t * axisVector q t)) := by rw [hTa, map_mul]; noncomm_ring
        _ = _ := by
            rw [axisVector_mul_self, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes]; simp⟩

private theorem axisHom_ι (t : unitSphere p) (v : EuclideanPoint q) :
    axisHom t (CliffordAlgebra.ι _ v) = secondBlockHom p q (CliffordAlgebra.ι _ v)
        * axisVector q t := by
  rw [axisHom, CliffordAlgebra.lift_ι_apply]
  rfl

/-- **`Ψ_t(a) = a⁺ + a⁻ t`**, `a^± = (a ± α(a))/2`. -/
theorem axisHom_eq (t : unitSphere p) (a : EuclideanCliffordAlgebra q) :
    axisHom t a = secondBlockHom p q ((1 / 2 : ℝ) • (a + CliffordAlgebra.involute a)) +
      secondBlockHom p q ((1 / 2 : ℝ) • (a - CliffordAlgebra.involute a)) * axisVector q t := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
      simp only [AlgHom.commutes, CliffordAlgebra.involute, sub_self, smul_zero, map_zero,
        zero_mul, add_zero]
      rw [← two_smul ℝ (algebraMap ℝ _ r), smul_smul]
      simp
  | ι v =>
      rw [axisHom_ι, CliffordAlgebra.involute_ι, add_neg_cancel, smul_zero, map_zero, zero_add,
        sub_neg_eq_add, ← two_smul ℝ, smul_smul]
      norm_num
  | mul a b ha hb =>
      rw [map_mul, ha, hb]
      set A0 := secondBlockHom p q ((1 / 2 : ℝ) • (a + CliffordAlgebra.involute a))
      set A1 := secondBlockHom p q ((1 / 2 : ℝ) • (a - CliffordAlgebra.involute a))
      set B0 := secondBlockHom p q ((1 / 2 : ℝ) • (b + CliffordAlgebra.involute b))
      set B1 := secondBlockHom p q ((1 / 2 : ℝ) • (b - CliffordAlgebra.involute b))
      set T := axisVector q t
      have hB0 : T * B0 = B0 * T := by
        rw [axisVector_mul_secondBlockHom]; congr 2
        rw [map_smul, map_add, CliffordAlgebra.involute_involute, add_comm]
      have hB1 : T * B1 = -(B1 * T) := by
        rw [axisVector_mul_secondBlockHom, ← neg_mul, ← map_neg]; congr 2
        rw [map_smul, map_sub, CliffordAlgebra.involute_involute, ← smul_neg, neg_sub]
      have hT : T * T = -1 := axisVector_mul_self t
      have e0 : secondBlockHom p q ((1 / 2 : ℝ) • (a * b + CliffordAlgebra.involute (a * b))) =
          A0 * B0 + A1 * B1 := by
        simp only [A0, A1, B0, B1, ← map_mul, ← map_add]
        congr 1
        rw [map_mul (CliffordAlgebra.involute (Q := euclideanQuadraticForm q))]
        simp only [smul_mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
        module
      have e1 : secondBlockHom p q ((1 / 2 : ℝ) • (a * b - CliffordAlgebra.involute (a * b))) =
          A0 * B1 + A1 * B0 := by
        simp only [A0, A1, B0, B1, ← map_mul, ← map_add]
        congr 1
        rw [map_mul (CliffordAlgebra.involute (Q := euclideanQuadraticForm q))]
        simp only [smul_mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
        module
      rw [e0, e1]
      calc (A0 + A1 * T) * (B0 + B1 * T) = A0 * B0 + A0 * B1 * T + A1 * (T * B0) +
            A1 * (T * B1) * T := by noncomm_ring
        _ = _ := by rw [hB0, hB1]; rw [show A1 * -(B1 * T) * T = -(A1 * B1 * (T * T)) by
              noncomm_ring, hT]; noncomm_ring
  | add a b ha hb =>
      rw [map_add, ha, hb]
      simp only [map_add, map_sub, smul_add, smul_sub, add_mul, sub_mul]
      abel

/-! ## The pull-back along `X ↦ (⟨x, t⟩, y)` -/

/-- **`X = x + y ↦ (θ, y) = (⟨x, t⟩, y)`**. -/
def axisProj (q : ℕ) (t : unitSphere p) : EuclideanPoint (p + q) →L[ℝ] ℝ × EuclideanPoint q :=
  (∑ i : Fin p, spherePoint t i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + q) => ℝ) (Fin.castAdd q i)).prod
    (ContinuousLinearMap.pi fun j : Fin q =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + q) => ℝ) (Fin.natAdd p j))

theorem axisProj_apply (t : unitSphere p) (X : EuclideanPoint (p + q)) :
    axisProj q t X = (∑ i : Fin p, spherePoint t i * X (Fin.castAdd q i),
      fun j : Fin q => X (Fin.natAdd p j)) := by
  simp [axisProj]

private theorem axisProj_single_castAdd (t : unitSphere p) (i : Fin p) :
    axisProj q t (Pi.single (Fin.castAdd q i) 1) = (spherePoint t i, 0) := by
  rw [axisProj_apply]
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp [Pi.single_apply, Fin.castAdd_inj]
  · simp [natAdd_ne_castAdd' i j]

private theorem axisProj_single_natAdd (t : unitSphere p) (j : Fin q) :
    axisProj q t (Pi.single (Fin.natAdd p j) 1) = (0, standardBasisVector j) := by
  rw [axisProj_apply]
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp [fun i => (natAdd_ne_castAdd' (q := q) i j).symm]
  · simp [Pi.single_apply, standardBasisVector, Fin.natAdd_inj]

/-- **The lift** `X ↦ Ψ_t(F(⟨x, t⟩, y))` of a function of `ℝ^{1+q}` to `ℝ^{p+q}`. -/
def axisPull (t : unitSphere p) (F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q)
    (X : EuclideanPoint (p + q)) : EuclideanCliffordAlgebra (p + q) :=
  axisHom t (F (axisProj q t X))

/-- `Ψ_t` in coordinates. -/
def axisHomCoord (t : unitSphere p) :
    EuclideanCliffordCoordinates q →L[ℝ] EuclideanCliffordCoordinates (p + q) :=
  LinearMap.toContinuousLinearMap ((𝔈 (p + q)).toLinearMap ∘ₗ (axisHom t).toLinearMap ∘ₗ
    (𝔈 q).symm.toLinearMap)

private theorem cliffordCoordinates_axisPull (t : unitSphere p)
    (F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q) :
    cliffordCoordinates (axisPull t F) = axisHomCoord t ∘ ckCoordinates F ∘ axisProj q t := by
  funext X
  simp [cliffordCoordinates, axisPull, axisHomCoord, ckCoordinates]

private theorem differentiableAt_axisPull {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X)) :
    DifferentiableAt ℝ (cliffordCoordinates (axisPull t F)) X := by
  rw [cliffordCoordinates_axisPull]
  exact (axisHomCoord t).differentiableAt.comp X (hF.comp X (axisProj q t).differentiableAt)

private theorem contDiffOn_axisPull {k : WithTop ℕ∞} {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {U : Set (ℝ × EuclideanPoint q)}
    (hF : ContDiffOn ℝ k (ckCoordinates F) U) :
    ContDiffOn ℝ k (cliffordCoordinates (axisPull t F)) (axisProj q t ⁻¹' U) := by
  rw [cliffordCoordinates_axisPull]
  exact (axisHomCoord t).contDiff.comp_contDiffOn
    (hF.comp (axisProj q t).contDiff.contDiffOn fun _ h => h)

/-- **The coordinate derivatives of a lift**: `∂ᵢ(Ψ_t ∘ F ∘ π_t) = Ψ_t(∂_{π_t eᵢ} F ∘ π_t)`. -/
theorem smoothPartial_axisPull {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X)) (i : Fin (p + q)) :
    smoothPartial i (axisPull t F) X =
      axisHom t (ckDirDeriv F (axisProj q t (Pi.single i 1)) (axisProj q t X)) := by
  have hd := differentiableAt_axisPull hF
  rw [smoothPartial_eq_fderiv i hd]
  have hc : (fun y => 𝔈 (p + q) (axisPull t F y)) =
      axisHomCoord t ∘ ckCoordinates F ∘ axisProj q t := cliffordCoordinates_axisPull t F
  rw [hc, fderiv_comp X (axisHomCoord t).differentiableAt
    (hF.comp X (axisProj q t).differentiableAt), fderiv_comp X hF (axisProj q t).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  simp [axisHomCoord, ckDirDeriv]

theorem smoothPartial_castAdd_axisPull {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X)) (i : Fin p) :
    smoothPartial (Fin.castAdd q i) (axisPull t F) X =
      spherePoint t i • axisHom t (ckDirDeriv F (1, 0) (axisProj q t X)) := by
  rw [smoothPartial_axisPull hF, axisProj_single_castAdd,
    show ((spherePoint t i, 0) : ℝ × EuclideanPoint q) =
      spherePoint t i • ((1 : ℝ), (0 : EuclideanPoint q)) + (0 : ℝ) • (1, 0) by simp,
    ckDirDeriv_add_smul]
  simp

private theorem smoothPartial_natAdd_axisPull {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X)) (j : Fin q) :
    smoothPartial (Fin.natAdd p j) (axisPull t F) X =
      axisHom t (ckDirDeriv F (0, standardBasisVector j) (axisProj q t X)) := by
  rw [smoothPartial_axisPull hF, axisProj_single_natAdd]

/-! ## The operators of [PS15, §2] -/

/-- **`⟨t, ∂ₓ⟩ f = ∑ᵢ tᵢ ∂_{xᵢ} f`**. -/
def axisDeriv (q : ℕ) (t : unitSphere p)
    (f : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q)) :
    EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q) :=
  fun X => ∑ i : Fin p, spherePoint t i • smoothPartial (Fin.castAdd q i) f X

/-- **`Δ_y f = ∑ⱼ ∂²_{y_j} f`**, the Laplacian of the second block. -/
def secondBlockLaplacian (p : ℕ) (f : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q)) :
    EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q) :=
  fun X => ∑ j : Fin q, smoothPartial (Fin.natAdd p j) (smoothPartial (Fin.natAdd p j) f) X

/-- **The operator `⟨t, ∂ₓ⟩ − t ∂_y`** of [PS15, (1)]. -/
def axisDirac (t : unitSphere p) (f : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q)) :
    EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q) :=
  fun X => axisDeriv q t f X - axisVector q t * smoothBlockDirac (secondBlock p q) f X

/-- **The operator `⟨t, ∂ₓ⟩² + Δ_y`** of [PS15, Lemma 3]. -/
def axisLaplacian (t : unitSphere p)
    (f : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q)) :
    EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q) :=
  fun X => axisDeriv q t (axisDeriv q t f) X + secondBlockLaplacian p f X

private theorem sum_spherePoint_sq (t : unitSphere p) : ∑ i, spherePoint t i * spherePoint t i
    = 1 := by
  rw [← sum_sq_of_mem_unitSphere t.2]
  exact Finset.sum_congr rfl fun i _ => by rw [sq]; rfl

private theorem axisDeriv_axisPull {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X)) :
    axisDeriv q t (axisPull t F) X = axisPull t (ckDirDeriv F (1, 0)) X := by
  simp only [axisDeriv, smoothPartial_castAdd_axisPull hF, smul_smul, ← Finset.sum_smul,
    sum_spherePoint_sq, one_smul]
  rfl

private theorem secondBlockGenerator (j : Fin q) :
    euclideanCliffordGenerator (Fin.natAdd p j) =
      secondBlockHom p q (euclideanCliffordGenerator j) :=
  (cliffordMap_coordExtend_generator (Fin.natAddEmb p) j).symm

private theorem axisHom_generator (t : unitSphere p) (j : Fin q) :
    axisHom t (euclideanCliffordGenerator j) =
      -(axisVector q t * euclideanCliffordGenerator (Fin.natAdd p j)) := by
  rw [euclideanCliffordGenerator, axisHom_ι, ← euclideanCliffordGenerator, secondBlockGenerator,
    axisVector_mul_secondBlockHom, euclideanCliffordGenerator, CliffordAlgebra.involute_ι, map_neg,
    neg_mul, neg_neg]

private theorem smoothBlockDirac_secondBlock_axisPull {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X)) :
    smoothBlockDirac (secondBlock p q) (axisPull t F) X =
      ∑ j : Fin q, euclideanCliffordGenerator (Fin.natAdd p j) *
        axisHom t (ckDirDeriv F (0, standardBasisVector j) (axisProj q t X)) := by
  simp only [smoothBlockDirac, secondBlock, Finset.sum_map, Fin.natAddEmb_apply,
    smoothPartial_natAdd_axisPull hF]

/-- **`(⟨t, ∂ₓ⟩ − t∂_y)(Ψ_t ∘ F ∘ π_t) = Ψ_t((∂₀ + D) F) ∘ π_t`**. -/
theorem axisDirac_axisPull {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X)) :
    axisDirac t (axisPull t F) X = axisPull t (smoothCKDirac F) X := by
  rw [axisDirac, axisDeriv_axisPull hF, smoothBlockDirac_secondBlock_axisPull hF, axisPull,
    axisPull, smoothCKDirac_eq_ckDirDeriv hF, map_add, map_sum, sub_eq_add_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← euclideanCliffordGenerator, axisHom_generator, ← mul_assoc, neg_mul]

/-- `t = ∑ᵢ tᵢ eᵢ` in the first block. -/
theorem axisVector_eq_sum (t : unitSphere p) :
    axisVector q t = ∑ i : Fin p, spherePoint t i
        • euclideanCliffordGenerator (Fin.castAdd q i) := by
  rw [axisVector, ι_eq_sum_smul_generator, Fin.sum_univ_add]
  simp only [coordExtend_natAdd_castAdd, zero_smul, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show Fin.castAdd q i = Fin.castAddEmb q i from rfl, coordExtend_apply_self]; rfl

/-- **`(∂ₓ + ∂_y)(Ψ_t ∘ F ∘ π_t) = t Ψ_t((∂₀ + D) F) ∘ π_t`**. -/
theorem smoothDirac_axisPull {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X)) :
    smoothDirac (axisPull t F) X = axisVector q t * axisPull t (smoothCKDirac F) X := by
  rw [smoothDirac, Fin.sum_univ_add, axisPull, smoothCKDirac_eq_ckDirDeriv hF, map_add, mul_add,
    map_sum, Finset.mul_sum]
  congr 1
  · rw [axisVector_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smoothPartial_castAdd_axisPull hF, smul_eq_mul, smul_mul_assoc, mul_smul_comm]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hg := axisHom_generator (q := q) t j
    rw [euclideanCliffordGenerator, euclideanCliffordGenerator] at hg
    rw [smoothPartial_natAdd_axisPull hF, smul_eq_mul, map_mul, hg,
      show ∀ T E D : EuclideanCliffordAlgebra (p + q), T * (-(T * E) * D) = -((T * T) * E * D) by
        intros; noncomm_ring, axisVector_mul_self]
    noncomm_ring

private theorem eventually_differentiableAt {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : ContDiffAt ℝ 2 (ckCoordinates F) (axisProj q t X)) :
    ∀ᶠ X' in 𝓝 X, DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X') :=
  (axisProj q t).continuous.continuousAt.eventually
    ((hF.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num))

/-- `∂ᵢ(Ψ_t ∘ F ∘ π_t) = Ψ_t(∂_{π_t eᵢ} F) ∘ π_t` near `X`. -/
private theorem smoothPartial_axisPull_eventuallyEq {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : ContDiffAt ℝ 2 (ckCoordinates F) (axisProj q t X)) (i : Fin (p + q)) :
    smoothPartial i (axisPull t F) =ᶠ[𝓝 X]
      axisPull t (ckDirDeriv F (axisProj q t (Pi.single i 1))) :=
  (eventually_differentiableAt hF).mono fun _ h => smoothPartial_axisPull h i

private theorem axisDeriv_axisPull_eventuallyEq {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : ContDiffAt ℝ 2 (ckCoordinates F) (axisProj q t X)) :
    axisDeriv q t (axisPull t F) =ᶠ[𝓝 X] axisPull t (ckDirDeriv F (1, 0)) :=
  (eventually_differentiableAt hF).mono fun _ h => axisDeriv_axisPull h

private theorem ckCoordinates_ckDirDeriv (F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q)
    (v : ℝ × EuclideanPoint q) :
    ckCoordinates (ckDirDeriv F v) = fun p' => fderiv ℝ (ckCoordinates F) p' v := by
  funext p'; simp [ckCoordinates, ckDirDeriv]

private theorem differentiableAt_ckDirDeriv {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q}
    {p' : ℝ × EuclideanPoint q} (hF : ContDiffAt ℝ 2 (ckCoordinates F) p')
    (v : ℝ × EuclideanPoint q) : DifferentiableAt ℝ (ckCoordinates (ckDirDeriv F v)) p' := by
  rw [ckCoordinates_ckDirDeriv]
  exact ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const v)

/-- `∂_w ∂_v F` is the second derivative `D²F(w, v)`. -/
private theorem ckDirDeriv_ckDirDeriv {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q}
    {p' : ℝ × EuclideanPoint q} (hF : ContDiffAt ℝ 2 (ckCoordinates F) p')
    (v w : ℝ × EuclideanPoint q) :
    ckDirDeriv (ckDirDeriv F v) w p' =
      (𝔈 q).symm (fderiv ℝ (fderiv ℝ (ckCoordinates F)) p' w v) := by
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (ckCoordinates F)) p' :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [ckDirDeriv, ckCoordinates_ckDirDeriv, (hasFDerivAt_fderiv_apply hD2 v).fderiv]
  rfl

/-- **`Δ` of `ℝ^{1+q}` through directional derivatives**. -/
private theorem smoothCKLaplacian_eq_ckDirDeriv {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q}
    {p' : ℝ × EuclideanPoint q} (hF : ContDiffAt ℝ 2 (ckCoordinates F) p') :
    smoothCKLaplacian F p' = ckDirDeriv (ckDirDeriv F (1, 0)) (1, 0) p' +
      ∑ j, ckDirDeriv (ckDirDeriv F (0, standardBasisVector j)) (0, standardBasisVector j) p' := by
  apply (𝔈 q).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKLaplacian hF, map_add, map_sum]
  simp only [ckDirDeriv_ckDirDeriv hF, LinearEquiv.apply_symm_apply]

/-- **`(⟨t, ∂ₓ⟩² + Δ_y)(Ψ_t ∘ F ∘ π_t) = Ψ_t(Δ F) ∘ π_t`** for `F` of class `C²`. -/
theorem axisLaplacian_axisPull {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : ContDiffAt ℝ 2 (ckCoordinates F) (axisProj q t X)) :
    axisLaplacian t (axisPull t F) X = axisPull t (smoothCKLaplacian F) X := by
  have h1 : axisDeriv q t (axisDeriv q t (axisPull t F)) X =
      axisDeriv q t (axisPull t (ckDirDeriv F (1, 0))) X := by
    simp only [axisDeriv]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smoothPartial_congr_of_eventuallyEq _ (axisDeriv_axisPull_eventuallyEq hF)]
  have h2 : ∀ j : Fin q, smoothPartial (Fin.natAdd p j) (smoothPartial (Fin.natAdd p j)
      (axisPull t F)) X = axisPull t (ckDirDeriv (ckDirDeriv F (0, standardBasisVector j))
        (0, standardBasisVector j)) X := fun j => by
    rw [smoothPartial_congr_of_eventuallyEq _ (smoothPartial_axisPull_eventuallyEq hF _),
      smoothPartial_axisPull (differentiableAt_ckDirDeriv hF _), axisProj_single_natAdd]
    rfl
  rw [axisLaplacian, h1, axisDeriv_axisPull (differentiableAt_ckDirDeriv hF _),
    secondBlockLaplacian]
  simp only [h2, axisPull, smoothCKLaplacian_eq_ckDirDeriv hF, map_add, map_sum]

/-- **`(Δₓ + Δ_y)(Ψ_t ∘ F ∘ π_t) = Ψ_t(Δ F) ∘ π_t`** for `F` smooth near `π_t X`: on functions of
`(⟨x, t⟩, y)`, `Δₓ = ⟨t, ∂ₓ⟩²` ([PS15, proof of Theorem 4]). -/
theorem smoothLaplacian_axisPull {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {U : Set (ℝ × EuclideanPoint q)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ (ckCoordinates F) U) {X : EuclideanPoint (p + q)}
    (hX : axisProj q t X ∈ U) :
    smoothLaplacian (axisPull t F) X = axisPull t (smoothCKLaplacian F) X := by
  have hF2 : ContDiffAt ℝ 2 (ckCoordinates F) (axisProj q t X) :=
    (hF.contDiffAt (hU.mem_nhds hX)).of_le (by simp)
  have hs := cliffordSmoothOn_smoothLaplacian_eqOn_sum (contDiffOn_axisPull (t := t) hF)
    (hU.preimage (axisProj q t).continuous) hX
  rw [hs]
  dsimp only
  rw [Fin.sum_univ_add, ← axisLaplacian_axisPull hF2, axisLaplacian, secondBlockLaplacian]
  congr 1
  have h1 : ∀ i : Fin p, smoothPartial (Fin.castAdd q i) (smoothPartial (Fin.castAdd q i)
      (axisPull t F)) X = (spherePoint t i * spherePoint t i) •
        axisPull t (ckDirDeriv (ckDirDeriv F (1, 0)) (1, 0)) X := fun i => by
    rw [smoothPartial_congr_of_eventuallyEq _ (smoothPartial_axisPull_eventuallyEq hF2 _),
      smoothPartial_axisPull (differentiableAt_ckDirDeriv hF2 _), axisProj_single_castAdd,
      axisPull, ckDirDeriv_ckDirDeriv hF2, ckDirDeriv_ckDirDeriv hF2,
      show ((spherePoint t i, 0) : ℝ × EuclideanPoint q) =
        spherePoint t i • ((1 : ℝ), (0 : EuclideanPoint q)) by simp,
      ContinuousLinearMap.map_smul]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul]
  have h2 : axisDeriv q t (axisDeriv q t (axisPull t F)) X =
      axisPull t (ckDirDeriv (ckDirDeriv F (1, 0)) (1, 0)) X := by
    rw [← axisDeriv_axisPull (differentiableAt_ckDirDeriv hF2 _)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smoothPartial_congr_of_eventuallyEq _ (axisDeriv_axisPull_eventuallyEq hF2)]
  rw [h2]
  simp only [h1, ← Finset.sum_smul, sum_spherePoint_sq, one_smul]

/-! ## Even and odd parts -/

/-- The even part `Q⁺ = (Q + α(Q))/2` of a `Cl_{0,q}`-valued function. -/
def evenPart (Q : EuclideanPoint q → EuclideanCliffordAlgebra q) (y : EuclideanPoint q) :
    EuclideanCliffordAlgebra q :=
  (1 / 2 : ℝ) • (Q y + CliffordAlgebra.involute (Q y))

/-- The odd part `Q⁻ = (Q − α(Q))/2` of a `Cl_{0,q}`-valued function. -/
def oddPart (Q : EuclideanPoint q → EuclideanCliffordAlgebra q) (y : EuclideanPoint q) :
    EuclideanCliffordAlgebra q :=
  (1 / 2 : ℝ) • (Q y - CliffordAlgebra.involute (Q y))

theorem evenPart_add_oddPart (Q : EuclideanPoint q → EuclideanCliffordAlgebra q)
    (y : EuclideanPoint q) : evenPart Q y + oddPart Q y = Q y := by
  simp only [evenPart, oddPart, ← smul_add]
  rw [add_add_sub_cancel, ← two_smul ℝ, smul_smul]
  norm_num

private theorem axisHom_of_involute_eq (t : unitSphere p) {a : EuclideanCliffordAlgebra q}
    (h : CliffordAlgebra.involute a = a) : axisHom t a = secondBlockHom p q a := by
  rw [axisHom_eq, h, sub_self, smul_zero, map_zero, zero_mul, add_zero, ← two_smul ℝ a, smul_smul]
  norm_num

private theorem axisHom_of_involute_eq_neg (t : unitSphere p) {a : EuclideanCliffordAlgebra q}
    (h : CliffordAlgebra.involute a = -a) :
    axisHom t a = secondBlockHom p q a * axisVector q t := by
  rw [axisHom_eq, h, add_neg_cancel, smul_zero, map_zero, zero_add, sub_neg_eq_add,
    ← two_smul ℝ a, smul_smul]
  norm_num

private theorem involute_evenPart (Q : EuclideanPoint q → EuclideanCliffordAlgebra q)
    (y : EuclideanPoint q) : CliffordAlgebra.involute (evenPart Q y) = evenPart Q y := by
  simp only [evenPart, map_smul, map_add, CliffordAlgebra.involute_involute, add_comm]

private theorem involute_oddPart (Q : EuclideanPoint q → EuclideanCliffordAlgebra q)
    (y : EuclideanPoint q) : CliffordAlgebra.involute (oddPart Q y) = -oddPart Q y := by
  simp only [oddPart, map_smul, map_sub, CliffordAlgebra.involute_involute, ← smul_neg, neg_sub]

/-- `a ↦ (a + α(a))/2`. -/
def evenPartMap (q : ℕ) : EuclideanCliffordAlgebra q →ₗ[ℝ] EuclideanCliffordAlgebra q :=
  (1 / 2 : ℝ) • (LinearMap.id + (CliffordAlgebra.involute
      (Q := euclideanQuadraticForm q)).toLinearMap)

/-- `a ↦ (a − α(a))/2`. -/
def oddPartMap (q : ℕ) : EuclideanCliffordAlgebra q →ₗ[ℝ] EuclideanCliffordAlgebra q :=
  (1 / 2 : ℝ) • (LinearMap.id - (CliffordAlgebra.involute
      (Q := euclideanQuadraticForm q)).toLinearMap)

private theorem evenPart_eq (Q : EuclideanPoint q → EuclideanCliffordAlgebra q) :
    evenPart Q = fun y => evenPartMap q (Q y) := by
  funext y; simp [evenPart, evenPartMap]

private theorem oddPart_eq (Q : EuclideanPoint q → EuclideanCliffordAlgebra q) :
    oddPart Q = fun y => oddPartMap q (Q y) := by
  funext y; simp [oddPart, oddPartMap]

private theorem ι_mul_evenPartMap (v : EuclideanPoint q) (a : EuclideanCliffordAlgebra q) :
    CliffordAlgebra.ι _ v * evenPartMap q a = oddPartMap q (CliffordAlgebra.ι _ v * a) := by
  simp only [evenPartMap, oddPartMap, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, map_mul,
    CliffordAlgebra.involute_ι, neg_mul, mul_smul_comm, mul_add]
  module

private theorem ι_mul_oddPartMap (v : EuclideanPoint q) (a : EuclideanCliffordAlgebra q) :
    CliffordAlgebra.ι _ v * oddPartMap q a = evenPartMap q (CliffordAlgebra.ι _ v * a) := by
  simp only [evenPartMap, oddPartMap, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, map_mul,
    CliffordAlgebra.involute_ι, neg_mul, mul_smul_comm, mul_sub]
  module

private theorem cliffordSmooth_comp_linearMap' (L : EuclideanCliffordAlgebra q →ₗ[ℝ]
    EuclideanCliffordAlgebra q) {Q : EuclideanPoint q → EuclideanCliffordAlgebra q}
    (hQ : CliffordSmooth Q) : CliffordSmooth fun y => L (Q y) := by
  change ContDiff ℝ ∞ (cliffordCoordinates fun y => L (Q y))
  rw [cliffordCoordinates_linearMap_comp]
  exact (coordLinearCLM L).contDiff.comp hQ

/-- **The parts of a monogenic function are monogenic**: `∂(Q⁺) = (∂Q)⁻`, `∂(Q⁻) = (∂Q)⁺`. -/
theorem smoothMonogenic_evenPart {Q : EuclideanPoint q → EuclideanCliffordAlgebra q}
    (hQ : SmoothMonogenic Q) : SmoothMonogenic (evenPart Q) := by
  refine ⟨evenPart_eq Q ▸ cliffordSmooth_comp_linearMap' _ hQ.1, ?_⟩
  funext y
  rw [evenPart_eq, smoothDirac]
  simp only [smoothPartial_comp_linearMap _ hQ.1, smul_eq_mul, ι_mul_evenPartMap, ← map_sum]
  have h := congrFun hQ.2 y
  simp only [smoothDirac, smul_eq_mul] at h
  rw [h]; exact map_zero _

theorem smoothMonogenic_oddPart {Q : EuclideanPoint q → EuclideanCliffordAlgebra q}
    (hQ : SmoothMonogenic Q) : SmoothMonogenic (oddPart Q) := by
  refine ⟨oddPart_eq Q ▸ cliffordSmooth_comp_linearMap' _ hQ.1, ?_⟩
  funext y
  rw [oddPart_eq, smoothDirac]
  simp only [smoothPartial_comp_linearMap _ hQ.1, smul_eq_mul, ι_mul_oddPartMap, ← map_sum]
  have h := congrFun hQ.2 y
  simp only [smoothDirac, smul_eq_mul] at h
  rw [h]; exact map_zero _

theorem smoothEuler_evenPart {lam : ℝ} {Q : EuclideanPoint q → EuclideanCliffordAlgebra q}
    (hQ : CliffordSmooth Q) (hE : ∀ y, smoothEuler Q y = lam • Q y) (y : EuclideanPoint q) :
    smoothEuler (evenPart Q) y = lam • evenPart Q y := by
  rw [evenPart_eq, smoothEuler]
  simp only [smoothPartial_comp_linearMap _ hQ]
  simp only [← map_smul, ← map_sum]
  rw [← smoothEuler, hE, map_smul]

theorem smoothEuler_oddPart {lam : ℝ} {Q : EuclideanPoint q → EuclideanCliffordAlgebra q}
    (hQ : CliffordSmooth Q) (hE : ∀ y, smoothEuler Q y = lam • Q y) (y : EuclideanPoint q) :
    smoothEuler (oddPart Q) y = lam • oddPart Q y := by
  rw [oddPart_eq, smoothEuler]
  simp only [smoothPartial_comp_linearMap _ hQ]
  simp only [← map_smul, ← map_sum]
  rw [← smoothEuler, hE, map_smul]

/-! ## Linearity of the operators -/

section Linearity

variable {n : ℕ} {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} {X : EuclideanPoint n}

/-- `∂ᵢ(f − g c) = ∂ᵢf − (∂ᵢg) c` at a point of differentiability. -/
private theorem smoothPartial_sub_mul_apply (i : Fin n) (c : EuclideanCliffordAlgebra n)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) X)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) X) :
    smoothPartial i (fun Y => f Y - g Y * c) X = smoothPartial i f X - smoothPartial i g X * c := by
  have hL : ∀ Y, f Y - g Y * c = f Y + (LinearMap.mulRight ℝ (-c)) (g Y) := fun Y => by
    simp [sub_eq_add_neg]
  have hdg : DifferentiableAt ℝ (cliffordCoordinates fun Y =>
      LinearMap.mulRight ℝ (-c) (g Y)) X := by
    rw [cliffordCoordinates_linearMap_comp]
    exact (coordLinearCLM _).differentiableAt.comp X hg
  simp only [hL]
  rw [smoothPartial_add_apply i hf hdg, smoothPartial_linearMap_apply i _ hg]
  simp [sub_eq_add_neg]

variable {W : Set (EuclideanPoint n)}

theorem CliffordSmoothOn.sub_mul (hf : CliffordSmoothOn f W) (hg : CliffordSmoothOn g W)
    (c : EuclideanCliffordAlgebra n) : CliffordSmoothOn (fun Y => f Y - g Y * c) W := by
  have hL : (fun Y => f Y - g Y * c) = fun Y => f Y + (LinearMap.mulRight ℝ (-c)) (g Y) := by
    funext Y; simp [sub_eq_add_neg]
  rw [hL]
  exact hf.add (hg.comp_linearMap _)

private theorem smoothPartial_sub_mul_eqOn (hW : IsOpen W) (hf : CliffordSmoothOn f W)
    (hg : CliffordSmoothOn g W) (c : EuclideanCliffordAlgebra n) (i : Fin n) :
    EqOn (smoothPartial i (fun Y => f Y - g Y * c))
      (fun Y => smoothPartial i f Y - smoothPartial i g Y * c) W := fun _ hY =>
  smoothPartial_sub_mul_apply i c (hf.differentiableAt hW hY) (hg.differentiableAt hW hY)

/-- `Δ(f − g c) = Δf − (Δg) c` on an open set where `f`, `g` are smooth. -/
theorem smoothLaplacian_sub_mul_eqOn (hW : IsOpen W) (hf : CliffordSmoothOn f W)
    (hg : CliffordSmoothOn g W) (c : EuclideanCliffordAlgebra n) :
    EqOn (smoothLaplacian (fun Y => f Y - g Y * c))
      (fun Y => smoothLaplacian f Y - smoothLaplacian g Y * c) W := fun Y hY => by
  change smoothLaplacian (fun Y => f Y - g Y * c) Y = smoothLaplacian f Y - smoothLaplacian g Y * c
  rw [cliffordSmoothOn_smoothLaplacian_eqOn_sum (hf.sub_mul hg c) hW hY,
    cliffordSmoothOn_smoothLaplacian_eqOn_sum hf hW hY,
    cliffordSmoothOn_smoothLaplacian_eqOn_sum hg hW hY]
  dsimp only
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_congr_of_eventuallyEq i
    ((smoothPartial_sub_mul_eqOn hW hf hg c i).eventuallyEq_of_mem (hW.mem_nhds hY)),
    smoothPartial_sub_mul_eqOn hW (hf.smoothPartial hW i) (hg.smoothPartial hW i) c i hY]

end Linearity

section AxisLinearity

variable {f g : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q)}
    {X : EuclideanPoint (p + q)}

private theorem axisDirac_sub_mul_apply (t : unitSphere p) (c : EuclideanCliffordAlgebra (p + q))
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) X)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) X) :
    axisDirac t (fun Y => f Y - g Y * c) X = axisDirac t f X - axisDirac t g X * c := by
  simp only [axisDirac, axisDeriv, smoothBlockDirac, smoothPartial_sub_mul_apply _ c hf hg,
    smul_sub, mul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← mul_assoc, ← Finset.sum_mul]
  noncomm_ring

private theorem smoothDirac_sub_mul_apply (c : EuclideanCliffordAlgebra (p + q))
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) X)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) X) :
    smoothDirac (fun Y => f Y - g Y * c) X = smoothDirac f X - smoothDirac g X * c := by
  simp only [smoothDirac, smoothPartial_sub_mul_apply _ c hf hg, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]

theorem axisDeriv_congr_of_eventuallyEq (t : unitSphere p) (h : f =ᶠ[𝓝 X] g) :
    axisDeriv q t f X = axisDeriv q t g X :=
  Finset.sum_congr rfl fun i _ => by rw [smoothPartial_congr_of_eventuallyEq _ h]

private theorem axisDeriv_sub_mul_apply (t : unitSphere p) (c : EuclideanCliffordAlgebra (p + q))
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) X)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) X) :
    axisDeriv q t (fun Y => f Y - g Y * c) X = axisDeriv q t f X - axisDeriv q t g X * c := by
  simp only [axisDeriv, smoothPartial_sub_mul_apply _ c hf hg, smul_sub, Finset.sum_sub_distrib,
    ← smul_mul_assoc, ← Finset.sum_mul]

private theorem CliffordSmoothOn.axisDeriv {W : Set (EuclideanPoint (p + q))} (hW : IsOpen W)
    (hf : CliffordSmoothOn f W) (t : unitSphere p) : CliffordSmoothOn (axisDeriv q t f) W := by
  have : ∀ s : Finset (Fin p), CliffordSmoothOn
      (fun Z => ∑ i ∈ s, spherePoint t i
          • CliffordAnalysis.smoothPartial (Fin.castAdd q i) f Z) W := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (cliffordSmoothOn_const (n := p + q)
        (0 : EuclideanCliffordAlgebra (p + q)) W)
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((hf.smoothPartial hW _).real_smul _).add ih
  exact this Finset.univ

private theorem axisLaplacian_sub_mul_eqOn {W : Set (EuclideanPoint (p + q))} (hW : IsOpen W)
    (hf : CliffordSmoothOn f W) (hg : CliffordSmoothOn g W) (t : unitSphere p)
    (c : EuclideanCliffordAlgebra (p + q)) :
    EqOn (axisLaplacian t (fun Y => f Y - g Y * c))
      (fun Y => axisLaplacian t f Y - axisLaplacian t g Y * c) W := fun Y hY => by
  have h1 : EqOn (axisDeriv q t (fun Y => f Y - g Y * c))
      (fun Y => axisDeriv q t f Y - axisDeriv q t g Y * c) W := fun Z hZ =>
    axisDeriv_sub_mul_apply t c (hf.differentiableAt hW hZ) (hg.differentiableAt hW hZ)
  have hA : axisDeriv q t (axisDeriv q t (fun Y => f Y - g Y * c)) Y =
      axisDeriv q t (axisDeriv q t f) Y - axisDeriv q t (axisDeriv q t g) Y * c := by
    rw [axisDeriv_congr_of_eventuallyEq t (h1.eventuallyEq_of_mem (hW.mem_nhds hY)),
      axisDeriv_sub_mul_apply t c ((hf.axisDeriv hW t).differentiableAt hW hY)
        ((hg.axisDeriv hW t).differentiableAt hW hY)]
  have hB : ∀ j : Fin q, smoothPartial (Fin.natAdd p j) (smoothPartial (Fin.natAdd p j)
      (fun Y => f Y - g Y * c)) Y = smoothPartial (Fin.natAdd p j)
        (smoothPartial (Fin.natAdd p j) f) Y - smoothPartial (Fin.natAdd p j)
          (smoothPartial (Fin.natAdd p j) g) Y * c := fun j => by
    rw [smoothPartial_congr_of_eventuallyEq _ ((smoothPartial_sub_mul_eqOn hW hf hg c
      _).eventuallyEq_of_mem (hW.mem_nhds hY)), smoothPartial_sub_mul_eqOn hW
      (hf.smoothPartial hW _) (hg.smoothPartial hW _) c _ hY]
  simp only [axisLaplacian, secondBlockLaplacian, hA, hB, Finset.sum_sub_distrib,
    ← Finset.sum_mul, add_mul]
  abel

end AxisLinearity

/-! ## The functions `(u(θ, ρ) − t ν v(θ, ρ)) Q(y)` -/

/-- The second block `y` of `X = x + y`. -/
def secondBlockPart (p : ℕ) (X : EuclideanPoint (p + q)) : EuclideanPoint q :=
  fun j => X (Fin.natAdd p j)

theorem axisProj_snd (t : unitSphere p) (X : EuclideanPoint (p + q)) :
    (axisProj q t X).2 = secondBlockPart p X := by
  rw [axisProj_apply]; rfl

/-- **`ν = y/|y|`**, in `Cl_{0,p+q}`. -/
def secondBlockUnit (p : ℕ) (X : EuclideanPoint (p + q)) : EuclideanCliffordAlgebra (p + q) :=
  (Real.sqrt (euclideanNormSq (secondBlockPart p X)))⁻¹ •
    secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X))

/-- **The function `(u(θ, ρ) − t ν v(θ, ρ)) Q(y)`** of [PS15, (2)], `θ = ⟨x, t⟩`, `ρ = |y|`,
`ν = y/ρ`, for `u`, `v` functions of `(θ, ρ)` and `Q` with values in `Cl_{0,q}`, embedded by
`e_j ↦ e_{p+j}`. -/
def axisMul (t : unitSphere p) (u v : (Fin 2 → ℝ) → ℝ)
    (Q : EuclideanPoint q → EuclideanCliffordAlgebra q) (X : EuclideanPoint (p + q)) :
    EuclideanCliffordAlgebra (p + q) :=
  (u (radialPlanePoint (axisProj q t X).1 (Real.sqrt (euclideanNormSq (secondBlockPart p X)))) • 1 -
    v (radialPlanePoint (axisProj q t X).1 (Real.sqrt (euclideanNormSq (secondBlockPart p X)))) •
      (axisVector q t * secondBlockUnit p X)) * secondBlockHom p q (Q (secondBlockPart p X))

/-- **The domain** `Ω = {X : (⟨x, t⟩, |y|) ∈ Ξ}`. -/
def axisDomain (q : ℕ) (t : unitSphere p) (Ξ : Set (Fin 2 → ℝ)) : Set (EuclideanPoint (p + q)) :=
  axisProj q t ⁻¹' radialAxialDomain q Ξ

theorem isOpen_axisDomain {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1)
    (t : unitSphere p) : IsOpen (axisDomain q t Ξ) :=
  (isOpen_radialAxialDomain hΞ hpos).preimage (axisProj q t).continuous

/-- **`(u − tνv) Q = Ψ_t((u + ωv) Q⁺) − Ψ_t((u + ωv) Q⁻) t`**. -/
theorem axisMul_eq_sub (t : unitSphere p) (u v : (Fin 2 → ℝ) → ℝ)
    (Q : EuclideanPoint q → EuclideanCliffordAlgebra q) :
    axisMul t u v Q = fun X => axisPull t (radialAxialMul q u v (evenPart Q)) X -
      axisPull t (radialAxialMul q u v (oddPart Q)) X * axisVector q t := by
  funext X
  simp only [axisPull, radialAxialMul, axisMul, axisProj_snd, map_mul, map_add, map_smul,
    map_one, axisHom_of_involute_eq t (involute_evenPart Q _),
    axisHom_of_involute_eq_neg t (involute_oddPart Q _), axisHom_ι]
  simp only [secondBlockUnit]
  set T := axisVector q t
  have hT : T * T = -1 := axisVector_mul_self t
  have hyT : ∀ y : EuclideanPoint q, secondBlockHom p q (CliffordAlgebra.ι _ y) * T =
      -(T * secondBlockHom p q (CliffordAlgebra.ι _ y)) := fun y => by
    rw [axisVector_mul_secondBlockHom, CliffordAlgebra.involute_ι, map_neg, neg_mul, neg_neg]
  rw [← evenPart_add_oddPart Q (secondBlockPart p X), map_add]
  simp only [mul_smul_comm, hyT]
  have hBT : ∀ Z B : EuclideanCliffordAlgebra (p + q), Z * (B * T) * T = -(Z * B) := fun Z B => by
    rw [mul_assoc, mul_assoc, hT, mul_neg_one, mul_neg]
  rw [hBT]
  simp only [smul_neg, sub_eq_add_neg, add_mul, mul_add, smul_mul_assoc, one_mul, neg_mul,
    neg_neg, neg_add]

theorem axisLaplacian_congr_of_eventuallyEq (t : unitSphere p)
    {f g : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q)} {X : EuclideanPoint (p + q)}
    (h : f =ᶠ[𝓝 X] g) : axisLaplacian t f X = axisLaplacian t g X := by
  have h1 : axisDeriv q t f =ᶠ[𝓝 X] axisDeriv q t g := by
    filter_upwards [Filter.Eventually.eventually_nhds h] with Y hY
    exact axisDeriv_congr_of_eventuallyEq t hY
  rw [axisLaplacian, axisLaplacian, axisDeriv_congr_of_eventuallyEq t h1, secondBlockLaplacian,
    secondBlockLaplacian]
  exact congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun j _ =>
      smoothPartial_congr_of_eventuallyEq _
    (smoothPartial_eventuallyEq_of_eventuallyEq _ h))

/-! ## The operators on `(u − tνv) Q` -/

section AxisMul

variable {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1) {lam : ℝ}
  {Q : EuclideanPoint q → EuclideanCliffordAlgebra q} (hQ : SmoothMonogenic Q)
  (hE : ∀ y, smoothEuler Q y = lam • Q y) (t : unitSphere p)
include hΞ hpos hQ hE

/-- **[PS15, proof of Lemma 1]**: for `u`, `v` of class `C¹` on `Ξ`, on `Ω`,
`(⟨t, ∂ₓ⟩ − t∂_y)[(u − tνv) Q] = (∂_θu − ∂_ρv − ((q + 2λ − 1)/ρ) v − tν(∂_θv + ∂_ρu)) Q`. -/
theorem axisDirac_axisMul {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ 1 u Ξ)
    (hv : ContDiffOn ℝ 1 v Ξ) :
    EqOn (axisDirac t (axisMul t u v Q))
      (axisMul t (fun s => coordDeriv 0 u s - coordDeriv 1 v s - (q + 2 * lam - 1) / s 1 * v s)
        (fun s => coordDeriv 0 v s + coordDeriv 1 u s) Q) (axisDomain q t Ξ) := fun X hX => by
  have hU := isOpen_radialAxialDomain (m := q) hΞ hpos
  have hd : ∀ {R : EuclideanPoint q → EuclideanCliffordAlgebra q}, CliffordSmooth R →
      DifferentiableAt ℝ (ckCoordinates (radialAxialMul q u v R)) (axisProj q t X) := fun hR =>
    ((contDiffOn_ckCoordinates_radialAxialMul (k := 1) hpos hu hv hR).contDiffAt
      (hU.mem_nhds hX)).differentiableAt one_ne_zero
  rw [axisMul_eq_sub, axisDirac_sub_mul_apply t _ (differentiableAt_axisPull
      (hd (smoothMonogenic_evenPart hQ).1)) (differentiableAt_axisPull
      (hd (smoothMonogenic_oddPart hQ).1)), axisDirac_axisPull (hd (smoothMonogenic_evenPart hQ).1),
    axisDirac_axisPull (hd (smoothMonogenic_oddPart hQ).1), axisMul_eq_sub]
  simp only [axisPull]
  rw [smoothCKDirac_radialAxialMul hΞ hpos hu hv (smoothMonogenic_evenPart hQ)
      (smoothEuler_evenPart hQ.1 hE) hX,
    smoothCKDirac_radialAxialMul hΞ hpos hu hv (smoothMonogenic_oddPart hQ)
      (smoothEuler_oddPart hQ.1 hE) hX]

/-- **`(∂ₓ + ∂_y)[(u − tνv) Q] = t (∂_θu − ∂_ρv − ((q + 2λ − 1)/ρ) v − tν(∂_θv + ∂_ρu)) Q`** on
`Ω`, for `u`, `v` of class `C¹` on `Ξ`. -/
theorem smoothDirac_axisMul {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ 1 u Ξ)
    (hv : ContDiffOn ℝ 1 v Ξ) :
    EqOn (smoothDirac (axisMul t u v Q))
      (fun X => axisVector q t * axisMul t
        (fun s => coordDeriv 0 u s - coordDeriv 1 v s - (q + 2 * lam - 1) / s 1 * v s)
        (fun s => coordDeriv 0 v s + coordDeriv 1 u s) Q X) (axisDomain q t Ξ) := fun X hX => by
  have hU := isOpen_radialAxialDomain (m := q) hΞ hpos
  have hd : ∀ {R : EuclideanPoint q → EuclideanCliffordAlgebra q}, CliffordSmooth R →
      DifferentiableAt ℝ (ckCoordinates (radialAxialMul q u v R)) (axisProj q t X) := fun hR =>
    ((contDiffOn_ckCoordinates_radialAxialMul (k := 1) hpos hu hv hR).contDiffAt
      (hU.mem_nhds hX)).differentiableAt one_ne_zero
  rw [axisMul_eq_sub, smoothDirac_sub_mul_apply _ (differentiableAt_axisPull
      (hd (smoothMonogenic_evenPart hQ).1)) (differentiableAt_axisPull
      (hd (smoothMonogenic_oddPart hQ).1)),
          smoothDirac_axisPull (hd (smoothMonogenic_evenPart hQ).1),
    smoothDirac_axisPull (hd (smoothMonogenic_oddPart hQ).1), axisMul_eq_sub]
  simp only [axisPull]
  rw [smoothCKDirac_radialAxialMul hΞ hpos hu hv (smoothMonogenic_evenPart hQ)
      (smoothEuler_evenPart hQ.1 hE) hX,
    smoothCKDirac_radialAxialMul hΞ hpos hu hv (smoothMonogenic_oddPart hQ)
      (smoothEuler_oddPart hQ.1 hE) hX, mul_sub, mul_assoc]

omit hΞ hQ hE in
private theorem cliffordSmoothOn_axisPull_radialAxialMul {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ξ) (hv : ContDiffOn ℝ ∞ v Ξ)
    {R : EuclideanPoint q → EuclideanCliffordAlgebra q} (hR : CliffordSmooth R) :
    CliffordSmoothOn (axisPull t (radialAxialMul q u v R)) (axisDomain q t Ξ) :=
  contDiffOn_axisPull (contDiffOn_ckCoordinates_radialAxialMul (k := ⊤) hpos hu hv hR)

/-- **`(⟨t, ∂ₓ⟩² + Δ_y)[(u − tνv) Q] = ((Δ_z + cD) u − tν (Δ_z + cD̄) v) Q`** on `Ω`,
`c = q + 2λ − 1`, for `u`, `v` smooth on `Ξ`. -/
theorem axisLaplacian_axisMul {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hv : ContDiffOn ℝ ∞ v Ξ) :
    EqOn (axisLaplacian t (axisMul t u v Q))
      (axisMul t (planeRadialLaplacian (q + 2 * lam - 1) u)
        (planeRadialLaplacian' (q + 2 * lam - 1) v) Q) (axisDomain q t Ξ) := fun X hX => by
  have hU := isOpen_radialAxialDomain (m := q) hΞ hpos
  have h2 : ∀ {R : EuclideanPoint q → EuclideanCliffordAlgebra q}, CliffordSmooth R →
      ContDiffAt ℝ 2 (ckCoordinates (radialAxialMul q u v R)) (axisProj q t X) := fun hR =>
    ((contDiffOn_ckCoordinates_radialAxialMul (k := ⊤) hpos hu hv hR).contDiffAt
      (hU.mem_nhds hX)).of_le (by simp)
  rw [axisMul_eq_sub, axisLaplacian_sub_mul_eqOn (isOpen_axisDomain hΞ hpos t)
      (cliffordSmoothOn_axisPull_radialAxialMul hpos t hu hv
        (smoothMonogenic_evenPart hQ).1)
      (cliffordSmoothOn_axisPull_radialAxialMul hpos t hu hv
        (smoothMonogenic_oddPart hQ).1) t _ hX,
    axisMul_eq_sub]
  dsimp only
  rw [axisLaplacian_axisPull (h2 (smoothMonogenic_evenPart hQ).1),
    axisLaplacian_axisPull (h2 (smoothMonogenic_oddPart hQ).1)]
  simp only [axisPull]
  have e1 := smoothCKLaplacian_iterate_radialAxialMul hΞ hpos hu hv (smoothMonogenic_evenPart hQ)
    (smoothEuler_evenPart hQ.1 hE) 1 hX
  have e2 := smoothCKLaplacian_iterate_radialAxialMul hΞ hpos hu hv (smoothMonogenic_oddPart hQ)
    (smoothEuler_oddPart hQ.1 hE) 1 hX
  simp only [Function.iterate_one] at e1 e2
  rw [e1, e2]

/-- **`(Δₓ + Δ_y)[(u − tνv) Q] = ((Δ_z + cD) u − tν (Δ_z + cD̄) v) Q`** on `Ω`. -/
theorem smoothLaplacian_axisMul {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hv : ContDiffOn ℝ ∞ v Ξ) :
    EqOn (smoothLaplacian (axisMul t u v Q))
      (axisMul t (planeRadialLaplacian (q + 2 * lam - 1) u)
        (planeRadialLaplacian' (q + 2 * lam - 1) v) Q) (axisDomain q t Ξ) := fun X hX => by
  have hU := isOpen_radialAxialDomain (m := q) hΞ hpos
  rw [axisMul_eq_sub, smoothLaplacian_sub_mul_eqOn (isOpen_axisDomain hΞ hpos t)
      (cliffordSmoothOn_axisPull_radialAxialMul hpos t hu hv
        (smoothMonogenic_evenPart hQ).1)
      (cliffordSmoothOn_axisPull_radialAxialMul hpos t hu hv
        (smoothMonogenic_oddPart hQ).1) _ hX,
    axisMul_eq_sub]
  dsimp only
  rw [smoothLaplacian_axisPull hU (contDiffOn_ckCoordinates_radialAxialMul (k := ⊤) hpos hu hv
      (smoothMonogenic_evenPart hQ).1) hX,
    smoothLaplacian_axisPull hU (contDiffOn_ckCoordinates_radialAxialMul (k := ⊤) hpos hu hv
      (smoothMonogenic_oddPart hQ).1) hX]
  simp only [axisPull]
  have e1 := smoothCKLaplacian_iterate_radialAxialMul hΞ hpos hu hv (smoothMonogenic_evenPart hQ)
    (smoothEuler_evenPart hQ.1 hE) 1 hX
  have e2 := smoothCKLaplacian_iterate_radialAxialMul hΞ hpos hu hv (smoothMonogenic_oddPart hQ)
    (smoothEuler_oddPart hQ.1 hE) 1 hX
  simp only [Function.iterate_one] at e1 e2
  rw [e1, e2]

/-- **`(⟨t, ∂ₓ⟩² + Δ_y)ⁿ[(u − tνv) Q] = ((Δ_z + cD)ⁿ u − tν (Δ_z + cD̄)ⁿ v) Q`** on `Ω`. -/
theorem axisLaplacian_iterate_axisMul {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hv : ContDiffOn ℝ ∞ v Ξ) (n : ℕ) :
    EqOn ((axisLaplacian t)^[n] (axisMul t u v Q))
      (axisMul t ((planeRadialLaplacian (q + 2 * lam - 1))^[n] u)
        ((planeRadialLaplacian' (q + 2 * lam - 1))^[n] v) Q) (axisDomain q t Ξ) := by
  have hpos' : ∀ s ∈ Ξ, s 1 ≠ 0 := fun s hs => (hpos s hs).ne'
  induction n with
  | zero => intro X _; rfl
  | succ n ih =>
      intro X hX
      rw [Function.iterate_succ_apply', axisLaplacian_congr_of_eventuallyEq t
        (ih.eventuallyEq_of_mem ((isOpen_axisDomain hΞ hpos t).mem_nhds hX)),
        axisLaplacian_axisMul hΞ hpos hQ hE t
          (contDiffOn_planeRadialLaplacian_iterate hΞ hpos' hu _ n).1
          (contDiffOn_planeRadialLaplacian_iterate hΞ hpos' hv _ n).2 hX,
        Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- **`(Δₓ + Δ_y)ⁿ[(u − tνv) Q] = ((Δ_z + cD)ⁿ u − tν (Δ_z + cD̄)ⁿ v) Q`** on `Ω`. -/
theorem smoothLaplacian_iterate_axisMul {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hv : ContDiffOn ℝ ∞ v Ξ) (n : ℕ) :
    EqOn (smoothLaplacian^[n] (axisMul t u v Q))
      (axisMul t ((planeRadialLaplacian (q + 2 * lam - 1))^[n] u)
        ((planeRadialLaplacian' (q + 2 * lam - 1))^[n] v) Q) (axisDomain q t Ξ) := by
  have hpos' : ∀ s ∈ Ξ, s 1 ≠ 0 := fun s hs => (hpos s hs).ne'
  induction n with
  | zero => intro X _; rfl
  | succ n ih =>
      intro X hX
      rw [Function.iterate_succ_apply', smoothLaplacian_congr_of_eventuallyEq
        (ih.eventuallyEq_of_mem ((isOpen_axisDomain hΞ hpos t).mem_nhds hX)),
        smoothLaplacian_axisMul hΞ hpos hQ hE t
          (contDiffOn_planeRadialLaplacian_iterate hΞ hpos' hu _ n).1
          (contDiffOn_planeRadialLaplacian_iterate hΞ hpos' hv _ n).2 hX,
        Function.iterate_succ_apply', Function.iterate_succ_apply']

omit hΞ hE in
/-- `(u − tνv) Q` is smooth on `Ω` for `u`, `v` smooth on `Ξ`. -/
theorem cliffordSmoothOn_axisMul {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hv : ContDiffOn ℝ ∞ v Ξ) : CliffordSmoothOn (axisMul t u v Q) (axisDomain q t Ξ) := by
  rw [axisMul_eq_sub]
  exact (cliffordSmoothOn_axisPull_radialAxialMul hpos t hu hv
    (smoothMonogenic_evenPart hQ).1).sub_mul (cliffordSmoothOn_axisPull_radialAxialMul hpos
      t hu hv (smoothMonogenic_oddPart hQ).1) _

end AxisMul

/-! ## The operator `⟨t, ∂ₓ⟩² + Δ_y` on `C²` lifts -/

section CTwo

variable {n : ℕ}

/-- `∂ᵢ(a f − a g c) = a ∂ᵢf − a (∂ᵢg) c` at a point of differentiability. -/
private theorem smoothPartial_mul_sub_mul_apply (i : Fin n) (a c : EuclideanCliffordAlgebra n)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} {X : EuclideanPoint n}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) X)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) X) :
    smoothPartial i (fun Y => a * f Y - a * g Y * c) X =
      a * smoothPartial i f X - a * smoothPartial i g X * c := by
  set L₁ : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n := LinearMap.mulLeft ℝ a
  set L₂ : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
    -(LinearMap.mulRight ℝ c ∘ₗ LinearMap.mulLeft ℝ a)
  have hL : (fun Y => a * f Y - a * g Y * c) = fun Y => L₁ (f Y) + L₂ (g Y) := by
    funext Y; simp [L₁, L₂, sub_eq_add_neg]
  have hd : ∀ (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
      {h : EuclideanPoint n → EuclideanCliffordAlgebra n},
      DifferentiableAt ℝ (cliffordCoordinates h) X →
        DifferentiableAt ℝ (cliffordCoordinates fun Y => L (h Y)) X := fun L h hh => by
    rw [cliffordCoordinates_linearMap_comp]; exact (coordLinearCLM L).differentiableAt.comp X hh
  rw [hL, smoothPartial_add_apply i (hd L₁ hf) (hd L₂ hg), smoothPartial_linearMap_apply i _ hf,
    smoothPartial_linearMap_apply i _ hg]
  simp [L₁, L₂, sub_eq_add_neg]

end CTwo

private theorem axisDeriv_mul_sub_mul_apply (t : unitSphere p)
    (a c : EuclideanCliffordAlgebra (p + q))
    {f g : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q)} {X : EuclideanPoint (p + q)}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) X)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) X) :
    axisDeriv q t (fun Y => a * f Y - a * g Y * c) X =
      a * axisDeriv q t f X - a * axisDeriv q t g X * c := by
  simp only [axisDeriv, smoothPartial_mul_sub_mul_apply _ a c hf hg, smul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **`(⟨t, ∂ₓ⟩² + Δ_y)(a Ψ_t(F) − a Ψ_t(G) c) = a Ψ_t(ΔF) − a Ψ_t(ΔG) c`** for `F`, `G` of class
`C²` near `π_t X`. -/
theorem axisLaplacian_axisPull_mul_sub_mul {t : unitSphere p}
    {F G : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : ContDiffAt ℝ 2 (ckCoordinates F) (axisProj q t X))
    (hG : ContDiffAt ℝ 2 (ckCoordinates G) (axisProj q t X))
        (a c : EuclideanCliffordAlgebra (p + q)) :
    axisLaplacian t (fun Y => a * axisPull t F Y - a * axisPull t G Y * c) X =
      a * axisPull t (smoothCKLaplacian F) X - a * axisPull t (smoothCKLaplacian G) X * c := by
  have hev := (eventually_differentiableAt hF).and (eventually_differentiableAt hG)
  have h1 : axisDeriv q t (fun Y => a * axisPull t F Y - a * axisPull t G Y * c) =ᶠ[𝓝 X]
      fun Y => a * axisPull t (ckDirDeriv F (1, 0)) Y - a
          * axisPull t (ckDirDeriv G (1, 0)) Y * c :=
    hev.mono fun Y h => by
      rw [axisDeriv_mul_sub_mul_apply t a c (differentiableAt_axisPull h.1)
        (differentiableAt_axisPull h.2), axisDeriv_axisPull h.1, axisDeriv_axisPull h.2]
  have h2 : ∀ j : Fin q, smoothPartial (Fin.natAdd p j)
      (fun Y => a * axisPull t F Y - a * axisPull t G Y * c) =ᶠ[𝓝 X] fun Y =>
        a * axisPull t (ckDirDeriv F (0, standardBasisVector j)) Y -
          a * axisPull t (ckDirDeriv G (0, standardBasisVector j)) Y * c := fun j =>
    hev.mono fun Y h => by
      rw [smoothPartial_mul_sub_mul_apply _ a c (differentiableAt_axisPull h.1)
        (differentiableAt_axisPull h.2), smoothPartial_natAdd_axisPull h.1,
        smoothPartial_natAdd_axisPull h.2]
      rfl
  rw [axisLaplacian, axisDeriv_congr_of_eventuallyEq t h1, axisDeriv_mul_sub_mul_apply t a c
    (differentiableAt_axisPull (differentiableAt_ckDirDeriv hF _))
    (differentiableAt_axisPull (differentiableAt_ckDirDeriv hG _)),
    axisDeriv_axisPull (differentiableAt_ckDirDeriv hF _),
    axisDeriv_axisPull (differentiableAt_ckDirDeriv hG _), secondBlockLaplacian]
  simp only [smoothPartial_congr_of_eventuallyEq _ (h2 _)]
  simp only [smoothPartial_mul_sub_mul_apply _ a c
    (differentiableAt_axisPull (differentiableAt_ckDirDeriv hF _))
    (differentiableAt_axisPull (differentiableAt_ckDirDeriv hG _)),
    smoothPartial_natAdd_axisPull (differentiableAt_ckDirDeriv hF _),
    smoothPartial_natAdd_axisPull (differentiableAt_ckDirDeriv hG _)]
  simp only [axisPull, smoothCKLaplacian_eq_ckDirDeriv hF, smoothCKLaplacian_eq_ckDirDeriv hG,
    map_add, map_sum, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  abel

end CliffordAnalysis
