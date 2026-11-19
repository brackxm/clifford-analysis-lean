/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MultivectorFrameL2
public import ClassicalAnalysis.HalfSpace.ConjugatePoisson
public import ClassicalAnalysis.Fourier.OperatorMultiplierSymmetry

/-!
# The Hilbert transform on `L²(ℝᵐ; ℂ_{m+1})` and its wedge and dot parts

On `L² = L²(ℝᵐ; CliffordC m)`, the complexified `ℝ_{0,m+1}`-valued square integrable functions
(`ℝᵐ = EuclideanSpace ℝ (Fin m)`, the generator `e_{j+1}` of `ℝ_{0,m+1}` for the coordinate `j`):

* `rieszL2 j` — **the Riesz transform** `Rⱼ`, the Fourier multiplier `−iξⱼ/|ξ|`, applied to each
  coordinate; the operators of `ℝ_{0,m+1}` act pointwise (`cliffordL2`);
* `hilbertL2 m = ∑ⱼ ēⱼ Rⱼ` — **the Hilbert transform**; `hilbertPlusL2 m = ∑ⱼ ēⱼ ∧ Rⱼ`,
  `hilbertMinusL2 m = ∑ⱼ ēⱼ · Rⱼ` — **its wedge and dot parts** `H^±`;
* their symbols (`hilbertL2_eq`, …): with `ξ̲ = ∑ⱼ ξⱼ e_{j+1}` (`spatialVec`) and `c = i/|ξ|`,
  `H ↔ c ξ̲`, `H⁺ ↔ c ξ̲ ∧`, `H⁻ ↔ c ξ̲ ·`;
* **the algebra** for `m ≥ 1`: `H² = 1` (`hilbertL2_hilbertL2`), `(H⁺)² = (H⁻)² = 0`,
  `H⁺H⁻ + H⁻H⁺ = 1`, `H = H⁺ + H⁻`, `−∑ Rⱼ² = 1`, the `Rⱼ` commuting; `H` is norm preserving
  (`norm_hilbertL2`); `H`, `H^±` commute with `Re` and anticommute with `ē₀` and `Im`, `H⁺` raises
  the grade by one and `H⁻` lowers it (`gradeL2_succ_hilbertPlusL2`, …);
* `hilbertL2_translateL2`, `hilbertL2_dilationL2` — **`H` commutes with translations and
  dilations**, its symbol being homogeneous of degree `0`;
* `diracPartSchwartz m K` — `∑ⱼ K(e_{j+1})∂ⱼ` on Schwartz functions: the Dirac operator `∂ₓ` and
  its wedge and dot parts `∂ₓ^±`, of symbol `2πi K(ξ̲)` (`fourier_diracPartSchwartz`); **`H∂ₓ =
  H⁺∂ₓ⁻ + H⁻∂ₓ⁺ = ∑ⱼ Rⱼ∂ⱼ = (−Δ)^{1/2}`**, the multiplier `2π|ξ|`, and `H⁺∂ₓ⁺ = H⁻∂ₓ⁻ = 0`
  (`fourier_hilbertL2_dirac`, `hilbertPlusL2_diracPlus`, …).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis Filter
open scoped ComplexInnerProductSpace
open FourierTransform SchwartzMap LineDeriv

namespace CliffordAnalysis

variable {m : ℕ}

local notation "Cl" => EuclideanCliffordAlgebra (m + 1)

local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

local notation "L2" => Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

/-! ## The operators -/

/-- **A real operator of `ℝ_{0,m+1}` acting pointwise on `L²`**, a ring homomorphism. -/
def cliffordL2 (m : ℕ) : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) →+*
    (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  ptwL2RingHom.comp (cliffordLift m)

theorem cliffordL2_apply (L : Module.End ℝ Cl) (g : L2) :
    cliffordL2 m L g = ptwL2 (cliffordLift m L) g := rfl

theorem cliffordL2_eq (L : Module.End ℝ Cl) (g : L2) :
    cliffordL2 m L g = opFourierMultiplierL2 (fun _ : 𝔼 => cliffordLift m L) g :=
  (opFourierMultiplierL2_const _ g).symm

/-- Left multiplication by `ēᵢ = −eᵢ`. -/
def conjGenOp (m : ℕ) (i : Fin (m + 1)) : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) :=
  Algebra.lmul ℝ _ (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
    (standardBasisVector i)))

/-- The symbol of the Riesz transform on `L²(ℝᵐ; ℂ_{m+1})`. -/
def cliffordRieszSymbol (m : ℕ) (j : Fin m) (ξ : EuclideanSpace ℝ (Fin m)) : CliffordC m →L[ℂ] CliffordC m :=
  rieszCoordSymbol j ξ • 1

theorem isL2Symbol_cliffordRieszSymbol (j : Fin m) : IsL2Symbol (cliffordRieszSymbol m j) :=
  IsL2Symbol.smul_const (measurable_rieszCoordSymbol j).aestronglyMeasurable
    (norm_rieszCoordSymbol_le j) 1

/-- **The `j`-th Riesz transform** `Rⱼ` on `L²(ℝᵐ; ℂ_{m+1})`: the Fourier multiplier `−iξⱼ/|ξ|`,
on each coordinate. -/
def rieszL2 (m : ℕ) (j : Fin m) :
    Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  opFourierMultiplierL2 (cliffordRieszSymbol m j)

/-- **The Hilbert transform** `H = ∑ⱼ ēⱼ Rⱼ` on `L²(ℝᵐ; ℂ_{m+1})`. -/
def hilbertL2 (m : ℕ) :
    Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  ∑ j : Fin m, cliffordL2 m (conjGenOp m j.succ) * rieszL2 m j

/-- **The wedge part** `H⁺ = H ∧ = ∑ⱼ ēⱼ ∧ Rⱼ`, `ēⱼ = −e_{j}` as a vector. -/
def hilbertPlusL2 (m : ℕ) :
    Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  ∑ j : Fin m, cliffordL2 m (vectorOuterL (-standardBasisVector j.succ)) * rieszL2 m j

/-- **The dot part** `H⁻ = H · = ∑ⱼ ēⱼ · Rⱼ`. -/
def hilbertMinusL2 (m : ℕ) :
    Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  ∑ j : Fin m, cliffordL2 m (vectorInnerL (-standardBasisVector j.succ)) * rieszL2 m j

/-! ## The symbols -/

/-- The vector `ξ̲ = ∑ⱼ ξⱼ e_{j+1}` of `ℝ_{0,m+1}`. -/
def spatialVec (ξ : EuclideanSpace ℝ (Fin m)) : Fin (m + 1) → ℝ :=
  ∑ j, ξ j • standardBasisVector j.succ

theorem spatialVec_zero (ξ : 𝔼) : spatialVec ξ 0 = 0 := by
  simp [spatialVec, standardBasisVector, Fin.succ_ne_zero]

theorem spatialVec_succ (ξ : 𝔼) (j : Fin m) : spatialVec ξ j.succ = ξ j := by
  simp [spatialVec, standardBasisVector, Pi.single_apply, Finset.sum_apply]

theorem sum_sq_spatialVec (ξ : 𝔼) : ∑ i, spatialVec ξ i ^ 2 = ‖ξ‖ ^ 2 := by
  rw [Fin.sum_univ_succ, spatialVec_zero, EuclideanSpace.norm_sq_eq]
  simp [spatialVec_succ, Real.norm_eq_abs, sq_abs]

/-- The scalar `i/|ξ|`. -/
abbrev hilbertScalar (ξ : EuclideanSpace ℝ (Fin m)) : ℂ := Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ)

theorem hilbertScalar_sq {ξ : 𝔼} (hξ : ξ ≠ 0) :
    hilbertScalar ξ * hilbertScalar ξ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = -1 := by
  have h : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  simp only [hilbertScalar]
  push_cast
  field_simp
  rw [Complex.I_sq]

/-- `∑ⱼ (−iξⱼ/|ξ|) K(ēⱼ) = (i/|ξ|) K(ξ̲)` for `K` linear in the vector. -/
theorem sum_rieszCoordSymbol_smul_cliffordLift
    (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) (ξ : 𝔼) :
    ∑ j : Fin m, rieszCoordSymbol j ξ • cliffordLift m (K (-standardBasisVector j.succ)) =
      hilbertScalar ξ • cliffordLift m (K (spatialVec ξ)) := by
  simp only [spatialVec, map_sum, map_smul, cliffordLift_smul, Finset.smul_sum, smul_smul,
    map_neg, smul_neg, ← neg_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [rieszCoordSymbol_apply]
  simp only [hilbertScalar]
  push_cast
  ring

/-- `x ↦ ι x` followed by left multiplication, linear in `x`. -/
def lmulι (m : ℕ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) :=
  (Algebra.lmul ℝ _).toLinearMap ∘ₗ CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))

/-- `x ↦ x ∧`, linear in `x`. -/
def vectorOuterLin (m : ℕ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) where
  toFun := vectorOuterL
  map_add' u v := LinearMap.ext fun a => vectorOuter_add_left u v a
  map_smul' c u := LinearMap.ext fun a => by
    change vectorOuter (c • u) a = c • vectorOuter u a
    simp only [vectorOuter, map_smul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    module

/-- `x ↦ x ·`, linear in `x`. -/
def vectorInnerLin (m : ℕ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) where
  toFun := vectorInnerL
  map_add' u v := LinearMap.ext fun a => vectorInner_add_left u v a
  map_smul' c u := LinearMap.ext fun a => by
    change vectorInner (c • u) a = c • vectorInner u a
    simp only [vectorInner, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    module

/-- The symbol `(i/|ξ|) ξ̲` of `H`. -/
def hilbertSymbol (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) : CliffordC m →L[ℂ] CliffordC m :=
  hilbertScalar ξ • cliffordLift m (lmulι m (spatialVec ξ))

/-- The symbol `(i/|ξ|) ξ̲ ∧` of `H⁺`. -/
def hilbertPlusSymbol (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) : CliffordC m →L[ℂ] CliffordC m :=
  hilbertScalar ξ • cliffordLift m (vectorOuterL (spatialVec ξ))

/-- The symbol `(i/|ξ|) ξ̲ ·` of `H⁻`. -/
def hilbertMinusSymbol (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) : CliffordC m →L[ℂ] CliffordC m :=
  hilbertScalar ξ • cliffordLift m (vectorInnerL (spatialVec ξ))

theorem rieszSum_eq (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) :
    (fun ξ => ∑ j : Fin m, (fun _ : 𝔼 => cliffordLift m (K (-standardBasisVector j.succ))) ξ *
      cliffordRieszSymbol m j ξ) = fun ξ => hilbertScalar ξ • cliffordLift m (K (spatialVec ξ)) := by
  funext ξ
  rw [← sum_rieszCoordSymbol_smul_cliffordLift]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext w : 1
  simp [cliffordRieszSymbol]

theorem isL2Symbol_rieszSum (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) :
    IsL2Symbol (fun ξ : 𝔼 => hilbertScalar ξ • cliffordLift m (K (spatialVec ξ))) := by
  rw [← rieszSum_eq]
  exact IsL2Symbol.sum _ fun j _ => (IsL2Symbol.const _).mul (isL2Symbol_cliffordRieszSymbol j)

theorem opFourierMultiplierL2_rieszSum (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) (g : L2) :
    (∑ j : Fin m, cliffordL2 m (K (-standardBasisVector j.succ)) * rieszL2 m j) g =
      opFourierMultiplierL2 (fun ξ : 𝔼 => hilbertScalar ξ • cliffordLift m (K (spatialVec ξ))) g := by
  have h1 : ∀ j : Fin m, (cliffordL2 m (K (-standardBasisVector j.succ)) * rieszL2 m j) g =
      opFourierMultiplierL2 (fun ξ : 𝔼 => cliffordLift m (K (-standardBasisVector j.succ)) *
        cliffordRieszSymbol m j ξ) g := fun j => by
    rw [← opFourierMultiplierL2_comp (IsL2Symbol.const _) (isL2Symbol_cliffordRieszSymbol j),
      opFourierMultiplierL2_const]
    rfl
  calc (∑ j : Fin m, cliffordL2 m (K (-standardBasisVector j.succ)) * rieszL2 m j) g
      = ∑ j : Fin m, opFourierMultiplierL2 (fun ξ : 𝔼 =>
          cliffordLift m (K (-standardBasisVector j.succ)) * cliffordRieszSymbol m j ξ) g := by
        simp only [FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => h1 j
    _ = opFourierMultiplierL2 (fun ξ : 𝔼 => ∑ j : Fin m,
          cliffordLift m (K (-standardBasisVector j.succ)) * cliffordRieszSymbol m j ξ) g :=
        (opFourierMultiplierL2_sum _ (fun j _ =>
          (IsL2Symbol.const _).mul (isL2Symbol_cliffordRieszSymbol j)) g).symm
    _ = _ := congrArg (fun σ => opFourierMultiplierL2 σ g) (rieszSum_eq K)

theorem isL2Symbol_hilbertSymbol : IsL2Symbol (hilbertSymbol m) :=
  isL2Symbol_rieszSum (lmulι m)

theorem isL2Symbol_hilbertPlusSymbol : IsL2Symbol (hilbertPlusSymbol m) :=
  isL2Symbol_rieszSum (vectorOuterLin m)

theorem isL2Symbol_hilbertMinusSymbol : IsL2Symbol (hilbertMinusSymbol m) :=
  isL2Symbol_rieszSum (vectorInnerLin m)

theorem conjGenOp_eq (i : Fin (m + 1)) : conjGenOp m i = lmulι m (-standardBasisVector i) := by
  simp [conjGenOp, lmulι, cliffordConj_ι]

/-- **`H` is the Fourier multiplier `(i/|ξ|) ξ̲`.** -/
theorem hilbertL2_eq (g : L2) : hilbertL2 m g = opFourierMultiplierL2 (hilbertSymbol m) g := by
  rw [hilbertL2]
  simp_rw [conjGenOp_eq]
  exact opFourierMultiplierL2_rieszSum (lmulι m) g

theorem hilbertPlusL2_eq (g : L2) :
    hilbertPlusL2 m g = opFourierMultiplierL2 (hilbertPlusSymbol m) g :=
  opFourierMultiplierL2_rieszSum (vectorOuterLin m) g

theorem hilbertMinusL2_eq (g : L2) :
    hilbertMinusL2 m g = opFourierMultiplierL2 (hilbertMinusSymbol m) g :=
  opFourierMultiplierL2_rieszSum (vectorInnerLin m) g

/-! ## The algebra of the symbols -/

theorem ae_ne_zero (hm : 0 < m) : ∀ᵐ ξ : 𝔼, ξ ≠ 0 := by
  have : Nontrivial 𝔼 :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hm⟩ 1, fun h => by
      simpa using congrArg (fun x : 𝔼 => x ⟨0, hm⟩) h⟩⟩
  rw [ae_iff]
  simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
  exact measure_singleton _

theorem cliffordLift_cliffordLift (L M : Module.End ℝ Cl) (w : CliffordC m) :
    cliffordLift m L (cliffordLift m M w) = cliffordLift m (L * M) w := by
  rw [map_mul]; rfl

theorem cliffordLift_smul_one (c : ℝ) (w : CliffordC m) :
    cliffordLift m (c • (1 : Module.End ℝ Cl)) w = (c : ℂ) • w := by
  rw [cliffordLift_smul, map_one]; rfl

theorem lmulι_mul_self (u : Fin (m + 1) → ℝ) :
    lmulι m u * lmulι m u = (-∑ i, u i ^ 2) • (1 : Module.End ℝ Cl) :=
  lmul_ι_mul_self u

theorem lmulι_eq (u : Fin (m + 1) → ℝ) : lmulι m u = vectorOuterL u + vectorInnerL u :=
  lmul_ι_eq u

/-- **The symbol of `H` squares to `1`** off the origin. -/
theorem hilbertSymbol_hilbertSymbol {ξ : 𝔼} (hξ : ξ ≠ 0) (w : CliffordC m) :
    hilbertSymbol m ξ (hilbertSymbol m ξ w) = w := by
  simp only [hilbertSymbol, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul,
    cliffordLift_cliffordLift, lmulι_mul_self, sum_sq_spatialVec, cliffordLift_smul_one]
  rw [show hilbertScalar ξ * (hilbertScalar ξ * ((-‖ξ‖ ^ 2 : ℝ) : ℂ)) =
    -(hilbertScalar ξ * hilbertScalar ξ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) by push_cast; ring,
    hilbertScalar_sq hξ, neg_neg, one_smul]

theorem hilbertPlusSymbol_hilbertPlusSymbol (ξ : 𝔼) (w : CliffordC m) :
    hilbertPlusSymbol m ξ (hilbertPlusSymbol m ξ w) = 0 := by
  simp only [hilbertPlusSymbol, FunLike.coe_smul, Pi.smul_apply, map_smul,
    cliffordLift_cliffordLift, vectorOuterL_mul_self, map_zero, zero_apply, smul_zero]

theorem hilbertMinusSymbol_hilbertMinusSymbol (ξ : 𝔼) (w : CliffordC m) :
    hilbertMinusSymbol m ξ (hilbertMinusSymbol m ξ w) = 0 := by
  simp only [hilbertMinusSymbol, FunLike.coe_smul, Pi.smul_apply, map_smul,
    cliffordLift_cliffordLift, vectorInnerL_mul_self, map_zero, zero_apply, smul_zero]

theorem hilbertPlusSymbol_hilbertMinusSymbol_add {ξ : 𝔼} (hξ : ξ ≠ 0) (w : CliffordC m) :
    hilbertPlusSymbol m ξ (hilbertMinusSymbol m ξ w) +
      hilbertMinusSymbol m ξ (hilbertPlusSymbol m ξ w) = w := by
  simp only [hilbertPlusSymbol, hilbertMinusSymbol, FunLike.coe_smul, Pi.smul_apply, map_smul,
    smul_smul, cliffordLift_cliffordLift, ← smul_add, ← map_add, ← Pi.add_apply, ← FunLike.coe_add]
  rw [add_comm (vectorOuterL _ * _), vectorInnerL_mul_vectorOuterL_add, sum_sq_spatialVec,
    cliffordLift_smul_one, smul_smul,
    show (((-‖ξ‖ ^ 2 : ℝ)) : ℂ) = -((‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← neg_mul_eq_mul_neg, hilbertScalar_sq hξ, neg_neg, one_smul]

theorem hilbertSymbol_eq_add (ξ : 𝔼) :
    hilbertSymbol m ξ = hilbertPlusSymbol m ξ + hilbertMinusSymbol m ξ := by
  simp only [hilbertSymbol, hilbertPlusSymbol, hilbertMinusSymbol, lmulι_eq, map_add, smul_add]

/-- **The symbol of `H` is an isometry** off the origin. -/
theorem norm_hilbertSymbol {ξ : 𝔼} (hξ : ξ ≠ 0) (w : CliffordC m) :
    ‖hilbertSymbol m ξ w‖ = ‖w‖ := by
  simp only [hilbertSymbol, FunLike.coe_smul, Pi.smul_apply, norm_smul, hilbertScalar, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [show lmulι m (spatialVec ξ) = Algebra.lmul ℝ Cl (ι (spatialVec ξ)) from rfl,
    show Algebra.lmul ℝ Cl (ι (spatialVec ξ)) = LinearMap.mulLeft ℝ (ι (spatialVec ξ)) from rfl,
    norm_cliffordLift_mulLeft_ι, sum_sq_spatialVec, Real.sqrt_sq (norm_nonneg _),
    abs_of_pos (inv_pos.2 (norm_pos_iff.2 hξ)), ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ),
    one_mul]

/-! ## The algebra of the operators -/

variable {K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra (m + 1))}

/-- A constant `L₁` passing a symbol `(i/|ξ|) K(ξ̲)` as `L₂`. -/
theorem cliffordL2_opFourierMultiplierL2 {L₁ L₂ : Module.End ℝ Cl}
    (hc : ∀ u : Fin (m + 1) → ℝ, u 0 = 0 → L₁ * K u = K u * L₂) (g : L2) :
    cliffordL2 m L₁ (opFourierMultiplierL2
        (fun ξ : 𝔼 => hilbertScalar ξ • cliffordLift m (K (spatialVec ξ))) g) =
      opFourierMultiplierL2 (fun ξ : 𝔼 => hilbertScalar ξ • cliffordLift m (K (spatialVec ξ)))
        (cliffordL2 m L₂ g) := by
  rw [cliffordL2_eq, cliffordL2_eq, opFourierMultiplierL2_comp (IsL2Symbol.const _)
    (isL2Symbol_rieszSum K), opFourierMultiplierL2_comp (isL2Symbol_rieszSum K)
    (IsL2Symbol.const _)]
  congr 2
  funext ξ
  ext w : 1
  change cliffordLift m L₁ ((hilbertScalar ξ • cliffordLift m (K (spatialVec ξ))) w) =
    (hilbertScalar ξ • cliffordLift m (K (spatialVec ξ))) (cliffordLift m L₂ w)
  simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, cliffordLift_cliffordLift,
    hc _ (spatialVec_zero ξ)]

/-- A constant `L₁` passing a symbol `(i/|ξ|) K(ξ̲)` as `−L₂`. -/
theorem cliffordL2_opFourierMultiplierL2_neg {L₁ L₂ : Module.End ℝ Cl}
    (hc : ∀ u : Fin (m + 1) → ℝ, u 0 = 0 → L₁ * K u = -(K u * L₂)) (g : L2) :
    cliffordL2 m L₁ (opFourierMultiplierL2
        (fun ξ : 𝔼 => hilbertScalar ξ • cliffordLift m (K (spatialVec ξ))) g) =
      -opFourierMultiplierL2 (fun ξ : 𝔼 => hilbertScalar ξ • cliffordLift m (K (spatialVec ξ)))
        (cliffordL2 m L₂ g) := by
  have h := cliffordL2_opFourierMultiplierL2 (K := K) (L₁ := L₁) (L₂ := -L₂)
    (fun u hu => by
      rw [hc u hu]; ext x
      change -(K u (L₂ x)) = K u (-(L₂ x))
      rw [map_neg]) g
  rw [h, map_neg, neg_apply, map_neg]

theorem opFourierMultiplierL2_zero_of_ae {σ : 𝔼 → CliffordC m →L[ℂ] CliffordC m}
    (hσ : IsL2Symbol σ) (h : σ =ᵐ[volume] fun _ => 0) (g : L2) : opFourierMultiplierL2 σ g = 0 := by
  rw [opFourierMultiplierL2_congr_ae hσ (IsL2Symbol.const 0) h, opFourierMultiplierL2_const,
    ← ptwL2RingHom_apply, map_zero]
  rfl

/-- **`H² = 1`** on `L²(ℝᵐ; ℂ_{m+1})`, `m ≥ 1`. -/
theorem hilbertL2_hilbertL2 (hm : 0 < m) (g : L2) : hilbertL2 m (hilbertL2 m g) = g := by
  rw [hilbertL2_eq, hilbertL2_eq, opFourierMultiplierL2_comp isL2Symbol_hilbertSymbol
    isL2Symbol_hilbertSymbol]
  refine opFourierMultiplierL2_one_of_ae (isL2Symbol_hilbertSymbol.mul isL2Symbol_hilbertSymbol)
    ?_ g
  filter_upwards [ae_ne_zero hm] with ξ hξ
  ext w : 1
  exact hilbertSymbol_hilbertSymbol hξ w

/-- **`(H⁺)² = 0`**. -/
theorem hilbertPlusL2_hilbertPlusL2 (g : L2) : hilbertPlusL2 m (hilbertPlusL2 m g) = 0 := by
  rw [hilbertPlusL2_eq, hilbertPlusL2_eq, opFourierMultiplierL2_comp isL2Symbol_hilbertPlusSymbol
    isL2Symbol_hilbertPlusSymbol]
  refine opFourierMultiplierL2_zero_of_ae
    (isL2Symbol_hilbertPlusSymbol.mul isL2Symbol_hilbertPlusSymbol) (ae_of_all _ fun ξ => ?_) g
  ext w : 1
  exact hilbertPlusSymbol_hilbertPlusSymbol ξ w

/-- **`(H⁻)² = 0`**. -/
theorem hilbertMinusL2_hilbertMinusL2 (g : L2) : hilbertMinusL2 m (hilbertMinusL2 m g) = 0 := by
  rw [hilbertMinusL2_eq, hilbertMinusL2_eq, opFourierMultiplierL2_comp
    isL2Symbol_hilbertMinusSymbol isL2Symbol_hilbertMinusSymbol]
  refine opFourierMultiplierL2_zero_of_ae
    (isL2Symbol_hilbertMinusSymbol.mul isL2Symbol_hilbertMinusSymbol) (ae_of_all _ fun ξ => ?_) g
  ext w : 1
  exact hilbertMinusSymbol_hilbertMinusSymbol ξ w

/-- **`H⁺H⁻ + H⁻H⁺ = 1`**, `m ≥ 1`. -/
theorem hilbertPlusL2_hilbertMinusL2_add (hm : 0 < m) (g : L2) :
    hilbertPlusL2 m (hilbertMinusL2 m g) + hilbertMinusL2 m (hilbertPlusL2 m g) = g := by
  rw [hilbertPlusL2_eq, hilbertMinusL2_eq, hilbertMinusL2_eq, hilbertPlusL2_eq,
    opFourierMultiplierL2_comp isL2Symbol_hilbertPlusSymbol isL2Symbol_hilbertMinusSymbol,
    opFourierMultiplierL2_comp isL2Symbol_hilbertMinusSymbol isL2Symbol_hilbertPlusSymbol,
    ← opFourierMultiplierL2_add (isL2Symbol_hilbertPlusSymbol.mul isL2Symbol_hilbertMinusSymbol)
      (isL2Symbol_hilbertMinusSymbol.mul isL2Symbol_hilbertPlusSymbol)]
  refine opFourierMultiplierL2_one_of_ae ((isL2Symbol_hilbertPlusSymbol.mul
    isL2Symbol_hilbertMinusSymbol).add (isL2Symbol_hilbertMinusSymbol.mul
      isL2Symbol_hilbertPlusSymbol)) ?_ g
  filter_upwards [ae_ne_zero hm] with ξ hξ
  ext w : 1
  exact hilbertPlusSymbol_hilbertMinusSymbol_add hξ w

/-- **`H = H⁺ + H⁻`**. -/
theorem hilbertL2_eq_add (g : L2) : hilbertL2 m g = hilbertPlusL2 m g + hilbertMinusL2 m g := by
  rw [hilbertL2_eq, hilbertPlusL2_eq, hilbertMinusL2_eq, ← opFourierMultiplierL2_add
    isL2Symbol_hilbertPlusSymbol isL2Symbol_hilbertMinusSymbol]
  exact congrArg (fun σ => opFourierMultiplierL2 σ g) (funext hilbertSymbol_eq_add)

/-- **`H` is norm preserving**, `m ≥ 1`. -/
theorem norm_hilbertL2 (hm : 0 < m) (g : L2) : ‖hilbertL2 m g‖ = ‖g‖ := by
  rw [hilbertL2_eq]
  refine norm_opFourierMultiplierL2_eq isL2Symbol_hilbertSymbol ?_ g
  filter_upwards [ae_ne_zero hm] with ξ hξ
  exact norm_hilbertSymbol hξ

theorem smul_one_mul_smul_one_apply (a b : ℂ) (w : CliffordC m) :
    ((a • (1 : CliffordC m →L[ℂ] CliffordC m)) * (b • 1)) w = (a * b) • w := by
  change (a • (1 : CliffordC m →L[ℂ] CliffordC m)) ((b • (1 : CliffordC m →L[ℂ] CliffordC m)) w) = _
  simp only [FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, smul_smul]

/-- **The Riesz transforms commute.** -/
theorem rieszL2_rieszL2_comm (j k : Fin m) (g : L2) :
    rieszL2 m j (rieszL2 m k g) = rieszL2 m k (rieszL2 m j g) := by
  rw [rieszL2, rieszL2, opFourierMultiplierL2_comp (isL2Symbol_cliffordRieszSymbol j)
    (isL2Symbol_cliffordRieszSymbol k), opFourierMultiplierL2_comp (isL2Symbol_cliffordRieszSymbol k)
    (isL2Symbol_cliffordRieszSymbol j)]
  refine congrArg (fun σ => opFourierMultiplierL2 σ g) (funext fun ξ => ?_)
  ext w : 1
  simp only [cliffordRieszSymbol, smul_one_mul_smul_one_apply, mul_comm]

theorem sum_rieszCoordSymbol_sq {ξ : 𝔼} (hξ : ξ ≠ 0) :
    ∑ j : Fin m, rieszCoordSymbol j ξ * rieszCoordSymbol j ξ = -1 := by
  have h : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  have hr : ∑ j : Fin m, ξ j ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hn : ∑ j : Fin m, ((ξ j : ℂ)) ^ 2 = (‖ξ‖ : ℂ) ^ 2 := by exact_mod_cast hr
  have : ∀ j : Fin m, rieszCoordSymbol j ξ * rieszCoordSymbol j ξ =
      -((ξ j : ℂ) ^ 2 / (‖ξ‖ : ℂ) ^ 2) := fun j => by
    rw [rieszCoordSymbol_apply]
    push_cast
    linear_combination ((ξ j : ℂ) / (‖ξ‖ : ℂ)) ^ 2 * Complex.I_mul_I
  simp_rw [this]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, hn, div_self (pow_ne_zero 2 h)]

/-- **`−∑ⱼ Rⱼ² = 1`**, `m ≥ 1`. -/
theorem neg_sum_rieszL2_sq (hm : 0 < m) (g : L2) :
    -∑ j : Fin m, rieszL2 m j (rieszL2 m j g) = g := by
  have h1 : ∀ j : Fin m, rieszL2 m j (rieszL2 m j g) = opFourierMultiplierL2
      (fun ξ : 𝔼 => cliffordRieszSymbol m j ξ * cliffordRieszSymbol m j ξ) g := fun j =>
    opFourierMultiplierL2_comp (isL2Symbol_cliffordRieszSymbol j) (isL2Symbol_cliffordRieszSymbol j) g
  have hs : IsL2Symbol fun ξ : 𝔼 => ∑ j : Fin m, cliffordRieszSymbol m j ξ * cliffordRieszSymbol m j ξ :=
    IsL2Symbol.sum _ fun j _ => (isL2Symbol_cliffordRieszSymbol j).mul (isL2Symbol_cliffordRieszSymbol j)
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← opFourierMultiplierL2_sum _ (fun j _ =>
    (isL2Symbol_cliffordRieszSymbol j).mul (isL2Symbol_cliffordRieszSymbol j)) g,
    opFourierMultiplierL2_congr_ae hs (IsL2Symbol.const (-1)) ?_ g,
    opFourierMultiplierL2_const, ← ptwL2RingHom_apply, map_neg, map_one]
  · simp
  · filter_upwards [ae_ne_zero hm] with ξ hξ
    ext w : 1
    simp only [cliffordRieszSymbol, FunLike.coe_sum, Finset.sum_apply, smul_one_mul_smul_one_apply,
      ← Finset.sum_smul, sum_rieszCoordSymbol_sq hξ, neg_smul, one_smul, neg_apply,
      one_apply_eq_self]

/-! ## Constants passing `H` and `H^±` -/

theorem cliffordL2_cliffordL2 (L M : Module.End ℝ Cl) (g : L2) :
    cliffordL2 m L (cliffordL2 m M g) = cliffordL2 m (L * M) g := by
  rw [map_mul]; rfl

theorem reOp_mul_lmulι {u : Fin (m + 1) → ℝ} (hu : u 0 = 0) :
    reOp m * lmulι m u = lmulι m u * reOp m := by
  rw [lmulι_eq, mul_add, add_mul, reOp_mul_vectorOuterL hu, reOp_mul_vectorInnerL hu]

theorem imOp_mul_lmulι {u : Fin (m + 1) → ℝ} (hu : u 0 = 0) :
    imOp m * lmulι m u = -(lmulι m u * imOp m) := by
  rw [lmulι_eq, mul_add, add_mul, imOp_mul_vectorOuterL hu, imOp_mul_vectorInnerL, neg_add]

theorem conjGenZeroOp_mul_lmulι {u : Fin (m + 1) → ℝ} (hu : u 0 = 0) :
    conjGenZeroOp m * lmulι m u = -(lmulι m u * conjGenZeroOp m) := by
  rw [lmulι_eq, mul_add, add_mul, conjGenZeroOp_mul_vectorOuterL hu,
    conjGenZeroOp_mul_vectorInnerL hu, neg_add]

/-- **`Re H = H Re`**. -/
theorem reL2_hilbertL2 (g : L2) :
    cliffordL2 m (reOp m) (hilbertL2 m g) = hilbertL2 m (cliffordL2 m (reOp m) g) := by
  rw [hilbertL2_eq, hilbertL2_eq]
  exact cliffordL2_opFourierMultiplierL2 (K := lmulι m) (fun u hu => reOp_mul_lmulι hu) g

theorem reL2_hilbertPlusL2 (g : L2) :
    cliffordL2 m (reOp m) (hilbertPlusL2 m g) = hilbertPlusL2 m (cliffordL2 m (reOp m) g) := by
  rw [hilbertPlusL2_eq, hilbertPlusL2_eq]
  exact cliffordL2_opFourierMultiplierL2 (K := vectorOuterLin m)
    (fun u hu => reOp_mul_vectorOuterL hu) g

theorem reL2_hilbertMinusL2 (g : L2) :
    cliffordL2 m (reOp m) (hilbertMinusL2 m g) = hilbertMinusL2 m (cliffordL2 m (reOp m) g) := by
  rw [hilbertMinusL2_eq, hilbertMinusL2_eq]
  exact cliffordL2_opFourierMultiplierL2 (K := vectorInnerLin m)
    (fun u hu => reOp_mul_vectorInnerL hu) g

/-- **`Im H = −H Im`**. -/
theorem imL2_hilbertL2 (g : L2) :
    cliffordL2 m (imOp m) (hilbertL2 m g) = -hilbertL2 m (cliffordL2 m (imOp m) g) := by
  rw [hilbertL2_eq, hilbertL2_eq]
  exact cliffordL2_opFourierMultiplierL2_neg (K := lmulι m) (fun u hu => imOp_mul_lmulι hu) g

theorem imL2_hilbertPlusL2 (g : L2) :
    cliffordL2 m (imOp m) (hilbertPlusL2 m g) = -hilbertPlusL2 m (cliffordL2 m (imOp m) g) := by
  rw [hilbertPlusL2_eq, hilbertPlusL2_eq]
  exact cliffordL2_opFourierMultiplierL2_neg (K := vectorOuterLin m)
    (fun u hu => imOp_mul_vectorOuterL hu) g

theorem imL2_hilbertMinusL2 (g : L2) :
    cliffordL2 m (imOp m) (hilbertMinusL2 m g) = -hilbertMinusL2 m (cliffordL2 m (imOp m) g) := by
  rw [hilbertMinusL2_eq, hilbertMinusL2_eq]
  exact cliffordL2_opFourierMultiplierL2_neg (K := vectorInnerLin m)
    (fun _ _ => imOp_mul_vectorInnerL) g

/-- **`ē₀ H = −H ē₀`**. -/
theorem conjGenZeroL2_hilbertL2 (g : L2) :
    cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g) =
      -hilbertL2 m (cliffordL2 m (conjGenZeroOp m) g) := by
  rw [hilbertL2_eq, hilbertL2_eq]
  exact cliffordL2_opFourierMultiplierL2_neg (K := lmulι m)
    (fun u hu => conjGenZeroOp_mul_lmulι hu) g

theorem conjGenZeroL2_hilbertPlusL2 (g : L2) :
    cliffordL2 m (conjGenZeroOp m) (hilbertPlusL2 m g) =
      -hilbertPlusL2 m (cliffordL2 m (conjGenZeroOp m) g) := by
  rw [hilbertPlusL2_eq, hilbertPlusL2_eq]
  exact cliffordL2_opFourierMultiplierL2_neg (K := vectorOuterLin m)
    (fun u hu => conjGenZeroOp_mul_vectorOuterL hu) g

theorem conjGenZeroL2_hilbertMinusL2 (g : L2) :
    cliffordL2 m (conjGenZeroOp m) (hilbertMinusL2 m g) =
      -hilbertMinusL2 m (cliffordL2 m (conjGenZeroOp m) g) := by
  rw [hilbertMinusL2_eq, hilbertMinusL2_eq]
  exact cliffordL2_opFourierMultiplierL2_neg (K := vectorInnerLin m)
    (fun u hu => conjGenZeroOp_mul_vectorInnerL hu) g

/-- **`H⁺` raises the grade**: `[H⁺g]_{r+1} = H⁺[g]_r`. -/
theorem gradeL2_succ_hilbertPlusL2 (r : ℕ) (g : L2) :
    cliffordL2 m (gradeOp m (r + 1)) (hilbertPlusL2 m g) =
      hilbertPlusL2 m (cliffordL2 m (gradeOp m r) g) := by
  rw [hilbertPlusL2_eq, hilbertPlusL2_eq]
  exact cliffordL2_opFourierMultiplierL2 (K := vectorOuterLin m)
    (fun u _ => (vectorOuterL_mul_gradeOp u r).symm) g

theorem gradeL2_zero_hilbertPlusL2 (g : L2) :
    cliffordL2 m (gradeOp m 0) (hilbertPlusL2 m g) = 0 := by
  rw [hilbertPlusL2_eq]
  have h := cliffordL2_opFourierMultiplierL2 (K := vectorOuterLin m) (L₁ := gradeOp m 0)
    (L₂ := 0) (fun u _ => by rw [mul_zero]; exact gradeOp_zero_mul_vectorOuterL u) g
  refine h.trans ?_
  rw [map_zero, zero_apply, map_zero]

/-- **`H⁻` lowers the grade**: `[H⁻g]_r = H⁻[g]_{r+1}`. -/
theorem gradeL2_hilbertMinusL2 (r : ℕ) (g : L2) :
    cliffordL2 m (gradeOp m r) (hilbertMinusL2 m g) =
      hilbertMinusL2 m (cliffordL2 m (gradeOp m (r + 1)) g) := by
  rw [hilbertMinusL2_eq, hilbertMinusL2_eq]
  exact cliffordL2_opFourierMultiplierL2 (K := vectorInnerLin m)
    (fun u _ => (vectorInnerL_mul_gradeOp_succ u r).symm) g

theorem hilbertMinusL2_gradeL2_zero (g : L2) :
    hilbertMinusL2 m (cliffordL2 m (gradeOp m 0) g) = 0 := by
  rw [hilbertMinusL2_eq]
  have h := cliffordL2_opFourierMultiplierL2 (K := vectorInnerLin m) (L₁ := 0)
    (L₂ := gradeOp m 0) (fun u _ => by rw [zero_mul]; exact (vectorInnerL_mul_gradeOp_zero u).symm) g
  refine h.symm.trans ?_
  rw [map_zero, zero_apply]
/-! ## Translation and dilation invariance -/

theorem hilbertSymbol_smul_of_pos {t : ℝ} (ht : 0 < t) (ξ : 𝔼) : hilbertSymbol m (t • ξ) = hilbertSymbol m ξ := by
  have hv : spatialVec (t • ξ) = t • spatialVec ξ := by
    simp only [spatialVec, Finset.smul_sum, PiLp.smul_apply, smul_eq_mul, mul_smul]
  rw [hilbertSymbol, hilbertSymbol, hv, map_smul, cliffordLift_smul, smul_smul, hilbertScalar,
    hilbertScalar, norm_smul, Real.norm_of_nonneg ht.le]
  congr 1
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp

/-- **[BDDeS12, Property 3]**: `H` commutes with translations, `H[f(· − a)] = (Hf)(· − a)`. -/
theorem hilbertL2_translateL2 (a : 𝔼) (g : L2) :
    hilbertL2 m (translateL2 a g) = translateL2 a (hilbertL2 m g) := by
  rw [hilbertL2_eq, hilbertL2_eq, opFourierMultiplierL2_translateL2 isL2Symbol_hilbertSymbol]

/-- **[BDDeS12, Property 3]**: `H` commutes with dilations, `H[f(λ ·)] = (Hf)(λ ·)`, `λ > 0`. -/
theorem hilbertL2_dilationL2 {a : ℝ} (ha : 0 < a) (g : L2) :
    hilbertL2 m (dilationL2 𝔼 (CliffordC m) ha g) = dilationL2 𝔼 (CliffordC m) ha (hilbertL2 m g) := by
  rw [hilbertL2_eq, hilbertL2_eq, opFourierMultiplierL2_dilationL2 isL2Symbol_hilbertSymbol
    (fun t ht ξ => hilbertSymbol_smul_of_pos ht ξ)]

/-! ## The Dirac operator and its wedge and dot parts on Schwartz functions -/

/-- `∑ⱼ K(e_{j+1}) ∂ⱼ f` on `𝓢(ℝᵐ; ℂ_{m+1})`: the Dirac operator `∂ₓ` for `K = ι`, its wedge
part `∂ₓ⁺` for `K = ∧`, its dot part `∂ₓ⁻` for `K = ·`. -/
def diracPartSchwartz (m : ℕ) (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra (m + 1)))
    (f : 𝓢(EuclideanSpace ℝ (Fin m), CliffordC m)) : 𝓢(EuclideanSpace ℝ (Fin m), CliffordC m) :=
  ∑ j : Fin m, (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m))} f).postcompCLM
    (cliffordLift m (K (standardBasisVector j.succ)))

/-- **The symbol of `∑ⱼ K(e_{j+1}) ∂ⱼ`** is `2πi K(ξ̲)`. -/
theorem fourier_diracPartSchwartz (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl)
    (f : 𝓢(𝔼, CliffordC m)) (ξ : 𝔼) :
    𝓕 (diracPartSchwartz m K f) ξ =
      (2 * Real.pi * Complex.I) • cliffordLift m (K (spatialVec ξ)) (𝓕 f ξ) := by
  rw [diracPartSchwartz, fourier_sum, sum_apply]
  simp only [spatialVec, map_sum, map_smul, cliffordLift_smul, sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg : (fun x : 𝔼 => inner ℝ x (EuclideanSpace.single j (1 : ℝ))).HasTemperateGrowth :=
    ((innerSL ℝ).flip _).hasTemperateGrowth
  rw [fourier_postcompCLM, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    smulLeftCLM_apply_apply hg, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul, smul_apply, Complex.coe_smul,
    (cliffordLift m _).map_smul_of_tower]

/-- `𝓕[T_σ(∑ⱼ K(e_{j+1}) ∂ⱼ f)] = 2πi σ(ξ) K(ξ̲) 𝓕f` for a Schwartz function `f`. -/
theorem fourier_opFourierMultiplierL2_diracPartSchwartz {σ : 𝔼 → CliffordC m →L[ℂ] CliffordC m}
    (hσ : IsL2Symbol σ) (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) (f : 𝓢(𝔼, CliffordC m)) :
    ((𝓕 (opFourierMultiplierL2 σ ((diracPartSchwartz m K f).toLp 2)) : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => (2 * Real.pi * Complex.I) • (σ ξ * cliffordLift m (K (spatialVec ξ))) (𝓕 f ξ) := by
  rw [fourier_opFourierMultiplierL2, SchwartzMap.toLp_fourier_eq]
  filter_upwards [coeFn_opSymbolMulL2 hσ ((𝓕 (diracPartSchwartz m K f)).toLp 2),
    (𝓕 (diracPartSchwartz m K f)).coeFn_toLp 2 volume] with ξ h1 h2
  rw [h1, h2, fourier_diracPartSchwartz, map_smul]
  rfl

/-- The symbol `(i/|ξ|) 2πi (−|ξ|²) = 2π|ξ|` of `(−Δ)^{1/2}`. -/
theorem hilbertScalar_mul_sq (ξ : 𝔼) :
    (2 * Real.pi * Complex.I) * hilbertScalar ξ * ((-∑ i, spatialVec ξ i ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have h : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  rw [sum_sq_spatialVec, hilbertScalar]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

theorem smul_cliffordLift_mul_apply (c : ℂ) (A B : Module.End ℝ Cl) (w : CliffordC m) :
    (c • cliffordLift m A * cliffordLift m B) w = c • cliffordLift m (A * B) w := by
  rw [map_mul]
  rfl

/-- **[BDDeS12, Remark 2]**: `H∂ₓ = (−Δ)^{1/2}` on Schwartz functions,
`𝓕[H∂ₓf] = 2π|ξ| 𝓕f`. -/
theorem fourier_hilbertL2_dirac (f : 𝓢(𝔼, CliffordC m)) :
    ((𝓕 (hilbertL2 m ((diracPartSchwartz m (lmulι m) f).toLp 2)) : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := by
  rw [hilbertL2_eq]
  filter_upwards [fourier_opFourierMultiplierL2_diracPartSchwartz isL2Symbol_hilbertSymbol
    (lmulι m) f] with ξ h
  rw [h, hilbertSymbol, smul_cliffordLift_mul_apply, lmulι_mul_self, cliffordLift_smul, map_one]
  simp only [smul_apply, one_apply_eq_self, smul_smul]
  rw [← mul_assoc, hilbertScalar_mul_sq]

/-- **[BDDeS12, Remark 2]**: `H⁺∂ₓ⁺ = 0` on Schwartz functions. -/
theorem hilbertPlusL2_diracPlus (f : 𝓢(𝔼, CliffordC m)) :
    hilbertPlusL2 m ((diracPartSchwartz m (vectorOuterLin m) f).toLp 2) = 0 := by
  refine (Lp.fourierTransformₗᵢ 𝔼 (CliffordC m)).map_eq_zero_iff.1 ?_
  change (𝓕 (hilbertPlusL2 m _) : L2) = 0
  refine Lp.ext ?_
  rw [hilbertPlusL2_eq]
  filter_upwards [fourier_opFourierMultiplierL2_diracPartSchwartz isL2Symbol_hilbertPlusSymbol
    (vectorOuterLin m) f, Lp.coeFn_zero (CliffordC m) 2 (volume : Measure 𝔼)] with ξ h h0
  rw [h, h0, hilbertPlusSymbol, smul_cliffordLift_mul_apply]
  change _ • _ • cliffordLift m (vectorOuterL _ * vectorOuterL _) _ = 0
  rw [vectorOuterL_mul_self, map_zero, zero_apply, smul_zero, smul_zero]

/-- **[BDDeS12, Remark 2]**: `H⁻∂ₓ⁻ = 0` on Schwartz functions. -/
theorem hilbertMinusL2_diracMinus (f : 𝓢(𝔼, CliffordC m)) :
    hilbertMinusL2 m ((diracPartSchwartz m (vectorInnerLin m) f).toLp 2) = 0 := by
  refine (Lp.fourierTransformₗᵢ 𝔼 (CliffordC m)).map_eq_zero_iff.1 ?_
  change (𝓕 (hilbertMinusL2 m _) : L2) = 0
  refine Lp.ext ?_
  rw [hilbertMinusL2_eq]
  filter_upwards [fourier_opFourierMultiplierL2_diracPartSchwartz isL2Symbol_hilbertMinusSymbol
    (vectorInnerLin m) f, Lp.coeFn_zero (CliffordC m) 2 (volume : Measure 𝔼)] with ξ h h0
  rw [h, h0, hilbertMinusSymbol, smul_cliffordLift_mul_apply]
  change _ • _ • cliffordLift m (vectorInnerL _ * vectorInnerL _) _ = 0
  rw [vectorInnerL_mul_self, map_zero, zero_apply, smul_zero, smul_zero]

/-- **[BDDeS12, Remark 2]**: `H⁺∂ₓ⁻ + H⁻∂ₓ⁺ = (−Δ)^{1/2}` on Schwartz functions. -/
theorem fourier_hilbertPlusL2_diracMinus_add (f : 𝓢(𝔼, CliffordC m)) :
    ((𝓕 (hilbertPlusL2 m ((diracPartSchwartz m (vectorInnerLin m) f).toLp 2) +
        hilbertMinusL2 m ((diracPartSchwartz m (vectorOuterLin m) f).toLp 2)) : L2) :
          𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := by
  rw [hilbertPlusL2_eq, hilbertMinusL2_eq, FourierTransform.fourier_add]
  filter_upwards [Lp.coeFn_add (𝓕 (opFourierMultiplierL2 (hilbertPlusSymbol m)
      ((diracPartSchwartz m (vectorInnerLin m) f).toLp 2)) : L2)
      (𝓕 (opFourierMultiplierL2 (hilbertMinusSymbol m)
      ((diracPartSchwartz m (vectorOuterLin m) f).toLp 2))),
    fourier_opFourierMultiplierL2_diracPartSchwartz isL2Symbol_hilbertPlusSymbol
    (vectorInnerLin m) f, fourier_opFourierMultiplierL2_diracPartSchwartz
    isL2Symbol_hilbertMinusSymbol (vectorOuterLin m) f] with ξ h h1 h2
  rw [h, Pi.add_apply, h1, h2, hilbertPlusSymbol, hilbertMinusSymbol, smul_cliffordLift_mul_apply,
    smul_cliffordLift_mul_apply, ← smul_add, ← smul_add, ← add_apply, ← map_add]
  change _ • _ • cliffordLift m (vectorOuterL _ * vectorInnerL _ +
    vectorInnerL _ * vectorOuterL _) _ = _
  rw [add_comm (vectorOuterL (spatialVec ξ) * vectorInnerL (spatialVec ξ)),
    vectorInnerL_mul_vectorOuterL_add, cliffordLift_smul, map_one]
  simp only [smul_apply, one_apply_eq_self, smul_smul]
  rw [← mul_assoc, hilbertScalar_mul_sq]

/-- `∑ⱼ (−iξⱼ/|ξ|)(2πiξⱼ) = 2π|ξ|`. -/
theorem sum_rieszCoordSymbol_mul (ξ : 𝔼) :
    ∑ j : Fin m, rieszCoordSymbol j ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ)) =
      ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  have hs' : ‖ξ‖ ^ 2 = ∑ j, ξ j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hs : ∑ j, ((ξ j : ℝ) : ℂ) ^ 2 = ((‖ξ‖ : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hs']; push_cast; rfl
  simp only [rieszCoordSymbol_apply]
  calc ∑ j, -Complex.I * (((ξ j / ‖ξ‖ : ℝ)) : ℂ) * (2 * Real.pi * Complex.I * (ξ j : ℂ))
      = 2 * Real.pi * (∑ j, ((ξ j : ℝ) : ℂ) ^ 2) / ((‖ξ‖ : ℝ) : ℂ) *
          (-(Complex.I * Complex.I)) := by
        rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
    _ = ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) := by
        rw [hs, ← sq, Complex.I_sq]
        push_cast
        field_simp

/-- **[BDDeS12, Remark 2]**: `∑ⱼ Rⱼ∂ⱼ = (−Δ)^{1/2}` on Schwartz functions. -/
theorem fourier_sum_rieszL2_coordDeriv (f : 𝓢(𝔼, CliffordC m)) :
    ((𝓕 (∑ j : Fin m, rieszL2 m j
      ((∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m))} f).toLp 2)) : L2) :
        𝔼 → CliffordC m) =ᵐ[volume] fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := by
  rw [fourier_sum]
  filter_upwards [coeFn_L2_finset_sum Finset.univ fun j => (𝓕 (rieszL2 m j
      ((∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m))} f).toLp 2)) : L2),
    ae_all_iff.2 fun j => (coeFn_opSymbolMulL2 (isL2Symbol_cliffordRieszSymbol j)
      ((𝓕 (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m))} f)).toLp 2)).mono
        fun _ h => h,
    ae_all_iff.2 fun j => ((𝓕 (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m))}
      f)).coeFn_toLp 2 volume).mono fun _ h => h]
    with ξ h h1 h2
  have hj : ∀ j : Fin m, ((𝓕 (rieszL2 m j
      ((∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m))} f).toLp 2)) : L2) :
        𝔼 → CliffordC m) ξ = (rieszCoordSymbol j ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ))) •
          𝓕 f ξ := fun j => by
    have hg : (fun x : 𝔼 => inner ℝ x (EuclideanSpace.single j (1 : ℝ))).HasTemperateGrowth :=
      ((innerSL ℝ).flip _).hasTemperateGrowth
    rw [rieszL2, fourier_opFourierMultiplierL2, SchwartzMap.toLp_fourier_eq, h1 j, h2 j,
      cliffordRieszSymbol, smul_apply, one_apply_eq_self, SchwartzMap.fourier_lineDerivOp_eq,
      smul_apply, smulLeftCLM_apply_apply hg, EuclideanSpace.inner_single_right]
    rw [conj_trivial, one_mul, ← Complex.coe_smul, smul_smul, smul_smul, mul_assoc]
  rw [h, Finset.sum_congr rfl fun j _ => hj j, ← Finset.sum_smul]
  rw [sum_rieszCoordSymbol_mul]

end CliffordAnalysis
