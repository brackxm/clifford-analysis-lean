/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.ComplexCliffordCoordinates

/-!
# The product and the Hermitian conjugation of `ℂ_m` in coordinates

On `ℂ_m = ℂ ⊗ ℝ_{0,m}` in its monomial coordinates (`CliffordCoordVec m`,
`Smooth/ComplexCliffordCoordinates.lean`):

* `cliffordCoordMul` — **the product `λμ`**, `λμ = ∑_{A,B} λ_A μ_B e_A e_B`, as the right
  multiplication by `μ` (`cliffordMulRightCC`), a continuous bilinear map (`cliffordCoordMulL`);
  `cliffordCoordMul_cliffordC` — it extends the product of `ℝ_{0,m}`; `cliffordCoordMul_assoc`;
* `cliffordDagger` — **the Hermitian conjugation** `λ† = ∑_A λ_A^c e_A^†`, real-linear with
  `(cλ)† = c^c λ†`, `(λμ)† = μ†λ†` (`cliffordDagger_mul`) and `|λ†| = |λ|`;
  `inner_eq_cliffordDagger_mul` — **`(λ, μ) = [λ†μ]₀`**, so `|λ|² = [λ†λ]₀ = ∑_A |λ_A|²`;
* `inner_cliffordMulRightC` — `⟪x b, y⟫ = ⟪x, y b̄⟫`; `norm_cliffordMulC_of_conj_mul`,
  `norm_cliffordMulRightC_of_mul_conj` — multiplications by `b` with `b̄b = 1`, `bb̄ = 1` are
  isometries; `norm_cliffordCoordMul_le` — **`|λμ| ≤ 2ᵐ |λ||μ|`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## The product -/

/-- `cliffordMulRightC` is additive in the multiplier. -/
theorem cliffordMulRightC_add (b c : EuclideanCliffordAlgebra m) :
    cliffordMulRightC (b + c) = cliffordMulRightC b + cliffordMulRightC c := by
  refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
  simp [cliffordMulRightC_cliffordC, mul_add]

theorem cliffordMulRightC_smul (r : ℝ) (b : EuclideanCliffordAlgebra m) :
    cliffordMulRightC (r • b) = (r : ℂ) • cliffordMulRightC b := by
  refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
  simp [cliffordMulRightC_cliffordC, Complex.coe_smul]

/-- The right multiplication by `cliffordC b` is the right multiplication by `b`. -/
theorem cliffordMulRightCC_cliffordC (b : EuclideanCliffordAlgebra m) :
    cliffordMulRightCC (cliffordC m b) = cliffordMulRightC b := by
  have hb : b = ∑ B, (euclideanCliffordCoordinateEquiv m b B) • euclideanCliffordBasis m B := by
    conv_lhs => rw [← (euclideanCliffordBasis m).sum_repr b]
    rfl
  refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
  simp only [ContinuousLinearMap.coe_coe, cliffordMulRightCC, sum_apply,
    smul_apply, cliffordMulRightC_cliffordC, cliffordC_apply]
  conv_rhs => rw [hb, Finset.mul_sum, map_sum]
  simp [map_smul, Complex.coe_smul]

variable (m) in
/-- `μ ↦ (λ ↦ λμ)`, the right multiplications by `ℂ_m`, as a continuous linear map. -/
def cliffordMulRightCCL : CliffordCoordVec m →L[ℂ] CliffordCoordVec m →L[ℂ] CliffordCoordVec m :=
  LinearMap.toContinuousLinearMap
    { toFun := cliffordMulRightCC
      map_add' := fun x y => by
        ext1 v
        simp only [cliffordMulRightCC, sum_apply, smul_apply, add_apply, WithLp.ofLp_add,
          Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext1 v
        simp only [cliffordMulRightCC, sum_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
          mul_smul, Finset.smul_sum, RingHom.id_apply] }

theorem cliffordMulRightCCL_apply (μ : CliffordCoordVec m) :
    cliffordMulRightCCL m μ = cliffordMulRightCC μ := rfl

variable (m) in
/-- **The product of `ℂ_m`** as a continuous bilinear map, `λ ↦ μ ↦ λμ`. -/
def cliffordCoordMulL : CliffordCoordVec m →L[ℂ] CliffordCoordVec m →L[ℂ] CliffordCoordVec m :=
  (cliffordMulRightCCL m).flip

/-- **The product `λμ` of `ℂ_m`**. -/
def cliffordCoordMul (x y : CliffordCoordVec m) : CliffordCoordVec m := cliffordCoordMulL m x y

theorem cliffordCoordMul_def (x y : CliffordCoordVec m) :
    cliffordCoordMul x y = cliffordMulRightCC y x := rfl

theorem cliffordCoordMulL_apply (x y : CliffordCoordVec m) :
    cliffordCoordMulL m x y = cliffordCoordMul x y := rfl

theorem cliffordCoordMul_cliffordC (a b : EuclideanCliffordAlgebra m) :
    cliffordCoordMul (cliffordC m a) (cliffordC m b) = cliffordC m (a * b) := by
  rw [cliffordCoordMul_def, cliffordMulRightCC_cliffordC, cliffordMulRightC_cliffordC]

theorem cliffordCoordMul_cliffordC_right (x : CliffordCoordVec m) (b : EuclideanCliffordAlgebra m) :
    cliffordCoordMul x (cliffordC m b) = cliffordMulRightC b x := by
  rw [cliffordCoordMul_def, cliffordMulRightCC_cliffordC]

/-- `μ 1 = μ` in `ℂ_m`. -/
theorem cliffordCoordMul_cliffordC_one_right (x : CliffordCoordVec m) :
    cliffordCoordMul x (cliffordC m 1) = x := by
  rw [cliffordCoordMul_cliffordC_right, cliffordMulRightC_one_apply]

theorem cliffordCoordMul_cliffordC_left (b : EuclideanCliffordAlgebra m) (x : CliffordCoordVec m) :
    cliffordCoordMul (cliffordC m b) x = cliffordMulC b x := by
  have h : (cliffordCoordMulL m (cliffordC m b) : CliffordCoordVec m →ₗ[ℂ] CliffordCoordVec m) =
      (cliffordMulC b : CliffordCoordVec m →ₗ[ℂ] CliffordCoordVec m) :=
    cliffordCoordVec_linearMap_ext fun a => by
      change cliffordCoordMul _ _ = _
      rw [cliffordCoordMul_cliffordC, ContinuousLinearMap.coe_coe, cliffordMulC_cliffordC]
  exact congrArg (fun L : CliffordCoordVec m →ₗ[ℂ] CliffordCoordVec m => L x) h

theorem cliffordCoordMul_add_left (x x' y : CliffordCoordVec m) :
    cliffordCoordMul (x + x') y = cliffordCoordMul x y + cliffordCoordMul x' y := by
  simp [cliffordCoordMul]

theorem cliffordCoordMul_sub_left (x x' y : CliffordCoordVec m) :
    cliffordCoordMul (x - x') y = cliffordCoordMul x y - cliffordCoordMul x' y := by
  simp [cliffordCoordMul]

theorem cliffordCoordMul_add_right (x y y' : CliffordCoordVec m) :
    cliffordCoordMul x (y + y') = cliffordCoordMul x y + cliffordCoordMul x y' := by
  simp [cliffordCoordMul]

theorem cliffordCoordMul_smul_left (c : ℂ) (x y : CliffordCoordVec m) :
    cliffordCoordMul (c • x) y = c • cliffordCoordMul x y := by
  simp [cliffordCoordMul]

theorem cliffordCoordMul_smul_right (c : ℂ) (x y : CliffordCoordVec m) :
    cliffordCoordMul x (c • y) = c • cliffordCoordMul x y := by
  simp [cliffordCoordMul]

/-- Two complex-bilinear maps on `ℂ_m` agreeing on the real Clifford algebra agree. -/
theorem cliffordCoordVec_bilinear_ext {F : Type*} [AddCommGroup F] [Module ℂ F]
    {S T : CliffordCoordVec m →ₗ[ℂ] CliffordCoordVec m →ₗ[ℂ] F}
    (h : ∀ a b, S (cliffordC m a) (cliffordC m b) = T (cliffordC m a) (cliffordC m b)) : S = T :=
  cliffordCoordVec_linearMap_ext fun a => cliffordCoordVec_linearMap_ext fun b => h a b

theorem cliffordCoordMul_sum_left {ι : Type*} (s : Finset ι) (f : ι → CliffordCoordVec m)
    (z : CliffordCoordVec m) :
    cliffordCoordMul (∑ i ∈ s, f i) z = ∑ i ∈ s, cliffordCoordMul (f i) z := by
  simp [cliffordCoordMul, map_sum]

theorem cliffordCoordMul_sum_right {ι : Type*} (s : Finset ι) (f : ι → CliffordCoordVec m)
    (z : CliffordCoordVec m) :
    cliffordCoordMul z (∑ i ∈ s, f i) = ∑ i ∈ s, cliffordCoordMul z (f i) := by
  simp [cliffordCoordMul, map_sum]

/-- **The product of `ℂ_m` is associative**. -/
theorem cliffordCoordMul_assoc (x y z : CliffordCoordVec m) :
    cliffordCoordMul (cliffordCoordMul x y) z = cliffordCoordMul x (cliffordCoordMul y z) := by
  rw [eq_sum_cliffordC_basis x, eq_sum_cliffordC_basis y, eq_sum_cliffordC_basis z]
  simp only [cliffordCoordMul_sum_left, cliffordCoordMul_sum_right, cliffordCoordMul_smul_left,
    cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC, mul_assoc, Finset.smul_sum, smul_smul]

/-- `b (λμ) = (bλ) μ`. -/
theorem cliffordMulC_cliffordCoordMul (b : EuclideanCliffordAlgebra m) (x y : CliffordCoordVec m) :
    cliffordMulC b (cliffordCoordMul x y) = cliffordCoordMul (cliffordMulC b x) y := by
  rw [← cliffordCoordMul_cliffordC_left, ← cliffordCoordMul_cliffordC_left, cliffordCoordMul_assoc]

/-- `λ (bμ) = (λb) μ`. -/
theorem cliffordCoordMul_cliffordMulC (b : EuclideanCliffordAlgebra m) (x y : CliffordCoordVec m) :
    cliffordCoordMul x (cliffordMulC b y) = cliffordCoordMul (cliffordMulRightC b x) y := by
  rw [← cliffordCoordMul_cliffordC_left, ← cliffordCoordMul_cliffordC_right, cliffordCoordMul_assoc]

/-- `(λμ) b = λ (μb)`. -/
theorem cliffordMulRightC_cliffordCoordMul (b : EuclideanCliffordAlgebra m)
    (x y : CliffordCoordVec m) :
    cliffordMulRightC b (cliffordCoordMul x y) = cliffordCoordMul x (cliffordMulRightC b y) := by
  rw [← cliffordCoordMul_cliffordC_right, ← cliffordCoordMul_cliffordC_right, cliffordCoordMul_assoc]

/-! ## The Hermitian conjugation -/

variable (m) in
/-- **The Hermitian conjugation `λ† = ∑_A λ_A^c e_A^†`** of `ℂ_m`, a real-linear map. -/
def cliffordDagger : CliffordCoordVec m →L[ℝ] CliffordCoordVec m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∑ A, (starRingEnd ℂ (x A)) •
        cliffordC m (cliffordConj (euclideanCliffordBasis m A))
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        have : (r • x) A = (r : ℂ) * x A := by simp [Complex.real_smul]
        rw [this, map_mul, Complex.conj_ofReal, mul_smul, Complex.coe_smul] }

theorem cliffordDagger_apply (x : CliffordCoordVec m) :
    cliffordDagger m x = ∑ A, (starRingEnd ℂ (x A)) •
      cliffordC m (cliffordConj (euclideanCliffordBasis m A)) := rfl

theorem cliffordDagger_smul (c : ℂ) (x : CliffordCoordVec m) :
    cliffordDagger m (c • x) = starRingEnd ℂ c • cliffordDagger m x := by
  simp only [cliffordDagger_apply, PiLp.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum, smul_smul]

/-- `(a)† = ā` for `a ∈ ℝ_{0,m}`. -/
theorem cliffordDagger_cliffordC (a : EuclideanCliffordAlgebra m) :
    cliffordDagger m (cliffordC m a) = cliffordC m (cliffordConj a) := by
  have ha : a = ∑ A, (euclideanCliffordCoordinateEquiv m a A) • euclideanCliffordBasis m A := by
    conv_lhs => rw [← (euclideanCliffordBasis m).sum_repr a]
    rfl
  conv_rhs => rw [ha]
  simp only [cliffordDagger_apply, cliffordC_apply, Complex.conj_ofReal, map_sum, map_smul,
    Complex.coe_smul]

theorem cliffordDagger_sum {ι : Type*} (s : Finset ι) (x : ι → CliffordCoordVec m) :
    cliffordDagger m (∑ i ∈ s, x i) = ∑ i ∈ s, cliffordDagger m (x i) := map_sum _ _ _

/-- **`(λμ)† = μ†λ†`**. -/
theorem cliffordDagger_mul (x y : CliffordCoordVec m) :
    cliffordDagger m (cliffordCoordMul x y) =
      cliffordCoordMul (cliffordDagger m y) (cliffordDagger m x) := by
  rw [eq_sum_cliffordC_basis x, eq_sum_cliffordC_basis y]
  simp only [cliffordCoordMul_sum_left, cliffordCoordMul_sum_right, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, cliffordDagger_sum,
    cliffordDagger_smul, cliffordCoordMul_cliffordC, cliffordDagger_cliffordC, cliffordConj_mul,
    smul_smul, map_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [mul_comm]

theorem cliffordDagger_cliffordDagger (x : CliffordCoordVec m) :
    cliffordDagger m (cliffordDagger m x) = x := by
  rw [eq_sum_cliffordC_basis x]
  simp only [cliffordDagger_sum, cliffordDagger_smul, cliffordDagger_cliffordC,
    cliffordConj_cliffordConj, Complex.conj_conj]

/-- `(bλ)† = λ† b̄`. -/
theorem cliffordDagger_cliffordMulC (b : EuclideanCliffordAlgebra m) (x : CliffordCoordVec m) :
    cliffordDagger m (cliffordMulC b x) = cliffordMulRightC (cliffordConj b) (cliffordDagger m x) := by
  rw [← cliffordCoordMul_cliffordC_left, cliffordDagger_mul, cliffordDagger_cliffordC,
    cliffordCoordMul_cliffordC_right]

/-- `(λb)† = b̄ λ†`. -/
theorem cliffordDagger_cliffordMulRightC (b : EuclideanCliffordAlgebra m) (x : CliffordCoordVec m) :
    cliffordDagger m (cliffordMulRightC b x) = cliffordMulC (cliffordConj b) (cliffordDagger m x) := by
  rw [← cliffordCoordMul_cliffordC_right, cliffordDagger_mul, cliffordDagger_cliffordC,
    cliffordCoordMul_cliffordC_left]

/-- **`(λ, μ) = [λ†μ]₀`**: the inner product of `ℂ_m` is the scalar part of `λ†μ`. -/
theorem inner_eq_cliffordDagger_mul (x y : CliffordCoordVec m) :
    ⟪x, y⟫_ℂ = cliffordCoordMul (cliffordDagger m x) y ∅ := by
  rw [eq_sum_cliffordC_basis x, eq_sum_cliffordC_basis y]
  simp only [cliffordCoordMul_sum_left, cliffordCoordMul_sum_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, cliffordDagger_sum,
    cliffordDagger_smul, cliffordCoordMul_cliffordC, cliffordDagger_cliffordC, inner_cliffordC,
    PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, cliffordC_apply]
  rfl

/-- **`|λ|² = [λ†λ]₀`**. -/
theorem norm_sq_eq_cliffordDagger_mul_self (x : CliffordCoordVec m) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = cliffordCoordMul (cliffordDagger m x) x ∅ := by
  rw [← inner_eq_cliffordDagger_mul, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-! ## Norms -/

/-- `⟪x b, y⟫ = ⟪x, y b̄⟫`. -/
theorem inner_cliffordMulRightC (b : EuclideanCliffordAlgebra m) (x y : CliffordCoordVec m) :
    ⟪cliffordMulRightC b x, y⟫_ℂ = ⟪x, cliffordMulRightC (cliffordConj b) y⟫_ℂ := by
  rw [eq_sum_cliffordC_basis x, eq_sum_cliffordC_basis y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    cliffordMulRightC_cliffordC, inner_cliffordC, cliffordConj_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 2
  rw [mul_assoc, cliffordScalarCoord_mul_comm, mul_assoc]

theorem norm_cliffordMulC_of_conj_mul {b : EuclideanCliffordAlgebra m}
    (hb : cliffordConj b * b = 1) (x : CliffordCoordVec m) : ‖cliffordMulC b x‖ = ‖x‖ := by
  have h : ⟪cliffordMulC b x, cliffordMulC b x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [inner_cliffordMulC, ← ContinuousLinearMap.comp_apply, cliffordMulC_mul, hb, cliffordMulC_one,
      ContinuousLinearMap.id_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖cliffordMulC b x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

theorem norm_cliffordMulRightC_of_mul_conj {b : EuclideanCliffordAlgebra m}
    (hb : b * cliffordConj b = 1) (x : CliffordCoordVec m) : ‖cliffordMulRightC b x‖ = ‖x‖ := by
  have h1 : cliffordMulRightC (1 : EuclideanCliffordAlgebra m) = ContinuousLinearMap.id ℂ _ := by
    refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
    simp [cliffordMulRightC_cliffordC]
  have h : ⟪cliffordMulRightC b x, cliffordMulRightC b x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [inner_cliffordMulRightC, ← ContinuousLinearMap.comp_apply, cliffordMulRightC_mul, hb, h1,
      ContinuousLinearMap.id_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖cliffordMulRightC b x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

/-- `|λ†| = |λ|`. -/
theorem norm_cliffordDagger (x : CliffordCoordVec m) : ‖cliffordDagger m x‖ = ‖x‖ := by
  have h : ⟪cliffordDagger m x, cliffordDagger m x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [inner_eq_cliffordDagger_mul, inner_eq_cliffordDagger_mul, cliffordDagger_cliffordDagger]
    -- `[λλ†]₀ = [λ†λ]₀`
    rw [eq_sum_cliffordC_basis x]
    simp only [cliffordCoordMul_sum_left, cliffordCoordMul_sum_right, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, cliffordDagger_sum,
      cliffordDagger_smul, cliffordCoordMul_cliffordC, cliffordDagger_cliffordC, PiLp.smul_apply,
      smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, cliffordC_apply]
    have hc : ∀ a b : EuclideanCliffordAlgebra m, euclideanCliffordCoordinateEquiv m (a * b) ∅ =
        euclideanCliffordCoordinateEquiv m (b * a) ∅ := fun a b => cliffordScalarCoord_mul_comm a b
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    rw [hc]; ring
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖cliffordDagger m x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

/-- The right multiplication by a monomial `e_B` is an isometry. -/
theorem norm_cliffordMulRightC_basis (B : Finset (Fin m)) (x : CliffordCoordVec m) :
    ‖cliffordMulRightC (euclideanCliffordBasis m B) x‖ = ‖x‖ :=
  norm_cliffordMulRightC_of_mul_conj (by
    rw [euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial_mul_cliffordConj_self]) x

/-- **`|λμ| ≤ 2ᵐ |λ||μ|`**. -/
theorem norm_cliffordCoordMul_le (x y : CliffordCoordVec m) :
    ‖cliffordCoordMul x y‖ ≤ 2 ^ m * ‖x‖ * ‖y‖ := by
  have h1 : ‖cliffordCoordMul x y‖ ≤ (∑ B, ‖y B‖) * ‖x‖ := by
    rw [cliffordCoordMul_def, cliffordMulRightCC, sum_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
    rw [smul_apply, norm_smul, norm_cliffordMulRightC_basis]
  have h2 : ∑ B, ‖y B‖ ≤ 2 ^ m * ‖y‖ := by
    have hB : ∀ B, ‖y B‖ ≤ ‖y‖ := fun B => by
      have := PiLp.norm_apply_le (p := 2) y B
      exact this
    calc ∑ B, ‖y B‖ ≤ ∑ _B : Finset (Fin m), ‖y‖ := Finset.sum_le_sum fun B _ => hB B
      _ = 2 ^ m * ‖y‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  calc ‖cliffordCoordMul x y‖ ≤ (∑ B, ‖y B‖) * ‖x‖ := h1
    _ ≤ 2 ^ m * ‖y‖ * ‖x‖ := by gcongr
    _ = 2 ^ m * ‖x‖ * ‖y‖ := by ring

/-- `(μ_A e_A)† = μ_A^c e_A^†`. -/
theorem cliffordDagger_smul_cliffordC (c : ℂ) (a : EuclideanCliffordAlgebra m) :
    cliffordDagger m (c • cliffordC m a) = starRingEnd ℂ c • cliffordC m (cliffordConj a) := by
  rw [cliffordDagger_smul, cliffordDagger_cliffordC]

/-- `e_j^† = −e_j`. -/
theorem cliffordDagger_cliffordC_generator (j : Fin m) :
    cliffordDagger m (cliffordC m (euclideanCliffordGenerator j)) =
      -cliffordC m (euclideanCliffordGenerator j) := by
  rw [cliffordDagger_cliffordC, cliffordConj_generator, map_neg]

/-- **`|λ|² = [λ†λ]₀ = ∑_A |λ_A|²`**. -/
theorem norm_sq_eq_cliffordDagger_mul_self_eq_sum (x : CliffordCoordVec m) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = cliffordCoordMul (cliffordDagger m x) x ∅ ∧
      ‖x‖ ^ 2 = ∑ A, ‖x A‖ ^ 2 :=
  ⟨norm_sq_eq_cliffordDagger_mul_self x, EuclideanSpace.norm_sq_eq x⟩

/-- **`|λμ| ≤ 2ᵐ|λ||μ|` and `|λ + μ| ≤ |λ| + |μ|`**. -/
theorem norm_cliffordCoordMul_le_and_add_le (x y : CliffordCoordVec m) :
    ‖cliffordCoordMul x y‖ ≤ 2 ^ m * ‖x‖ * ‖y‖ ∧ ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  ⟨norm_cliffordCoordMul_le x y, norm_add_le x y⟩

end CliffordAnalysis
