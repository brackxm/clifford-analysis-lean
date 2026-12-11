/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.WittBasis
public import CliffordAnalysis.Transform.SmoothCliffordDiracWeyl
public import ClassicalAnalysis.DiracWeyl.HermitianSphericalMonogenic

/-!
# `ℂ_m` acting on the smooth `ℂ_m`-valued functions

The smooth functions of `smoothDiracWeylC m` take values in the coordinate space
`CliffordCoordVec m = ℂ^{2^m}`, on which `Cl_{0,m}` acts by `cliffordMulC`. Here the whole of
`ℂ_m = ℂ ⊗ Cl_{0,m}` acts:

* `cliffordMulCC` — **left multiplication by `λ ∈ ℂ_m`** on `ℂ^{2^m}`, a `ℂ`-algebra map;
  `coordOf λ = λ · 1` is a linear equivalence `ℂ_m ≅ ℂ^{2^m}` (`coordOf_injective`), with
  `cliffordMulCC λ (coordOf μ) = coordOf (λ μ)`;
* `smoothCliffordOpCC` — the same pointwise on smooth functions, a `ℂ`-algebra map into the
  operators sending `1 ⊗ eⱼ` to the `Gⱼ` of `smoothDiracWeylC m`; so every element built from
  the `Gⱼ` (the Witt basis `𝔣ⱼ`, `𝔣ⱼ†`, `β`) is the image of the same element of `ℂ_{2n}`
  (`smoothCliffordOpCC_witt`, `smoothCliffordOpCC_wittDagger`, `spinEuler_eq_smoothCliffordOpCC`);
* `smoothConst` — the constant functions, killed by every `Dⱼ`, so by `∂_{zⱼ}`, `∂_{z̄ⱼ}`, `∂_z`,
  `∂_z†`, `E_z`, `E_{z†}`; and the values of `zⱼ`, `z`, `z†`, `|z|²` at a point.

These are what the counterexamples to the printed forms of [BDeSS08b, Propositions 10, 11, 13,
14 and Theorem 6] are computed with (`Literature/BrackxEtAl2008HermiteanToolbox.lean`), and those
of [BDeSS05c, Theorems 5.6–5.7] (`smoothDiracWeylC_not_exists_typeB_numbers_four`,
`smoothDiracWeylC_typeD_not_eigen`, `smoothDiracWeylC_not_exists_typeD_numbers`,
`Literature/BrackxEtAl2005HermitianWaveletBasics.lean`).
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

open scoped ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## `ℂ_m` acting on `ℂ^{2^m}` -/

/-- Left multiplication of `Cl_{0,m}` on `ℂ^{2^m}`, an `ℝ`-algebra map. -/
def cliffordMulCAlgHom : EuclideanCliffordAlgebra m →ₐ[ℝ] Module.End ℂ (CliffordCoordVec m) where
  toFun b := (cliffordMulC b : CliffordCoordVec m →ₗ[ℂ] CliffordCoordVec m)
  map_one' := by rw [cliffordMulC_one]; rfl
  map_mul' b c := by rw [← cliffordMulC_mul]; rfl
  map_zero' := by
    refine LinearMap.ext fun w => ?_
    simp [cliffordMulC_apply]
  map_add' b c := by rw [cliffordMulC_add]; rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, cliffordMulC_smul, cliffordMulC_one]
    refine LinearMap.ext fun w => ?_
    simp [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]

/-- **Left multiplication by `λ ∈ ℂ_m = ℂ ⊗ Cl_{0,m}`** on `ℂ^{2^m}`. -/
def cliffordMulCC : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m →ₐ[ℂ] Module.End ℂ (CliffordCoordVec m) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) cliffordMulCAlgHom
    (fun c _ => Algebra.commutes c _)

theorem cliffordMulCC_tmul (c : ℂ) (b : EuclideanCliffordAlgebra m) (w : CliffordCoordVec m) :
    cliffordMulCC (c ⊗ₜ b) w = c • cliffordMulC b w := by
  simp [cliffordMulCC, cliffordMulCAlgHom, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- `λ ↦ λ · 1 ∈ ℂ^{2^m}`. -/
def coordOf (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) : CliffordCoordVec m :=
  cliffordMulCC lam (cliffordC m 1)

theorem coordOf_linear : IsLinearMap ℂ (coordOf (m := m)) :=
  ⟨fun a b => by simp [coordOf], fun c a => by simp [coordOf, LinearMap.smul_apply]⟩

/-- `coordOf` as a linear map. -/
def coordOfLinear : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m →ₗ[ℂ] CliffordCoordVec m :=
  coordOf_linear.mk' _

theorem coordOf_tmul (c : ℂ) (b : EuclideanCliffordAlgebra m) :
    coordOf (c ⊗ₜ b) = c • cliffordC m b := by
  rw [coordOf, cliffordMulCC_tmul, cliffordMulC_cliffordC, mul_one]

/-- `λ (μ · 1) = (λ μ) · 1`. -/
theorem cliffordMulCC_coordOf (lam mu : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    cliffordMulCC lam (coordOf mu) = coordOf (lam * mu) := by
  rw [coordOf, coordOf, map_mul, mul_apply_eq_comp]

theorem coordOf_surjective : Function.Surjective (coordOf (m := m)) := fun w => by
  refine ⟨∑ A, w A ⊗ₜ euclideanCliffordBasis m A, ?_⟩
  change coordOfLinear _ = _
  rw [map_sum]
  conv_rhs => rw [eq_sum_cliffordC_basis w]
  refine Finset.sum_congr rfl fun A _ => ?_
  exact coordOf_tmul _ _

/-- **`ℂ_m ≅ ℂ^{2^m}`**: `coordOf` is injective. -/
theorem coordOf_injective : Function.Injective (coordOf (m := m)) := by
  have hdim : Module.finrank ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) =
      Module.finrank ℂ (CliffordCoordVec m) := by
    rw [Module.finrank_baseChange, Module.finrank_eq_card_basis (euclideanCliffordBasis m),
      finrank_euclideanSpace]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := coordOfLinear)).2 coordOf_surjective

theorem coordOf_ne_zero {lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m} (h : lam ≠ 0) : coordOf lam ≠ 0 :=
  fun h' => h (coordOf_injective (h'.trans (coordOfLinear.map_zero).symm))

/-! ## `ℂ_m` acting on smooth functions -/

/-- Pointwise left multiplication by `λ ∈ ℂ_m` on smooth functions. -/
def smoothCliffordMulCC (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    Module.End ℂ (cliffordSmoothFun m) where
  toFun g := ⟨fun ξ => cliffordMulCC lam (g ξ), mem_cliffordSmoothFun.2 <|
    ((LinearMap.toContinuousLinearMap (cliffordMulCC lam)).restrictScalars ℝ).contDiff.comp
      (cliffordSmoothFun.contDiff g)⟩
  map_add' g h := cliffordSmoothFun.ext fun ξ => by simp
  map_smul' c g := cliffordSmoothFun.ext fun ξ => by simp

@[simp]
theorem smoothCliffordMulCC_apply (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)
    (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    smoothCliffordMulCC lam g ξ = cliffordMulCC lam (g ξ) := rfl

/-- **`ℂ_m` acting on the smooth `ℂ_m`-valued functions** by pointwise left multiplication. -/
def smoothCliffordOpCC :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra m →ₐ[ℂ] Module.End ℂ (cliffordSmoothFun m) where
  toFun := smoothCliffordMulCC
  map_one' := LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by simp
  map_mul' a b := LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp
  map_zero' := LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by simp
  map_add' a b := LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by simp
  commutes' c := LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem smoothCliffordOpCC_apply (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)
    (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    smoothCliffordOpCC lam g ξ = cliffordMulCC lam (g ξ) := rfl

/-- `1 ⊗ eⱼ` acts as the `Gⱼ` of `smoothDiracWeylC`. -/
theorem smoothCliffordOpCC_gen (j : Fin m) :
    smoothCliffordOpCC ((complexEucGens m).G j) = (smoothDiracWeylC m).G j :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp [complexEucGens, cliffordMulCC_tmul]

private theorem smoothCliffordOpCC_vecG (u : Fin m → ℂ) :
    smoothCliffordOpCC ((complexEucGens m).vecG u) = (smoothDiracWeylC m).vecG u := by
  simp only [CliffordGens.vecG, DiracWeylSystem.vecG, DiracWeylSystem.gens, map_sum, map_smul,
    smoothCliffordOpCC_gen]

variable {n : ℕ}

theorem smoothCliffordOpCC_witt (j : Fin n) :
    smoothCliffordOpCC ((complexEucGens (n + n)).witt j) = (smoothDiracWeylC (n + n)).witt j :=
  smoothCliffordOpCC_vecG _

theorem smoothCliffordOpCC_wittDagger (j : Fin n) :
    smoothCliffordOpCC ((complexEucGens (n + n)).wittDagger j) =
      (smoothDiracWeylC (n + n)).wittDagger j :=
  smoothCliffordOpCC_vecG _

/-- **`β = ∑ 𝔣ⱼ†𝔣ⱼ`** acts as the element `β` of `ℂ_{2n}`. -/
theorem spinEuler_eq_smoothCliffordOpCC :
    (smoothDiracWeylC (n + n)).spinEuler = smoothCliffordOpCC (complexEucGens (n + n)).spinElt := by
  simp only [DiracWeylSystem.spinEuler, CliffordGens.spinElt, map_sum, map_mul,
    smoothCliffordOpCC_witt, smoothCliffordOpCC_wittDagger]

/-! ## Constants -/

/-- The constant function `ξ ↦ v`. -/
def smoothConst (v : CliffordCoordVec m) : cliffordSmoothFun m :=
  ⟨fun _ => v, mem_cliffordSmoothFun.2 contDiff_const⟩

@[simp]
theorem smoothConst_apply (v : CliffordCoordVec m) (ξ : EuclideanSpace ℝ (Fin m)) :
    smoothConst v ξ = v := rfl

theorem smoothCliffordOpCC_smoothConst (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)
    (mu : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    smoothCliffordOpCC lam (smoothConst (coordOf mu)) = smoothConst (coordOf (lam * mu)) :=
  cliffordSmoothFun.ext fun ξ => by simp [cliffordMulCC_coordOf]

theorem D_smoothConst (j : Fin m) (v : CliffordCoordVec m) :
    (smoothDiracWeylC m).D j (smoothConst v) = 0 :=
  cliffordSmoothFun.ext fun ξ => by
    show fderiv ℝ (fun _ => v) ξ (unitVec j) = 0
    simp

private theorem dz_smoothConst (j : Fin n) (v : CliffordCoordVec (n + n)) :
    (smoothDiracWeylC (n + n)).dz j (smoothConst v) = 0 := by
  simp [DiracWeylSystem.dz, LinearMap.sub_apply, LinearMap.smul_apply, D_smoothConst]

theorem dzc_smoothConst (j : Fin n) (v : CliffordCoordVec (n + n)) :
    (smoothDiracWeylC (n + n)).dzc j (smoothConst v) = 0 := by
  simp [DiracWeylSystem.dzc, LinearMap.add_apply, LinearMap.smul_apply, D_smoothConst]

private theorem hDirac_smoothConst (v : CliffordCoordVec (n + n)) :
    (smoothDiracWeylC (n + n)).hDirac (smoothConst v) = 0 := by
  simp [DiracWeylSystem.hDirac, LinearMap.sum_apply, mul_apply_eq_comp, dz_smoothConst]

private theorem hDiracDagger_smoothConst (v : CliffordCoordVec (n + n)) :
    (smoothDiracWeylC (n + n)).hDiracDagger (smoothConst v) = 0 := by
  simp [DiracWeylSystem.hDiracDagger, LinearMap.sum_apply, mul_apply_eq_comp, dzc_smoothConst]

private theorem hEuler_smoothConst (v : CliffordCoordVec (n + n)) :
    (smoothDiracWeylC (n + n)).hEuler (smoothConst v) = 0 := by
  simp [DiracWeylSystem.hEuler, LinearMap.sum_apply, mul_apply_eq_comp, dz_smoothConst]

private theorem hEulerDagger_smoothConst (v : CliffordCoordVec (n + n)) :
    (smoothDiracWeylC (n + n)).hEulerDagger (smoothConst v) = 0 := by
  simp [DiracWeylSystem.hEulerDagger, LinearMap.sum_apply, mul_apply_eq_comp, dzc_smoothConst]

/-! ## Values at a point -/

/-- The complex coordinate `zⱼ(ξ) = ξⱼ + i ξ_{n+j}`. -/
def zAt (ξ : EuclideanSpace ℝ (Fin (n + n))) (j : Fin n) : ℂ :=
  (ξ (Fin.castAdd n j) : ℂ) + Complex.I * (ξ (Fin.natAdd n j) : ℂ)

theorem zCoord_apply (j : Fin n) (g : cliffordSmoothFun (n + n))
    (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    (smoothDiracWeylC (n + n)).zCoord j g ξ = zAt ξ j • g ξ := by
  simp [DiracWeylSystem.zCoord, zAt, add_smul, mul_smul, LinearMap.add_apply,
    LinearMap.smul_apply, Complex.coe_smul]

theorem zcCoord_apply (j : Fin n) (g : cliffordSmoothFun (n + n))
    (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    (smoothDiracWeylC (n + n)).zcCoord j g ξ = starRingEnd ℂ (zAt ξ j) • g ξ := by
  simp [DiracWeylSystem.zcCoord, zAt, add_smul, mul_smul, LinearMap.smul_apply,
    Complex.conj_ofReal, sub_eq_add_neg, Complex.coe_smul]

theorem hNormSq_apply (g : cliffordSmoothFun (n + n)) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    (smoothDiracWeylC (n + n)).hNormSq g ξ =
      (∑ j, zAt ξ j * starRingEnd ℂ (zAt ξ j)) • g ξ := by
  simp only [DiracWeylSystem.hNormSq, LinearMap.sum_apply, mul_apply_eq_comp,
    cliffordSmoothFun.sum_apply, zCoord_apply, zcCoord_apply, smul_smul, Finset.sum_smul]

theorem hz_smoothConst_apply (mu : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n))
    (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    (smoothDiracWeylC (n + n)).hz (smoothConst (coordOf mu)) ξ =
      coordOf ((complexEucGens (n + n)).hvec (zAt ξ) * mu) := by
  simp only [DiracWeylSystem.hz, LinearMap.sum_apply, mul_apply_eq_comp,
    cliffordSmoothFun.sum_apply, ← smoothCliffordOpCC_witt, CliffordGens.hvec, Finset.sum_mul,
    smul_mul_assoc]
  rw [show coordOf (∑ j, zAt ξ j • ((complexEucGens (n + n)).witt j * mu)) =
    coordOfLinear (∑ j, zAt ξ j • ((complexEucGens (n + n)).witt j * mu)) from rfl, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smoothCliffordOpCC_apply, zCoord_apply, map_smul, smoothConst_apply, cliffordMulCC_coordOf,
    map_smul]
  rfl

theorem hzDagger_smoothConst_apply (mu : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n))
    (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    (smoothDiracWeylC (n + n)).hzDagger (smoothConst (coordOf mu)) ξ =
      coordOf ((complexEucGens (n + n)).hvecDagger (zAt ξ) * mu) := by
  simp only [DiracWeylSystem.hzDagger, LinearMap.sum_apply, mul_apply_eq_comp,
    cliffordSmoothFun.sum_apply, ← smoothCliffordOpCC_wittDagger, CliffordGens.hvecDagger,
    Finset.sum_mul, smul_mul_assoc]
  rw [show coordOf (∑ j, starRingEnd ℂ (zAt ξ j) •
      ((complexEucGens (n + n)).wittDagger j * mu)) =
    coordOfLinear (∑ j, starRingEnd ℂ (zAt ξ j) •
      ((complexEucGens (n + n)).wittDagger j * mu)) from rfl, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smoothCliffordOpCC_apply, zcCoord_apply, map_smul, smoothConst_apply, cliffordMulCC_coordOf,
    map_smul]
  rfl

/-! ## Constant spinors and the point `z = (1, …, 1)` -/

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔈" => complexEucGens (n + n)

private theorem smoothConst_smul (c : ℂ) (v : CliffordCoordVec m) :
    smoothConst (c • v) = c • smoothConst v :=
  cliffordSmoothFun.ext fun _ => rfl

theorem coordOf_smul (c : ℂ) (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    coordOf (c • lam) = c • coordOf lam :=
  coordOfLinear.map_smul c lam

theorem coordOf_zero : coordOf (0 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) = 0 :=
  coordOfLinear.map_zero

theorem smoothConst_zero : smoothConst (0 : CliffordCoordVec m) = 0 :=
  cliffordSmoothFun.ext fun _ => rfl

/-- A constant `μ` is an `h`-spherical monogenic of degree `(0, 0)`, refined of spin degree `j`
when `β μ = j μ`. -/
private theorem isRefinedHSphericalMonogenic_smoothConst {mu : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)}
    {j : ℕ} (h : (𝔈).spinElt * mu = (j : ℂ) • mu) :
    (𝒮).IsRefinedHSphericalMonogenic (smoothConst (coordOf mu)) 0 0 j where
  euler := by rw [Module.End.smul_def, hEuler_smoothConst, Nat.cast_zero, zero_smul]
  eulerDagger := by rw [Module.End.smul_def, hEulerDagger_smoothConst, Nat.cast_zero, zero_smul]
  dirac := by rw [Module.End.smul_def, hDirac_smoothConst]
  diracDagger := by rw [Module.End.smul_def, hDiracDagger_smoothConst]
  spin := by
    rw [Module.End.smul_def, spinEuler_eq_smoothCliffordOpCC, smoothCliffordOpCC_smoothConst, h,
      coordOf_smul, smoothConst_smul]

/-- The point `xⱼ = 1`, `yⱼ = 0`, where every `zⱼ` is `1`. -/
private def onesPt (n : ℕ) : EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (Fin.append (fun _ => 1) 0)

private theorem zAt_onesPt : zAt (onesPt n) = fun _ => 1 := by
  funext j
  simp only [zAt, onesPt, PiLp.toLp_apply, Fin.append_left, Fin.append_right, Pi.zero_apply]
  simp

private theorem hNormSq_onesPt (g : cliffordSmoothFun (n + n)) :
    (𝒮).hNormSq g (onesPt n) = (n : ℂ) • g (onesPt n) := by
  rw [hNormSq_apply, zAt_onesPt]
  simp

private theorem hvec_onesPt : (𝔈).hvec (zAt (onesPt n)) = ∑ j, (𝔈).witt j := by
  simp [CliffordGens.hvec, zAt_onesPt]

private theorem hvec_ones : (𝔈).hvec (fun _ => 1) = ∑ j, (𝔈).witt j := by
  simp [CliffordGens.hvec]

private theorem hvecDagger_onesPt : (𝔈).hvecDagger (zAt (onesPt n)) = ∑ j, (𝔈).wittDagger j := by
  simp [CliffordGens.hvecDagger, zAt_onesPt]

private theorem sum_witt_mul_wittDagger_mul_hermIdem (k : Fin n) :
    (∑ j, (𝔈).witt j) * ((𝔈).wittDagger k * (𝔈).hermIdem) = (𝔈).hermIdem := by
  simp [Finset.sum_mul, CliffordGens.witt_mul_wittDagger_mul_hermIdem]

/-- `λ ≠ 0` as soon as some `a λ ≠ 0`. -/
private theorem ne_zero_of_mul_ne_zero_right {a lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (h : a * lam ≠ 0) : lam ≠ 0 := by
  rintro rfl
  exact h (mul_zero a)

private theorem eq_zero_of_smul_eq_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {a b : ℂ} (hab : a ≠ b)
    {v : V} (h : a • v = b • v) : v = 0 :=
  (smul_eq_zero.1 (by rw [sub_smul, h, sub_self] : (a - b) • v = 0)).resolve_left
    (sub_ne_zero.2 hab)

/-! ## Operators on `zⱼ`, `z̄ⱼ` times a constant -/

theorem apply_apply_of_mul_eq {A B C : Module.End ℂ (cliffordSmoothFun m)} (h : A * B = C)
    (g : cliffordSmoothFun m) : A (B g) = C g := by
  rw [← mul_apply_eq_comp, h]

private theorem hEuler_zCoord_smoothConst (k : Fin n) (v : CliffordCoordVec (n + n)) :
    (𝒮).hEuler ((𝒮).zCoord k (smoothConst v)) = (𝒮).zCoord k (smoothConst v) := by
  rw [apply_apply_of_mul_eq ((𝒮).hEuler_mul_zCoord k), LinearMap.add_apply, mul_apply_eq_comp,
    hEuler_smoothConst, map_zero, zero_add]

private theorem hEulerDagger_zCoord_smoothConst (k : Fin n) (v : CliffordCoordVec (n + n)) :
    (𝒮).hEulerDagger ((𝒮).zCoord k (smoothConst v)) = 0 := by
  rw [apply_apply_of_mul_eq ((𝒮).hEulerDagger_mul_zCoord k), mul_apply_eq_comp,
    hEulerDagger_smoothConst, map_zero]

private theorem hDirac_zCoord (k : Fin n) (g : cliffordSmoothFun (n + n)) :
    (𝒮).hDirac ((𝒮).zCoord k g) = (𝒮).zCoord k ((𝒮).hDirac g) + (𝒮).wittDagger k g := by
  rw [apply_apply_of_mul_eq ((𝒮).hDirac_mul_zCoord k), LinearMap.add_apply, mul_apply_eq_comp]

/-- `∂_z (zₖ μ) = 𝔣ₖ† μ` for a constant `μ`. -/
private theorem hDirac_zCoord_smoothConst (k : Fin n) (mu : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    (𝒮).hDirac ((𝒮).zCoord k (smoothConst (coordOf mu))) =
      smoothConst (coordOf ((𝔈).wittDagger k * mu)) := by
  rw [hDirac_zCoord, hDirac_smoothConst, map_zero, zero_add, ← smoothCliffordOpCC_wittDagger,
    smoothCliffordOpCC_smoothConst]

/-! ## Counterexamples to printed intertwining relations -/

/-- [BDeSS08b, Proposition 10 (ii)] as printed fails for `n ≥ 1`: on `g = z₁ I`,
`E_z g = g`, `E_{z†} g = 0` and `|z|² g ≠ 0`, so `E_{z†}|z|² ≠ |z|²(E_z + 1)`. -/
theorem smoothDiracWeylC_hEulerDagger_mul_hNormSq_ne (hn : n ≠ 0) :
    (𝒮).hEulerDagger * (𝒮).hNormSq ≠ (𝒮).hNormSq * ((𝒮).hEuler + 1) := by
  intro h
  have i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hE := hEuler_zCoord_smoothConst i (coordOf (𝔈).hermIdem)
  have hE' := hEulerDagger_zCoord_smoothConst i (coordOf (𝔈).hermIdem)
  have hv : ((𝒮).zCoord i (smoothConst (coordOf (𝔈).hermIdem))) (onesPt n) ≠ 0 := by
    rw [zCoord_apply, zAt_onesPt, smoothConst_apply, one_smul]
    exact coordOf_ne_zero hermIdem_ne_zero
  generalize (𝒮).zCoord i (smoothConst (coordOf (𝔈).hermIdem)) = g at hE hE' hv
  have htrue := LinearMap.congr_fun ((𝒮).intertwining_hNormSq).2.1 g
  have hprint := LinearMap.congr_fun h g
  simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, hE, hE', zero_add]
    at htrue hprint
  rw [htrue, map_add, left_eq_add] at hprint
  apply hv
  have := congrArg (fun f : cliffordSmoothFun (n + n) => f (onesPt n)) hprint
  simp only [hNormSq_onesPt, cliffordSmoothFun.zero_apply] at this
  exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hn)

/-! ## Types `B` and `C` of constant spinors -/

private theorem sum_witt_mul_sum_wittDagger_mul_hermIdem :
    (∑ k, (𝔈).witt k) * ((∑ j, (𝔈).wittDagger j) * (𝔈).hermIdem) = (n : ℂ) • (𝔈).hermIdem := by
  simp only [Finset.sum_mul (s := Finset.univ) (f := fun j => (𝔈).wittDagger j),
    Finset.mul_sum, sum_witt_mul_wittDagger_mul_hermIdem, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

private theorem typeB_zero_apply (g : cliffordSmoothFun (n + n)) :
    (𝒮).typeB 0 g = (𝒮).hz g := by
  rw [DiracWeylSystem.typeB, pow_zero, one_smul, Module.End.smul_def]

private theorem typeC_zero_apply (g : cliffordSmoothFun (n + n)) :
    (𝒮).typeC 0 g = (𝒮).hzDagger g := by
  rw [DiracWeylSystem.typeC, pow_zero, one_smul, Module.End.smul_def]

/-- `B(0, 0, 0, 1) = z 𝔣ₖ† I ≠ 0`: at `z = (1, …, 1)` it is `I`. -/
private theorem typeB_zero_wittDagger_ne_zero (k : Fin n) :
    (𝒮).typeB 0 (smoothConst (coordOf ((𝔈).wittDagger k * (𝔈).hermIdem))) ≠ 0 := by
  intro h
  have := congrArg (fun f : cliffordSmoothFun (n + n) => f (onesPt n)) h
  simp only [typeB_zero_apply, hz_smoothConst_apply, hvec_onesPt,
    sum_witt_mul_wittDagger_mul_hermIdem, cliffordSmoothFun.zero_apply] at this
  exact coordOf_ne_zero hermIdem_ne_zero this

/-- `C(0, 0, 0, 0) = z† I ≠ 0` when `n ≥ 1`. -/
private theorem typeC_zero_hermIdem_ne_zero (hn : n ≠ 0) :
    (𝒮).typeC 0 (smoothConst (coordOf (𝔈).hermIdem)) ≠ 0 := by
  intro h
  have := congrArg (fun f : cliffordSmoothFun (n + n) => f (onesPt n)) h
  simp only [typeC_zero_apply, hzDagger_smoothConst_apply, hvecDagger_onesPt,
    cliffordSmoothFun.zero_apply] at this
  have h0 := coordOf_injective (this.trans coordOf_zero.symm)
  have := sum_witt_mul_sum_wittDagger_mul_hermIdem (n := n)
  rw [h0, mul_zero] at this
  exact hermIdem_ne_zero ((smul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 hn))

/-- [BDeSS08b, Proposition 13 (iv)–(v)] as printed, for every `p`, fail at `p = 0` when `n ≥ 1`:
for the constant `𝔣₁† I`, `Γ_z B = B` and `Γ_{z†} B = 0`. -/
theorem smoothDiracWeylC_not_forall_hGamma_typeB (hn : n ≠ 0) :
    ¬ ∀ (ψ : cliffordSmoothFun (n + n)) (k l j p : ℕ), (𝒮).IsRefinedHSphericalMonogenic ψ k l j →
      (𝒮).hGamma • (𝒮).typeB p ψ = (2 * (j : ℂ) + k) • (𝒮).typeB p ψ ∧
        (𝒮).hGammaDagger • (𝒮).typeB p ψ = (-((l : ℂ) + 1)) • (𝒮).typeB p ψ := by
  intro h
  have i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have href := isRefinedHSphericalMonogenic_smoothConst (n := n) (j := 1)
    (mu := (𝔈).wittDagger i * (𝔈).hermIdem)
    (by rw [CliffordGens.spinElt_mul_wittDagger_mul_hermIdem, Nat.cast_one, one_smul])
  exact typeB_zero_wittDagger_ne_zero i (eq_zero_of_smul_eq_smul (by norm_num)
    ((href.typeB_action 0).2.2.2.1.symm.trans (h _ 0 0 1 0 href).1))

/-- [BDeSS08b, Proposition 14 (iv)–(v)] as printed, for every `p`, fail at `p = 0` when `n ≥ 1`:
for the constant `I`, `Γ_z C = 0` and `Γ_{z†} C = (2n − 1) C`. -/
theorem smoothDiracWeylC_not_forall_hGamma_typeC (hn : n ≠ 0) :
    ¬ ∀ (ψ : cliffordSmoothFun (n + n)) (k l j p : ℕ), (𝒮).IsRefinedHSphericalMonogenic ψ k l j →
      (𝒮).hGamma • (𝒮).typeC p ψ = (-((k : ℂ) + 1)) • (𝒮).typeC p ψ ∧
        (𝒮).hGammaDagger • (𝒮).typeC p ψ = (2 * (n : ℂ) - 2 * j + l) • (𝒮).typeC p ψ := by
  intro h
  have href := isRefinedHSphericalMonogenic_smoothConst (n := n) (j := 0)
    (mu := (𝔈).hermIdem) (by rw [CliffordGens.spinElt_mul_hermIdem, Nat.cast_zero, zero_smul])
  exact typeC_zero_hermIdem_ne_zero hn (eq_zero_of_smul_eq_smul (by norm_num)
    ((href.typeC_action 0).2.2.2.1.symm.trans (h _ 0 0 0 0 href).1))

/-! ## Two indices -/

/-- `(∑ₖ 𝔣ₖ†) 𝔣ⱼ† I ≠ 0` for `i ≠ j`: `𝔣ⱼ 𝔣ᵢ` takes it to `I`. -/
private theorem sum_wittDagger_mul_wittDagger_mul_hermIdem_ne_zero {i j : Fin n} (hij : i ≠ j) :
    (∑ k, (𝔈).wittDagger k) * ((𝔈).wittDagger j * (𝔈).hermIdem) ≠ 0 := by
  have hi : (𝔈).witt i * ((∑ k, (𝔈).wittDagger k) * ((𝔈).wittDagger j * (𝔈).hermIdem)) =
      (𝔈).wittDagger j * (𝔈).hermIdem := by
    rw [Finset.sum_mul, Finset.mul_sum]
    have : ∀ k, (𝔈).witt i * ((𝔈).wittDagger k * ((𝔈).wittDagger j * (𝔈).hermIdem)) =
        if i = k then (𝔈).wittDagger j * (𝔈).hermIdem else 0 := by
      intro k
      rw [← mul_assoc, show (𝔈).witt i * (𝔈).wittDagger k = (if i = k then 1 else 0) -
        (𝔈).wittDagger k * (𝔈).witt i from eq_sub_of_add_eq ((𝔈).witt_mul_wittDagger_add i k),
        sub_mul, mul_assoc, CliffordGens.witt_mul_wittDagger_mul_hermIdem,
        ite_eq_right_iff.2 fun h => absurd h hij, mul_zero, sub_zero]
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  intro h
  have := congrArg (fun x => (𝔈).witt j * ((𝔈).witt i * x)) h
  simp only [hi, mul_zero, CliffordGens.witt_mul_wittDagger_mul_hermIdem] at this
  exact hermIdem_ne_zero (by simpa using this)

/-- If `(z∂_z† + z†∂_z)(z ∧ z†) = −½|z|²(z∂_z† + z†∂_z)`, as printed, then `|z|² z†∂_z = 0`. -/
private theorem hNormSq_mul_hzDagger_mul_hDirac_of_hWedge_printed {R : Type*} [Ring R] [Algebra ℂ R]
    (S : DiracWeylSystem R (n + n))
    (h : (S.hz * S.hDiracDagger + S.hzDagger * S.hDirac) * S.hWedge =
      -((1 / 2 : ℂ) • (S.hNormSq * (S.hz * S.hDiracDagger + S.hzDagger * S.hDirac)))) :
    S.hNormSq * (S.hzDagger * S.hDirac) = 0 := by
  have k1 := neg_inj.1 ((S.intertwining_hWedge).2.2.2.2.2.2.2.2.symm.trans h)
  have key := smul_right_injective R (by norm_num : (1 / 2 : ℂ) ≠ 0) k1
  have h3 := sub_eq_zero.2 key
  rw [mul_sub, mul_add, show ∀ a b : R, a - b - (a + b) = -(b + b) from fun a b => by abel,
    neg_eq_zero, ← two_smul ℂ] at h3
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- [BDeSS08b, Proposition 11 (ix)] as printed fails for `n ≥ 2`: on `g = zⱼ I`,
`z†∂_z g = z† 𝔣ⱼ† I` and `|z|² z† 𝔣ⱼ† I ≠ 0` at `z = (1, …, 1)`. -/
theorem smoothDiracWeylC_hWedge_printed_ne {i j : Fin n} (hij : i ≠ j) :
    ((𝒮).hz * (𝒮).hDiracDagger + (𝒮).hzDagger * (𝒮).hDirac) * (𝒮).hWedge ≠
      -((1 / 2 : ℂ) • ((𝒮).hNormSq * ((𝒮).hz * (𝒮).hDiracDagger + (𝒮).hzDagger * (𝒮).hDirac))) := by
  intro h
  have hB := hNormSq_mul_hzDagger_mul_hDirac_of_hWedge_printed _ h
  have hg := LinearMap.congr_fun hB ((𝒮).zCoord j (smoothConst (coordOf (𝔈).hermIdem)))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hDirac_zCoord_smoothConst, LinearMap.zero_apply] at hg
  have := congrArg (fun f : cliffordSmoothFun (n + n) => f (onesPt n)) hg
  rw [hNormSq_onesPt, hzDagger_smoothConst_apply, hvecDagger_onesPt,
    cliffordSmoothFun.zero_apply] at this
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  exact sum_wittDagger_mul_wittDagger_mul_hermIdem_ne_zero hij (coordOf_injective
    (((smul_eq_zero.1 this).resolve_left hn).trans coordOf_zero.symm))

/-! ## Two spherical monogenics with the same eigenvalues -/

private theorem hEulerDagger_zcCoord (k : Fin n) (g : cliffordSmoothFun (n + n)) :
    (𝒮).hEulerDagger ((𝒮).zcCoord k g) = (𝒮).zcCoord k ((𝒮).hEulerDagger g) + (𝒮).zcCoord k g := by
  rw [apply_apply_of_mul_eq ((𝒮).hEulerDagger_mul_zcCoord k), LinearMap.add_apply,
    mul_apply_eq_comp]

private theorem hDiracDagger_zcCoord (k : Fin n) (g : cliffordSmoothFun (n + n)) :
    (𝒮).hDiracDagger ((𝒮).zcCoord k g) = (𝒮).zcCoord k ((𝒮).hDiracDagger g) + (𝒮).witt k g := by
  rw [apply_apply_of_mul_eq ((𝒮).hDiracDagger_mul_zcCoord k), LinearMap.add_apply,
    mul_apply_eq_comp]

/-- `zᵢ z̄ⱼ 𝔣ᵢ† I`, `i ≠ j`, is a refined `h`-spherical monogenic of degree `(1, 1)` and spin
degree `1`. -/
private theorem isRefinedHSphericalMonogenic_zCoord_zcCoord {i j : Fin n} (hij : i ≠ j) :
    (𝒮).IsRefinedHSphericalMonogenic ((𝒮).zCoord i ((𝒮).zcCoord j
      (smoothConst (coordOf ((𝔈).wittDagger i * (𝔈).hermIdem))))) 1 1 1 := by
  set c := smoothConst (coordOf ((𝔈).wittDagger i * (𝔈).hermIdem)) with hc
  have hβ : (𝒮).spinEuler c = c := by
    rw [hc, spinEuler_eq_smoothCliffordOpCC, smoothCliffordOpCC_smoothConst,
      CliffordGens.spinElt_mul_wittDagger_mul_hermIdem]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [Module.End.smul_def]
  · rw [apply_apply_of_mul_eq ((𝒮).hEuler_mul_zCoord i), LinearMap.add_apply, mul_apply_eq_comp,
      apply_apply_of_mul_eq ((𝒮).hEuler_mul_zcCoord j), mul_apply_eq_comp, hc, hEuler_smoothConst,
      map_zero, map_zero, zero_add, Nat.cast_one, one_smul]
  · rw [apply_apply_of_mul_eq ((𝒮).hEulerDagger_mul_zCoord i), mul_apply_eq_comp,
      hEulerDagger_zcCoord, hc, hEulerDagger_smoothConst, map_zero, zero_add, Nat.cast_one,
      one_smul]
  · rw [hDirac_zCoord, apply_apply_of_mul_eq ((𝒮).hDirac_mul_zcCoord j), mul_apply_eq_comp, hc,
      hDirac_smoothConst, map_zero, map_zero, zero_add,
      apply_apply_of_mul_eq ((𝒮).wittDagger_commute_zcCoord i j), mul_apply_eq_comp,
      ← smoothCliffordOpCC_wittDagger, smoothCliffordOpCC_smoothConst, ← mul_assoc,
      CliffordGens.wittDagger_mul_self, zero_mul, coordOf_zero, smoothConst_zero, map_zero]
  · rw [apply_apply_of_mul_eq ((𝒮).hDiracDagger_mul_zCoord i), mul_apply_eq_comp,
      hDiracDagger_zcCoord, hc, hDiracDagger_smoothConst, map_zero, zero_add,
      ← smoothCliffordOpCC_witt, smoothCliffordOpCC_smoothConst,
      CliffordGens.witt_mul_wittDagger_mul_hermIdem, ite_eq_right_iff.2 fun h => absurd h hij.symm,
      coordOf_zero, smoothConst_zero, map_zero]
  · rw [apply_apply_of_mul_eq ((𝒮).spinEuler_commute ((𝒮).commG_zCoord i)), mul_apply_eq_comp,
      apply_apply_of_mul_eq ((𝒮).spinEuler_commute ((𝒮).commG_zcCoord j)), mul_apply_eq_comp, hβ,
      Nat.cast_one, one_smul]

/-- `B(0, 1, 1, 1) = z zᵢ z̄ⱼ 𝔣ᵢ† I ≠ 0`: at `z = (1, …, 1)` it is `I`. -/
private theorem typeB_zero_zCoord_zcCoord_ne_zero (i j : Fin n) :
    (𝒮).typeB 0 ((𝒮).zCoord i ((𝒮).zcCoord j
      (smoothConst (coordOf ((𝔈).wittDagger i * (𝔈).hermIdem))))) ≠ 0 := by
  intro h
  rw [typeB_zero_apply, apply_apply_of_mul_eq ((𝒮).hz_mul_zCoord i), mul_apply_eq_comp,
    apply_apply_of_mul_eq ((𝒮).hz_mul_zcCoord j), mul_apply_eq_comp] at h
  have := congrArg (fun f : cliffordSmoothFun (n + n) => f (onesPt n)) h
  simp only [zCoord_apply, zcCoord_apply, zAt_onesPt, hz_smoothConst_apply, hvec_ones,
    sum_witt_mul_wittDagger_mul_hermIdem, map_one, one_smul, cliffordSmoothFun.zero_apply] at this
  exact coordOf_ne_zero hermIdem_ne_zero this

/-- `B(1, 0, 0, 1) = |z|² z 𝔣ᵢ† I ≠ 0`: at `z = (1, …, 1)` it is `n I`. -/
private theorem typeB_one_wittDagger_ne_zero (i : Fin n) :
    (𝒮).typeB 1 (smoothConst (coordOf ((𝔈).wittDagger i * (𝔈).hermIdem))) ≠ 0 := by
  intro h
  rw [DiracWeylSystem.typeB, pow_one, Module.End.smul_def, Module.End.smul_def] at h
  have := congrArg (fun f : cliffordSmoothFun (n + n) => f (onesPt n)) h
  simp only [hNormSq_onesPt, hz_smoothConst_apply, hvec_onesPt,
    sum_witt_mul_wittDagger_mul_hermIdem, cliffordSmoothFun.zero_apply] at this
  exact coordOf_ne_zero hermIdem_ne_zero
    ((smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (Fin.pos i).ne'))

/-- [BDeSS08b, Theorem 6] for type `B` as printed: no function of the eigenvalues of `E_z`,
`E_{z†}`, `β`, `Γ_z`, `Γ_{z†}` recovers `(p, k, l, j)` when `n ≥ 2`: `B(0, 1, 1, 1)` of
`zᵢ z̄ⱼ 𝔣ᵢ† I` and `B(1, 0, 0, 1)` of `𝔣ᵢ† I` are nonzero with the eigenvalues `2, 1, 0, 2, −1`. -/
theorem smoothDiracWeylC_not_exists_typeB_numbers {i j : Fin n} (hij : i ≠ j) :
    ¬ ∃ F : ℂ → ℂ → ℂ → ℂ → ℂ → ℕ × ℕ × ℕ × ℕ, ∀ (ψ : cliffordSmoothFun (n + n)) (k l j p : ℕ),
      (𝒮).IsRefinedHSphericalMonogenic ψ k l j → (𝒮).typeB p ψ ≠ 0 → ∀ a b c d e : ℂ,
        (𝒮).hEuler • (𝒮).typeB p ψ = a • (𝒮).typeB p ψ →
        (𝒮).hEulerDagger • (𝒮).typeB p ψ = b • (𝒮).typeB p ψ →
        (𝒮).spinEuler • (𝒮).typeB p ψ = c • (𝒮).typeB p ψ →
        (𝒮).hGamma • (𝒮).typeB p ψ = d • (𝒮).typeB p ψ →
        (𝒮).hGammaDagger • (𝒮).typeB p ψ = e • (𝒮).typeB p ψ → F a b c d e = (p, k, l, j) := by
  rintro ⟨F, hF⟩
  have h1 := isRefinedHSphericalMonogenic_zCoord_zcCoord hij
  have h0 := isRefinedHSphericalMonogenic_smoothConst (n := n) (j := 1)
    (mu := (𝔈).wittDagger i * (𝔈).hermIdem)
    (by rw [CliffordGens.spinElt_mul_wittDagger_mul_hermIdem, Nat.cast_one, one_smul])
  obtain ⟨a1, b1, c1, d1, e1, -⟩ := h1.typeB_action 0
  obtain ⟨a0, b0, c0, d0, e0, -⟩ := h0.typeB_action 1
  have := (hF _ 1 1 1 0 h1 (typeB_zero_zCoord_zcCoord_ne_zero i j) 2 1 0 2 (-1)
    (by rw [a1]; norm_num) (by rw [b1]; norm_num) (by rw [c1]; norm_num) (by rw [d1]; norm_num)
    (by rw [e1]; congr 1; norm_num)).symm.trans
    (hF _ 0 0 1 1 h0 (typeB_one_wittDagger_ne_zero i) 2 1 0 2 (-1)
    (by rw [a0]; norm_num) (by rw [b0]; norm_num) (by rw [c0]; norm_num) (by rw [d0]; norm_num)
    (by rw [e0]; congr 1; norm_num))
  simp at this

/-- [BDeSS05c, Theorem 5.6] as printed, for type `B`: no function of the eigenvalues of `E_z`
(or of `E_{z†}`), `β`, `Γ_z`, `Γ_{z†}` recovers `(p, k, l, j)` when `n ≥ 2`, a fortiori of
`smoothDiracWeylC_not_exists_typeB_numbers`. -/
theorem smoothDiracWeylC_not_exists_typeB_numbers_four {i j : Fin n} (hij : i ≠ j) :
    (¬ ∃ F : ℂ → ℂ → ℂ → ℂ → ℕ × ℕ × ℕ × ℕ, ∀ (ψ : cliffordSmoothFun (n + n)) (k l j p : ℕ),
      (𝒮).IsRefinedHSphericalMonogenic ψ k l j → (𝒮).typeB p ψ ≠ 0 → ∀ a c d e : ℂ,
        (𝒮).hEuler • (𝒮).typeB p ψ = a • (𝒮).typeB p ψ →
        (𝒮).spinEuler • (𝒮).typeB p ψ = c • (𝒮).typeB p ψ →
        (𝒮).hGamma • (𝒮).typeB p ψ = d • (𝒮).typeB p ψ →
        (𝒮).hGammaDagger • (𝒮).typeB p ψ = e • (𝒮).typeB p ψ → F a c d e = (p, k, l, j)) ∧
    (¬ ∃ F : ℂ → ℂ → ℂ → ℂ → ℕ × ℕ × ℕ × ℕ, ∀ (ψ : cliffordSmoothFun (n + n)) (k l j p : ℕ),
      (𝒮).IsRefinedHSphericalMonogenic ψ k l j → (𝒮).typeB p ψ ≠ 0 → ∀ b c d e : ℂ,
        (𝒮).hEulerDagger • (𝒮).typeB p ψ = b • (𝒮).typeB p ψ →
        (𝒮).spinEuler • (𝒮).typeB p ψ = c • (𝒮).typeB p ψ →
        (𝒮).hGamma • (𝒮).typeB p ψ = d • (𝒮).typeB p ψ →
        (𝒮).hGammaDagger • (𝒮).typeB p ψ = e • (𝒮).typeB p ψ → F b c d e = (p, k, l, j)) := by
  refine ⟨fun ⟨F, hF⟩ => smoothDiracWeylC_not_exists_typeB_numbers hij
    ⟨fun a _ c d e => F a c d e, fun ψ k l j p h hB a _ c d e ha _ hc hd he =>
      hF ψ k l j p h hB a c d e ha hc hd he⟩,
    fun ⟨F, hF⟩ => smoothDiracWeylC_not_exists_typeB_numbers hij
    ⟨fun _ b c d e => F b c d e, fun ψ k l j p h hB _ b c d e _ hb hc hd he =>
      hF ψ k l j p h hB b c d e hb hc hd he⟩⟩

/-! ## Type `D` -/

private theorem hNormSq_pow_onesPt (p : ℕ) (g : cliffordSmoothFun (n + n)) :
    ((𝒮).hNormSq ^ p) g (onesPt n) = ((n : ℂ) ^ p) • g (onesPt n) := by
  induction p generalizing g with
  | zero => simp
  | succ p ih => rw [pow_succ, mul_apply_eq_comp, ih, hNormSq_onesPt, smul_smul, pow_succ]

/-- `B(p, 0, 0, 1) = |z|^{2p} z 𝔣ᵢ† I ≠ 0`: at `z = (1, …, 1)` it is `nᵖ I`. -/
private theorem typeB_wittDagger_ne_zero (i : Fin n) (p : ℕ) :
    (𝒮).typeB p (smoothConst (coordOf ((𝔈).wittDagger i * (𝔈).hermIdem))) ≠ 0 := by
  intro h
  rw [DiracWeylSystem.typeB, Module.End.smul_def, Module.End.smul_def] at h
  have := congrArg (fun f : cliffordSmoothFun (n + n) => f (onesPt n)) h
  simp only [hNormSq_pow_onesPt, hz_smoothConst_apply, hvec_onesPt,
    sum_witt_mul_wittDagger_mul_hermIdem, cliffordSmoothFun.zero_apply] at this
  exact coordOf_ne_zero hermIdem_ne_zero
    ((smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fin.pos i).ne')))

/-- `B(p, 1, 1, 1) = |z|^{2p} z zᵢ z̄ⱼ 𝔣ᵢ† I ≠ 0`: at `z = (1, …, 1)` it is `nᵖ I`. -/
private theorem typeB_zCoord_zcCoord_ne_zero (i j : Fin n) (p : ℕ) :
    (𝒮).typeB p ((𝒮).zCoord i ((𝒮).zcCoord j
      (smoothConst (coordOf ((𝔈).wittDagger i * (𝔈).hermIdem))))) ≠ 0 := by
  intro h
  rw [DiracWeylSystem.typeB, Module.End.smul_def, Module.End.smul_def,
    apply_apply_of_mul_eq ((𝒮).hz_mul_zCoord i), mul_apply_eq_comp,
    apply_apply_of_mul_eq ((𝒮).hz_mul_zcCoord j), mul_apply_eq_comp] at h
  have := congrArg (fun f : cliffordSmoothFun (n + n) => f (onesPt n)) h
  simp only [hNormSq_pow_onesPt, zCoord_apply, zcCoord_apply, zAt_onesPt, hz_smoothConst_apply,
    hvec_ones, sum_witt_mul_wittDagger_mul_hermIdem, map_one, one_smul,
    cliffordSmoothFun.zero_apply] at this
  exact coordOf_ne_zero hermIdem_ne_zero
    ((smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fin.pos i).ne')))

/-- `C(p, 0, 0, 1) = |z|^{2p} z† 𝔣ⱼ† I ≠ 0` for `n ≥ 2`. -/
private theorem typeC_wittDagger_ne_zero {i j : Fin n} (hij : i ≠ j) (p : ℕ) :
    (𝒮).typeC p (smoothConst (coordOf ((𝔈).wittDagger j * (𝔈).hermIdem))) ≠ 0 := by
  intro h
  rw [DiracWeylSystem.typeC, Module.End.smul_def, Module.End.smul_def] at h
  have := congrArg (fun f : cliffordSmoothFun (n + n) => f (onesPt n)) h
  simp only [hNormSq_pow_onesPt, hzDagger_smoothConst_apply, hvecDagger_onesPt,
    cliffordSmoothFun.zero_apply] at this
  exact sum_wittDagger_mul_wittDagger_mul_hermIdem_ne_zero hij (coordOf_injective
    (((smul_eq_zero.1 this).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fin.pos i).ne'))).trans coordOf_zero.symm))

private theorem isRefinedHSphericalMonogenic_wittDagger (j : Fin n) :
    (𝒮).IsRefinedHSphericalMonogenic
      (smoothConst (coordOf ((𝔈).wittDagger j * (𝔈).hermIdem))) 0 0 1 :=
  isRefinedHSphericalMonogenic_smoothConst
    (by rw [CliffordGens.spinElt_mul_wittDagger_mul_hermIdem, Nat.cast_one, one_smul])

/-- [BDeSS05c, Theorem 5.7]: for `n ≥ 2`, `D(0, 0, 0, 1) = (z ∧ z†) 𝔣ⱼ† I` is nonzero and an
eigenvector of neither `Γ_z` nor `Γ_{z†}`. -/
theorem smoothDiracWeylC_typeD_not_eigen {i j : Fin n} (hij : i ≠ j) :
    (𝒮).typeD 0 (smoothConst (coordOf ((𝔈).wittDagger j * (𝔈).hermIdem))) ≠ 0 ∧
    ∀ c : ℂ,
      (𝒮).hGamma • (𝒮).typeD 0 (smoothConst (coordOf ((𝔈).wittDagger j * (𝔈).hermIdem))) ≠
        c • (𝒮).typeD 0 (smoothConst (coordOf ((𝔈).wittDagger j * (𝔈).hermIdem))) ∧
      (𝒮).hGammaDagger • (𝒮).typeD 0 (smoothConst (coordOf ((𝔈).wittDagger j * (𝔈).hermIdem))) ≠
        c • (𝒮).typeD 0 (smoothConst (coordOf ((𝔈).wittDagger j * (𝔈).hermIdem))) := by
  have h := isRefinedHSphericalMonogenic_wittDagger (n := n) j
  have hB := typeB_wittDagger_ne_zero j 1
  have hC := typeC_wittDagger_ne_zero hij 1
  refine ⟨fun hD => hB ((𝒮).typeB_succ_eq_zero_of_typeD hD), fun c =>
    ⟨h.typeD_hGamma_ne hB hC c, h.typeD_hGammaDagger_ne hB hC ?_ c⟩⟩
  intro hK
  have : ((1 : ℕ) : ℂ) = ((2 * n : ℕ) : ℂ) := by push_cast; linear_combination 2 * hK
  have := Nat.cast_injective this
  omega

/-- [BDeSS05c, Theorem 5.7]: the eigenvalues of `E_z`, `E_{z†}`, `β`, `z∂_z†`, `z†∂_z` on a nonzero
`D(p, k, l, j)` do not determine `(p, k, l, j)` when `n ≥ 2`: `D(0, 1, 1, 1)` of `zᵢ z̄ⱼ 𝔣ᵢ† I` and
`D(1, 0, 0, 1)` of `𝔣ᵢ† I` are nonzero with the eigenvalues `2, 2, 1, 0, 0`. -/
theorem smoothDiracWeylC_not_exists_typeD_numbers {i j : Fin n} (hij : i ≠ j) :
    ¬ ∃ F : ℂ → ℂ → ℂ → ℂ → ℂ → ℕ × ℕ × ℕ × ℕ, ∀ (ψ : cliffordSmoothFun (n + n)) (k l j p : ℕ),
      (𝒮).IsRefinedHSphericalMonogenic ψ k l j → (𝒮).typeD p ψ ≠ 0 → ∀ a b c d e : ℂ,
        (𝒮).hEuler • (𝒮).typeD p ψ = a • (𝒮).typeD p ψ →
        (𝒮).hEulerDagger • (𝒮).typeD p ψ = b • (𝒮).typeD p ψ →
        (𝒮).spinEuler • (𝒮).typeD p ψ = c • (𝒮).typeD p ψ →
        ((𝒮).hz * (𝒮).hDiracDagger) • (𝒮).typeD p ψ = d • (𝒮).typeD p ψ →
        ((𝒮).hzDagger * (𝒮).hDirac) • (𝒮).typeD p ψ = e • (𝒮).typeD p ψ →
          F a b c d e = (p, k, l, j) := by
  rintro ⟨F, hF⟩
  have h1 := isRefinedHSphericalMonogenic_zCoord_zcCoord hij
  have h0 := isRefinedHSphericalMonogenic_wittDagger (n := n) i
  obtain ⟨a1, b1, c1, -, -, -, f1, g1⟩ := h1.typeD_action 0
  obtain ⟨a0, b0, c0, -, -, -, f0, g0⟩ := h0.typeD_action 1
  have hD1 : (𝒮).typeD 0 ((𝒮).zCoord i ((𝒮).zcCoord j
      (smoothConst (coordOf ((𝔈).wittDagger i * (𝔈).hermIdem))))) ≠ 0 := fun hD =>
    typeB_zCoord_zcCoord_ne_zero i j 1 ((𝒮).typeB_succ_eq_zero_of_typeD hD)
  have hD0 : (𝒮).typeD 1 (smoothConst (coordOf ((𝔈).wittDagger i * (𝔈).hermIdem))) ≠ 0 :=
    fun hD =>
    typeB_wittDagger_ne_zero i 2 ((𝒮).typeB_succ_eq_zero_of_typeD hD)
  have := (hF _ 1 1 1 0 h1 hD1 2 2 1 0 0 (by rw [a1]; norm_num) (by rw [b1]; norm_num)
    (by rw [c1]; norm_num) (by rw [f1, zero_smul]) (by rw [g1, zero_smul])).symm.trans
    (hF _ 0 0 1 1 h0 hD0 2 2 1 0 0 (by rw [a0]; norm_num) (by rw [b0]; norm_num)
    (by rw [c0]; norm_num) (by rw [f0, zero_smul]) (by rw [g0, zero_smul]))
  simp at this

/-! ## Powers of the coordinates -/

private theorem apply_pow_comm {A Z : Module.End ℂ (cliffordSmoothFun m)} (h : A * Z = Z * A) (k : ℕ)
    (g : cliffordSmoothFun m) : A ((Z ^ k) g) = (Z ^ k) (A g) := by
  rw [← mul_apply_eq_comp, (Commute.pow_right h k).eq, mul_apply_eq_comp]

/-- `A Zᵏ g = Zᵏ A g + k Zᵏ g` when `A Z = Z A + Z`. -/
private theorem apply_pow_of_mul_eq_add_self {A Z : Module.End ℂ (cliffordSmoothFun m)}
    (h : A * Z = Z * A + Z) (k : ℕ) (g : cliffordSmoothFun m) :
    A ((Z ^ k) g) = (Z ^ k) (A g) + (k : ℂ) • (Z ^ k) g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, apply_apply_of_mul_eq h, LinearMap.add_apply,
      mul_apply_eq_comp, ih, map_add, map_smul, mul_apply_eq_comp]
    push_cast
    module

/-- `A Zᵏ g = Zᵏ A g` when `A Z = Z A + C`, `C` commutes with `Z` and kills `g`. -/
private theorem apply_pow_of_mul_eq_add {A Z C : Module.End ℂ (cliffordSmoothFun m)}
    (h : A * Z = Z * A + C) (hC : C * Z = Z * C) {g : cliffordSmoothFun m} (hg : C g = 0)
    (k : ℕ) : A ((Z ^ k) g) = (Z ^ k) (A g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, apply_apply_of_mul_eq h, LinearMap.add_apply,
      mul_apply_eq_comp, ih, apply_pow_comm hC, hg, map_zero, add_zero, mul_apply_eq_comp]

/-- **[BDeSS08b, Example 2]**: `zⱼᵏ 𝔣ⱼ†` is an `h`-spherical monogenic of degree `(k, 0)`. -/
theorem isHSphericalMonogenic_zCoord_pow (j : Fin n) (k : ℕ) :
    (𝒮).IsHSphericalMonogenic (((𝒮).zCoord j ^ k) (smoothConst (coordOf ((𝔈).wittDagger j)))) k 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Module.End.smul_def, apply_pow_of_mul_eq_add_self ((𝒮).hEuler_mul_zCoord j),
      hEuler_smoothConst, map_zero, zero_add]
  · rw [Module.End.smul_def, apply_pow_comm ((𝒮).hEulerDagger_mul_zCoord j),
      hEulerDagger_smoothConst, map_zero, Nat.cast_zero, zero_smul]
  · rw [Module.End.smul_def, apply_pow_of_mul_eq_add ((𝒮).hDirac_mul_zCoord j)
      ((𝒮).wittDagger_commute_zCoord j j), hDirac_smoothConst, map_zero]
    rw [← smoothCliffordOpCC_wittDagger, smoothCliffordOpCC_smoothConst,
      CliffordGens.wittDagger_mul_self, coordOf_zero, smoothConst_zero]
  · rw [Module.End.smul_def, apply_pow_comm ((𝒮).hDiracDagger_mul_zCoord j),
      hDiracDagger_smoothConst, map_zero]

/-- **[BDeSS08b, Example 2]**: `z̄ⱼˡ 𝔣ⱼ` is an `h`-spherical monogenic of degree `(0, l)`. -/
theorem isHSphericalMonogenic_zcCoord_pow (j : Fin n) (l : ℕ) :
    (𝒮).IsHSphericalMonogenic (((𝒮).zcCoord j ^ l) (smoothConst (coordOf ((𝔈).witt j)))) 0 l := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Module.End.smul_def, apply_pow_comm ((𝒮).hEuler_mul_zcCoord j), hEuler_smoothConst,
      map_zero, Nat.cast_zero, zero_smul]
  · rw [Module.End.smul_def, apply_pow_of_mul_eq_add_self ((𝒮).hEulerDagger_mul_zcCoord j),
      hEulerDagger_smoothConst, map_zero, zero_add]
  · rw [Module.End.smul_def, apply_pow_comm ((𝒮).hDirac_mul_zcCoord j), hDirac_smoothConst,
      map_zero]
  · rw [Module.End.smul_def, apply_pow_of_mul_eq_add ((𝒮).hDiracDagger_mul_zcCoord j)
      ((𝒮).witt_commute_zcCoord j j), hDiracDagger_smoothConst, map_zero]
    rw [← smoothCliffordOpCC_witt, smoothCliffordOpCC_smoothConst, CliffordGens.witt_mul_self,
      coordOf_zero, smoothConst_zero]

/-- **[BDeSS08b, Example 2]**: for `j₁ ≠ j₂`, `z_{j₁}ᵏ z̄_{j₂}ˡ 𝔣_{j₁}† 𝔣_{j₂}` is an
`h`-spherical monogenic of degree `(k, l)`. -/
theorem isHSphericalMonogenic_zCoord_pow_zcCoord_pow {j₁ j₂ : Fin n} (h : j₁ ≠ j₂) (k l : ℕ) :
    (𝒮).IsHSphericalMonogenic (((𝒮).zCoord j₁ ^ k) (((𝒮).zcCoord j₂ ^ l)
      (smoothConst (coordOf ((𝔈).wittDagger j₁ * (𝔈).witt j₂))))) k l := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Module.End.smul_def, apply_pow_of_mul_eq_add_self ((𝒮).hEuler_mul_zCoord j₁),
      apply_pow_comm ((𝒮).hEuler_mul_zcCoord j₂), hEuler_smoothConst, map_zero, map_zero,
      zero_add]
  · rw [Module.End.smul_def, apply_pow_comm ((𝒮).hEulerDagger_mul_zCoord j₁),
      apply_pow_of_mul_eq_add_self ((𝒮).hEulerDagger_mul_zcCoord j₂), hEulerDagger_smoothConst,
      map_zero, zero_add, map_smul]
  · have h0 : (𝒮).wittDagger j₁ (((𝒮).zcCoord j₂ ^ l)
        (smoothConst (coordOf ((𝔈).wittDagger j₁ * (𝔈).witt j₂)))) = 0 := by
      rw [apply_pow_comm ((𝒮).wittDagger_commute_zcCoord j₁ j₂), ← smoothCliffordOpCC_wittDagger,
        smoothCliffordOpCC_smoothConst, ← mul_assoc, CliffordGens.wittDagger_mul_self, zero_mul,
        coordOf_zero, smoothConst_zero, map_zero]
    rw [Module.End.smul_def, apply_pow_of_mul_eq_add ((𝒮).hDirac_mul_zCoord j₁)
      ((𝒮).wittDagger_commute_zCoord j₁ j₁) h0, apply_pow_comm ((𝒮).hDirac_mul_zcCoord j₂),
      hDirac_smoothConst, map_zero, map_zero]
  · have h0 : (𝒮).witt j₂ (smoothConst (coordOf ((𝔈).wittDagger j₁ * (𝔈).witt j₂))) = 0 := by
      have e := congrArg (· * (𝔈).witt j₂) ((𝔈).witt_mul_wittDagger_add j₂ j₁)
      simp only [add_mul, mul_assoc, CliffordGens.witt_mul_self, mul_zero, add_zero,
        ite_eq_right_iff.2 fun h' => absurd h' h.symm, zero_mul] at e
      rw [← smoothCliffordOpCC_witt, smoothCliffordOpCC_smoothConst, ← mul_assoc, mul_assoc, e,
        coordOf_zero, smoothConst_zero]
    rw [Module.End.smul_def, apply_pow_comm ((𝒮).hDiracDagger_mul_zCoord j₁),
      apply_pow_of_mul_eq_add ((𝒮).hDiracDagger_mul_zcCoord j₂) ((𝒮).witt_commute_zcCoord j₂ j₂)
      h0, hDiracDagger_smoothConst, map_zero, map_zero]

/-! ## `|z|²` is injective -/

theorem eq_zero_of_hNormSq_eq_zero (hn : 0 < n) {v : cliffordSmoothFun (n + n)}
    (h : (𝒮).hNormSq v = 0) : v = 0 := by
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin (n + n)), ξ ≠ 0 → v ξ = 0 := by
    intro ξ hξ
    have := congrArg (fun f : cliffordSmoothFun (n + n) => f ξ) h
    simp only [hNormSq_apply, cliffordSmoothFun.zero_apply] at this
    refine (smul_eq_zero.1 this).resolve_left fun h0 => hξ ?_
    simp only [Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h0
    have hz : ∀ j, zAt ξ j = 0 := fun j => Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1 h0 j
        (Finset.mem_univ j))
    ext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · have := congrArg Complex.re (hz j)
      simpa [zAt] using this
    · have := congrArg Complex.im (hz j)
      simpa [zAt, -Fin.natAdd_eq_addNat] using this
  have : Nontrivial (EuclideanSpace ℝ (Fin (n + n))) := by
    have : Nonempty (Fin (n + n)) := ⟨⟨0, by omega⟩⟩
    infer_instance
  refine cliffordSmoothFun.ext fun ξ => ?_
  have hc := (cliffordSmoothFun.contDiff v).continuous
  exact congrFun ((Continuous.ext_on (dense_compl_singleton 0) hc continuous_const
    fun x hx => hpt x hx)) ξ

/-- **[BDeSS08b, Lemma 24]** on smooth functions, `p ≥ 1`. -/
theorem smooth_eq_zero_of_hz_hzDagger_pow_add {P Q : cliffordSmoothFun (n + n)} (p : ℕ)
    (h : ((𝒮).hz * (𝒮).hzDagger) ^ (p + 1) • P + ((𝒮).hzDagger * (𝒮).hz) ^ (p + 1) • Q = 0) :
    (𝒮).hzDagger • P = 0 ∧ (𝒮).hz • Q = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [DiracWeylSystem.hz, DiracWeylSystem.hzDagger]
  exact (𝒮).eq_zero_of_hz_hzDagger_pow_add (fun _ hv => eq_zero_of_hNormSq_eq_zero hn hv) p h

/-- **[BDeSS08b, Lemma 25]** on smooth functions. -/
theorem smooth_eq_zero_of_hzDagger_hz_hzDagger_pow_add {P Q : cliffordSmoothFun (n + n)} (p : ℕ)
    (h : ((𝒮).hzDagger * ((𝒮).hz * (𝒮).hzDagger) ^ p) • P +
      ((𝒮).hz * ((𝒮).hzDagger * (𝒮).hz) ^ p) • Q = 0) :
    (𝒮).hzDagger • P = 0 ∧ (𝒮).hz • Q = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [DiracWeylSystem.hz, DiracWeylSystem.hzDagger]
  exact (𝒮).eq_zero_of_hzDagger_hz_hzDagger_pow_add
    (fun _ hv => eq_zero_of_hNormSq_eq_zero hn hv) p h

end CliffordAnalysis
