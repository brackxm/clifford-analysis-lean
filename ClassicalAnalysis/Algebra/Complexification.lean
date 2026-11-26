/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The complexification `ℂ ⊗_ℝ V` of a real vector space, and of its subspaces

For a real vector space `V`, every element of `ℂ ⊗_ℝ V` is `1 ⊗ a + i (1 ⊗ b)` for unique
`a, b ∈ V`: its real and imaginary parts `complexifyRe`, `complexifyIm`
(`one_tmul_add_I_smul_complexify`, `complexify_ext`).  A real-linear `T` acts by its base change
`T_ℂ = T.baseChange ℂ`, which commutes with both parts (`complexifyRe_baseChange`).

A real subspace `U ≤ V` complexifies to the complex subspace
`U_ℂ = {x : Re x, Im x ∈ U}` (`complexifySubmodule`), mathlib's base change `U.baseChange ℂ`
(`complexifySubmodule_eq_baseChange`).  This is compatible with everything a
decomposition needs: images and preimages under real maps (`complexifySubmodule_map`,
`complexifySubmodule_comap`), kernels (`complexifySubmodule_ker`), meets
(`complexifySubmodule_inf`), sums and suprema (`complexifySubmodule_sup`,
`complexifySubmodule_iSup`), disjointness and independence (`Disjoint.complexifySubmodule`,
`iSupIndep.complexifySubmodule`); and `U_ℂ` is finite-dimensional over `ℝ` with `U`
(`finiteDimensional_complexifySubmodule`).  So a real internal direct sum complexifies to a complex
one, piece by piece.

The real bilinear form `B_ℂ(x, y) = B(Re x, Re y) + B(Im x, Im y)` of a real form `B`
(`complexifyBilinForm`) is the real part of the Hermitian extension of `B`; multiplication by `i`
preserves it (`complexifyBilinForm_I_smul`).

Over any field, a subspace of a space of dimension at most one is `0` or all of it
(`submodule_eq_bot_or_eq_of_finrank_le_one`), and `dim(A ⊕ T B) = dim A + dim B` for `T`
injective (`finrank_sup_map_of_disjoint`). Left multiplication by `1 ⊗ a` commutes with both parts
(`complexifyRe_one_tmul_mul`, `complexifyIm_one_tmul_mul`).

For `V = ℝ[x]` the same parts are taken coefficientwise in `ℂ[x]` by `polyRe`, `polyIm`
(`ClassicalAnalysis/PotentialTheory/HarmonicComplexification.lean`), the form the scalar harmonic
theory uses; the two agree under mathlib's `MvPolynomial.algebraTensorAlgebra`.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ClassicalAnalysis

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The real part `z ⊗ v ↦ (Re z) v` of the complexification. -/
def complexifyRe : ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  TensorProduct.lift ((LinearMap.lsmul ℝ V).comp Complex.reLm)

/-- The imaginary part `z ⊗ v ↦ (Im z) v` of the complexification. -/
def complexifyIm : ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  TensorProduct.lift ((LinearMap.lsmul ℝ V).comp Complex.imLm)

@[simp]
theorem complexifyRe_tmul (z : ℂ) (v : V) : complexifyRe (z ⊗ₜ[ℝ] v) = z.re • v := by
  simp [complexifyRe]

@[simp]
theorem complexifyIm_tmul (z : ℂ) (v : V) : complexifyIm (z ⊗ₜ[ℝ] v) = z.im • v := by
  simp [complexifyIm]

/-- **Every element is `1 ⊗ Re x + i (1 ⊗ Im x)`.** -/
theorem one_tmul_add_I_smul_complexify (x : ℂ ⊗[ℝ] V) :
    (1 : ℂ) ⊗ₜ[ℝ] complexifyRe x + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] complexifyIm x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z v =>
    rw [complexifyRe_tmul, complexifyIm_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', ← add_tmul, Complex.real_smul,
      Complex.real_smul, smul_eq_mul, mul_one, mul_one, mul_comm, Complex.re_add_im]
  | add x y hx hy =>
    conv_rhs => rw [← hx, ← hy]
    simp only [map_add, tmul_add, smul_add]
    abel

/-- An element of the complexification is determined by its real and imaginary parts. -/
theorem complexify_ext {x y : ℂ ⊗[ℝ] V} (hre : complexifyRe x = complexifyRe y)
    (him : complexifyIm x = complexifyIm y) : x = y := by
  rw [← one_tmul_add_I_smul_complexify x, ← one_tmul_add_I_smul_complexify y, hre, him]

/-- An element with vanishing real and imaginary parts is `0`. -/
theorem eq_zero_of_complexifyRe_of_complexifyIm {x : ℂ ⊗[ℝ] V} (hre : complexifyRe x = 0)
    (him : complexifyIm x = 0) : x = 0 :=
  complexify_ext (by rw [hre, map_zero]) (by rw [him, map_zero])

/-- The real part of `z x`. -/
theorem complexifyRe_smul (z : ℂ) (x : ℂ ⊗[ℝ] V) :
    complexifyRe (z • x) = z.re • complexifyRe x - z.im • complexifyIm x := by
  induction x using TensorProduct.inductionOn with
  | tmul w v =>
    rw [TensorProduct.smul_tmul', complexifyRe_tmul, complexifyRe_tmul, complexifyIm_tmul,
      smul_eq_mul, Complex.mul_re, sub_smul, smul_smul, smul_smul]
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add, map_add, smul_add, smul_add]
    abel

/-- The imaginary part of `z x`. -/
theorem complexifyIm_smul (z : ℂ) (x : ℂ ⊗[ℝ] V) :
    complexifyIm (z • x) = z.re • complexifyIm x + z.im • complexifyRe x := by
  induction x using TensorProduct.inductionOn with
  | tmul w v =>
    rw [TensorProduct.smul_tmul', complexifyIm_tmul, complexifyIm_tmul, complexifyRe_tmul,
      smul_eq_mul, Complex.mul_im, add_smul, smul_smul, smul_smul]
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add, map_add, smul_add, smul_add]
    abel

@[simp]
theorem complexifyRe_I_smul (x : ℂ ⊗[ℝ] V) :
    complexifyRe (Complex.I • x) = -complexifyIm x := by
  simp [complexifyRe_smul]

@[simp]
theorem complexifyIm_I_smul (x : ℂ ⊗[ℝ] V) :
    complexifyIm (Complex.I • x) = complexifyRe x := by
  simp [complexifyIm_smul]

/-- The base change of a real map commutes with the real part. -/
@[simp]
theorem complexifyRe_baseChange (T : V →ₗ[ℝ] W) (x : ℂ ⊗[ℝ] V) :
    complexifyRe (T.baseChange ℂ x) = T (complexifyRe x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The base change of a real map commutes with the imaginary part. -/
@[simp]
theorem complexifyIm_baseChange (T : V →ₗ[ℝ] W) (x : ℂ ⊗[ℝ] V) :
    complexifyIm (T.baseChange ℂ x) = T (complexifyIm x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `Re((1 ⊗ a) x) = a Re x`. -/
theorem complexifyRe_one_tmul_mul {A : Type*} [Ring A] [Algebra ℝ A] (a : A) (x : ℂ ⊗[ℝ] A) :
    complexifyRe ((1 : ℂ) ⊗ₜ[ℝ] a * x) = a * complexifyRe x := by
  induction x using TensorProduct.inductionOn with
  | tmul z b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, complexifyRe_tmul, complexifyRe_tmul,
      mul_smul_comm]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]

/-- `Im((1 ⊗ a) x) = a Im x`. -/
theorem complexifyIm_one_tmul_mul {A : Type*} [Ring A] [Algebra ℝ A] (a : A) (x : ℂ ⊗[ℝ] A) :
    complexifyIm ((1 : ℂ) ⊗ₜ[ℝ] a * x) = a * complexifyIm x := by
  induction x using TensorProduct.inductionOn with
  | tmul z b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, complexifyIm_tmul, complexifyIm_tmul,
      mul_smul_comm]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]

/-! ### Complexified subspaces -/

/-- The complexification `U_ℂ = {x : Re x, Im x ∈ U}` of a real subspace `U`. -/
def complexifySubmodule (U : Submodule ℝ V) : Submodule ℂ (ℂ ⊗[ℝ] V) where
  carrier := {x | complexifyRe x ∈ U ∧ complexifyIm x ∈ U}
  add_mem' hx hy := ⟨by rw [map_add]; exact add_mem hx.1 hy.1,
    by rw [map_add]; exact add_mem hx.2 hy.2⟩
  zero_mem' := ⟨by rw [map_zero]; exact zero_mem U, by rw [map_zero]; exact zero_mem U⟩
  smul_mem' z x hx := ⟨by
      rw [complexifyRe_smul]; exact sub_mem (U.smul_mem _ hx.1) (U.smul_mem _ hx.2),
    by rw [complexifyIm_smul]; exact add_mem (U.smul_mem _ hx.2) (U.smul_mem _ hx.1)⟩

theorem mem_complexifySubmodule {U : Submodule ℝ V} {x : ℂ ⊗[ℝ] V} :
    x ∈ complexifySubmodule U ↔ complexifyRe x ∈ U ∧ complexifyIm x ∈ U :=
  Iff.rfl

theorem tmul_mem_complexifySubmodule {U : Submodule ℝ V} (z : ℂ) {v : V} (hv : v ∈ U) :
    z ⊗ₜ[ℝ] v ∈ complexifySubmodule U :=
  ⟨by rw [complexifyRe_tmul]; exact U.smul_mem _ hv,
    by rw [complexifyIm_tmul]; exact U.smul_mem _ hv⟩

@[simp]
theorem one_tmul_mem_complexifySubmodule {U : Submodule ℝ V} {v : V} :
    (1 : ℂ) ⊗ₜ[ℝ] v ∈ complexifySubmodule U ↔ v ∈ U :=
  ⟨fun h => by simpa using h.1, tmul_mem_complexifySubmodule 1⟩

/-- `U_ℂ` is mathlib's base change `U.baseChange ℂ`, the `ℂ`-span of `1 ⊗ U`. -/
theorem complexifySubmodule_eq_baseChange (U : Submodule ℝ V) :
    complexifySubmodule U = U.baseChange ℂ := by
  refine le_antisymm (fun x hx => ?_) ?_
  · rw [← one_tmul_add_I_smul_complexify x]
    exact add_mem (Submodule.tmul_mem_baseChange_of_mem 1 hx.1)
      (Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 hx.2))
  · rw [Submodule.baseChange_le_iff_le_comap]
    exact fun v hv => tmul_mem_complexifySubmodule 1 hv

theorem complexifySubmodule_mono {U U' : Submodule ℝ V} (h : U ≤ U') :
    complexifySubmodule U ≤ complexifySubmodule U' := by
  simpa only [complexifySubmodule_eq_baseChange] using Submodule.baseChange_mono ℂ h

@[simp]
theorem complexifySubmodule_bot : complexifySubmodule (⊥ : Submodule ℝ V) = ⊥ := by
  rw [complexifySubmodule_eq_baseChange, Submodule.baseChange_bot]

@[simp]
theorem complexifySubmodule_top : complexifySubmodule (⊤ : Submodule ℝ V) = ⊤ := by
  rw [complexifySubmodule_eq_baseChange, Submodule.baseChange_top]

theorem complexifySubmodule_inf (U U' : Submodule ℝ V) :
    complexifySubmodule (U ⊓ U') = complexifySubmodule U ⊓ complexifySubmodule U' := by
  ext x
  simp only [Submodule.mem_inf, mem_complexifySubmodule]
  tauto

/-- **Complexification commutes with images**: `(T U)_ℂ = T_ℂ U_ℂ`. -/
theorem complexifySubmodule_map (T : V →ₗ[ℝ] W) (U : Submodule ℝ V) :
    complexifySubmodule (U.map T) = (complexifySubmodule U).map (T.baseChange ℂ) := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] a + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] b),
      add_mem (tmul_mem_complexifySubmodule 1 ha)
        (Submodule.smul_mem _ _ (tmul_mem_complexifySubmodule 1 hb)), ?_⟩
    rw [map_add, map_smul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hax, hbx,
      one_tmul_add_I_smul_complexify]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨_, hy.1, (complexifyRe_baseChange T y).symm⟩,
      ⟨_, hy.2, (complexifyIm_baseChange T y).symm⟩⟩

/-- **Complexification commutes with preimages**: `(T⁻¹ U)_ℂ = T_ℂ⁻¹ U_ℂ`. -/
theorem complexifySubmodule_comap (T : V →ₗ[ℝ] W) (U : Submodule ℝ W) :
    complexifySubmodule (U.comap T) = (complexifySubmodule U).comap (T.baseChange ℂ) := by
  ext x
  simp only [Submodule.mem_comap, mem_complexifySubmodule, complexifyRe_baseChange,
    complexifyIm_baseChange]

/-- **Complexification commutes with kernels**: `(ker T)_ℂ = ker T_ℂ`. -/
theorem complexifySubmodule_ker (T : V →ₗ[ℝ] W) :
    complexifySubmodule (LinearMap.ker T) = LinearMap.ker (T.baseChange ℂ) := by
  ext x
  simp only [mem_complexifySubmodule, LinearMap.mem_ker]
  constructor
  · rintro ⟨h1, h2⟩
    exact eq_zero_of_complexifyRe_of_complexifyIm (by rw [complexifyRe_baseChange, h1])
      (by rw [complexifyIm_baseChange, h2])
  · intro h
    exact ⟨by rw [← complexifyRe_baseChange, h, map_zero],
      by rw [← complexifyIm_baseChange, h, map_zero]⟩

/-- **Complexification commutes with suprema.** -/
theorem complexifySubmodule_iSup {ι : Sort*} (U : ι → Submodule ℝ V) :
    complexifySubmodule (⨆ i, U i) = ⨆ i, complexifySubmodule (U i) := by
  simp only [complexifySubmodule_eq_baseChange, Submodule.baseChange_iSup]

/-- **Complexification commutes with sums of two subspaces.** -/
theorem complexifySubmodule_sup (U U' : Submodule ℝ V) :
    complexifySubmodule (U ⊔ U') = complexifySubmodule U ⊔ complexifySubmodule U' := by
  simp only [complexifySubmodule_eq_baseChange, Submodule.baseChange_sup]

/-- **Disjointness complexifies.** -/
theorem Disjoint.complexifySubmodule {U U' : Submodule ℝ V} (h : Disjoint U U') :
    Disjoint (ClassicalAnalysis.complexifySubmodule U)
      (ClassicalAnalysis.complexifySubmodule U') := by
  rw [disjoint_iff, ← complexifySubmodule_inf, disjoint_iff.1 h, complexifySubmodule_bot]

/-- **Independence complexifies**: an independent family of real subspaces has independent
complexifications. -/
theorem iSupIndep.complexifySubmodule {ι : Type*} {U : ι → Submodule ℝ V} (h : iSupIndep U) :
    iSupIndep fun i => ClassicalAnalysis.complexifySubmodule (U i) := by
  intro i
  have hle : (⨆ (j) (_ : j ≠ i), ClassicalAnalysis.complexifySubmodule (U j)) ≤
      ClassicalAnalysis.complexifySubmodule (⨆ (j) (_ : j ≠ i), U j) :=
    iSup₂_le fun j hj => complexifySubmodule_mono (le_iSup₂ (f := fun j (_ : j ≠ i) => U j) j hj)
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  have hd := Submodule.disjoint_def.1 (h i)
  have hx'' := hle hx'
  exact eq_zero_of_complexifyRe_of_complexifyIm (hd _ hx.1 hx''.1) (hd _ hx.2 hx''.2)

/-- `U_ℂ` is finite-dimensional over `ℝ` when `U` is: `x ↦ (Re x, Im x)` embeds it in
`U × U`. -/
theorem finiteDimensional_complexifySubmodule (U : Submodule ℝ V) [FiniteDimensional ℝ U] :
    FiniteDimensional ℝ ((complexifySubmodule U).restrictScalars ℝ) := by
  let f : (complexifySubmodule U).restrictScalars ℝ →ₗ[ℝ] U × U :=
    { toFun := fun x => (⟨complexifyRe (x : ℂ ⊗[ℝ] V), x.2.1⟩, ⟨complexifyIm (x : ℂ ⊗[ℝ] V), x.2.2⟩)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  refine Module.Finite.of_injective f fun x y hxy => Subtype.ext (complexify_ext ?_ ?_)
  · exact congrArg (fun p : U × U => (p.1 : V)) hxy
  · exact congrArg (fun p : U × U => (p.2 : V)) hxy

/-! ### The complexified real form -/

/-- The real form `B_ℂ(x, y) = B(Re x, Re y) + B(Im x, Im y)` on the complexification. -/
def complexifyBilinForm (B : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℝ (ℂ ⊗[ℝ] V) :=
  B.compl₁₂ complexifyRe complexifyRe + B.compl₁₂ complexifyIm complexifyIm

theorem complexifyBilinForm_apply (B : LinearMap.BilinForm ℝ V) (x y : ℂ ⊗[ℝ] V) :
    complexifyBilinForm B x y =
      B (complexifyRe x) (complexifyRe y) + B (complexifyIm x) (complexifyIm y) :=
  rfl

/-- Multiplication by `i` preserves `B_ℂ`. -/
theorem complexifyBilinForm_I_smul (B : LinearMap.BilinForm ℝ V) (x y : ℂ ⊗[ℝ] V) :
    complexifyBilinForm B (Complex.I • x) (Complex.I • y) = complexifyBilinForm B x y := by
  simp only [complexifyBilinForm_apply, complexifyRe_I_smul, complexifyIm_I_smul, map_neg,
    LinearMap.neg_apply, neg_neg]
  ring

/-! ### Dimensions of subspaces -/

/-- A subspace of a space of dimension at most one is `0` or all of it, over any field. -/
theorem submodule_eq_bot_or_eq_of_finrank_le_one {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {W V : Submodule K M} [FiniteDimensional K W] (hV : V ≤ W)
    (hW : Module.finrank K W ≤ 1) : V = ⊥ ∨ V = W := by
  have : FiniteDimensional K V := Submodule.finiteDimensional_of_le hV
  by_cases h : V = ⊥
  · exact Or.inl h
  · refine Or.inr (Submodule.eq_of_le_of_finrank_le hV ?_)
    have : Module.finrank K V ≠ 0 := fun h0 => h (Submodule.finrank_eq_zero.mp h0)
    omega

/-- The dimension of a sum `A ⊕ T B` with `T` injective. -/
theorem finrank_sup_map_of_disjoint {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {A B : Submodule K M} [FiniteDimensional K A] [FiniteDimensional K B] {T : M →ₗ[K] M}
    (hT : Function.Injective T) (h : Disjoint A (B.map T)) :
    Module.finrank K ↥(A ⊔ B.map T) = Module.finrank K A + Module.finrank K B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A (B.map T)
  rwa [disjoint_iff.mp h, finrank_bot, add_zero,
    ← (Submodule.equivMapOfInjective _ hT B).finrank_eq] at this

end ClassicalAnalysis
