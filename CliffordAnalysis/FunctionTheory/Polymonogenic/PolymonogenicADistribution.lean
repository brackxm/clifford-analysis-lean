/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicFundamentalSolution
public import CliffordAnalysis.Polynomial.CliffordFamily
public import ClassicalAnalysis.DistributionTheory.CompactConvolution
public import ClassicalAnalysis.DistributionTheory.ValueMapsDerivatives

/-!
# `A`-distributions

[DB79, §2, pp. 16–20], for `A = Cl_{0,n}` on an open `Ω ⊆ ℝ^{n+1}`: the left `A`-module
`𝓓(Ω;A) = ∏_{A ∈ PN} 𝓓(Ω;ℝ)` (`CliffordFamily n 𝓓(Ω, ℝ)`), and **left (right) `A`-distributions**,
the bounded left (right) `A`-linear functionals on it (Definition 2.1, `IsLeftADistribution`,
`IsRightADistribution`).  By Proposition 2.1 they are the `A`-valued distributions of the library,
read in coordinates: a distribution `T` with values in the coordinate space acts on `A`-valued test
functions on the left by `⟨T, ψ⟩ = ∑_A e_A T(ψ_A)` (`ckLeftForm`) and on the right by
`∑_A T(ψ_A) e_A` (`ckRightForm`), and every left (right) `A`-distribution is one of these for
exactly one `T` (`existsUnique_ckLeftForm_eq`, `existsUnique_ckRightForm_eq`).

* the support of `ψ = ∑ e_A ψ_A` is `⋃ [ψ_A]` (`tsupport_familyFun`), and the support of `T` is the
  union of the supports of its traces `τ_{e_B} T` (`dsupport_eq_iUnion_traceFunctional`);
* locally integrable `A`-valued functions as `A`-distributions,
  `⟨f, ψ⟩ = ∑_{A,B} e_A e_B ∫ ψ_A f_B` (`ckLeftForm_ofFun`), `f = g` a.e. exactly when their
  distributions agree (`ckLeftForm_ofFun_eq_iff`), and the support of the distribution is the
  complement of the largest open set where `f = 0` a.e. (`notMem_dsupport_ofFun_iff`);
* `A`-valued measures `μ = ∑ μ_B e_B`, `μ_B = μ_B⁺ − μ_B⁻`, as `A`-distributions,
  `⟨μ, ψ⟩ = ∑_{A,B} e_A e_B ∫ ψ_A dμ_B` (`ckLeftForm_ofMeasures`), with support `⋃ [μ_B]`
  (`dsupport_ckOfMeasures`);
* **the convolution** [DB79, Definition 2.2] of left `A`-distributions in `ℝ^{n+1}`, one of them
  with compact support, `S ∗ T = ∑_{B} S_B ∗ e_B T` (`ckConvLeft`), and of right ones
  `S ∗ T = ∑_C T_C ∗ S e_C` (`ckConvRight`), through the convolution of distributions of
  `ClassicalAnalysis/DistributionTheory/CompactConvolution.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Distributions ContDiff Pointwise

open ClassicalAnalysis

namespace CliffordAnalysis

open CliffordFamily

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanCliffordBasis

theorem euclideanCliffordCoordinateEquiv_apply_eq_repr (a : EuclideanCliffordAlgebra n)
    (C : Finset (Fin n)) : 𝔈 n a C = (𝔢 n).repr a C := rfl

/-! ## Left and right `A`-distributions -/

section Forms

variable {Ω : Opens (EuclideanPoint (n + 1))}

/-- **The left `A`-linear functional of a distribution `T` with values in the coordinates**:
`⟨T, ψ⟩ = ∑_A e_A T(ψ_A)` on `𝓓(Ω;A)`. -/
def ckLeftForm (T : 𝓓'(Ω, EuclideanCliffordCoordinates n)) :
    CliffordFamily n 𝓓(Ω, ℝ) →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n :=
  leftLift ((𝔈 n).symm.toLinearMap ∘ₗ (T : 𝓓(Ω, ℝ) →ₗ[ℝ] EuclideanCliffordCoordinates n))

/-- **The right `A`-linear functional** `⟨T, ψ⟩ = ∑_A T(ψ_A) e_A`. -/
def ckRightForm (T : 𝓓'(Ω, EuclideanCliffordCoordinates n)) :
    CliffordFamily n 𝓓(Ω, ℝ) →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n :=
  rightLift ((𝔈 n).symm.toLinearMap ∘ₗ (T : 𝓓(Ω, ℝ) →ₗ[ℝ] EuclideanCliffordCoordinates n))

theorem ckLeftForm_apply (T : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (ψ : CliffordFamily n 𝓓(Ω, ℝ)) :
    ckLeftForm T ψ = ∑ A, 𝔢 n A * (𝔈 n).symm (T (comp ψ A)) := rfl

theorem ckRightForm_apply (T : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (ψ : CliffordFamily n 𝓓(Ω, ℝ)) :
    ckRightForm T ψ = ∑ A, (𝔈 n).symm (T (comp ψ A)) * 𝔢 n A := rfl

/-- `⟨T, ψ⟩ = ∑_{A,B} e_A e_B T_B(ψ_A)`, `T_B` the coordinates of `T`. -/
theorem ckLeftForm_eq_sum (T : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (ψ : CliffordFamily n 𝓓(Ω, ℝ)) :
    ckLeftForm T ψ = ∑ A, ∑ B, T (comp ψ A) B • (𝔢 n A * 𝔢 n B) := by
  simp [ckLeftForm_apply, euclideanCliffordCoordinateEquiv_symm_apply_eq_sum, Finset.mul_sum,
    ]

/-- `⟨T, ψ⟩ = ∑_{A,B} T_B(ψ_A) e_B e_A` on the right. -/
theorem ckRightForm_eq_sum (T : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (ψ : CliffordFamily n 𝓓(Ω, ℝ)) :
    ckRightForm T ψ = ∑ A, ∑ B, T (comp ψ A) B • (𝔢 n B * 𝔢 n A) := by
  simp [ckRightForm_apply, euclideanCliffordCoordinateEquiv_symm_apply_eq_sum, Finset.sum_mul,
    ]

theorem ckLeftForm_scalar (T : 𝓓'(Ω, EuclideanCliffordCoordinates n)) (φ : 𝓓(Ω, ℝ)) :
    ckLeftForm T (scalar φ) = (𝔈 n).symm (T φ) := by
  rw [ckLeftForm_apply, Finset.sum_eq_single ∅]
  · simp [comp_scalar]
  · intro A _ hA; simp [comp_scalar, hA]
  · simp

theorem ckRightForm_scalar (T : 𝓓'(Ω, EuclideanCliffordCoordinates n)) (φ : 𝓓(Ω, ℝ)) :
    ckRightForm T (scalar φ) = (𝔈 n).symm (T φ) := by
  rw [ckRightForm_apply, Finset.sum_eq_single ∅]
  · simp [comp_scalar]
  · intro A _ hA; simp [comp_scalar, hA]
  · simp

/-- **[DB79, Definition 2.1], p. 18**: a left `A`-distribution in `Ω` is a bounded left `A`-linear
functional on `𝓓(Ω;A)`, bounded read as the continuity of its coordinates. -/
def IsLeftADistribution
    (T : CliffordFamily n 𝓓(Ω, ℝ) →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    Prop :=
  ∀ C, Continuous fun ψ => (𝔢 n).repr (T ψ) C

/-- **[DB79, Definition 2.1], p. 18**: a right `A`-distribution in `Ω`. -/
def IsRightADistribution
    (T : CliffordFamily n 𝓓(Ω, ℝ) →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ]
      EuclideanCliffordAlgebra n) : Prop :=
  ∀ C, Continuous fun ψ => (𝔢 n).repr (T ψ) C

theorem isLeftADistribution_ckLeftForm (T : 𝓓'(Ω, EuclideanCliffordCoordinates n)) :
    IsLeftADistribution (ckLeftForm T) := by
  intro C
  have h : (fun ψ => (𝔢 n).repr (ckLeftForm T ψ) C) = fun ψ =>
      ∑ A, ∑ B, T (comp ψ A) B * (𝔢 n).repr (𝔢 n A * 𝔢 n B) C := by
    funext ψ
    simp [ckLeftForm_eq_sum, map_sum, Finsupp.finsetSum_apply]
  rw [h]
  exact continuous_finsetSum _ fun A _ => continuous_finsetSum _ fun B _ =>
    ((continuous_apply B).comp (T.continuous.comp (continuous_comp A))).mul continuous_const

theorem isRightADistribution_ckRightForm (T : 𝓓'(Ω, EuclideanCliffordCoordinates n)) :
    IsRightADistribution (ckRightForm T) := by
  intro C
  have h : (fun ψ => (𝔢 n).repr (ckRightForm T ψ) C) = fun ψ =>
      ∑ A, ∑ B, T (comp ψ A) B * (𝔢 n).repr (𝔢 n B * 𝔢 n A) C := by
    funext ψ
    simp [ckRightForm_eq_sum, map_sum, Finsupp.finsetSum_apply]
  rw [h]
  exact continuous_finsetSum _ fun A _ => continuous_finsetSum _ fun B _ =>
    ((continuous_apply B).comp (T.continuous.comp (continuous_comp A))).mul continuous_const

/-- The coordinate distribution with the real distributions `T_B` as coordinates. -/
def distOfCoords (Tb : Finset (Fin n) → 𝓓(Ω, ℝ) →L[ℝ] ℝ) :
    𝓓'(Ω, EuclideanCliffordCoordinates n) where
  toLinearMap := (ContinuousLinearMap.pi Tb).toLinearMap
  cont := (ContinuousLinearMap.pi Tb).cont

@[simp]
theorem distOfCoords_apply (Tb : Finset (Fin n) → 𝓓(Ω, ℝ) →L[ℝ] ℝ) (φ : 𝓓(Ω, ℝ))
    (B : Finset (Fin n)) : distOfCoords Tb φ B = Tb B φ := rfl

theorem ckLeftForm_injective :
    Function.Injective (ckLeftForm : 𝓓'(Ω, EuclideanCliffordCoordinates n) → _) := by
  intro T₁ T₂ h
  ext φ : 1
  have := congrArg (fun T => T (scalar φ)) h
  simpa [ckLeftForm_scalar] using this

theorem ckRightForm_injective :
    Function.Injective (ckRightForm : 𝓓'(Ω, EuclideanCliffordCoordinates n) → _) := by
  intro T₁ T₂ h
  ext φ : 1
  have := congrArg (fun T => T (scalar φ)) h
  simpa [ckRightForm_scalar] using this

/-- **[DB79, Proposition 2.1] for `𝓓(Ω;A)`**: every left `A`-distribution in `Ω` is `⟨T, ·⟩` for
exactly one distribution `T` with values in the coordinates. -/
theorem existsUnique_ckLeftForm_eq
    (T' : CliffordFamily n 𝓓(Ω, ℝ) →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n)
    (hT' : IsLeftADistribution T') :
    ∃! T : 𝓓'(Ω, EuclideanCliffordCoordinates n), ckLeftForm T = T' := by
  obtain ⟨Tb, hTb, -⟩ := existsUnique_eq_sum_of_leftLinear T' hT'
  refine ⟨distOfCoords Tb, ?_, fun T hT => ckLeftForm_injective (hT.trans ?_)⟩
  all_goals
    ext ψ
    rw [ckLeftForm_eq_sum, hTb]
    rfl

/-- **[DB79, Proposition 2.1] for `𝓓(Ω;A)`**, on the right. -/
theorem existsUnique_ckRightForm_eq
    (T' : CliffordFamily n 𝓓(Ω, ℝ) →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ]
      EuclideanCliffordAlgebra n)
    (hT' : IsRightADistribution T') :
    ∃! T : 𝓓'(Ω, EuclideanCliffordCoordinates n), ckRightForm T = T' := by
  obtain ⟨Tb, hTb, -⟩ := existsUnique_eq_sum_of_rightLinear T' hT'
  refine ⟨distOfCoords Tb, ?_, fun T hT => ckRightForm_injective (hT.trans ?_)⟩
  all_goals
    ext ψ
    rw [ckRightForm_eq_sum, hTb]
    rfl

end Forms


/-! ## Supports -/

section Supports

variable {Ω : Opens (EuclideanPoint (n + 1))}

/-- The `A`-valued function `x ↦ ∑_A e_A ψ_A(x)` of a family of functions. -/
def familyFun (ψ : CliffordFamily n 𝓓(Ω, ℝ)) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  ∑ A, comp ψ A x • 𝔢 n A

theorem repr_familyFun (ψ : CliffordFamily n 𝓓(Ω, ℝ)) (x : EuclideanPoint (n + 1))
    (C : Finset (Fin n)) : (𝔢 n).repr (familyFun ψ x) C = comp ψ C x := by
  rw [familyFun, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single C]
  · simp
  · intro A _ hA; simp [hA]
  · simp

/-- **[DB79, §2, p. 18]**: the support of `ψ = ∑_A e_A ψ_A ∈ 𝓓(Ω;A)` is `⋃_A [ψ_A]`. -/
theorem tsupport_familyFun (ψ : CliffordFamily n 𝓓(Ω, ℝ)) :
    tsupport (familyFun ψ) = ⋃ A, tsupport ⇑(comp ψ A : 𝓓(Ω, ℝ)) := by
  have h : Function.support (familyFun ψ) = ⋃ A, Function.support ⇑(comp ψ A : 𝓓(Ω, ℝ)) := by
    ext x
    simp only [Function.mem_support, mem_iUnion, ne_eq]
    constructor
    · intro hx
      by_contra h
      push Not at h
      exact hx ((𝔢 n).repr.injective (by ext C; simp [repr_familyFun, h C]))
    · rintro ⟨A, hA⟩ h0
      exact hA (by simpa [repr_familyFun, h0] using (repr_familyFun ψ x A).symm)
  rw [tsupport, h, closure_iUnion_of_finite]
  rfl

/-- **The support of a distribution with values in the coordinates** is the union of the supports
of its coordinates. -/
theorem dsupport_eq_iUnion_coord (T : 𝓓'(Ω, EuclideanCliffordCoordinates n)) :
    Distribution.dsupport T = ⋃ B, Distribution.dsupport (fun φ : 𝓓(Ω, ℝ) => T φ B) := by
  ext x
  rw [← not_iff_not, Distribution.notMem_dsupport_iff, mem_iUnion]
  push Not
  simp only [Distribution.notMem_dsupport_iff]
  constructor
  · rintro ⟨s, hv, ho, hx⟩ B
    exact ⟨s, fun φ hφ => by show T φ B = 0; rw [hv φ hφ]; rfl, ho, hx⟩
  · intro h
    choose s hv ho hx using h
    refine ⟨⋂ B, s B, fun φ hφ => ?_, isOpen_iInter_of_finite ho, mem_iInter.2 hx⟩
    funext B
    exact hv B φ (hφ.trans (iInter_subset _ B))

/-- **[DB79, §2, p. 18]**: the support of a left `A`-distribution `T` is `⋃_B [τ_{e_B} T]`, the
supports of its real traces `τ_{e_B} T = τ(e_B T(·))` on the real test functions. -/
theorem dsupport_eq_iUnion_traceFunctional (T : 𝓓'(Ω, EuclideanCliffordCoordinates n)) :
    Distribution.dsupport T = ⋃ B, Distribution.dsupport (fun φ : 𝓓(Ω, ℝ) =>
      traceFunctional B (ckLeftForm T) (scalar φ)) := by
  rw [dsupport_eq_iUnion_coord]
  congr 1
  funext B
  have hc : (2 : ℝ) ^ n * (-1 : ℝ) ^ (B.card * (B.card + 1) / 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (by norm_num))
  have he : (fun φ : 𝓓(Ω, ℝ) => traceFunctional B (ckLeftForm T) (scalar φ)) =
      fun φ => ((2 : ℝ) ^ n * (-1 : ℝ) ^ (B.card * (B.card + 1) / 2)) * T φ B := by
    funext φ
    rw [traceFunctional_apply, ckLeftForm_scalar, cliffordTrace_euclideanCliffordMonomial_mul,
      ← euclideanCliffordCoordinateEquiv_apply_eq_repr, LinearEquiv.apply_symm_apply, mul_assoc]
  rw [he]
  ext x
  rw [← not_iff_not, Distribution.notMem_dsupport_iff, Distribution.notMem_dsupport_iff]
  constructor
  · rintro ⟨s, hv, ho, hx⟩
    exact ⟨s, fun φ hφ => by simp [hv φ hφ], ho, hx⟩
  · rintro ⟨s, hv, ho, hx⟩
    exact ⟨s, fun φ hφ => (mul_eq_zero.1 (hv φ hφ)).resolve_left hc, ho, hx⟩

end Supports

/-! ## Locally integrable functions and measures -/

section Functions

variable {Ω : Opens (EuclideanPoint (n + 1))}

/-- The distribution of an `A`-valued function on `Ω`, in coordinates. -/
def ckOfFunOn (Ω : Opens (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    𝓓'(Ω, EuclideanCliffordCoordinates n) :=
  Distribution.ofFun Ω (fun x => 𝔈 n (f x)) volume ⊤

theorem ckOfFunOn_apply_coord {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (φ : 𝓓(Ω, ℝ)) (B : Finset (Fin n)) :
    ckOfFunOn Ω f φ B = ∫ x, φ x * 𝔈 n (f x) B := by
  rw [ckOfFunOn, Distribution.ofFun_apply hf]
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) B).integral_comp_comm
    (φ.integrable_smul hf)
  simpa using this.symm

/-- **[DB79, §2, p. 18]**: a locally integrable `f = ∑ f_B e_B` as a left `A`-distribution,
`⟨f, ψ⟩ = ∫ ψ f dx = ∑_{A,B} e_A e_B ∫ ψ_A f_B dx`. -/
theorem ckLeftForm_ofFun {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (ψ : CliffordFamily n 𝓓(Ω, ℝ)) :
    ckLeftForm (ckOfFunOn Ω f) ψ =
      ∑ A, ∑ B, (∫ x, comp ψ A x * 𝔈 n (f x) B) • (𝔢 n A * 𝔢 n B) := by
  simp [ckLeftForm_eq_sum, ckOfFunOn_apply_coord hf]

/-- **[DB79, §2, p. 18]**, on the right: `⟨f, ψ⟩ = ∫ f ψ dx = ∑_{A,B} e_B e_A ∫ f_B ψ_A dx`. -/
theorem ckRightForm_ofFun {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (ψ : CliffordFamily n 𝓓(Ω, ℝ)) :
    ckRightForm (ckOfFunOn Ω f) ψ =
      ∑ A, ∑ B, (∫ x, comp ψ A x * 𝔈 n (f x) B) • (𝔢 n B * 𝔢 n A) := by
  simp [ckRightForm_eq_sum, ckOfFunOn_apply_coord hf]

/-- **[DB79, §2, p. 18]**: for `f`, `g ∈ L₁^{loc}(Ω;A)`, `f = g` a.e. in `Ω` iff `f⁽ˡ⁾ = g⁽ˡ⁾`. -/
theorem ckLeftForm_ofFun_eq_iff {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω)
    (hg : LocallyIntegrableOn (fun x => 𝔈 n (g x)) Ω) :
    ckLeftForm (ckOfFunOn Ω f) = ckLeftForm (ckOfFunOn Ω g) ↔ f =ᵐ[volume.restrict Ω] g := by
  constructor
  · intro h
    have h1 := Distribution.ofFun_injective hf hg (ckLeftForm_injective h)
    filter_upwards [h1] with x hx
    exact (𝔈 n).injective hx
  · intro h
    congr 1
    exact Distribution.ofFun_congr_ae (h.mono fun x hx => by simp only [hx])

/-- **[DB79, §2, p. 18]**, on the right: `f = g` a.e. in `Ω` iff `f⁽ʳ⁾ = g⁽ʳ⁾`. -/
theorem ckRightForm_ofFun_eq_iff {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω)
    (hg : LocallyIntegrableOn (fun x => 𝔈 n (g x)) Ω) :
    ckRightForm (ckOfFunOn Ω f) = ckRightForm (ckOfFunOn Ω g) ↔ f =ᵐ[volume.restrict Ω] g := by
  constructor
  · intro h
    have h1 := Distribution.ofFun_injective hf hg (ckRightForm_injective h)
    filter_upwards [h1] with x hx
    exact (𝔈 n).injective hx
  · intro h
    congr 1
    exact Distribution.ofFun_congr_ae (h.mono fun x hx => by simp only [hx])

/-- **[DB79, §2, p. 18]**, `[f] = [f⁽ˡ⁾] = [f⁽ʳ⁾]`: a point of `Ω` lies outside the support of the
distribution of `f` exactly when `f = 0` a.e. on an open neighbourhood. -/
theorem notMem_dsupport_ckOfFunOn_iff {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) {x : EuclideanPoint (n + 1)} (hx : x ∈ Ω) :
    x ∉ Distribution.dsupport (ckOfFunOn Ω f) ↔
      ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ∀ᵐ y ∂(volume.restrict U), f y = 0 := by
  rw [Distribution.notMem_dsupport_iff]
  constructor
  · rintro ⟨s, hv, ho, hxs⟩
    refine ⟨s ∩ Ω, ho.inter Ω.isOpen, ⟨hxs, hx⟩, inter_subset_right, ?_⟩
    have hz := (ho.inter Ω.isOpen).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.mono_set inter_subset_right) fun g hgd hgc hgs => ?_
    · filter_upwards [(ae_restrict_iff' (ho.inter Ω.isOpen).measurableSet).2 hz] with y hy
      exact (𝔈 n).injective (by simpa using hy)
    · let φ : 𝓓(Ω, ℝ) := ⟨g, hgd.of_le (by exact_mod_cast le_top), hgc,
        hgs.trans inter_subset_right⟩
      have := hv φ (hgs.trans inter_subset_left)
      rwa [ckOfFunOn, Distribution.ofFun_apply hf] at this
  · rintro ⟨U, hU, hxU, hUΩ, hfU⟩
    refine ⟨U, fun φ hφ => ?_, hU, hxU⟩
    rw [ckOfFunOn, Distribution.ofFun_apply hf]
    refine integral_eq_zero_of_ae ?_
    have h1 : ∀ᵐ y ∂volume, y ∈ U → f y = 0 := (ae_restrict_iff' hU.measurableSet).1 hfU
    filter_upwards [h1] with y hy
    by_cases hyU : y ∈ U
    · simp [hy hyU]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hyU (hφ h)]

/-- The `A`-valued measure `μ = ∑_B μ_B e_B`, `μ_B = μ_B⁺ − μ_B⁻`, as a distribution with values in
the coordinates. -/
def ckOfMeasures (Ω : Opens (EuclideanPoint (n + 1)))
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1))) :
    𝓓'(Ω, EuclideanCliffordCoordinates n) :=
  ∑ B, Distribution.mapCLM (ContinuousLinearMap.toSpanSingleton ℝ (𝔈 n (𝔢 n B)))
    (Distribution.ofFun Ω (fun _ => (1 : ℝ)) (μp B) ⊤ -
      Distribution.ofFun Ω (fun _ => (1 : ℝ)) (μm B) ⊤)

theorem ckOfMeasures_apply_coord (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsLocallyFiniteMeasure (μp B)] [∀ B, IsLocallyFiniteMeasure (μm B)]
    (φ : 𝓓(Ω, ℝ)) (B : Finset (Fin n)) :
    ckOfMeasures Ω μp μm φ B = ∫ x, φ x ∂(μp B) - ∫ x, φ x ∂(μm B) := by
  rw [ckOfMeasures, sum_apply, Finset.sum_apply, Finset.sum_eq_single B]
  · simp [Distribution.ofFun_apply (locallyIntegrableOn_const _),
      euclideanCliffordCoordinateEquiv_basis_apply]
  · intro C _ hC
    simp [euclideanCliffordCoordinateEquiv_basis_apply, hC]
  · simp

/-- **[DB79, §2, pp. 18–19]**: an `A`-valued measure `μ = ∑_B μ_B e_B` as a left `A`-distribution,
`⟨μ, ψ⟩ = ∫ ψ dμ = ∑_{A,B} e_A e_B ∫ ψ_A dμ_B`. -/
theorem ckLeftForm_ofMeasures (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsLocallyFiniteMeasure (μp B)] [∀ B, IsLocallyFiniteMeasure (μm B)]
    (ψ : CliffordFamily n 𝓓(Ω, ℝ)) :
    ckLeftForm (ckOfMeasures Ω μp μm) ψ =
      ∑ A, ∑ B, (∫ x, comp ψ A x ∂(μp B) - ∫ x, comp ψ A x ∂(μm B)) • (𝔢 n A * 𝔢 n B) := by
  simp [ckLeftForm_eq_sum, ckOfMeasures_apply_coord]

/-- **[DB79, §2, p. 19]**, on the right: `⟨μ, ψ⟩ = ∫ dμ ψ = ∑_{A,B} e_B e_A ∫ ψ_A dμ_B`. -/
theorem ckRightForm_ofMeasures (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsLocallyFiniteMeasure (μp B)] [∀ B, IsLocallyFiniteMeasure (μm B)]
    (ψ : CliffordFamily n 𝓓(Ω, ℝ)) :
    ckRightForm (ckOfMeasures Ω μp μm) ψ =
      ∑ A, ∑ B, (∫ x, comp ψ A x ∂(μp B) - ∫ x, comp ψ A x ∂(μm B)) • (𝔢 n B * 𝔢 n A) := by
  simp [ckRightForm_eq_sum, ckOfMeasures_apply_coord]

/-- **[DB79, §2, p. 19]**: `[μ] = ⋃_B [μ_B] = [μ⁽ˡ⁾] = [μ⁽ʳ⁾]`, the supports of the real measures
`μ_B = μ_B⁺ − μ_B⁻` read as distributions. -/
theorem dsupport_ckOfMeasures (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsLocallyFiniteMeasure (μp B)] [∀ B, IsLocallyFiniteMeasure (μm B)] :
    Distribution.dsupport (ckOfMeasures Ω μp μm) = ⋃ B, Distribution.dsupport
      (Distribution.ofFun Ω (fun _ => (1 : ℝ)) (μp B) ⊤ -
        Distribution.ofFun Ω (fun _ => (1 : ℝ)) (μm B) ⊤) := by
  rw [dsupport_eq_iUnion_coord]
  congr 1
  funext B
  congr 1
  funext φ
  rw [ckOfMeasures_apply_coord]
  simp [Distribution.ofFun_apply (locallyIntegrableOn_const _)]

end Functions


/-! ## Coordinates of distributions in `ℝ^{n+1}` -/

section Coordinates

/-- The coordinate `T_B` of a distribution with values in the coordinates. -/
def ckDistCoord (B : Finset (Fin n)) : CKDistribution n →L[ℝ] 𝓓'(euclideanOpens (n + 1), ℝ) :=
  Distribution.mapCLM (ContinuousLinearMap.proj B)

@[simp]
theorem ckDistCoord_apply (B : Finset (Fin n)) (T : CKDistribution n)
    (φ : 𝓓(euclideanOpens (n + 1), ℝ)) : ckDistCoord B T φ = T φ B := rfl

/-- `a ↦ a e_B` from the coordinates of a real number. -/
def ckSpan (a : EuclideanCliffordAlgebra n) : ℝ →L[ℝ] EuclideanCliffordCoordinates n :=
  ContinuousLinearMap.toSpanSingleton ℝ (𝔈 n a)

/-- **`T = ∑_B T_B e_B`**. -/
theorem eq_sum_ckDistCoord (T : CKDistribution n) :
    T = ∑ B, Distribution.mapCLM (ckSpan (𝔢 n B)) (ckDistCoord B T) := by
  ext φ C
  rw [sum_apply, Finset.sum_apply, Finset.sum_eq_single C]
  · simp [ckSpan, euclideanCliffordCoordinateEquiv_basis_apply]
  · intro B _ hB; simp [ckSpan, euclideanCliffordCoordinateEquiv_basis_apply, hB]
  · simp

/-- **The coordinates of `M T`**: `(M T)_C = ∑_B (M e_B)_C T_B`. -/
theorem ckDistCoord_mapCLM (M : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (T : CKDistribution n) (C : Finset (Fin n)) :
    ckDistCoord C (Distribution.mapCLM M T) = ∑ B, M (𝔈 n (𝔢 n B)) C • ckDistCoord B T := by
  conv_lhs => rw [eq_sum_ckDistCoord T]
  ext φ
  simp [sum_apply, ckSpan, mul_comm]

theorem ckDistCoord_mapCLM_ckSpan (a : EuclideanCliffordAlgebra n) (S : 𝓓'(euclideanOpens (n + 1), ℝ))
    (C : Finset (Fin n)) :
    ckDistCoord C (Distribution.mapCLM (ckSpan a) S) = (𝔈 n a C) • S := by
  ext φ; simp [ckSpan, mul_comm]

/-- `∑_C c_C (e_C ·) = c ·` in coordinates. -/
theorem sum_smul_cliffordCoordMulLeft (a : EuclideanCliffordAlgebra n) :
    ∑ C, 𝔈 n a C • cliffordCoordMulLeft (𝔢 n C) = cliffordCoordMulLeft a := by
  ext v : 1
  obtain ⟨b, rfl⟩ := (𝔈 n).surjective v
  have h : a = ∑ C, 𝔈 n a C • 𝔢 n C := by
    simpa [euclideanCliffordBasis_eq_monomial] using
      (sum_coord_smul_euclideanCliffordMonomial a).symm
  rw [cliffordCoordMulLeft_apply]
  conv_rhs => rw [h]
  simp [Finset.sum_mul, map_sum, cliffordCoordMulLeft_apply]

theorem sum_smul_cliffordCoordMulRight (a : EuclideanCliffordAlgebra n) :
    ∑ C, 𝔈 n a C • cliffordCoordMulRight (𝔢 n C) = cliffordCoordMulRight a := by
  ext v : 1
  obtain ⟨b, rfl⟩ := (𝔈 n).surjective v
  have h : a = ∑ C, 𝔈 n a C • 𝔢 n C := by
    simpa [euclideanCliffordBasis_eq_monomial] using
      (sum_coord_smul_euclideanCliffordMonomial a).symm
  rw [cliffordCoordMulRight_apply]
  conv_rhs => rw [h]
  simp [Finset.mul_sum, map_sum, cliffordCoordMulRight_apply]

theorem cliffordCoordMulLeft_comp (a b : EuclideanCliffordAlgebra n) :
    cliffordCoordMulLeft a ∘L cliffordCoordMulLeft b = cliffordCoordMulLeft (a * b) := by
  ext v : 1
  obtain ⟨c, rfl⟩ := (𝔈 n).surjective v
  simp [mul_assoc]

theorem cliffordCoordMulRight_comp (a b : EuclideanCliffordAlgebra n) :
    cliffordCoordMulRight a ∘L cliffordCoordMulRight b = cliffordCoordMulRight (b * a) := by
  ext v : 1
  obtain ⟨c, rfl⟩ := (𝔈 n).surjective v
  simp [mul_assoc]

theorem cliffordCoordMulLeft_comp_right (a b : EuclideanCliffordAlgebra n) :
    cliffordCoordMulLeft a ∘L cliffordCoordMulRight b =
      cliffordCoordMulRight b ∘L cliffordCoordMulLeft a := by
  ext v : 1
  obtain ⟨c, rfl⟩ := (𝔈 n).surjective v
  simp [mul_assoc]

theorem ckSpan_comp (a b : EuclideanCliffordAlgebra n) :
    cliffordCoordMulLeft a ∘L ckSpan b = ckSpan (a * b) := by
  ext; simp [ckSpan]

theorem ckSpan_comp_right (a b : EuclideanCliffordAlgebra n) :
    cliffordCoordMulRight a ∘L ckSpan b = ckSpan (b * a) := by
  ext; simp [ckSpan]

theorem isCompact_dsupport_ckDistCoord {T : CKDistribution n}
    (hT : IsCompact (Distribution.dsupport T)) (B : Finset (Fin n)) :
    IsCompact (Distribution.dsupport (ckDistCoord B T)) :=
  isCompact_dsupport_of_subset hT (dsupport_mapCLM_subset _ T)

theorem isCompact_dsupport_mapCLM {T : CKDistribution n}
    (hT : IsCompact (Distribution.dsupport T))
    (M : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) :
    IsCompact (Distribution.dsupport (Distribution.mapCLM M T)) :=
  isCompact_dsupport_of_subset hT (dsupport_mapCLM_subset _ T)

end Coordinates

/-! ## The convolution of `A`-distributions -/

section Convolution

/-- **The convolution of left `A`-distributions** [DB79, Definition 2.2 (i)],
`S ∗ T = ∑_B S_B ∗ (e_B T)`, so that `⟨S ∗ T, φ⟩ = ∑_{B,C} e_B e_C ⟨S_B ∗ T_C, φ⟩`. -/
def ckConvLeft (S T : CKDistribution n) : CKDistribution n :=
  ∑ B, distConv (ckDistCoord B S) (Distribution.mapCLM (cliffordCoordMulLeft (𝔢 n B)) T)

/-- **The convolution of right `A`-distributions** [DB79, Definition 2.2 (ii)],
`S ∗ T = ∑_C T_C ∗ (S e_C)`, so that `⟨S ∗ T, φ⟩ = ∑_{B,C} ⟨T_C ∗ S_B, φ⟩ e_B e_C`. -/
def ckConvRight (S T : CKDistribution n) : CKDistribution n :=
  ∑ C, distConv (ckDistCoord C T) (Distribution.mapCLM (cliffordCoordMulRight (𝔢 n C)) S)

variable {S T U : CKDistribution n}

theorem ckConvLeft_add_left (S₁ S₂ : CKDistribution n) (hT : IsCompact (Distribution.dsupport T)) :
    ckConvLeft (S₁ + S₂) T = ckConvLeft S₁ T + ckConvLeft S₂ T := by
  simp only [ckConvLeft, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun B _ =>
    distConv_add_left _ _ (isCompact_dsupport_mapCLM hT _)

theorem ckConvLeft_smul_left (c : ℝ) (S : CKDistribution n)
    (hT : IsCompact (Distribution.dsupport T)) :
    ckConvLeft (c • S) T = c • ckConvLeft S T := by
  simp only [ckConvLeft, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun B _ =>
    distConv_smul_left _ _ (isCompact_dsupport_mapCLM hT _)

theorem ckConvLeft_sum_left {ι : Type*} (s : Finset ι) (S' : ι → CKDistribution n)
    (hT : IsCompact (Distribution.dsupport T)) :
    ckConvLeft (∑ i ∈ s, S' i) T = ∑ i ∈ s, ckConvLeft (S' i) T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := ckConvLeft_smul_left (T := T) 0 0 hT
    simpa using h
  | insert a s ha ih => rw [Finset.sum_insert ha, ckConvLeft_add_left _ _ hT, ih,
      Finset.sum_insert ha]

theorem ckConvLeft_add_right (h₁ : IsCompact (Distribution.dsupport T))
    (h₂ : IsCompact (Distribution.dsupport U)) :
    ckConvLeft S (T + U) = ckConvLeft S T + ckConvLeft S U := by
  simp only [ckConvLeft, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun B _ =>
    distConv_add_right _ (isCompact_dsupport_mapCLM h₁ _) (isCompact_dsupport_mapCLM h₂ _)

theorem ckConvLeft_smul_right (c : ℝ) (hT : IsCompact (Distribution.dsupport T)) :
    ckConvLeft S (c • T) = c • ckConvLeft S T := by
  simp only [ckConvLeft, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun B _ =>
    distConv_smul_right _ _ (isCompact_dsupport_mapCLM hT _)

theorem ckConvLeft_sub_right (h₁ : IsCompact (Distribution.dsupport T))
    (h₂ : IsCompact (Distribution.dsupport U)) :
    ckConvLeft S (T - U) = ckConvLeft S T - ckConvLeft S U := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ U, ckConvLeft_add_right h₁ (isCompact_dsupport_of_subset h₂
      (dsupport_smul_subset _ U)), ckConvLeft_smul_right _ h₂, neg_one_smul, ← sub_eq_add_neg]

/-- **The normal form** `S ∗ T = ∑_B e_B (S_B ∗ T)` for `T` with compact support. -/
theorem ckConvLeft_eq_sum_mapCLM (hT : IsCompact (Distribution.dsupport T)) :
    ckConvLeft S T =
      ∑ B, Distribution.mapCLM (cliffordCoordMulLeft (𝔢 n B)) (distConv (ckDistCoord B S) T) := by
  simp only [ckConvLeft]
  exact Finset.sum_congr rfl fun B _ => distConv_mapCLM _ _ hT

/-- The algebra behind the normal form: `∑_C e_C (∑_B c_{BC} X_B) = ∑_B (∑_C c_{BC} e_C) X_B`. -/
theorem sum_mapCLM_sum_smul (c : Finset (Fin n) → Finset (Fin n) → ℝ)
    (X : Finset (Fin n) → CKDistribution n) :
    ∑ C, Distribution.mapCLM (cliffordCoordMulLeft (𝔢 n C)) (∑ B, c B C • X B) =
      ∑ B, Distribution.mapCLM (∑ C, c B C • cliffordCoordMulLeft (𝔢 n C)) (X B) := by
  simp_rw [map_sum, map_smul, mapCLM_sum_left, mapCLM_smul_left]
  exact Finset.sum_comm

/-- `(λ S) ∗ T = λ (S ∗ T)`. -/
theorem ckConvLeft_mapCLM_mulLeft (a : EuclideanCliffordAlgebra n)
    (hT : IsCompact (Distribution.dsupport T)) :
    ckConvLeft (Distribution.mapCLM (cliffordCoordMulLeft a) S) T =
      Distribution.mapCLM (cliffordCoordMulLeft a) (ckConvLeft S T) := by
  rw [ckConvLeft_eq_sum_mapCLM hT, ckConvLeft_eq_sum_mapCLM hT]
  simp_rw [ckDistCoord_mapCLM, distConv_finsetSum_left _ _ hT, distConv_smul_left _ _ hT]
  rw [sum_mapCLM_sum_smul (fun B C => cliffordCoordMulLeft a (𝔈 n (𝔢 n B)) C)
    (fun B => distConv (ckDistCoord B S) T), map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [mapCLM_mapCLM, cliffordCoordMulLeft_comp, cliffordCoordMulLeft_apply,
    sum_smul_cliffordCoordMulLeft]

/-- `(S λ) ∗ T = S ∗ (λ T)`. -/
theorem ckConvLeft_mapCLM_mulRight (a : EuclideanCliffordAlgebra n)
    (hT : IsCompact (Distribution.dsupport T)) :
    ckConvLeft (Distribution.mapCLM (cliffordCoordMulRight a) S) T =
      ckConvLeft S (Distribution.mapCLM (cliffordCoordMulLeft a) T) := by
  rw [ckConvLeft_eq_sum_mapCLM hT, ckConvLeft_eq_sum_mapCLM (isCompact_dsupport_mapCLM hT _)]
  simp_rw [ckDistCoord_mapCLM, distConv_finsetSum_left _ _ hT, distConv_smul_left _ _ hT]
  rw [sum_mapCLM_sum_smul (fun B C => cliffordCoordMulRight a (𝔈 n (𝔢 n B)) C)
    (fun B => distConv (ckDistCoord B S) T)]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [distConv_mapCLM _ _ hT, mapCLM_mapCLM, cliffordCoordMulLeft_comp,
    cliffordCoordMulRight_apply, sum_smul_cliffordCoordMulLeft]

end Convolution


/-! ## Either factor with compact support; derivatives -/

section Derivatives

variable {S T U : CKDistribution n}

/-- One of `S`, `T` has compact support. -/
def CKCompactFactor (S T : CKDistribution n) : Prop :=
  IsCompact (Distribution.dsupport S) ∨ IsCompact (Distribution.dsupport T)

theorem CKCompactFactor.coord (h : CKCompactFactor S T) (B : Finset (Fin n))
    (M : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) :
    IsCompact (Distribution.dsupport (ckDistCoord B S)) ∨
      IsCompact (Distribution.dsupport (Distribution.mapCLM M T)) :=
  h.imp (fun hS => isCompact_dsupport_ckDistCoord hS B) (fun hT => isCompact_dsupport_mapCLM hT M)

theorem CKCompactFactor.coord' (h : CKCompactFactor S T) (B : Finset (Fin n)) :
    IsCompact (Distribution.dsupport (ckDistCoord B S)) ∨ IsCompact (Distribution.dsupport T) :=
  h.imp (fun hS => isCompact_dsupport_ckDistCoord hS B) id

theorem CKCompactFactor.mapCLM_left (h : CKCompactFactor S T)
    (M : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) :
    CKCompactFactor (Distribution.mapCLM M S) T :=
  h.imp (fun hS => isCompact_dsupport_mapCLM hS M) id

theorem CKCompactFactor.lineDeriv_left (h : CKCompactFactor S T) (v : EuclideanPoint (n + 1)) :
    CKCompactFactor (Distribution.lineDerivCLM v S : CKDistribution n) T :=
  h.imp (fun hS => isCompact_dsupport_of_subset hS (dsupport_lineDerivCLM_subset v S)) id

/-- **The normal form** `S ∗ T = ∑_B e_B (S_B ∗ T)`. -/
theorem ckConvLeft_eq_sum_mapCLM' (h : CKCompactFactor S T) :
    ckConvLeft S T =
      ∑ B, Distribution.mapCLM (cliffordCoordMulLeft (𝔢 n B)) (distConv (ckDistCoord B S) T) := by
  simp only [ckConvLeft]
  exact Finset.sum_congr rfl fun B _ => distConv_mapCLM' _ (h.coord' B)

theorem ckConvLeft_sum_left' {ι : Type*} (s : Finset ι) (S' : ι → CKDistribution n)
    (h : (∀ i, IsCompact (Distribution.dsupport (S' i))) ∨ IsCompact (Distribution.dsupport T)) :
    ckConvLeft (∑ i ∈ s, S' i) T = ∑ i ∈ s, ckConvLeft (S' i) T := by
  simp only [ckConvLeft, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  exact distConv_finsetSum_left' _ _ (h.imp (fun hS i => isCompact_dsupport_ckDistCoord (hS i) B)
    (fun hT => isCompact_dsupport_mapCLM hT _))

/-- `(λ S) ∗ T = λ (S ∗ T)`, either factor with compact support. -/
theorem ckConvLeft_mapCLM_mulLeft' (a : EuclideanCliffordAlgebra n) (h : CKCompactFactor S T) :
    ckConvLeft (Distribution.mapCLM (cliffordCoordMulLeft a) S) T =
      Distribution.mapCLM (cliffordCoordMulLeft a) (ckConvLeft S T) := by
  rw [ckConvLeft_eq_sum_mapCLM' (h.mapCLM_left _), ckConvLeft_eq_sum_mapCLM' h]
  have hB : ∀ B, (∀ C, IsCompact (Distribution.dsupport
      (cliffordCoordMulLeft a (𝔈 n (𝔢 n C)) B • ckDistCoord C S))) ∨
        IsCompact (Distribution.dsupport T) := fun B =>
    h.imp (fun hS C => isCompact_dsupport_of_subset (isCompact_dsupport_ckDistCoord hS C)
      (dsupport_smul_subset _ _)) id
  simp_rw [ckDistCoord_mapCLM]
  rw [Finset.sum_congr rfl fun B _ => congrArg _ (distConv_finsetSum_left' _ _ (hB B))]
  simp_rw [fun B C => distConv_smul_left' (S := ckDistCoord C S)
    (cliffordCoordMulLeft a (𝔈 n (𝔢 n C)) B) (h.coord' C)]
  rw [sum_mapCLM_sum_smul (fun B C => cliffordCoordMulLeft a (𝔈 n (𝔢 n B)) C)
    (fun B => distConv (ckDistCoord B S) T), map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [mapCLM_mapCLM, cliffordCoordMulLeft_comp, cliffordCoordMulLeft_apply,
    sum_smul_cliffordCoordMulLeft]

theorem ckDistCoord_lineDerivCLM (B : Finset (Fin n)) (v : EuclideanPoint (n + 1))
    (S : CKDistribution n) :
    ckDistCoord B (Distribution.lineDerivCLM v S : CKDistribution n) =
      (Distribution.lineDerivCLM v (ckDistCoord B S) : 𝓓'(euclideanOpens (n + 1), ℝ)) :=
  mapCLM_lineDerivCLM _ v S

/-- **`∂(S ∗ T) = ∂S ∗ T`**. -/
theorem lineDerivCLM_ckConvLeft (v : EuclideanPoint (n + 1)) (h : CKCompactFactor S T) :
    (Distribution.lineDerivCLM v (ckConvLeft S T) : CKDistribution n) =
      ckConvLeft (Distribution.lineDerivCLM v S : CKDistribution n) T := by
  rw [ckConvLeft_eq_sum_mapCLM' h, ckConvLeft_eq_sum_mapCLM' (h.lineDeriv_left v), map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← mapCLM_lineDerivCLM, lineDerivCLM_distConv' _ (h.coord' B), ckDistCoord_lineDerivCLM]

/-- **`S ∗ ∂T = ∂S ∗ T`** for `T` with compact support. -/
theorem ckConvLeft_lineDerivCLM (v : EuclideanPoint (n + 1))
    (hT : IsCompact (Distribution.dsupport T)) :
    ckConvLeft S (Distribution.lineDerivCLM v T : CKDistribution n) =
      ckConvLeft (Distribution.lineDerivCLM v S : CKDistribution n) T := by
  have hdT := isCompact_dsupport_of_subset hT (dsupport_lineDerivCLM_subset v T)
  rw [ckConvLeft_eq_sum_mapCLM' (Or.inr hdT), ckConvLeft_eq_sum_mapCLM' (Or.inr hT)]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [distConv_lineDerivCLM _ v hT, ckDistCoord_lineDerivCLM]

/-- The coefficients `1, e₁, …, eₙ` of `D = ∂₀ + ∑ eᵢ∂ᵢ`. -/
def ckDiracCoeff (n : ℕ) (i : Fin (n + 1)) : EuclideanCliffordAlgebra n :=
  (Fin.cons 1 (fun j => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) :
    Fin (n + 1) → EuclideanCliffordAlgebra n) i

theorem fin_cons_id_generator (i : Fin (n + 1)) :
    (Fin.cons (ContinuousLinearMap.id ℝ _) (cliffordGeneratorCoordinateMap n) :
      Fin (n + 1) → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) i =
      cliffordCoordMulLeft (ckDiracCoeff n i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · ext v : 1
    obtain ⟨c, rfl⟩ := (𝔈 n).surjective v
    simp [ckDiracCoeff]
  · rfl

theorem fin_cons_id_rightGenerator (i : Fin (n + 1)) :
    (Fin.cons (ContinuousLinearMap.id ℝ _) (cliffordGeneratorRightCoordinateMap n) :
      Fin (n + 1) → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) i =
      cliffordCoordMulRight (ckDiracCoeff n i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · ext v : 1
    obtain ⟨c, rfl⟩ := (𝔈 n).surjective v
    simp [ckDiracCoeff]
  · rfl

theorem ckDistributionalDirac_eq_sum (S : CKDistribution n) :
    ckDistributionalDirac n S = ∑ i, Distribution.mapCLM (cliffordCoordMulLeft (ckDiracCoeff n i))
      (Distribution.lineDerivCLM (standardBasisVector i) S : CKDistribution n) := by
  rw [ckDistributionalDirac, ckDistributionalDiracWith, distributionalDiracWith_eq_sum]
  simp_rw [fin_cons_id_generator]

theorem ckDistributionalRightDirac_eq_sum (S : CKDistribution n) :
    ckDistributionalRightDirac n S =
      ∑ i, Distribution.mapCLM (cliffordCoordMulRight (ckDiracCoeff n i))
        (Distribution.lineDerivCLM (standardBasisVector i) S : CKDistribution n) := by
  rw [ckDistributionalRightDirac, ckDistributionalDiracWith, distributionalDiracWith_eq_sum]
  simp_rw [fin_cons_id_rightGenerator]

theorem dsupport_ckDistributionalDirac_subset (T : CKDistribution n) :
    Distribution.dsupport (ckDistributionalDirac n T) ⊆ Distribution.dsupport T := by
  rw [ckDistributionalDirac_eq_sum]
  intro x hx
  by_contra h
  obtain ⟨s, hv, ho, hxs⟩ := (Distribution.notMem_dsupport_iff x).1 h
  refine (Distribution.notMem_dsupport_iff x).2 ⟨s, fun φ hφ => ?_, ho, hxs⟩ hx
  simp only [sum_apply, Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hv _ ((tsupport_lineDerivCLM_subset φ _).trans hφ), neg_zero, map_zero]

theorem dsupport_ckDistributionalRightDirac_subset (T : CKDistribution n) :
    Distribution.dsupport (ckDistributionalRightDirac n T) ⊆ Distribution.dsupport T := by
  rw [ckDistributionalRightDirac_eq_sum]
  intro x hx
  by_contra h
  obtain ⟨s, hv, ho, hxs⟩ := (Distribution.notMem_dsupport_iff x).1 h
  refine (Distribution.notMem_dsupport_iff x).2 ⟨s, fun φ hφ => ?_, ho, hxs⟩ hx
  simp only [sum_apply, Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hv _ ((tsupport_lineDerivCLM_subset φ _).trans hφ), neg_zero, map_zero]

theorem dsupport_ckDistributionalDirac_iterate_subset (j : ℕ) (T : CKDistribution n) :
    Distribution.dsupport ((ckDistributionalDirac n)^[j] T) ⊆ Distribution.dsupport T := by
  induction j with
  | zero => exact subset_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (dsupport_ckDistributionalDirac_subset _).trans ih

theorem dsupport_ckDistributionalRightDirac_iterate_subset (j : ℕ) (T : CKDistribution n) :
    Distribution.dsupport ((ckDistributionalRightDirac n)^[j] T) ⊆ Distribution.dsupport T := by
  induction j with
  | zero => exact subset_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (dsupport_ckDistributionalRightDirac_subset _).trans ih

theorem CKCompactFactor.dirac_left (h : CKCompactFactor S T) :
    CKCompactFactor (ckDistributionalDirac n S) T :=
  h.imp (fun hS => isCompact_dsupport_of_subset hS (dsupport_ckDistributionalDirac_subset S)) id

/-- **`D(S ∗ T) = (DS) ∗ T`** [DB79, §3, Remark 2, p. 22]. -/
theorem ckDistributionalDirac_ckConvLeft (h : CKCompactFactor S T) :
    ckDistributionalDirac n (ckConvLeft S T) = ckConvLeft (ckDistributionalDirac n S) T := by
  rw [ckDistributionalDirac_eq_sum, ckDistributionalDirac_eq_sum,
    ckConvLeft_sum_left' _ _ (h.imp (fun hS i => isCompact_dsupport_mapCLM
      (isCompact_dsupport_of_subset hS (dsupport_lineDerivCLM_subset _ S)) _) id)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lineDerivCLM_ckConvLeft _ h, ckConvLeft_mapCLM_mulLeft' _ (h.lineDeriv_left _)]

/-- **`Dʲ(S ∗ T) = (DʲS) ∗ T`** [DB79, §3, Remark 2, p. 22]. -/
theorem ckDistributionalDirac_iterate_ckConvLeft (j : ℕ) (h : CKCompactFactor S T) :
    (ckDistributionalDirac n)^[j] (ckConvLeft S T) =
      ckConvLeft ((ckDistributionalDirac n)^[j] S) T := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ckDistributionalDirac_ckConvLeft h, ih h.dirac_left]

end Derivatives


/-! ## The right convolution, the identity, the support -/

section RightAndDelta

variable {S T U : CKDistribution n}

/-- `∑_C P_C (∑_B c_{BC} X_B) = ∑_B (∑_C c_{BC} P_C) X_B`. -/
theorem sum_mapCLM_sum_smul' (P : Finset (Fin n) →
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (c : Finset (Fin n) → Finset (Fin n) → ℝ) (X : Finset (Fin n) → CKDistribution n) :
    ∑ C, Distribution.mapCLM (P C) (∑ B, c B C • X B) =
      ∑ B, Distribution.mapCLM (∑ C, c B C • P C) (X B) := by
  simp_rw [map_sum, map_smul, mapCLM_sum_left, mapCLM_smul_left]
  exact Finset.sum_comm

/-- **The normal form of the right convolution** `S ∗ T = ∑_C (T_C ∗ S) e_C`. -/
theorem ckConvRight_eq_sum_mapCLM (h : CKCompactFactor T S) :
    ckConvRight S T =
      ∑ C, Distribution.mapCLM (cliffordCoordMulRight (𝔢 n C)) (distConv (ckDistCoord C T) S) := by
  simp only [ckConvRight]
  exact Finset.sum_congr rfl fun C _ => distConv_mapCLM' _ (h.coord' C)

theorem CKCompactFactor.rightDirac_left (h : CKCompactFactor S T) :
    CKCompactFactor (ckDistributionalRightDirac n S) T :=
  h.imp (fun hS => isCompact_dsupport_of_subset hS (dsupport_ckDistributionalRightDirac_subset S))
    id

theorem ckConvRight_sum_right {ι : Type*} (s : Finset ι) (T' : ι → CKDistribution n)
    (h : (∀ i, IsCompact (Distribution.dsupport (T' i))) ∨ IsCompact (Distribution.dsupport S)) :
    ckConvRight S (∑ i ∈ s, T' i) = ∑ i ∈ s, ckConvRight S (T' i) := by
  simp only [ckConvRight, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  exact distConv_finsetSum_left' _ _ (h.imp (fun hT i => isCompact_dsupport_ckDistCoord (hT i) C)
    (fun hS => isCompact_dsupport_mapCLM hS _))

/-- `S ∗ (T λ) = (S ∗ T) λ` for right `A`-distributions. -/
theorem ckConvRight_mapCLM_mulRight (a : EuclideanCliffordAlgebra n) (h : CKCompactFactor T S) :
    ckConvRight S (Distribution.mapCLM (cliffordCoordMulRight a) T) =
      Distribution.mapCLM (cliffordCoordMulRight a) (ckConvRight S T) := by
  rw [ckConvRight_eq_sum_mapCLM (h.mapCLM_left _), ckConvRight_eq_sum_mapCLM h]
  have hB : ∀ C, (∀ B, IsCompact (Distribution.dsupport
      (cliffordCoordMulRight a (𝔈 n (𝔢 n B)) C • ckDistCoord B T))) ∨
        IsCompact (Distribution.dsupport S) := fun C =>
    h.imp (fun hT B => isCompact_dsupport_of_subset (isCompact_dsupport_ckDistCoord hT B)
      (dsupport_smul_subset _ _)) id
  simp_rw [ckDistCoord_mapCLM]
  rw [Finset.sum_congr rfl fun C _ => congrArg _ (distConv_finsetSum_left' _ _ (hB C))]
  simp_rw [fun C B => distConv_smul_left' (S := ckDistCoord B T)
    (cliffordCoordMulRight a (𝔈 n (𝔢 n B)) C) (h.coord' B)]
  rw [sum_mapCLM_sum_smul' (fun C => cliffordCoordMulRight (𝔢 n C))
    (fun B C => cliffordCoordMulRight a (𝔈 n (𝔢 n B)) C)
    (fun B => distConv (ckDistCoord B T) S), map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [mapCLM_mapCLM, cliffordCoordMulRight_comp, cliffordCoordMulRight_apply,
    sum_smul_cliffordCoordMulRight]

theorem CKCompactFactor.lineDeriv_left' (h : CKCompactFactor T S) (v : EuclideanPoint (n + 1)) :
    CKCompactFactor (Distribution.lineDerivCLM v T : CKDistribution n) S :=
  h.lineDeriv_left v

/-- `S ∗ ∂T = ∂(S ∗ T)` for right `A`-distributions. -/
theorem ckConvRight_lineDerivCLM (v : EuclideanPoint (n + 1)) (h : CKCompactFactor T S) :
    ckConvRight S (Distribution.lineDerivCLM v T : CKDistribution n) =
      (Distribution.lineDerivCLM v (ckConvRight S T) : CKDistribution n) := by
  rw [ckConvRight_eq_sum_mapCLM (h.lineDeriv_left v), ckConvRight_eq_sum_mapCLM h, map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← mapCLM_lineDerivCLM, lineDerivCLM_distConv' _ (h.coord' C), ckDistCoord_lineDerivCLM]

/-- **`(S ∗ T)D = S ∗ (TD)`** for right `A`-distributions [DB79, §3, Remark 2, p. 22]. -/
theorem ckDistributionalRightDirac_ckConvRight (h : CKCompactFactor T S) :
    ckDistributionalRightDirac n (ckConvRight S T) =
      ckConvRight S (ckDistributionalRightDirac n T) := by
  rw [ckDistributionalRightDirac_eq_sum, ckDistributionalRightDirac_eq_sum,
    ckConvRight_sum_right _ _ (h.imp (fun hT i => isCompact_dsupport_mapCLM
      (isCompact_dsupport_of_subset hT (dsupport_lineDerivCLM_subset _ T)) _) id)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ckConvRight_mapCLM_mulRight _ (h.lineDeriv_left _), ckConvRight_lineDerivCLM _ h]

/-- **`(S ∗ T)Dʲ = S ∗ (TDʲ)`** [DB79, §3, Remark 2, p. 22]. -/
theorem ckDistributionalRightDirac_iterate_ckConvRight (j : ℕ) (h : CKCompactFactor T S) :
    (ckDistributionalRightDirac n)^[j] (ckConvRight S T) =
      ckConvRight S ((ckDistributionalRightDirac n)^[j] T) := by
  induction j generalizing T with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ckDistributionalRightDirac_ckConvRight h, ih h.rightDirac_left]

theorem ckConvLeft_sum_right {ι : Type*} (s : Finset ι) (T' : ι → CKDistribution n)
    (h : IsCompact (Distribution.dsupport S) ∨ ∀ i, IsCompact (Distribution.dsupport (T' i))) :
    ckConvLeft S (∑ i ∈ s, T' i) = ∑ i ∈ s, ckConvLeft S (T' i) := by
  simp only [ckConvLeft, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  exact distConv_finsetSum_right' _ _ (h.imp (fun hS => isCompact_dsupport_ckDistCoord hS B)
    (fun hT i => isCompact_dsupport_mapCLM (hT i) _))

/-- **`S ∗ (DT) = (SD) ∗ T`** for `T` with compact support. -/
theorem ckConvLeft_ckDistributionalDirac (hT : IsCompact (Distribution.dsupport T)) :
    ckConvLeft S (ckDistributionalDirac n T) = ckConvLeft (ckDistributionalRightDirac n S) T := by
  have hdT : ∀ i, IsCompact (Distribution.dsupport
      (Distribution.lineDerivCLM (standardBasisVector i) T : CKDistribution n)) := fun i =>
    isCompact_dsupport_of_subset hT (dsupport_lineDerivCLM_subset _ T)
  rw [ckDistributionalDirac_eq_sum, ckDistributionalRightDirac_eq_sum,
    ckConvLeft_sum_right _ _ (Or.inr fun i => isCompact_dsupport_mapCLM (hdT i) _),
    ckConvLeft_sum_left _ _ hT]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ckConvLeft_mapCLM_mulRight _ (hdT i), ckConvLeft_lineDerivCLM _ hT,
    mapCLM_lineDerivCLM]

/-- **`S ∗ (DʲT) = (SDʲ) ∗ T`** for `T` with compact support. -/
theorem ckConvLeft_ckDistributionalDirac_iterate (j : ℕ) (hT : IsCompact (Distribution.dsupport T)) :
    ckConvLeft S ((ckDistributionalDirac n)^[j] T) =
      ckConvLeft ((ckDistributionalRightDirac n)^[j] S) T := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ckConvLeft_ckDistributionalDirac
      (isCompact_dsupport_of_subset hT (dsupport_ckDistributionalDirac_iterate_subset j T)), ih,
      Function.iterate_succ_apply]

end RightAndDelta


/-! ## The identity, non-commutativity, supports, associativity, limits -/

section Algebra

variable {S T U : CKDistribution n}

/-- The `A`-valued Dirac measure `a δ`. -/
def ckDeltaC (a : EuclideanCliffordAlgebra n) : CKDistribution n :=
  Distribution.mapCLM (ckSpan a) (Distribution.delta 0)

theorem ckDeltaC_apply (a : EuclideanCliffordAlgebra n) (φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckDeltaC a φ = φ 0 • 𝔈 n a := by
  simp [ckDeltaC, ckSpan]

theorem ckDelta_eq_ckDeltaC : ckDelta n = ckDeltaC 1 := by
  ext φ : 1
  rw [ckDelta_apply, ckDeltaC_apply]

theorem isCompact_dsupport_ckDeltaC (a : EuclideanCliffordAlgebra n) :
    IsCompact (Distribution.dsupport (ckDeltaC a)) :=
  isCompact_singleton.of_isClosed_subset Distribution.isClosed_dsupport
    ((dsupport_mapCLM_subset _ _).trans dsupport_delta_zero.subset)

theorem ckDistCoord_ckDeltaC (a : EuclideanCliffordAlgebra n) (B : Finset (Fin n)) :
    ckDistCoord B (ckDeltaC a) = 𝔈 n a B • Distribution.delta 0 :=
  ckDistCoord_mapCLM_ckSpan a _ B

theorem mapCLM_cliffordCoordMulLeft_one (T : CKDistribution n) :
    Distribution.mapCLM (cliffordCoordMulLeft 1) T = T := by
  ext φ : 1
  obtain ⟨c, hc⟩ := (𝔈 n).surjective (T φ)
  rw [Distribution.mapCLM_apply, ← hc, cliffordCoordMulLeft_apply, one_mul]

theorem mapCLM_cliffordCoordMulRight_one (T : CKDistribution n) :
    Distribution.mapCLM (cliffordCoordMulRight 1) T = T := by
  ext φ : 1
  obtain ⟨c, hc⟩ := (𝔈 n).surjective (T φ)
  rw [Distribution.mapCLM_apply, ← hc, cliffordCoordMulRight_apply, mul_one]

/-- **`(a δ) ∗ T = a T`**. -/
theorem ckConvLeft_ckDeltaC_left (a : EuclideanCliffordAlgebra n) (T : CKDistribution n) :
    ckConvLeft (ckDeltaC a) T = Distribution.mapCLM (cliffordCoordMulLeft a) T := by
  simp only [ckConvLeft, ckDistCoord_ckDeltaC]
  simp_rw [distConv_smul_left' _ (Or.inl isCompact_dsupport_delta), distConv_delta_left]
  rw [← sum_smul_cliffordCoordMulLeft a, mapCLM_sum_left]
  simp_rw [mapCLM_smul_left]

/-- **`S ∗ (b δ) = S b`**. -/
theorem ckConvLeft_ckDeltaC_right (S : CKDistribution n) (b : EuclideanCliffordAlgebra n) :
    ckConvLeft S (ckDeltaC b) = Distribution.mapCLM (cliffordCoordMulRight b) S := by
  simp only [ckConvLeft, ckDeltaC, mapCLM_mapCLM, ckSpan_comp]
  simp only [ckSpan, distConv_delta_right]
  conv_rhs => rw [eq_sum_ckDistCoord S]
  rw [map_sum]
  simp only [mapCLM_mapCLM, ckSpan_comp_right]
  rfl

/-- **`(b δ) ∗ T = b T`** for right `A`-distributions. -/
theorem ckConvRight_ckDeltaC_left (b : EuclideanCliffordAlgebra n) (T : CKDistribution n) :
    ckConvRight (ckDeltaC b) T = Distribution.mapCLM (cliffordCoordMulLeft b) T := by
  simp only [ckConvRight, ckDeltaC, mapCLM_mapCLM, ckSpan_comp_right]
  simp only [ckSpan, distConv_delta_right]
  conv_rhs => rw [eq_sum_ckDistCoord T]
  rw [map_sum]
  simp only [mapCLM_mapCLM, ckSpan_comp]
  rfl

/-- **`S ∗ (a δ) = S a`** for right `A`-distributions. -/
theorem ckConvRight_ckDeltaC_right (S : CKDistribution n) (a : EuclideanCliffordAlgebra n) :
    ckConvRight S (ckDeltaC a) = Distribution.mapCLM (cliffordCoordMulRight a) S := by
  simp only [ckConvRight, ckDistCoord_ckDeltaC]
  simp_rw [distConv_smul_left' _ (Or.inl isCompact_dsupport_delta), distConv_delta_left]
  rw [← sum_smul_cliffordCoordMulRight a, mapCLM_sum_left]
  simp_rw [mapCLM_smul_left]

theorem ckDeltaC_injective : Function.Injective (ckDeltaC (n := n)) := by
  intro a b h
  have := congrArg (fun T => T (originBumpTest (n + 1))) h
  simp only [ckDeltaC_apply, originBumpTest_zero, one_smul] at this
  exact (𝔈 n).injective this

/-- **The convolution is not commutative** [DB79, §2, Remark 1, p. 20], for `n ≥ 2`:
`(e₁ δ) ∗ (e₂ δ) = e₁e₂ δ ≠ e₂e₁ δ = (e₂ δ) ∗ (e₁ δ)`. -/
theorem exists_ckConvLeft_ne (hn : 2 ≤ n) :
    ∃ S T : CKDistribution n, IsCompact (Distribution.dsupport S) ∧
      IsCompact (Distribution.dsupport T) ∧ ckConvLeft S T ≠ ckConvLeft T S := by
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  set a := euclideanCliffordGenerator i
  set b := euclideanCliffordGenerator j
  refine ⟨ckDeltaC a, ckDeltaC b, isCompact_dsupport_ckDeltaC a, isCompact_dsupport_ckDeltaC b,
    fun h => ?_⟩
  rw [ckConvLeft_ckDeltaC_left, ckConvLeft_ckDeltaC_left, ckDeltaC, ckDeltaC, mapCLM_mapCLM,
    mapCLM_mapCLM, ckSpan_comp, ckSpan_comp] at h
  have hab : a * b = b * a := ckDeltaC_injective h
  have hanti : a * b = -(b * a) := ι_standardBasisVector_mul_comm hij
  have h1 : a * b = -(a * b) := by
    conv_rhs => rw [hab]
    exact hanti
  have h2 : (2 : ℝ) • (a * b) = 0 := by
    rw [two_smul]
    nth_rw 2 [h1]
    exact add_neg_cancel _
  have h0 : a * b = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hb : b = 0 := by
    have h3 : a * (a * b) = -b := by
      rw [← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul]
    rw [h0, mul_zero] at h3
    exact neg_eq_zero.1 h3.symm
  have h4 := euclideanCliffordGenerator_sq j
  rw [show euclideanCliffordGenerator j = b from rfl, hb, mul_zero] at h4
  exact euclideanClifford_one_ne_zero (neg_eq_zero.1 h4.symm)

/-- **`δ ∗ T = T ∗ δ = T`** [DB79, §2, Remark 3, p. 20], for left and for right
`A`-distributions. -/
theorem ckConv_delta (T : CKDistribution n) :
    ckConvLeft (ckDelta n) T = T ∧ ckConvLeft T (ckDelta n) = T ∧
      ckConvRight T (ckDelta n) = T ∧ ckConvRight (ckDelta n) T = T := by
  rw [ckDelta_eq_ckDeltaC, ckConvLeft_ckDeltaC_left, ckConvLeft_ckDeltaC_right,
    ckConvRight_ckDeltaC_right, ckConvRight_ckDeltaC_left, mapCLM_cliffordCoordMulLeft_one,
    mapCLM_cliffordCoordMulRight_one]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem dsupport_finsetSum_subset {ι : Type*} (s : Finset ι) (X : ι → CKDistribution n) :
    Distribution.dsupport ⇑(∑ i ∈ s, X i) ⊆ ⋃ i ∈ s, Distribution.dsupport (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    exact absurd hx ((Distribution.notMem_dsupport_iff x).2
      ⟨univ, fun φ _ => by simp, isOpen_univ, trivial⟩)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact (dsupport_add_subset _ _).trans (union_subset_union_right _ ih)

/-- **`[S ∗ T] ⊆ [S] + [T]`** for `T` with compact support. -/
theorem dsupport_ckConvLeft_subset (hT : IsCompact (Distribution.dsupport T)) :
    Distribution.dsupport (ckConvLeft S T) ⊆ Distribution.dsupport S + Distribution.dsupport T := by
  rw [ckConvLeft_eq_sum_mapCLM' (Or.inr hT)]
  refine (dsupport_finsetSum_subset _ _).trans (iUnion₂_subset fun B _ => ?_)
  refine (dsupport_mapCLM_subset _ _).trans ((dsupport_distConv_subset _ hT).trans ?_)
  exact Set.add_subset_add_right (dsupport_mapCLM_subset _ S)

theorem isCompact_dsupport_ckConvLeft (hS : IsCompact (Distribution.dsupport S))
    (hT : IsCompact (Distribution.dsupport T)) :
    IsCompact (Distribution.dsupport (ckConvLeft S T)) :=
  (hS.add hT).of_isClosed_subset Distribution.isClosed_dsupport (dsupport_ckConvLeft_subset hT)

end Algebra


/-! ## Associativity and limits -/

section Assoc

variable {S T U : CKDistribution n}

/-- **The coordinates of `S ∗ T`**: `(S ∗ T)_D = ∑_{B,C} (e_B e_C)_D S_B ∗ T_C`. -/
theorem ckDistCoord_ckConvLeft (h : CKCompactFactor S T) (D : Finset (Fin n)) :
    ckDistCoord D (ckConvLeft S T) =
      ∑ B, ∑ C, 𝔈 n (𝔢 n B * 𝔢 n C) D • distConv (ckDistCoord B S) (ckDistCoord C T) := by
  rw [ckConvLeft_eq_sum_mapCLM' h, map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [ckDistCoord_mapCLM]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [cliffordCoordMulLeft_apply]
  congr 1
  exact (distConv_mapCLM' (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Finset (Fin n) => ℝ) C) (h.coord' B)).symm

theorem sum_mapCLM_sum_sum_smul (P : Finset (Fin n) →
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (c : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ)
    (X : Finset (Fin n) → Finset (Fin n) → CKDistribution n) :
    ∑ D, Distribution.mapCLM (P D) (∑ B, ∑ C, c B C D • X B C) =
      ∑ B, ∑ C, Distribution.mapCLM (∑ D, c B C D • P D) (X B C) := by
  simp_rw [map_sum, map_smul, mapCLM_sum_left, mapCLM_smul_left]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun B _ => Finset.sum_comm

/-- **Associativity** `(S ∗ T) ∗ U = S ∗ (T ∗ U)` [DB79, §2, Remark 2, p. 20], when two of the
three have compact support. -/
theorem ckConvLeft_assoc
    (h : (IsCompact (Distribution.dsupport T) ∧ IsCompact (Distribution.dsupport U)) ∨
      (IsCompact (Distribution.dsupport S) ∧ IsCompact (Distribution.dsupport T)) ∨
      (IsCompact (Distribution.dsupport S) ∧ IsCompact (Distribution.dsupport U))) :
    ckConvLeft (ckConvLeft S T) U = ckConvLeft S (ckConvLeft T U) := by
  have hST : CKCompactFactor S T := by
    rcases h with ⟨hT, -⟩ | ⟨hS, -⟩ | ⟨hS, -⟩
    exacts [Or.inr hT, Or.inl hS, Or.inl hS]
  have hTU : CKCompactFactor T U := by
    rcases h with ⟨hT, -⟩ | ⟨-, hT⟩ | ⟨-, hU⟩
    exacts [Or.inl hT, Or.inl hT, Or.inr hU]
  have hSTU : CKCompactFactor (ckConvLeft S T) U := by
    rcases h with ⟨-, hU⟩ | ⟨hS, hT⟩ | ⟨-, hU⟩
    exacts [Or.inr hU, Or.inl (isCompact_dsupport_ckConvLeft hS hT), Or.inr hU]
  have hSTU' : CKCompactFactor S (ckConvLeft T U) := by
    rcases h with ⟨hT, hU⟩ | ⟨hS, -⟩ | ⟨hS, -⟩
    exacts [Or.inr (isCompact_dsupport_ckConvLeft hT hU), Or.inl hS, Or.inl hS]
  have hX : ∀ B C, IsCompact (Distribution.dsupport
      (distConv (ckDistCoord B S) (ckDistCoord C T))) ∨ IsCompact (Distribution.dsupport U) := by
    intro B C
    rcases h with ⟨-, hU⟩ | ⟨hS, hT⟩ | ⟨-, hU⟩
    exacts [Or.inr hU, Or.inl (isCompact_dsupport_distConv _ (isCompact_dsupport_ckDistCoord hS B)
      (isCompact_dsupport_ckDistCoord hT C)), Or.inr hU]
  have hZ : ∀ B C, IsCompact (Distribution.dsupport (ckDistCoord B S)) ∨
      IsCompact (Distribution.dsupport (distConv (ckDistCoord C T) U)) := by
    intro B C
    rcases h with ⟨hT, hU⟩ | ⟨hS, -⟩ | ⟨hS, -⟩
    exacts [Or.inr (isCompact_dsupport_distConv _ (isCompact_dsupport_ckDistCoord hT C) hU),
      Or.inl (isCompact_dsupport_ckDistCoord hS B), Or.inl (isCompact_dsupport_ckDistCoord hS B)]
  have hsc : ∀ B C, distConv (distConv (ckDistCoord B S) (ckDistCoord C T)) U =
      distConv (ckDistCoord B S) (distConv (ckDistCoord C T) U) := by
    intro B C
    rcases h with ⟨hT, hU⟩ | ⟨hS, hT⟩ | ⟨hS, hU⟩
    · exact distConv_assoc _ _ (isCompact_dsupport_ckDistCoord hT C) hU
    · exact distConv_assoc_of_isCompact_left _ _ (isCompact_dsupport_ckDistCoord hS B)
        (isCompact_dsupport_ckDistCoord hT C)
    · exact distConv_assoc_of_isCompact_left_right _ (isCompact_dsupport_ckDistCoord hS B) hU
  -- the left side
  rw [ckConvLeft_eq_sum_mapCLM' hSTU]
  simp_rw [ckDistCoord_ckConvLeft hST]
  have hL : ∀ D, distConv (∑ B, ∑ C, 𝔈 n (𝔢 n B * 𝔢 n C) D •
      distConv (ckDistCoord B S) (ckDistCoord C T)) U =
      ∑ B, ∑ C, 𝔈 n (𝔢 n B * 𝔢 n C) D •
        distConv (distConv (ckDistCoord B S) (ckDistCoord C T)) U := by
    intro D
    rw [distConv_finsetSum_left' _ _ ?_]
    · refine Finset.sum_congr rfl fun B _ => ?_
      rw [distConv_finsetSum_left' _ _ ?_]
      · exact Finset.sum_congr rfl fun C _ => distConv_smul_left' _ (hX B C)
      · rcases h with ⟨-, hU⟩ | ⟨hS, hT⟩ | ⟨-, hU⟩
        · exact Or.inr hU
        · exact Or.inl fun C => isCompact_dsupport_of_subset (isCompact_dsupport_distConv _
            (isCompact_dsupport_ckDistCoord hS B) (isCompact_dsupport_ckDistCoord hT C))
            (dsupport_smul_subset _ _)
        · exact Or.inr hU
    · rcases h with ⟨-, hU⟩ | ⟨hS, hT⟩ | ⟨-, hU⟩
      · exact Or.inr hU
      · exact Or.inl fun B => isCompact_dsupport_finsetSum _ _ fun C =>
          isCompact_dsupport_of_subset (isCompact_dsupport_distConv _
            (isCompact_dsupport_ckDistCoord hS B) (isCompact_dsupport_ckDistCoord hT C))
            (dsupport_smul_subset _ _)
      · exact Or.inr hU
  simp_rw [hL]
  rw [sum_mapCLM_sum_sum_smul (fun D => cliffordCoordMulLeft (𝔢 n D))
    (fun B C D => 𝔈 n (𝔢 n B * 𝔢 n C) D)
    (fun B C => distConv (distConv (ckDistCoord B S) (ckDistCoord C T)) U)]
  -- the right side
  rw [ckConvLeft_eq_sum_mapCLM' hSTU', ckConvLeft_eq_sum_mapCLM' hTU]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [distConv_finsetSum_right' _ _ ?_, map_sum]
  · refine Finset.sum_congr rfl fun C _ => ?_
    rw [distConv_mapCLM' _ (hZ B C), mapCLM_mapCLM, cliffordCoordMulLeft_comp,
      sum_smul_cliffordCoordMulLeft, hsc]
  · rcases h with ⟨hT, hU⟩ | ⟨hS, -⟩ | ⟨hS, -⟩
    · exact Or.inr fun C => isCompact_dsupport_mapCLM
        (isCompact_dsupport_distConv _ (isCompact_dsupport_ckDistCoord hT C) hU) _
    · exact Or.inl (isCompact_dsupport_ckDistCoord hS B)
    · exact Or.inl (isCompact_dsupport_ckDistCoord hS B)

/-- **Sequential continuity**: `S ∗ U_j → S ∗ U` on test functions when `U_j → U` on test
functions with all supports in a fixed compact set. -/
theorem tendsto_ckConvLeft {U' : ℕ → CKDistribution n} {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hU' : ∀ j, Distribution.dsupport (U' j) ⊆ K)
    (hU : Distribution.dsupport U ⊆ K) (hlim : ∀ φ, Tendsto (fun j => U' j φ) atTop (𝓝 (U φ)))
    (φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
    Tendsto (fun j => ckConvLeft S (U' j) φ) atTop (𝓝 (ckConvLeft S U φ)) := by
  have hc : ∀ j, IsCompact (Distribution.dsupport (U' j)) := fun j =>
    hK.of_isClosed_subset Distribution.isClosed_dsupport (hU' j)
  have hc' : IsCompact (Distribution.dsupport U) :=
    hK.of_isClosed_subset Distribution.isClosed_dsupport hU
  simp_rw [ckConvLeft_eq_sum_mapCLM' (Or.inr (hc _)), ckConvLeft_eq_sum_mapCLM' (Or.inr hc'),
    sum_apply, Distribution.mapCLM_apply]
  refine tendsto_finsetSum _ fun B _ => ?_
  exact ((cliffordCoordMulLeft (𝔢 n B)).continuous.tendsto _).comp
    (tendsto_distConv _ hK hU' hU hlim φ)

end Assoc


/-! ## Regular solutions at infinity [DB79, §3] -/

section Regular

variable {S T U : CKDistribution n}

/-- `E_k` as a left (and right) `A`-distribution; the library's `k` is the paper's `k − 1`. -/
abbrev ckFundDist (n k : ℕ) : CKDistribution n := ckOfFun (ckPolyFundamentalSolution n k)

/-- **[DB79, Definition 3.2 (ii)], p. 24**: a left `A`-distribution `T` in `ℝ^{m+1}` with `DᵏT`
of compact support is regular at infinity with respect to `E_k` iff `E_k ∗ DᵏT = T`. -/
def IsCKRegularAtInfinityDist (k : ℕ) (T : CKDistribution n) : Prop :=
  IsCompact (Distribution.dsupport ((ckDistributionalDirac n)^[k + 1] T)) ∧
    ckConvLeft (ckFundDist n k) ((ckDistributionalDirac n)^[k + 1] T) = T

/-- **[DB79, Definition 3.2 (ii)], p. 24**, on the right: `T Dᵏ ∗ E_k = T`. -/
def IsCKRegularAtInfinityDistRight (k : ℕ) (T : CKDistribution n) : Prop :=
  IsCompact (Distribution.dsupport ((ckDistributionalRightDirac n)^[k + 1] T)) ∧
    ckConvRight ((ckDistributionalRightDirac n)^[k + 1] T) (ckFundDist n k) = T

/-- **[DB79, Definition 3.2 (iii)], p. 24**: `T` is a solution of `Dᵏ` in the open set `Ω` iff
`DᵏT = 0` in `Ω`. -/
def IsCKSolutionOn (k : ℕ) (T : CKDistribution n) (Ω : Set (EuclideanPoint (n + 1))) : Prop :=
  Distribution.IsVanishingOn ((ckDistributionalDirac n)^[k + 1] T) Ω

/-- **[DB79, Definition 3.2 (iii)], p. 24**, on the right: `TDᵏ = 0` in `Ω`. -/
def IsCKSolutionOnRight (k : ℕ) (T : CKDistribution n) (Ω : Set (EuclideanPoint (n + 1))) :
    Prop :=
  Distribution.IsVanishingOn ((ckDistributionalRightDirac n)^[k + 1] T) Ω

theorem dsupport_sub_subset (a b : CKDistribution n) :
    Distribution.dsupport (a - b) ⊆ Distribution.dsupport a ∪ Distribution.dsupport b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ b]
  exact (dsupport_add_subset _ _).trans (union_subset_union_right _ (dsupport_smul_subset _ _))

theorem dsupport_subset_of_isVanishingOn {X : CKDistribution n} {K : Set (EuclideanPoint (n + 1))}
    (hK : IsClosed K) (h : Distribution.IsVanishingOn X Kᶜ) : Distribution.dsupport X ⊆ K :=
  fun x hx => (Distribution.mem_dsupport_iff x).1 hx K h hK

theorem isVanishingOn_compl_dsupport_ck (X : CKDistribution n) :
    Distribution.IsVanishingOn X (Distribution.dsupport X)ᶜ := fun φ hφ =>
  isVanishingOn_compl_dsupport (X : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ]
    EuclideanCliffordCoordinates n) φ hφ

/-- **[DB79, Proposition 3.3 (i)], p. 24**: a left `A`-distribution `T` with compact support is a
solution of `Dᵏ` in `∁[T]` which is regular at infinity with respect to `E_k`. -/
theorem isCKSolutionOn_and_isCKRegularAtInfinityDist_of_isCompact (k : ℕ)
    (hT : IsCompact (Distribution.dsupport T)) :
    IsCKSolutionOn k T (Distribution.dsupport T)ᶜ ∧ IsCKRegularAtInfinityDist k T := by
  refine ⟨(isVanishingOn_compl_dsupport_ck _).mono (compl_subset_compl.2
    (dsupport_ckDistributionalDirac_iterate_subset _ T)),
    isCompact_dsupport_of_subset hT (dsupport_ckDistributionalDirac_iterate_subset _ T), ?_⟩
  rw [ckConvLeft_ckDistributionalDirac_iterate _ hT,
    ckDistributionalRightDirac_iterate_ckPolyFundamentalSolution, (ckConv_delta T).1]

/-- **[DB79, Proposition 3.3 (ii)], p. 24**: `E_k` is regular at infinity with respect to `E_k`. -/
theorem isCKRegularAtInfinityDist_ckFundDist (k : ℕ) :
    IsCKRegularAtInfinityDist k (ckFundDist n k) := by
  refine ⟨?_, ?_⟩
  · rw [ckDistributionalDirac_iterate_ckPolyFundamentalSolution, ckDelta_eq_ckDeltaC]
    exact isCompact_dsupport_ckDeltaC 1
  · rw [ckDistributionalDirac_iterate_ckPolyFundamentalSolution]
    exact (ckConv_delta _).2.1

/-- If `T₁` is regular at infinity and `T₂` coincides with it off a compact set `K`, then `T₂` is
regular at infinity: `T₁ − T₂` has compact support. -/
theorem IsCKRegularAtInfinityDist.of_isVanishingOn_sub {k : ℕ} {T₁ T₂ : CKDistribution n}
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (heq : Distribution.IsVanishingOn (T₁ - T₂) Kᶜ)
    (hreg : IsCKRegularAtInfinityDist k T₁) : IsCKRegularAtInfinityDist k T₂ := by
  have hd : IsCompact (Distribution.dsupport (T₁ - T₂)) :=
    hK.of_isClosed_subset Distribution.isClosed_dsupport
      (dsupport_subset_of_isVanishingOn hK.isClosed heq)
  obtain ⟨-, hreg'⟩ := isCKSolutionOn_and_isCKRegularAtInfinityDist_of_isCompact k hd
  have hT₂ : T₂ = T₁ - (T₁ - T₂) := by abel
  have hD : (ckDistributionalDirac n)^[k + 1] T₂ = (ckDistributionalDirac n)^[k + 1] T₁ -
      (ckDistributionalDirac n)^[k + 1] (T₁ - T₂) := by
    conv_lhs => rw [hT₂]
    exact iterate_map_sub _ _ _ _
  have hc₁ := hreg.1
  have hc₂ := isCompact_dsupport_of_subset hd
    (dsupport_ckDistributionalDirac_iterate_subset (k + 1) (T₁ - T₂))
  refine ⟨?_, ?_⟩
  · rw [hD]
    exact (hc₁.union hc₂).of_isClosed_subset Distribution.isClosed_dsupport
      (dsupport_sub_subset _ _)
  · rw [hD, ckConvLeft_sub_right hc₁ hc₂, hreg.2, hreg'.2]
    abel

/-- **[DB79, Proposition 3.3 (iii)], p. 24**: if `T₁`, `T₂` are solutions of `Dᵏ` in the complement
of a compact `K` and coincide there, and `T₁` is regular at infinity, so is `T₂`. -/
theorem IsCKRegularAtInfinityDist.of_eqOn_compl {k : ℕ} {T₁ T₂ : CKDistribution n}
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (_h₁ : IsCKSolutionOn k T₁ Kᶜ)
    (_h₂ : IsCKSolutionOn k T₂ Kᶜ) (heq : Distribution.IsVanishingOn (T₁ - T₂) Kᶜ)
    (hreg : IsCKRegularAtInfinityDist k T₁) : IsCKRegularAtInfinityDist k T₂ :=
  hreg.of_isVanishingOn_sub hK heq

/-- **[DB79, Proposition 3.3 (iv)], pp. 24–25**: if `T₁` is a solution of `Dᵏ` off a compact set `K`
which is regular at infinity, and `T₂` has compact support, then `T₁ ∗ T₂` is a solution of `Dᵏ`
(off the compact set `K + [T₂]`) which is regular at infinity. -/
theorem IsCKRegularAtInfinityDist.convLeft {k : ℕ} {T₁ T₂ : CKDistribution n}
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (h₁ : IsCKSolutionOn k T₁ Kᶜ)
    (hreg : IsCKRegularAtInfinityDist k T₁) (hT₂ : IsCompact (Distribution.dsupport T₂)) :
    IsCKSolutionOn k (ckConvLeft T₁ T₂) (K + Distribution.dsupport T₂)ᶜ ∧
      IsCKRegularAtInfinityDist k (ckConvLeft T₁ T₂) := by
  have hDK := dsupport_subset_of_isVanishingOn hK.isClosed h₁
  have hD : (ckDistributionalDirac n)^[k + 1] (ckConvLeft T₁ T₂) =
      ckConvLeft ((ckDistributionalDirac n)^[k + 1] T₁) T₂ :=
    ckDistributionalDirac_iterate_ckConvLeft _ (Or.inr hT₂)
  have hsub : Distribution.dsupport ((ckDistributionalDirac n)^[k + 1] (ckConvLeft T₁ T₂)) ⊆
      K + Distribution.dsupport T₂ := by
    rw [hD]
    exact (dsupport_ckConvLeft_subset hT₂).trans (Set.add_subset_add_right hDK)
  refine ⟨(isVanishingOn_compl_dsupport_ck _).mono (compl_subset_compl.2 hsub),
    (hK.add hT₂).of_isClosed_subset Distribution.isClosed_dsupport hsub, ?_⟩
  rw [hD, ← ckConvLeft_assoc (Or.inl ⟨hreg.1, hT₂⟩), hreg.2]

/-- **[DB79, Proposition 3.3], p. 25**, "in particular": `S = E_k ∗ T`, `T` with compact support,
is a solution of `Dᵏ` (off `[T]`) which is regular at infinity. -/
theorem isCKRegularAtInfinityDist_ckConvLeft_ckFundDist (k : ℕ)
    (hT : IsCompact (Distribution.dsupport T)) :
    IsCKSolutionOn k (ckConvLeft (ckFundDist n k) T) (Distribution.dsupport T)ᶜ ∧
      IsCKRegularAtInfinityDist k (ckConvLeft (ckFundDist n k) T) := by
  have hD : (ckDistributionalDirac n)^[k + 1] (ckConvLeft (ckFundDist n k) T) = T := by
    rw [ckDistributionalDirac_iterate_ckConvLeft _ (Or.inr hT),
      ckDistributionalDirac_iterate_ckPolyFundamentalSolution, (ckConv_delta T).1]
  refine ⟨?_, by rw [hD]; exact hT, by rw [hD]⟩
  rw [IsCKSolutionOn, hD]
  exact isVanishingOn_compl_dsupport_ck T

/-- **[DB79, Proposition 3.4], p. 25**: a limit, in `𝓓'(ℝ^{m+1};A)`, of solutions of `Dᵏ` outside a
compact set `K`, all regular at infinity, is a solution of `Dᵏ` in `∁K` regular at infinity. -/
theorem isCKRegularAtInfinityDist_of_tendsto {k : ℕ} {T' : ℕ → CKDistribution n}
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hsol : ∀ j, IsCKSolutionOn k (T' j) Kᶜ)
    (hreg : ∀ j, IsCKRegularAtInfinityDist k (T' j)) (hlim : Tendsto T' atTop (𝓝 T)) :
    IsCKSolutionOn k T Kᶜ ∧ IsCKRegularAtInfinityDist k T := by
  have hpt : ∀ φ, Tendsto (fun j => T' j φ) atTop (𝓝 (T φ)) := fun φ =>
    ((continuous_eval_const φ).tendsto T).comp hlim
  have hDcont : Continuous ((ckDistributionalDirac n)^[k + 1]) :=
    (ckDistributionalDirac n).continuous.iterate _
  have hDpt : ∀ φ, Tendsto (fun j => (ckDistributionalDirac n)^[k + 1] (T' j) φ) atTop
      (𝓝 ((ckDistributionalDirac n)^[k + 1] T φ)) := fun φ =>
    ((continuous_eval_const φ).tendsto _).comp ((hDcont.tendsto T).comp hlim)
  have hsolT : IsCKSolutionOn k T Kᶜ := fun φ hφ =>
    tendsto_nhds_unique (hDpt φ) (by simp_rw [hsol _ φ hφ]; exact tendsto_const_nhds)
  refine ⟨hsolT, hK.of_isClosed_subset Distribution.isClosed_dsupport
    (dsupport_subset_of_isVanishingOn hK.isClosed hsolT), ?_⟩
  ext φ : 1
  refine tendsto_nhds_unique (tendsto_ckConvLeft hK
    (fun j => dsupport_subset_of_isVanishingOn hK.isClosed (hsol j))
    (dsupport_subset_of_isVanishingOn hK.isClosed hsolT) hDpt φ) ?_
  simp_rw [fun j => (hreg j).2]
  exact hpt φ

end Regular


/-! ## Functions [DB79, §2, Remark 4] -/

section Remarks

variable {S T : CKDistribution n}

theorem ckDistCoord_ckOfFun {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrable (fun x => 𝔈 n (f x))) (A : Finset (Fin n)) :
    ckDistCoord A (ckOfFun f) =
      Distribution.ofFun (euclideanOpens (n + 1)) (fun x => 𝔈 n (f x) A) volume ⊤ :=
  mapCLM_ofFun_euclidean _ hf

/-- **[DB79, §2, Remark 4], p. 20**: for `f` locally integrable and `g` integrable with compact
support, `f ∗ g(x) = ∑_{A,B} e_A e_B ∫ f_A(x − y) g_B(y) dy` is locally integrable and
`(f ∗ g)⁽ˡ⁾ = f⁽ˡ⁾ ∗ g⁽ˡ⁾`. -/
theorem ckConvLeft_ckOfFun {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrable (fun x => 𝔈 n (f x))) (hg : Integrable (fun x => 𝔈 n (g x)))
    (hgc : HasCompactSupport g) :
    LocallyIntegrable (fun x => 𝔈 n (∑ A, ∑ B,
        (∫ y, 𝔈 n (f (x - y)) A * 𝔈 n (g y) B) • (𝔢 n A * 𝔢 n B))) ∧
      ckConvLeft (ckOfFun f) (ckOfFun g) = ckOfFun (fun x => ∑ A, ∑ B,
        (∫ y, 𝔈 n (f (x - y)) A * 𝔈 n (g y) B) • (𝔢 n A * 𝔢 n B)) := by
  have hgc' : ∀ C, HasCompactSupport (fun x => 𝔈 n (g x) C) := fun C =>
    hgc.comp_left (g := fun a => 𝔈 n a C) (by simp)
  have hfA : ∀ A, LocallyIntegrable (fun x => 𝔈 n (f x) A) := fun A =>
    locallyIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Finset (Fin n) => ℝ) A) hf
  have hgC : ∀ C, Integrable (fun x => 𝔈 n (g x) C) := fun C =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) C).integrable_comp hg
  have hconv := fun A C => distConv_ofFun (E := EuclideanPoint (n + 1)) (F := ℝ) volume (hfA A)
    (hgC C) (hgc' C)
  have hT : IsCompact (Distribution.dsupport (ckOfFun g)) :=
    (hgc.comp_left (g := 𝔈 n) (map_zero _)).isCompact.of_isClosed_subset
      Distribution.isClosed_dsupport (dsupport_ofFun_subset volume _)
  have hTC : ∀ C, IsCompact (Distribution.dsupport (Distribution.ofFun (euclideanOpens (n + 1))
      (fun x => 𝔈 n (g x) C) volume ⊤)) := fun C => by
    rw [← ckDistCoord_ckOfFun hg.locallyIntegrable C]
    exact isCompact_dsupport_ckDistCoord hT C
  have hloc : ∀ A C, LocallyIntegrable (fun x => (∫ y, 𝔈 n (f (x - y)) A * 𝔈 n (g y) C) •
      𝔈 n (𝔢 n A * 𝔢 n C)) := fun A C => by
    simpa [smul_eq_mul] using locallyIntegrable_clm_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (𝔈 n (𝔢 n A * 𝔢 n C))) (hconv A C).1
  have hfun : (fun x => 𝔈 n (∑ A, ∑ B,
      (∫ y, 𝔈 n (f (x - y)) A * 𝔈 n (g y) B) • (𝔢 n A * 𝔢 n B))) =
      fun x => ∑ A, ∑ C, (∫ y, 𝔈 n (f (x - y)) A * 𝔈 n (g y) C) • 𝔈 n (𝔢 n A * 𝔢 n C) := by
    funext x; simp [map_sum, map_smul]
  refine ⟨by rw [hfun]; exact locallyIntegrable_finsetSum _ fun A _ =>
    locallyIntegrable_finsetSum _ fun C _ => hloc A C, ?_⟩
  conv_rhs => rw [ckOfFun, hfun]
  rw [ofFun_finsetSum _ _ fun A => locallyIntegrable_finsetSum _ fun C _ => hloc A C]
  simp_rw [ofFun_finsetSum _ _ (hloc _)]
  rw [ckConvLeft_eq_sum_mapCLM' (Or.inr hT)]
  refine Finset.sum_congr rfl fun A _ => ?_
  conv_lhs => rw [eq_sum_ckDistCoord (ckOfFun g)]
  rw [distConv_finsetSum_right' _ _ (Or.inr fun C => isCompact_dsupport_of_subset
    (isCompact_dsupport_ckDistCoord hT C) (dsupport_mapCLM_subset _ _)), map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [distConv_mapCLM' _ (Or.inr (isCompact_dsupport_ckDistCoord hT C)), mapCLM_mapCLM,
    ckSpan_comp, ckDistCoord_ckOfFun hf, ckDistCoord_ckOfFun hg.locallyIntegrable,
    (hconv A C).2, mapCLM_ofFun_euclidean _ (hconv A C).1]
  congr 1

end Remarks


/-! ## The defining formula on `𝓓(ℝ^{m+1};A)` and the derivatives `∂^α` -/

section Formula

variable {S T : CKDistribution n}

/-- The family `C ↦ ∑_{A,B} (e_A e_B)_C Φ_B(φ_A)`. -/
def convFamily (Φ : Finset (Fin n) → 𝓓(euclideanOpens (n + 1), ℝ) →L[ℝ]
    𝓓(euclideanOpens (n + 1), ℝ)) (φ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) :
    CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ) :=
  mk fun C => ∑ A, ∑ B, 𝔈 n (𝔢 n A * 𝔢 n B) C • Φ B (comp φ A)

/-- The translate `φ(· + y)` of an `A`-valued test function. -/
def familyTranslate (y : EuclideanPoint (n + 1))
    (φ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) :
    CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ) :=
  mk fun A => testTranslate y (comp φ A)

theorem ckLeftForm_eq_of_apply_eq
    (Φ : Finset (Fin n) → 𝓓(euclideanOpens (n + 1), ℝ) →L[ℝ] 𝓓(euclideanOpens (n + 1), ℝ))
    {X : CKDistribution n} (hX : ∀ ψ, X ψ = ∑ D, cliffordCoordMulLeft (𝔢 n D) (T (Φ D ψ)))
    (φ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckLeftForm X φ = ckLeftForm T (convFamily Φ φ) := by
  have hinv : ∀ D v, (𝔈 n).symm (cliffordCoordMulLeft (𝔢 n D) v) = 𝔢 n D * (𝔈 n).symm v := by
    intro D v
    obtain ⟨a, rfl⟩ := (𝔈 n).surjective v
    rw [cliffordCoordMulLeft_apply]; simp
  have hsum : ∀ a : EuclideanCliffordAlgebra n, ∑ C, 𝔈 n a C • 𝔢 n C = a := fun a =>
    (𝔢 n).sum_repr a
  have hR : ∀ C, (𝔈 n).symm (T (comp (convFamily Φ φ) C)) =
      ∑ A, ∑ B, 𝔈 n (𝔢 n A * 𝔢 n B) C • (𝔈 n).symm (T (Φ B (comp φ A))) := fun C => by
    simp [convFamily, map_sum, map_smul]
  have hL : ∀ A, (𝔈 n).symm (X (comp φ A)) =
      ∑ D, 𝔢 n D * (𝔈 n).symm (T (Φ D (comp φ A))) := fun A => by
    rw [hX, map_sum]; simp_rw [hinv]
  rw [ckLeftForm_apply, ckLeftForm_apply]
  simp_rw [hR, hL, Finset.mul_sum, mul_smul_comm]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← mul_assoc]
  simp_rw [← smul_mul_assoc]
  rw [← Finset.sum_mul, hsum]

/-- **[DB79, Definition 2.2 (i)], p. 19**, `S` with compact support:
`⟨S ∗ T, φ⟩ = ⟨T_y, ⟨S_x, φ(x + y)⟩⟩`, the inner function the family of test functions
`convFamily` (`convFamily_translate`). -/
theorem ckLeftForm_ckConvLeft_of_isCompact_left (hS : IsCompact (Distribution.dsupport S))
    (φ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckLeftForm (ckConvLeft S T) φ =
      ckLeftForm T (convFamily (fun B => convTest _ (isCompact_dsupport_ckDistCoord hS B)) φ) := by
  refine ckLeftForm_eq_of_apply_eq _ (fun ψ => ?_) φ
  rw [ckConvLeft_eq_sum_mapCLM' (Or.inl hS), sum_apply]
  simp_rw [Distribution.mapCLM_apply, distConv_apply_of_isCompact_left _
    (isCompact_dsupport_ckDistCoord hS _)]

/-- The family of [DB79, Definition 2.2 (i)] is `y ↦ ⟨S_x, φ(x + y)⟩`. -/
theorem familyFun_convFamily (hS : IsCompact (Distribution.dsupport S))
    (φ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) (y : EuclideanPoint (n + 1)) :
    familyFun (convFamily (fun B => convTest _ (isCompact_dsupport_ckDistCoord hS B)) φ) y =
      ckLeftForm S (familyTranslate y φ) := by
  have hsum : ∀ a : EuclideanCliffordAlgebra n, ∑ C, 𝔈 n a C • 𝔢 n C = a := fun a =>
    (𝔢 n).sum_repr a
  rw [ckLeftForm_eq_sum]
  simp only [familyFun, convFamily, familyTranslate, comp_mk, testFunction_finsetSum_apply]
  simp_rw [show ∀ (c : ℝ) (ψ : 𝓓(euclideanOpens (n + 1), ℝ)), (c • ψ) y = c * ψ y from
    fun _ _ => rfl, convTest_apply, ckDistCoord_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp_rw [mul_comm (𝔈 n _ _), ← smul_smul, ← Finset.smul_sum, hsum]

end Formula


section Formula2

variable {S T : CKDistribution n}

/-- **[DB79, Definition 2.2 (i)], p. 19**, `T` with compact support:
`⟨S ∗ T, φ⟩ = ⟨T_y, χ(y)⟨S_x, φ(x + y)⟩⟩`, `χ` a cut-off equal to `1` near `[T]`
(`familyFun_cutoffConvFamily`). -/
theorem ckLeftForm_ckConvLeft_of_isCompact_right (hT : IsCompact (Distribution.dsupport T))
    (φ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckLeftForm (ckConvLeft S T) φ =
      ckLeftForm T (convFamily (fun B => cutoffConvTest (ckDistCoord B S) (compactCutoff hT)) φ) := by
  obtain ⟨V, hV, hTV, hχ⟩ := compactCutoff_spec hT
  refine ckLeftForm_eq_of_apply_eq _ (fun ψ => ?_) φ
  rw [ckConvLeft_eq_sum_mapCLM' (Or.inr hT), sum_apply]
  simp_rw [Distribution.mapCLM_apply, distConv_apply_of_cutoff _ hT hV hTV hχ]

/-- The family of [DB79, Definition 2.2 (i)] for `T` with compact support is
`y ↦ χ(y)⟨S_x, φ(x + y)⟩`. -/
theorem familyFun_cutoffConvFamily (χ : 𝓓(euclideanOpens (n + 1), ℝ))
    (φ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) (y : EuclideanPoint (n + 1)) :
    familyFun (convFamily (fun B => cutoffConvTest (ckDistCoord B S) χ) φ) y =
      χ y • ckLeftForm S (familyTranslate y φ) := by
  have hsum : ∀ a : EuclideanCliffordAlgebra n, ∑ C, 𝔈 n a C • 𝔢 n C = a := fun a =>
    (𝔢 n).sum_repr a
  rw [ckLeftForm_eq_sum, Finset.smul_sum]
  simp only [familyFun, convFamily, familyTranslate, comp_mk, testFunction_finsetSum_apply]
  simp_rw [show ∀ (c : ℝ) (ψ : 𝓓(euclideanOpens (n + 1), ℝ)), (c • ψ) y = c * ψ y from
    fun _ _ => rfl, cutoffConvTest_apply, ckDistCoord_apply, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp_rw [smul_smul, mul_comm (𝔈 n _ _), ← smul_smul, ← Finset.smul_sum, hsum]

/-- **`⟨∂^α T, ψ⟩ = (−1)^{|α|} ⟨T, ∂^α ψ⟩`** on `𝓓(ℝ^{m+1};A)`, the derivatives taken along a list
of directions. -/
theorem ckLeftForm_distIterDeriv (l : List (EuclideanPoint (n + 1))) (T : CKDistribution n)
    (ψ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckLeftForm (distIterDeriv l T) ψ =
      (-1 : ℝ) ^ l.length • ckLeftForm T (mk fun A => testIterDeriv l (comp ψ A)) := by
  simp [ckLeftForm_apply, distIterDeriv_apply, Finset.smul_sum, map_smul]

/-- On the right: `⟨∂^α T, ψ⟩ = (−1)^{|α|} ⟨T, ∂^α ψ⟩`. -/
theorem ckRightForm_distIterDeriv (l : List (EuclideanPoint (n + 1))) (T : CKDistribution n)
    (ψ : CliffordFamily n 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckRightForm (distIterDeriv l T) ψ =
      (-1 : ℝ) ^ l.length • ckRightForm T (mk fun A => testIterDeriv l (comp ψ A)) := by
  simp [ckRightForm_apply, distIterDeriv_apply, Finset.smul_sum, map_smul]

end Formula2

end CliffordAnalysis
