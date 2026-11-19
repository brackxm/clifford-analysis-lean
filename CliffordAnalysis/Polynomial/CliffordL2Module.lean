/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordHilbertModule
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# `L²(μ; Cl_{0,n})` is a Hilbert `Cl_{0,n}`-module

[BDS82, 7.14, pp. 38–39]: for a measure space `(H, μ)`, the square integrable `Cl_{0,n}`-valued functions
form a Hilbert `Cl_{0,n}`-module under `(f, g) = ∫ f ḡ dμ`. Here:

* `CliffordSelf` — `Cl_{0,n}` with the real inner product `(a, b)₀ = 2ⁿ [a b̄]₀` of [BDS82, 1.11]
  (`cliffordSelfCore`), a finite-dimensional real Hilbert space.
* `CliffordL2` — `L²(μ; Cl_{0,n})`, mathlib's `Lp` with values in `CliffordSelf`, a real Hilbert space with
  `⟪f, g⟫ = ∫ (f, g)₀ dμ`, and a left `Cl_{0,n}`-module by pointwise left multiplication.
* `cliffordL2Inner`, `isCliffordInner_cliffordL2Inner` — **the `Cl_{0,n}`-valued product
  `(f, g) = ∫ f ḡ dμ` is left-linear with trace the real inner product**, `f ḡ` integrable by Hölder's
  inequality; `cliffordL2Inner_comm` — conjugate symmetry; `inner_smul_self_le_cliffordL2` —
  `‖a f‖² ≤ |a|₀² ‖f‖²` [BDS82, 7.1 (v)].
* `exists_eq_cliffordL2Inner`, `cliffordInnerZero_cliffordL2Inner_le` — so the Riesz representation
  theorem [BDS82, 7.6] and the Cauchy–Schwarz inequality [BDS82, 7.5] hold in `L²(μ; Cl_{0,n})`.

## Deviations from the source

The source makes `L²` a right module with the product `∫ f̄ g dμ`, right-linear in `g`; this is the mirror
image, a left module with `∫ f ḡ dμ`, the convention of `Polynomial/CliffordHilbertModule.lean`. The
completeness the source reads off `L² ≅ ∏_A L²(μ)` is mathlib's completeness of `Lp`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-! ### `Cl_{0,n}` as a real Hilbert space -/

variable (n : ℕ)

/-- `Cl_{0,n}`, to carry the inner product `(a, b)₀`. -/
def CliffordSelf : Type := EuclideanCliffordAlgebra n

instance : AddCommGroup (CliffordSelf n) :=
  inferInstanceAs (AddCommGroup (EuclideanCliffordAlgebra n))

instance : Module ℝ (CliffordSelf n) := inferInstanceAs (Module ℝ (EuclideanCliffordAlgebra n))

instance : Module (EuclideanCliffordAlgebra n) (CliffordSelf n) :=
  inferInstanceAs (Module (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n))

instance : IsScalarTower ℝ (EuclideanCliffordAlgebra n) (CliffordSelf n) :=
  inferInstanceAs (IsScalarTower ℝ (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n))

instance : FiniteDimensional ℝ (CliffordSelf n) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanCliffordAlgebra n))

variable {n} in
/-- The underlying Clifford number. -/
def CliffordSelf.toCl (a : CliffordSelf n) : EuclideanCliffordAlgebra n := a

variable {n} in
/-- A Clifford number as an element of `CliffordSelf`. -/
def CliffordSelf.ofCl (a : EuclideanCliffordAlgebra n) : CliffordSelf n := a

theorem cliffordSelf_inner_self_eq_zero {a : EuclideanCliffordAlgebra n}
    (h : cliffordInnerZero n a a = 0) : a = 0 := by
  rw [cliffordInnerZero, cliffordScalarCoord_mul_comm] at h
  exact (cliffordScalarCoord_cliffordConj_mul_self_eq_zero_iff a).mp
    ((mul_eq_zero.mp h).resolve_left (by positivity))

theorem cliffordSelf_inner_add_left (a b c : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (a + b) c = cliffordInnerZero n a c + cliffordInnerZero n b c := by
  rw [cliffordInnerZero, cliffordInnerZero, cliffordInnerZero, add_mul, map_add, mul_add]

theorem cliffordSelf_inner_smul_left (r : ℝ) (a b : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (r • a) b = r * cliffordInnerZero n a b := by
  rw [cliffordInnerZero, cliffordInnerZero, smul_mul_assoc, map_smul, smul_eq_mul]
  ring

/-- `(a, b)₀ = 2ⁿ [a b̄]₀` as an inner product [BDS82, 1.11]. -/
@[instance_reducible]
def cliffordSelfCore : InnerProductSpace.Core ℝ (CliffordSelf n) where
  inner a b := cliffordInnerZero n a.toCl b.toCl
  conj_inner_symm a b := by
    rw [conj_trivial]
    exact cliffordInnerZero_comm _ _
  re_inner_nonneg a := cliffordInnerZero_self_nonneg _
  add_left a b c := cliffordSelf_inner_add_left n a.toCl b.toCl c.toCl
  smul_left a b r := by
    rw [conj_trivial]
    exact cliffordSelf_inner_smul_left n r a.toCl b.toCl
  definite a h := cliffordSelf_inner_self_eq_zero n h

instance : NormedAddCommGroup (CliffordSelf n) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (cliffordSelfCore n)

instance : InnerProductSpace ℝ (CliffordSelf n) :=
  InnerProductSpace.ofCore (cliffordSelfCore n).toCore

instance : CompleteSpace (CliffordSelf n) := FiniteDimensional.completeSpace ℝ _

theorem inner_cliffordSelf (a b : CliffordSelf n) :
    inner ℝ a b = cliffordInnerZero n a.toCl b.toCl := rfl

/-! ### `L²(μ; Cl_{0,n})` -/

open MeasureTheory

variable {n} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Left multiplication by `a` on `CliffordSelf n`, as a continuous linear map. -/
def cliffordSelfLeftMul (a : EuclideanCliffordAlgebra n) : CliffordSelf n →L[ℝ] CliffordSelf n :=
  LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ a : CliffordSelf n →ₗ[ℝ] CliffordSelf n)

theorem cliffordSelfLeftMul_apply (a : EuclideanCliffordAlgebra n) (b : CliffordSelf n) :
    cliffordSelfLeftMul a b = CliffordSelf.ofCl (a * b.toCl) := rfl

/-- **`L²(μ; Cl_{0,n})`** [BDS82, 7.14]. -/
abbrev CliffordL2 (n : ℕ) := Lp (CliffordSelf n) 2 μ

instance : SMul (EuclideanCliffordAlgebra n) (CliffordL2 μ n) :=
  ⟨fun a f => (cliffordSelfLeftMul a).compLp f⟩

theorem coeFn_cliffordL2_smul (a : EuclideanCliffordAlgebra n) (f : CliffordL2 μ n) :
    (a • f : CliffordL2 μ n) =ᵐ[μ] fun x => CliffordSelf.ofCl (a * (f x).toCl) :=
  (cliffordSelfLeftMul a).coeFn_compLp f

instance : Module (EuclideanCliffordAlgebra n) (CliffordL2 μ n) where
  one_smul f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cliffordL2_smul μ 1 f] with x hx
    rw [hx]; exact congrArg CliffordSelf.ofCl (one_mul (f x).toCl)
  mul_smul a b f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cliffordL2_smul μ (a * b) f, coeFn_cliffordL2_smul μ a (b • f),
      coeFn_cliffordL2_smul μ b f] with x h1 h2 h3
    rw [h1, h2, h3]; exact congrArg CliffordSelf.ofCl (mul_assoc a b (f x).toCl)
  smul_zero a := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cliffordL2_smul μ a 0, Lp.coeFn_zero (CliffordSelf n) 2 μ] with x h1 h2
    rw [h1, h2]; exact congrArg CliffordSelf.ofCl (mul_zero a)
  smul_add a f g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cliffordL2_smul μ a (f + g), Lp.coeFn_add f g, coeFn_cliffordL2_smul μ a f,
      coeFn_cliffordL2_smul μ a g, Lp.coeFn_add (a • f) (a • g)] with x h1 h2 h3 h4 h5
    rw [h1, h5, h2, Pi.add_apply, Pi.add_apply, h3, h4]
    exact congrArg CliffordSelf.ofCl (mul_add a (f x).toCl (g x).toCl)
  add_smul a b f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cliffordL2_smul μ (a + b) f, coeFn_cliffordL2_smul μ a f,
      coeFn_cliffordL2_smul μ b f, Lp.coeFn_add (a • f) (b • f)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]; exact congrArg CliffordSelf.ofCl (add_mul a b (f x).toCl)
  zero_smul f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cliffordL2_smul μ 0 f, Lp.coeFn_zero (CliffordSelf n) 2 μ] with x h1 h2
    rw [h1, h2]; exact congrArg CliffordSelf.ofCl (zero_mul (f x).toCl)

instance : IsScalarTower ℝ (EuclideanCliffordAlgebra n) (CliffordL2 μ n) where
  smul_assoc r a f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cliffordL2_smul μ (r • a) f, Lp.coeFn_smul r (a • f),
      coeFn_cliffordL2_smul μ a f] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; exact congrArg CliffordSelf.ofCl (smul_mul_assoc r a (f x).toCl)

/-- The pointwise product `(a, b) ↦ a b̄`, as a continuous bilinear map. -/
def cliffordSelfConjMul : CliffordSelf n →L[ℝ] CliffordSelf n →L[ℝ] CliffordSelf n :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    ((LinearMap.mul ℝ (EuclideanCliffordAlgebra n)).compl₂ cliffordConj :
      CliffordSelf n →ₗ[ℝ] CliffordSelf n →ₗ[ℝ] CliffordSelf n))

theorem cliffordSelfConjMul_apply (a b : CliffordSelf n) :
    cliffordSelfConjMul a b = CliffordSelf.ofCl (a.toCl * cliffordConj b.toCl) := rfl

/-- `|a b̄|₀ ≤ |a|₀ |b|₀`, from the `H*`-algebra inequality [BDS82, 1.13]. -/
theorem norm_cliffordSelfConjMul_le (a b : CliffordSelf n) :
    ‖cliffordSelfConjMul a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_cliffordSelf, inner_cliffordSelf,
    inner_cliffordSelf, cliffordSelfConjMul_apply]
  have h := cliffordInnerZero_mul_self_le a.toCl (cliffordConj b.toCl)
  rwa [cliffordInnerZero_cliffordConj] at h

/-- `f ḡ` is integrable for `f`, `g ∈ L²` (Hölder). -/
theorem integrable_cliffordSelfConjMul (f g : CliffordL2 μ n) :
    Integrable (fun x => cliffordSelfConjMul (f x) (g x)) μ := by
  exact memLp_one_iff_integrable.1 <| MemLp.of_bilin (p := 2) (q := 2) (r := 1)
    (fun a b => cliffordSelfConjMul a b) 1 (Lp.memLp f) (Lp.memLp g)
    cliffordSelfConjMul.continuous₂ (Filter.Eventually.of_forall fun x => by
      rw [← NNReal.coe_le_coe]
      simpa using norm_cliffordSelfConjMul_le (f x) (g x))

/-- **The `Cl_{0,n}`-valued product** `(f, g) = ∫ f ḡ dμ` on `L²(μ; Cl_{0,n})` [BDS82, 7.14]. -/
def cliffordL2Inner (f g : CliffordL2 μ n) : EuclideanCliffordAlgebra n :=
  (∫ x, cliffordSelfConjMul (f x) (g x) ∂μ : CliffordSelf n).toCl

/-- The trace `2ⁿ [·]₀` as a continuous linear functional on `CliffordSelf n`. -/
def cliffordSelfTrace : CliffordSelf n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (cliffordTrace n : CliffordSelf n →ₗ[ℝ] ℝ)

/-- Left multiplication by `a` commutes with the integral. -/
theorem integral_cliffordSelfLeftMul (a : EuclideanCliffordAlgebra n) {h : Ω → CliffordSelf n}
    (hh : Integrable h μ) :
    (∫ x, cliffordSelfLeftMul a (h x) ∂μ) = cliffordSelfLeftMul a (∫ x, h x ∂μ) :=
  (cliffordSelfLeftMul a).integral_comp_comm hh

/-- **`L²(μ; Cl_{0,n})` is a Hilbert `Cl_{0,n}`-module** [BDS82, 7.14, pp. 38–39]: `(f, g) = ∫ f ḡ dμ` is
additive and left-linear in `f`, and its trace is the real inner product of `L²`. -/
theorem isCliffordInner_cliffordL2Inner : IsCliffordInner (cliffordL2Inner (n := n) μ) where
  add_left f f' g := by
    have hfg := integrable_cliffordSelfConjMul μ f g
    have hf'g := integrable_cliffordSelfConjMul μ f' g
    have h : (∫ x, cliffordSelfConjMul ((f + f') x) (g x) ∂μ) =
        ∫ x, (cliffordSelfConjMul (f x) (g x) + cliffordSelfConjMul (f' x) (g x)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add f f'] with x hx
      rw [hx, Pi.add_apply, map_add, add_apply]
    simp only [cliffordL2Inner]
    rw [h, integral_add hfg hf'g]
    rfl
  smul_left a f g := by
    have hfg := integrable_cliffordSelfConjMul μ f g
    have h : (∫ x, cliffordSelfConjMul ((a • f) x) (g x) ∂μ) =
        ∫ x, cliffordSelfLeftMul a (cliffordSelfConjMul (f x) (g x)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_cliffordL2_smul μ a f] with x hx
      rw [hx, cliffordSelfConjMul_apply, cliffordSelfConjMul_apply, cliffordSelfLeftMul_apply]
      exact congrArg CliffordSelf.ofCl (mul_assoc _ _ _)
    simp only [cliffordL2Inner]
    rw [h, integral_cliffordSelfLeftMul μ a hfg]
    rfl
  trace_eq_inner f g := by
    have hfg := integrable_cliffordSelfConjMul μ f g
    rw [MeasureTheory.L2.inner_def]
    have h1 : cliffordTrace n (cliffordL2Inner μ f g) =
        cliffordSelfTrace (∫ x, cliffordSelfConjMul (f x) (g x) ∂μ) := rfl
    rw [h1, ← cliffordSelfTrace.integral_comp_comm hfg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show cliffordTrace n ((f x).toCl * cliffordConj (g x).toCl) = inner ℝ (f x) (g x)
    rw [cliffordTrace_apply, inner_cliffordSelf]
    rfl

/-- **Conjugate symmetry** `(g, f) = \overline{(f, g)}` [BDS82, 7.1 (iii)]. -/
theorem cliffordL2Inner_comm (f g : CliffordL2 μ n) :
    cliffordL2Inner μ g f = cliffordConj (cliffordL2Inner μ f g) := by
  set C : CliffordSelf n →L[ℝ] CliffordSelf n :=
    LinearMap.toContinuousLinearMap (cliffordConj : CliffordSelf n →ₗ[ℝ] CliffordSelf n) with hC
  have h1 : cliffordConj (cliffordL2Inner μ f g) = C (∫ x, cliffordSelfConjMul (f x) (g x) ∂μ) := rfl
  rw [h1, ← C.integral_comp_comm (integrable_cliffordSelfConjMul μ f g)]
  simp only [cliffordL2Inner]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show (g x).toCl * cliffordConj (f x).toCl = cliffordConj ((f x).toCl * cliffordConj (g x).toCl)
  rw [cliffordConj_mul, cliffordConj_cliffordConj]

/-- **`‖a f‖² ≤ |a|₀² ‖f‖²`** [BDS82, 7.1 (v)], pointwise the `H*`-algebra inequality [BDS82, 1.13]. -/
theorem inner_smul_self_le_cliffordL2 (a : EuclideanCliffordAlgebra n) (f : CliffordL2 μ n) :
    inner ℝ (a • f) (a • f) ≤ cliffordInnerZero n a a * inner ℝ f f := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae (MeasureTheory.L2.integrable_inner (a • f) (a • f))
    ((MeasureTheory.L2.integrable_inner f f).const_mul _) ?_
  filter_upwards [coeFn_cliffordL2_smul μ a f] with x hx
  rw [hx, inner_cliffordSelf, inner_cliffordSelf]
  exact cliffordInnerZero_mul_self_le a (f x).toCl

/-- **The Riesz representation theorem in `L²(μ; Cl_{0,n})`** [BDS82, 7.6, 7.14]: a left `Cl_{0,n}`-linear
functional with continuous trace is `f ↦ ∫ f ḡ dμ` for some `g`. -/
theorem exists_eq_cliffordL2Inner
    (T : CliffordL2 μ n →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n)
    (hT : Continuous (traceFunctional ∅ T)) : ∃ g, ∀ f, T f = cliffordL2Inner μ f g :=
  exists_eq_cliffordInner (isCliffordInner_cliffordL2Inner μ) T hT

/-- **The Cauchy–Schwarz inequality in `L²(μ; Cl_{0,n})`** [BDS82, 7.5, 7.14]:
`|∫ f ḡ dμ|₀ ≤ ‖f‖ ‖g‖`. -/
theorem cliffordInnerZero_cliffordL2Inner_le (f g : CliffordL2 μ n) :
    cliffordInnerZero n (cliffordL2Inner μ f g) (cliffordL2Inner μ f g) ≤ (‖f‖ * ‖g‖) ^ 2 :=
  cliffordInnerZero_cliffordInner_le (isCliffordInner_cliffordL2Inner μ) (cliffordL2Inner_comm μ)
    (inner_smul_self_le_cliffordL2 μ) f g

end CliffordAnalysis
