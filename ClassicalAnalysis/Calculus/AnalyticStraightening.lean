/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Analytic charts and the straightening of an analytic hypersurface

The inverse function theorem in the analytic category, in the form used to straighten an analytic
hypersurface `{φ = 0}`.

* `exists_analytic_openPartialHomeomorph` — **the analytic inverse function theorem**: a map
  analytic at `a` with invertible derivative there is, near `a`, an open partial homeomorphism
  inside any given open neighbourhood of `a`, analytic on its source, whose inverse is analytic on
  its target. From mathlib's `HasStrictFDerivAt.toOpenPartialHomeomorph` and
  `OpenPartialHomeomorph.analyticAt_symm`, the source restricted to the open set where the map
  is analytic with invertible derivative.
* `exists_contDiff_openPartialHomeomorph` — the same for a map `C^∞` on an open set, the inverse
  `C^∞` on the target (`OpenPartialHomeomorph.contDiffAt_symm`).
* `straighteningMap` — for `ℓ ≠ 0` a linear form on a space `E` of dimension `n + 1`, the linear
  map `L : E → ℝⁿ`, projection along a vector `w` with `ℓ w = 1` onto `ker ℓ ≅ ℝⁿ`, so that
  `(L, ℓ) : E → ℝⁿ × ℝ` is invertible (`straighteningEquiv`).
* `exists_straightening` — **straightening**: for `φ` analytic at `p` with `Dφ(p) ≠ 0`, the map
  `Ψ(x) = (L(x − p), φ(x))` is an analytic chart near `p` with analytic inverse, and
  `{φ = 0}` becomes the hyperplane `t = 0`.

Clifford-free.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ClassicalAnalysis

/-! ## The analytic inverse function theorem -/

section Inverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The points where `f` is analytic with invertible derivative form an open set. -/
theorem isOpen_setOf_analyticAt_fderiv_equiv (f : E → F) :
    IsOpen {x | AnalyticAt ℝ f x ∧ ∃ e : E ≃L[ℝ] F, fderiv ℝ f x = e} := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, e, he⟩ => ?_
  have hR : IsOpen (range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)) := ContinuousLinearEquiv.isOpen
  have hc : ContinuousAt (fderiv ℝ f) x := hx.fderiv.continuousAt
  have h1 : ∀ᶠ y in 𝓝 x, fderiv ℝ f y ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) :=
    hc.preimage_mem_nhds (hR.mem_nhds ⟨e, he.symm⟩)
  filter_upwards [hx.eventually_analyticAt, h1] with y hy hy1
  obtain ⟨e', he'⟩ := hy1
  exact ⟨hy, e', he'.symm⟩

/-- **The analytic inverse function theorem.** A map `f` analytic at `a` with invertible derivative
`f'` there is, near `a`, an open partial homeomorphism with source in a given open neighbourhood
`V` of `a`, analytic on its source, whose inverse is analytic on its target. -/
theorem exists_analytic_openPartialHomeomorph {f : E → F} {a : E} (hf : AnalyticAt ℝ f a)
    {f' : E ≃L[ℝ] F} (hf' : HasFDerivAt f (f' : E →L[ℝ] F) a) {V : Set E} (hV : IsOpen V)
    (haV : a ∈ V) :
    ∃ R : OpenPartialHomeomorph E F, a ∈ R.source ∧ R.source ⊆ V ∧ (∀ x, R x = f x) ∧
      (∀ x ∈ R.source, AnalyticAt ℝ f x) ∧ (∀ y ∈ R.target, AnalyticAt ℝ R.symm y) := by
  have hs : HasStrictFDerivAt f (f' : E →L[ℝ] F) a := by
    have h := hf.hasStrictFDerivAt
    rwa [hf'.fderiv] at h
  set R₀ := hs.toOpenPartialHomeomorph f
  set S := V ∩ {x | AnalyticAt ℝ f x ∧ ∃ e : E ≃L[ℝ] F, fderiv ℝ f x = e}
  have hS : IsOpen S := hV.inter (isOpen_setOf_analyticAt_fderiv_equiv f)
  refine ⟨R₀.restrOpen S hS, ⟨hs.mem_toOpenPartialHomeomorph_source, haV, hf, f', hf'.fderiv⟩,
    fun x hx => hx.2.1, fun x => by simp [R₀], fun x hx => hx.2.2.1, fun y hy => ?_⟩
  have hy' : (R₀.restrOpen S hS).symm y ∈ (R₀.restrOpen S hS).source :=
    (R₀.restrOpen S hS).map_target hy
  obtain ⟨e, he⟩ := hy'.2.2.2
  have h := (R₀.restrOpen S hS).analyticAt_symm (i := e) hy (by simpa [R₀] using hy'.2.2.1)
    (by simpa [R₀] using he)
  exact h

omit [CompleteSpace F] in
/-- **The smooth inverse function theorem on an open set.** A map `C^∞` on an open `V ∋ a` with
invertible derivative at `a` is, near `a`, an open partial homeomorphism with source in `V` whose
inverse is `C^∞` on its target. -/
theorem exists_contDiff_openPartialHomeomorph {f : E → F} {a : E} {V : Set E} (hV : IsOpen V)
    (haV : a ∈ V) (hf : ContDiffOn ℝ ∞ f V) {f' : E ≃L[ℝ] F}
    (hf' : HasFDerivAt f (f' : E →L[ℝ] F) a) :
    ∃ R : OpenPartialHomeomorph E F, a ∈ R.source ∧ R.source ⊆ V ∧ (∀ x, R x = f x) ∧
      ∀ y ∈ R.target, ContDiffAt ℝ ∞ R.symm y := by
  have hfa : ContDiffAt ℝ ∞ f a := hf.contDiffAt (hV.mem_nhds haV)
  have hs : HasStrictFDerivAt f (f' : E →L[ℝ] F) a := hfa.hasStrictFDerivAt hf' (by simp)
  set R₀ := hs.toOpenPartialHomeomorph f
  set S := V ∩ fderiv ℝ f ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have hS : IsOpen S := (hf.continuousOn_fderiv_of_isOpen hV (by simp)).isOpen_inter_preimage hV
    ContinuousLinearEquiv.isOpen
  refine ⟨R₀.restrOpen S hS, ⟨hs.mem_toOpenPartialHomeomorph_source, haV, f', hf'.fderiv.symm⟩,
    fun x hx => hx.2.1, fun x => by simp [R₀], fun y hy => ?_⟩
  have hy' : (R₀.restrOpen S hS).symm y ∈ (R₀.restrOpen S hS).source :=
    (R₀.restrOpen S hS).map_target hy
  obtain ⟨e, he⟩ := hy'.2.2
  have hx : (R₀.restrOpen S hS).symm y ∈ V := hy'.2.1
  have hcd : ContDiffAt ℝ ∞ f ((R₀.restrOpen S hS).symm y) := hf.contDiffAt (hV.mem_nhds hx)
  have hd : HasFDerivAt f (e : E →L[ℝ] F) ((R₀.restrOpen S hS).symm y) := by
    rw [he]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  exact (R₀.restrOpen S hS).contDiffAt_symm hy (by simpa [R₀] using hd) (by simpa [R₀] using hcd)

end Inverse

/-! ## Straightening a linear form -/

section Straightening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- A vector `w` with `ℓ w = 1`, for a nonzero linear form `ℓ`. -/
theorem exists_apply_eq_one {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) : ∃ w : E, ℓ w = 1 := by
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (ContinuousLinearMap.ext h)
  exact ⟨(ℓ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩

/-- The kernel of a nonzero linear form on a space of dimension `n + 1` has dimension `n`. -/
theorem finrank_ker_eq {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hE : Module.finrank ℝ E = n + 1) :
    Module.finrank ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) = n := by
  obtain ⟨w, hw⟩ := exists_apply_eq_one hℓ
  have hrange : LinearMap.range (ℓ : E →ₗ[ℝ] ℝ) = ⊤ := by
    refine eq_top_iff.2 fun t _ => ⟨t • w, ?_⟩
    simp [hw]
  have h := LinearMap.finrank_range_add_finrank_ker (ℓ : E →ₗ[ℝ] ℝ)
  rw [hrange, finrank_top, Module.finrank_self, hE] at h
  omega

/-- The projection `x ↦ x − ℓ(x) w` of `E` onto `ker ℓ` along `w`, for `ℓ w = 1`. -/
def kerProjection (ℓ : E →L[ℝ] ℝ) (w : E) (hw : ℓ w = 1) :
    E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨x - ℓ x • w, by simp [hw]⟩
      map_add' := fun x y => by ext; simp [add_smul]; abel
      map_smul' := fun c x => by ext; simp [smul_sub, smul_smul] }

theorem kerProjection_apply (ℓ : E →L[ℝ] ℝ) (w : E) (hw : ℓ w = 1) (x : E) :
    (kerProjection ℓ w hw x : E) = x - ℓ x • w := rfl

omit [FiniteDimensional ℝ E] in
/-- A vector `w` with `ℓ w = 1`, chosen. -/
def unitVectorOf {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) : E := (exists_apply_eq_one hℓ).choose

omit [FiniteDimensional ℝ E] in
theorem apply_unitVectorOf {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) : ℓ (unitVectorOf hℓ) = 1 :=
  (exists_apply_eq_one hℓ).choose_spec

/-- An isomorphism `ker ℓ ≅ ℝⁿ`, `ℓ ≠ 0` on a space of dimension `n + 1`. -/
def kerEquiv {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hE : Module.finrank ℝ E = n + 1) :
    LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofFinrankEq (R := ℝ) (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) (EuclideanSpace ℝ (Fin n))
    (by rw [finrank_ker_eq hℓ hE, finrank_euclideanSpace_fin])).toContinuousLinearEquiv

/-- **The straightening map** `L : E → ℝⁿ`: the projection along `w` onto `ker ℓ`, followed by
an isomorphism `ker ℓ ≅ ℝⁿ`. -/
def straighteningMap {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hE : Module.finrank ℝ E = n + 1) :
    E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((kerEquiv hℓ hE : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))).comp
    (kerProjection ℓ (unitVectorOf hℓ) (apply_unitVectorOf hℓ))

/-- The inverse `(y, t) ↦ e⁻¹ y + t w` of `(L, ℓ)`. -/
def straighteningInv {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hE : Module.finrank ℝ E = n + 1) :
    EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] E :=
  ((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL.comp
      (((kerEquiv hℓ hE).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _).comp
        (ContinuousLinearMap.fst ℝ _ ℝ))) +
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight (unitVectorOf hℓ)

theorem straighteningInv_apply {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hE : Module.finrank ℝ E = n + 1)
    (y : EuclideanSpace ℝ (Fin n) × ℝ) :
    straighteningInv hℓ hE y = ((kerEquiv hℓ hE).symm y.1 : E) + y.2 • unitVectorOf hℓ := rfl

theorem straighteningInv_left {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hE : Module.finrank ℝ E = n + 1)
    (x : E) : straighteningInv hℓ hE (straighteningMap hℓ hE x, ℓ x) = x := by
  rw [straighteningInv_apply]
  change ((kerEquiv hℓ hE).symm (kerEquiv hℓ hE
    (kerProjection ℓ (unitVectorOf hℓ) (apply_unitVectorOf hℓ) x)) : E) + ℓ x • unitVectorOf hℓ = x
  rw [ContinuousLinearEquiv.symm_apply_apply, kerProjection_apply, sub_add_cancel]

theorem straighteningInv_right {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hE : Module.finrank ℝ E = n + 1)
    (y : EuclideanSpace ℝ (Fin n) × ℝ) :
    (straighteningMap hℓ hE (straighteningInv hℓ hE y), ℓ (straighteningInv hℓ hE y)) = y := by
  obtain ⟨y, t⟩ := y
  have hk : ℓ (((kerEquiv hℓ hE).symm y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) : E) = 0 :=
    ((kerEquiv hℓ hE).symm y).2
  have hℓ' : ℓ (straighteningInv hℓ hE (y, t)) = t := by
    rw [straighteningInv_apply, map_add, map_smul, hk, apply_unitVectorOf, smul_eq_mul, mul_one,
      zero_add]
  refine Prod.ext ?_ hℓ'
  change kerEquiv hℓ hE (kerProjection ℓ (unitVectorOf hℓ) (apply_unitVectorOf hℓ)
    (straighteningInv hℓ hE (y, t))) = y
  have hP : kerProjection ℓ (unitVectorOf hℓ) (apply_unitVectorOf hℓ)
      (straighteningInv hℓ hE (y, t)) = (kerEquiv hℓ hE).symm y := by
    ext1
    rw [kerProjection_apply, hℓ', straighteningInv_apply, add_sub_cancel_right]
  rw [hP, ContinuousLinearEquiv.apply_symm_apply]

/-- **`(L, ℓ) : E → ℝⁿ × ℝ` is invertible**, with inverse `(y, t) ↦ e⁻¹ y + t w`. -/
def straighteningEquiv {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hE : Module.finrank ℝ E = n + 1) :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
  ContinuousLinearEquiv.equivOfInverse ((straighteningMap hℓ hE).prod ℓ) (straighteningInv hℓ hE)
    (straighteningInv_left hℓ hE) (straighteningInv_right hℓ hE)

theorem straighteningEquiv_apply {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hE : Module.finrank ℝ E = n + 1)
    (x : E) : straighteningEquiv hℓ hE x = (straighteningMap hℓ hE x, ℓ x) := rfl

/-- **Straightening an analytic hypersurface.** For `φ` analytic at `p` with `Dφ(p) ≠ 0`, `E` of
dimension `n + 1`, and an open `V ∋ p`, the map `Ψ(x) = (L(x − p), φ(x))` is an open partial
homeomorphism near `p` with source in `V`, analytic on its source, with analytic inverse on its
target, and derivative `(L, Dφ(p))` at `p`. -/
theorem exists_straightening {φ : E → ℝ} {p : E} (hφ : AnalyticAt ℝ φ p)
    (hdφ : fderiv ℝ φ p ≠ 0) (hE : Module.finrank ℝ E = n + 1) {V : Set E} (hV : IsOpen V)
    (hpV : p ∈ V) :
    ∃ L : E →L[ℝ] EuclideanSpace ℝ (Fin n), ∃ M : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ,
      (∀ v, M v = (L v, fderiv ℝ φ p v)) ∧
      ∃ R : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n) × ℝ),
        p ∈ R.source ∧ R.source ⊆ V ∧ (∀ x, R x = (L (x - p), φ x)) ∧
        HasFDerivAt R (M : E →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ) p ∧
        (∀ x ∈ R.source, AnalyticAt ℝ φ x) ∧ (∀ y ∈ R.target, AnalyticAt ℝ R.symm y) := by
  set L := straighteningMap hdφ hE
  set M := straighteningEquiv hdφ hE
  have hΨa : AnalyticAt ℝ (fun x => (L (x - p), φ x)) p :=
    ((L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)).prod hφ
  have hΨd : HasFDerivAt (fun x => (L (x - p), φ x)) (M : E →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ)
      p := by
    have h1 : HasFDerivAt (fun x => L (x - p)) L p := by
      have h := L.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
      simpa [Function.comp_def] using h
    have h2 := hφ.differentiableAt.hasFDerivAt
    exact h1.prodMk h2
  obtain ⟨R, hpR, hRV, hR, hRa, hRs⟩ := exists_analytic_openPartialHomeomorph hΨa hΨd hV hpV
  refine ⟨L, M, fun v => rfl, R, hpR, hRV, hR, ?_, fun x hx => ?_, hRs⟩
  · have h : (R : E → _) = fun x => (L (x - p), φ x) := funext hR
    rw [h]
    exact hΨd
  · exact (analyticAt_snd.comp (hRa x hx) :)

end Straightening

end ClassicalAnalysis
