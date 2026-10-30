/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordFunctionals
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Hilbert `Cl_{0,n}`-modules: Riesz representation, projections, Bessel's inequality

[BDS82, 7.6, Theorem, p. 36]: on a Hilbert `Cl_{0,n}`-module, a `Cl_{0,n}`-linear functional is
bounded exactly when it is `f ↦ (f, g)` for a (unique) `g`. Here for a left module `X`, complete for
a real inner product, carrying a `Cl_{0,n}`-valued product `(f, g)`, left-linear in `f`, whose trace
`τ(f, g) = 2ⁿ [(f, g)]₀` is the real inner product (`IsCliffordInner`): a left-linear
`T : X → Cl_{0,n}` has a continuous trace exactly when it is `(·, g)` (`exists_eq_cliffordInner`,
`continuous_traceFunctional_iff`), for exactly one `g` (`cliffordInner_right_injective`). For a
submodule `E`, being orthogonal to `E` for the `Cl_{0,n}`-valued product is being orthogonal for
the real one (`mem_orthogonal_iff_cliffordInner`) [BDS82, 7.7], so `E` is dense exactly when only
`0` is orthogonal to it (`dense_iff_forall_cliffordInner_eq_zero`) [BDS82, 7.10]. A proper closed
submodule has a nonzero `f` orthogonal to it (`exists_ne_zero_forall_cliffordInner_eq_zero`)
[BDS82, 7.8], and the sum of two orthogonal closed submodules is closed
(`isClosed_sup_of_cliffordInner_eq_zero`) [BDS82, 7.11 (ii)].

For a conjugate-symmetric product, `(g, f) = \overline{(f, g)}`, `⟪a f, g⟫ = ⟪f, ā g⟫`
(`inner_smul_left_eq_inner_cliffordConj_smul`), so `E^⊥` is a submodule (`cliffordOrthogonal`);
for `E` closed, `H = E ⊕ E^⊥` (`isCompl_cliffordOrthogonal`) [BDS82, 7.12], `E^⊥⊥ = E`
(`cliffordOrthogonal_cliffordOrthogonal`) [BDS82, 7.11 (i)], and the orthogonal projection `P_E`
is `Cl_{0,n}`-linear (`starProjection_smul`) and self-adjoint for the `Cl_{0,n}`-valued product
(`cliffordInner_starProjection`) [BDS82, 7.13]. Conversely a `Cl_{0,n}`-linear `P` with `P² = P`
and `(P f, g) = (f, P g)` is the orthogonal projection onto its range
(`exists_eq_starProjection_range`) [BDS82, 7.13], with no conjugate symmetry needed.
If moreover `‖a f‖² ≤ |a|₀² ‖f‖²` [BDS82, 7.1 (v)], then Bessel's inequality
`∑ᵢ |(f, eᵢ)|₀² ≤ ‖f‖²` holds for a finite orthonormal family (`sum_cliffordInnerZero_le`), and
so for any, the series converging (`tsum_cliffordInnerZero_le`) [BDS82, 7.4], and with it the
Cauchy–Schwarz inequality `|(f, g)|₀ ≤ ‖f‖ ‖g‖` (`cliffordInnerZero_cliffordInner_le`)
[BDS82, 7.5], `|a|₀² = (a, a)₀ = 2ⁿ [a ā]₀`.

As in the source: the real Riesz theorem represents `τ ∘ T` by some `g`, and `T − (·, g)` is a
left-linear functional of trace `0`, hence `0` [BDS82, 2.8] (`eq_zero_of_traceFunctional_eq_zero`).
The source works with right modules and products right-linear in the second argument; this is the
mirror image.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [Module (EuclideanCliffordAlgebra n) X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]

/-- A `Cl_{0,n}`-valued product on `X`, left-linear in its first argument, whose trace is the real
inner product [BDS82, 7.1]. -/
structure IsCliffordInner (c : X → X → EuclideanCliffordAlgebra n) : Prop where
  add_left : ∀ f f' g, c (f + f') g = c f g + c f' g
  smul_left : ∀ (a : EuclideanCliffordAlgebra n) f g, c (a • f) g = a * c f g
  trace_eq_inner : ∀ f g, cliffordTrace n (c f g) = inner ℝ f g

variable {c : X → X → EuclideanCliffordAlgebra n}

/-- `f ↦ (f, g)`, a left `Cl_{0,n}`-linear functional. -/
def IsCliffordInner.toLinear (hc : IsCliffordInner c) (g : X) :
    X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n where
  toFun f := c f g
  map_add' f f' := hc.add_left f f' g
  map_smul' a f := by rw [hc.smul_left, smul_eq_mul, RingHom.id_apply]

omit [CompleteSpace X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- **The product determines its second argument.** -/
theorem cliffordInner_right_injective (hc : IsCliffordInner c) {g g' : X}
    (h : ∀ f, c f g = c f g') : g = g' := by
  have h0 : inner ℝ (g - g') (g - g') = (0 : ℝ) := by
    rw [inner_sub_right, ← hc.trace_eq_inner, ← hc.trace_eq_inner, h, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- **The Riesz representation theorem** [BDS82, 7.6, p. 36]: a left `Cl_{0,n}`-linear functional
with continuous trace is `f ↦ (f, g)`. -/
theorem exists_eq_cliffordInner (hc : IsCliffordInner c)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n)
    (hT : Continuous (traceFunctional ∅ T)) : ∃ g, ∀ f, T f = c f g := by
  set τT : StrongDual ℝ X := ⟨traceFunctional ∅ T, hT⟩
  set g := (InnerProductSpace.toDual ℝ X).symm τT
  refine ⟨g, fun f => ?_⟩
  have hzero : traceFunctional ∅ (T - hc.toLinear g) = 0 := by
    refine LinearMap.ext fun f => ?_
    have h1 : traceFunctional ∅ T f = inner ℝ g f := by
      rw [show traceFunctional ∅ T f = τT f from rfl, ← InnerProductSpace.toDual_symm_apply]
    rw [LinearMap.zero_apply, traceFunctional_apply, LinearMap.sub_apply, mul_sub, map_sub,
      ← traceFunctional_apply, h1]
    simp only [euclideanCliffordMonomial_empty, one_mul, IsCliffordInner.toLinear,
      LinearMap.coe_mk, AddHom.coe_mk, hc.trace_eq_inner, real_inner_comm, sub_self]
  have := LinearMap.congr_fun (eq_zero_of_traceFunctional_eq_zero hzero) f
  rw [LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at this
  exact this

/-- **Bounded exactly when representable** [BDS82, 7.6, p. 36]: a left `Cl_{0,n}`-linear functional
has a continuous trace exactly when it is `f ↦ (f, g)` for some `g`. -/
theorem continuous_traceFunctional_iff (hc : IsCliffordInner c)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    Continuous (traceFunctional ∅ T) ↔ ∃ g, ∀ f, T f = c f g := by
  refine ⟨exists_eq_cliffordInner hc T, fun ⟨g, hg⟩ => ?_⟩
  have : (traceFunctional ∅ T : X → ℝ) = fun f => inner ℝ f g := funext fun f => by
    rw [traceFunctional_apply, euclideanCliffordMonomial_empty, one_mul, hg, hc.trace_eq_inner]
  rw [this]
  exact continuous_id.inner continuous_const

omit [CompleteSpace X] in
/-- **The orthogonal complement of a submodule** [BDS82, 7.7, p. 36]: for a `Cl_{0,n}`-submodule
`E`, `f` is orthogonal to `E` for the real inner product exactly when `(h, f) = 0` for all
`h ∈ E`. -/
theorem mem_orthogonal_iff_cliffordInner (hc : IsCliffordInner c)
    (E : Submodule (EuclideanCliffordAlgebra n) X) (f : X) :
    f ∈ (E.restrictScalars ℝ)ᗮ ↔ ∀ h ∈ E, c h f = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hf h hh
    refine eq_zero_of_forall_cliffordTrace_mul_eq_zero fun b => ?_
    rw [cliffordTrace_mul_comm, ← hc.smul_left, hc.trace_eq_inner]
    exact hf _ (E.smul_mem b hh)
  · intro hf h hh
    rw [← hc.trace_eq_inner, hf h hh, map_zero]

/-- **Totality** [BDS82, 7.10, Corollary, p. 37]: a `Cl_{0,n}`-submodule is dense exactly when only
`0` is orthogonal to it, `(h, f) = 0` for all `h ∈ E` forcing `f = 0`. -/
theorem dense_iff_forall_cliffordInner_eq_zero (hc : IsCliffordInner c)
    (E : Submodule (EuclideanCliffordAlgebra n) X) :
    (E.restrictScalars ℝ).topologicalClosure = ⊤ ↔ ∀ f, (∀ h ∈ E, c h f = 0) → f = 0 := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  exact forall_congr' fun f => by rw [mem_orthogonal_iff_cliffordInner hc]

omit [CompleteSpace X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- `⟪a f, g⟫ = ⟪f, ā g⟫` for a conjugate-symmetric product, `(g, f) = \overline{(f, g)}`. -/
theorem inner_smul_left_eq_inner_cliffordConj_smul (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g)) (a : EuclideanCliffordAlgebra n) (f g : X) :
    inner ℝ (a • f) g = inner ℝ f (cliffordConj a • g) := by
  rw [← hc.trace_eq_inner, ← hc.trace_eq_inner, hc.smul_left, hs (cliffordConj a • g) f,
    hc.smul_left, cliffordConj_mul, cliffordConj_cliffordConj, ← hs g f, cliffordTrace_mul_comm]

omit [CompleteSpace X] in
theorem smul_mem_orthogonal (hc : IsCliffordInner c) (hs : ∀ f g, c g f = cliffordConj (c f g))
    (E : Submodule (EuclideanCliffordAlgebra n) X) (a : EuclideanCliffordAlgebra n) {f : X}
    (hf : f ∈ (E.restrictScalars ℝ)ᗮ) : a • f ∈ (E.restrictScalars ℝ)ᗮ := by
  intro h hh
  rw [real_inner_comm, inner_smul_left_eq_inner_cliffordConj_smul hc hs, real_inner_comm]
  exact hf _ (E.smul_mem _ hh)

/-- The orthogonal complement `E^⊥` of a `Cl_{0,n}`-submodule, a `Cl_{0,n}`-submodule for a
conjugate-symmetric product. -/
def cliffordOrthogonal (hc : IsCliffordInner c) (hs : ∀ f g, c g f = cliffordConj (c f g))
    (E : Submodule (EuclideanCliffordAlgebra n) X) : Submodule (EuclideanCliffordAlgebra n) X where
  carrier := (E.restrictScalars ℝ)ᗮ
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' a _ hf := smul_mem_orthogonal hc hs E a hf

/-- **`E^⊥⊥ = E`** [BDS82, 7.11 (i), p. 37] for a closed `Cl_{0,n}`-submodule. -/
theorem cliffordOrthogonal_cliffordOrthogonal (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g)) (E : Submodule (EuclideanCliffordAlgebra n) X)
    (hE : IsClosed (E : Set X)) : cliffordOrthogonal hc hs (cliffordOrthogonal hc hs E) = E := by
  have : CompleteSpace (E.restrictScalars ℝ) := hE.completeSpace_coe
  refine SetLike.ext' ?_
  change ((E.restrictScalars ℝ)ᗮᗮ : Set X) = E
  rw [Submodule.orthogonal_orthogonal]
  rfl

/-- [BDS82, 7.8, Proposition, p. 37]: a proper closed `Cl_{0,n}`-submodule `E` has a nonzero `f`
orthogonal to it, `(h, f) = 0` for all `h ∈ E`. -/
theorem exists_ne_zero_forall_cliffordInner_eq_zero (hc : IsCliffordInner c)
    (E : Submodule (EuclideanCliffordAlgebra n) X) (hE : IsClosed (E : Set X)) (hne : E ≠ ⊤) :
    ∃ f ≠ 0, ∀ h ∈ E, c h f = 0 := by
  have : CompleteSpace (E.restrictScalars ℝ) := hE.completeSpace_coe
  have hK : (E.restrictScalars ℝ)ᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff, Submodule.restrictScalars_eq_top_iff]
  obtain ⟨f, hf, hf0⟩ := Submodule.ne_bot_iff _ |>.mp hK
  exact ⟨f, hf0, (mem_orthogonal_iff_cliffordInner hc E f).mp hf⟩

/-- [BDS82, 7.11 (ii), Proposition, p. 37]: the sum of two orthogonal closed `Cl_{0,n}`-submodules,
`(f, g) = 0` for `f ∈ E`, `g ∈ F`, is closed: it is `{x : x − P_E x ∈ F}`. -/
theorem isClosed_sup_of_cliffordInner_eq_zero (hc : IsCliffordInner c)
    (E F : Submodule (EuclideanCliffordAlgebra n) X) (hE : IsClosed (E : Set X))
    (hF : IsClosed (F : Set X)) (hEF : ∀ f ∈ E, ∀ g ∈ F, c f g = 0) :
    IsClosed ((E ⊔ F : Submodule (EuclideanCliffordAlgebra n) X) : Set X) := by
  set K := E.restrictScalars ℝ
  have : CompleteSpace K := hE.completeSpace_coe
  have hFK : ∀ g ∈ F, g ∈ Kᗮ := fun g hg =>
    (mem_orthogonal_iff_cliffordInner hc E g).mpr fun h hh => hEF h hh g hg
  have heq : ((E ⊔ F : Submodule (EuclideanCliffordAlgebra n) X) : Set X) =
      (fun x => x - K.starProjection x) ⁻¹' F := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [Submodule.eq_starProjection_of_mem_orthogonal' (K := K) hy (hFK z hz) rfl,
        add_sub_cancel_left]
      exact hz
    · intro hx
      exact ⟨K.starProjection x, K.starProjection_apply_mem x, _, hx, add_sub_cancel _ _⟩
  rw [heq]
  exact hF.preimage (continuous_id.sub K.starProjection.continuous)

/-- **`H = E ⊕ E^⊥`** [BDS82, 7.12, Theorem, p. 37] for a closed `Cl_{0,n}`-submodule `E`. -/
theorem isCompl_cliffordOrthogonal (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g)) (E : Submodule (EuclideanCliffordAlgebra n) X)
    (hE : IsClosed (E : Set X)) : IsCompl E (cliffordOrthogonal hc hs E) := by
  have : CompleteSpace (E.restrictScalars ℝ) := hE.completeSpace_coe
  have hK := (E.restrictScalars ℝ).isCompl_orthogonal
  have h' : (cliffordOrthogonal hc hs E).restrictScalars ℝ = (E.restrictScalars ℝ)ᗮ := rfl
  constructor
  · rw [disjoint_iff, ← Submodule.restrictScalars_inj ℝ, Submodule.restrictScalars_inf, h',
      Submodule.restrictScalars_bot]
    exact disjoint_iff.mp hK.1
  · rw [codisjoint_iff, ← Submodule.restrictScalars_inj ℝ, Submodule.restrictScalars_sup, h',
      Submodule.restrictScalars_top]
    exact codisjoint_iff.mp hK.2

omit [CompleteSpace X] in
/-- **The orthogonal projection is `Cl_{0,n}`-linear** [BDS82, 7.13, pp. 37–38]: onto a closed
`Cl_{0,n}`-submodule `E`, `P_E (a f) = a P_E f`. -/
theorem starProjection_smul (hc : IsCliffordInner c) (hs : ∀ f g, c g f = cliffordConj (c f g))
    (E : Submodule (EuclideanCliffordAlgebra n) X) [(E.restrictScalars ℝ).HasOrthogonalProjection]
    (a : EuclideanCliffordAlgebra n) (f : X) :
    (E.restrictScalars ℝ).starProjection (a • f) = a • (E.restrictScalars ℝ).starProjection f := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (E.smul_mem a ((E.restrictScalars ℝ).starProjection_apply_mem f)) ?_
  rw [← smul_sub]
  exact smul_mem_orthogonal hc hs E a (Submodule.sub_starProjection_mem_orthogonal f)

omit [CompleteSpace X] in
/-- **Every projection operator is an orthogonal projection** [BDS82, 7.13, p. 38]: a
`Cl_{0,n}`-linear `P` with `P² = P` and `(P f, g) = (f, P g)` is the orthogonal projection onto its
range `{f : P f = f}`. -/
theorem exists_eq_starProjection_range (hc : IsCliffordInner c)
    (P : X →ₗ[EuclideanCliffordAlgebra n] X) (hP : ∀ f, P (P f) = P f)
    (hsym : ∀ f g, c (P f) g = c f (P g)) :
    ∃ (_ : ((LinearMap.range P).restrictScalars ℝ).HasOrthogonalProjection),
      ∀ f, P f = ((LinearMap.range P).restrictScalars ℝ).starProjection f := by
  have hp : (P.restrictScalars ℝ).IsSymmetricProjection :=
    ⟨LinearMap.ext fun f => hP f, fun f g => by
      rw [← hc.trace_eq_inner, ← hc.trace_eq_inner]
      exact congrArg _ (hsym f g)⟩
  obtain ⟨h, heq⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hp
  exact ⟨h, fun f => LinearMap.congr_fun heq f⟩

omit [CompleteSpace X] in
theorem cliffordInner_eq_zero_of_mem_orthogonal (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g)) (E : Submodule (EuclideanCliffordAlgebra n) X)
    {f g : X} (hf : f ∈ (E.restrictScalars ℝ)ᗮ) (hg : g ∈ E) : c f g = 0 := by
  rw [hs, (mem_orthogonal_iff_cliffordInner hc E f).mp hf g hg, map_zero]

omit [CompleteSpace X] in
/-- **The orthogonal projection is self-adjoint for the `Cl_{0,n}`-valued product** [BDS82, 7.13,
pp. 37–38]: `(P_E f, f') = (f, P_E f')`. -/
theorem cliffordInner_starProjection (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g)) (E : Submodule (EuclideanCliffordAlgebra n) X)
    [(E.restrictScalars ℝ).HasOrthogonalProjection] (f f' : X) :
    c ((E.restrictScalars ℝ).starProjection f) f' =
      c f ((E.restrictScalars ℝ).starProjection f') := by
  set K := E.restrictScalars ℝ
  have hadd : ∀ g g' h, c h (g + g') = c h g + c h g' := fun g g' h => by
    rw [hs, hc.add_left, map_add, ← hs, ← hs]
  have h1 := hadd (K.starProjection f') (f' - K.starProjection f') (K.starProjection f)
  have h2 := hc.add_left (K.starProjection f) (f - K.starProjection f) (K.starProjection f')
  rw [add_sub_cancel] at h1 h2
  have z1 := cliffordInner_eq_zero_of_mem_orthogonal hc hs E
    (K.sub_starProjection_mem_orthogonal f) (K.starProjection_apply_mem f')
  have z2 : c (K.starProjection f) (f' - K.starProjection f') = 0 := by
    rw [hs, cliffordInner_eq_zero_of_mem_orthogonal hc hs E
      (K.sub_starProjection_mem_orthogonal f') (K.starProjection_apply_mem f), map_zero]
  rw [h1, h2, z1, z2, add_zero]

omit [CompleteSpace X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- `(f, a g) = (f, g) ā` for a conjugate-symmetric product. -/
theorem cliffordInner_smul_right (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g)) (a : EuclideanCliffordAlgebra n) (f g : X) :
    c f (a • g) = c f g * cliffordConj a := by
  rw [hs (a • g) f, hc.smul_left, cliffordConj_mul, ← hs g f]

omit [CompleteSpace X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- **Bessel's inequality** [BDS82, 7.4, Proposition, pp. 35–36]: for a finite orthonormal family
`(eᵢ)`, `∑ᵢ |(f, eᵢ)|₀² ≤ ‖f‖²`, given `‖a f‖² ≤ |a|₀² ‖f‖²` [BDS82, 7.1 (v)]. -/
theorem sum_cliffordInnerZero_le (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g))
    (hv : ∀ (a : EuclideanCliffordAlgebra n) (f : X),
      inner ℝ (a • f) (a • f) ≤ cliffordInnerZero n a a * inner ℝ f f)
    {ι : Type*} (s : Finset ι) (e : ι → X) (h1 : ∀ i ∈ s, inner ℝ (e i) (e i) = (1 : ℝ))
    (h0 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c (e i) (e j) = 0) (f : X) :
    ∑ i ∈ s, cliffordInnerZero n (c f (e i)) (c f (e i)) ≤ ‖f‖ ^ 2 := by
  classical
  set l := fun i => c f (e i)
  set u := ∑ i ∈ s, l i • e i
  have hfu : inner ℝ f u = ∑ i ∈ s, cliffordInnerZero n (l i) (l i) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc.trace_eq_inner, cliffordInner_smul_right hc hs]
    rfl
  have huu : inner ℝ u u ≤ ∑ i ∈ s, cliffordInnerZero n (l i) (l i) := by
    rw [sum_inner]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j hj hji => ?_) (fun h => absurd hi h)]
    · have := hv (l i) (e i)
      rwa [h1 i hi, mul_one] at this
    · rw [← hc.trace_eq_inner, hc.smul_left, cliffordInner_smul_right hc hs,
        h0 i hi j hj (Ne.symm hji), zero_mul, mul_zero, map_zero]
  have h := real_inner_self_nonneg (x := f - u)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm f u, hfu,
    real_inner_self_eq_norm_sq] at h
  linarith

omit [CompleteSpace X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- **Bessel's inequality for an arbitrary orthonormal family** [BDS82, 7.4, Proposition,
pp. 35–36]: `∑ᵢ |(f, eᵢ)|₀²` converges, to at most `‖f‖²`, every finite partial sum being
bounded. -/
theorem tsum_cliffordInnerZero_le (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g))
    (hv : ∀ (a : EuclideanCliffordAlgebra n) (f : X),
      inner ℝ (a • f) (a • f) ≤ cliffordInnerZero n a a * inner ℝ f f)
    {ι : Type*} (e : ι → X) (h1 : ∀ i, inner ℝ (e i) (e i) = (1 : ℝ))
    (h0 : ∀ i j, i ≠ j → c (e i) (e j) = 0) (f : X) :
    Summable (fun i => cliffordInnerZero n (c f (e i)) (c f (e i))) ∧
      ∑' i, cliffordInnerZero n (c f (e i)) (c f (e i)) ≤ ‖f‖ ^ 2 := by
  have hnn : 0 ≤ fun i => cliffordInnerZero n (c f (e i)) (c f (e i)) := fun i => by
    show (0 : ℝ) ≤ cliffordInnerZero n (c f (e i)) (c f (e i))
    rw [cliffordInnerZero, cliffordScalarCoord_mul_comm]
    exact mul_nonneg (by positivity) (cliffordScalarCoord_cliffordConj_mul_self_nonneg _)
  have hle : ∀ s : Finset ι, ∑ i ∈ s, cliffordInnerZero n (c f (e i)) (c f (e i)) ≤ ‖f‖ ^ 2 :=
    fun s => sum_cliffordInnerZero_le hc hs hv s e (fun i _ => h1 i)
      (fun i _ j _ hij => h0 i j hij) f
  exact ⟨summable_of_sum_le hnn hle, Real.tsum_le_of_sum_le hnn hle⟩

theorem cliffordInnerZero_smul_self (r : ℝ) (a : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (r • a) (r • a) = r ^ 2 * cliffordInnerZero n a a := by
  rw [cliffordInnerZero, cliffordInnerZero, map_smul, smul_mul_smul_comm, map_smul, smul_eq_mul]
  ring

omit [CompleteSpace X] in
/-- **The Cauchy–Schwarz inequality** [BDS82, 7.5, Corollary, p. 36]: `|(f, g)|₀ ≤ ‖f‖ ‖g‖`,
squared, given `‖a f‖² ≤ |a|₀² ‖f‖²` [BDS82, 7.1 (v)]. -/
theorem cliffordInnerZero_cliffordInner_le (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g))
    (hv : ∀ (a : EuclideanCliffordAlgebra n) (f : X),
      inner ℝ (a • f) (a • f) ≤ cliffordInnerZero n a a * inner ℝ f f) (f g : X) :
    cliffordInnerZero n (c f g) (c f g) ≤ (‖f‖ * ‖g‖) ^ 2 := by
  by_cases hg : g = 0
  · have h0 : c f g = 0 := by
      have h00 : c 0 f = 0 := (hc.toLinear f).map_zero
      rw [hs, hg, h00, map_zero]
    rw [h0, hg, norm_zero, mul_zero, cliffordInnerZero, zero_mul, map_zero]
    norm_num
  set r := ‖g‖⁻¹
  have hr : r * ‖g‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)
  have hrg : c f (r • g) = r • c f g := by
    rw [← smul_one_smul (EuclideanCliffordAlgebra n) r g, cliffordInner_smul_right hc hs,
      map_smul, cliffordConj_one, mul_smul_comm, mul_one]
  have h := sum_cliffordInnerZero_le hc hs hv (Finset.univ : Finset Unit) (fun _ => r • g)
    (fun _ _ => by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linear_combination (r * ‖g‖ + 1) * hr)
    (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij) f
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, hrg,
    cliffordInnerZero_smul_self] at h
  have : cliffordInnerZero n (c f g) (c f g) =
      ‖g‖ ^ 2 * (r ^ 2 * cliffordInnerZero n (c f g) (c f g)) := by
    linear_combination (-(r * ‖g‖ + 1) * cliffordInnerZero n (c f g) (c f g)) * hr
  rw [this, mul_pow, mul_comm (‖f‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end CliffordAnalysis
