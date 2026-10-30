/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordHilbertModule

/-!
# Hilbert `Cl_{0,n}`-modules: orthogonal complements of subsets, totality, projection operators

The parts of [BDS82, §7, pp. 36–38] left over by `Polynomial/CliffordHilbertModule.lean`, in its
setting: a left module `X`, complete for a real inner product, with a `Cl_{0,n}`-valued product
`(f, g)`, left-linear in `f`, whose trace is the real inner product (`IsCliffordInner`).

**Orthogonal complements of subsets** [BDS82, 7.7, p. 36]. For any subset `E`,
`E^⊥ = {f : (h, f) = 0 for all h ∈ E}` is the real orthogonal complement of the
`Cl_{0,n}`-span of `E` (`forall_cliffordInner_eq_zero_iff_mem_orthogonal_span`), hence closed
(`isClosed_cliffordOrthogonalSet`), a `Cl_{0,n}`-submodule for a conjugate-symmetric product
(`coe_cliffordOrthogonal_span`), and `E ∩ E^⊥ = {0}` when `0 ∈ E`
(`inter_cliffordOrthogonalSet_eq`). The product is additive in its second argument too, its traces
against every `b` being (`cliffordInner_add_right`).

**Totality** [BDS82, 7.9, p. 37; 7.10, Corollary, p. 37]. `E` is *total* when the closure of its
`Cl_{0,n}`-span is `X` (`IsCliffordTotal`), and that happens exactly when `E^⊥ = {0}`
(`isCliffordTotal_iff`), for subsets, not only submodules.

**Projection operators** [BDS82, 7.13, p. 38]. A *projection operator* is a `Cl_{0,n}`-linear
`P` with `(P f, f') = (f, P f')` and `P² = P` (`IsCliffordProjection`). The orthogonal projection
onto a closed submodule is one (`isCliffordProjection_cliffordStarProjection`), for a
conjugate-symmetric product. For every projection operator:

* `‖P f‖ ≤ ‖f‖` (`IsCliffordProjection.norm_le`), so `P` is bounded (`.continuous`);
* `E^P = {f : P f = f}` is a closed submodule (`fixedSubmodule`, `isClosed_fixedSubmodule`) with
  `(E^P)^⊥ = (1 − P) H` (`forall_cliffordInner_fixed_eq_zero_iff`);
* if `P ⊥ Q`, i.e. `P Q f = 0` for all `f`, then also `Q P = 0`
  (`IsCliffordProjection.comp_eq_zero_symm`) and `P + Q` is a projection operator
  (`IsCliffordProjection.add`);
* for mutually orthogonal projection operators `(P_j)`, `∑_j ‖P_j f‖² ≤ ‖f‖²`, the series
  converging (`tsum_norm_sq_le`; finite sums `sum_norm_sq_le`).

As in `Polynomial/CliffordHilbertModule.lean`, the source's right modules with products
right-linear in the second argument become left modules with products left-linear in the first,
so the source's `E^⊥ = {f : (f, g) = 0, g ∈ E}` becomes `{f : (h, f) = 0, h ∈ E}`. The source's
projection operators are bounded by definition; here boundedness is proved.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [Module (EuclideanCliffordAlgebra n) X]

variable {c : X → X → EuclideanCliffordAlgebra n}

/-- `τ(b (h, f)) = ⟪b h, f⟫`. -/
theorem cliffordTrace_mul_cliffordInner (hc : IsCliffordInner c)
    (b : EuclideanCliffordAlgebra n) (h f : X) :
    cliffordTrace n (b * c h f) = inner ℝ (b • h) f := by
  rw [← hc.smul_left, hc.trace_eq_inner]

/-- `(h, f) = 0` as soon as `⟪b h, f⟫ = 0` for every `b ∈ Cl_{0,n}`. -/
theorem cliffordInner_eq_zero_of_forall_inner_smul (hc : IsCliffordInner c) {h f : X}
    (hf : ∀ b : EuclideanCliffordAlgebra n, inner ℝ (b • h) f = 0) : c h f = 0 :=
  eq_zero_of_forall_cliffordTrace_mul_eq_zero fun b => by
    rw [cliffordTrace_mul_comm, cliffordTrace_mul_cliffordInner hc]
    exact hf b

/-- The product is additive in its second argument as well: its traces against every `b` are. -/
theorem cliffordInner_add_right (hc : IsCliffordInner c) (h g g' : X) :
    c h (g + g') = c h g + c h g' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_cliffordTrace_mul_eq_zero fun b => ?_
  rw [cliffordTrace_mul_comm, mul_sub, mul_add, map_sub, map_add,
    cliffordTrace_mul_cliffordInner hc, cliffordTrace_mul_cliffordInner hc,
    cliffordTrace_mul_cliffordInner hc, inner_add_right, sub_self]

/-- `(0, f) = 0`. -/
theorem cliffordInner_zero_left (hc : IsCliffordInner c) (f : X) : c 0 f = 0 := by
  have h := hc.add_left 0 0 f
  rwa [add_zero, left_eq_add] at h

/-- `(h, 0) = 0`. -/
theorem cliffordInner_zero_right (hc : IsCliffordInner c) (h : X) : c h 0 = 0 :=
  cliffordInner_eq_zero_of_forall_inner_smul hc fun _ => inner_zero_right _

/-! ### Orthogonal complements of subsets and totality -/

/-- **`E^⊥` for a subset** [BDS82, 7.7, p. 36]: `(h, f) = 0` for all `h ∈ E` exactly when `f` is
orthogonal, for the real inner product, to the `Cl_{0,n}`-span of `E`. -/
theorem forall_cliffordInner_eq_zero_iff_mem_orthogonal_span
    [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
    (hc : IsCliffordInner c)
    (E : Set X) (f : X) :
    (∀ h ∈ E, c h f = 0) ↔
      f ∈ ((Submodule.span (EuclideanCliffordAlgebra n) E).restrictScalars ℝ)ᗮ := by
  rw [mem_orthogonal_iff_cliffordInner hc]
  constructor
  · intro hf h hh
    induction hh using Submodule.span_induction with
    | mem x hx => exact hf x hx
    | zero => exact cliffordInner_zero_left hc f
    | add x y _ _ hx hy => rw [hc.add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [hc.smul_left, hx, mul_zero]
  · exact fun hf h hh => hf h (Submodule.subset_span hh)

/-- **`E^⊥` is closed** [BDS82, 7.7, p. 36] for every subset `E`. -/
theorem isClosed_cliffordOrthogonalSet [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
    (hc : IsCliffordInner c) (E : Set X) :
    IsClosed {f : X | ∀ h ∈ E, c h f = 0} := by
  have : {f : X | ∀ h ∈ E, c h f = 0} =
      (((Submodule.span (EuclideanCliffordAlgebra n) E).restrictScalars ℝ)ᗮ : Set X) :=
    Set.ext fun f => forall_cliffordInner_eq_zero_iff_mem_orthogonal_span hc E f
  rw [this]
  exact Submodule.isClosed_orthogonal _

/-- **`E^⊥` is a submodule** [BDS82, 7.7, p. 36] for a conjugate-symmetric product: it is the
`Cl_{0,n}`-submodule `(sp E)^⊥`. -/
theorem coe_cliffordOrthogonal_span [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
    (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g)) (E : Set X) :
    (cliffordOrthogonal hc hs (Submodule.span (EuclideanCliffordAlgebra n) E) : Set X) =
      {f : X | ∀ h ∈ E, c h f = 0} :=
  Set.ext fun f => (forall_cliffordInner_eq_zero_iff_mem_orthogonal_span hc E f).symm

/-- An element of `E ∩ E^⊥` is `0`: `(f, f) = 0` gives `‖f‖² = τ((f, f)) = 0`. -/
theorem eq_zero_of_mem_of_forall_cliffordInner_eq_zero (hc : IsCliffordInner c) {E : Set X}
    {f : X} (hfE : f ∈ E) (hf : ∀ h ∈ E, c h f = 0) : f = 0 := by
  have h2 : inner ℝ f f = (0 : ℝ) := by rw [← hc.trace_eq_inner, hf f hfE, map_zero]
  exact inner_self_eq_zero.mp h2

/-- **`E ∩ E^⊥ = {0}`** [BDS82, 7.7, p. 36] for a subset `E` containing `0`. -/
theorem inter_cliffordOrthogonalSet_eq (hc : IsCliffordInner c) {E : Set X} (h0 : (0 : X) ∈ E) :
    E ∩ {f : X | ∀ h ∈ E, c h f = 0} = {0} := by
  ext f
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hfE, hf⟩
    exact eq_zero_of_mem_of_forall_cliffordInner_eq_zero hc hfE hf
  · rintro rfl
    exact ⟨h0, fun h _ => cliffordInner_zero_right hc h⟩

variable (n) in
/-- **A total subset** [BDS82, 7.9, p. 37]: the closure of its `Cl_{0,n}`-span is the whole
module. -/
def IsCliffordTotal [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] (E : Set X) : Prop :=
  ((Submodule.span (EuclideanCliffordAlgebra n) E).restrictScalars ℝ).topologicalClosure = ⊤

/-- **Totality** [BDS82, 7.10, Corollary, p. 37]: a subset `E` is total exactly when `E^⊥ = {0}`,
i.e. `(h, f) = 0` for all `h ∈ E` forces `f = 0`. -/
theorem isCliffordTotal_iff [CompleteSpace X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
    (hc : IsCliffordInner c) (E : Set X) :
    IsCliffordTotal n E ↔ ∀ f, (∀ h ∈ E, c h f = 0) → f = 0 := by
  rw [IsCliffordTotal, dense_iff_forall_cliffordInner_eq_zero hc]
  refine forall_congr' fun f => imp_congr_left ?_
  rw [forall_cliffordInner_eq_zero_iff_mem_orthogonal_span hc, mem_orthogonal_iff_cliffordInner hc]

/-! ### Projection operators -/

variable (c) in
/-- **A projection operator** [BDS82, 7.13, p. 38]: a `Cl_{0,n}`-linear `P` with
`(P f, f') = (f, P f')` and `P² = P`. The source's boundedness follows
(`IsCliffordProjection.continuous`). -/
structure IsCliffordProjection (P : X →ₗ[EuclideanCliffordAlgebra n] X) : Prop where
  idem : ∀ f, P (P f) = P f
  symm : ∀ f f', c (P f) f' = c f (P f')

namespace IsCliffordProjection

variable {P Q : X →ₗ[EuclideanCliffordAlgebra n] X}

/-- A projection operator is symmetric for the real inner product. -/
theorem inner_eq (hc : IsCliffordInner c) (hP : IsCliffordProjection c P) (f g : X) :
    inner ℝ (P f) g = inner ℝ f (P g) := by
  rw [← hc.trace_eq_inner, ← hc.trace_eq_inner, hP.symm]

/-- `‖P f‖² = ⟪f, P f⟫`. -/
theorem norm_sq_eq_inner (hc : IsCliffordInner c) (hP : IsCliffordProjection c P) (f : X) :
    ‖P f‖ ^ 2 = inner ℝ f (P f) := by
  rw [← real_inner_self_eq_norm_sq, hP.inner_eq hc, hP.idem]

/-- **`‖P f‖ ≤ ‖f‖`** [BDS82, 7.13, p. 38] for a projection operator `P`. -/
theorem norm_le (hc : IsCliffordInner c) (hP : IsCliffordProjection c P) (f : X) :
    ‖P f‖ ≤ ‖f‖ := by
  have h : ‖P f‖ ^ 2 ≤ ‖f‖ * ‖P f‖ := by
    rw [hP.norm_sq_eq_inner hc]
    exact real_inner_le_norm _ _
  nlinarith [norm_nonneg f, norm_nonneg (P f)]

/-- A projection operator is bounded [BDS82, 7.13, p. 38]. -/
theorem continuous (hc : IsCliffordInner c) (hP : IsCliffordProjection c P) : Continuous P :=
  AddMonoidHomClass.continuous_of_bound P 1 fun f => by
    rw [one_mul]
    exact hP.norm_le hc f

/-- For orthogonal projection operators, `P Q = 0` forces `Q P = 0`. -/
theorem comp_eq_zero_symm (hc : IsCliffordInner c) (hP : IsCliffordProjection c P)
    (hQ : IsCliffordProjection c Q) (hPQ : ∀ f, P (Q f) = 0) (f : X) : Q (P f) = 0 := by
  have h : inner ℝ (Q (P f)) (Q (P f)) = (0 : ℝ) := by
    rw [hQ.inner_eq hc, hP.inner_eq hc, hPQ, inner_zero_right]
  exact inner_self_eq_zero.mp h

/-- **The sum of orthogonal projection operators** [BDS82, 7.13, p. 38]: if `P Q = 0`, then `P + Q`
is a projection operator. -/
theorem add (hc : IsCliffordInner c) (hP : IsCliffordProjection c P)
    (hQ : IsCliffordProjection c Q) (hPQ : ∀ f, P (Q f) = 0) : IsCliffordProjection c (P + Q) where
  idem f := by
    have hQP := comp_eq_zero_symm hc hP hQ hPQ f
    simp only [LinearMap.add_apply, map_add, hP.idem, hQ.idem, hPQ, hQP, add_zero, zero_add]
  symm f f' := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hc.add_left, hP.symm, hQ.symm,
      cliffordInner_add_right hc]

end IsCliffordProjection

/-- The orthogonal projection onto a `Cl_{0,n}`-submodule, as a `Cl_{0,n}`-linear map, for a
conjugate-symmetric product. -/
def cliffordStarProjection [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
    (hc : IsCliffordInner c) (hs : ∀ f g, c g f = cliffordConj (c f g))
    (E : Submodule (EuclideanCliffordAlgebra n) X) [(E.restrictScalars ℝ).HasOrthogonalProjection] :
    X →ₗ[EuclideanCliffordAlgebra n] X where
  toFun := (E.restrictScalars ℝ).starProjection
  map_add' f g := map_add _ f g
  map_smul' a f := starProjection_smul hc hs E a f

theorem cliffordStarProjection_apply [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
    (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g)) (E : Submodule (EuclideanCliffordAlgebra n) X)
    [(E.restrictScalars ℝ).HasOrthogonalProjection] (f : X) :
    cliffordStarProjection hc hs E f = (E.restrictScalars ℝ).starProjection f := rfl

/-- **`P_E` is a projection operator** [BDS82, 7.13, pp. 37–38] for a closed submodule `E` (one
with an orthogonal projection) and a conjugate-symmetric product. -/
theorem isCliffordProjection_cliffordStarProjection
    [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
    (hc : IsCliffordInner c)
    (hs : ∀ f g, c g f = cliffordConj (c f g)) (E : Submodule (EuclideanCliffordAlgebra n) X)
    [(E.restrictScalars ℝ).HasOrthogonalProjection] :
    IsCliffordProjection c (cliffordStarProjection hc hs E) where
  idem f := by
    rw [cliffordStarProjection_apply, cliffordStarProjection_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ f)
  symm f f' := by
    rw [cliffordStarProjection_apply, cliffordStarProjection_apply]
    exact cliffordInner_starProjection hc hs E f f'

/-- The fixed points `E^P = {f : P f = f}` of `P`, a `Cl_{0,n}`-submodule [BDS82, 7.13, p. 38]. -/
def fixedSubmodule (P : X →ₗ[EuclideanCliffordAlgebra n] X) :
    Submodule (EuclideanCliffordAlgebra n) X :=
  LinearMap.ker (P - LinearMap.id)

omit [InnerProductSpace ℝ X] in
theorem mem_fixedSubmodule {P : X →ₗ[EuclideanCliffordAlgebra n] X} {f : X} :
    f ∈ fixedSubmodule P ↔ P f = f := by
  rw [fixedSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- **`E^P` is closed** [BDS82, 7.13, p. 38] for a projection operator `P`. -/
theorem isClosed_fixedSubmodule (hc : IsCliffordInner c) {P : X →ₗ[EuclideanCliffordAlgebra n] X}
    (hP : IsCliffordProjection c P) : IsClosed (fixedSubmodule P : Set X) := by
  have : (fixedSubmodule P : Set X) = {f | P f = f} := Set.ext fun f => mem_fixedSubmodule
  rw [this]
  exact isClosed_eq (hP.continuous hc) continuous_id

/-- **`(E^P)^⊥ = (1 − P) H`** [BDS82, 7.13, p. 38] for a projection operator `P`: `(h, f) = 0` for
every `h` with `P h = h` exactly when `f = g − P g` for some `g`. -/
theorem forall_cliffordInner_fixed_eq_zero_iff (hc : IsCliffordInner c)
    {P : X →ₗ[EuclideanCliffordAlgebra n] X} (hP : IsCliffordProjection c P) (f : X) :
    (∀ h ∈ fixedSubmodule P, c h f = 0) ↔ ∃ g, g - P g = f := by
  constructor
  · intro hf
    refine ⟨f, ?_⟩
    have h1 : inner ℝ (P f) f = (0 : ℝ) := by
      rw [← hc.trace_eq_inner, hf (P f) (mem_fixedSubmodule.mpr (hP.idem f)), map_zero]
    have h2 : inner ℝ (P f) (P f) = (0 : ℝ) := by rw [hP.inner_eq hc, hP.idem, real_inner_comm, h1]
    rw [inner_self_eq_zero.mp h2, sub_zero]
  · rintro ⟨g, rfl⟩ h hh
    refine cliffordInner_eq_zero_of_forall_inner_smul hc fun b => ?_
    have hb : P (b • h) = b • h := by rw [map_smul, mem_fixedSubmodule.mp hh]
    rw [inner_sub_right, ← hP.inner_eq hc, hb, sub_self]

/-- **Bessel's inequality for orthogonal projection operators** [BDS82, 7.13, p. 38], finite
sums: for mutually orthogonal projection operators `(P_j)`, `∑_{j ∈ s} ‖P_j f‖² ≤ ‖f‖²`. -/
theorem sum_norm_sq_le (hc : IsCliffordInner c) {ι : Type*}
    {P : ι → X →ₗ[EuclideanCliffordAlgebra n] X} (hP : ∀ j, IsCliffordProjection c (P j))
    (horth : ∀ i j, i ≠ j → ∀ f, P i (P j f) = 0) (s : Finset ι) (f : X) :
    ∑ j ∈ s, ‖P j f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  classical
  have hS : IsCliffordProjection c (∑ j ∈ s, P j) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun f => by simp, fun f f' => by
        simp only [Finset.sum_empty, LinearMap.zero_apply]
        rw [cliffordInner_zero_left hc, cliffordInner_zero_right hc]⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (hP a).add hc ih fun f => ?_
      rw [LinearMap.sum_apply, map_sum]
      exact Finset.sum_eq_zero fun j hj => horth a j (fun h => ha (h ▸ hj)) f
  have h := hS.norm_le hc f
  have hsq : ‖(∑ j ∈ s, P j) f‖ ^ 2 = ∑ j ∈ s, ‖P j f‖ ^ 2 := by
    rw [hS.norm_sq_eq_inner hc, LinearMap.sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun j _ => ((hP j).norm_sq_eq_inner hc f).symm
  rw [← hsq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **Bessel's inequality for orthogonal projection operators** [BDS82, 7.13, p. 38]: for mutually
orthogonal projection operators `(P_j)`, `∑_j ‖P_j f‖²` converges, to at most `‖f‖²`. The source
prints `<`, which fails for `f = 0`. -/
theorem tsum_norm_sq_le (hc : IsCliffordInner c) {ι : Type*}
    {P : ι → X →ₗ[EuclideanCliffordAlgebra n] X} (hP : ∀ j, IsCliffordProjection c (P j))
    (horth : ∀ i j, i ≠ j → ∀ f, P i (P j f) = 0) (f : X) :
    Summable (fun j => ‖P j f‖ ^ 2) ∧ ∑' j, ‖P j f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hnn : 0 ≤ fun j => ‖P j f‖ ^ 2 := fun j => sq_nonneg _
  have hle := sum_norm_sq_le hc hP horth (f := f)
  exact ⟨summable_of_sum_le hnn hle, Real.tsum_le_of_sum_le hnn hle⟩

end CliffordAnalysis
