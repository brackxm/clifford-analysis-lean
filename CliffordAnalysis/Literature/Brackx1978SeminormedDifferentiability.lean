/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Seminormed.SeminormedConvergence
public import ClassicalAnalysis.Seminormed.SeminormedDifferentiabilityIncomplete

/-!
# [Bra78s]: Differentiability and convergence for functions with values in a seminormed space

F. F. Brackx, "Differentiability and convergence for functions with values in a seminormed space,"
*Simon Stevin* 52, no. 1 (March 1978), 5–21 (Zbl 0379.46036); received November 1976.  Read from
the scan (17 printed pages, no text layer) as page images; cited by the printed pages, p. 5 the
first.

§1, pp. 5–6: the setting.  §2, pp. 6–10: Definitions 2.1–2.3, Lemmas 2.1–2.4, Theorem 2.1 with
Corollaries 1 and 2.  §3, pp. 11–14: Definitions 3.1–3.3, Lemmas 3.1–3.3, Theorem 3.1.  §4,
pp. 15–21: §4.1, Definition 4.1, Proposition 4.1, the quotients `g_{n,x₀}`, `g_{x₀}`, Theorem 4.1;
§4.2, Definition 4.2, Proposition 4.2 (Arzelà), Theorem 4.2.

The paper's setting: `f : Ω → E`, `Ω` an open non-void subset of a separable normed real space `V`,
`E` a real linear space with a system `P` of seminorms (filtering and separating), `L(V, E)` the
continuous linear operators with the seminorms `q_p(T) = sup_{‖x‖ = 1} p[T(x)]`.  The library's:
`V` a normed real space, `E` a real vector space with a family of seminorms
`p : SeminormFamily ℝ E ι` generating its topology (`WithSeminorms p`), `IsSeminormSystem p` where
the paper's filtering and
separating are used; `q_p = opSeminormFun (p i)`; functions are defined on all of `V`, only their
values on `Ω` entering.  Definition 2.1 is `HasSeminormDerivAt p Ω f D c` (`D` the derivative at
`c`), `SeminormDifferentiableAt`, `SeminormDifferentiableOn`, and `HasSeminormDerivOn p Ω f Df`
(`Df` the derivative in `Ω`); Definition 2.2 `IsUniformlyDifferentiableOn`, Definition 2.3
`IsUniformDifferentiabilityPoint`; the continuity of `D_f` at `x₀` for the `q_p` is
`OpSeminormContinuousWithinAt`; Definitions 3.1–3.3 `IsNonuniformDifferentiabilityPoint`,
`IsUniformDifferentiabilityPointOf`, `uniformDifferentiabilitySet` (`G_{p,α}(f)`); Definition 4.1
`ConvergesOnNeighbourhoods`, Definition 4.2 `ConvergesQuasiUniformlyOn`; `g_{n,x₀}`, `g_{x₀}` are
`remainderQuotient (F n) (D n) x₀`, `remainderQuotient f L x₀` (`ClassicalAnalysis/
SeminormedDifferentiability.lean`, `ClassicalAnalysis/Seminormed/SeminormedConvergence.lean`).

Where the formal statement departs from the paper:

* `V` need not be separable: no proof uses it (the paper's necessity proof of Theorem 2.1 invokes
  it for the Hahn–Banach functional, which exists without it); `Ω` need not be non-void;
* Lemma 2.2 and Lemma 2.4 state the differentiability of the real function `g` as mathlib's
  `HasFDerivAt`, which for the one seminorm `|·|` is Definition 2.1
  (`hasSeminormDerivAt_normSeminorm_iff`); Lemma 2.3 and Proposition 4.1 state continuity at `x₀`
  (Lemma 2.3, `Ω` open) and within `Ω` (Proposition 4.1, as its proof uses it);
* the limit of Lemma 2.1's proof is the one-sided `h → 0+`, the paper's `h = ‖x − c‖`;
* the sufficiency proof of Theorem 2.1 takes a compact neighbourhood `U'_{x₀}`, which an
  infinite-dimensional `V` does not have; the library compares the derivatives at two points
  whose remainder estimates hold with the same `ε`, `δ` (`seminorm_apply_sub_le_of_remainders`),
  which needs no compactness.  The necessity proof's mean value step is
  `seminorm_sub_sub_le_of_segment`, through a functional `T` with `T(e) = p(e)`, `|T| ≤ p` (`T`
  need not be continuous); Corollary 1 is stated without the compactness of `K`, unused;
* Lemma 3.1's `n ∈ ℕ` is `n > 0`, `1/n` being the paper's;
* Lemma 3.3 and Theorem 3.1 assume `V` a Baire space (e.g. complete): the printed Lemma 3.3 fails
  for the separable incomplete space of finitely supported sequences (`lemma_3_3_printed`), the
  proof's point `x* ∈ ⋂ B̄(xₙ, δₙ)` (p. 14) needing completeness.  The library's density proof
  applies the Baire theorem to the closed sets where the difference quotients of small steps stay
  within `α` of one another, not the paper's nested balls; Theorem 3.1 states "first category" as
  mathlib's `IsMeagre`;
* Definition 4.1's `δₙ` is positive (unstated in print); Definition 4.2 (ii) quantifies the unbound
  `ε` of the print (`for any ε > 0`), and its `sup_{x∈K} min_{1≤i≤k} p[f_{nᵢ}(x) − f(x)] < ε` is
  stated as `min_i … < ε` at every `x ∈ K` (the same condition when required for every `ε > 0`;
  the paper's own necessity proof derives the pointwise form);
* Theorem 4.1 is stated without its hypotheses that `F n → f` pointwise in `U_{x₀}` and that
  `lim D_{F n,x₀}` exists in `L(V, E)`: neither enters the proof, which needs only `g_{n,x₀}(x₀) =
  g_{x₀}(x₀) = 0`; `L` is any operator, and (i) reads `D_{f,x₀} = L`.  The proof's reference to
  "Proposition 3.1" (p. 18) is to Proposition 4.1;
* Proposition 4.2 is stated without `K ⊆ Ω`;
* Theorem 4.2 as printed fails in the direction (ii) ⇒ (i) (`theorem_4_2_printed`): quasi-uniform
  convergence on `K` sees `f` only on `K`.  It holds with differentiability relative to `K`
  (`theorem_4_2`), which is Definition 2.1 with `K` for `Ω` and differentiability in `Ω` at the
  interior points of `K`; the direction (i) ⇒ (ii) holds as printed (`theorem_4_2_i_imp_ii`).

Not restated: the definitions themselves, and the typographical slips of pp. 13–14 (`|u₂| = 1` for
`‖u₂‖ = 1`, the missing `<` in `0 < t_{2n} < t_{2n−1} min(t_{2n−2}, 1/n)`, "for any P").

Each declaration's docstring gives the page. This file is [Bra78s]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

open ClassicalAnalysis

namespace CliffordAnalysis.Bra78s

/-! ### §1 -/

/-- **[Bra78s, §1], p. 5**: a system of seminorms (filtering and separating) turns `E` into a
separated locally convex topological vector space. -/
theorem section_1_separated {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {p : SeminormFamily ℝ E ι} (hp : WithSeminorms p) (hP : IsSeminormSystem p) :
    T2Space E ∧ LocallyConvexSpace ℝ E := t2Space_and_locallyConvexSpace_of_separating hp hP.2

/-! The setting of the rest of the paper. -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {ι : Type*}
  {p : SeminormFamily ℝ E ι} {Ω : Set V} {f : V → E} {Df : V → V →L[ℝ] E}

/-- **[Bra78s, §1], p. 5**: each continuous real linear operator `T ∈ L(V, E)` is bounded. -/
theorem section_1_bounded (hp : WithSeminorms p) (T : V →L[ℝ] E) (i : ι) :
    ∃ C, 0 < C ∧ ∀ x, p i (T x) ≤ C * ‖x‖ :=
  exists_seminorm_apply_le (hp.continuous_seminorm i) T

/-- **[Bra78s, §1], p. 6**: `Q = {q_p : q_p(T) = sup_{‖x‖=1} p[T(x)], p ∈ P}` is a system of
seminorms on `L(V, E)`. -/
theorem section_1_system [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]
    (hp : WithSeminorms p) (hP : IsSeminormSystem p) :
    ∃ Q : SeminormFamily ℝ (V →L[ℝ] E) ι,
      (∀ i T, Q i T = opSeminormFun (p i) T) ∧ IsSeminormSystem Q :=
  ⟨_, fun _ _ => rfl, isSeminormSystem_opSeminorm hp hP⟩

/-! ### §2 -/

/-- **[Bra78s, Definition 2.1 (iii)], p. 6**: the value `D_{f,c}` of the derivative is unique. -/
theorem definition_2_1_iii (hP : IsSeminormSystem p) (hΩ : IsOpen Ω) {c : V} (hc : c ∈ Ω)
    {D D' : V →L[ℝ] E} (h : HasSeminormDerivAt p Ω f D c) (h' : HasSeminormDerivAt p Ω f D' c) :
    D = D' :=
  h.unique hP.2 hΩ hc h'

/-- **[Bra78s, Lemma 2.1], p. 7**: if `f` is differentiable in `Ω`, then for all `c ∈ Ω`, `D_{f,c}`
takes its values in the closure in `E` of the linear hull of `f(Ω)`. -/
theorem lemma_2_1 (hp : WithSeminorms p) (hΩ : IsOpen Ω) (hf : HasSeminormDerivOn p Ω f Df) :
    ∀ c ∈ Ω, range (Df c) ⊆ closure (Submodule.span ℝ (f '' Ω) : Set E) :=
  fun c hc => (hf c hc).range_subset_closure_span hp hΩ hc

/-- **[Bra78s, proof of Lemma 2.1], p. 7**: `D_{f,c}(u) = lim_{h→0} (f(c + hu) − f(c))/h`. -/
theorem lemma_2_1_limit (hp : WithSeminorms p) (hΩ : IsOpen Ω) {c : V} (hc : c ∈ Ω)
    {D : V →L[ℝ] E} (h : HasSeminormDerivAt p Ω f D c) (u : V) :
    Tendsto (fun h : ℝ => h⁻¹ • (f (c + h • u) - f c)) (𝓝[>] 0) (𝓝 (D u)) :=
  h.tendsto_slope hp hΩ hc u

/-- **[Bra78s, Lemma 2.2], p. 7**: for a fixed continuous linear functional `T ∈ E*`, if `f` is
differentiable in `Ω`, so is `g = T ∘ f`, and `D_{g,c} = D_{T∘f,c} = T ∘ D_{f,c}` for each
`c ∈ Ω`. -/
theorem lemma_2_2 (hp : WithSeminorms p) (hΩ : IsOpen Ω) (hf : HasSeminormDerivOn p Ω f Df)
    (T : E →L[ℝ] ℝ) : ∀ c ∈ Ω, HasFDerivAt (fun x => T (f x)) (T.comp (Df c)) c :=
  hf.hasFDerivAt_clm_comp hp hΩ T

/-- **[Bra78s, Lemma 2.3], p. 8**: if `f` is differentiable at `c ∈ Ω`, then `f` is continuous
at `c`. -/
theorem lemma_2_3 (hp : WithSeminorms p) (hΩ : IsOpen Ω) {c : V} (hc : c ∈ Ω) {D : V →L[ℝ] E}
    (h : HasSeminormDerivAt p Ω f D c) : ContinuousAt f c :=
  h.continuousAt hp hΩ hc

omit [TopologicalSpace E] in
/-- **[Bra78s, Lemma 2.4], p. 8**: if `g : V → ℝ` is differentiable in `Ω` and the segment `xy`
is contained in `Ω`, then `g(y) − g(x) = D_{g,x+θ(y−x)}(y − x)` with `0 < θ < 1`. -/
theorem lemma_2_4 {g : V → ℝ} {Dg : V → V →L[ℝ] ℝ} (hg : ∀ z ∈ Ω, HasFDerivAt g (Dg z) z)
    {x y : V} (hxy : segment ℝ x y ⊆ Ω) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, g y - g x = Dg (x + θ • (y - x)) (y - x) :=
  exists_eq_fderiv_apply_segment hg hxy

/-- **[Bra78s, proof of Theorem 2.1], pp. 8–9, (1)**: the mean value inequality for one
seminorm: `p[f(y) − f(x) − L(y − x)] ≤ C ‖y − x‖` when `p[(D_{f,z} − L)(v)] ≤ C ‖v‖` on the segment
`xy ⊆ Ω`. -/
theorem theorem_2_1_mean_value {x y : V} (i : ι)
    (hD : ∀ z ∈ segment ℝ x y, HasSeminormDerivAt p Ω f (Df z) z) (hxy : segment ℝ x y ⊆ Ω)
    (L : V →L[ℝ] E) {C : ℝ} (hC : ∀ z ∈ segment ℝ x y, ∀ v, p i (Df z v - L v) ≤ C * ‖v‖) :
    p i (f y - f x - L (y - x)) ≤ C * ‖y - x‖ :=
  seminorm_sub_sub_le_of_segment i hD hxy L hC

/-- **[Bra78s, Theorem 2.1], p. 8**: let `f` be differentiable in `Ω` and `x₀ ∈ Ω`; the derivative
`D_f` of `f` in `Ω` is continuous at `x₀` iff `x₀` is a point of uniform differentiability
of `f`. -/
theorem theorem_2_1 [IsTopologicalAddGroup E] (hp : WithSeminorms p) (hΩ : IsOpen Ω)
    (hf : HasSeminormDerivOn p Ω f Df) {x₀ : V} (hx₀ : x₀ ∈ Ω) :
    OpSeminormContinuousWithinAt p Df Ω x₀ ↔ IsUniformDifferentiabilityPoint p Ω f Df x₀ :=
  opSeminormContinuousWithinAt_iff_isUniformDifferentiabilityPoint hp hΩ hf hx₀

/-- **[Bra78s, Theorem 2.1, Corollary 1], p. 10**: if `f` is uniformly differentiable in `K`, the
restriction of `D_f` to `K` is continuous. -/
theorem theorem_2_1_corollary_1 [IsTopologicalAddGroup E] (hΩ : IsOpen Ω) {K : Set V}
    (hKΩ : K ⊆ Ω) (h : IsUniformlyDifferentiableOn p Ω f Df K) :
    ∀ x₀ ∈ K, OpSeminormContinuousWithinAt p Df K x₀ :=
  fun _ hx₀ => h.opSeminormContinuousWithinAt hΩ hKΩ hx₀

/-- **[Bra78s, Theorem 2.1, Corollary 2], p. 10**: if `D_f` is continuous in the compact set `K`,
then `f` is uniformly differentiable there. -/
theorem theorem_2_1_corollary_2 [IsTopologicalAddGroup E] (hp : WithSeminorms p)
    (hΩ : IsOpen Ω) {K : Set V} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hf : HasSeminormDerivOn p Ω f Df) (h : ∀ x ∈ K, OpSeminormContinuousWithinAt p Df Ω x) :
    IsUniformlyDifferentiableOn p Ω f Df K :=
  isUniformlyDifferentiableOn_of_opSeminormContinuousWithinAt hp hΩ hK hKΩ hf h

/-! ### §3 -/

/-- **[Bra78s, Lemma 3.1], p. 11**: `x₀ ∈ Ω` is a point of uniform differentiability of `f` iff
`x₀ ∈ ⋂_{p∈P} ⋂_{n∈ℕ} G_{p,1/n}(f)`. -/
theorem lemma_3_1 {x₀ : V} (hx₀ : x₀ ∈ Ω) :
    IsUniformDifferentiabilityPoint p Ω f Df x₀ ↔
      x₀ ∈ ⋂ i, ⋂ (n : ℕ) (_ : 0 < n), uniformDifferentiabilitySet p Ω f Df i (1 / n) :=
  isUniformDifferentiabilityPoint_iff_mem_iInter hx₀

/-- **[Bra78s, Lemma 3.2], pp. 11–12**: the derivative `D_f` is discontinuous at `x₀ ∈ Ω` iff `x₀`
is a point of nonuniform differentiability of `f`. -/
theorem lemma_3_2 [IsTopologicalAddGroup E] (hp : WithSeminorms p) (hΩ : IsOpen Ω)
    (hf : HasSeminormDerivOn p Ω f Df) {x₀ : V} (hx₀ : x₀ ∈ Ω) :
    ¬ OpSeminormContinuousWithinAt p Df Ω x₀ ↔ IsNonuniformDifferentiabilityPoint p Ω f Df x₀ :=
  not_opSeminormContinuousWithinAt_iff hp hΩ hf hx₀

/-- **[Bra78s, Lemma 3.3], p. 12**, for `V` a Baire space: for each `p ∈ P` and `α > 0`, the set
`G_{p,α}(f)` is open and dense in `Ω`. -/
theorem lemma_3_3 [BaireSpace V] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (hp : WithSeminorms p) (hΩ : IsOpen Ω) (hf : HasSeminormDerivOn p Ω f Df) (i : ι) {α : ℝ}
    (hα : 0 < α) :
    IsOpen (uniformDifferentiabilitySet p Ω f Df i α) ∧
      Ω ⊆ closure (uniformDifferentiabilitySet p Ω f Df i α) :=
  ⟨isOpen_uniformDifferentiabilitySet i α, subset_closure_uniformDifferentiabilitySet hp hΩ hf i hα⟩

/-- **[Bra78s, Lemma 3.3], p. 12, as printed**, for a separable normed space `V`, fails: on the
separable incomplete space `finiteSupportSeq` of finitely supported sequences (`ℓ²` norm), the
function `oscSum x = ∑ xₖ² sin(1/xₖ)` is differentiable in `Ω = V` and `G_{‖·‖,1/2}(oscSum)` is
empty. -/
theorem lemma_3_3_printed :
    ¬ ∀ (Ω : Set finiteSupportSeq) (f : finiteSupportSeq → ℝ)
        (Df : finiteSupportSeq → finiteSupportSeq →L[ℝ] ℝ), IsOpen Ω →
      HasSeminormDerivOn (fun _ : Unit => normSeminorm ℝ ℝ) Ω f Df →
      ∀ (i : Unit) (α : ℝ), 0 < α →
        IsOpen (uniformDifferentiabilitySet (fun _ : Unit => normSeminorm ℝ ℝ) Ω f Df i α) ∧
          Ω ⊆ closure (uniformDifferentiabilitySet (fun _ : Unit => normSeminorm ℝ ℝ) Ω f Df i
            α) :=
  not_forall_isOpen_and_subset_closure_uniformDifferentiabilitySet_printed

/-- **[Bra78s, Theorem 3.1], p. 14**, for `V` a Baire space: if `E` is provided with a countable
system of seminorms and `f` is differentiable in `Ω`, then the set `F` of points of discontinuity
of `D_f` in `Ω` is of first category (meagre). -/
theorem theorem_3_1 [Countable ι] [BaireSpace V] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (hp : WithSeminorms p) (hΩ : IsOpen Ω) (hf : HasSeminormDerivOn p Ω f Df) :
    IsMeagre {x | x ∈ Ω ∧ ¬ OpSeminormContinuousWithinAt p Df Ω x} :=
  isMeagre_setOf_not_opSeminormContinuousWithinAt hp hΩ hf

/-! ### §4 -/

omit [NormedSpace ℝ V] in
/-- **[Bra78s, Proposition 4.1], p. 15**: if `F n → f` pointwise at `x₀` and all `F n` are
continuous at `x₀`, then `f` is continuous at `x₀` iff `(F n)` converges to `f` on `W(x₀)`. -/
theorem proposition_4_1 (hp : WithSeminorms p) {F : ℕ → V → E} {x₀ : V}
    (hpt : Tendsto (fun n => F n x₀) atTop (𝓝 (f x₀)))
    (hF : ∀ n, ContinuousWithinAt (F n) Ω x₀) :
    ContinuousWithinAt f Ω x₀ ↔ ConvergesOnNeighbourhoods p Ω F f x₀ :=
  continuousWithinAt_iff_convergesOnNeighbourhoods hp hpt hF

/-- **[Bra78s, §4.1], p. 17**: `g_{x₀}(x₀) = 0`. -/
theorem section_4_1_self (D : V →L[ℝ] E) (x₀ : V) : remainderQuotient f D x₀ x₀ = 0 :=
  remainderQuotient_self f D x₀

/-- **[Bra78s, proof of Theorem 4.1], pp. 17–18**: `f` is differentiable at `x₀` with
`D_{f,x₀} = D` iff `g_{x₀}` is continuous at `x₀`. -/
theorem theorem_4_1_continuity (hp : WithSeminorms p) {D : V →L[ℝ] E} {x₀ : V} :
    HasSeminormDerivAt p Ω f D x₀ ↔ ContinuousWithinAt (remainderQuotient f D x₀) Ω x₀ :=
  hasSeminormDerivAt_iff_continuousWithinAt_remainderQuotient hp

/-- **[Bra78s, Theorem 4.1], p. 17**: if each `F n` is differentiable at `x₀`, then (i) `f` is
differentiable at `x₀` with `D_{f,x₀} = L` iff (ii) `(g_{n,x₀})` converges to `g_{x₀}` on the
family of neighbourhoods `W(x₀)`. -/
theorem theorem_4_1 (hp : WithSeminorms p) {F : ℕ → V → E} {D : ℕ → V →L[ℝ] E}
    {L : V →L[ℝ] E} {x₀ : V} (hF : ∀ n, HasSeminormDerivAt p Ω (F n) (D n) x₀) :
    HasSeminormDerivAt p Ω f L x₀ ↔ ConvergesOnNeighbourhoods p Ω
      (fun n => remainderQuotient (F n) (D n) x₀) (remainderQuotient f L x₀) x₀ :=
  hasSeminormDerivAt_iff_convergesOnNeighbourhoods_remainderQuotient hp hF

omit [NormedSpace ℝ V] in
/-- **[Bra78s, Proposition 4.2] (Arzelà), p. 19**: for functions `F n` continuous in the compact
set `K` and converging pointwise to `f` in `K`, `f` is continuous in `K` iff the sequence converges
quasi-uniformly on `K` to `f`. -/
theorem proposition_4_2 [IsTopologicalAddGroup E] (hp : WithSeminorms p) {F : ℕ → V → E}
    {K : Set V} (hK : IsCompact K) (hF : ∀ n, ContinuousOn (F n) K)
    (hpt : ∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ContinuousOn f K ↔ ConvergesQuasiUniformlyOn p F f K :=
  continuousOn_iff_convergesQuasiUniformlyOn hp hK hF hpt

/-- **[Bra78s, Theorem 4.2], p. 21**, with differentiability relative to `K`: for `F n → f`
pointwise in the compact `K`, each `F n` differentiable in `K` and `lim D_{F n,x} = L x` in
`L(V, E)` for all `x ∈ K`, (i) `f` is differentiable relative to `K` at every `x ∈ K` with
`D_{f,x} = L x` iff (ii) `(g_{n,x₀})` converges quasi-uniformly on `K` to `g_{x₀}` for all
`x₀ ∈ K`. -/
theorem theorem_4_2 [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (hp : WithSeminorms p)
    {K : Set V} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {F : ℕ → V → E} {D : ℕ → V → V →L[ℝ] E}
    {L : V → V →L[ℝ] E} (hF : ∀ n, ∀ x ∈ K, HasSeminormDerivAt p Ω (F n) (D n x) x)
    (hpt : ∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hL : ∀ x ∈ K, ∀ i, Tendsto (fun n => opSeminormFun (p i) (D n x - L x)) atTop (𝓝 0)) :
    (∀ x ∈ K, HasSeminormDerivAt p K f (L x) x) ↔
      ∀ x₀ ∈ K, ConvergesQuasiUniformlyOn p (fun n => remainderQuotient (F n) (D n x₀) x₀)
        (remainderQuotient f (L x₀) x₀) K :=
  hasSeminormDerivAt_iff_convergesQuasiUniformlyOn hp hK (fun n x hx => (hF n x hx).mono hKΩ)
    hpt hL

/-- **[Bra78s, Theorem 4.2], (i) ⇒ (ii), p. 21**, as printed: if `f` is differentiable in `K`
with `D_{f,x} = lim D_{F n,x}`, the sequences `(g_{n,x₀})` converge quasi-uniformly on `K` to
`g_{x₀}`. -/
theorem theorem_4_2_i_imp_ii [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (hp : WithSeminorms p) {K : Set V} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {F : ℕ → V → E}
    {D : ℕ → V → V →L[ℝ] E} {L : V → V →L[ℝ] E}
    (hF : ∀ n, ∀ x ∈ K, HasSeminormDerivAt p Ω (F n) (D n x) x)
    (hpt : ∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hL : ∀ x ∈ K, ∀ i, Tendsto (fun n => opSeminormFun (p i) (D n x - L x)) atTop (𝓝 0))
    (hf : ∀ x ∈ K, HasSeminormDerivAt p Ω f (L x) x) :
    ∀ x₀ ∈ K, ConvergesQuasiUniformlyOn p (fun n => remainderQuotient (F n) (D n x₀) x₀)
      (remainderQuotient f (L x₀) x₀) K :=
  convergesQuasiUniformlyOn_of_hasSeminormDerivAt hp hK hKΩ hF hpt hL hf

/-- **[Bra78s, Theorem 4.2], p. 21, as printed**: the equivalence of (i), differentiability in
`K` (relative to `Ω`), and (ii) fails at `V = E = ℝ`, `Ω = ℝ`, `K = {0}`, `F n = 0`, `f = |·|`:
(ii) holds trivially on `{0}` but `|·|` is not differentiable at `0`. -/
theorem theorem_4_2_printed :
    ¬ ∀ (Ω K : Set ℝ) (F : ℕ → ℝ → ℝ) (D : ℕ → ℝ → ℝ →L[ℝ] ℝ) (f : ℝ → ℝ)
        (L : ℝ → ℝ →L[ℝ] ℝ), IsOpen Ω → IsCompact K → K ⊆ Ω →
      (∀ n, ∀ x ∈ K, HasSeminormDerivAt (fun _ : Unit => normSeminorm ℝ ℝ) Ω (F n) (D n x) x) →
      (∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
      (∀ x ∈ K, ∀ i, Tendsto (fun n => opSeminormFun ((fun _ : Unit => normSeminorm ℝ ℝ) i)
        (D n x - L x)) atTop (𝓝 0)) →
      ((∀ x ∈ K, HasSeminormDerivAt (fun _ : Unit => normSeminorm ℝ ℝ) Ω f (L x) x) ↔
        ∀ x₀ ∈ K, ConvergesQuasiUniformlyOn (fun _ : Unit => normSeminorm ℝ ℝ)
          (fun n => remainderQuotient (F n) (D n x₀) x₀) (remainderQuotient f (L x₀) x₀) K) :=
  not_forall_hasSeminormDerivAt_iff_convergesQuasiUniformlyOn_printed

end CliffordAnalysis.Bra78s
