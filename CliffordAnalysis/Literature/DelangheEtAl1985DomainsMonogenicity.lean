/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKMonogenicTubeDomains

/-!
# [DBP]: On domains of monogenicity in Clifford analysis

R. Delanghe, F. Brackx and W. Pincket, "On domains of monogenicity in Clifford analysis," in
Z. Frolík, V. Souček and J. Vinárek (eds.), *Proceedings of the Winter School "Geometry and
Physics"*, Rendiconti del Circolo Matematico di Palermo, Serie II, Supplemento 9, 1985, 53–60,
http://dml.cz/dmlcz/701389; read in full from the DML-CZ scan (8 pp. of the volume and a cover page,
with a text layer).

The paper's numbered results, each stated as the paper states it and proved by one declaration of
the library: domains of monogenicity and their weak form (Definitions 2.1), every domain is one
(Theorem 2.2) and the two notions coincide (§2, Remark); the `F`-convex hulls (Definition 3.1,
Proposition 3.2), monogenic convexity (Definition 3.3) and Theorem 3.4, every domain is
monogenically convex (`FunctionTheory/CK/CKMonogenicDomains.lean`); (weak) monogenic existence
domains (Definition 4.1), §4 Remarks (ii) and Proposition 4.2 (the same file); the family `₂M(Ω)`
(Definition 4.3) and its members listed after it — `f e₀ + g eᵢ`, `f e₀ + g eᵢeⱼ`, the `ξᵢ`, and
for `Cl_{0,1} = ℂ` all monogenic functions (`FunctionTheory/CK/CKMonogenicComplexLines.lean`);
Theorem 4.4, Proposition 4.5, Theorem 4.6 and the final Remark, the larger family of functions with
infinitely many monogenic powers (`FunctionTheory/CK/CKMonogenicExistenceDomains.lean`); and
Examples (i) and (ii), the tubes over a coordinate plane and the gap series `∑ p(x)^{α!}`
(`FunctionTheory/CK/CKMonogenicTubeDomains.lean`,
`ClassicalAnalysis/SpecialFunctions/FactorialGapSeries.lean`).

Where the formal statement departs from the paper:

* `ℝ^{m+1}` is `ℝ^{n+1}` with `Cl_{0,n}`, `m = n ≥ 1`; "monogenic" is left monogenic, `C¹` with
  `D f = ∂₀ f + ∑ eᵢ ∂ᵢ f = 0` (`IsCKMonogenicOn`); `|·|₀ = ‖CliffordSelf.ofCl ·‖` and
  `|·| = 2^{−n/2}|·|₀` (`ckUnitNorm`), the Euclidean norm of the coordinates, for which the
  examples after Definition 4.3 hold;
* a domain is an open connected set; Theorems 2.2, 3.4, 4.4, 4.6, Proposition 4.2 and Example (i)
  are stated for open sets, connectedness being used only in the remarks (a domain of monogenicity
  is a weak one, a monogenic existence domain a weak one);
* Definitions 2.1 (ii) and 4.1 (ii): "`∅ ≠ U₂ ⊂ Ω ∩ U₁ ⊊ U₁`" is `U₂` nonempty (it is a domain),
  `U₂ ⊆ Ω ∩ U₁` and `Ω ∩ U₁ ≠ U₁`; Definition 4.1 (iii) ("a (weak) monogenic domain", read "a
  (weak) monogenic existence domain") is the existential form of Theorem 4.6 and Example (i);
* Theorem 2.2: the paper's proof takes `c ∈ Γ ∩ ∂Ω` on a polygonal line `Γ ⊆ U₁` and lets
  `x → c` along `Γ ∩ Ω`, where `f̂ = g` holds only on the component `U₁'` of `U₁ ∩ Ω` through
  `U₂`; here `c` is a point of `U₁ ∩ ∂Ω` in the closure of that component, and `x → c` inside it;
* Definition 3.1: the hull is defined for any family `F` (`familyConvexHull`, the supremum taken in
  `ℝ≥0∞`); its boundedness, for a family containing the `ξᵢ`, is
  `isBounded_familyConvexHull_of_ckFueterZ_mem`; Proposition 3.2 (i) "relatively closed" is
  `K̂_F = Ω ∩ C` with `C` closed;
* Proposition 4.2: "the domain `Ω` is locally connected" is read as locally connected **at the
  boundary** (`ClassicalAnalysis.IsLocallyConnectedAtFrontier`), as for [BPdom, Remark 4.2]: every
  open subset of `ℝ^{n+1}` is locally connected, so the hypothesis as printed is vacuous; a
  departure, not an erratum (the paper gives no proof);
* Definition 4.3 (iii): `n ∈ ℕ` includes `0`, `f^{2⁰} = f`;
* after Definition 4.3: "in the complex case this family consists of all holomorphic functions" is
  stated for `n = 1`, `Cl_{0,1} = ℂ`, where the left monogenic functions are the holomorphic
  functions of `x₀ + x₁e₁`;
* Theorem 4.4: "`x ∈ Ω` with rational coordinates" is `x ∈ ratPoints (n + 1)`, `d(x, ∂Ω)` the
  Euclidean distance (`euclideanBoundaryDist`), "`F` unbounded on the sequence" `|F(x^{(ν)})|₀`
  unbounded; the paper's choice of exponents `a_v` and weights `1/v²` is replaced by a choice of
  the powers and the weights `2^{−j}`, and the theorem is proved for every family of the final
  Remark (`exists_isCKMonogenicOn_unbounded`);
* Theorem 4.6: proved for a `₂M(Ω)`-convex open `Ω` (and `Ω = ℝ^{n+1}`, where any function
  does); the paper's "in the same way as for Theorem 2.2" is the argument of Theorem 2.2 with a
  ball `B̊(w, d(w, ∂Ω))` about a rational point `w` in place of the kernel's pole;
* Example (i): "a domain `ω` in a co-ordinate plane" is an open `D ⊆ ℂ`, the plane of the
  coordinates `x_a`, `x_b`, `a < b`, identified with `ℂ` by `x_a + i x_b`; the proof uses the
  functions `1/(x_a + i x_b − c)`, `c ∉ D`, of `₂M(Ω)` in place of the holomorphic hull of the
  projection of `K`;
* Example (ii): `p(x) = ξ₁ + ⋯ + ξ_n`, `F(x) = ∑_{α ≥ 0} p(x)^{α!}` summed in coordinates
  (`ckFactorialGapSum`); "converges normally in `Ω`" is a summable bound of the terms on each
  compact subset of `Ω`, "becomes unbounded on `∂Ω`" is `lim sup_{x → η, x ∈ Ω} |F(x)|₀ = +∞` at
  every `η ∈ ∂Ω`, as in Proposition 4.5;
* final Remark: "any larger family" is any family `𝓕` of monogenic functions each with infinitely
  many monogenic powers `f^α`, `|f^α| = |f|^α` (`ckPowerMonogenicFamily`), which contains `₂M(Ω)`;
* not stated: the classical facts recalled in §1 (Hartogs's extension theorem and the
  characterization of the domains of holomorphy in `ℂⁿ`), which are background, and the Remark
  after Theorem 2.2, which states an expectation about domains of biregularity ([BPdom]).

Each declaration's docstring gives the page. This file is [DBP]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ENNReal

open ClassicalAnalysis

namespace CliffordAnalysis.DBP

/-! ## §2: domains of monogenicity -/

/-- **[DBP, Definitions 2.1 (i)], p. 54**: `Ω` is a weak domain of monogenicity iff for each domain
`Ω' ⊋ Ω` some monogenic function in `Ω` is not the restriction to `Ω` of a monogenic function in
`Ω'`. -/
theorem definitions_2_1_i {n : ℕ} (Ω : Set (EuclideanPoint (n + 1))) :
    IsCKWeakDomainOfMonogenicity Ω ↔
      ∀ Ω' : Set (EuclideanPoint (n + 1)), IsOpen Ω' → IsConnected Ω' → Ω ⊂ Ω' →
        ∃ f, IsCKMonogenicOn Ω f ∧ ∀ F, IsCKMonogenicOn Ω' F → ¬ EqOn F f Ω :=
  Iff.rfl

/-- **[DBP, Definitions 2.1 (ii)], p. 54**: `Ω` is a domain of monogenicity iff there are no
domains `U₁`, `U₂` with (a) `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` and (b) for each monogenic `f` in `Ω` a
monogenic `f̂` in `U₁` with `f = f̂` on `U₂`. -/
theorem definitions_2_1_ii {n : ℕ} (Ω : Set (EuclideanPoint (n + 1))) :
    IsCKDomainOfMonogenicity Ω ↔ ¬ ∃ U₁ U₂ : Set (EuclideanPoint (n + 1)),
      IsOpen U₁ ∧ IsConnected U₁ ∧ IsOpen U₂ ∧ IsConnected U₂ ∧ U₂ ⊆ Ω ∩ U₁ ∧ Ω ∩ U₁ ≠ U₁ ∧
        ∀ f, IsCKMonogenicOn Ω f → ∃ F, IsCKMonogenicOn U₁ F ∧ EqOn F f U₂ :=
  Iff.rfl

/-- **[DBP, §2, Remark], p. 54**: any domain of monogenicity is also a weak domain of
monogenicity. -/
theorem remark_2_isWeak {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (h : IsCKDomainOfMonogenicity Ω) : IsCKWeakDomainOfMonogenicity Ω :=
  h.isCKWeakDomainOfMonogenicity hΩo hΩc

/-- **[DBP, Theorem 2.2], p. 54**: every domain in `ℝ^{m+1}` is a domain of monogenicity. -/
theorem theorem_2_2 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) :
    IsCKDomainOfMonogenicity Ω :=
  isCKDomainOfMonogenicity hn hΩ

/-- **[DBP, §2, Remark], p. 54**: both notions coincide, as a consequence of Theorem 2.2. -/
theorem remark_2_iff {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) : IsCKDomainOfMonogenicity Ω ↔ IsCKWeakDomainOfMonogenicity Ω :=
  isCKDomainOfMonogenicity_iff_isCKWeakDomainOfMonogenicity hn hΩo hΩc

/-! ## §3: monogenic convexity -/

/-- **[DBP, Definition 3.1], p. 55**: the `F`-convex hull
`K̂_F = {x ∈ Ω : |f(x)|₀ ≤ sup_{u ∈ K} |f(u)|₀ for all f ∈ F}`. -/
theorem definition_3_1 {n : ℕ} (Ω : Set (EuclideanPoint (n + 1)))
    (F : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n))
    (K : Set (EuclideanPoint (n + 1))) (x : EuclideanPoint (n + 1)) :
    x ∈ familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F) K ↔ x ∈ Ω ∧
      ∀ φ ∈ (fun f y => CliffordSelf.ofCl (f y)) '' F,
        (‖φ x‖₊ : ℝ≥0∞) ≤ ⨆ u ∈ K, (‖φ u‖₊ : ℝ≥0∞) :=
  Iff.rfl

/-- **[DBP, Definition 3.1], p. 55**: for `F = M(Ω)`, the monogenic hull `K̂_Ω`. -/
theorem definition_3_1_monogenic {n : ℕ} (Ω K : Set (EuclideanPoint (n + 1))) :
    ckMonogenicHull Ω K =
      familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' {f | IsCKMonogenicOn Ω f}) K :=
  rfl

/-- **[DBP, Proposition 3.2 (i)], p. 55**: for a family `F` of left monogenic functions in `Ω`,
`K̂_F` is relatively closed in `Ω`. -/
theorem proposition_3_2_i {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (hF : ∀ f ∈ F, IsCKMonogenicOn Ω f) (K : Set (EuclideanPoint (n + 1))) :
    ∃ C, IsClosed C ∧ familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F) K = Ω ∩ C :=
  exists_isClosed_familyConvexHull_eq_inter_of_continuousOn hΩ
    (by rintro _ ⟨f, hf, rfl⟩; exact (hF f hf).continuousOn_ofCl) K

/-- **[DBP, Proposition 3.2 (ii)], p. 55**: `K ⊆ K̂_F` and `sup_K |f|₀ = sup_{K̂_F} |f|₀` for all
`f ∈ F`. -/
theorem proposition_3_2_ii {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    (F : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n))
    {K : Set (EuclideanPoint (n + 1))} (hK : K ⊆ Ω) :
    K ⊆ familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F) K ∧
      ∀ φ ∈ (fun f y => CliffordSelf.ofCl (f y)) '' F, ⨆ x ∈ K, (‖φ x‖₊ : ℝ≥0∞) =
        ⨆ x ∈ familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F) K, (‖φ x‖₊ : ℝ≥0∞) :=
  ⟨subset_familyConvexHull _ hK, fun _ hφ => (iSup_familyConvexHull hK hφ).symm⟩

/-- **[DBP, Proposition 3.2 (iii)], p. 55**: if `F₁ ⊆ F₂` then `K̂_{F₂} ⊆ K̂_{F₁}`. -/
theorem proposition_3_2_iii {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    {F₁ F₂ : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)} (h : F₁ ⊆ F₂)
    (K : Set (EuclideanPoint (n + 1))) :
    familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F₂) K ⊆
      familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F₁) K :=
  familyConvexHull_anti (image_mono h) K

/-- **[DBP, Definition 3.3], p. 55**: `Ω` is monogenically convex iff for each compact `K ⊆ Ω`
the monogenic hull `K̂_Ω` is compact. -/
theorem definition_3_3 {n : ℕ} (Ω : Set (EuclideanPoint (n + 1))) :
    IsCKMonogenicallyConvex Ω ↔ ∀ K ⊆ Ω, IsCompact K → IsCompact (ckMonogenicHull Ω K) :=
  Iff.rfl

/-- **[DBP, Theorem 3.4], p. 55**: every domain in `ℝ^{m+1}` is monogenically convex. -/
theorem theorem_3_4 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) :
    IsCKMonogenicallyConvex Ω :=
  isCKMonogenicallyConvex hn hΩ

/-! ## §4: monogenic existence domains -/

/-- **[DBP, Definition 4.1 (i)], p. 56**: `Ω` is a weak monogenic existence domain for `f` iff for
each monogenic `F` in a domain `Ω' ⊋ Ω`, `F|_Ω ≠ f`. -/
theorem definition_4_1_i {n : ℕ} (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    IsCKWeakMonogenicExistenceDomain Ω f ↔
      ∀ Ω' : Set (EuclideanPoint (n + 1)), IsOpen Ω' → IsConnected Ω' → Ω ⊂ Ω' →
        ∀ F, IsCKMonogenicOn Ω' F → ¬ EqOn F f Ω :=
  Iff.rfl

/-- **[DBP, Definition 4.1 (ii)], p. 56**: `Ω` is a monogenic existence domain for `f` iff for each
pair of domains `U₁`, `U₂` with `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` and each monogenic `F` in `U₁`,
`F|_{U₂} ≠ f|_{U₂}`. -/
theorem definition_4_1_ii {n : ℕ} (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    IsCKMonogenicExistenceDomain Ω f ↔
      ∀ U₁ U₂ : Set (EuclideanPoint (n + 1)), IsOpen U₁ → IsConnected U₁ → IsOpen U₂ →
        IsConnected U₂ → U₂ ⊆ Ω ∩ U₁ → Ω ∩ U₁ ≠ U₁ → ∀ F, IsCKMonogenicOn U₁ F → ¬ EqOn F f U₂ :=
  Iff.rfl

/-- **[DBP, §4, Remarks (ii)], p. 56**: a monogenic existence domain is also a domain of
monogenicity. -/
theorem remarks_4_ii_domain {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f)
    (h : IsCKMonogenicExistenceDomain Ω f) : IsCKDomainOfMonogenicity Ω :=
  h.isCKDomainOfMonogenicity hf

/-- **[DBP, §4, Remarks (ii)], p. 56**: a weak monogenic existence domain is also a weak domain of
monogenicity. -/
theorem remarks_4_ii_weakDomain {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f)
    (h : IsCKWeakMonogenicExistenceDomain Ω f) : IsCKWeakDomainOfMonogenicity Ω :=
  h.isCKWeakDomainOfMonogenicity hf

/-- **[DBP, §4, Remarks (ii)], p. 56**: a monogenic existence domain is also a weak monogenic
existence domain. -/
theorem remarks_4_ii_weak {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h : IsCKMonogenicExistenceDomain Ω f) : IsCKWeakMonogenicExistenceDomain Ω f :=
  h.isCKWeakMonogenicExistenceDomain hΩo hΩc

/-- **[DBP, Proposition 4.2], p. 56**: if the domain `Ω` is locally connected (here: at the
boundary), then for a monogenic function `f` in `Ω`: `Ω` is a monogenic existence domain for `f`
iff it is a weak monogenic existence domain for `f`. -/
theorem proposition_4_2 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hloc : IsLocallyConnectedAtFrontier Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f) :
    IsCKMonogenicExistenceDomain Ω f ↔ IsCKWeakMonogenicExistenceDomain Ω f :=
  isCKMonogenicExistenceDomain_iff_isCKWeakMonogenicExistenceDomain hn hΩo hΩc hloc hf

/-- **[DBP, Definition 4.3], p. 57**: `f ∈ ₂M(Ω)` iff (i) `f` is left monogenic in `Ω`;
(ii) `|f·f| = |f|²`, with `|f| = 2^{−n/2}|f|₀`; (iii) all the functions `f^{2ⁿ}`, `n ∈ ℕ`,
satisfy (i) and (ii). -/
theorem definition_4_3 {n : ℕ} (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    f ∈ ckSquareMonogenicFamily Ω ↔ ∀ k : ℕ, IsCKMonogenicOn Ω (f ^ 2 ^ k) ∧ ∀ x ∈ Ω,
      (2 : ℝ) ^ (-(n : ℝ) / 2) * ‖CliffordSelf.ofCl ((f ^ 2 ^ k) x * (f ^ 2 ^ k) x)‖ =
        ((2 : ℝ) ^ (-(n : ℝ) / 2) * ‖CliffordSelf.ofCl ((f ^ 2 ^ k) x)‖) ^ 2 :=
  Iff.rfl

/-- **[DBP, §4, after Definition 4.3], p. 57**: any monogenic function in `Ω` of the form
`f(x) e₀ + g(x) eᵢ` (`0 < i ≤ m`), `f` and `g` real-valued, belongs to `₂M(Ω)`. -/
theorem paragraph_4_3_generator {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (i : Fin n) {f g : EuclideanPoint (n + 1) → ℝ}
    (hm : IsCKMonogenicOn Ω fun x => algebraMap ℝ _ (f x) + g x • euclideanCliffordGenerator i) :
    (fun x => algebraMap ℝ _ (f x) + g x • euclideanCliffordGenerator i) ∈
      ckSquareMonogenicFamily Ω :=
  mem_ckSquareMonogenicFamily_generator hΩ i hm

/-- **[DBP, §4, after Definition 4.3], p. 57**: any monogenic function in `Ω` of the form
`f(x) e₀ + g(x) eᵢeⱼ` (`0 < i < j ≤ m`), `f` and `g` real-valued, belongs to `₂M(Ω)`. -/
theorem paragraph_4_3_bivector {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {i j : Fin n} (hij : i < j) {f g : EuclideanPoint (n + 1) → ℝ}
    (hm : IsCKMonogenicOn Ω fun x => algebraMap ℝ _ (f x) +
      g x • (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) :
    (fun x => algebraMap ℝ _ (f x) +
      g x • (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) ∈
      ckSquareMonogenicFamily Ω :=
  mem_ckSquareMonogenicFamily_bivector hΩ hij.ne hm

/-- **[DBP, §4, after Definition 4.3], p. 57**: the hypercomplex variables `ξᵢ = xᵢe₀ − x₀eᵢ`
(`1 ≤ i ≤ m`) all belong to `₂M(Ω)`. -/
theorem paragraph_4_3_hypercomplex {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (i : Fin n) : ckFueterZ i ∈ ckSquareMonogenicFamily Ω :=
  ckFueterZ_mem_ckSquareMonogenicFamily hΩ i

/-- **[DBP, §4, after Definition 4.3], p. 57**: in the complex case (`Cl_{0,1} = ℂ`) the family
`₂M(Ω)` consists of all holomorphic (left monogenic) functions in `Ω`. -/
theorem paragraph_4_3_complex {Ω : Set (EuclideanPoint 2)} (hΩ : IsOpen Ω) :
    ckSquareMonogenicFamily (n := 1) Ω = {f | IsCKMonogenicOn Ω f} :=
  ckSquareMonogenicFamily_eq_of_one hΩ

/-- **[DBP, Theorem 4.4], p. 57**: let `Ω ≠ ℝ^{m+1}` be `₂M(Ω)`-convex. Then there exists a
monogenic function `F` in `Ω` such that for each point `x ∈ Ω` with rational coordinates there
exists a sequence `(x^{(ν)})` in `B̊(x, d(x, ∂Ω))` on which `F` is unbounded. -/
theorem theorem_4_4 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩ : Ω ≠ univ) (h : IsCKSquareMonogenicConvex Ω) :
    ∃ F, IsCKMonogenicOn Ω F ∧ ∀ x ∈ Ω, x ∈ ratPoints (n + 1) →
      ∃ u : ℕ → EuclideanPoint (n + 1), (∀ ν, u ν ∈ euclideanBall x (euclideanBoundaryDist Ω x)) ∧
        ¬ BddAbove (range fun ν => ‖CliffordSelf.ofCl (F (u ν))‖) :=
  exists_isCKMonogenicOn_unbounded hn hΩo hΩ (ckSquareMonogenicFamily_subset Ω) h

/-- **[DBP, Proposition 4.5], p. 58**: with the notations of Theorem 4.4,
`lim sup_{x → η, x ∈ Ω} |F(x)|₀ = +∞` for any `η ∈ ∂Ω`. -/
theorem proposition_4_5 {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ x ∈ Ω, x ∈ ratPoints (n + 1) →
      ∃ u : ℕ → EuclideanPoint (n + 1), (∀ ν, u ν ∈ euclideanBall x (euclideanBoundaryDist Ω x)) ∧
        ¬ BddAbove (range fun ν => ‖CliffordSelf.ofCl (F (u ν))‖))
    {η : EuclideanPoint (n + 1)} (hη : η ∈ frontier Ω) :
    limsup (fun x => (‖CliffordSelf.ofCl (F x)‖₊ : ℝ≥0∞)) (𝓝[Ω] η) = ⊤ :=
  limsup_norm_ofCl_eq_top_of_unbounded hΩo hF hη

/-- **[DBP, Theorem 4.6], p. 59**: if `Ω` is a `₂M(Ω)`-convex domain in `ℝ^{m+1}`, then it is a
monogenic existence domain. -/
theorem theorem_4_6 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (h : IsCKSquareMonogenicConvex Ω) :
    ∃ f, IsCKMonogenicOn Ω f ∧ IsCKMonogenicExistenceDomain Ω f :=
  exists_isCKMonogenicExistenceDomain hn hΩo h

/-- **[DBP, §4, Example (i)], p. 59**: for a domain `ω` in a co-ordinate plane, the tube domain
`Ω = ω × ℝ^{m−1}` is `₂M(Ω)`-convex and hence a monogenic existence domain. -/
theorem examples_i {n : ℕ} (hn : 1 ≤ n) {a b : Fin (n + 1)} (hab : a < b) {D : Set ℂ}
    (hD : IsOpen D) :
    IsCKSquareMonogenicConvex (ckPlaneTube a b D) ∧ ∃ f, IsCKMonogenicOn (ckPlaneTube a b D) f ∧
      IsCKMonogenicExistenceDomain (ckPlaneTube a b D) f :=
  ⟨isCKSquareMonogenicConvex_ckPlaneTube hn hab hD, exists_isCKMonogenicExistenceDomain hn
    (isOpen_ckPlaneTube a b hD) (isCKSquareMonogenicConvex_ckPlaneTube hn hab hD)⟩

/-- **[DBP, §4, Example (ii)], p. 59**: the series `F(x) = ∑_{α ≥ 0} p(x)^{α!}`,
`p(x) = ξ₁ + ⋯ + ξ_m`, converges normally in the tube domain
`Ω = {x : (x₁ + ⋯ + x_m)² + m x₀² < 1}` ([BDS82, Proposition 15.7.4]). -/
theorem examples_ii_normal {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKΩ : K ⊆ {x | (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 < 1}) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ α, ∀ x ∈ K,
      ‖CliffordSelf.ofCl ((∑ l : Fin n, ckFueterZ l x) ^ α.factorial)‖ ≤ M α :=
  exists_summable_norm_ofCl_ckSumFueterZ_pow_factorial hn hK hKΩ

/-- **[DBP, §4, Example (ii)], p. 59**: the sum `F` is monogenic in `Ω`. -/
theorem examples_ii_monogenic {n : ℕ} (hn : 1 ≤ n) :
    IsCKMonogenicOn {x : EuclideanPoint (n + 1) | (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 < 1}
      fun x => (euclideanCliffordCoordinateEquiv n).symm
        (∑' α : ℕ, euclideanCliffordCoordinateEquiv n
          ((∑ l : Fin n, ckFueterZ l x) ^ α.factorial)) :=
  isCKMonogenicOn_ckFactorialGapSum hn

/-- **[DBP, §4, Example (ii)], p. 59**: the series becomes unbounded on `∂Ω`:
`lim sup_{x → η, x ∈ Ω} |F(x)|₀ = +∞` for every `η ∈ ∂Ω`. -/
theorem examples_ii_unbounded {n : ℕ} (hn : 1 ≤ n) {η : EuclideanPoint (n + 1)}
    (hη : η ∈ frontier
      {x : EuclideanPoint (n + 1) | (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 < 1}) :
    limsup (fun x => (‖CliffordSelf.ofCl ((euclideanCliffordCoordinateEquiv n).symm
        (∑' α : ℕ, euclideanCliffordCoordinateEquiv n
          ((∑ l : Fin n, ckFueterZ l x) ^ α.factorial)))‖₊ : ℝ≥0∞))
      (𝓝[{x | (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 < 1}] η) = ⊤ :=
  limsup_norm_ofCl_ckFactorialGapSum_eq_top hn hη

/-- **[DBP, §4, Example (ii)], p. 59**: whence `Ω` is a monogenic existence domain for `F`. -/
theorem examples_ii {n : ℕ} (hn : 1 ≤ n) :
    IsCKMonogenicExistenceDomain
      {x : EuclideanPoint (n + 1) | (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 < 1}
      fun x => (euclideanCliffordCoordinateEquiv n).symm
        (∑' α : ℕ, euclideanCliffordCoordinateEquiv n
          ((∑ l : Fin n, ckFueterZ l x) ^ α.factorial)) :=
  isCKMonogenicExistenceDomain_ckFactorialGapSum hn

/-- **[DBP, §4, final Remark], pp. 59–60**: the family `₂M(Ω)` may be replaced by any larger family
of monogenic functions `f` possessing in `Ω` an infinite number of monogenic powers `f^α`,
`α ∈ I ⊆ ℕ`, with `|f^α| = |f|^α`: convexity with respect to it makes `Ω` a monogenic existence
domain. -/
theorem remark_4_final {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    {𝓕 : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (h𝓕 : ∀ f ∈ 𝓕, IsCKMonogenicOn Ω f ∧ {α : ℕ | IsCKMonogenicOn Ω (f ^ α) ∧
      ∀ x ∈ Ω, ckUnitNorm ((f ^ α) x) = ckUnitNorm (f x) ^ α}.Infinite)
    (hconv : IsFamilyConvex Ω ((fun f y => CliffordSelf.ofCl (f y)) '' 𝓕)) :
    ∃ f, IsCKMonogenicOn Ω f ∧ IsCKMonogenicExistenceDomain Ω f :=
  exists_isCKMonogenicExistenceDomain_of_isFamilyConvex hn hΩo h𝓕 hconv

/-- **[DBP, §4, final Remark], p. 59**: the family of the Remark is larger than `₂M(Ω)`. -/
theorem remark_4_final_subset {n : ℕ} (Ω : Set (EuclideanPoint (n + 1))) :
    ckSquareMonogenicFamily Ω ⊆ ckPowerMonogenicFamily Ω :=
  ckSquareMonogenicFamily_subset Ω

end CliffordAnalysis.DBP
