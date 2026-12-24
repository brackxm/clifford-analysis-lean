/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.CK.CKMonogenicTubeDomains

/-!
# The comparator challenge: [DBP]

Generated from `CliffordAnalysis/Literature/DelangheEtAl1985DomainsMonogenicity.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Set Filter Topology

open scoped ENNReal

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.DBP

/-! ## §2: domains of monogenicity -/

/-- **[DBP, Definitions 2.1 (i)], p. 54**: `Ω` is a weak domain of monogenicity iff for each domain
`Ω' ⊋ Ω` some monogenic function in `Ω` is not the restriction to `Ω` of a monogenic function in
`Ω'`. -/
theorem definitions_2_1_i {n : ℕ} (Ω : Set (EuclideanPoint (n + 1))) :
    IsCKWeakDomainOfMonogenicity Ω ↔
      ∀ Ω' : Set (EuclideanPoint (n + 1)), IsOpen Ω' → IsConnected Ω' → Ω ⊂ Ω' →
        ∃ f, IsCKMonogenicOn Ω f ∧ ∀ F, IsCKMonogenicOn Ω' F → ¬ EqOn F f Ω := sorry

/-- **[DBP, Definitions 2.1 (ii)], p. 54**: `Ω` is a domain of monogenicity iff there are no
domains `U₁`, `U₂` with (a) `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` and (b) for each monogenic `f` in `Ω` a
monogenic `f̂` in `U₁` with `f = f̂` on `U₂`. -/
theorem definitions_2_1_ii {n : ℕ} (Ω : Set (EuclideanPoint (n + 1))) :
    IsCKDomainOfMonogenicity Ω ↔ ¬ ∃ U₁ U₂ : Set (EuclideanPoint (n + 1)),
      IsOpen U₁ ∧ IsConnected U₁ ∧ IsOpen U₂ ∧ IsConnected U₂ ∧ U₂ ⊆ Ω ∩ U₁ ∧ Ω ∩ U₁ ≠ U₁ ∧
        ∀ f, IsCKMonogenicOn Ω f → ∃ F, IsCKMonogenicOn U₁ F ∧ EqOn F f U₂ := sorry

/-- **[DBP, §2, Remark], p. 54**: any domain of monogenicity is also a weak domain of
monogenicity. -/
theorem remark_2_isWeak {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (h : IsCKDomainOfMonogenicity Ω) : IsCKWeakDomainOfMonogenicity Ω := sorry

/-- **[DBP, Theorem 2.2], p. 54**: every domain in `ℝ^{m+1}` is a domain of monogenicity. -/
theorem theorem_2_2 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) :
    IsCKDomainOfMonogenicity Ω := sorry

/-- **[DBP, §2, Remark], p. 54**: both notions coincide, as a consequence of Theorem 2.2. -/
theorem remark_2_iff {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) : IsCKDomainOfMonogenicity Ω ↔ IsCKWeakDomainOfMonogenicity Ω := sorry

/-! ## §3: monogenic convexity -/

/-- **[DBP, Definition 3.1], p. 55**: the `F`-convex hull
`K̂_F = {x ∈ Ω : |f(x)|₀ ≤ sup_{u ∈ K} |f(u)|₀ for all f ∈ F}`. -/
theorem definition_3_1 {n : ℕ} (Ω : Set (EuclideanPoint (n + 1)))
    (F : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n))
    (K : Set (EuclideanPoint (n + 1))) (x : EuclideanPoint (n + 1)) :
    x ∈ familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F) K ↔ x ∈ Ω ∧
      ∀ φ ∈ (fun f y => CliffordSelf.ofCl (f y)) '' F,
        (‖φ x‖₊ : ℝ≥0∞) ≤ ⨆ u ∈ K, (‖φ u‖₊ : ℝ≥0∞) := sorry

/-- **[DBP, Definition 3.1], p. 55**: for `F = M(Ω)`, the monogenic hull `K̂_Ω`. -/
theorem definition_3_1_monogenic {n : ℕ} (Ω K : Set (EuclideanPoint (n + 1))) :
    ckMonogenicHull Ω K =
      familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' {f | IsCKMonogenicOn Ω f}) K := sorry

/-- **[DBP, Proposition 3.2 (i)], p. 55**: for a family `F` of left monogenic functions in `Ω`,
`K̂_F` is relatively closed in `Ω`. -/
theorem proposition_3_2_i {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (hF : ∀ f ∈ F, IsCKMonogenicOn Ω f) (K : Set (EuclideanPoint (n + 1))) :
    ∃ C, IsClosed C ∧ familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F) K = Ω ∩ C := sorry

/-- **[DBP, Proposition 3.2 (ii)], p. 55**: `K ⊆ K̂_F` and `sup_K |f|₀ = sup_{K̂_F} |f|₀` for all
`f ∈ F`. -/
theorem proposition_3_2_ii {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    (F : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n))
    {K : Set (EuclideanPoint (n + 1))} (hK : K ⊆ Ω) :
    K ⊆ familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F) K ∧
      ∀ φ ∈ (fun f y => CliffordSelf.ofCl (f y)) '' F, ⨆ x ∈ K, (‖φ x‖₊ : ℝ≥0∞) =
        ⨆ x ∈ familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F) K, (‖φ x‖₊ : ℝ≥0∞) := sorry

/-- **[DBP, Proposition 3.2 (iii)], p. 55**: if `F₁ ⊆ F₂` then `K̂_{F₂} ⊆ K̂_{F₁}`. -/
theorem proposition_3_2_iii {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    {F₁ F₂ : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)} (h : F₁ ⊆ F₂)
    (K : Set (EuclideanPoint (n + 1))) :
    familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F₂) K ⊆
      familyConvexHull Ω ((fun f y => CliffordSelf.ofCl (f y)) '' F₁) K := sorry

/-- **[DBP, Definition 3.3], p. 55**: `Ω` is monogenically convex iff for each compact `K ⊆ Ω`
the monogenic hull `K̂_Ω` is compact. -/
theorem definition_3_3 {n : ℕ} (Ω : Set (EuclideanPoint (n + 1))) :
    IsCKMonogenicallyConvex Ω ↔ ∀ K ⊆ Ω, IsCompact K → IsCompact (ckMonogenicHull Ω K) := sorry

/-- **[DBP, Theorem 3.4], p. 55**: every domain in `ℝ^{m+1}` is monogenically convex. -/
theorem theorem_3_4 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) :
    IsCKMonogenicallyConvex Ω := sorry

/-! ## §4: monogenic existence domains -/

/-- **[DBP, Definition 4.1 (i)], p. 56**: `Ω` is a weak monogenic existence domain for `f` iff for
each monogenic `F` in a domain `Ω' ⊋ Ω`, `F|_Ω ≠ f`. -/
theorem definition_4_1_i {n : ℕ} (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    IsCKWeakMonogenicExistenceDomain Ω f ↔
      ∀ Ω' : Set (EuclideanPoint (n + 1)), IsOpen Ω' → IsConnected Ω' → Ω ⊂ Ω' →
        ∀ F, IsCKMonogenicOn Ω' F → ¬ EqOn F f Ω := sorry

/-- **[DBP, Definition 4.1 (ii)], p. 56**: `Ω` is a monogenic existence domain for `f` iff for each
pair of domains `U₁`, `U₂` with `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` and each monogenic `F` in `U₁`,
`F|_{U₂} ≠ f|_{U₂}`. -/
theorem definition_4_1_ii {n : ℕ} (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    IsCKMonogenicExistenceDomain Ω f ↔
      ∀ U₁ U₂ : Set (EuclideanPoint (n + 1)), IsOpen U₁ → IsConnected U₁ → IsOpen U₂ →
        IsConnected U₂ → U₂ ⊆ Ω ∩ U₁ → Ω ∩ U₁ ≠ U₁ → ∀ F, IsCKMonogenicOn U₁ F → ¬ EqOn F f U₂ := sorry

/-- **[DBP, §4, Remarks (ii)], p. 56**: a monogenic existence domain is also a domain of
monogenicity. -/
theorem remarks_4_ii_domain {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f)
    (h : IsCKMonogenicExistenceDomain Ω f) : IsCKDomainOfMonogenicity Ω := sorry

/-- **[DBP, §4, Remarks (ii)], p. 56**: a weak monogenic existence domain is also a weak domain of
monogenicity. -/
theorem remarks_4_ii_weakDomain {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f)
    (h : IsCKWeakMonogenicExistenceDomain Ω f) : IsCKWeakDomainOfMonogenicity Ω := sorry

/-- **[DBP, §4, Remarks (ii)], p. 56**: a monogenic existence domain is also a weak monogenic
existence domain. -/
theorem remarks_4_ii_weak {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h : IsCKMonogenicExistenceDomain Ω f) : IsCKWeakMonogenicExistenceDomain Ω f := sorry

/-- **[DBP, Proposition 4.2], p. 56**: if the domain `Ω` is locally connected (here: at the
boundary), then for a monogenic function `f` in `Ω`: `Ω` is a monogenic existence domain for `f`
iff it is a weak monogenic existence domain for `f`. -/
theorem proposition_4_2 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hloc : IsLocallyConnectedAtFrontier Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f) :
    IsCKMonogenicExistenceDomain Ω f ↔ IsCKWeakMonogenicExistenceDomain Ω f := sorry

/-- **[DBP, Definition 4.3], p. 57**: `f ∈ ₂M(Ω)` iff (i) `f` is left monogenic in `Ω`;
(ii) `|f·f| = |f|²`, with `|f| = 2^{−n/2}|f|₀`; (iii) all the functions `f^{2ⁿ}`, `n ∈ ℕ`,
satisfy (i) and (ii). -/
theorem definition_4_3 {n : ℕ} (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    f ∈ ckSquareMonogenicFamily Ω ↔ ∀ k : ℕ, IsCKMonogenicOn Ω (f ^ 2 ^ k) ∧ ∀ x ∈ Ω,
      (2 : ℝ) ^ (-(n : ℝ) / 2) * ‖CliffordSelf.ofCl ((f ^ 2 ^ k) x * (f ^ 2 ^ k) x)‖ =
        ((2 : ℝ) ^ (-(n : ℝ) / 2) * ‖CliffordSelf.ofCl ((f ^ 2 ^ k) x)‖) ^ 2 := sorry

/-- **[DBP, §4, after Definition 4.3], p. 57**: any monogenic function in `Ω` of the form
`f(x) e₀ + g(x) eᵢ` (`0 < i ≤ m`), `f` and `g` real-valued, belongs to `₂M(Ω)`. -/
theorem paragraph_4_3_generator {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (i : Fin n) {f g : EuclideanPoint (n + 1) → ℝ}
    (hm : IsCKMonogenicOn Ω fun x => algebraMap ℝ _ (f x) + g x • euclideanCliffordGenerator i) :
    (fun x => algebraMap ℝ _ (f x) + g x • euclideanCliffordGenerator i) ∈
      ckSquareMonogenicFamily Ω := sorry

/-- **[DBP, §4, after Definition 4.3], p. 57**: any monogenic function in `Ω` of the form
`f(x) e₀ + g(x) eᵢeⱼ` (`0 < i < j ≤ m`), `f` and `g` real-valued, belongs to `₂M(Ω)`. -/
theorem paragraph_4_3_bivector {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {i j : Fin n} (hij : i < j) {f g : EuclideanPoint (n + 1) → ℝ}
    (hm : IsCKMonogenicOn Ω fun x => algebraMap ℝ _ (f x) +
      g x • (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) :
    (fun x => algebraMap ℝ _ (f x) +
      g x • (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) ∈
      ckSquareMonogenicFamily Ω := sorry

/-- **[DBP, §4, after Definition 4.3], p. 57**: the hypercomplex variables `ξᵢ = xᵢe₀ − x₀eᵢ`
(`1 ≤ i ≤ m`) all belong to `₂M(Ω)`. -/
theorem paragraph_4_3_hypercomplex {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (i : Fin n) : ckFueterZ i ∈ ckSquareMonogenicFamily Ω := sorry

/-- **[DBP, §4, after Definition 4.3], p. 57**: in the complex case (`Cl_{0,1} = ℂ`) the family
`₂M(Ω)` consists of all holomorphic (left monogenic) functions in `Ω`. -/
theorem paragraph_4_3_complex {Ω : Set (EuclideanPoint 2)} (hΩ : IsOpen Ω) :
    ckSquareMonogenicFamily (n := 1) Ω = {f | IsCKMonogenicOn Ω f} := sorry

/-- **[DBP, Theorem 4.4], p. 57**: let `Ω ≠ ℝ^{m+1}` be `₂M(Ω)`-convex. Then there exists a
monogenic function `F` in `Ω` such that for each point `x ∈ Ω` with rational coordinates there
exists a sequence `(x^{(ν)})` in `B̊(x, d(x, ∂Ω))` on which `F` is unbounded. -/
theorem theorem_4_4 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩ : Ω ≠ univ) (h : IsCKSquareMonogenicConvex Ω) :
    ∃ F, IsCKMonogenicOn Ω F ∧ ∀ x ∈ Ω, x ∈ ratPoints (n + 1) →
      ∃ u : ℕ → EuclideanPoint (n + 1), (∀ ν, u ν ∈ euclideanBall x (euclideanBoundaryDist Ω x)) ∧
        ¬ BddAbove (range fun ν => ‖CliffordSelf.ofCl (F (u ν))‖) := sorry

/-- **[DBP, Proposition 4.5], p. 58**: with the notations of Theorem 4.4,
`lim sup_{x → η, x ∈ Ω} |F(x)|₀ = +∞` for any `η ∈ ∂Ω`. -/
theorem proposition_4_5 {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ x ∈ Ω, x ∈ ratPoints (n + 1) →
      ∃ u : ℕ → EuclideanPoint (n + 1), (∀ ν, u ν ∈ euclideanBall x (euclideanBoundaryDist Ω x)) ∧
        ¬ BddAbove (range fun ν => ‖CliffordSelf.ofCl (F (u ν))‖))
    {η : EuclideanPoint (n + 1)} (hη : η ∈ frontier Ω) :
    limsup (fun x => (‖CliffordSelf.ofCl (F x)‖₊ : ℝ≥0∞)) (𝓝[Ω] η) = ⊤ := sorry

/-- **[DBP, Theorem 4.6], p. 59**: if `Ω` is a `₂M(Ω)`-convex domain in `ℝ^{m+1}`, then it is a
monogenic existence domain. -/
theorem theorem_4_6 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (h : IsCKSquareMonogenicConvex Ω) :
    ∃ f, IsCKMonogenicOn Ω f ∧ IsCKMonogenicExistenceDomain Ω f := sorry

/-- **[DBP, §4, Example (i)], p. 59**: for a domain `ω` in a co-ordinate plane, the tube domain
`Ω = ω × ℝ^{m−1}` is `₂M(Ω)`-convex and hence a monogenic existence domain. -/
theorem examples_i {n : ℕ} (hn : 1 ≤ n) {a b : Fin (n + 1)} (hab : a < b) {D : Set ℂ}
    (hD : IsOpen D) :
    IsCKSquareMonogenicConvex (ckPlaneTube a b D) ∧ ∃ f, IsCKMonogenicOn (ckPlaneTube a b D) f ∧
      IsCKMonogenicExistenceDomain (ckPlaneTube a b D) f := sorry

/-- **[DBP, §4, Example (ii)], p. 59**: the series `F(x) = ∑_{α ≥ 0} p(x)^{α!}`,
`p(x) = ξ₁ + ⋯ + ξ_m`, converges normally in the tube domain
`Ω = {x : (x₁ + ⋯ + x_m)² + m x₀² < 1}` ([BDS82, Proposition 15.7.4]). -/
theorem examples_ii_normal {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKΩ : K ⊆ {x | (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 < 1}) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ α, ∀ x ∈ K,
      ‖CliffordSelf.ofCl ((∑ l : Fin n, ckFueterZ l x) ^ α.factorial)‖ ≤ M α := sorry

/-- **[DBP, §4, Example (ii)], p. 59**: the sum `F` is monogenic in `Ω`. -/
theorem examples_ii_monogenic {n : ℕ} (hn : 1 ≤ n) :
    IsCKMonogenicOn {x : EuclideanPoint (n + 1) | (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 < 1}
      fun x => (euclideanCliffordCoordinateEquiv n).symm
        (∑' α : ℕ, euclideanCliffordCoordinateEquiv n
          ((∑ l : Fin n, ckFueterZ l x) ^ α.factorial)) := sorry

/-- **[DBP, §4, Example (ii)], p. 59**: the series becomes unbounded on `∂Ω`:
`lim sup_{x → η, x ∈ Ω} |F(x)|₀ = +∞` for every `η ∈ ∂Ω`. -/
theorem examples_ii_unbounded {n : ℕ} (hn : 1 ≤ n) {η : EuclideanPoint (n + 1)}
    (hη : η ∈ frontier
      {x : EuclideanPoint (n + 1) | (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 < 1}) :
    limsup (fun x => (‖CliffordSelf.ofCl ((euclideanCliffordCoordinateEquiv n).symm
        (∑' α : ℕ, euclideanCliffordCoordinateEquiv n
          ((∑ l : Fin n, ckFueterZ l x) ^ α.factorial)))‖₊ : ℝ≥0∞))
      (𝓝[{x | (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 < 1}] η) = ⊤ := sorry

/-- **[DBP, §4, Example (ii)], p. 59**: whence `Ω` is a monogenic existence domain for `F`. -/
theorem examples_ii {n : ℕ} (hn : 1 ≤ n) :
    IsCKMonogenicExistenceDomain
      {x : EuclideanPoint (n + 1) | (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 < 1}
      fun x => (euclideanCliffordCoordinateEquiv n).symm
        (∑' α : ℕ, euclideanCliffordCoordinateEquiv n
          ((∑ l : Fin n, ckFueterZ l x) ^ α.factorial)) := sorry

/-- **[DBP, §4, final Remark], pp. 59–60**: the family `₂M(Ω)` may be replaced by any larger family
of monogenic functions `f` possessing in `Ω` an infinite number of monogenic powers `f^α`,
`α ∈ I ⊆ ℕ`, with `|f^α| = |f|^α`: convexity with respect to it makes `Ω` a monogenic existence
domain. -/
theorem remark_4_final {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    {𝓕 : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (h𝓕 : ∀ f ∈ 𝓕, IsCKMonogenicOn Ω f ∧ {α : ℕ | IsCKMonogenicOn Ω (f ^ α) ∧
      ∀ x ∈ Ω, ckUnitNorm ((f ^ α) x) = ckUnitNorm (f x) ^ α}.Infinite)
    (hconv : IsFamilyConvex Ω ((fun f y => CliffordSelf.ofCl (f y)) '' 𝓕)) :
    ∃ f, IsCKMonogenicOn Ω f ∧ IsCKMonogenicExistenceDomain Ω f := sorry

/-- **[DBP, §4, final Remark], p. 59**: the family of the Remark is larger than `₂M(Ω)`. -/
theorem remark_4_final_subset {n : ℕ} (Ω : Set (EuclideanPoint (n + 1))) :
    ckSquareMonogenicFamily Ω ⊆ ckPowerMonogenicFamily Ω := sorry

end CliffordAnalysis.Comparator.DBP
