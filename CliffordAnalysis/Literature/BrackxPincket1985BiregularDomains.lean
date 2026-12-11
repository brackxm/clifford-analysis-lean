/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularProductDomains

/-!
# [BPdom]: Domains of biregularity in Clifford analysis

F. Brackx and W. Pincket, "Domains of biregularity in Clifford analysis," *Supplemento ai
Rendiconti del Circolo Matematico di Palermo*, Serie II, 9, 21–35, 1985 (Zbl 0597.30058); read
from the typescript, 15 pp., which cites [BPbm] as to appear.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library: the elementary properties of `F`-convex hulls
(`familyConvexHull`) and of subconstant functions (`IsSubconstantOn`); the domains of biregularity
and their weak form (Definitions 1.2, `IsCKDomainOfBiregularity`), the same on domains locally
connected at the boundary (§1.3); the estimates of §2.1 for the basic polynomials and the
derivatives of the Cauchy kernel, with the constant `C(m, r)`
(Lemmas 2.1–2.4, Remark 2.2, `FunctionTheory/CK/CKKernelDerivatives.lean`,
`ClassicalAnalysis/Sphere/RadialMonomialDerivatives.lean`); the distance `δ_Ω` (`biBallDist`,
`biBallDistSet`, `ClassicalAnalysis/Sphere/BiBallDistance.lean`); metric convexity, the strong
continuity principle and Theorem 2.11; the radius of the Taylor series about the points of `K̂_Ω`
(Proposition 2.8) and Theorem 2.9, a domain of biregularity is metrically convex; the
hypercomplex variables, Proposition 2.6 (ii) and Theorem 2.14
(`FunctionTheory/CK/CKBiregularMetricConvexity.lean`); `F`-convexity and Proposition 2.13,
`PSC⁺(Ω)`, Theorems 3.7, 3.10 and 3.14 (`FunctionTheory/CK/CKBiregularDomains.lean`);
Proposition 3.8, plurisubconstant domains (Definition 3.11) and Theorems 3.12, 3.13 and 3.15
(`FunctionTheory/CK/CKPlurisubconstantDomains.lean`,
`ClassicalAnalysis/PotentialTheory/ConvexSubconstant.lean`); and all of §4 but Examples 4.5 (ii):
biregular existence domains, Remark 4.2 with the coincidence of the weak and the strong notions,
the family `₂B(Ω)`, Theorem 4.4 and Examples 4.5 (i), the product of a left and a right monogenic
existence domain ([DBP], `FunctionTheory/CK/CKBiregularProductDomains.lean`).

Where the formal statement departs from the paper:

* the `F`-convex hull is defined for any family `F` of functions with values in a normed space,
  the supremum over `K` taken in `ℝ≥0∞`; Proposition 2.6 (iv) holds without `K̂(F)` compact;
  Proposition 2.6 (i) is stated for the coordinate sup norm of `Cl_{0,n}`, the hulls of §§2.2–4
  (`ckBiregularHull`, `ckSquareBiregularHull`) for `|·|₀`;
* functions `ℝ^{m+k+2} ⊇ ω → ℝ ∪ {−∞}` take values in `EReal`, and the space is any Hausdorff
  space; `PSC⁺(Ω)` consists of real functions, being positive;
* in Remark 3.2 `A = Cl_{0,n}`, `n ≥ 1`, and `D` is the CK operator on `ℝ^{n+1}`;
  `m = k = n` throughout, so `c_{m,k} = 1/(n(n + 3))`;
* Proposition 2.6 (i) and Remark 3.6 need the joint continuity of biregular functions, which the
  Hartogs theorem ([BP84, Theorem 2.4], `FunctionTheory/CK/CKBiregularHartogs.lean`) gives; Remark 3.6
  and Theorems 3.7 and 4.4 are stated with `n ≥ 1`;
* "relatively compact in `Ω`" is "contained in a compact subset of `Ω`";
* Definitions 1.2 (ii): "for each domain `Ω̃` containing `Ω`" is read `Ω̃ ⊋ Ω`, as in
  Definition 4.1 (i); for `Ω̃ = Ω` no domain would qualify;
* Proposition 2.13 asks the members of `F'` to be continuous in `Ω`, as biregular functions are;
* Definition 3.9: the subdomains `S_α` of the slices `U_{y_α}` or `V_{x_α}` are open connected
  `S_α ⊆ ℝ^{n+1}` placed in `ℝ^{n+1} × ℝ^{n+1}` by `x ↦ (x, y_α)` or `y ↦ (x_α, y)`
  (`ckSliceEmbed`), `T_α` the image of `∂S_α`;
* Theorem 4.4: the paper refers its proof to [DBP, Theorems 4.5–4.7] (printed there as
  Theorem 4.4, Proposition 4.5 and Theorem 4.6); it is proved here by the construction of Cartan
  and Thullen, described in `FunctionTheory/CK/CKBiregularDomains.lean`;
* Examples 4.5 (i): `m = k = n`; a left (right) monogenic existence domain is one for some left
  (right) monogenic function, [DBP, Definition 4.1 (ii), (iii)] (for `f D` on the right); the
  paper names no biregular function for the product, and the one here is `g(x) + h(y)`, `g`, `h`
  the functions of the factors; `Ω₁`, `Ω₂` open;
* Lemma 2.1, Remark 2.2: `(l)_r` is a multiset `α` of `{1, …, m}` of size `r` (`Sym (Fin n) r`),
  `ν₁! ⋯ ν_m! = symFactorial α`, the distinguishable permutations the words with multiset `α`;
  the sum over `(l)_r` in Remark 2.2 runs over all such multisets;
* Lemma 2.3 is stated for `X_{(l)_r} = ∂_{x_{l₁}} ⋯ ∂_{x_{l_r}} E_m`, `(l)_r ∈ {1, …, m}^r` a word
  (`ckPartialWord`); the library proves more, for every word in `{0, …, m}`: `X_{(l)_r}(x)` is a
  paravector of length at most `C(m, r) ω_{m+1}⁻¹ |x|^{−m−r}`;
* Lemma 2.4: normal convergence in `B̊(0, R_m)` is read as a summable bound of the terms on each
  compact subset, as for [BP86];
* Proposition 2.6 (ii): `F` is a family of `Cl_{0,n}`-valued functions containing the
  hypercomplex variables `ξᵢ`, `ηⱼ`, `n ≥ 1`;
* Proposition 2.8: the Taylor series of `f` about `(x*, y*)` is written with sums over words,
  `P_{r,s} f(x, y) = (1/(r! s!)) ∑_{l, h} V_l(x − x*) λ_{l,h} V_h(y − y*)`, `V_l` the mean of the
  products `ξ_{l_{σ(1)}} ⋯ ξ_{l_{σ(r)}}` over the permutations `σ` (`ν₁! ⋯ ν_m!` times the
  paper's `V_{(l)_r}`, so that the sum is the paper's sum over the combinations, the coefficients
  being symmetric), `λ_{l,h} = ∂_{x(l)} ∂_{y(h)} f(x*, y*)`, the derivatives in `x` taken first,
  as in the paper's proof; it is the series of [BP86, Theorem 4.1] about `(x*, y*)`
  (`ckBiTaylorTerm_eq_biTerm`); normal convergence in the bi-ball is a summable bound on each of
  its compact subsets, the radii `δ_Ω(K)/(m(m+3))` compared in `[0, +∞]`; `n ≥ 1`;
* Theorem 2.9 asks `Ω` open, not connected; Theorem 2.14 asks `n ≥ 1`;
* Proposition 3.8: "geometrically convex" is `Convex ℝ Ω`, `Ω` open; the proof's "real linear
  functions" are read as the real affine functions `w ↦ φ(w) + c`: with the linear functions the
  equivalence the proof invokes fails (`proposition_3_8_printed`), the hull of `{p}` in the ball
  `B(p, |p|/2)` containing the segment `]p/2, p]`;
* Definition 3.11: `δ_Ω(x, y)⁻¹` is `0` where `δ_Ω = +∞` (`Ω` the whole space);
* Theorem 3.12: the paper's proof of `inf_Λ δ_Ω(x*, ·) ≥ inf_{∂Λ} δ_Ω(x*, ·)` is a sketch, the
  regions `S_{α,β}` pushed out "by exploiting the WCP"; here a connectedness argument in the
  parameters, described in `FunctionTheory/CK/CKPlurisubconstantDomains.lean`, with the compact
  `K` of Definition 3.1 in place of the paper's open relatively compact `Λ`;
* Theorem 3.13: `n ≥ 1`; `g = ∑ |ξᵢ|₀² + ∑ |ηⱼ|₀²` is subconstant in each variable because it is
  convex there (a sum of subconstant functions need not be subconstant); Theorem 3.15 asks `n ≥ 1`
  and `Ω` open, and is stated with `List.TFAE`;
* §1.3 and Remark 4.2: "the weak and the strong notions coincide on locally connected domains"
  (the paper gives no proof) is read with `Ω` **locally connected at the boundary**, every point
  of `∂Ω` having arbitrarily small open neighbourhoods `V` with `V ∩ Ω` connected
  (`ClassicalAnalysis.IsLocallyConnectedAtFrontier`): as printed the hypothesis is vacuous, every
  open subset of `ℝ^{2n+2}` being locally connected; a departure, not an erratum;
* not stated: Examples 4.5 (ii), which needs the holomorphic existence domains of `ℂ²`, the
  pseudoconvex case being the Levi problem.

Each declaration's docstring gives the page. This file is [BPdom]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis.BPdom

/-- **[BPdom, Proposition 2.6 (iii)], p. 5**: `K ⊆ K̂(F)`. -/
theorem proposition_2_6_iii {X V : Type*} [SeminormedAddCommGroup V] {Ω : Set X}
    (F : Set (X → V)) {K : Set X} (hK : K ⊆ Ω) : K ⊆ familyConvexHull Ω F K :=
  subset_familyConvexHull F hK

/-- **[BPdom, Proposition 2.6 (iv)], p. 5**: `(K̂(F))^(F) = K̂(F)`. -/
theorem proposition_2_6_iv {X V : Type*} [SeminormedAddCommGroup V] {Ω : Set X}
    (F : Set (X → V)) (K : Set X) :
    familyConvexHull Ω F (familyConvexHull Ω F K) = familyConvexHull Ω F K :=
  familyConvexHull_familyConvexHull F K

/-- **[BPdom, Proposition 2.6 (v)], p. 5**: if `F₁ ⊆ F₂` then `K̂(F₂) ⊆ K̂(F₁)`. -/
theorem proposition_2_6_v {X V : Type*} [SeminormedAddCommGroup V] {Ω : Set X}
    {F₁ F₂ : Set (X → V)} (h : F₁ ⊆ F₂) (K : Set X) :
    familyConvexHull Ω F₂ K ⊆ familyConvexHull Ω F₁ K :=
  familyConvexHull_anti h K

/-- **[BPdom, Proposition 3.3], p. 9**: a function is subconstant in `ω` if it is the pointwise
limit of a decreasing sequence of subconstant functions in `ω` (the converse: the constant
sequence). -/
theorem proposition_3_3 {E : Type*} [TopologicalSpace E] [T2Space E] {g : ℕ → E → EReal}
    {f : E → EReal} {w : Set E} (hg : ∀ k, IsSubconstantOn (g k) w)
    (hanti : ∀ x, Antitone fun k => g k x)
    (hlim : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (f x))) : IsSubconstantOn f w :=
  IsSubconstantOn.of_antitone_tendsto hg hanti hlim

/-- **[BPdom, Proposition 3.4], p. 9**: an upper semicontinuous `g` in `ω` is subconstant iff for
each compact `K ⊆ ω`, `sup_K g = sup_{∂K} g`. -/
theorem proposition_3_4 {E : Type*} [TopologicalSpace E] [T2Space E] {g : E → EReal}
    {w : Set E} (hg : UpperSemicontinuousOn g w) :
    IsSubconstantOn g w ↔ ∀ K ⊆ w, IsCompact K → sSup (g '' K) = sSup (g '' frontier K) :=
  isSubconstantOn_iff_sSup_image_eq hg

/-- **[BPdom, Remark 3.2], p. 9**: for `g` left monogenic in `ω`, `|g|₀^p`, `p ≥ 1`, is
subharmonic and hence subconstant in `ω`. -/
theorem remark_3_2 {n : ℕ} (hn : 1 ≤ n) {w : Set (EuclideanPoint (n + 1))} (hw : IsOpen w)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiffOn ℝ 1 (fun x => euclideanCliffordCoordinateEquiv n (g x)) w)
    (hD : EqOn (ckPointDirac g) 0 w) {p : ℝ} (hp : 1 ≤ p) :
    IsSubconstantOn (fun x => ((‖CliffordSelf.ofCl (g x)‖ ^ p : ℝ) : EReal)) w :=
  isSubconstantOn_norm_rpow_of_ckPointDirac hn hw hg hD hp

/-- **[BPdom, Proposition 2.6 (i)], p. 5**: for a family `F` of biregular functions in `Ω` and
`K ⊆ Ω` compact, `K̂(F)` is relatively closed in `Ω`. -/
theorem proposition_2_6_i {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {F : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (hF : ∀ f ∈ F, IsCKBiregular Ω f)
    {K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (_hK : IsCompact K) (_hKΩ : K ⊆ Ω) :
    ∃ C, IsClosed C ∧
      familyConvexHull Ω ((fun f p => euclideanCliffordCoordinateEquiv n (f p)) '' F) K = Ω ∩ C :=
  exists_isClosed_familyConvexHull_eq_inter hΩ
    (fun f hf => ⟨hF f hf, exists_bound_of_isCKBiregular hΩ (hF f hf)⟩) K

/-- **[BPdom, Remark 3.6], p. 10**: if `f` is biregular in `Ω`, then `|f|₀^p` is a positive
plurisubconstant function in `Ω` for all `p ≥ 1`. -/
theorem remark_3_6 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {p : ℝ} (hp : 1 ≤ p) :
    IsPlurisubconstantOn (fun q => ((‖CliffordSelf.ofCl (f q)‖ ^ p : ℝ) : EReal)) Ω :=
  isPlurisubconstantOn_norm_rpow_of_isCKBiregular hn hΩ hf
    (locallyBounded_of_isCKBiregular hn hΩ hf) hp

/-! ## §1.3: domains of biregularity -/

/-- **[BPdom, Definitions 1.2 (i)], p. 3**: `Ω` is a domain of biregularity (DB) iff there are no
domains `U₁`, `U₂` with (a) `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` and (b) for each biregular `f` in `Ω` a
biregular `f̃` in `U₁` coinciding with `f` on `U₂`. -/
theorem definition_1_2_i {n : ℕ} (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    IsCKDomainOfBiregularity Ω ↔ ¬ ∃ U₁ U₂ : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)),
      IsOpen U₁ ∧ IsConnected U₁ ∧ IsOpen U₂ ∧ IsConnected U₂ ∧ U₂ ⊆ Ω ∩ U₁ ∧ Ω ∩ U₁ ≠ U₁ ∧
        ∀ f, IsCKBiregular Ω f → ∃ F, IsCKBiregular U₁ F ∧ EqOn F f U₂ :=
  Iff.rfl

/-- **[BPdom, Definitions 1.2 (ii)], p. 3**: `Ω` is a weak domain of biregularity (WDB) iff for
each domain `Ω̃ ⊋ Ω` some biregular function in `Ω` is not the restriction to `Ω` of a biregular
function in `Ω̃`. -/
theorem definition_1_2_ii {n : ℕ} (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    IsCKWeakDomainOfBiregularity Ω ↔
      ∀ Ω' : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)), IsOpen Ω' → IsConnected Ω' →
        Ω ⊂ Ω' → ∃ f, IsCKBiregular Ω f ∧ ∀ F, IsCKBiregular Ω' F → ¬ EqOn F f Ω :=
  Iff.rfl

/-- **[BPdom, §1.3], p. 3**: each DB is also a WDB. -/
theorem definition_1_2_isWeak {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (h : IsCKDomainOfBiregularity Ω) :
    IsCKWeakDomainOfBiregularity Ω :=
  h.isCKWeakDomainOfBiregularity hΩo hΩc

/-- **[BPdom, §1.3], p. 3**: both notions coincide on domains locally connected (here: at the
boundary, every point of `∂Ω` having arbitrarily small open neighbourhoods `V` with `V ∩ Ω`
connected): a WDB is a DB. -/
theorem definition_1_2_iff_of_locallyConnected {n : ℕ}
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hloc : IsLocallyConnectedAtFrontier Ω) :
    IsCKDomainOfBiregularity Ω ↔ IsCKWeakDomainOfBiregularity Ω :=
  isCKDomainOfBiregularity_iff_isCKWeakDomainOfBiregularity hΩo hΩc hloc

/-! ## §2.1: the distance `δ_Ω` -/

/-- **[BPdom, §2.1 (i)], p. 5**: `δ_Ω(x, y) = sup {r ∈ ℝ⁺ : B(x, r) × B(y, r) ⊆ Ω}`. -/
theorem paragraph_2_1_i {n : ℕ} (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    biBallDist Ω z = ⨆ (r : ℝ) (_ : 0 < r) (_ : biBall z r ⊆ Ω), ENNReal.ofReal r :=
  rfl

/-- **[BPdom, §2.1 (ii)], p. 5**: `δ_Ω(A) = inf {δ_Ω(x, y) : (x, y) ∈ A}`. -/
theorem paragraph_2_1_ii {n : ℕ} (Ω A : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    biBallDistSet Ω A = ⨅ z ∈ A, biBallDist Ω z :=
  rfl

/-- **[BPdom, §2.1], p. 5**: `δ_Ω(x, y) ∈ ]0, +∞]` on the open `Ω`. -/
theorem paragraph_2_1_pos {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hz : z ∈ Ω) :
    0 < biBallDist Ω z :=
  biBallDist_pos hΩ hz

/-- **[BPdom, §2.1], p. 5**: for a proper subset `Ω` of `ℝ^{m+k+2}` the function `δ_Ω` is
continuous (and finite). -/
theorem paragraph_2_1_continuous {n : ℕ}
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : Ω ≠ univ) :
    (∀ z, biBallDist Ω z < ⊤) ∧ Continuous fun z => biBallDist Ω z :=
  ⟨biBallDist_lt_top hΩ, continuous_biBallDist Ω⟩

/-- **[BPdom, §2.1], p. 5**: `δ_Ω(Ā) = δ_Ω(A)`. -/
theorem paragraph_2_1_closure {n : ℕ}
    (Ω A : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    biBallDistSet Ω (closure A) = biBallDistSet Ω A :=
  biBallDistSet_closure Ω A

/-- **[BPdom, Lemma 2.1], p. 4**: the basic polynomials satisfy
`|V_{(l)_r}(x)|₀ ≤ 2^{n/2} ‖x‖ʳ/(ν₁! ⋯ ν_m!) ≤ 2^{n/2} |x|ʳ/(ν₁! ⋯ ν_m!)`,
`‖x‖ = sup_{i=1,…,m} (x₀² + xᵢ²)^{1/2}`, `νᵢ` the number of times `i` appears in `(l)_r`. -/
theorem lemma_2_1 {n r : ℕ} (α : Sym (Fin n) r) (x : EuclideanPoint (n + 1)) :
    ‖CliffordSelf.ofCl (ckFueterBasic α x)‖ ≤
        (2 : ℝ) ^ ((n : ℝ) / 2) * ckFueterSupNorm x ^ r / symFactorial α ∧
      (2 : ℝ) ^ ((n : ℝ) / 2) * ckFueterSupNorm x ^ r / symFactorial α ≤
        (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanNorm x ^ r / symFactorial α :=
  norm_ofCl_ckFueterBasic_le α x

/-- **[BPdom, Remark 2.2], p. 4**: `∑_{(l)_r} r!/(ν₁! ⋯ ν_m!) = mʳ`, hence
`∑_{(l)_r} |V_{(l)_r}(x)|₀ ≤ 2^{n/2} (m|x|)ʳ/r!`. -/
theorem remark_2_2 {n : ℕ} (r : ℕ) (x : EuclideanPoint (n + 1)) :
    ∑ α : Sym (Fin n) r, ((r.factorial : ℕ) : ℝ) / symFactorial α = (n : ℝ) ^ r ∧
      ∑ α : Sym (Fin n) r, ‖CliffordSelf.ofCl (ckFueterBasic α x)‖ ≤
        (2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) * euclideanNorm x) ^ r / r.factorial :=
  ⟨sum_factorial_div_symFactorial r, sum_norm_ofCl_ckFueterBasic_le r x⟩

/-- **[BPdom, Lemma 2.3], p. 4**: the derivatives `X_{(l)_r}(x) = ∂_{x_{(l)_r}} E_m(x)` of the
Cauchy kernel satisfy `|X_{(l)_r}(x)|₀ ≤ (2^{n/2}/ω_{m+1}) C(m, r) |x|^{−m−r}`,
`C(m, r) = (m+1)[(2m+2)(3m+5) ⋯ ((m+3)r + (m−1))]`. -/
theorem lemma_2_3 {n r : ℕ} (l : Fin r → Fin n) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ‖CliffordSelf.ofCl (ckPartialWord (Fin.succ ∘ l) (ckFundamentalSolution n) x)‖ ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) / (sphereMeasure (n + 1)).real univ * kernelDerivConstant n r *
        (euclideanNorm x ^ (n + r))⁻¹ :=
  norm_ofCl_ckPartialWord_ckFundamentalSolution_le l hx

/-- **[BPdom, Lemma 2.4], p. 4**: the series `∑_r C(m, r) (mʳ/r!) (|x|/R)ʳ`, `R > 0`, is normally
convergent in `B̊(0, R_m)`, `R_m = R/(m(m + 3))`. -/
theorem lemma_2_4 {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKB : K ⊆ euclideanBall 0 (R / ((n : ℝ) * ((n : ℝ) + 3)))) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ r, ∀ x ∈ K,
      |kernelDerivConstant n r * ((n : ℝ) ^ r / r.factorial) * (euclideanNorm x / R) ^ r| ≤
        M r :=
  exists_summable_kernelDerivConstant_series hn hR hK hKB

/-- **[BPdom, Proposition 2.6 (ii)], p. 5**: for a family `F` containing the hypercomplex
variables `ξᵢ`, `ηⱼ` and `K ⊆ Ω` compact, `K̂(F)` is bounded. -/
theorem proposition_2_6_ii {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {F : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (hξ : ∀ l : Fin n, (fun z => ckFueterZ l z.1) ∈ F)
    (hη : ∀ l : Fin n, (fun z => ckFueterZ l z.2) ∈ F)
    {K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hK : IsCompact K) :
    Bornology.IsBounded (familyConvexHull Ω ((fun f p => CliffordSelf.ofCl (f p)) '' F) K) :=
  isBounded_familyConvexHull_of_ckFueterZ hn hξ hη hK

/-! ## §§2.2–2.3: metric convexity, the strong continuity principle, `F`-convexity -/

/-- **[BPdom, Definition 2.7], pp. 5–6**: `Ω` is metrically convex w.r.t. `δ_Ω` iff every compact
`K ⊆ Ω` has `δ_Ω(K̂_Ω) ≥ c_{m,k} δ_Ω(K)`, `c_{m,k} = min (1/(m(m+3)), 1/(k(k+3)))`. -/
theorem definition_2_7 {n : ℕ} (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    IsCKMetricallyConvex Ω ↔ ∀ K ⊆ Ω, IsCompact K →
      ENNReal.ofReal (min (1 / ((n : ℝ) * (n + 3))) (1 / ((n : ℝ) * (n + 3)))) *
        biBallDistSet Ω K ≤ biBallDistSet Ω (ckBiregularHull Ω K) :=
  Iff.rfl

/-- **[BPdom, Proposition 2.8], p. 6**: for `f` biregular in `Ω`, `K ⊆ Ω` compact and
`(x*, y*) ∈ K̂_Ω`, the Taylor series of `f` about `(x*, y*)` is normally convergent in
`B(x*, δ_{Ω,m}(K)) × B(y*, δ_{Ω,k}(K))`, `δ_{Ω,m}(K) = δ_Ω(K)/(m(m+3))`. -/
theorem proposition_2_8 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {z₀ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hz₀ : z₀ ∈ ckBiregularHull Ω K) {L : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hL : IsCompact L)
    (hLB : ∀ z ∈ L, ENNReal.ofReal (euclideanNorm (z.1 - z₀.1)) <
        ENNReal.ofReal (1 / ((n : ℝ) * (n + 3))) * biBallDistSet Ω K ∧
      ENNReal.ofReal (euclideanNorm (z.2 - z₀.2)) <
        ENNReal.ofReal (1 / ((n : ℝ) * (n + 3))) * biBallDistSet Ω K) :
    ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ L,
      ‖CliffordSelf.ofCl (ckBiTaylorTerm f z₀ p z)‖ ≤ M p :=
  exists_summable_ckBiTaylorTerm_le hn hΩ hf hK hKΩ hz₀ hL hLB

/-- **[BPdom, Theorem 2.9], p. 7**: every domain of biregularity is metrically convex w.r.t.
`δ_Ω`. -/
theorem theorem_2_9 {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (h : IsCKDomainOfBiregularity Ω) : IsCKMetricallyConvex Ω :=
  h.isCKMetricallyConvex hΩ

/-- **[BPdom, Definition 2.10], p. 8**: the strong continuity principle w.r.t. `δ_Ω`. -/
theorem definition_2_10 {n : ℕ} (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    IsCKStrongContinuityPrinciple Ω ↔
      ∀ S T : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)), S ⊆ Ω → T ⊆ Ω →
        (∀ f, IsCKBiregular Ω f → ⨆ p ∈ T, (‖CliffordSelf.ofCl (f p)‖₊ : ENNReal) =
          ⨆ p ∈ S ∪ T, (‖CliffordSelf.ofCl (f p)‖₊ : ENNReal)) →
        (∃ C, IsCompact C ∧ C ⊆ Ω ∧ S ∪ T ⊆ C) →
        ENNReal.ofReal (ckMetricConstant n) * biBallDistSet Ω T ≤ biBallDistSet Ω S :=
  Iff.rfl

/-- **[BPdom, Theorem 2.11], p. 8**: a domain which is metrically convex w.r.t. `δ_Ω` satisfies the
strong continuity principle w.r.t. `δ_Ω`. -/
theorem theorem_2_11 {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (h : IsCKMetricallyConvex Ω) : IsCKStrongContinuityPrinciple Ω :=
  h.isCKStrongContinuityPrinciple

/-- **[BPdom, Definition 2.12], p. 8**: `Ω` is biregularly convex iff for each compact `K ⊆ Ω` the
biregularly convex hull `K̂_Ω` is compact. -/
theorem definition_2_12 {n : ℕ} (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    IsCKBiregularlyConvex Ω ↔ IsFamilyConvex Ω
      ((fun f p => CliffordSelf.ofCl (f p)) '' {f | IsCKBiregular Ω f}) :=
  Iff.rfl

/-- **[BPdom, Proposition 2.13 (i)], p. 8**: if `Ω` is `F`-convex and `F' ⊇ F`, then `Ω` is
`F'`-convex. -/
theorem proposition_2_13_i {X V : Type*} [TopologicalSpace X] [T2Space X]
    [SeminormedAddCommGroup V] {Ω : Set X} (hΩ : IsOpen Ω) {F F' : Set (X → V)}
    (h : IsFamilyConvex Ω F) (hFF : F ⊆ F') (hF' : ∀ f ∈ F', ContinuousOn f Ω) :
    IsFamilyConvex Ω F' :=
  h.mono hΩ hFF hF'

/-- **[BPdom, Proposition 2.13 (ii)], p. 8**: if `Ω` is `F`-convex and `F'` is dense in `F`, then
`Ω` is `F'`-convex. -/
theorem proposition_2_13_ii {X V : Type*} [TopologicalSpace X] [T2Space X]
    [SeminormedAddCommGroup V] {Ω : Set X} (hΩ : IsOpen Ω) {F F' : Set (X → V)}
    (h : IsFamilyConvex Ω F)
    (hdense : ∀ f ∈ F, ∀ K ⊆ Ω, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ f' ∈ F', ∀ p ∈ K, ‖f' p - f p‖ < ε)
    (hF' : ∀ f ∈ F', ContinuousOn f Ω) : IsFamilyConvex Ω F' :=
  h.of_dense hΩ hdense hF'

/-- **[BPdom, Theorem 2.14], p. 8**: a domain which satisfies the strong continuity principle
w.r.t. `δ_Ω` is biregularly convex. -/
theorem theorem_2_14 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (h : IsCKStrongContinuityPrinciple Ω) : IsCKBiregularlyConvex Ω :=
  h.isCKBiregularlyConvex hn hΩ

/-! ## §3: geometric properties -/

/-- **[BPdom, Theorem 3.7], p. 10**: a biregularly convex domain is `PSC⁺(Ω)`-convex. -/
theorem theorem_3_7 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (h : IsCKBiregularlyConvex Ω) : IsCKPSCConvex Ω :=
  h.isCKPSCConvex hn hΩ

/-- **[BPdom, Theorem 3.10], p. 11**: a `PSC⁺(Ω)`-convex domain satisfies the weak continuity
principle. -/
theorem theorem_3_10 {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (h : IsCKPSCConvex Ω) : IsCKWeakContinuityPrinciple Ω :=
  h.isCKWeakContinuityPrinciple

/-- **[BPdom, Theorem 3.14], p. 13**: a domain with a positive, continuous plurisubconstant
exhaustion function is `PSC⁺(Ω)`-convex. -/
theorem theorem_3_14 {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ} (h : IsCKPSCExhaustion Ω φ) :
    IsCKPSCConvex Ω :=
  h.isCKPSCConvex

/-- **[BPdom, Proposition 3.8], p. 10**: a geometrically convex domain is `PSC⁺(Ω)`-convex. -/
theorem proposition_3_8 {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) : IsCKPSCConvex Ω :=
  isCKPSCConvex_of_convex hΩo hΩc

/-- **[BPdom, proof of Proposition 3.8], p. 10, as printed**: "geometrical convexity is equivalent
with `ℒ`-convexity, where `ℒ` stands for the real linear functions on `ℝ^{m+k+2}`" fails: some open
convex domain is not `ℒ`-convex. -/
theorem proposition_3_8_printed {n : ℕ} :
    ¬ ∀ Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)), IsOpen Ω → IsConnected Ω →
      Convex ℝ Ω → ∀ K ⊆ Ω, IsCompact K → ∃ C, IsCompact C ∧ C ⊆ Ω ∧
        familyConvexHull Ω (linearFunctions (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
          K ⊆ C :=
  not_forall_exists_isCompact_familyConvexHull_linear_subset

/-- **[BPdom, Definition 3.11], p. 11**: `Ω` is plurisubconstant iff `(δ_Ω(x, y))⁻¹` is
plurisubconstant in `Ω`. -/
theorem definition_3_11 {n : ℕ} (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    IsCKPlurisubconstantDomain Ω ↔
      IsPlurisubconstantOn (fun z => ((((biBallDist Ω z)⁻¹).toReal : ℝ) : EReal)) Ω :=
  Iff.rfl

/-- **[BPdom, Theorem 3.12], p. 11**: a domain which satisfies the weak continuity principle is
plurisubconstant. -/
theorem theorem_3_12 {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (h : IsCKWeakContinuityPrinciple Ω) : IsCKPlurisubconstantDomain Ω :=
  h.isCKPlurisubconstantDomain hΩ

/-- **[BPdom, Theorem 3.13], p. 12**: a plurisubconstant domain has a continuous `ψ ∈ PSC⁺(Ω)`
with `Ω_{c,ψ} = {(x, y) ∈ Ω : ψ(x, y) < c}` relatively compact in `Ω` for each `c ∈ ℝ`. -/
theorem theorem_3_13 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (h : IsCKPlurisubconstantDomain Ω) : ∃ ψ, IsCKPSCExhaustion Ω ψ :=
  h.exists_isCKPSCExhaustion hn hΩ

/-- **[BPdom, Theorem 3.15], p. 13**: for a domain `Ω`, (a) `Ω` is plurisubconstant; (b) `Ω` has a
positive, continuous plurisubconstant exhaustion function; (c) `Ω` is convex w.r.t. the positive
plurisubconstant functions; (d) `Ω` satisfies the weak continuity principle — are equivalent;
moreover a domain of biregularity has all the properties (a) to (d). -/
theorem theorem_3_15 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) :
    List.TFAE [IsCKPlurisubconstantDomain Ω, ∃ ψ, IsCKPSCExhaustion Ω ψ, IsCKPSCConvex Ω,
      IsCKWeakContinuityPrinciple Ω] ∧
      (IsCKDomainOfBiregularity Ω → IsCKPlurisubconstantDomain Ω ∧
        (∃ ψ, IsCKPSCExhaustion Ω ψ) ∧ IsCKPSCConvex Ω ∧ IsCKWeakContinuityPrinciple Ω) :=
  isCKPlurisubconstantDomain_tfae hn hΩ

/-! ## §4: biregular existence domains -/

/-- **[BPdom, Definition 4.1 (i)], p. 13**: `Ω` is a weak biregular existence domain for `f` iff
for each biregular `F` in a domain `Ω' ⊋ Ω`, `F|_Ω ≠ f`. -/
theorem definition_4_1_i {n : ℕ} (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    IsCKWeakBiregularExistenceDomain Ω f ↔
      ∀ Ω' : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)), IsOpen Ω' → IsConnected Ω' →
        Ω ⊂ Ω' → ∀ F, IsCKBiregular Ω' F → ¬ EqOn F f Ω :=
  Iff.rfl

/-- **[BPdom, Definition 4.1 (ii)], pp. 13–14**: `Ω` is a biregular existence domain for `f` iff
for each pair `(U₁, U₂)` of domains with `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` and each biregular `F` in `U₁`,
`F|_{U₂} ≠ f|_{U₂}`. -/
theorem definition_4_1_ii {n : ℕ} (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    IsCKBiregularExistenceDomain Ω f ↔
      ∀ U₁ U₂ : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)), IsOpen U₁ →
        IsConnected U₁ → IsOpen U₂ → IsConnected U₂ → U₂ ⊆ Ω ∩ U₁ → Ω ∩ U₁ ≠ U₁ →
          ∀ F, IsCKBiregular U₁ F → ¬ EqOn F f U₂ :=
  Iff.rfl

/-- **[BPdom, Remark 4.2], p. 14**: a BED is also a WBED. -/
theorem remark_4_2_i {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h : IsCKBiregularExistenceDomain Ω f) : IsCKWeakBiregularExistenceDomain Ω f :=
  h.isCKWeakBiregularExistenceDomain hΩo hΩc

/-- **[BPdom, Remark 4.2], p. 14**: a BED is also a DB. -/
theorem remark_4_2_ii {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (h : IsCKBiregularExistenceDomain Ω f) :
    IsCKDomainOfBiregularity Ω :=
  h.isCKDomainOfBiregularity hf

/-- **[BPdom, Remark 4.2], p. 14**: a WBED is also a WDB. -/
theorem remark_4_2_iii {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (h : IsCKWeakBiregularExistenceDomain Ω f) :
    IsCKWeakDomainOfBiregularity Ω :=
  h.isCKWeakDomainOfBiregularity hf

/-- **[BPdom, Remark 4.2], p. 14**: under the additional assumption of the local connectedness of
`Ω` (here: at the boundary), a BED for `f` is the same as a WBED for `f`. -/
theorem remark_4_2_iff_of_locallyConnected {n : ℕ}
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hloc : IsLocallyConnectedAtFrontier Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) :
    IsCKBiregularExistenceDomain Ω f ↔ IsCKWeakBiregularExistenceDomain Ω f :=
  isCKBiregularExistenceDomain_iff_isCKWeakBiregularExistenceDomain hΩo hΩc hloc hf

/-- **[BPdom, Definition 4.3], p. 14**: `f ∈ ₂B(Ω)` iff (i) `f` is biregular in `Ω`;
(ii) `|f·f| = |f|²`; (iii) all the functions `f^{2ⁿ}` satisfy (i) and (ii). -/
theorem definition_4_3 {n : ℕ} (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    f ∈ ckSquareBiregularFamily Ω ↔ ∀ k : ℕ, IsCKBiregular Ω (f ^ 2 ^ k) ∧ ∀ p ∈ Ω,
      ‖CliffordSelf.ofCl ((f ^ 2 ^ k) p * (f ^ 2 ^ k) p)‖ =
        ‖CliffordSelf.ofCl ((f ^ 2 ^ k) p)‖ ^ 2 :=
  Iff.rfl

/-- **[BPdom, §4.2], p. 14**: `₂B`-convexity implies the biregular convexity. -/
theorem paragraph_4_2 {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (h : IsCKSquareBiregularConvex Ω) : IsCKBiregularlyConvex Ω :=
  h.isCKBiregularlyConvex hΩ

/-- **[BPdom, Theorem 4.4], p. 14**: if the domain `Ω` is `₂B(Ω)`-convex then there exists a
biregular function in `Ω` for which `Ω` is a biregular existence domain. -/
theorem theorem_4_4 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (h : IsCKSquareBiregularConvex Ω) :
    ∃ f, IsCKBiregular Ω f ∧ IsCKBiregularExistenceDomain Ω f :=
  exists_isCKBiregularExistenceDomain hn hΩo hΩc h

/-- **[BPdom, Examples 4.5 (i)], p. 14**: the cartesian product of a left-monogenic and a
right-monogenic existence domain in `ℝ^{m+1}` and `ℝ^{k+1}` respectively becomes a biregular
existence domain in `ℝ^{m+k+2}`. -/
theorem examples_4_5_i {n : ℕ} {Ω₁ Ω₂ : Set (EuclideanPoint (n + 1))} (hΩ₁ : IsOpen Ω₁)
    (hΩ₂ : IsOpen Ω₂) (h₁ : ∃ g, IsCKMonogenicOn Ω₁ g ∧ IsCKMonogenicExistenceDomain Ω₁ g)
    (h₂ : ∃ h, IsCKRightMonogenicOn Ω₂ h ∧ IsCKRightMonogenicExistenceDomain Ω₂ h) :
    ∃ F, IsCKBiregular (Ω₁ ×ˢ Ω₂) F ∧ IsCKBiregularExistenceDomain (Ω₁ ×ˢ Ω₂) F :=
  exists_isCKBiregularExistenceDomain_prod hΩ₁ hΩ₂ h₁ h₂

end CliffordAnalysis.BPdom
