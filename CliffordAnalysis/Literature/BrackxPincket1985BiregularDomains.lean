/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularBounded
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularHartogs

/-!
# [BPdom]: Domains of biregularity in Clifford analysis

F. Brackx and W. Pincket, "Domains of biregularity in Clifford analysis," *Supplemento ai
Rendiconti del Circolo Matematico di Palermo*, Serie II, 9, 21–35, 1985 (Zbl 0597.30058); read
from the typescript, 15 pp., which cites [BPbm] as to appear.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library: the elementary properties of `F`-convex hulls
(`familyConvexHull`) and of subconstant functions (`IsSubconstantOn`).

Where the formal statement departs from the paper:

* the `F`-convex hull is defined for any family `F` of functions with values in a normed space,
  the supremum over `K` taken in `ℝ≥0∞`; Proposition 2.6 (iv) holds without `K̂(F)` compact;
* functions `ℝ^{m+k+2} ⊇ ω → ℝ ∪ {−∞}` take values in `EReal`, and the space is any Hausdorff
  space;
* in Remark 3.2 `A = Cl_{0,n}`, `n ≥ 1`, and `D` is the CK operator on `ℝ^{n+1}`;
* Proposition 2.6 (i) and Remark 3.6 need the joint continuity of biregular functions, which the
  Hartogs theorem ([BP84, Theorem 2.4], `FunctionTheory/CK/CKBiregularHartogs.lean`) gives; Remark 3.6
  is stated with `n ≥ 1`;
* not stated: Proposition 2.6 (ii), the boundedness of `K̂(F)`, which rests on the paper's standing
  condition that `F` contain the hypercomplex variables `ξᵢ`, `ηⱼ` (p. 5), not part of
  `familyConvexHull`;
  Definitions 1.2, 2.7, 2.10, 2.12, 3.9, 3.11, 4.1, 4.3, Lemmas 2.1–2.4, Propositions 2.8, 2.13 and
  3.8 and Theorems 2.9, 2.11, 2.14, 3.7, 3.10, 3.12–3.15 and 4.4, which rest on the Taylor series of
  biregular functions in bi-balls ([BP86, Theorem 4.1]) and on the Hartogs theorem ([BP84, Theorem
  2.4]), both now proved; they are not yet formalized.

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

end CliffordAnalysis.BPdom
