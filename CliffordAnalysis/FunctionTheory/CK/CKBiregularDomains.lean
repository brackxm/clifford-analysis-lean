/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularHartogs
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularSeries
public import CliffordAnalysis.FunctionTheory.CK.CKFueterPolynomial
public import ClassicalAnalysis.Sphere.BiBallDistance
public import ClassicalAnalysis.Topology.LocallyConnectedFrontier

/-!
# Domains of biregularity and biregular existence domains

[BPdom, §§1.3, 4]: for `Ω ⊆ ℝ^{n+1} × ℝ^{n+1}` a domain (open and connected),

* `IsCKDomainOfBiregularity Ω` — **a domain of biregularity** [BPdom, Definition 1.2 (i)]: there are
  no domains `U₁`, `U₂` with `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` such that every biregular function in `Ω`
  coincides on `U₂` with a biregular function in `U₁`; `IsCKWeakDomainOfBiregularity Ω` — a weak
  one (Definition 1.2 (ii)): for every domain `Ω̃ ⊋ Ω` some biregular function in `Ω` is not the
  restriction of a biregular function in `Ω̃`; a domain of biregularity is a weak one
  (`IsCKDomainOfBiregularity.isCKWeakDomainOfBiregularity`);
* `IsCKBiregularExistenceDomain Ω f`, `IsCKWeakBiregularExistenceDomain Ω f` — **(weak)
  biregular existence domains** for `f` [BPdom, Definition 4.1], and the implications of
  [BPdom, Remark 4.2]: a BED is a WBED, a (W)BED a (W)DB;
* **the weak and the strong notions coincide** [BPdom, §1.3, Remark 4.2] on a domain locally
  connected at the boundary (`ClassicalAnalysis.IsLocallyConnectedAtFrontier`), the reading of the
  paper's "locally connected", which every open subset of `ℝ^{2n+2}` is: a WDB is a DB
  (`IsCKWeakDomainOfBiregularity.isCKDomainOfBiregularity`,
  `isCKDomainOfBiregularity_iff_isCKWeakDomainOfBiregularity`), a WBED for a biregular `f` a BED
  (`IsCKWeakBiregularExistenceDomain.isCKBiregularExistenceDomain`,
  `isCKBiregularExistenceDomain_iff_isCKWeakBiregularExistenceDomain`). If `U₁`, `U₂` contradicted
  it, the component `W` of `Ω ∩ U₁` through `U₂` has a point `q ∈ U₁ ∩ ∂Ω` in its closure, and a
  neighbourhood `V ⊆ U₁` of `q` with `V ∩ Ω` connected lies, on `Ω`, in `W`; with `C` the
  component of `V` through `q`, every extension `F` agrees with `f` on `C ∩ Ω` by the identity
  theorem (`eqOn_connectedComponentIn_of_isCKBiregular`), and the two glue to a biregular
  function in the domain `Ω ∪ C ⊋ Ω` (`exists_isCKBiregular_union_eqOn`);
* `ckSquareBiregularFamily Ω` — **the family `₂B(Ω)`** [BPdom, Definition 4.3]: the biregular `f`
  with `|f·f|₀ = |f|₀²` whose powers `f^{2ⁿ}` share both properties; its convex hulls
  (`ckSquareBiregularHull`), and `₂B(Ω)`-convexity (`IsCKSquareBiregularConvex`), which implies
  the biregular convexity (`IsCKSquareBiregularConvex.isCKBiregularlyConvex`);
* `exists_isCKBiregularExistenceDomain` — **[BPdom, Theorem 4.4]**: a `₂B(Ω)`-convex domain is the
  biregular existence domain of some biregular function.

From §§2–3, with `δ_Ω` the bi-ball distance and `c_{m,k} = 1/(n(n + 3))` (`ckMetricConstant`):

* `IsCKMetricallyConvex` (Definition 2.7), `IsCKStrongContinuityPrinciple` (Definition 2.10) and
  **Theorem 2.11**, metric convexity implies the SCP
  (`IsCKMetricallyConvex.isCKStrongContinuityPrinciple`); `IsCKBiregularlyConvex`
  (Definition 2.12);
* `ckPositivePlurisubconstant` (`PSC⁺(Ω)`), `IsCKPSCConvex` (§3.2) and **Theorem 3.7**, a
  biregularly convex domain is `PSC⁺(Ω)`-convex (`IsCKBiregularlyConvex.isCKPSCConvex`, by
  Remark 3.6); `IsCKWeakContinuityPrinciple` (Definition 3.9) and **Theorem 3.10**
  (`IsCKPSCConvex.isCKWeakContinuityPrinciple`); `IsCKPSCExhaustion` and **Theorem 3.14**
  (`IsCKPSCExhaustion.isCKPSCConvex`).

## The proof of Theorem 4.4

The paper refers the proof to [DBP, Theorems 4.5–4.7] (domains of monogenicity); here it is the
classical construction of Cartan and Thullen, the powers `f^{2ᴺ}` doing the work of the powers of
holomorphic functions. With `δ_Ω` the bi-ball distance (`ClassicalAnalysis.biBallDist`), let `(d_i)`
be dense in `Ω` and let `p_j = d_{i(j)}` run through every `d_i` infinitely often. Recursively,
with compact `L_j ⊆ Ω` exhausting `Ω` and `K_j = L̂_j` their (compact) `₂B`-hulls: the bi-ball
`B(p_j, δ_Ω(p_j))` is not contained in `K_j`, so some `z_j` of it lies outside `K_j`, and some
`g_j ∈ ₂B(Ω)` has `|g_j(z_j)|₀ > s_j = sup_{L_j} |g_j|₀ ≥ sup_{K_j} |g_j|₀`. With
`c = 2/(|g_j(z_j)|₀ + s_j)` and `N` large, `h_j = (c g_j)^{2ᴺ}` has `|h_j|₀ = (c |g_j|₀)^{2ᴺ}`
(`norm_ofCl_pow_two_pow`) at most `2^{−j}` on `K_j` and at least `j + 1 + ∑_{i<j} |h_i(z_j)|₀` at
`z_j` (`exists_ckSquareBiregular_step`); `L_{j+1} ⊇ K_j ∪ {z_j}`. The series `f = ∑ h_j`
converges normally on the compact subsets of `Ω` and `|f(z_j)|₀ ≥ j`. If `F` biregular in `U₁`
agreed with `f` on `U₂`, it would agree with it on the component `W` of `Ω ∩ U₁` containing `U₂`
(both are real-analytic, [BP84, Theorem 2.4]); `W ≠ U₁` has a boundary point `q ∈ U₁ ∖ Ω`, and a
`d_i ∈ W` near `q` has `B̄(d_i, δ_Ω(d_i)) × B̄(⋯)` compact in `U₁` with `B(d_i, δ_Ω(d_i)) ⊆ W`, where
`|f| = |F|` would be bounded while `|f(z_j)|₀ ≥ j` for the infinitely many `j` with `p_j = d_i`.

`|·|₀` is `‖CliffordSelf.ofCl ·‖`, as in [BPdom]; the hulls of `₂B(Ω)` and of the biregular
functions are taken with it (`ckSquareBiregularHull`, `ckBiregularHull`). The paper's `m, k ≤ n`
with `1 ≤ m, k` are `m = k = n ≥ 1`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ENNReal

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## Domains of biregularity, biregular existence domains -/

/-- **A domain of biregularity (DB)** [BPdom, Definition 1.2 (i), p. 3]: there are no domains
`U₁`, `U₂` with `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` such that every biregular function in `Ω` coincides on `U₂`
with a biregular function in `U₁`. -/
def IsCKDomainOfBiregularity (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) : Prop :=
  ¬ ∃ U₁ U₂ : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)),
    IsOpen U₁ ∧ IsConnected U₁ ∧ IsOpen U₂ ∧ IsConnected U₂ ∧ U₂ ⊆ Ω ∩ U₁ ∧ Ω ∩ U₁ ≠ U₁ ∧
      ∀ f, IsCKBiregular Ω f → ∃ F, IsCKBiregular U₁ F ∧ EqOn F f U₂

/-- **A weak domain of biregularity (WDB)** [BPdom, Definition 1.2 (ii), p. 3]: for each domain
`Ω̃ ⊋ Ω` some biregular function in `Ω` is not the restriction to `Ω` of a biregular function in
`Ω̃`. -/
def IsCKWeakDomainOfBiregularity (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    Prop :=
  ∀ Ω' : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)), IsOpen Ω' → IsConnected Ω' →
    Ω ⊂ Ω' → ∃ f, IsCKBiregular Ω f ∧ ∀ F, IsCKBiregular Ω' F → ¬ EqOn F f Ω

/-- **A weak biregular existence domain (WBED) for `f`** [BPdom, Definition 4.1 (i), p. 13]: for
each biregular `F` in a domain `Ω' ⊋ Ω`, `F|_Ω ≠ f`. -/
def IsCKWeakBiregularExistenceDomain (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ∀ Ω' : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)), IsOpen Ω' → IsConnected Ω' →
    Ω ⊂ Ω' → ∀ F, IsCKBiregular Ω' F → ¬ EqOn F f Ω

/-- **A biregular existence domain (BED) for `f`** [BPdom, Definition 4.1 (ii), pp. 13–14]: for
each pair of domains `U₁`, `U₂` with `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` and each biregular `F` in `U₁`,
`F|_{U₂} ≠ f|_{U₂}`. -/
def IsCKBiregularExistenceDomain (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ∀ U₁ U₂ : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)), IsOpen U₁ → IsConnected U₁ →
    IsOpen U₂ → IsConnected U₂ → U₂ ⊆ Ω ∩ U₁ → Ω ∩ U₁ ≠ U₁ →
      ∀ F, IsCKBiregular U₁ F → ¬ EqOn F f U₂

/-- **A DB is a WDB** [BPdom, §1.3, p. 3]: take `U₁ = Ω̃`, `U₂ = Ω`. -/
theorem IsCKDomainOfBiregularity.isCKWeakDomainOfBiregularity
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (h : IsCKDomainOfBiregularity Ω) : IsCKWeakDomainOfBiregularity Ω := by
  intro Ω' hΩ'o hΩ'c hss
  by_contra hne
  push Not at hne
  refine h ⟨Ω', Ω, hΩ'o, hΩ'c, hΩo, hΩc, fun p hp => ⟨hp, hss.1 hp⟩, ?_, fun f hf => ?_⟩
  · rw [inter_eq_left.2 hss.1]; exact hss.ne
  · obtain ⟨F, hF, hEq⟩ := hne f hf
    exact ⟨F, hF, hEq⟩

/-- **[BPdom, Remark 4.2], p. 14**: a BED for `f` is a WBED for `f`. -/
theorem IsCKBiregularExistenceDomain.isCKWeakBiregularExistenceDomain
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h : IsCKBiregularExistenceDomain Ω f) : IsCKWeakBiregularExistenceDomain Ω f := by
  intro Ω' hΩ'o hΩ'c hss F hF
  refine h Ω' Ω hΩ'o hΩ'c hΩo hΩc (fun p hp => ⟨hp, hss.1 hp⟩) ?_ F hF
  rw [inter_eq_left.2 hss.1]; exact hss.ne

/-- **[BPdom, Remark 4.2], p. 14**: a BED for a biregular `f` is a DB. -/
theorem IsCKBiregularExistenceDomain.isCKDomainOfBiregularity
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (h : IsCKBiregularExistenceDomain Ω f) :
    IsCKDomainOfBiregularity Ω := by
  rintro ⟨U₁, U₂, hU₁o, hU₁c, hU₂o, hU₂c, hsub, hne, hext⟩
  obtain ⟨F, hF, hEq⟩ := hext f hf
  exact h U₁ U₂ hU₁o hU₁c hU₂o hU₂c hsub hne F hF hEq

/-- **[BPdom, Remark 4.2], p. 14**: a WBED for a biregular `f` is a WDB. -/
theorem IsCKWeakBiregularExistenceDomain.isCKWeakDomainOfBiregularity
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (h : IsCKWeakBiregularExistenceDomain Ω f) :
    IsCKWeakDomainOfBiregularity Ω := fun Ω' hΩ'o hΩ'c hss =>
  ⟨f, hf, h Ω' hΩ'o hΩ'c hss⟩

/-! ## The weak and the strong notions on domains locally connected at the boundary -/

/-- Biregularity on an open set passes to a function equal to a biregular one there. -/
theorem IsCKBiregular.congr {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (h : EqOn g f Ω) : IsCKBiregular Ω g := by
  refine ⟨fun y => (hf.1 y).congr fun x hx => congrArg _ (h hx),
    fun x => (hf.2.1 x).congr fun y hy => congrArg _ (h hy), fun p hp => ?_, fun p hp => ?_⟩
  · have he : (fun x => 𝔈 n (g (x, p.2))) =ᶠ[𝓝 p.1] fun x => 𝔈 n (f (x, p.2)) :=
      Filter.eventually_of_mem ((isOpen_slice_left hΩ p.2).mem_nhds (by simpa using hp))
        fun x hx => congrArg _ (h hx)
    have h0 := hf.2.2.1 p hp
    simp only [ckPointDirac, ckPartial] at h0 ⊢
    rwa [he.fderiv_eq]
  · have he : (fun y => 𝔈 n (g (p.1, y))) =ᶠ[𝓝 p.2] fun y => 𝔈 n (f (p.1, y)) :=
      Filter.eventually_of_mem ((isOpen_slice_right hΩ p.1).mem_nhds (by simpa using hp))
        fun y hy => congrArg _ (h hy)
    have h0 := hf.2.2.2 p hp
    simp only [ckPointRightDirac, ckPartial] at h0 ⊢
    rwa [he.fderiv_eq]

/-- A function biregular on two open sets is biregular on their union. -/
theorem IsCKBiregular.union {A B : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hA : IsOpen A) (hB : IsOpen B)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hfA : IsCKBiregular A f) (hfB : IsCKBiregular B f) : IsCKBiregular (A ∪ B) f := by
  refine ⟨fun y => contDiffOn_of_locally_contDiffOn fun x hx => ?_,
    fun x => contDiffOn_of_locally_contDiffOn fun y hy => ?_,
    fun p hp => hp.elim (hfA.2.2.1 p) (hfB.2.2.1 p),
    fun p hp => hp.elim (hfA.2.2.2 p) (hfB.2.2.2 p)⟩
  · rcases hx with hx | hx
    · exact ⟨_, isOpen_slice_left hA y, hx, (hfA.1 y).mono inter_subset_right⟩
    · exact ⟨_, isOpen_slice_left hB y, hx, (hfB.1 y).mono inter_subset_right⟩
  · rcases hy with hy | hy
    · exact ⟨_, isOpen_slice_right hA x, hy, (hfA.2.1 x).mono inter_subset_right⟩
    · exact ⟨_, isOpen_slice_right hB x, hy, (hfB.2.1 x).mono inter_subset_right⟩

/-- **Gluing**: for `f` biregular in the open `Ω` and `F` biregular in the open `C`, equal on
`C ∩ Ω`, the function equal to `f` on `Ω` and to `F` on `C` is biregular in `Ω ∪ C`. -/
theorem exists_isCKBiregular_union_eqOn
    {Ω C : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hC : IsOpen C)
    {f F : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (hF : IsCKBiregular C F) (h : EqOn F f (C ∩ Ω)) :
    ∃ G, IsCKBiregular (Ω ∪ C) G ∧ EqOn G f Ω := by
  classical
  refine ⟨Ω.piecewise f F, (hf.congr hΩ fun p hp => piecewise_eq_of_mem _ _ _ hp).union hΩ hC
    (hF.congr hC fun p hp => ?_), fun p hp => piecewise_eq_of_mem _ _ _ hp⟩
  by_cases hpΩ : p ∈ Ω
  · rw [piecewise_eq_of_mem _ _ _ hpΩ, h ⟨hp, hpΩ⟩]
  · exact piecewise_eq_of_notMem _ _ _ hpΩ

/-- **The identity theorem on a component**: for `f` biregular in `Ω` and `F` biregular in `U₁`,
equal on an open `U₂ ⊆ Ω ∩ U₁` through `u₀`, `F = f` on the component of `Ω ∩ U₁` through `u₀`;
both are real-analytic ([BP84, Theorem 2.4]). -/
theorem eqOn_connectedComponentIn_of_isCKBiregular
    {Ω U₁ U₂ : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub : U₂ ⊆ Ω ∩ U₁)
    {f F : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (hF : IsCKBiregular U₁ F) (hEq : EqOn F f U₂)
    {u₀ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hu₀ : u₀ ∈ U₂) :
    EqOn F f (connectedComponentIn (Ω ∩ U₁) u₀) := by
  have hWsub : connectedComponentIn (Ω ∩ U₁) u₀ ⊆ Ω ∩ U₁ := connectedComponentIn_subset _ _
  have h := ((analyticOnNhd_of_isCKBiregular hU₁ hF).mono
      fun p hp => (hWsub hp).2).eqOn_of_preconnected_of_eventuallyEq
      ((analyticOnNhd_of_isCKBiregular hΩ hf).mono fun p hp => (hWsub hp).1)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn (hsub hu₀))
      (Filter.eventually_of_mem (hU₂.mem_nhds hu₀) fun p hp => by simp only [hEq hp])
  exact fun p hp => (𝔈 n).injective (h hp)

/-- **[BPdom, §1.3], p. 3**: on a domain locally connected at the boundary, a WDB is a DB. The
pair `U₁`, `U₂` that would contradict it yields a domain `Ω ∪ C ⊋ Ω`, `C ⊆ U₁` a neighbourhood
of a boundary point of `Ω`, to which every biregular function in `Ω` extends. -/
theorem IsCKWeakDomainOfBiregularity.isCKDomainOfBiregularity
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hloc : IsLocallyConnectedAtFrontier Ω)
    (h : IsCKWeakDomainOfBiregularity Ω) : IsCKDomainOfBiregularity Ω := by
  rintro ⟨U₁, U₂, hU₁o, hU₁c, hU₂o, hU₂c, hsub, hne, hext⟩
  obtain ⟨u₀, hu₀⟩ := hU₂c.nonempty
  obtain ⟨C, hCo, hCU, hss, hconn, hCW⟩ :=
    exists_isConnected_union_of_isLocallyConnectedAtFrontier hΩo hΩc hU₁o hU₁c.isPreconnected
      hloc (hsub hu₀) fun h' => hne (Subset.antisymm inter_subset_right fun p hp => ⟨h' hp, hp⟩)
  obtain ⟨f, hf, hnot⟩ := h (Ω ∪ C) (hΩo.union hCo) hconn hss
  obtain ⟨F, hF, hEq⟩ := hext f hf
  have hW := eqOn_connectedComponentIn_of_isCKBiregular hΩo hU₁o hU₂o hsub hf hF hEq hu₀
  obtain ⟨G, hG, hGf⟩ := exists_isCKBiregular_union_eqOn hΩo hCo hf (hF.mono hCU)
    fun p hp => hW (hCW hp)
  exact hnot G hG hGf

/-- **[BPdom, §1.3], p. 3**: on a domain locally connected at the boundary, the DB are the
WDB. -/
theorem isCKDomainOfBiregularity_iff_isCKWeakDomainOfBiregularity
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hloc : IsLocallyConnectedAtFrontier Ω) :
    IsCKDomainOfBiregularity Ω ↔ IsCKWeakDomainOfBiregularity Ω :=
  ⟨fun h => h.isCKWeakDomainOfBiregularity hΩo hΩc,
    fun h => h.isCKDomainOfBiregularity hΩo hΩc hloc⟩

/-- **[BPdom, Remark 4.2], p. 14**: on a domain locally connected at the boundary, a WBED for a
biregular `f` is a BED for `f`. -/
theorem IsCKWeakBiregularExistenceDomain.isCKBiregularExistenceDomain
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hloc : IsLocallyConnectedAtFrontier Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (h : IsCKWeakBiregularExistenceDomain Ω f) :
    IsCKBiregularExistenceDomain Ω f := by
  intro U₁ U₂ hU₁o hU₁c hU₂o hU₂c hsub hne F hF hEq
  obtain ⟨u₀, hu₀⟩ := hU₂c.nonempty
  obtain ⟨C, hCo, hCU, hss, hconn, hCW⟩ :=
    exists_isConnected_union_of_isLocallyConnectedAtFrontier hΩo hΩc hU₁o hU₁c.isPreconnected
      hloc (hsub hu₀) fun h' => hne (Subset.antisymm inter_subset_right fun p hp => ⟨h' hp, hp⟩)
  have hW := eqOn_connectedComponentIn_of_isCKBiregular hΩo hU₁o hU₂o hsub hf hF hEq hu₀
  obtain ⟨G, hG, hGf⟩ := exists_isCKBiregular_union_eqOn hΩo hCo hf (hF.mono hCU)
    fun p hp => hW (hCW hp)
  exact h (Ω ∪ C) (hΩo.union hCo) hconn hss G hG hGf

/-- **[BPdom, Remark 4.2], p. 14**: on a domain locally connected at the boundary, the BED for a
biregular `f` are the WBED for `f`. -/
theorem isCKBiregularExistenceDomain_iff_isCKWeakBiregularExistenceDomain
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hloc : IsLocallyConnectedAtFrontier Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) :
    IsCKBiregularExistenceDomain Ω f ↔ IsCKWeakBiregularExistenceDomain Ω f :=
  ⟨fun h => h.isCKWeakBiregularExistenceDomain hΩo hΩc,
    fun h => h.isCKBiregularExistenceDomain hΩo hΩc hloc hf⟩

/-! ## Algebra of biregular functions -/

/-- Real multiples of biregular functions are biregular. -/
theorem IsCKBiregular.const_smul {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (c : ℝ) : IsCKBiregular Ω fun z => c • f z := by
  refine ⟨fun y => ?_, fun x => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simpa only [map_smul] using (hf.1 y).const_smul c
  · simpa only [map_smul] using (hf.2.1 x).const_smul c
  · have hd : DifferentiableAt ℝ (fun x => 𝔈 n (f (x, p.2))) p.1 :=
      ((hf.1 p.2).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_slice_left hΩ p.2).mem_nhds (by simpa using hp))
    rw [ckPointDirac_smul hd, hf.2.2.1 p hp, smul_zero]
  · have hd : DifferentiableAt ℝ (fun y => 𝔈 n (f (p.1, y))) p.2 :=
      ((hf.2.1 p.1).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_slice_right hΩ p.1).mem_nhds (by simpa using hp))
    have h0 := hf.2.2.2 p hp
    simp only [ckPointRightDirac, ckPartial_smul hd, smul_mul_assoc, ← Finset.smul_sum,
      ← smul_add] at h0 ⊢
    rw [h0, smul_zero]

/-- Finite sums of biregular functions are biregular. -/
theorem isCKBiregular_finset_sum {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ s, IsCKBiregular Ω (F i)) :
    IsCKBiregular Ω fun z => ∑ i ∈ s, F i z := by
  refine ⟨fun y => ?_, fun x => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · simp only [map_sum]; exact ContDiffOn.sum fun i hi => (hF i hi).1 y
  · simp only [map_sum]; exact ContDiffOn.sum fun i hi => (hF i hi).2.1 x
  · have hd : ∀ i ∈ s, DifferentiableAt ℝ (fun x => 𝔈 n (F i (x, z.2))) z.1 := fun i hi =>
      (((hF i hi).1 z.2).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_slice_left hΩ z.2).mem_nhds (by simpa using hz))
    have hpart : ∀ j, ckPartial j (fun x => ∑ i ∈ s, F i (x, z.2)) z.1 =
        ∑ i ∈ s, ckPartial j (fun x => F i (x, z.2)) z.1 := fun j => by
      apply (𝔈 n).injective
      simp only [coords_ckPartial, map_sum]
      rw [fderiv_fun_sum hd]
      simp
    simp only [ckPointDirac, hpart, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i hi => (hF i hi).2.2.1 z hz
  · have hd : ∀ i ∈ s, DifferentiableAt ℝ (fun y => 𝔈 n (F i (z.1, y))) z.2 := fun i hi =>
      (((hF i hi).2.1 z.1).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_slice_right hΩ z.1).mem_nhds (by simpa using hz))
    have hpart : ∀ j, ckPartial j (fun y => ∑ i ∈ s, F i (z.1, y)) z.2 =
        ∑ i ∈ s, ckPartial j (fun y => F i (z.1, y)) z.2 := fun j => by
      apply (𝔈 n).injective
      simp only [coords_ckPartial, map_sum]
      rw [fderiv_fun_sum hd]
      simp
    simp only [ckPointRightDirac, hpart, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i hi => (hF i hi).2.2.2 z hz

/-- The map from coordinates to `Cl_{0,n}` with its norm `|·|₀`. -/
def ckCoordToSelf (n : ℕ) : EuclideanCliffordCoordinates n →L[ℝ] CliffordSelf n :=
  LinearMap.toContinuousLinearMap
    (show EuclideanCliffordCoordinates n →ₗ[ℝ] CliffordSelf n from (𝔈 n).symm.toLinearMap)

theorem ckCoordToSelf_apply (a : EuclideanCliffordAlgebra n) :
    ckCoordToSelf n (𝔈 n a) = CliffordSelf.ofCl a := by
  change CliffordSelf.ofCl ((𝔈 n).symm (𝔈 n a)) = CliffordSelf.ofCl a
  rw [LinearEquiv.symm_apply_apply]

/-- The sup norm of the coordinates is at most `|·|₀`. -/
theorem norm_coords_le_norm_ofCl (a : EuclideanCliffordAlgebra n) :
    ‖𝔈 n a‖ ≤ ‖CliffordSelf.ofCl a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun s => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (CliffordSelf.ofCl a)),
    sq_norm_ofCl]
  refine Real.sqrt_le_sqrt ?_
  calc (𝔈 n a s) ^ 2 ≤ ∑ t, (𝔈 n a t) ^ 2 :=
        Finset.single_le_sum (f := fun t => (𝔈 n a t) ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ s)
    _ ≤ 2 ^ n * ∑ t, (𝔈 n a t) ^ 2 :=
        le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (one_le_pow₀ one_le_two)

theorem continuousOn_ofCl_of_isCKBiregular
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) : ContinuousOn (fun p => CliffordSelf.ofCl (f p)) Ω := by
  have h := (ckCoordToSelf n).continuous.comp_continuousOn
    (analyticOnNhd_of_isCKBiregular hΩ hf).continuousOn
  exact h.congr fun p _ => (ckCoordToSelf_apply (f p)).symm

/-! ## The family `₂B(Ω)` and convexity -/

/-- **The family `₂B(Ω)`** [BPdom, Definition 4.3, p. 14]: (i) `f` is biregular in `Ω`;
(ii) `|f·f|₀ = |f|₀²`; (iii) all the functions `f^{2ᵏ}` satisfy (i) and (ii) (`k = 0` is `f`). -/
def ckSquareBiregularFamily (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {f | ∀ k : ℕ, IsCKBiregular Ω (f ^ 2 ^ k) ∧ ∀ p ∈ Ω,
    ‖CliffordSelf.ofCl ((f ^ 2 ^ k) p * (f ^ 2 ^ k) p)‖ = ‖CliffordSelf.ofCl ((f ^ 2 ^ k) p)‖ ^ 2}

/-- **The `₂B(Ω)`-convex hull** of `K` [BPdom, §4.2, p. 14], with `|·|₀`. -/
def ckSquareBiregularHull (Ω K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :=
  familyConvexHull Ω ((fun f p => CliffordSelf.ofCl (f p)) '' ckSquareBiregularFamily Ω) K

/-- **The biregularly convex hull** `K̂_Ω` [BPdom, Definition 2.5, p. 5], with `|·|₀`. -/
def ckBiregularHull (Ω K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :=
  familyConvexHull Ω ((fun f p => CliffordSelf.ofCl (f p)) '' {f | IsCKBiregular Ω f}) K

/-- **`₂B(Ω)`-convexity** [BPdom, §4.2, p. 14]: every compact `K ⊆ Ω` has a compact hull. -/
def IsCKSquareBiregularConvex (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → IsCompact (ckSquareBiregularHull Ω K)

/-- **Biregular convexity** [BPdom, Definition 2.12, p. 7]: every compact `K ⊆ Ω` has a compact
biregularly convex hull. -/
def IsCKBiregularlyConvex (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → IsCompact (ckBiregularHull Ω K)

theorem ckSquareBiregularFamily_subset (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    ckSquareBiregularFamily Ω ⊆ {f | IsCKBiregular Ω f} := fun f hf => by
  simpa using (hf 0).1

/-- **`₂B`-convexity implies the biregular convexity** [BPdom, §4.2, p. 14]: `K̂_Ω` lies in the
compact `₂B`-hull and is relatively closed in `Ω`. -/
theorem IsCKSquareBiregularConvex.isCKBiregularlyConvex
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (h : IsCKSquareBiregularConvex Ω) : IsCKBiregularlyConvex Ω := by
  intro K hKΩ hK
  have hsub : ckBiregularHull Ω K ⊆ ckSquareBiregularHull Ω K :=
    familyConvexHull_anti (image_mono (ckSquareBiregularFamily_subset Ω)) K
  refine (h K hKΩ hK).of_isClosed_subset ?_ hsub
  refine isClosed_of_closure_subset fun q hq => ?_
  have hqΩ : q ∈ Ω :=
    (closure_minimal hsub (h K hKΩ hK).isClosed hq |> fun hq' => hq'.1)
  refine familyConvexHull_of_mem_closure hΩ (fun φ hφ => ?_) hqΩ hq
  obtain ⟨f, hf, rfl⟩ := hφ
  exact continuousOn_ofCl_of_isCKBiregular hΩ hf

/-- **`|f^{2ᵏ}|₀ = |f|₀^{2ᵏ}`** on `Ω` for `f ∈ ₂B(Ω)`. -/
theorem norm_ofCl_pow_two_pow {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckSquareBiregularFamily Ω) {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hp : p ∈ Ω) (k : ℕ) :
    ‖CliffordSelf.ofCl ((f ^ 2 ^ k) p)‖ = ‖CliffordSelf.ofCl (f p)‖ ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (f ^ 2 ^ (k + 1)) p = (f ^ 2 ^ k) p * (f ^ 2 ^ k) p := by
      rw [pow_succ, pow_mul, sq, Pi.mul_apply]
    rw [he, (hf k).2 p hp, ih, ← pow_mul, ← pow_succ]

/-! ## Metric convexity and the strong continuity principle -/

/-- **The constant `c_{m,k}`** [BPdom, Definition 2.7, p. 6]:
`min (1/(m(m + 3)), 1/(k(k + 3)))`, here `m = k = n`. -/
def ckMetricConstant (n : ℕ) : ℝ :=
  min (1 / ((n : ℝ) * (n + 3))) (1 / ((n : ℝ) * (n + 3)))

/-- **Metric convexity with respect to `δ_Ω`** [BPdom, Definition 2.7, pp. 5–6]: every compact
`K ⊆ Ω` has `δ_Ω(K̂_Ω) ≥ c_{m,k} δ_Ω(K)`. -/
def IsCKMetricallyConvex (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    ENNReal.ofReal (ckMetricConstant n) * biBallDistSet Ω K ≤ biBallDistSet Ω (ckBiregularHull Ω K)

/-- **The strong continuity principle with respect to `δ_Ω` (SCP)** [BPdom, Definition 2.10,
p. 8]: for each couple `(S, T)` of subsets of `Ω` with (i) `sup_T |f|₀ = sup_{S ∪ T} |f|₀` for all
biregular `f` and (ii) `S ∪ T` relatively compact in `Ω` (contained in a compact subset of `Ω`),
`δ_Ω(S) ≥ c_{m,k} δ_Ω(T)`. -/
def IsCKStrongContinuityPrinciple (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    Prop :=
  ∀ S T : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)), S ⊆ Ω → T ⊆ Ω →
    (∀ f, IsCKBiregular Ω f → ⨆ p ∈ T, (‖CliffordSelf.ofCl (f p)‖₊ : ℝ≥0∞) =
      ⨆ p ∈ S ∪ T, (‖CliffordSelf.ofCl (f p)‖₊ : ℝ≥0∞)) →
    (∃ C, IsCompact C ∧ C ⊆ Ω ∧ S ∪ T ⊆ C) →
    ENNReal.ofReal (ckMetricConstant n) * biBallDistSet Ω T ≤ biBallDistSet Ω S

/-- `sup` of a continuous `|f|₀` over the closure of `T ⊆ Ω` (closure in `Ω`) is its `sup` over
`T`. -/
theorem iSup_closure_le {Ω T : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hT : closure T ⊆ Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) :
    ⨆ p ∈ closure T, (‖CliffordSelf.ofCl (f p)‖₊ : ℝ≥0∞) ≤
      ⨆ p ∈ T, (‖CliffordSelf.ofCl (f p)‖₊ : ℝ≥0∞) := by
  have hcont := continuousOn_ofCl_of_isCKBiregular hΩ hf
  refine iSup₂_le fun q hq => ?_
  have hcq : ContinuousAt (fun r => ((‖CliffordSelf.ofCl (f r)‖₊ : NNReal) : ℝ≥0∞)) q :=
    ENNReal.continuous_coe.continuousAt.comp
      (continuous_nnNorm.continuousAt.comp (hcont.continuousAt (hΩ.mem_nhds (hT hq))))
  have hne : (𝓝[T] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
  refine le_of_tendsto (hcq.tendsto.mono_left (nhdsWithin_le_nhds (s := T))) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact le_iSup₂ (f := fun r (_ : r ∈ T) => (‖CliffordSelf.ofCl (f r)‖₊ : ℝ≥0∞)) r hr

/-- **[BPdom, Theorem 2.11], p. 8**: a domain which is metrically convex with respect to `δ_Ω`
satisfies the strong continuity principle with respect to `δ_Ω`: with `K = T̄`, `S ⊆ K̂_Ω`. -/
theorem IsCKMetricallyConvex.isCKStrongContinuityPrinciple
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (h : IsCKMetricallyConvex Ω) : IsCKStrongContinuityPrinciple Ω := by
  intro S T hSΩ hTΩ hsup ⟨C, hC, hCΩ, hST⟩
  have hTC : closure T ⊆ C := closure_minimal (subset_union_right.trans hST) hC.isClosed
  have hK : IsCompact (closure T) := hC.of_isClosed_subset isClosed_closure hTC
  have hSK : S ⊆ ckBiregularHull Ω (closure T) := by
    intro p hp
    refine ⟨hSΩ hp, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    calc (‖CliffordSelf.ofCl (f p)‖₊ : ℝ≥0∞)
        ≤ ⨆ q ∈ S ∪ T, (‖CliffordSelf.ofCl (f q)‖₊ : ℝ≥0∞) :=
          le_iSup₂ (f := fun q (_ : q ∈ S ∪ T) => (‖CliffordSelf.ofCl (f q)‖₊ : ℝ≥0∞)) p
            (Or.inl hp)
      _ = ⨆ q ∈ T, (‖CliffordSelf.ofCl (f q)‖₊ : ℝ≥0∞) := (hsup f hf).symm
      _ ≤ ⨆ q ∈ closure T, (‖CliffordSelf.ofCl (f q)‖₊ : ℝ≥0∞) :=
          iSup₂_mono' fun q hq => ⟨q, subset_closure hq, le_rfl⟩
  calc ENNReal.ofReal (ckMetricConstant n) * biBallDistSet Ω T
      = ENNReal.ofReal (ckMetricConstant n) * biBallDistSet Ω (closure T) := by
        rw [biBallDistSet_closure]
    _ ≤ biBallDistSet Ω (ckBiregularHull Ω (closure T)) := h _ (hTC.trans hCΩ) hK
    _ ≤ biBallDistSet Ω S := biBallDistSet_anti hSK

/-! ## Positive plurisubconstant functions -/

/-- **The family `PSC⁺(Ω)`** of positive plurisubconstant functions [BPdom, §3.1, p. 10], real
valued since positive. -/
def ckPositivePlurisubconstant (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ) :=
  {f | (∀ p ∈ Ω, 0 ≤ f p) ∧ IsPlurisubconstantOn (fun p => (f p : EReal)) Ω}

/-- **`PSC⁺(Ω)`-convexity** [BPdom, §3.2, p. 10]: for each compact `K ⊆ Ω`, `K̂(PSC⁺(Ω))` is
relatively compact in `Ω` (contained in a compact subset of `Ω`). -/
def IsCKPSCConvex (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∃ C, IsCompact C ∧ C ⊆ Ω ∧
    familyConvexHull Ω (ckPositivePlurisubconstant Ω) K ⊆ C

/-- **[BPdom, Theorem 3.7], p. 10**, `n ≥ 1`: a biregularly convex domain is `PSC⁺(Ω)`-convex:
by Remark 3.6, `K̂(PSC⁺(Ω)) ⊆ K̂_Ω`. -/
theorem IsCKBiregularlyConvex.isCKPSCConvex (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (h : IsCKBiregularlyConvex Ω) : IsCKPSCConvex Ω := by
  intro K hKΩ hK
  refine ⟨ckBiregularHull Ω K, h K hKΩ hK, fun p hp => hp.1, fun p hp => ⟨hp.1, ?_⟩⟩
  rintro _ ⟨f, hf, rfl⟩
  have hpsc : (fun q => ‖CliffordSelf.ofCl (f q)‖) ∈ ckPositivePlurisubconstant Ω := by
    refine ⟨fun _ _ => norm_nonneg _, ?_⟩
    have := isPlurisubconstantOn_norm_rpow_of_isCKBiregular hn hΩ hf
      (locallyBounded_of_isCKBiregular hn hΩ hf) le_rfl
    simpa only [Real.rpow_one] using this
  have := hp.2 _ hpsc
  simpa only [nnNorm_norm] using this

/-- **A positive, continuous plurisubconstant exhaustion function** [BPdom, Theorem 3.13, p. 12]:
`φ ∈ PSC⁺(Ω)` continuous, with `Ω_{c,φ} = {φ < c}` relatively compact in `Ω` for each `c ∈ ℝ`. -/
def IsCKPSCExhaustion (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ) : Prop :=
  φ ∈ ckPositivePlurisubconstant Ω ∧ ContinuousOn φ Ω ∧
    ∀ c : ℝ, ∃ C, IsCompact C ∧ C ⊆ Ω ∧ {p | p ∈ Ω ∧ φ p < c} ⊆ C

/-- **[BPdom, Theorem 3.14], p. 13**: a domain with a positive, continuous plurisubconstant
exhaustion function is `PSC⁺(Ω)`-convex: `K̂(PSC⁺(Ω)) ⊆ {φ ≤ sup_K φ}`. -/
theorem IsCKPSCExhaustion.isCKPSCConvex
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ} (h : IsCKPSCExhaustion Ω φ) :
    IsCKPSCConvex Ω := by
  intro K hKΩ hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (h.2.1.mono hKΩ)
  obtain ⟨C, hC, hCΩ, hsub⟩ := h.2.2 (max B 0 + 1)
  refine ⟨C, hC, hCΩ, fun p hp => hsub ⟨hp.1, ?_⟩⟩
  set B' : NNReal := ⟨max B 0, le_max_right B 0⟩
  have h3 : (‖φ p‖₊ : ℝ≥0∞) ≤ B' := (hp.2 φ h.1).trans (iSup₂_le fun q hq => by
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
    exact (hB q hq).trans (le_max_left B 0))
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg (h.1.1 p hp.1)] at h3
  change φ p ≤ max B 0 at h3
  linarith

/-! ## The weak continuity principle -/

/-- The slice through `c`: `x ↦ (x, c)` if `b`, `y ↦ (c, y)` otherwise. -/
def ckSliceEmbed (b : Bool) (c : EuclideanPoint (n + 1)) (x : EuclideanPoint (n + 1)) :
    EuclideanPoint (n + 1) × EuclideanPoint (n + 1) :=
  if b then (x, c) else (c, x)

theorem continuous_ckSliceEmbed (b : Bool) (c : EuclideanPoint (n + 1)) :
    Continuous (ckSliceEmbed b c) := by
  cases b
  · exact continuous_const.prodMk continuous_id
  · exact continuous_id.prodMk continuous_const

/-- **The weak continuity principle (WCP)** [BPdom, Definition 3.9, p. 10]: for subdomains `S_α`
of slices `U_{y_α}` (`b_α`) or `V_{x_α}`, with `S_α ∪ T_α`, `T_α = ∂S_α`, compact in `Ω`, and
`T₀ = ⋃ T_α` relatively compact in `Ω`, also `S₀ = ⋃ S_α` is relatively compact in `Ω`. Relative
compactness in `Ω` is lying in a compact subset of `Ω`. -/
def IsCKWeakContinuityPrinciple (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    Prop :=
  ∀ (I : Type) (b : I → Bool) (c : I → EuclideanPoint (n + 1))
    (S : I → Set (EuclideanPoint (n + 1))),
    (∀ α, IsOpen (S α) ∧ IsConnected (S α)) →
    (∀ α, IsCompact (ckSliceEmbed (b α) (c α) '' (S α ∪ frontier (S α))) ∧
      ckSliceEmbed (b α) (c α) '' (S α ∪ frontier (S α)) ⊆ Ω) →
    (∃ C, IsCompact C ∧ C ⊆ Ω ∧ (⋃ α, ckSliceEmbed (b α) (c α) '' frontier (S α)) ⊆ C) →
    ∃ C, IsCompact C ∧ C ⊆ Ω ∧ (⋃ α, ckSliceEmbed (b α) (c α) '' S α) ⊆ C

/-- The slice embedding has a continuous left inverse. -/
theorem ckSliceProj_embed (b : Bool) (c x : EuclideanPoint (n + 1)) :
    (if b then Prod.fst else Prod.snd) (ckSliceEmbed b c x) = x := by
  cases b <;> rfl

/-- **[BPdom, Theorem 3.10], p. 11**: a `PSC⁺(Ω)`-convex domain satisfies the weak continuity
principle: for `f ∈ PSC⁺(Ω)`, subconstant on the slice of `S_α`, `f ≤ sup_{T_α} f` on `S_α`, so
`S₀` lies in the hull of a compact `C₀ ⊇ T₀`. -/
theorem IsCKPSCConvex.isCKWeakContinuityPrinciple
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (h : IsCKPSCConvex Ω) :
    IsCKWeakContinuityPrinciple Ω := by
  intro I b c S _ hSc ⟨C₀, hC₀, hC₀Ω, hT⟩
  obtain ⟨C, hC, hCΩ, hhull⟩ := h C₀ hC₀Ω hC₀
  refine ⟨C, hC, hCΩ, ?_⟩
  intro p hp
  obtain ⟨α, x, hx, rfl⟩ : ∃ α, ∃ x ∈ S α, ckSliceEmbed (b α) (c α) x = p := by
    simpa only [mem_iUnion, mem_image] using hp
  apply hhull
  refine ⟨(hSc α).2 ⟨x, Or.inl hx, rfl⟩, fun f hf => ?_⟩
  set e := ckSliceEmbed (b α) (c α)
  set K := S α ∪ frontier (S α)
  have hKcl : K = closure (S α) := (closure_eq_self_union_frontier _).symm
  have hK : IsCompact K := by
    have h1 := (hSc α).1.image (show Continuous (if b α then Prod.fst else Prod.snd :
      EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanPoint (n + 1)) by
        cases b α <;> simp [continuous_fst, continuous_snd])
    rwa [image_image, show (fun x => (if b α then Prod.fst else Prod.snd :
      EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanPoint (n + 1)) (e x)) = id from
        funext fun x => ckSliceProj_embed _ _ x, image_id] at h1
  have hKw : K ⊆ {x | e x ∈ Ω} := fun x hx => (hSc α).2 ⟨x, hx, rfl⟩
  have hsc : IsSubconstantOn (fun x => (f (e x) : EReal)) {x | e x ∈ Ω} := by
    cases hb : b α
    · simpa [e, ckSliceEmbed, hb] using hf.2.2.2 (c α)
    · simpa [e, ckSliceEmbed, hb] using hf.2.2.1 (c α)
  set s := ⨆ q ∈ C₀, (‖f q‖₊ : ℝ≥0∞)
  rcases eq_or_ne s ⊤ with hs | hs
  · rw [hs]; exact le_top
  have hfr : ∀ q ∈ frontier K, f (e q) ≤ s.toReal := by
    intro q hq
    have hq' : q ∈ frontier (S α) := by
      rw [hKcl] at hq; exact frontier_closure_subset hq
    have hqC : e q ∈ C₀ := hT (mem_iUnion.2 ⟨α, q, hq', rfl⟩)
    have h1 : (‖f (e q)‖₊ : ℝ≥0∞) ≤ s :=
      le_iSup₂ (f := fun q (_ : q ∈ C₀) => (‖f q‖₊ : ℝ≥0∞)) (e q) hqC
    have h2 := ENNReal.toReal_mono hs h1
    rw [ENNReal.coe_toReal, coe_nnNorm] at h2
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h2)
  have hle : f (e x) ≤ s.toReal := by
    refine le_of_forall_gt fun M hM => ?_
    have := hsc.2 K hKw hK M (fun q hq => EReal.coe_lt_coe_iff.2 ((hfr q hq).trans_lt hM)) x
      (Or.inl hx)
    exact EReal.coe_lt_coe_iff.1 this
  have hnn : 0 ≤ f (e x) := hf.1 (e x) ((hSc α).2 ⟨x, Or.inl hx, rfl⟩)
  have heq : (‖f (e x)‖₊ : ℝ≥0∞) = ENNReal.ofReal (f (e x)) := by
    rw [ENNReal.ofReal, ENNReal.coe_inj]
    ext
    rw [coe_nnNorm, Real.coe_toNNReal _ hnn, Real.norm_of_nonneg hnn]
  rw [heq, ← ENNReal.ofReal_toReal hs]
  exact ENNReal.ofReal_le_ofReal hle

/-! ## Theorem 4.4 -/

/-- **One step of the construction**: for `L ⊆ Ω` compact, `d ∈ Ω`, `ε > 0` and `A`, a point `z`
of `B(d, δ_Ω(d))` outside the `₂B`-hull of `L` and a biregular `h` with `|h|₀ ≤ ε` on the hull and
`|h(z)|₀ ≥ A(z)`. -/
theorem exists_ckSquareBiregular_step {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩo : IsOpen Ω) (hΩ : Ω ≠ univ) (hconv : IsCKSquareBiregularConvex Ω)
    {L : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    {d : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hd : d ∈ Ω) {ε : ℝ} (hε : 0 < ε)
    (A : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ) :
    ∃ z ∈ biBall d (biBallDist Ω d).toReal, z ∉ ckSquareBiregularHull Ω L ∧
      ∃ h, IsCKBiregular Ω h ∧ (∀ p ∈ ckSquareBiregularHull Ω L, ‖CliffordSelf.ofCl (h p)‖ ≤ ε) ∧
        A z ≤ ‖CliffordSelf.ofCl (h z)‖ := by
  set K := ckSquareBiregularHull Ω L
  have hK : IsCompact K := hconv L hLΩ hL
  have hKΩ : K ⊆ Ω := fun p hp => hp.1
  obtain ⟨z, hzB, hzK⟩ := not_subset.1
    (not_biBall_toReal_biBallDist_subset_of_isCompact hΩo hΩ hd hK hKΩ)
  have hzΩ : z ∈ Ω := biBall_toReal_biBallDist_subset hΩ d hzB
  refine ⟨z, hzB, hzK, ?_⟩
  have hz' : ¬ ∀ φ ∈ (fun f p => CliffordSelf.ofCl (f p)) '' ckSquareBiregularFamily Ω,
      (‖φ z‖₊ : ℝ≥0∞) ≤ ⨆ q ∈ L, (‖φ q‖₊ : ℝ≥0∞) := fun h => hzK ⟨hzΩ, h⟩
  push Not at hz'
  obtain ⟨_, ⟨g, hg, rfl⟩, hgz⟩ := hz'
  set S := ⨆ q ∈ L, (‖CliffordSelf.ofCl (g q)‖₊ : ℝ≥0∞)
  have hSlt : S ≠ ⊤ := (hgz.trans_le le_top).ne
  set s := S.toReal
  set a := ‖CliffordSelf.ofCl (g z)‖
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hsa : s < a := by
    have := (ENNReal.toReal_lt_toReal hSlt ENNReal.coe_ne_top).2 hgz
    simpa [s] using this
  have hbound : ∀ p ∈ K, ‖CliffordSelf.ofCl (g p)‖ ≤ s := fun p hp => by
    have h1 := hp.2 _ ⟨g, hg, rfl⟩
    have := ENNReal.toReal_mono hSlt h1
    simpa [s] using this
  set c := 2 / (a + s)
  have hapos : 0 < a + s := by linarith
  have hc0 : 0 < c := div_pos two_pos hapos
  have hcs : c * s < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hapos]; linarith
  have hca : 1 < c * a := by
    rw [div_mul_eq_mul_div, one_lt_div hapos]; linarith
  have hlim0 : Tendsto (fun N : ℕ => (c * s) ^ 2 ^ N) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hcs).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : 1 < (2 : ℕ)))
  have hlimT : Tendsto (fun N : ℕ => (c * a) ^ 2 ^ N) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hca).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : 1 < (2 : ℕ)))
  obtain ⟨N, hN1, hN2⟩ := (((tendsto_order.1 hlim0).2 ε hε).and
    (hlimT.eventually_ge_atTop (A z))).exists
  have hnorm : ∀ p ∈ Ω, ‖CliffordSelf.ofCl (c ^ 2 ^ N • (g ^ 2 ^ N) p)‖ =
      (c * ‖CliffordSelf.ofCl (g p)‖) ^ 2 ^ N := fun p hp => by
    change ‖c ^ 2 ^ N • CliffordSelf.ofCl ((g ^ 2 ^ N) p)‖ = _
    rw [norm_smul, norm_ofCl_pow_two_pow hg hp, Real.norm_eq_abs, abs_of_pos (by positivity),
      mul_pow]
  refine ⟨fun p => c ^ 2 ^ N • (g ^ 2 ^ N) p, (hg N).1.const_smul hΩo _, fun p hp => ?_, ?_⟩
  · rw [hnorm p (hKΩ hp)]
    refine le_trans ?_ hN1.le
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hbound p hp) hc0.le) _
  · rw [hnorm z hzΩ]; exact hN2

/-- **[BPdom, Theorem 4.4], p. 14**: if the domain `Ω` is `₂B(Ω)`-convex, then there exists a
biregular function in `Ω` for which `Ω` is a biregular existence domain. -/
theorem exists_isCKBiregularExistenceDomain (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hconv : IsCKSquareBiregularConvex Ω) :
    ∃ f, IsCKBiregular Ω f ∧ IsCKBiregularExistenceDomain Ω f := by
  by_cases hΩ : Ω = univ
  · subst hΩ
    exact ⟨fun _ => 0, isCKBiregular_univ_zero,
      fun U₁ U₂ _ _ _ _ _ hne => absurd (univ_inter U₁) hne⟩
  -- a dense sequence of `Ω`
  obtain ⟨D, hDc, hDΩ, hΩD⟩ := TopologicalSpace.exists_countable_dense_subset Ω
  have hDne : D.Nonempty := by
    obtain ⟨w, hw⟩ := hΩc.nonempty
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hΩD hw
    rw [h, closure_empty] at this
    exact this
  obtain ⟨u, rfl⟩ := hDc.exists_eq_range hDne
  set pt : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) := fun j => u (Nat.unpair j).1
  have hptΩ : ∀ j, pt j ∈ Ω := fun j => hDΩ (mem_range_self _)
  -- a compact exhaustion of `Ω`
  obtain ⟨E, hEc, hEΩ, hEmono, hEsup⟩ :
      ∃ E : ℕ → Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)),
      (∀ j, IsCompact (E j)) ∧ (∀ j, E j ⊆ Ω) ∧ Monotone E ∧
        ∀ C ⊆ Ω, IsCompact C → ∃ j, C ⊆ E j := by
    have : LocallyCompactSpace Ω := hΩo.locallyCompactSpace
    let K₀ := CompactExhaustion.choice Ω
    refine ⟨fun j => Subtype.val '' K₀ j, fun j => (K₀.isCompact j).image continuous_subtype_val,
      fun j => by rintro _ ⟨x, _, rfl⟩; exact x.2, fun i j hij => image_mono (K₀.subset hij),
      fun C hCΩ hC => ?_⟩
    have hC' : IsCompact (Subtype.val ⁻¹' C : Set Ω) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
      exact hC
    obtain ⟨j, hj⟩ := K₀.exists_superset_of_isCompact hC'
    exact ⟨j, fun p hp => ⟨⟨p, hCΩ hp⟩, hj hp, rfl⟩⟩
  -- the step, as a function
  have step : ∀ (L : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
      (A : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ)
      (d : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) (ε : ℝ),
      ∃ zh : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
          (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
        IsCompact L → L ⊆ Ω → d ∈ Ω → 0 < ε →
          zh.1 ∈ biBall d (biBallDist Ω d).toReal ∧ zh.1 ∉ ckSquareBiregularHull Ω L ∧
            IsCKBiregular Ω zh.2 ∧
            (∀ p ∈ ckSquareBiregularHull Ω L, ‖CliffordSelf.ofCl (zh.2 p)‖ ≤ ε) ∧
            A zh.1 ≤ ‖CliffordSelf.ofCl (zh.2 zh.1)‖ := by
    intro L A d ε
    by_cases h : IsCompact L ∧ L ⊆ Ω ∧ d ∈ Ω ∧ 0 < ε
    · obtain ⟨z, hzB, hzK, g, hg, hgK, hgz⟩ :=
        exists_ckSquareBiregular_step hΩo hΩ hconv h.1 h.2.1 h.2.2.1 h.2.2.2 A
      exact ⟨(z, g), fun _ _ _ _ => ⟨hzB, hzK, hg, hgK, hgz⟩⟩
    · exact ⟨(0, 0), fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  choose Φ hΦ using step
  set ε : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j
  have hεpos : ∀ j, 0 < ε j := fun j => by positivity
  set Ac : ℕ → (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ) →
      EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ := fun j S w => (j : ℝ) + 1 + S w
  set nxt : ℕ → Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ) →
      Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ) := fun j s =>
    (E (j + 1) ∪ ckSquareBiregularHull Ω s.1 ∪ {(Φ s.1 (Ac j s.2) (pt j) (ε j)).1},
      fun w => s.2 w + ‖CliffordSelf.ofCl ((Φ s.1 (Ac j s.2) (pt j) (ε j)).2 w)‖)
  obtain ⟨st, hst0, hstS⟩ : ∃ st : ℕ → Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ),
      st 0 = (E 0, fun _ => 0) ∧ ∀ j, st (j + 1) = nxt j (st j) :=
    ⟨fun j => Nat.rec (E 0, fun _ => 0) nxt j, rfl, fun j => rfl⟩
  set z : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) :=
    fun j => (Φ (st j).1 (Ac j (st j).2) (pt j) (ε j)).1
  set h : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
    fun j => (Φ (st j).1 (Ac j (st j).2) (pt j) (ε j)).2
  have hst1 : ∀ j, (st (j + 1)).1 = E (j + 1) ∪ ckSquareBiregularHull Ω (st j).1 ∪ {z j} :=
    fun j => by rw [hstS]
  have hst2 : ∀ j w, (st (j + 1)).2 w = (st j).2 w + ‖CliffordSelf.ofCl (h j w)‖ :=
    fun j w => by rw [hstS]
  have hcomp : ∀ j, IsCompact (st j).1 ∧ (st j).1 ⊆ Ω := by
    intro j
    induction j with
    | zero => rw [hst0]; exact ⟨hEc 0, hEΩ 0⟩
    | succ j ih =>
      rw [hst1]
      have hz := (hΦ (st j).1 (Ac j (st j).2) (pt j) (ε j) ih.1 ih.2 (hptΩ j) (hεpos j)).1
      exact ⟨((hEc _).union (hconv _ ih.2 ih.1)).union isCompact_singleton,
        union_subset (union_subset (hEΩ _) fun p hp => hp.1)
          (singleton_subset_iff.2 (biBall_toReal_biBallDist_subset hΩ _ hz))⟩
  have hP : ∀ j, z j ∈ biBall (pt j) (biBallDist Ω (pt j)).toReal ∧
      z j ∉ ckSquareBiregularHull Ω (st j).1 ∧ IsCKBiregular Ω (h j) ∧
      (∀ p ∈ ckSquareBiregularHull Ω (st j).1, ‖CliffordSelf.ofCl (h j p)‖ ≤ ε j) ∧
      Ac j (st j).2 (z j) ≤ ‖CliffordSelf.ofCl (h j (z j))‖ :=
    fun j => hΦ _ _ _ _ (hcomp j).1 (hcomp j).2 (hptΩ j) (hεpos j)
  have hEst : ∀ j, E j ⊆ (st j).1 := by
    intro j
    cases j with
    | zero => rw [hst0]
    | succ j => rw [hst1]; exact subset_union_left.trans subset_union_left
  have hstH : ∀ j, (st j).1 ⊆ ckSquareBiregularHull Ω (st j).1 :=
    fun j => subset_familyConvexHull _ (hcomp j).2
  have hmono : Monotone fun j => (st j).1 := monotone_nat_of_le_succ fun j => by
    rw [hst1]
    exact (hstH j).trans (subset_union_right.trans subset_union_left)
  have hzst : ∀ j, z j ∈ (st (j + 1)).1 := fun j => by rw [hst1]; exact Or.inr rfl
  have hS : ∀ j w, (st j).2 w = ∑ i ∈ Finset.range j, ‖CliffordSelf.ofCl (h i w)‖ := by
    intro j w
    induction j with
    | zero => rw [hst0]; simp
    | succ j ih => rw [hst2, ih, Finset.sum_range_succ]
  have hev : ∀ C ⊆ Ω, IsCompact C →
      ∀ᶠ j in atTop, ∀ p ∈ C, ‖CliffordSelf.ofCl (h j p)‖ ≤ ε j := by
    intro C hCΩ hC
    obtain ⟨j0, hj0⟩ := hEsup C hCΩ hC
    filter_upwards [eventually_ge_atTop j0] with j hj p hp
    exact (hP j).2.2.2.1 p (hstH j (hEst j (hEmono hj (hj0 hp))))
  have hεs : Summable ε := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  -- the series
  have hUC : ∀ C ⊆ Ω, IsCompact C → UniformCauchySeqOn
      (fun N p => 𝔈 n (∑ i ∈ Finset.range N, h i p)) atTop C := by
    intro C hCΩ hC
    have hT := tendstoUniformlyOn_tsum_nat_eventually hεs (f := fun i p => 𝔈 n (h i p)) (s := C)
      ((hev C hCΩ hC).mono fun j hj p hp => (norm_coords_le_norm_ofCl _).trans (hj p hp))
    simpa only [map_sum] using hT.uniformCauchySeqOn
  obtain ⟨f, hf, hlim⟩ := exists_isCKBiregular_tendstoLocallyUniformlyOn hn hΩo
    (F := fun N p => ∑ i ∈ Finset.range N, h i p)
    (fun N => isCKBiregular_finset_sum hΩo _ fun i _ => (hP i).2.2.1) hUC
  have hsum : ∀ p ∈ Ω,
      HasSum (fun i => CliffordSelf.ofCl (h i p)) (CliffordSelf.ofCl (f p)) := by
    intro p hp
    have ht := ((ckCoordToSelf n).continuous.tendsto _).comp (hlim.tendsto_at hp)
    have hsm : Summable fun i => CliffordSelf.ofCl (h i p) :=
      Summable.of_norm_bounded_eventually_nat hεs
        ((hev {p} (singleton_subset_iff.2 hp) isCompact_singleton).mono fun j hj => hj p rfl)
    refine hsm.hasSum_iff_tendsto_nat.2 ?_
    rw [← ckCoordToSelf_apply]
    refine ht.congr fun N => ?_
    simp only [Function.comp_apply, map_sum, ckCoordToSelf_apply]
  -- `|f(z_j)|₀ ≥ j`
  have hlow : ∀ j : ℕ, (j : ℝ) ≤ ‖CliffordSelf.ofCl (f (z j))‖ := by
    intro j
    have hzΩ : z j ∈ Ω := biBall_toReal_biBallDist_subset hΩ _ (hP j).1
    have hs := (hasSum_nat_add_iff' (j + 1)).2 (hsum (z j) hzΩ)
    have hgeo : HasSum (fun i => ε (i + (j + 1))) ((1 / 2 : ℝ) ^ j) := by
      have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_left ((1 / 2 : ℝ) ^ (j + 1))
      convert this using 1
      · funext i; simp only [ε]; rw [pow_add, mul_comm]
      · rw [pow_succ, mul_assoc]; norm_num
    have htail := hs.norm_le_of_bounded hgeo fun i =>
      (hP _).2.2.2.1 _ (hstH _ (hmono (by omega : j + 1 ≤ i + (j + 1)) (hzst j)))
    have hhalf : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hA := (hP j).2.2.2.2
    simp only [Ac, hS] at hA
    rw [Finset.sum_range_succ] at htail
    have hsumle := norm_sum_le (Finset.range j) fun i => CliffordSelf.ofCl (h i (z j))
    set T := ∑ i ∈ Finset.range j, CliffordSelf.ofCl (h i (z j))
    set a := CliffordSelf.ofCl (f (z j))
    set b := CliffordSelf.ofCl (h j (z j))
    have h1 : ‖b‖ ≤ ‖a‖ + ‖a - (T + b)‖ + ‖T‖ :=
      calc ‖b‖ = ‖a - (a - (T + b)) - T‖ := by congr 1; abel
        _ ≤ ‖a - (a - (T + b))‖ + ‖T‖ := norm_sub_le _ _
        _ ≤ ‖a‖ + ‖a - (T + b)‖ + ‖T‖ := by linarith [norm_sub_le a (a - (T + b))]
    linarith
  -- `Ω` is a biregular existence domain for `f`
  refine ⟨f, hf, fun U₁ U₂ hU₁o hU₁c hU₂o hU₂c hsub hne F hF hEq => ?_⟩
  obtain ⟨u₀, hu₀⟩ := hU₂c.nonempty
  set W := connectedComponentIn (Ω ∩ U₁) u₀
  have hWo : IsOpen W := (hΩo.inter hU₁o).connectedComponentIn
  have hWsub : W ⊆ Ω ∩ U₁ := connectedComponentIn_subset _ _
  have hu₀W : u₀ ∈ W := mem_connectedComponentIn (hsub hu₀)
  have hFW : EqOn F f W :=
    eqOn_connectedComponentIn_of_isCKBiregular hΩo hU₁o hU₂o hsub hf hF hEq hu₀
  have hU₁notW : ¬ U₁ ⊆ W := fun hU =>
    hne (Subset.antisymm inter_subset_right fun p hp => hWsub (hU hp))
  obtain ⟨q, ⟨hqU₁, hqcl⟩, hqW⟩ : ∃ q, q ∈ U₁ ∩ closure W ∧ q ∉ W := by
    by_contra hc
    push Not at hc
    exact hU₁notW (hU₁c.isPreconnected.subset_of_closure_inter_subset hWo
      ⟨u₀, (hWsub hu₀W).2, hu₀W⟩ fun p hp => hc p ⟨hp.2, hp.1⟩)
  have hqΩ : q ∉ Ω := by
    intro hqΩ
    have hqo : IsOpen (connectedComponentIn (Ω ∩ U₁) q) :=
      (hΩo.inter hU₁o).connectedComponentIn
    obtain ⟨w, hwq, hwW⟩ :=
      mem_closure_iff.1 hqcl _ hqo (mem_connectedComponentIn ⟨hqΩ, hqU₁⟩)
    apply hqW
    show q ∈ connectedComponentIn (Ω ∩ U₁) u₀
    rw [connectedComponentIn_eq hwW, ← connectedComponentIn_eq hwq]
    exact mem_connectedComponentIn ⟨hqΩ, hqU₁⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU₁o q hqU₁
  have hballU : biBall q r ⊆ U₁ := (biBall_subset_ball q r).trans hrU
  obtain ⟨w, hwB, hwW⟩ := mem_closure_iff.1 hqcl _ (isOpen_biBall q (r / 3))
    (mem_biBall_self (by positivity))
  obtain ⟨d, ⟨hdW, hdB⟩, hdD⟩ := mem_closure_iff.1 (hΩD (hWsub hwW).1) _
    (hWo.inter (isOpen_biBall q (r / 3))) ⟨hwW, hwB⟩
  obtain ⟨i, rfl⟩ := hdD
  set ρ := (biBallDist Ω (u i)).toReal
  have hρ : ρ < r / 3 := toReal_biBallDist_lt_of_notMem hqΩ hdB.1 hdB.2
  have hρpos : 0 < ρ := ENNReal.toReal_pos (biBallDist_pos hΩo (hDΩ (mem_range_self i))).ne'
    (biBallDist_lt_top hΩ _).ne
  have hclU : euclideanClosedBall (u i).1 ρ ×ˢ euclideanClosedBall (u i).2 ρ ⊆ U₁ := by
    intro p hp
    refine hballU ⟨show euclideanNorm (p.1 - q.1) < r from ?_,
      show euclideanNorm (p.2 - q.2) < r from ?_⟩
    · have h1 : euclideanNorm (p.1 - (u i).1) ≤ ρ := hp.1
      have h2 := euclideanNorm_sub_le p.1 (u i).1 q.1
      have h3 : euclideanNorm ((u i).1 - q.1) < r / 3 := hdB.1
      linarith
    · have h1 : euclideanNorm (p.2 - (u i).2) ≤ ρ := hp.2
      have h2 := euclideanNorm_sub_le p.2 (u i).2 q.2
      have h3 : euclideanNorm ((u i).2 - q.2) < r / 3 := hdB.2
      linarith
  have hBW : biBall (u i) ρ ⊆ W := by
    have h := (convex_biBall (u i) ρ).isPreconnected.subset_connectedComponentIn
      (F := Ω ∩ U₁) (mem_biBall_self hρpos) fun p hp =>
        ⟨biBall_toReal_biBallDist_subset hΩ _ hp, hclU (biBall_subset_closedBiBall _ _ hp)⟩
    rwa [← connectedComponentIn_eq hdW] at h
  obtain ⟨M, hM⟩ := (isCompact_closedBiBall (u i) ρ).exists_bound_of_continuousOn
    ((continuousOn_ofCl_of_isCKBiregular hU₁o hF).mono hclU)
  set j := Nat.pair i (⌈M⌉₊ + 1)
  have hptj : pt j = u i := by simp only [pt, j, Nat.unpair_pair]
  have hzj : z j ∈ biBall (u i) ρ := by
    have := (hP j).1
    rwa [hptj] at this
  have hFf : F (z j) = f (z j) := hFW (hBW hzj)
  have hMj := hM (z j) (biBall_subset_closedBiBall _ _ hzj)
  rw [hFf] at hMj
  have hjM : M < j := by
    have h1 : (⌈M⌉₊ + 1 : ℕ) ≤ j := Nat.right_le_pair _ _
    have h2 : M ≤ ⌈M⌉₊ := Nat.le_ceil M
    have h3 : ((⌈M⌉₊ + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast h1
    push_cast at h3
    linarith
  linarith [hlow j]

end CliffordAnalysis
