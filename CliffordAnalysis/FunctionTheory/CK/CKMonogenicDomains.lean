/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKPlurisubconstantDomains
public import ClassicalAnalysis.Sphere.BoundaryDistance

/-!
# Domains of monogenicity and monogenic convexity

[DBP, §§2–3, §4 to Proposition 4.2]: for `Ω ⊆ ℝ^{n+1}` and functions `Ω → Cl_{0,n}`, the CK
operator `D = ∂₀ + ∑ eᵢ ∂ᵢ`,

* `IsCKMonogenicOn Ω f` — `f` is left monogenic in `Ω`: `C¹` there with `D f = 0`; real-analytic
  (`IsCKMonogenicOn.analyticOnNhd`, `n ≥ 1`), with the identity theorem on the components of
  `Ω ∩ U` (`eqOn_connectedComponentIn_of_isCKMonogenicOn`), gluing
  (`exists_isCKMonogenicOn_union_eqOn`) and Weierstrass's theorem
  (`exists_isCKMonogenicOn_tendstoLocallyUniformlyOn`);
* `IsCKDomainOfMonogenicity`, `IsCKWeakDomainOfMonogenicity` — **(weak) domains of
  monogenicity** [DBP, Definitions 2.1]; **every domain is a domain of monogenicity**
  (`isCKDomainOfMonogenicity`, [DBP, Theorem 2.2]), and so a weak one: the pair `U₁`, `U₂` that
  would contradict it gives a point `q ∈ U₁ ∖ Ω` in the closure of the component `W` of `Ω ∩ U₁`
  through `U₂`; the Cauchy kernel `E(x − q)` is monogenic in `Ω` and unbounded on `W` near `q`
  (`tendsto_norm_ofCl_ckFundamentalSolution_sub`), while its extension is continuous at `q`;
* `ckMonogenicHull Ω K`, `IsCKMonogenicallyConvex Ω` — the monogenic hull with `|·|₀` and
  **monogenic convexity** [DBP, Definitions 3.1, 3.3]; **every open set is monogenically convex**
  (`isCKMonogenicallyConvex`, [DBP, Theorem 3.4]): the hull is bounded through the hypercomplex
  variables `ξ_l` (`isBounded_familyConvexHull_of_ckFueterZ_mem`), relatively closed, and its
  closure stays in `Ω` through the kernels `E(x − u)`, `u ∉ Ω`;
* `IsCKMonogenicExistenceDomain`, `IsCKWeakMonogenicExistenceDomain` — **(weak) monogenic existence
  domains** for `f` [DBP, Definition 4.1], the implications of [DBP, §4, Remarks (ii)], and their
  coincidence on a domain locally connected at the boundary
  (`isCKMonogenicExistenceDomain_iff_isCKWeakMonogenicExistenceDomain`, [DBP, Proposition 4.2]).

The paper's own statements: `Literature/DelangheEtAl1985DomainsMonogenicity.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## Left monogenic functions on open sets -/

/-- **`f` is left monogenic in `Ω`** [DBP, §1; BDS82, Definition 9.1]: `C¹` in `Ω`, with
`D f = ∂₀ f + ∑ eᵢ ∂ᵢ f = 0` there. -/
def IsCKMonogenicOn (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ContDiffOn ℝ 1 (fun x => 𝔈 n (f x)) Ω ∧ EqOn (ckPointDirac f) 0 Ω

theorem IsCKMonogenicOn.mono {Ω Ω' : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f)
    (h : Ω' ⊆ Ω) : IsCKMonogenicOn Ω' f :=
  ⟨hf.1.mono h, hf.2.mono h⟩

theorem IsCKMonogenicOn.contDiffOn {Ω : Set (EuclideanPoint (n + 1))} (hn : 1 ≤ n)
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKMonogenicOn Ω f) : ContDiffOn ℝ ∞ (fun x => 𝔈 n (f x)) Ω :=
  contDiffOn_of_ckPointDirac_eqOn hn hΩ hf.1 (g := fun _ => 0) (by simp [contDiffOn_const]) hf.2

/-- **Monogenic functions are real-analytic** [BDS82, Corollary 9.5], `n ≥ 1`. -/
theorem IsCKMonogenicOn.analyticOnNhd {Ω : Set (EuclideanPoint (n + 1))} (hn : 1 ≤ n)
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKMonogenicOn Ω f) : AnalyticOnNhd ℝ (fun x => 𝔈 n (f x)) Ω :=
  analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero hn hΩ (k := 1) (hf.contDiffOn hn hΩ)
    (by simpa using hf.2)

theorem IsCKMonogenicOn.continuousOn_ofCl {Ω : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f) :
    ContinuousOn (fun x => CliffordSelf.ofCl (f x)) Ω := by
  have h := (ckCoordToSelf n).continuous.comp_continuousOn hf.1.continuousOn
  exact h.congr fun p _ => (ckCoordToSelf_apply (f p)).symm

theorem IsCKMonogenicOn.differentiableAt {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ Ω) : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x :=
  (hf.1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)

/-- Monogenicity on an open set passes to a function equal to a monogenic one there. -/
theorem IsCKMonogenicOn.congr {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f)
    (h : EqOn g f Ω) : IsCKMonogenicOn Ω g := by
  refine ⟨hf.1.congr fun x hx => congrArg _ (h hx), fun x hx => ?_⟩
  have he : (fun y => 𝔈 n (g y)) =ᶠ[𝓝 x] fun y => 𝔈 n (f y) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => congrArg _ (h hy)
  have h0 := hf.2 hx
  simp only [ckPointDirac, ckPartial] at h0 ⊢
  rwa [he.fderiv_eq]

theorem IsCKMonogenicOn.union {A B : Set (EuclideanPoint (n + 1))} (hA : IsOpen A)
    (hB : IsOpen B) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hfA : IsCKMonogenicOn A f) (hfB : IsCKMonogenicOn B f) : IsCKMonogenicOn (A ∪ B) f := by
  refine ⟨contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx => hx.elim (hfA.2 ·) (hfB.2 ·)⟩
  rcases hx with hx | hx
  · exact ⟨A, hA, hx, hfA.1.mono inter_subset_right⟩
  · exact ⟨B, hB, hx, hfB.1.mono inter_subset_right⟩

/-- **Gluing**: `f` monogenic in the open `Ω` and `F` in the open `C`, equal on `C ∩ Ω`, glue to
a monogenic function in `Ω ∪ C` equal to `f` on `Ω`. -/
theorem exists_isCKMonogenicOn_union_eqOn {Ω C : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hC : IsOpen C) {f F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKMonogenicOn Ω f) (hF : IsCKMonogenicOn C F) (h : EqOn F f (C ∩ Ω)) :
    ∃ G, IsCKMonogenicOn (Ω ∪ C) G ∧ EqOn G f Ω := by
  classical
  refine ⟨Ω.piecewise f F, (hf.congr hΩ fun p hp => piecewise_eq_of_mem _ _ _ hp).union hΩ hC
    (hF.congr hC fun p hp => ?_), fun p hp => piecewise_eq_of_mem _ _ _ hp⟩
  by_cases hpΩ : p ∈ Ω
  · rw [piecewise_eq_of_mem _ _ _ hpΩ, h ⟨hp, hpΩ⟩]
  · exact piecewise_eq_of_notMem _ _ _ hpΩ

/-- **The identity theorem on a component**: for `f` monogenic in `Ω` and `F` in `U₁`, equal on an
open `U₂ ⊆ Ω ∩ U₁` through `u₀`, `F = f` on the component of `Ω ∩ U₁` through `u₀`. -/
theorem eqOn_connectedComponentIn_of_isCKMonogenicOn (hn : 1 ≤ n)
    {Ω U₁ U₂ : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (hsub : U₂ ⊆ Ω ∩ U₁)
    {f F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKMonogenicOn Ω f) (hF : IsCKMonogenicOn U₁ F) (hEq : EqOn F f U₂)
    {u₀ : EuclideanPoint (n + 1)} (hu₀ : u₀ ∈ U₂) :
    EqOn F f (connectedComponentIn (Ω ∩ U₁) u₀) := by
  have hWsub : connectedComponentIn (Ω ∩ U₁) u₀ ⊆ Ω ∩ U₁ := connectedComponentIn_subset _ _
  have h := ((hF.analyticOnNhd hn hU₁).mono
    fun p hp => (hWsub hp).2).eqOn_of_preconnected_of_eventuallyEq
      ((hf.analyticOnNhd hn hΩ).mono fun p hp => (hWsub hp).1)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn (hsub hu₀))
      (Filter.eventually_of_mem (hU₂.mem_nhds hu₀) fun p hp => by simp only [hEq hp])
  exact fun p hp => (𝔈 n).injective (h hp)

theorem isCKMonogenicOn_const (Ω : Set (EuclideanPoint (n + 1))) (c : EuclideanCliffordAlgebra n) :
    IsCKMonogenicOn Ω fun _ => c :=
  ⟨contDiffOn_const, fun x _ => by simp [ckPointDirac, ckPartial_const]⟩

theorem IsCKMonogenicOn.add {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f)
    (hg : IsCKMonogenicOn Ω g) : IsCKMonogenicOn Ω fun x => f x + g x := by
  refine ⟨by simpa only [map_add] using hf.1.add hg.1, fun x hx => ?_⟩
  rw [ckPointDirac_add (hf.differentiableAt hΩ hx) (hg.differentiableAt hΩ hx), hf.2 hx, hg.2 hx]
  simp

theorem IsCKMonogenicOn.sub {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f)
    (hg : IsCKMonogenicOn Ω g) : IsCKMonogenicOn Ω fun x => f x - g x := by
  refine ⟨by simpa only [map_sub] using hf.1.sub hg.1, fun x hx => ?_⟩
  rw [ckPointDirac_sub (hf.differentiableAt hΩ hx) (hg.differentiableAt hΩ hx), hf.2 hx, hg.2 hx]
  simp

theorem IsCKMonogenicOn.const_smul {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f) (c : ℝ) :
    IsCKMonogenicOn Ω fun x => c • f x := by
  refine ⟨by simpa only [map_smul] using hf.1.const_smul c, fun x hx => ?_⟩
  rw [ckPointDirac_smul (hf.differentiableAt hΩ hx), hf.2 hx]
  simp

theorem isCKMonogenicOn_finset_sum {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {ι : Type*} (s : Finset ι) {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ s, IsCKMonogenicOn Ω (F i)) : IsCKMonogenicOn Ω fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCKMonogenicOn_const Ω 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add hΩ
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- **Weierstrass's theorem** [BDS82, Theorem 9.10]: a sequence of monogenic functions in `Ω`,
uniformly Cauchy on the compact subsets of `Ω`, converges locally uniformly to a monogenic
function. -/
theorem exists_isCKMonogenicOn_tendstoLocallyUniformlyOn (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ s, IsCKMonogenicOn Ω (F s))
    (hC : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn (fun s x => 𝔈 n (F s x)) atTop K) :
    ∃ f, IsCKMonogenicOn Ω f ∧
      TendstoLocallyUniformlyOn (fun s x => 𝔈 n (F s x)) (fun x => 𝔈 n (f x)) atTop Ω := by
  have hpt : ∀ x ∈ Ω, ∃ L, Tendsto (fun s => 𝔈 n (F s x)) atTop (𝓝 L) := fun x hx =>
    cauchySeq_tendsto_of_complete
      ((hC {x} (singleton_subset_iff.2 hx) isCompact_singleton).cauchySeq (mem_singleton x))
  choose! G hG using hpt
  set f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun x => (𝔈 n).symm (G x)
  have hlim : TendstoLocallyUniformlyOn (fun s x => 𝔈 n (F s x)) (fun x => 𝔈 n (f x)) atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
    intro K hK hKc
    refine (hC K hK hKc).tendstoUniformlyOn_of_tendsto fun x hx => ?_
    simpa [f] using hG x (hK hx)
  have hsm : ∀ s, ContDiffOn ℝ ∞ (fun x => 𝔈 n (F s x)) Ω ∧
      EqOn (ckPointDirac^[1] (F s)) 0 Ω := fun s =>
    ⟨(hF s).contDiffOn hn hΩ, by simpa using (hF s).2⟩
  obtain ⟨hcd, hD⟩ := tendstoLocallyUniformlyOn_ckPointDirac hn hΩ (.of_forall hsm) hlim
  exact ⟨f, ⟨hcd.of_le (by simp), fun x hx => eq_zero_of_tendsto_coords_zero
    (fun s => (hF s).2 hx) (hD.tendsto_at hx)⟩, hlim⟩

/-! ## The Cauchy kernel about a point -/

/-- `|E(x)|₀ = ω_{n+1}⁻¹ 2^{n/2} |x|^{−n}`. -/
theorem norm_ofCl_ckFundamentalSolution {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ‖CliffordSelf.ofCl (ckFundamentalSolution n x)‖ =
      ((sphereMeasure (n + 1)).real univ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) / 2) *
        (euclideanNorm x ^ n)⁻¹ := by
  have hpos : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  have hω : 0 < ((sphereMeasure (n + 1)).real univ)⁻¹ :=
    inv_pos.2 (sphereMeasure_real_univ_pos (Nat.succ_pos n))
  rw [ckFundamentalSolution_eq_smul, ← ckParavectorPoint_ckConjPoint]
  change ‖(((sphereMeasure (n + 1)).real univ)⁻¹ * euclideanNormSq x ^ (-((n + 1 : ℕ) : ℝ) / 2)) •
    CliffordSelf.ofCl (ckParavectorPoint (ckConjPoint x))‖ = _
  rw [norm_smul, norm_ofCl_ckParavectorPoint, euclideanNorm_ckConjPoint, ← sq_euclideanNorm]
  have hpow := sq_rpow_neg_succ_div_two (n := n) hpos
  rw [show (-((n + 1 : ℕ) : ℝ) / 2) = (-((n : ℝ) + 1) / 2) by push_cast; ring, hpow,
    Real.norm_of_nonneg (by positivity), pow_succ]
  field_simp

/-- **The kernel `E(x − c)` is monogenic off `c`** [BDS82, §9.2]. -/
theorem isCKMonogenicOn_ckFundamentalSolution_sub (c : EuclideanPoint (n + 1)) :
    IsCKMonogenicOn {x | x ≠ c} fun x => ckFundamentalSolution n (x - c) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h := contDiffAt_ckFundamentalSolution (n := n) (sub_ne_zero.2 hx)
    have h2 : ContDiffAt ℝ ∞ (fun y => 𝔈 n (ckFundamentalSolution n (y - c))) x :=
      h.comp (f := fun y : EuclideanPoint (n + 1) => y - c) x
        ((contDiff_id.sub contDiff_const).contDiffAt)
    exact (h2.of_le (by simp)).contDiffWithinAt
  · rw [ckPointDirac_comp_sub, Pi.zero_apply]
    exact ckPointDirac_ckFundamentalSolution (sub_ne_zero.2 hx)

/-- **`|E(x − c)|₀ → +∞` as `x → c`**, `n ≥ 1`: the pointwise singularity of [DBP, Theorem 2.2]. -/
theorem tendsto_norm_ofCl_ckFundamentalSolution_sub (hn : 1 ≤ n) (c : EuclideanPoint (n + 1)) :
    Tendsto (fun x => ‖CliffordSelf.ofCl (ckFundamentalSolution n (x - c))‖) (𝓝[≠] c) atTop := by
  set C := ((sphereMeasure (n + 1)).real univ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) / 2)
  have hC : 0 < C := mul_pos (inv_pos.2 (sphereMeasure_real_univ_pos (Nat.succ_pos n)))
    (by positivity)
  have h0 : Tendsto (fun x => euclideanNorm (x - c) ^ n) (𝓝[≠] c) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x => euclideanNorm (x - c) ^ n) (𝓝 c) (𝓝 (euclideanNorm (c - c) ^ n)) :=
        ((continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).pow n).tendsto c
      rw [sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
        simp [euclideanNorm, euclideanNormSq], zero_pow (by omega)] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_pos (euclideanNorm_pos_of_ne_zero (sub_ne_zero.2 hx)) n
  have h1 := (tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop hC
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Function.comp_apply, norm_ofCl_ckFundamentalSolution (sub_ne_zero.2 hx)]

/-! ## §2: domains of monogenicity -/

/-- **A weak domain of monogenicity** [DBP, Definitions 2.1 (i), p. 54]: for each domain `Ω' ⊋ Ω`
some monogenic function in `Ω` is not the restriction to `Ω` of a monogenic function in `Ω'`. -/
def IsCKWeakDomainOfMonogenicity (Ω : Set (EuclideanPoint (n + 1))) : Prop :=
  ∀ Ω' : Set (EuclideanPoint (n + 1)), IsOpen Ω' → IsConnected Ω' → Ω ⊂ Ω' →
    ∃ f, IsCKMonogenicOn Ω f ∧ ∀ F, IsCKMonogenicOn Ω' F → ¬ EqOn F f Ω

/-- **A domain of monogenicity** [DBP, Definitions 2.1 (ii), p. 54]: there are no domains `U₁`,
`U₂` with (a) `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` and (b) for each monogenic `f` in `Ω` a monogenic `f̂` in
`U₁` with `f = f̂` on `U₂`. -/
def IsCKDomainOfMonogenicity (Ω : Set (EuclideanPoint (n + 1))) : Prop :=
  ¬ ∃ U₁ U₂ : Set (EuclideanPoint (n + 1)),
    IsOpen U₁ ∧ IsConnected U₁ ∧ IsOpen U₂ ∧ IsConnected U₂ ∧ U₂ ⊆ Ω ∩ U₁ ∧ Ω ∩ U₁ ≠ U₁ ∧
      ∀ f, IsCKMonogenicOn Ω f → ∃ F, IsCKMonogenicOn U₁ F ∧ EqOn F f U₂

/-- **[DBP, §2, Remark], p. 54**: a domain of monogenicity is a weak one (take `U₁ = Ω'`,
`U₂ = Ω`). -/
theorem IsCKDomainOfMonogenicity.isCKWeakDomainOfMonogenicity {Ω : Set (EuclideanPoint (n + 1))}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (h : IsCKDomainOfMonogenicity Ω) :
    IsCKWeakDomainOfMonogenicity Ω := by
  intro Ω' hΩ'o hΩ'c hss
  by_contra hne
  push Not at hne
  refine h ⟨Ω', Ω, hΩ'o, hΩ'c, hΩo, hΩc, fun p hp => ⟨hp, hss.1 hp⟩, ?_, fun f hf => ?_⟩
  · rw [inter_eq_left.2 hss.1]; exact hss.ne
  · obtain ⟨F, hF, hEq⟩ := hne f hf
    exact ⟨F, hF, hEq⟩

/-- **[DBP, Theorem 2.2], p. 54**: every open set of `ℝ^{n+1}`, `n ≥ 1`, is a domain of
monogenicity. -/
theorem isCKDomainOfMonogenicity (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) : IsCKDomainOfMonogenicity Ω := by
  rintro ⟨U₁, U₂, hU₁o, hU₁c, hU₂o, hU₂c, hsub, hne, hext⟩
  obtain ⟨u₀, hu₀⟩ := hU₂c.nonempty
  have hU₁Ω : ¬ U₁ ⊆ Ω := fun h' =>
    hne (Subset.antisymm inter_subset_right fun p hp => ⟨h' hp, hp⟩)
  obtain ⟨q, hqU₁, hqfr, hqcl⟩ :=
    exists_mem_frontier_closure_connectedComponentIn hΩ hU₁o hU₁c.isPreconnected (hsub hu₀) hU₁Ω
  have hqΩ : q ∉ Ω := by rw [hΩ.frontier_eq] at hqfr; exact hqfr.2
  set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
    fun x => ckFundamentalSolution n (x - q)
  have hg : IsCKMonogenicOn Ω g := (isCKMonogenicOn_ckFundamentalSolution_sub q).mono
    fun x hx hxq => hqΩ (hxq ▸ hx)
  obtain ⟨G, hG, hGg⟩ := hext g hg
  set W := connectedComponentIn (Ω ∩ U₁) u₀
  have hGW : EqOn G g W := eqOn_connectedComponentIn_of_isCKMonogenicOn hn hΩ hU₁o hU₂o hsub hg hG
    hGg hu₀
  have hWsub : W ⊆ Ω ∩ U₁ := connectedComponentIn_subset _ _
  have hne' : (𝓝[W] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hqcl
  have hle : 𝓝[W] q ≤ 𝓝[≠] q :=
    nhdsWithin_mono q fun x hx hxq => hqΩ (hxq ▸ (hWsub hx).1)
  have hcont : ContinuousAt (fun x => CliffordSelf.ofCl (G x)) q :=
    hG.continuousOn_ofCl.continuousAt (hU₁o.mem_nhds hqU₁)
  have hb : ∀ᶠ x in 𝓝[W] q, ‖CliffordSelf.ofCl (G x)‖ < ‖CliffordSelf.ofCl (G q)‖ + 1 :=
    nhdsWithin_le_nhds ((continuous_norm.continuousAt.comp hcont).eventually
      (gt_mem_nhds (lt_add_one _)))
  have hbig := (tendsto_norm_ofCl_ckFundamentalSolution_sub hn q).mono_left hle
  obtain ⟨x, hx1, hx2, hxW⟩ := (hb.and ((hbig.eventually_ge_atTop
    (‖CliffordSelf.ofCl (G q)‖ + 1)).and self_mem_nhdsWithin)).exists
  rw [hGW hxW] at hx1
  exact absurd hx1 (not_lt.2 hx2)

/-- **[DBP, §2, Remark], p. 54**: both notions coincide, every domain being a domain of
monogenicity and a weak one. -/
theorem isCKDomainOfMonogenicity_iff_isCKWeakDomainOfMonogenicity (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) :
    IsCKDomainOfMonogenicity Ω ↔ IsCKWeakDomainOfMonogenicity Ω :=
  ⟨fun h => h.isCKWeakDomainOfMonogenicity hΩo hΩc,
    fun _ => isCKDomainOfMonogenicity hn hΩo⟩

/-! ## §3: monogenic convexity -/

/-- **The monogenic hull** `K̂_Ω` [DBP, Definition 3.1, p. 55]: the `M(Ω)`-convex hull, with
`|·|₀`. -/
def ckMonogenicHull (Ω K : Set (EuclideanPoint (n + 1))) : Set (EuclideanPoint (n + 1)) :=
  familyConvexHull Ω ((fun f x => CliffordSelf.ofCl (f x)) '' {f | IsCKMonogenicOn Ω f}) K

/-- **Monogenic convexity** [DBP, Definition 3.3, p. 55]: every compact `K ⊆ Ω` has a compact
monogenic hull. -/
def IsCKMonogenicallyConvex (Ω : Set (EuclideanPoint (n + 1))) : Prop :=
  IsFamilyConvex Ω ((fun f x => CliffordSelf.ofCl (f x)) '' {f | IsCKMonogenicOn Ω f})

theorem isCKMonogenicOn_ckFueterZ (Ω : Set (EuclideanPoint (n + 1))) (l : Fin n) :
    IsCKMonogenicOn Ω (ckFueterZ l) :=
  ⟨(contDiff_coords_ckFueterZ l).contDiffOn.of_le (by simp),
    fun x _ => ckPointDirac_ckFueterZ l x⟩

/-- **The hull of a family containing the hypercomplex variables `ξ_l` is bounded** [DBP,
Definition 3.1, p. 55], `n ≥ 1`, for `K` compact. -/
theorem isBounded_familyConvexHull_of_ckFueterZ_mem (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1))}
    {F : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (hξ : ∀ l : Fin n, ckFueterZ l ∈ F) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) :
    Bornology.IsBounded (familyConvexHull Ω ((fun f x => CliffordSelf.ofCl (f x)) '' F) K) := by
  have hbd : ∀ l : Fin n, ∃ M, 0 ≤ M ∧ ∀ q ∈ K, ‖CliffordSelf.ofCl (ckFueterZ l q)‖ ≤ M := by
    intro l
    have hc : ContinuousOn (fun q => CliffordSelf.ofCl (ckFueterZ l q)) K :=
      ((isCKMonogenicOn_ckFueterZ univ l).continuousOn_ofCl).mono (subset_univ _)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨max M 0, le_max_right _ _, fun q hq => (hM q hq).trans (le_max_left _ _)⟩
  choose M hM0 hM using hbd
  set R := ∑ l, M l
  have hR : ∀ l, M l ≤ R := fun l =>
    Finset.single_le_sum (f := M) (fun l _ => hM0 l) (Finset.mem_univ l)
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R, fun x hx => ?_⟩
  have hxl : ∀ l : Fin n, x 0 ^ 2 + x l.succ ^ 2 ≤ M l ^ 2 := by
    intro l
    have h1 := norm_le_of_mem_familyConvexHull hx ⟨ckFueterZ l, hξ l, rfl⟩ (hM0 l) (hM l)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [sq_norm_ofCl_ckFueterZ] at h2
    have h3 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    nlinarith [sq_nonneg (x 0), sq_nonneg (x l.succ)]
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg ((hM0 ⟨0, hn⟩).trans (hR _))).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Fin.cases ?_ (fun l => ?_) i
  · have h := hxl ⟨0, hn⟩
    exact (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x (Fin.succ ⟨0, hn⟩))]) (hM0 _)).trans
      (hR _)
  · have h := hxl l
    exact (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0)]) (hM0 _)).trans (hR _)

/-- **[DBP, Theorem 3.4], p. 55**: every open set of `ℝ^{n+1}`, `n ≥ 1`, is monogenically convex.
The hull of a compact `K ⊆ Ω` is bounded (the `ξ_l`), relatively closed, and a point `u ∉ Ω` of
its closure is excluded by `E(x − u)`, monogenic in `Ω`, bounded on `K` and unbounded near `u`. -/
theorem isCKMonogenicallyConvex (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) : IsCKMonogenicallyConvex Ω := by
  intro K hKΩ hK
  set H := ckMonogenicHull Ω K
  have hcont : ∀ φ ∈ (fun f x => CliffordSelf.ofCl (f x)) '' {f | IsCKMonogenicOn Ω f},
      ContinuousOn φ Ω := by
    rintro _ ⟨f, hf, rfl⟩; exact hf.continuousOn_ofCl
  obtain ⟨C, hC, hHC⟩ := exists_isClosed_familyConvexHull_eq_inter_of_continuousOn hΩ hcont K
  change H = Ω ∩ C at hHC
  have hbdd : Bornology.IsBounded H :=
    isBounded_familyConvexHull_of_ckFueterZ_mem hn (F := {f | IsCKMonogenicOn Ω f})
      (fun l => isCKMonogenicOn_ckFueterZ Ω l) hK
  have hclΩ : closure H ⊆ Ω := by
    intro u hu
    by_contra huΩ
    set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
      fun x => ckFundamentalSolution n (x - u)
    have hg : IsCKMonogenicOn Ω g := (isCKMonogenicOn_ckFundamentalSolution_sub u).mono
      fun x hx hxu => huΩ (hxu ▸ hx)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn_ofCl.mono hKΩ)
    have hMH : ∀ x ∈ H, ‖CliffordSelf.ofCl (g x)‖ ≤ max M 0 := fun x hx =>
      norm_le_of_mem_familyConvexHull hx ⟨g, hg, rfl⟩ (le_max_right _ _)
        fun q hq => (hM q hq).trans (le_max_left _ _)
    have hne' : (𝓝[H] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
    have hle : 𝓝[H] u ≤ 𝓝[≠] u := nhdsWithin_mono u fun x hx hxu => huΩ (hxu ▸ hx.1)
    obtain ⟨x, hx1, hx2⟩ := (((tendsto_norm_ofCl_ckFundamentalSolution_sub hn u).mono_left hle
      |>.eventually_gt_atTop (max M 0)).and self_mem_nhdsWithin).exists
    exact absurd (hMH x hx2) (not_le.2 hx1)
  have hHcl : IsClosed H := isClosed_of_closure_subset fun u hu => by
    rw [hHC]
    exact ⟨hclΩ hu, closure_minimal (hHC ▸ inter_subset_right) hC hu⟩
  exact Metric.isCompact_of_isClosed_isBounded hHcl hbdd

/-! ## §4: monogenic existence domains -/

/-- **A weak monogenic existence domain for `f`** [DBP, Definition 4.1 (i), p. 56]: for each
monogenic `F` in a domain `Ω' ⊋ Ω`, `F|_Ω ≠ f`. -/
def IsCKWeakMonogenicExistenceDomain (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ∀ Ω' : Set (EuclideanPoint (n + 1)), IsOpen Ω' → IsConnected Ω' → Ω ⊂ Ω' →
    ∀ F, IsCKMonogenicOn Ω' F → ¬ EqOn F f Ω

/-- **A monogenic existence domain for `f`** [DBP, Definition 4.1 (ii), p. 56]: for each pair of
domains `U₁`, `U₂` with `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` and each monogenic `F` in `U₁`,
`F|_{U₂} ≠ f|_{U₂}`. -/
def IsCKMonogenicExistenceDomain (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ∀ U₁ U₂ : Set (EuclideanPoint (n + 1)), IsOpen U₁ → IsConnected U₁ → IsOpen U₂ →
    IsConnected U₂ → U₂ ⊆ Ω ∩ U₁ → Ω ∩ U₁ ≠ U₁ → ∀ F, IsCKMonogenicOn U₁ F → ¬ EqOn F f U₂

/-- **[DBP, §4, Remarks (ii)], p. 56**: a monogenic existence domain for `f` is a weak one. -/
theorem IsCKMonogenicExistenceDomain.isCKWeakMonogenicExistenceDomain
    {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h : IsCKMonogenicExistenceDomain Ω f) : IsCKWeakMonogenicExistenceDomain Ω f := by
  intro Ω' hΩ'o hΩ'c hss F hF
  refine h Ω' Ω hΩ'o hΩ'c hΩo hΩc (fun p hp => ⟨hp, hss.1 hp⟩) ?_ F hF
  rw [inter_eq_left.2 hss.1]; exact hss.ne

/-- **[DBP, §4, Remarks (ii)], p. 56**: a monogenic existence domain for a monogenic `f` is a
domain of monogenicity. -/
theorem IsCKMonogenicExistenceDomain.isCKDomainOfMonogenicity {Ω : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f)
    (h : IsCKMonogenicExistenceDomain Ω f) : IsCKDomainOfMonogenicity Ω := by
  rintro ⟨U₁, U₂, hU₁o, hU₁c, hU₂o, hU₂c, hsub, hne, hext⟩
  obtain ⟨F, hF, hEq⟩ := hext f hf
  exact h U₁ U₂ hU₁o hU₁c hU₂o hU₂c hsub hne F hF hEq

/-- **[DBP, §4, Remarks (ii)], p. 56**: a weak monogenic existence domain for a monogenic `f` is a
weak domain of monogenicity. -/
theorem IsCKWeakMonogenicExistenceDomain.isCKWeakDomainOfMonogenicity
    {Ω : Set (EuclideanPoint (n + 1))} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKMonogenicOn Ω f) (h : IsCKWeakMonogenicExistenceDomain Ω f) :
    IsCKWeakDomainOfMonogenicity Ω := fun Ω' hΩ'o hΩ'c hss =>
  ⟨f, hf, h Ω' hΩ'o hΩ'c hss⟩

/-- **[DBP, Proposition 4.2], p. 56**: on a domain locally connected at the boundary, a weak
monogenic existence domain for a monogenic `f` is a monogenic existence domain for `f`. -/
private theorem IsCKWeakMonogenicExistenceDomain.isCKMonogenicExistenceDomain (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hloc : IsLocallyConnectedAtFrontier Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f)
    (h : IsCKWeakMonogenicExistenceDomain Ω f) : IsCKMonogenicExistenceDomain Ω f := by
  intro U₁ U₂ hU₁o hU₁c hU₂o hU₂c hsub hne F hF hEq
  obtain ⟨u₀, hu₀⟩ := hU₂c.nonempty
  obtain ⟨C, hCo, hCU, hss, hconn, hCW⟩ :=
    exists_isConnected_union_of_isLocallyConnectedAtFrontier hΩo hΩc hU₁o hU₁c.isPreconnected
      hloc (hsub hu₀) fun h' => hne (Subset.antisymm inter_subset_right fun p hp => ⟨h' hp, hp⟩)
  have hW := eqOn_connectedComponentIn_of_isCKMonogenicOn hn hΩo hU₁o hU₂o hsub hf hF hEq hu₀
  obtain ⟨G, hG, hGf⟩ := exists_isCKMonogenicOn_union_eqOn hΩo hCo hf (hF.mono hCU)
    fun p hp => hW (hCW hp)
  exact h (Ω ∪ C) (hΩo.union hCo) hconn hss G hG hGf

/-- **[DBP, Proposition 4.2], p. 56**: if the domain `Ω` is locally connected (here: at the
boundary), then for a monogenic `f` in `Ω`, `Ω` is a monogenic existence domain for `f` iff it is
a weak one. -/
theorem isCKMonogenicExistenceDomain_iff_isCKWeakMonogenicExistenceDomain (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hloc : IsLocallyConnectedAtFrontier Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicOn Ω f) :
    IsCKMonogenicExistenceDomain Ω f ↔ IsCKWeakMonogenicExistenceDomain Ω f :=
  ⟨fun h => h.isCKWeakMonogenicExistenceDomain hΩo hΩc,
    fun h => h.isCKMonogenicExistenceDomain hn hΩo hΩc hloc hf⟩

end CliffordAnalysis
