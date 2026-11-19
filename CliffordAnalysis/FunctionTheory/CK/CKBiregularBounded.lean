/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularAnalytic

/-!
# Locally bounded biregular functions

[BP84, Theorem 2.2] (`analyticOnNhd_of_isCKBiregular_of_locallyBounded`): a biregular function
bounded on the compact subsets of `Ω` is real-analytic.  The consequences the papers draw from the
Hartogs theorem [BP84, Theorem 2.4] are proved here for locally bounded biregular functions; the
bound is redundant for `n ≥ 1` (`locallyBounded_of_isCKBiregular`,
`FunctionTheory/CK/CKBiregularHartogs.lean`), which the Literature statements use:

* `harmonic_of_isCKBiregular_of_locallyBounded` — **harmonic in all `2n + 2` variables**
  [BP84, Corollary 2.5];
* `tendstoLocallyUniformlyOn_iteratedFDeriv_of_isCKBiregular` — **all derivatives of a locally
  uniformly convergent sequence converge** [BP84, Theorem 2.12]: read on `ℝ^{2n+2}` through
  `biEuclideanEquiv`, the coordinates are harmonic (`harmonicOnNhd_comp_biEuclideanEquiv`), and for
  harmonic functions every iterated derivative converges
  (`tendstoLocallyUniformlyOn_iteratedFDeriv_of_harmonicOnNhd`), by induction from the first
  derivatives (`tendstoLocallyUniformlyOn_fderiv_apply`) with
  `‖D^{m+1}A − D^{m+1}B‖ ≤ ∑ᵢ ‖Dᵐ∂ᵢA − Dᵐ∂ᵢB‖` (`norm_iteratedFDeriv_succ_sub_le_single`), and
  coordinatewise (`tendstoLocallyUniformlyOn_iteratedFDeriv_pi`);
* `isPlurisubconstantOn_norm_rpow_of_isCKBiregular` — **`|f|₀^p` is plurisubconstant**, `p ≥ 1`
  [BPdom, Remark 3.6]: continuous, and subconstant on the slices by [BPdom, Remark 3.2], on the
  `y`-slices through reversion, which preserves `|·|₀` (`norm_ofCl_reverse`);
* `exists_isClosed_familyConvexHull_eq_inter` — **the `F`-convex hull is relatively closed**
  [BPdom, Proposition 2.6 (i)]: the functions of `F` are continuous.

The papers' own statements: `Literature/BrackxPincket1985HartogsTheorems.lean`,
`Literature/BrackxPincket1985BiregularDomains.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-- **A locally bounded biregular function is harmonic** in all `2n + 2` variables, `n ≥ 1`. -/
theorem harmonic_of_isCKBiregular_of_locallyBounded (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f)
    (hb : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) :
    ContDiffOn ℝ ∞ (fun p => 𝔈 n (f p)) Ω ∧ ∀ p ∈ Ω,
      ∑ i : Fin (n + 1), (iteratedFDeriv ℝ 2 (fun p => 𝔈 n (f p)) p
          ![(Pi.single i 1, 0), (Pi.single i 1, 0)] +
        iteratedFDeriv ℝ 2 (fun p => 𝔈 n (f p)) p ![(0, Pi.single i 1), (0, Pi.single i 1)]) =
        0 := by
  have hs := contDiffOn_of_isCKBiregular_of_locallyBounded hΩ hf hb
  exact ⟨hs, fun p hp => sum_iteratedFDeriv_two_eq_zero_of_isCKBiregular hn hΩ hf
    (hs.of_le (by simp)) hp⟩

/-- **Reversion preserves `|·|₀`**: it changes the sign of some coordinates only. -/
theorem norm_ofCl_reverse (a : EuclideanCliffordAlgebra n) :
    ‖CliffordSelf.ofCl (rev a)‖ = ‖CliffordSelf.ofCl a‖ := by
  classical
  have hsum : ∀ t : Finset (Fin n) → ℝ,
      𝔈 n (∑ A, t A • euclideanCliffordMonomial n A) = t := fun t => by
    funext B
    simp [← euclideanCliffordBasis_eq_monomial, euclideanCliffordCoordinateEquiv, Pi.single_apply]
  have ha : a = ∑ A, 𝔈 n a A • euclideanCliffordMonomial n A :=
    (𝔈 n).injective (by rw [hsum])
  have hc : ∀ s, 𝔈 n (rev a) s = (-1 : ℝ) ^ (s.card * (s.card - 1) / 2) * 𝔈 n a s := by
    intro s
    have hr : rev a = ∑ A, ((-1 : ℝ) ^ (A.card * (A.card - 1) / 2) * 𝔈 n a A) •
        euclideanCliffordMonomial n A := by
      conv_lhs => rw [ha]
      simp only [map_sum, map_smul, reverse_euclideanCliffordMonomial, smul_smul, mul_comm]
    rw [hr, hsum]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm_ofCl, sq_norm_ofCl]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hc, mul_pow, ← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul]

/-- **`|f|₀^p` is plurisubconstant** for a locally bounded biregular `f`, `p ≥ 1`, `n ≥ 1`:
continuous, and subconstant on the slices by [BPdom, Remark 3.2], the `y`-slices through
reversion. -/
theorem isPlurisubconstantOn_norm_rpow_of_isCKBiregular (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f)
    (hb : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) {p : ℝ} (hp : 1 ≤ p) :
    IsPlurisubconstantOn (fun q => ((‖CliffordSelf.ofCl (f q)‖ ^ p : ℝ) : EReal)) Ω := by
  have hc := (contDiffOn_of_isCKBiregular_of_locallyBounded hΩ hf hb).continuousOn
  refine ⟨?_, fun y => ?_, fun x => ?_⟩
  · have h : ContinuousOn (fun q => ‖CliffordSelf.ofCl (f q)‖ ^ p) Ω := by
      have e : ∀ a : EuclideanCliffordAlgebra n,
          ‖CliffordSelf.ofCl a‖ = √(2 ^ n * ∑ S, (𝔈 n a S) ^ 2) := fun a => by
        rw [← sq_norm_ofCl, Real.sqrt_sq (norm_nonneg _)]
      simp_rw [e]
      exact (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul
        (continuousOn_finsetSum _ fun S _ => ((continuous_apply S).comp_continuousOn hc).pow 2))).rpow_const
        fun _ _ => Or.inr (by linarith)
    exact (continuous_coe_real_ereal.comp_continuousOn h).upperSemicontinuousOn
  · exact isSubconstantOn_norm_rpow_of_ckPointDirac hn (isOpen_slice_left hΩ y) (hf.1 y)
      (fun x hx => hf.2.2.1 (x, y) hx) hp
  · have h := isSubconstantOn_norm_rpow_of_ckPointDirac (g := fun y => rev (f (x, y))) hn
      (isOpen_slice_right hΩ x) (contDiffOn_reverse (hf.2.1 x))
      (fun y hy => by
        show ckPointDirac (fun z => rev (f (x, z))) y = 0
        rw [ckPointDirac_reverse_eq, hf.2.2.2 (x, y) hy, map_zero]) hp
    simpa only [norm_ofCl_reverse] using h

/-- **The convex hull with respect to locally bounded biregular functions is relatively closed**
in `Ω`, `n ≥ 1`: they are continuous. -/
theorem exists_isClosed_familyConvexHull_eq_inter
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (hF : ∀ f ∈ F, IsCKBiregular Ω f ∧
      ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C)
    (K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    ∃ C, IsClosed C ∧ familyConvexHull Ω ((fun f p => 𝔈 n (f p)) '' F) K = Ω ∩ C := by
  set S : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n) :=
    (fun f p => 𝔈 n (f p)) '' F with hS
  set H := familyConvexHull Ω S K with hH
  have hmem : ∀ q, q ∈ H ↔ q ∈ Ω ∧ ∀ g ∈ S,
      (‖g q‖₊ : ENNReal) ≤ ⨆ r ∈ K, (‖g r‖₊ : ENNReal) := fun q => Iff.rfl
  refine ⟨closure H, isClosed_closure, Subset.antisymm (fun q hq => ⟨((hmem q).1 hq).1,
    subset_closure hq⟩) fun q hq => ?_⟩
  obtain ⟨hqΩ, hqc⟩ := hq
  refine (hmem q).2 ⟨hqΩ, ?_⟩
  rintro g ⟨f, hfF, rfl⟩
  have hc := (contDiffOn_of_isCKBiregular_of_locallyBounded hΩ (hF f hfF).1
    (hF f hfF).2).continuousOn
  have hcq : ContinuousAt (fun r => ((‖𝔈 n (f r)‖₊ : NNReal) : ENNReal)) q :=
    ENNReal.continuous_coe.continuousAt.comp
      (continuous_nnNorm.continuousAt.comp (hc.continuousAt (hΩ.mem_nhds hqΩ)))
  have hne : (𝓝[H] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hqc
  have hT : Tendsto (fun r => ((‖𝔈 n (f r)‖₊ : NNReal) : ENNReal)) (𝓝[H] q)
      (𝓝 ((‖𝔈 n (f q)‖₊ : NNReal) : ENNReal)) := hcq.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[H] q, ((‖𝔈 n (f r)‖₊ : NNReal) : ENNReal) ≤
      ⨆ r ∈ K, ((‖𝔈 n (f r)‖₊ : NNReal) : ENNReal) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h1 := ((hmem r).1 hr).2 (fun p => 𝔈 n (f p)) ⟨f, hfF, rfl⟩
    exact h1
  show ((‖𝔈 n (f q)‖₊ : NNReal) : ENNReal) ≤ ⨆ r ∈ K, ((‖𝔈 n (f r)‖₊ : NNReal) : ENNReal)
  exact le_of_tendsto hT hev

/-! ## All derivatives of locally uniform limits -/

section Iterated

variable {N : ℕ}

/-- **`DG(y)v = ∑ᵢ vᵢ ∂ᵢG(y)`** on `ℝ^N`. -/
theorem fderiv_apply_eq_sum_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : EuclideanSpace ℝ (Fin N) → E) (y v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ G y v = ∑ i, v i • fderiv ℝ G y (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v]
  simp [map_sum, map_smul]

/-- **`D^{m+1}G(x)(v) = ∑ᵢ (v_last)ᵢ Dᵐ(∂ᵢG)(x)(v_init)`** on `ℝ^N`, `G` smooth on `U` open. -/
theorem iteratedFDeriv_succ_apply_eq_sum_single {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {G : EuclideanSpace ℝ (Fin N) → E} (hG : ContDiffOn ℝ ∞ G U) (m : ℕ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) (v : Fin (m + 1) → EuclideanSpace ℝ (Fin N)) :
    iteratedFDeriv ℝ (m + 1) G x v = ∑ i, v (Fin.last m) i •
      iteratedFDeriv ℝ m (fun z => fderiv ℝ G z (EuclideanSpace.single i 1)) x (Fin.init v) := by
  have hd : ContDiffAt ℝ m (fun y => fderiv ℝ G y) x :=
    ((hG.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hx)).of_le
      (by exact_mod_cast le_top)
  have hp : ∀ i : Fin N,
      ContDiffAt ℝ m (fun z => fderiv ℝ G z (EuclideanSpace.single i 1)) x :=
    fun i => hd.clm_apply contDiffAt_const
  rw [iteratedFDeriv_succ_apply_right]
  set w := v (Fin.last m)
  have h1 := (ContinuousLinearMap.apply ℝ E w).iteratedFDeriv_comp_left hd le_rfl
  have h2 : iteratedFDeriv ℝ m (fun y => fderiv ℝ G y) x (Fin.init v) w =
      iteratedFDeriv ℝ m ((ContinuousLinearMap.apply ℝ E w) ∘ fun y => fderiv ℝ G y) x
        (Fin.init v) := by
    rw [h1]
    rfl
  rw [h2, show ((ContinuousLinearMap.apply ℝ E w) ∘ fun y => fderiv ℝ G y) =
      fun y => ∑ i, w i • fderiv ℝ G y (EuclideanSpace.single i 1) from
    funext fun y => fderiv_apply_eq_sum_single G y w,
    iteratedFDeriv_fun_sum_apply fun i _ => (hp i).const_smul (w i)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (hp i), smul_apply]

/-- **`‖D^{m+1}A(x) − D^{m+1}B(x)‖ ≤ ∑ᵢ ‖Dᵐ∂ᵢA(x) − Dᵐ∂ᵢB(x)‖`** on `ℝ^N`. -/
theorem norm_iteratedFDeriv_succ_sub_le_single {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {A B : EuclideanSpace ℝ (Fin N) → E} (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (m : ℕ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ (m + 1) A x - iteratedFDeriv ℝ (m + 1) B x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ A z (EuclideanSpace.single i 1)) x -
        iteratedFDeriv ℝ m (fun z => fderiv ℝ B z (EuclideanSpace.single i 1)) x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  rw [sub_apply, iteratedFDeriv_succ_apply_eq_sum_single hU hA m hx,
    iteratedFDeriv_succ_apply_eq_sum_single hU hB m hx, ← Finset.sum_sub_distrib,
    Fin.prod_univ_castSucc]
  set PA := fun i : Fin N =>
    iteratedFDeriv ℝ m (fun z => fderiv ℝ A z (EuclideanSpace.single i 1)) x
  set PB := fun i : Fin N =>
    iteratedFDeriv ℝ m (fun z => fderiv ℝ B z (EuclideanSpace.single i 1)) x
  calc ‖∑ i, (v (Fin.last m) i • PA i (Fin.init v) - v (Fin.last m) i • PB i (Fin.init v))‖
      ≤ ∑ i, ‖v (Fin.last m) i • (PA i - PB i) (Fin.init v)‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [sub_apply, smul_sub]
    _ ≤ ∑ i, ‖PA i - PB i‖ * ((∏ j : Fin m, ‖v (Fin.castSucc j)‖) * ‖v (Fin.last m)‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        have hle := ContinuousMultilinearMap.le_opNorm (PA i - PB i) (Fin.init v)
        have hv : ‖v (Fin.last m) i‖ ≤ ‖v (Fin.last m)‖ := PiLp.norm_apply_le (v (Fin.last m)) i
        calc ‖v (Fin.last m) i‖ * ‖(PA i - PB i) (Fin.init v)‖
            ≤ ‖v (Fin.last m)‖ * (‖PA i - PB i‖ * ∏ j, ‖Fin.init v j‖) :=
              mul_le_mul hv hle (norm_nonneg _) (norm_nonneg _)
          _ = _ := by simp only [Fin.init]; ring
    _ = _ := by rw [Finset.sum_mul]

/-- **All derivatives of a locally uniform limit of harmonic functions converge** locally
uniformly, `N ≥ 2`: the first derivatives do (`tendstoLocallyUniformlyOn_fderiv_apply`), they are
harmonic, and `‖D^{m+1}A − D^{m+1}B‖ ≤ ∑ᵢ ‖Dᵐ∂ᵢA − Dᵐ∂ᵢB‖`. -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_of_harmonicOnNhd (hN : 2 ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (m : ℕ) :
    ∀ {F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ},
      (∀ j, HarmonicOnNhd (F j) U) → TendstoLocallyUniformlyOn F f atTop U →
      TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ m (F j)) (iteratedFDeriv ℝ m f)
        atTop U := by
  induction m with
  | zero =>
    intro F f _ hlim
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin N))
      ℝ).symm.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn hlim
  | succ m ih =>
    intro F f hF hlim
    have hf := harmonicOnNhd_of_tendstoLocallyUniformlyOn hN hU (Eventually.of_forall hF) hlim
    have hpart : ∀ i : Fin N, TendstoLocallyUniformlyOn
        (fun j => iteratedFDeriv ℝ m (fun z => fderiv ℝ (F j) z (EuclideanSpace.single i 1)))
        (iteratedFDeriv ℝ m (fun z => fderiv ℝ f z (EuclideanSpace.single i 1))) atTop U :=
      fun i => ih (fun j => harmonicOnNhd_fderiv_apply hN (hF j) _)
        (tendstoLocallyUniformlyOn_fderiv_apply hN hU (Eventually.of_forall hF) hlim _)
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    have hεN : 0 < ε / (N + 1) := by positivity
    choose t ht hev using fun i => Metric.tendstoLocallyUniformlyOn_iff.1 (hpart i) _ hεN x hx
    refine ⟨(⋂ i, t i) ∩ U, Filter.inter_mem (Filter.iInter_mem.2 ht) self_mem_nhdsWithin, ?_⟩
    filter_upwards [Filter.eventually_all.2 hev] with j hj y hy
    rw [dist_eq_norm]
    calc ‖iteratedFDeriv ℝ (m + 1) f y - iteratedFDeriv ℝ (m + 1) (F j) y‖
        ≤ ∑ i, ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ f z (EuclideanSpace.single i 1)) y -
            iteratedFDeriv ℝ m (fun z => fderiv ℝ (F j) z (EuclideanSpace.single i 1)) y‖ :=
          norm_iteratedFDeriv_succ_sub_le_single hU (contDiffOn_of_harmonicOnNhd hN hf)
            (contDiffOn_of_harmonicOnNhd hN (hF j)) m hy.2
      _ ≤ ∑ _i : Fin N, ε / (N + 1) :=
          Finset.sum_le_sum fun i _ => by
            rw [← dist_eq_norm]
            exact (hj i y (mem_iInter.1 hy.1 i)).le
      _ < ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith

/-- Coordinatewise convergence of the derivatives of functions with values in `ι → ℝ`. -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_pi {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ι : Type*} [Fintype ι] {U : Set V} (hU : IsOpen U) {A : ℕ → V → ι → ℝ}
    {a : V → ι → ℝ} (hA : ∀ s, ContDiffOn ℝ ∞ (A s) U) (ha : ContDiffOn ℝ ∞ a U) (m : ℕ)
    (h : ∀ i, TendstoLocallyUniformlyOn (fun s => iteratedFDeriv ℝ m (fun z => A s z i))
      (iteratedFDeriv ℝ m (fun z => a z i)) atTop U) :
    TendstoLocallyUniformlyOn (fun s => iteratedFDeriv ℝ m (A s)) (iteratedFDeriv ℝ m a)
      atTop U := by
  have hcoord : ∀ {B : V → ι → ℝ}, ContDiffOn ℝ ∞ B U → ∀ z ∈ U, ∀ i,
      iteratedFDeriv ℝ m (fun w => B w i) z =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).compContinuousMultilinearMap
          (iteratedFDeriv ℝ m B z) := fun {B} hB z hz i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).iteratedFDeriv_comp_left
      ((hB.contDiffAt (hU.mem_nhds hz)).of_le (by exact_mod_cast le_top)) le_rfl
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hεN : 0 < ε / (Fintype.card ι + 1) := by positivity
  choose t ht hev using fun i => Metric.tendstoLocallyUniformlyOn_iff.1 (h i) _ hεN x hx
  refine ⟨(⋂ i, t i) ∩ U, Filter.inter_mem (Filter.iInter_mem.2 ht) self_mem_nhdsWithin, ?_⟩
  filter_upwards [Filter.eventually_all.2 hev] with j hj y hy
  rw [dist_eq_norm]
  have hb : ‖iteratedFDeriv ℝ m a y - iteratedFDeriv ℝ m (A j) y‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ m (fun z => a z i) y - iteratedFDeriv ℝ m (fun z => A j z i) y‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have e : (iteratedFDeriv ℝ m a y - iteratedFDeriv ℝ m (A j) y) v i =
        (iteratedFDeriv ℝ m (fun z => a z i) y - iteratedFDeriv ℝ m (fun z => A j z i) y) v := by
      rw [hcoord ha y hy.2 i, hcoord (hA j) y hy.2 i]
      rfl
    rw [e, Finset.sum_mul]
    refine (ContinuousMultilinearMap.le_opNorm _ v).trans ?_
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ m (fun z => a z i) y -
      iteratedFDeriv ℝ m (fun z => A j z i) y‖ * ∏ k, ‖v k‖)
      (fun i _ => by positivity) (Finset.mem_univ i)
  calc _ ≤ _ := hb
    _ ≤ ∑ _i : ι, ε / (Fintype.card ι + 1) := Finset.sum_le_sum fun i _ => by
        rw [← dist_eq_norm]
        exact (hj i y (mem_iInter.1 hy.1 i)).le
    _ < ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end Iterated

/-- A biregular function of class `C²`, read on `ℝ^{2n+2}`, is harmonic, `n ≥ 1`. -/
theorem harmonicOnNhd_comp_biEuclideanEquiv (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (hs : ContDiffOn ℝ 2 (fun p => 𝔈 n (f p)) Ω) :
    HarmonicOnNhd ((fun p => 𝔈 n (f p)) ∘ biEuclideanEquiv (n + 1))
      (biEuclideanEquiv (n + 1) ⁻¹' Ω) := by
  have hΩ' : IsOpen (biEuclideanEquiv (n + 1) ⁻¹' Ω) :=
    hΩ.preimage (biEuclideanEquiv (n + 1)).continuous
  intro z hz
  refine ⟨(hs.contDiffAt (hΩ.mem_nhds hz)).comp z
    (biEuclideanEquiv (n + 1)).contDiff.contDiffAt, ?_⟩
  filter_upwards [hΩ'.mem_nhds hz] with z' hz'
  rw [laplacian_comp_biEuclideanEquiv, Pi.zero_apply]
  exact sum_iteratedFDeriv_two_eq_zero_of_isCKBiregular hn hΩ hf hs hz'

/-- **Weierstrass's theorem for biregular functions, all derivatives** ([BP84, Theorem 2.12], the
derivatives), for locally bounded biregular `F_s`, `n ≥ 1`: if they converge locally uniformly
to `f`, then `f` is `C^∞` and every iterated derivative converges locally uniformly.  On
`ℝ^{2n+2}` the coordinates are harmonic (`harmonicOnNhd_comp_biEuclideanEquiv`). -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_of_isCKBiregular (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ s, IsCKBiregular Ω (F s))
    (hFb : ∀ s, ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (F s p)‖ ≤ C)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hlim : TendstoLocallyUniformlyOn (fun s p => 𝔈 n (F s p)) (fun p => 𝔈 n (f p)) atTop Ω)
    (m : ℕ) :
    ContDiffOn ℝ ∞ (fun p => 𝔈 n (f p)) Ω ∧
      TendstoLocallyUniformlyOn (fun s => iteratedFDeriv ℝ m (fun p => 𝔈 n (F s p)))
        (iteratedFDeriv ℝ m (fun p => 𝔈 n (f p))) atTop Ω := by
  set Ψ := biEuclideanEquiv (n + 1) with hΨ
  set U := Ψ ⁻¹' Ω with hUdef
  have hU : IsOpen U := hΩ.preimage Ψ.continuous
  have hN : 2 ≤ n + 1 + (n + 1) := by omega
  set A : ℕ → EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) → EuclideanCliffordCoordinates n :=
    fun s z => 𝔈 n (F s (Ψ z)) with hAdef
  set a : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) → EuclideanCliffordCoordinates n :=
    fun z => 𝔈 n (f (Ψ z)) with hadef
  have hAh : ∀ s, HarmonicOnNhd (A s) U := fun s =>
    harmonicOnNhd_comp_biEuclideanEquiv hn hΩ (hF s)
      ((contDiffOn_of_isCKBiregular_of_locallyBounded hΩ (hF s) (hFb s)).of_le (by simp))
  have hmaps : MapsTo Ψ U Ω := fun z hz => hz
  have hlimA : TendstoLocallyUniformlyOn A a atTop U :=
    hlim.comp Ψ hmaps Ψ.continuous.continuousOn
  have hlimS : ∀ S, TendstoLocallyUniformlyOn (fun s z => A s z S) (fun z => a z S) atTop U :=
    fun S => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ)
      S).uniformContinuous.comp_tendstoLocallyUniformlyOn hlimA
  have hAhS : ∀ s S, HarmonicOnNhd (fun z => A s z S) U := fun s S =>
    (hAh s).comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) S)
  have hahS : ∀ S, HarmonicOnNhd (fun z => a z S) U := fun S =>
    harmonicOnNhd_of_tendstoLocallyUniformlyOn hN hU (Eventually.of_forall fun s => hAhS s S)
      (hlimS S)
  have hAs : ∀ s, ContDiffOn ℝ ∞ (A s) U := fun s =>
    contDiffOn_pi.2 fun S => contDiffOn_of_harmonicOnNhd hN (hAhS s S)
  have has : ContDiffOn ℝ ∞ a U := contDiffOn_pi.2 fun S => contDiffOn_of_harmonicOnNhd hN (hahS S)
  -- back to `Ω`
  have hcomp : ∀ (B : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) → EuclideanCliffordCoordinates n),
      (fun p => B (Ψ.symm p)) = B ∘ Ψ.symm := fun B => rfl
  have hfA : (fun p => 𝔈 n (f p)) = a ∘ Ψ.symm := funext fun p => by
    simp [hadef]
  have hFA : ∀ s, (fun p => 𝔈 n (F s p)) = A s ∘ Ψ.symm := fun s => funext fun p => by
    simp [hAdef]
  have hsymm : MapsTo Ψ.symm Ω U := fun p hp => by simpa [hUdef] using hp
  refine ⟨?_, ?_⟩
  · rw [hfA]
    exact has.comp Ψ.symm.contDiff.contDiffOn hsymm
  · have hDA := tendstoLocallyUniformlyOn_iteratedFDeriv_pi hU hAs has m fun S =>
      tendstoLocallyUniformlyOn_iteratedFDeriv_of_harmonicOnNhd hN hU m (fun s => hAhS s S)
        (hlimS S)
    have hD := ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin m => (Ψ.symm : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))))).uniformContinuous.comp_tendstoLocallyUniformlyOn
      (hDA.comp Ψ.symm hsymm Ψ.symm.continuous.continuousOn))
    have hrule : ∀ (B : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) → EuclideanCliffordCoordinates n)
        (p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)),
        iteratedFDeriv ℝ m (B ∘ Ψ.symm) p =
          (iteratedFDeriv ℝ m B (Ψ.symm p)).compContinuousLinearMap fun _ => Ψ.symm := by
      intro B p
      rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
      have h := Ψ.symm.iteratedFDerivWithin_comp_right B uniqueDiffOn_univ (x := p) (mem_univ _) m
      rwa [preimage_univ] at h
    rw [hfA]
    simp_rw [hFA]
    refine hD.congr_right ?_ |>.congr ?_
    · intro p _
      simp only [Function.comp_apply, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
      rw [hrule]
    · intro s p _
      simp only [Function.comp_apply, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
      rw [hrule]

end CliffordAnalysis
