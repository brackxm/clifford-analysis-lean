/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicAnalyticFunctionalsDual
public import CliffordAnalysis.FunctionTheory.CK.CKCauchyTransformMonogenic

/-!
# Every analytic functional on the indicatrices is a `T_f`

The surjectivity part of [DB80, Theorem 5.1, pp. 178–179], in the CK model (`A = Cl_{0,n}`,
`D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}`, `n ≥ 1`, the paper's `k ≥ 1` written `k + 1`): for `Ω` open, every
analytic functional `𝕋` on the indicatrices of `Ω` — read at the level of functions as in
`AnalyticFunctional/PolymonogenicAnalyticFunctionals.lean` (`IsCKIndicatrixFunctional`) — is
`T_f : u ↦ ∫ u Dᵏ(f φ)` for a unique `f ∈ M_k(Ω; A)`, namely `f(a) = 𝕋(E_k(a − ·))`. The
general-`k` CK analogue of `AnalyticFunctional/AnalyticFunctionalsSurjective.lean`
([BDS82, 23.2], `k = 1`, vector model).

## Main results

* `ckPolyFundamentalSolution_sub_mem_ckRightRegularAtInfinitySet` — **`E_k(a − ·)` is an
  indicatrix** off any compact `K ∋ a` [DB80, p. 178]: `x ↦ E_k(x − a)` is the Cauchy transform
  of the Dirac measure at `a`, hence smooth, `(k+1)`-monogenic off `a` and regular at infinity
  ([DB79, p. 28]), and `E_k` is odd or even and fixed by the reversion.
* `contDiffOn_ckPointDirac_iterate_eqOn_zero_of_isCKIndicatrixFunctional` — **`f(a) =
  𝕋(E_k(a − ·))` is `(k+1)`-monogenic in `Ω`** [DB80, p. 178], and of class `C^∞`.
* `exists_mem_ckPolymonogenicSet_eq_ckFantappiePairing` — **`𝕋 = T_f`** [DB80, Theorem 5.1,
  pp. 178–179]: `𝕋 u = ckFantappiePairing k u φ f` for every compact `K ⊆ Ω`, every
  `u ∈ M̃^{(k)}(∁K; A)` and every `φ ∈ Φ(K)`.
* `eqOn_of_forall_eq_ckFantappiePairing` — **`f` is unique in `Ω`**, by the point evaluation
  `f(a) = T_{E_k(a − ·)} f` (`coords_eq_ckFantappiePairing`).

## The argument

Both steps rest on one identity: for `g` continuous vanishing
off a compact `K ⊆ Ω` and `v ∈ M̃^{(k)}(∁K; A)` with `v(x) = ∫ g(t) E_k(t − x) dt` on the compact
`Q` of the bound of `𝕋` off `K`, `∫ g f = 𝕋 v`. Riemann sums with common nodes `yᵢ ∈ K` and
weights `wᵢ` give `∫ g f ≈ ∑ wᵢ g(yᵢ) f(yᵢ) = 𝕋(∑ wᵢ g(yᵢ) E_k(yᵢ − ·))`,
by left `A`-linearity, and `∑ wᵢ g(yᵢ) E_k(yᵢ − ·) ≈ v` uniformly on `Q`, so the bound of `𝕋`
closes the gap.

* *Regularity.* `f` is continuous (the bound of `𝕋` and the uniform continuity of `E_k(a − t)`),
  and a weak solution of `D^{k+1}f = 0`: for a test function `ψ` in `Ω`, take
  `g = ψ D^{k+1}`, `K = supp ψ`, `v = 0`, since `∫ (ψD^{k+1})(t) E_k(t − x) dt = ±ψ(x) = 0` off
  `supp ψ` (`ckCoords_eq_integral_right_of_hasCompactSupport`). Weyl's lemma for `D^{k+1}`
  ([BP82, Theorem 3.8 (iii)]) makes `f` smooth, and a smooth weak solution is a strong one.
* *`𝕋 = T_f`.* For `u ∈ M̃^{(k)}(∁K; A)`, `φ = 1` on `V ⊇ K`, a compact neighbourhood `K'` of `K`
  in `Ω ∩ V` and a cutoff `χ`, `1` near `K` and supported inside `K'`:
  `T_u f = (−1)^{k+1} ∫ (((1 − χ)u)D^{k+1}) f` (`ckFantappiePairing_eq_integral_cutoff`), and
  `u(x) = (−1)^{k+1} ∫ (((1 − χ)u)D^{k+1})(t) E_k(t − x) dt` off `supp χ`, in particular on the
  compact `Q` of the bound of `𝕋` off `K'` — the representation outside a compact set
  [DB79, Theorem 4.2] for `rev ∘ u`, by reversion.

Deviations: the source shows `∂^α f(a) = T([∂^α E_k(a − ·)])` and obtains `D^k f = 0` by left
`A`-linearity; here the regularity of `f` comes from Weyl's lemma instead, and no derivative of
`𝕋` is formed. The density step — the source's Runge theorem for regular solutions — is replaced
by the Riemann sums of the representation outside a compact set, with poles in `K' ⊆ Ω`, as in
the case `k = 1` (`exists_sum_mul_fundamentalSolution_approx_of_tendsto`). The module
`M̃^{(k)}(∁K_j; A)/L_j`, its inductive limit and the dual are not built (see
`IsCKIndicatrixFunctional`).

The paper's own statements: `Literature/DelangheBrackx1980Duality.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-! ## `E_k(a − ·)` is an indicatrix -/

section Indicatrix

variable {k : ℕ} {K : Set (EuclideanPoint (n + 1))}

/-- `x ↦ E_k(x − a)` is the Cauchy transform of the Dirac measure at `a`, hence in `M̃_k(∁K; A)`
for `a ∈ K`. -/
theorem mem_ckRegularAtInfinitySet_sub_right (hn : 1 ≤ n) (k : ℕ) (hK : IsCompact K)
    {a : EuclideanPoint (n + 1)} (ha : a ∈ K) :
    (fun x => ckPolyFundamentalSolution n k (x - a)) ∈ ckRegularAtInfinitySet k Kᶜ := by
  classical
  set μp : Finset (Fin n) → Measure (EuclideanPoint (n + 1)) :=
    fun s => if s = ∅ then Measure.dirac a else 0 with hμp
  set μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)) := fun _ => 0 with hμm
  have : ∀ s, IsFiniteMeasure (μp s) := fun s => by
    by_cases h : s = ∅
    · simp only [hμp, h, ite_true]; infer_instance
    · simp only [hμp, h, ite_false]; infer_instance
  have : ∀ s, IsFiniteMeasure (μm s) := fun s => by simp only [hμm]; infer_instance
  have hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0 := fun s => by
    refine ⟨?_, by simp [hμm]⟩
    by_cases h : s = ∅
    · simp only [hμp, h, ite_true]
      rw [Measure.dirac_apply' a hK.isClosed.isOpen_compl.measurableSet]
      simp [ha]
    · simp [hμp, h]
  have hco : ∀ x, ckCauchyTransformCoords k μp μm x = 𝔈 n (ckPolyFundamentalSolution n k (x - a)) :=
    fun x => by
      unfold ckCauchyTransformCoords
      rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
      · simp [hμp, hμm, euclideanCliffordMonomial_empty]
      · intro s _ hs
        simp [hμp, hμm, hs]
      · simp
  have hfun : (fun x => (𝔈 n).symm (ckCauchyTransformCoords k μp μm x)) =
      fun x => ckPolyFundamentalSolution n k (x - a) := by
    funext x; rw [hco, LinearEquiv.symm_apply_apply]
  obtain ⟨hs, hD⟩ := ckCauchyTransform_monogenic_compl μp μm hn k hK hKs
  obtain ⟨hloc, hconv⟩ := ckConvLeft_ckFundDist_ckOfMeasures μp μm k hK hKs
  have hcoe : ckCauchyTransformCoords k μp μm =
      fun x => 𝔈 n (ckPolyFundamentalSolution n k (x - a)) := funext hco
  rw [hcoe] at hs hloc
  rw [hfun] at hD hconv
  refine ⟨hs.of_le (by exact_mod_cast le_top), hD, ?_⟩
  refine IsCKExtensionAtInfinity.isCKRegularAtInfinityADist ?_
    (isCKRegularAtInfinityDist_ckCauchyTransform k μp μm hK hKs).1.2
  rw [hconv]
  exact ⟨K, hK, by rw [compl_compl], fun φ _ => ckOfFun_apply hloc φ⟩

/-- **`E_k(a − ·)` is an indicatrix** [DB80, p. 178]: for `a` in the compact `K`, the function
`t ↦ E_k(a − t)` belongs to `M̃^{(k)}(∁K; A)`, `n ≥ 1`. -/
theorem ckPolyFundamentalSolution_sub_mem_ckRightRegularAtInfinitySet (hn : 1 ≤ n) (k : ℕ)
    (hK : IsCompact K) {a : EuclideanPoint (n + 1)} (ha : a ∈ K) :
    (fun t => ckPolyFundamentalSolution n k (a - t)) ∈ ckRightRegularAtInfinitySet k Kᶜ := by
  have h := mul_const_mem_ckRegularAtInfinitySet hK.isClosed.isOpen_compl (by rwa [compl_compl])
    (mem_ckRegularAtInfinitySet_sub_right hn k hK ha)
    (algebraMap ℝ (EuclideanCliffordAlgebra n) ((-1 : ℝ) ^ (k + 1)))
  change (fun y => rev (ckPolyFundamentalSolution n k (a - y))) ∈ ckRegularAtInfinitySet k Kᶜ
  convert h using 2 with t
  rw [reverse_ckPolyFundamentalSolution, ← Algebra.commutes, ← Algebra.smul_def,
    ← ckPolyFundamentalSolution_neg, neg_sub]

end Indicatrix

/-! ## `M̃^{(k)}(∁K; A)` as a left `A`-module -/

section Module

variable {k : ℕ} {K : Set (EuclideanPoint (n + 1))}

end Module

/-! ## Consequences of the linearity of `𝕋` -/

section Linear

variable {k : ℕ} {Ω K : Set (EuclideanPoint (n + 1))}
  {𝕋 : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordCoordinates n}

private theorem indicatrix_map_zero (h𝕋 : IsCKIndicatrixFunctional k Ω 𝕋) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : 𝕋 (fun _ => 0) = 0 := by
  obtain ⟨Q, -, -, C, hC⟩ := (h𝕋 K hK hKΩ).2.2
  have h := hC _ (zero_mem_ckRightRegularAtInfinitySet hK) 0 fun x _ => by simp
  rw [mul_zero] at h
  exact norm_le_zero_iff.1 h

private theorem indicatrix_map_sub (h𝕋 : IsCKIndicatrixFunctional k Ω 𝕋) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {u v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) (hv : v ∈ ckRightRegularAtInfinitySet k Kᶜ) :
    𝕋 u - 𝕋 v = 𝕋 (fun y => u y - v y) := by
  have h := (h𝕋 K hK hKΩ).1 _ (sub_mem_ckRightRegularAtInfinitySet hK hu hv) _ hv
  rw [show (fun y => (u y - v y) + v y) = u from funext fun y => sub_add_cancel _ _] at h
  rw [h, add_sub_cancel_right]

/-- `∑ᵢ cᵢ E_k(yᵢ − ·)` is an indicatrix off `K ∋ yᵢ`, and `𝕋` of it is `∑ᵢ cᵢ 𝕋(E_k(yᵢ − ·))`. -/
private theorem indicatrix_map_sum (hn : 1 ≤ n) (h𝕋 : IsCKIndicatrixFunctional k Ω 𝕋)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (N : ℕ) (y : ℕ → EuclideanPoint (n + 1))
    (c : ℕ → EuclideanCliffordAlgebra n) (hy : ∀ i < N, y i ∈ K) :
    (fun x => ∑ i ∈ Finset.range N, c i * ckPolyFundamentalSolution n k (y i - x)) ∈
        ckRightRegularAtInfinitySet k Kᶜ ∧
      𝕋 (fun x => ∑ i ∈ Finset.range N, c i * ckPolyFundamentalSolution n k (y i - x)) =
        ∑ i ∈ Finset.range N,
          cliffordCoordMulLeft (c i) (𝕋 fun t => ckPolyFundamentalSolution n k (y i - t)) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨zero_mem_ckRightRegularAtInfinitySet hK, indicatrix_map_zero h𝕋 hK hKΩ⟩
  | succ N ih =>
    obtain ⟨hm, hT⟩ := ih fun i hi => hy i (by omega)
    have hE := ckPolyFundamentalSolution_sub_mem_ckRightRegularAtInfinitySet hn k hK
      (hy N (by omega))
    simp only [Finset.sum_range_succ]
    refine ⟨add_mem_ckRightRegularAtInfinitySet hK hm (mul_left_mem_ckRightRegularAtInfinitySet hK hE (c N)), ?_⟩
    rw [(h𝕋 K hK hKΩ).1 _ hm _ (mul_left_mem_ckRightRegularAtInfinitySet hK hE (c N)), hT,
      (h𝕋 K hK hKΩ).2.1 _ hE]

end Linear

/-! ## Riemann sums -/

private theorem continuousWithinAt_coords_mul {α : Type*} [TopologicalSpace α]
    {a b : α → EuclideanCliffordAlgebra n} {s : Set α} {x : α}
    (ha : ContinuousWithinAt (fun z => 𝔈 n (a z)) s x)
    (hb : ContinuousWithinAt (fun z => 𝔈 n (b z)) s x) :
    ContinuousWithinAt (fun z => 𝔈 n (a z * b z)) s x := by
  have := ((cliffordMulCoord n).continuous.continuousAt.comp_continuousWithinAt ha).clm_apply hb
  simpa only [Function.comp_def, cliffordMulCoord_apply] using this

private theorem continuousAt_coords_ckPolyFundamentalSolution (k : ℕ)
    {z : EuclideanPoint (n + 1)} (hz : z ≠ 0) :
    ContinuousAt (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z :=
  (contDiffOn_ckPolyFundamentalSolution k).continuousOn.continuousAt
    ((isClosed_singleton (x := (0 : EuclideanPoint (n + 1)))).isOpen_compl.mem_nhds hz)

/-- **Riemann sums, uniformly in a parameter**: for `S`, `X` compact, `F` continuous on `S × X`
and `H` continuous on `S`, both vanishing off `S`, one family of points `yᵢ ∈ S` and weights `wᵢ`
gives `∫ H ≈ ∑ wᵢ H(yᵢ)` and `∫ F(·, x) ≈ ∑ wᵢ F(yᵢ, x)` within `ε`, uniformly for `x ∈ X`. -/
private theorem exists_riemannSum {S X : Set (EuclideanPoint (n + 1))} (hS : IsCompact S)
    (hX : IsCompact X) {F : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) →
      EuclideanCliffordCoordinates n}
    (hF : ContinuousOn (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => F p.1 p.2)
      (S ×ˢ X)) (hF0 : ∀ x ∈ X, ∀ z ∉ S, F z x = 0)
    {H : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n} (hH : ContinuousOn H S)
    (hH0 : ∀ z ∉ S, H z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (y : ℕ → EuclideanPoint (n + 1)) (w : ℕ → ℝ), (∀ i < N, y i ∈ S) ∧
      ‖(∫ z, H z) - ∑ i ∈ Finset.range N, w i • H (y i)‖ < ε ∧
      ∀ x ∈ X, ‖(∫ z, F z x) - ∑ i ∈ Finset.range N, w i • F (y i) x‖ < ε := by
  obtain ⟨σS, hσSdef⟩ : ∃ v, v = volume.real S := ⟨_, rfl⟩
  have hσS0 : 0 ≤ σS := hσSdef ▸ measureReal_nonneg
  obtain ⟨ε', hε'def⟩ : ∃ e, e = ε / (2 * (σS + 1)) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'def]; positivity
  obtain ⟨η₁, hη₁, hηF⟩ := Metric.uniformContinuousOn_iff.1
    ((hS.prod hX).uniformContinuousOn_of_continuous hF) ε' hε'
  obtain ⟨η₂, hη₂, hηH⟩ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous hH) ε' hε'
  obtain ⟨η, hηdef⟩ : ∃ η, η = min η₁ η₂ := ⟨_, rfl⟩
  have hη : 0 < η := hηdef ▸ lt_min hη₁ hη₂
  -- a finite cover of `S` by balls of radius `η`, made disjoint
  obtain ⟨t, htS, htcov⟩ :=
    hS.elim_nhds_subcover (fun y => ball y η) (fun y _ => ball_mem_nhds y hη)
  obtain ⟨l, hldef⟩ : ∃ l : List (EuclideanPoint (n + 1)), l = t.toList := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : ℕ → EuclideanPoint (n + 1), y = fun k => l.getD k 0 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → Set (EuclideanPoint (n + 1)),
      B = fun k => if k < l.length then S ∩ ball (y k) η else ∅ := ⟨_, rfl⟩
  have hyS : ∀ k < l.length, y k ∈ S := fun k hk => by
    rw [hydef]
    simp only [List.getD_eq_getElem _ _ hk]
    exact htS _ (by rw [← Finset.mem_toList, ← hldef]; exact List.getElem_mem hk)
  have hBm : ∀ k, MeasurableSet (B k) := fun k => by
    rw [hBdef]; simp only
    split_ifs
    · exact hS.isClosed.measurableSet.inter measurableSet_ball
    · exact MeasurableSet.empty
  have hBU : ⋃ k, B k = S := by
    apply Subset.antisymm
    · refine iUnion_subset fun k => ?_
      rw [hBdef]; simp only
      split_ifs
      · exact inter_subset_left
      · exact empty_subset _
    · intro z hz
      obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.1 (htcov hz)
      have hwl : w ∈ l := by rw [hldef]; exact Finset.mem_toList.2 hwt
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwl
      refine mem_iUnion.2 ⟨k, ?_⟩
      rw [hBdef]; simp only [hk, ↓reduceIte]
      refine ⟨hz, ?_⟩
      rw [hydef]; simp only [List.getD_eq_getElem _ _ hk]
      exact hzw
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → Set (EuclideanPoint (n + 1)), A = disjointed B := ⟨_, rfl⟩
  have hAm : ∀ k, MeasurableSet (A k) := fun k => hAdef ▸ MeasurableSet.disjointed hBm k
  have hAd : Pairwise (Function.onFun Disjoint A) := hAdef ▸ disjoint_disjointed B
  have hAU : ⋃ k, A k = S := by rw [hAdef, iUnion_disjointed, hBU]
  have hAB : ∀ k, A k ⊆ B k := fun k => hAdef ▸ disjointed_subset B k
  have hAN : ∀ k, l.length ≤ k → A k = ∅ := fun k hk => by
    refine subset_empty_iff.1 ((hAB k).trans ?_)
    rw [hBdef]; simp only [not_lt.2 hk, ↓reduceIte, subset_refl]
  have hAS : ∀ k, A k ⊆ S := fun k => (hAB k).trans (by
    rw [hBdef]; simp only; split_ifs
    · exact inter_subset_left
    · exact empty_subset _)
  have hAfin : ∀ k, volume (A k) ≠ ⊤ := fun k =>
    ((measure_mono (hAS k)).trans_lt hS.measure_lt_top).ne
  have hsum : ∑ k ∈ Finset.range l.length, volume.real (A k) ≤ σS := by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij => hAd hij) (fun k _ => hAm k)
      (fun k _ => hAfin k), hσSdef]
    exact measureReal_mono (iUnion₂_subset fun k _ => hAS k) hS.measure_lt_top.ne
  -- the estimate for any `G` varying by at most `ε'` on each piece
  have key : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n, IntegrableOn G S →
      (∀ z ∉ S, G z = 0) →
      (∀ k < l.length, ∀ z ∈ S, dist z (y k) < η → ‖G z - G (y k)‖ ≤ ε') →
      ‖(∫ z, G z) - ∑ k ∈ Finset.range l.length, volume.real (A k) • G (y k)‖ < ε := by
    intro G hGi hG0 hGη
    have hG : (∫ z, G z) = ∑ k ∈ Finset.range l.length, ∫ z in A k, G z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun z hz => hG0 z hz,
        ← hAU, integral_iUnion hAm hAd (hAU ▸ hGi)]
      rw [tsum_eq_sum (s := Finset.range l.length) fun k hk => by
        rw [hAN k (not_lt.1 (Finset.mem_range.not.1 hk)), Measure.restrict_empty,
          integral_zero_measure]]
    rw [hG, ← Finset.sum_sub_distrib]
    have hpiece : ∀ k ∈ Finset.range l.length,
        ‖(∫ z in A k, G z) - volume.real (A k) • G (y k)‖ ≤ ε' * volume.real (A k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← setIntegral_const, ← integral_sub (hGi.mono_set (hAS k))
        (integrableOn_const (hAfin k))]
      refine norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 (hAfin k)) fun z hz => ?_
      have hzB := hAB k hz
      rw [hBdef] at hzB
      simp only [hk, ↓reduceIte] at hzB
      exact hGη k hk z hzB.1 (mem_ball.1 hzB.2)
    calc ‖∑ k ∈ Finset.range l.length, ((∫ z in A k, G z) - volume.real (A k) • G (y k))‖
        ≤ ∑ k ∈ Finset.range l.length, ε' * volume.real (A k) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpiece)
      _ = ε' * ∑ k ∈ Finset.range l.length, volume.real (A k) := by rw [Finset.mul_sum]
      _ ≤ ε' * σS := mul_le_mul_of_nonneg_left hsum hε'.le
      _ < ε := by
          rw [hε'def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  refine ⟨l.length, y, fun k => volume.real (A k), hyS,
    key H (hH.integrableOn_compact hS) hH0 fun k hk z hz hzy => ?_, fun x hx => ?_⟩
  · rw [← dist_eq_norm]
    exact (hηH z hz (y k) (hyS k hk) (lt_of_lt_of_le hzy (hηdef ▸ min_le_right _ _))).le
  · have hFx : ContinuousOn (fun z => F z x) S :=
      hF.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, hx⟩
    refine key (fun z => F z x) (hFx.integrableOn_compact hS) (fun z hz => hF0 x hx z hz)
      fun k hk z hz hzy => ?_
    rw [← dist_eq_norm]
    refine (hηF (z, x) ⟨hz, hx⟩ (y k, x) ⟨hyS k hk, hx⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact lt_of_lt_of_le hzy (hηdef ▸ min_le_left _ _)

/-! ## The function `f(a) = 𝕋(E_k(a − ·))` -/

section Function

variable {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
  {𝕋 : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordCoordinates n}

/-- `a ↦ 𝕋(E_k(a − ·))` is continuous in `Ω`: by the bound of `𝕋` off a closed ball around `b`, and
the uniform continuity of `E_k(a − t)` for `a` near `b` and `t` in a compact set off the ball. -/
private theorem continuousOn_indicatrix (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    (h𝕋 : IsCKIndicatrixFunctional k Ω 𝕋) :
    ContinuousOn (fun a => 𝕋 fun t => ckPolyFundamentalSolution n k (a - t)) Ω := by
  intro b hb
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ b hb
  have hK : IsCompact (closedBall b (r / 2)) := isCompact_closedBall _ _
  have hKΩ : closedBall b (r / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
  have hbK : b ∈ closedBall b (r / 2) := mem_closedBall_self (half_pos hr).le
  obtain ⟨Q, hQ, hQK, C, hC⟩ := (h𝕋 _ hK hKΩ).2.2
  have hΦ : ContinuousOn (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      𝔈 n (ckPolyFundamentalSolution n k (p.1 - p.2))) (closedBall b (r / 2) ×ˢ Q) :=
    fun p hp => ((continuousAt_coords_ckPolyFundamentalSolution k (sub_ne_zero.2
      fun (h : p.1 = p.2) => hQK hp.2 (h ▸ hp.1))).comp
        (f := fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => q.1 - q.2)
        (continuous_fst.sub continuous_snd).continuousAt).continuousWithinAt
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hε' : 0 < ε / (|C| + 1) := by positivity
  obtain ⟨η, hη, hηΦ⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod hQ).uniformContinuousOn_of_continuous hΦ) _ hε'
  refine ⟨min η (r / 2), lt_min hη (half_pos hr), fun {a} _ ha => ?_⟩
  have haK : a ∈ closedBall b (r / 2) :=
    mem_closedBall.2 (lt_of_lt_of_le ha (min_le_right _ _)).le
  have hEa := ckPolyFundamentalSolution_sub_mem_ckRightRegularAtInfinitySet hn k hK haK
  have hEb := ckPolyFundamentalSolution_sub_mem_ckRightRegularAtInfinitySet hn k hK hbK
  rw [dist_eq_norm, indicatrix_map_sub h𝕋 hK hKΩ hEa hEb]
  have h := hC _ (sub_mem_ckRightRegularAtInfinitySet hK hEa hEb) (ε / (|C| + 1)) fun t ht => by
    rw [map_sub, ← dist_eq_norm]
    refine (hηΦ (a, t) ⟨haK, ht⟩ (b, t) ⟨hbK, ht⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact lt_of_lt_of_le ha (min_le_left _ _)
  refine h.trans_lt ?_
  calc C * (ε / (|C| + 1)) ≤ |C| * (ε / (|C| + 1)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hε'.le
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg C]

/-- **`∫ g f = 𝕋 v`** for `f(t) = 𝕋(E_k(t − ·))`, whenever `v` is an indicatrix off `K` given on
the compact `Q` of the bound of `𝕋` by `v(x) = ∫ g(t) E_k(t − x) dt`, `g` continuous and
vanishing off `K`: the Riemann sums `∑ wᵢ g(yᵢ) E_k(yᵢ − x)` approximate `v` on `Q`, and their
values under `𝕋` are the Riemann sums `∑ wᵢ g(yᵢ) f(yᵢ)` of `∫ g f`, by linearity. -/
private theorem integral_mul_eq_of_indicatrix (hn : 1 ≤ n) (h𝕋 : IsCKIndicatrixFunctional k Ω 𝕋)
    (hFc : ContinuousOn (fun a => 𝕋 fun t => ckPolyFundamentalSolution n k (a - t)) Ω)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {Q : Set (EuclideanPoint (n + 1))} (hQ : IsCompact Q) (hQK : Q ⊆ Kᶜ) {C : ℝ}
    (hC : ∀ u ∈ ckRightRegularAtInfinitySet k Kᶜ, ∀ M : ℝ,
      (∀ x ∈ Q, ‖𝔈 n (u x)‖ ≤ M) → ‖𝕋 u‖ ≤ C * M)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hg : Continuous fun z => 𝔈 n (g z))
    (hg0 : ∀ z ∉ K, g z = 0) {v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hv : v ∈ ckRightRegularAtInfinitySet k Kᶜ)
    (hvQ : ∀ x ∈ Q, 𝔈 n (v x) = ∫ t, 𝔈 n (g t * ckPolyFundamentalSolution n k (t - x))) :
    ∫ t, 𝔈 n (g t * (𝔈 n).symm (𝕋 fun s => ckPolyFundamentalSolution n k (t - s))) = 𝕋 v := by
  obtain ⟨F, hFdef⟩ : ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n,
      F = fun a => 𝕋 fun t => ckPolyFundamentalSolution n k (a - t) := ⟨_, rfl⟩
  have hFa : ∀ a, (𝕋 fun t => ckPolyFundamentalSolution n k (a - t)) = F a := fun a => by
    rw [hFdef]
  rw [← hFdef] at hFc
  simp only [hFa]
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hC1 : |C| + 1 ≠ 0 := by positivity
  obtain ⟨ε₀, hε₀def⟩ : ∃ e, e = ε / (|C| + 1) := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := by rw [hε₀def]; positivity
  have hFK : ∀ z ∈ K, ∀ x ∈ Q, z - x ≠ 0 := fun z hz x hx h =>
    hQK hx (sub_eq_zero.1 h ▸ hz)
  obtain ⟨N, y, w, hyK, hH, hFapp⟩ := exists_riemannSum (S := K) (X := Q) hK hQ
    (F := fun z x => 𝔈 n (g z * ckPolyFundamentalSolution n k (z - x)))
    (fun p hp => continuousWithinAt_coords_mul (hg.comp continuous_fst).continuousWithinAt
      ((continuousAt_coords_ckPolyFundamentalSolution k (hFK _ hp.1 _ hp.2)).comp
        (f := fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => q.1 - q.2)
        (continuous_fst.sub continuous_snd).continuousAt).continuousWithinAt)
    (fun x _ z hz => by simp [hg0 z hz])
    (H := fun z => 𝔈 n (g z * (𝔈 n).symm (F z)))
    (fun z hz => continuousWithinAt_coords_mul hg.continuousWithinAt
      (by simpa using (hFc z (hKΩ hz)).mono hKΩ))
    (fun z hz => by simp [hg0 z hz]) hε₀
  obtain ⟨hs, hTs⟩ := indicatrix_map_sum hn h𝕋 hK hKΩ N y (fun i => w i • g (y i)) hyK
  simp only [hFa] at hTs
  have h1 : ∑ i ∈ Finset.range N, w i • 𝔈 n (g (y i) * (𝔈 n).symm (F (y i))) =
      𝕋 (fun x => ∑ i ∈ Finset.range N,
        (w i • g (y i)) * ckPolyFundamentalSolution n k (y i - x)) := by
    rw [hTs]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← (𝔈 n).apply_symm_apply (F (y i))]
    rw [cliffordCoordMulLeft_apply, smul_mul_assoc, map_smul]
  have h2 : ∀ x, ∑ i ∈ Finset.range N, w i • 𝔈 n (g (y i) *
      ckPolyFundamentalSolution n k (y i - x)) = 𝔈 n (∑ i ∈ Finset.range N,
        (w i • g (y i)) * ckPolyFundamentalSolution n k (y i - x)) := fun x => by
    simp only [map_sum, smul_mul_assoc, map_smul]
  have h3 := hC _ (sub_mem_ckRightRegularAtInfinitySet hK hv hs) ε₀ fun x hx => by
    rw [map_sub, hvQ x hx, ← h2]
    exact (hFapp x hx).le
  rw [← indicatrix_map_sub h𝕋 hK hKΩ hv hs] at h3
  calc dist (∫ t, 𝔈 n (g t * (𝔈 n).symm (F t))) (𝕋 v)
      ≤ dist (∫ t, 𝔈 n (g t * (𝔈 n).symm (F t)))
          (𝕋 (fun x => ∑ i ∈ Finset.range N,
            (w i • g (y i)) * ckPolyFundamentalSolution n k (y i - x))) +
        dist (𝕋 (fun x => ∑ i ∈ Finset.range N,
            (w i • g (y i)) * ckPolyFundamentalSolution n k (y i - x))) (𝕋 v) :=
        dist_triangle _ _ _
    _ ≤ ε₀ + |C| * ε₀ := by
        refine add_le_add ?_ ?_
        · rw [dist_eq_norm, ← h1]; exact hH.le
        · rw [dist_comm, dist_eq_norm]
          exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hε₀.le)
    _ = ε := by rw [hε₀def]; field_simp; ring

/-- **`f(a) = 𝕋(E_k(a − ·))` is a weak solution of `D^{k+1}f = 0` in `Ω`**: for a test function
`ψ` supported in `Ω`, `∫ (ψ D^{k+1}) f = 𝕋(v)` with `v = ∫ (ψ D^{k+1})(t) E_k(t − ·) dt`, which
is `± ψ`, hence `0` off `supp ψ`. -/
private theorem isCKWeakSolution_indicatrix (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    (h𝕋 : IsCKIndicatrixFunctional k Ω 𝕋) :
    IsCKWeakSolution k Ω (fun a => (𝔈 n).symm (𝕋 fun t => ckPolyFundamentalSolution n k (a - t)))
      (fun _ => 0) := by
  intro ψ hψ hψc hψΩ
  have hK : IsCompact (tsupport ψ) := hψc.isCompact
  obtain ⟨Q, hQ, hQK, C, hC⟩ := (h𝕋 _ hK hψΩ).2.2
  have hg : Continuous fun z => 𝔈 n ((ckPointRightDirac^[k + 1] ψ) z) :=
    (contDiffOn_univ.1 (contDiffOn_ckPointRightDirac_iterate (m := 0) (k + 1) isOpen_univ
      (by simpa using hψ.contDiffOn))).continuous
  have hvQ : ∀ x ∈ Q, 𝔈 n ((fun _ => (0 : EuclideanCliffordAlgebra n)) x) =
      ∫ t, 𝔈 n ((ckPointRightDirac^[k + 1] ψ) t * ckPolyFundamentalSolution n k (t - x)) := by
    intro x hx
    have hrep := ckCoords_eq_integral_right_of_hasCompactSupport k hψ hψc x
    rw [image_eq_zero_of_notMem_tsupport (hQK hx), map_zero] at hrep
    have he : ∀ t, 𝔈 n ((ckPointRightDirac^[k + 1] ψ) t * ckPolyFundamentalSolution n k (t - x)) =
        (-1 : ℝ) ^ (k + 1) •
          𝔈 n ((ckPointRightDirac^[k + 1] ψ) t * ckPolyFundamentalSolution n k (x - t)) :=
      fun t => by rw [← neg_sub x t, ckPolyFundamentalSolution_neg, mul_smul_comm, map_smul]
    simp only [he, integral_smul, ← hrep, smul_zero, map_zero]
  have h := integral_mul_eq_of_indicatrix hn h𝕋 (continuousOn_indicatrix hn hΩ h𝕋) hK hψΩ hQ hQK
    hC hg (fun z hz => ckPointRightDirac_iterate_eq_zero_of_notMem_tsupport (k + 1) hz)
    (zero_mem_ckRightRegularAtInfinitySet hK) hvQ
  refine h.trans ?_
  rw [show (0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) = fun _ => 0 from rfl,
    indicatrix_map_zero h𝕋 hK hψΩ]
  simp

/-- **`f(a) = 𝕋(E_k(a − ·))` is `(k+1)`-monogenic in `Ω`** [DB80, Theorem 5.1, p. 178], `n ≥ 1`:
of class `C^∞` with `D^{k+1}f = 0` there. The source differentiates under `𝕋`; here `f` is
continuous and a weak solution of `D^{k+1}f = 0` (`∫ (ψD^{k+1}) f = 𝕋(± ψ) = 0`, by the
approximation of `∫ (ψD^{k+1})(t) E_k(t − ·) dt` by Riemann sums off `supp ψ`), hence smooth
by Weyl's lemma for `D^{k+1}` ([BP82, Theorem 3.8 (iii)]). -/
theorem contDiffOn_ckPointDirac_iterate_eqOn_zero_of_isCKIndicatrixFunctional (hn : 1 ≤ n)
    (hΩ : IsOpen Ω) (h𝕋 : IsCKIndicatrixFunctional k Ω 𝕋) :
    ContDiffOn ℝ ∞ (fun a => 𝕋 fun t => ckPolyFundamentalSolution n k (a - t)) Ω ∧
      EqOn (ckPointDirac^[k + 1]
        fun a => (𝔈 n).symm (𝕋 fun t => ckPolyFundamentalSolution n k (a - t))) 0 Ω := by
  have hw := isCKWeakSolution_indicatrix hn hΩ h𝕋
  have hFc := continuousOn_indicatrix hn hΩ h𝕋
  have hloc : LocallyIntegrableOn (fun x => 𝔈 n ((𝔈 n).symm
      (𝕋 fun t => ckPolyFundamentalSolution n k (x - t)))) Ω := by
    simpa using hFc.locallyIntegrableOn hΩ.measurableSet
  obtain ⟨v, hv, hae⟩ := exists_contDiffOn_ae_eq_of_isCKWeakSolution_of_contDiffOn_infty hn k hΩ
    hloc (by simp only [map_zero]; exact contDiffOn_const) hw
  have heq : EqOn (fun x => 𝕋 fun t => ckPolyFundamentalSolution n k (x - t))
      (fun x => 𝔈 n (v x)) Ω :=
    Measure.eqOn_open_of_ae_eq (hae.mono fun x hx => by simp only at hx ⊢; rw [← hx]; simp) hΩ
      hFc hv.continuousOn
  have hsm := hv.congr fun x hx => heq hx
  refine ⟨hsm, ?_⟩
  have hsm' : ContDiffOn ℝ (k + 1 : ℕ) (fun x => 𝔈 n ((𝔈 n).symm
      (𝕋 fun t => ckPolyFundamentalSolution n k (x - t)))) Ω := by
    simpa using hsm.of_le (by exact_mod_cast le_top)
  exact eqOn_ckPointDirac_iterate_of_isCKWeakSolution (f := fun _ => 0) k hΩ hsm'
    continuousOn_const hw

end Function

/-! ## `𝕋 = T_f` -/

section Surjective

variable {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
  {𝕋 : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordCoordinates n}

/-- **Every analytic functional on the indicatrices is a `T_f`** [DB80, Theorem 5.1,
pp. 178–179], `n ≥ 1`: for `Ω` open and `𝕋` an analytic functional on the indicatrices of `Ω`
(`IsCKIndicatrixFunctional`), the function `f(a) = 𝕋(E_k(a − ·))` is in `M_k(Ω; A)` (indeed of
class `C^∞` in `Ω`) and `𝕋 u = T_u f = ∫ u Dᵏ(f φ)` for every compact `K ⊆ Ω`, every
`u ∈ M̃^{(k)}(∁K; A)` and every `φ ∈ Φ(K)`. -/
theorem exists_mem_ckPolymonogenicSet_eq_ckFantappiePairing (hn : 1 ≤ n) (k : ℕ)
    (hΩ : IsOpen Ω) (h𝕋 : IsCKIndicatrixFunctional k Ω 𝕋) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n, f ∈ ckPolymonogenicSet k Ω ∧
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) Ω ∧
      (∀ a, 𝔈 n (f a) = 𝕋 fun t => ckPolyFundamentalSolution n k (a - t)) ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∀ u ∈ ckRightRegularAtInfinitySet k Kᶜ,
        ∀ φ ∈ fantappieCutoffs K Ω, 𝕋 u = ckFantappiePairing k u φ f := by
  obtain ⟨hsm, hD⟩ := contDiffOn_ckPointDirac_iterate_eqOn_zero_of_isCKIndicatrixFunctional hn hΩ h𝕋
  obtain ⟨f, hfdef⟩ : ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      f = fun a => (𝔈 n).symm (𝕋 fun t => ckPolyFundamentalSolution n k (a - t)) := ⟨_, rfl⟩
  have hfc : ∀ a, 𝔈 n (f a) = 𝕋 fun t => ckPolyFundamentalSolution n k (a - t) := fun a => by
    rw [hfdef, LinearEquiv.apply_symm_apply]
  have hsm' : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) Ω := by simpa only [hfc] using hsm
  rw [← hfdef] at hD
  have hf : f ∈ ckPolymonogenicSet k Ω := ⟨hsm'.of_le (by exact_mod_cast le_top), hD⟩
  refine ⟨f, hf, hsm', hfc, fun K hK hKΩ u hu φ hφ => ?_⟩
  obtain ⟨-, -, -, V, hV, hKV, hφV⟩ := id hφ
  obtain ⟨hu1, hu2, -⟩ := mem_ckRightRegularAtInfinitySet_iff.1 hu
  -- a compact neighbourhood `K'` of `K` inside `Ω ∩ V`, the bound of `𝕋` off `K'`
  obtain ⟨δ₀, hδ₀, hδ₀Ω⟩ := hK.exists_cthickening_subset_open (hΩ.inter hV) (subset_inter hKΩ hKV)
  have hK' : IsCompact (cthickening δ₀ K) := hK.cthickening
  have hK'Ω : cthickening δ₀ K ⊆ Ω := hδ₀Ω.trans inter_subset_left
  obtain ⟨Q, hQ, hQK', C, hC⟩ := (h𝕋 _ hK' hK'Ω).2.2
  -- a cutoff `χ`, `1` near `K`, supported inside `K'`
  obtain ⟨χ, hχ, hχc, hχU, W, hW, hKW, hχW⟩ :=
    exists_fantappie_cutoff hK isOpen_thickening (self_subset_thickening hδ₀ K)
  have hχK' : tsupport χ ⊆ cthickening δ₀ K := hχU.trans (thickening_subset_cthickening δ₀ K)
  have hχV : tsupport χ ⊆ V := hχK'.trans (hδ₀Ω.trans inter_subset_right)
  rw [ckFantappiePairing_eq_integral_cutoff hK hΩ hu1 hu2 hf hφ hV hφV hχ hχV hW hKW hχW]
  obtain ⟨w, hwdef⟩ : ∃ w : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      w = ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y := ⟨_, rfl⟩
  rw [← hwdef]
  have hwc : Continuous fun t => 𝔈 n (w t) := by
    rw [hwdef]
    exact (contDiffOn_univ.1 (contDiffOn_ckPointRightDirac_iterate (m := 0) (k + 1) isOpen_univ
      ((contDiff_one_sub_smul hK hu1 hχ hW hKW hχW).contDiffOn.of_le (by simp)))).continuous
  have hgc : Continuous fun t => 𝔈 n ((-1 : ℝ) ^ (k + 1) • w t) := by
    simp only [map_smul]
    exact hwc.const_smul ((-1 : ℝ) ^ (k + 1))
  have hg0 : ∀ z ∉ cthickening δ₀ K, (-1 : ℝ) ^ (k + 1) • w z = 0 := fun z hz => by
    rw [hwdef, ckPointRightDirac_iterate_one_sub_smul_eq_zero hu2 hKW hχW fun h => hz (hχK' h),
      smul_zero]
  -- the representation of `u` on `Q`, where `χ = 0`
  have hvQ : ∀ x ∈ Q, 𝔈 n (u x) =
      ∫ t, 𝔈 n (((-1 : ℝ) ^ (k + 1) • w t) * ckPolyFundamentalSolution n k (t - x)) := by
    intro x hx
    have hχx : x ∈ (tsupport χ)ᶜ := fun h => hQK' hx (hχK' h)
    have hrev : (fun y => rev (u y)) ∈ ckRegularAtInfinitySet k Kᶜ := hu
    have hrep := ckCoords_eq_integral_of_mem_ckRegularAtInfinitySet_compl hK hrev
      (ψ := fun y => 1 - χ y) (contDiff_const.sub hχ) hW hKW (fun y hy => by simp [hχW y hy])
      hχc.isCompact (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) hχx
    have h := congrArg (reverseCoordEquiv n) hrep
    rw [← coords_reverse, CliffordAlgebra.reverse_reverse,
      ← (reverseCoordEquiv n).integral_comp_comm] at h
    rw [h]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    have hDw : rev ((ckPointDirac^[k + 1] fun y => (1 - χ y) • rev (u y)) t) = w t := by
      rw [hwdef, ckPointRightDirac_iterate_eq_reverse]
      simp only [map_smul]
    rw [← coords_reverse, CliffordAlgebra.reverse.map_mul, reverse_ckPolyFundamentalSolution, hDw,
      ← neg_sub t x, ckPolyFundamentalSolution_neg, mul_smul_comm, smul_mul_assoc]
  have hcore := integral_mul_eq_of_indicatrix hn h𝕋 (continuousOn_indicatrix hn hΩ h𝕋) hK' hK'Ω
    hQ hQK' hC hgc hg0 (ckRightRegularAtInfinitySet_mono (self_subset_cthickening K) hu)
    hvQ
  rw [← hcore, ← integral_smul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [hfdef, smul_mul_assoc, map_smul]

/-- **The `f` with `𝕋 = T_f` is unique in `Ω`** [DB80, Theorem 5.1, p. 178], `n ≥ 1`: two
`f₁, f₂ ∈ M_k(Ω; A)` with `T_u f₁ = T_u f₂ = 𝕋 u` for all indicatrices agree in `Ω`, already
through the indicatrices `E_k(a − ·)` of the point evaluations (`coords_eq_ckFantappiePairing`). -/
theorem eqOn_of_forall_eq_ckFantappiePairing (hn : 1 ≤ n) (k : ℕ) (hΩ : IsOpen Ω)
    {f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf₁ : f₁ ∈ ckPolymonogenicSet k Ω) (hf₂ : f₂ ∈ ckPolymonogenicSet k Ω)
    (h₁ : ∀ K, IsCompact K → K ⊆ Ω → ∀ u ∈ ckRightRegularAtInfinitySet k Kᶜ,
      ∀ φ ∈ fantappieCutoffs K Ω, 𝕋 u = ckFantappiePairing k u φ f₁)
    (h₂ : ∀ K, IsCompact K → K ⊆ Ω → ∀ u ∈ ckRightRegularAtInfinitySet k Kᶜ,
      ∀ φ ∈ fantappieCutoffs K Ω, 𝕋 u = ckFantappiePairing k u φ f₂) :
    EqOn f₁ f₂ Ω := by
  intro a ha
  have haΩ : ({a} : Set (EuclideanPoint (n + 1))) ⊆ Ω := singleton_subset_iff.2 ha
  obtain ⟨χ, hχ, hχc, hχΩ, W, hW, hKW, hχW⟩ := exists_fantappie_cutoff isCompact_singleton hΩ haΩ
  have hφ : χ ∈ fantappieCutoffs {a} Ω := ⟨hχ, hχc, hχΩ, W, hW, hKW, hχW⟩
  have hχa : χ a = 1 := hχW a (hKW (mem_singleton a))
  have hE := ckPolyFundamentalSolution_sub_mem_ckRightRegularAtInfinitySet hn k
    isCompact_singleton (mem_singleton a)
  apply (𝔈 n).injective
  rw [coords_eq_ckFantappiePairing k hΩ hf₁.1 hχ hχc hχΩ hχa,
    coords_eq_ckFantappiePairing k hΩ hf₂.1 hχ hχc hχΩ hχa,
    ← h₁ _ isCompact_singleton haΩ _ hE _ hφ, ← h₂ _ isCompact_singleton haΩ _ hE _ hφ]

end Surjective

end CliffordAnalysis
