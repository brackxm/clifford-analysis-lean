/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentOrderUnique
public import CliffordAnalysis.GeneralizedTaylor.DomainUniform

/-!
# The generalized Laurent series in the `(x₀, x)` model converges locally uniformly

[DSS92, II.5.3.2, Theorem 5.3.4, p. 273; II.5.2, Theorem 5.2.2 (i), p. 269; II, Theorem 1.3.4,
p. 165]. The source's series `f = ∑_k f_k` converges uniformly on the compact subsets of
`ℝ^{n+1} ∖ K`, and the decomposition into functions of order `k` is unique. For `F`
CK-monogenic off `L × {0}`, `L ⊂ ℝ` closed, with the terms `(F¹_k, F²_k)` carried back from
the model with the axis last (`ckGeneralizedLaurentTerm`):

* `tendstoLocallyUniformlyOn_ckGeneralizedLaurentTerm` — **`F = ∑_k F¹_k` locally uniformly on
  `(ℝ × ℝⁿ) ∖ (L × {0})`**, in coordinates: the locally uniform convergence with the axis last
  (`tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionDomain_of_mem`) carried through the
  homeomorphism `(x₀, x) ↦ (x, x₀)` and the first component map;
  `continuousOn_ckGeneralizedLaurentTerm_fst`.
* `eq_of_tendsto_sum_range_of_mem_sphericalMonogenicPairL2` — two series of elements of the
  mutually orthogonal `M(k)` of `L²(S^{n−1}; Cl_{0,n})` with the same limit of partial sums have
  the same terms.
* `eq_of_eq_offAxis_of_continuousWithinAt` — two functions continuous on `(ℝ × ℝⁿ) ∖ (L × {0})`
  which agree off the axis agree on it.
* `tendsto_sum_ckSphereSliceL2_of_tendstoLocallyUniformlyOn` — locally uniform convergence of
  continuous functions gives convergence of the slices in `L²` of every sphere `{t} × S_ρ`.
* `ckGeneralizedLaurentTerm_unique_of_continuousOn` — **uniqueness including the axis**: `G_k` of
  order `k`, continuous off `L × {0}`, with `F = ∑_k G_k` in `L²` of every sphere, equal `F¹_k` on
  all of `(ℝ × ℝⁿ) ∖ (L × {0})`.
* `ckGeneralizedLaurentTerm_unique_of_tendstoLocallyUniformlyOn` — **uniqueness among locally
  uniformly convergent decompositions**: `G_k` of order `k`, continuous off `L × {0}`, with
  `F = ∑_k G_k` locally uniformly there, equal `F¹_k` there.
* `ckGeneralizedLaurentSeries_locallyUniform` — **Theorem 5.3.4 in the `(x₀, x)` model with the
  source's convergence**: the `F¹_k` are CK-monogenic off `L × {0}` and of order `k`, sum to `F`
  locally uniformly there, and are the only such family; the second components `F²_k` vanish.

## Deviations from the source

The source's `ℝ^{n+1} ∖ K` has `K` compact on the axis and its uniqueness is the directness of
the topological sum `⊕ₖ L_{l,k}` defined by duality; here `L` is any closed subset of the axis,
order `k` is the sphere-wise `IsGeneralizedLaurentOrder`, and uniqueness is among families of order
`k` continuous off `L × {0}` whose partial sums converge (locally uniformly, or in `L²` of every
sphere about the axis).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Two lemmas -/

/-- **Orthogonality for partial sums**: if `g_k, g'_k ∈ M(k)` for every `k` and the partial sums
`∑_{k<N} g_k`, `∑_{k<N} g'_k` tend to the same limit, then `g_k = g'_k`. -/
theorem eq_of_tendsto_sum_range_of_mem_sphericalMonogenicPairL2 {g g' : ℕ → CliffordSphereL2 n}
    (hg : ∀ k, g k ∈ sphericalMonogenicPairL2 n k) (hg' : ∀ k, g' k ∈ sphericalMonogenicPairL2 n k)
    {s : CliffordSphereL2 n} (h : Tendsto (fun N => ∑ k ∈ Finset.range N, g k) atTop (𝓝 s))
    (h' : Tendsto (fun N => ∑ k ∈ Finset.range N, g' k) atTop (𝓝 s)) (k : ℕ) : g k = g' k := by
  set d := fun j => g j - g' j with hd
  have hdm : ∀ j, d j ∈ sphericalMonogenicPairL2 n j := fun j => sub_mem (hg j) (hg' j)
  have h0 : Tendsto (fun N => ∑ j ∈ Finset.range N, d j) atTop (𝓝 0) := by
    have := h.sub h'
    rw [sub_self] at this
    refine this.congr fun N => ?_
    simp only [hd, Finset.sum_sub_distrib]
  have h1 := ((innerSL ℝ (d k)).continuous.tendsto 0).comp h0
  rw [map_zero] at h1
  have h2 : ∀ᶠ N in atTop, (innerSL ℝ (d k)) (∑ j ∈ Finset.range N, d j) = inner ℝ (d k) (d k) := by
    filter_upwards [eventually_gt_atTop k] with N hN
    rw [innerSL_apply_apply, inner_sum, Finset.sum_eq_single k]
    · intro j _ hj
      exact (sphericalMonogenicPairL2_isOrtho (Ne.symm hj)).inner_eq (hdm k) (hdm j)
    · intro hk; exact absurd (Finset.mem_range.2 hN) hk
  have h3 := tendsto_nhds_unique (h1.congr' (h2.mono fun N hN => by
    rw [Function.comp_apply]; exact hN)) tendsto_const_nhds
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h3.symm)

/-- **Agreement off the axis extends to the axis** by continuity: two functions continuous on
`(ℝ × ℝⁿ) ∖ (L × {0})`, in coordinates, which agree off the axis agree there, `n > 0`. -/
theorem eq_of_eq_offAxis_of_continuousWithinAt (hn : 0 < n) {L : Set ℝ}
    {g₁ g₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (h₁ : ContinuousWithinAt (ckCoordinates g₁) (ckAxisComplement n L) p)
    (h₂ : ContinuousWithinAt (ckCoordinates g₂) (ckAxisComplement n L) p)
    (h : ∀ q : ℝ × EuclideanPoint n, q.2 ≠ 0 → g₁ q = g₂ q) : g₁ p = g₂ p := by
  by_cases hp : p.2 = 0
  · set v : EuclideanPoint n := fun _ => 1
    have hv : v ≠ 0 := fun h => by
      have := congrFun h ⟨0, hn⟩; simp [v] at this
    have hne : ∀ m : ℕ, (1 / ((m : ℝ) + 1)) • v ≠ 0 := fun m => smul_ne_zero (by positivity) hv
    have hseq : Tendsto (fun m : ℕ => (p.1, (1 / ((m : ℝ) + 1)) • v)) atTop (𝓝 p) := by
      rw [show p = (p.1, (0 : ℝ) • v) by rw [zero_smul, ← hp]]
      exact tendsto_const_nhds.prodMk_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const v)
    have hseq' : Tendsto (fun m : ℕ => (p.1, (1 / ((m : ℝ) + 1)) • v)) atTop
        (𝓝[ckAxisComplement n L] p) :=
      tendsto_nhdsWithin_iff.2 ⟨hseq, Eventually.of_forall fun m => Or.inl (hne m)⟩
    have hl₁ := h₁.tendsto.comp hseq'
    have hl₂ := h₂.tendsto.comp hseq'
    have heq : (ckCoordinates g₁ ∘ fun m : ℕ => (p.1, (1 / ((m : ℝ) + 1)) • v)) =
        ckCoordinates g₂ ∘ fun m : ℕ => (p.1, (1 / ((m : ℝ) + 1)) • v) := by
      funext m
      simp only [Function.comp_apply, ckCoordinates]
      rw [h _ (hne m)]
    rw [heq] at hl₁
    have := tendsto_nhds_unique hl₁ hl₂
    exact (euclideanCliffordCoordinateEquiv n).injective this
  · exact h p hp

/-! ## Locally uniform convergence -/

section Series

variable (hn : 0 < n) {L : Set ℝ} (hL : IsClosed L)
  {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
  (hF : SmoothCKMonogenicOnNhd F (ckAxisComplement n L))
include hL hF

/-- **`F = ∑_k F¹_k` locally uniformly off `L × {0}`** [DSS92, II.5.3.2, Theorem 5.3.4, p. 273;
II.5.2, Theorem 5.2.2 (i), p. 269], in coordinates. -/
theorem tendstoLocallyUniformlyOn_ckGeneralizedLaurentTerm :
    TendstoLocallyUniformlyOn
      (fun N p => ∑ k ∈ Finset.range N,
        euclideanCliffordCoordinateEquiv n (ckGeneralizedLaurentTerm hn L F k p).1)
      (ckCoordinates F) atTop (ckAxisComplement n L) := by
  have hL' := isClosed_axisLastSet hL
  have hΩ := isOpen_axisComplement (a := n) hL'
  have hH : SmoothMonogenicOnNhd (ckAxisLast F) (axisComplement n (axisLastSet L)) := by
    rw [← preimage_ckAxisComplement]
    exact hF.ckAxisLast
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hH
  have hf2 : CliffordContDiffOn 2 (ckAxisLast F) (axisComplement n (axisLastSet L)) :=
    hs.of_le (by simp)
  have hT := tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionDomain_of_mem hn one_pos
    hΩ hf2 hD (fun _ hz ω => xSpherePoint_mem_axisComplement hz ω)
  have hmaps : MapsTo (ckAxisLastInv n) (ckAxisComplement n L)
      (axisComplement n (axisLastSet L)) := fun p hp => by
    rw [← preimage_ckAxisComplement, mem_preimage, ckAxisLastMap_ckAxisLastInv]
    exact hp
  have hT' := (ckAxisLastFstCoord n).uniformContinuous.comp_tendstoLocallyUniformlyOn
    (hT.comp (ckAxisLastInv n) hmaps (ckAxisLastHomeomorph n).symm.continuous.continuousOn)
  have hval : ∀ p, ckAxisLastComponents n (ckAxisLast F (ckAxisLastInv n p)) = (F p, 0) :=
    fun p => by
      rw [ckAxisLast, ckAxisLastMap_ckAxisLastInv,
        show ckIdentification n (F p) =
          ckIdentification n (F p) + ckIdentification n 0 * ckE0 n by simp]
      exact ckAxisLastComponents_apply_permCliffordHom _ _
  convert hT' using 2 with N
  · funext p
    simp only [Function.comp_apply, map_sum, cliffordCoordinates_apply,
      ckAxisLastFstCoord_apply, ckGeneralizedLaurentTerm]
  · funext p
    simp only [Function.comp_apply, cliffordCoordinates_apply, ckAxisLastFstCoord_apply, hval,
      ckCoordinates]

/-- The first components are continuous off `L × {0}`, in coordinates. -/
theorem continuousOn_ckGeneralizedLaurentTerm_fst (k : ℕ) :
    ContinuousOn (ckCoordinates fun p => (ckGeneralizedLaurentTerm hn L F k p).1)
      (ckAxisComplement n L) := fun p hp =>
  ((smoothCKMonogenicOnNhd_ckGeneralizedLaurentTerm hn hL hF k).1 p
      hp).1.continuousAt.continuousWithinAt

omit hL in
/-- **Slices of a locally uniformly convergent series**: if the `G_k` and `F` are continuous off
`L × {0}` and `∑_{k<N} G_k → F` locally uniformly there, then on every sphere `{t} × S_ρ`,
`ρ > 0`, the partial sums of the slices tend to the slice of `F` in `L²(S^{n−1}; Cl_{0,n})`. -/
theorem tendsto_sum_ckSphereSliceL2_of_tendstoLocallyUniformlyOn
    {G : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hGc : ∀ k, ContinuousOn (ckCoordinates (G k)) (ckAxisComplement n L))
    (hsum : TendstoLocallyUniformlyOn (fun N p => ∑ k ∈ Finset.range N, ckCoordinates (G k) p)
      (ckCoordinates F) atTop (ckAxisComplement n L)) (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, ckSphereSliceL2 (G k) t ρ) atTop
      (𝓝 (ckSphereSliceL2 F t ρ)) := by
  set φ : unitSphere n → ℝ × EuclideanPoint n := fun ω => (t, ρ • euclideanSpaceEquiv n ω)
    with hφ
  have hφc : Continuous φ := continuous_const.prodMk
    (((euclideanSpaceEquiv n).continuous.comp continuous_subtype_val).const_smul ρ)
  have hmaps : ∀ ω, φ ω ∈ ckAxisComplement n L := fun ω => by
    left
    have h1 : euclideanSpaceEquiv n ω ≠ 0 := by
      intro h0
      have h := euclideanNormSq_euclideanSpaceEquiv ω
      rw [h0] at h
      simp [euclideanNormSq] at h
    exact smul_ne_zero hρ.ne' h1
  have hFc : ContinuousOn (ckCoordinates F) (ckAxisComplement n L) := fun p hp =>
    (hF p hp).1.continuousAt.continuousWithinAt
  have cG : ∀ k, Continuous fun ω : unitSphere n =>
      euclideanCliffordCoordinateEquiv n (G k (t, ρ • euclideanSpaceEquiv n ω)) :=
    fun k => (hGc k).comp_continuous hφc hmaps
  have cF : Continuous fun ω : unitSphere n =>
      euclideanCliffordCoordinateEquiv n (F (t, ρ • euclideanSpaceEquiv n ω)) :=
    hFc.comp_continuous hφc hmaps
  have hU := tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.1
    (tendstoLocallyUniformlyOn_univ.1
      (hsum.comp φ (fun ω _ => hmaps ω) hφc.continuousOn))
  set c : ℕ → C(unitSphere n, EuclideanCliffordCoordinates n) := fun N =>
    ∑ k ∈ Finset.range N, ⟨_, cG k⟩ with hc
  have hC : Tendsto c atTop (𝓝 ⟨_, cF⟩) := by
    have hfun : (fun N (ω : unitSphere n) => c N ω) =
        fun N => (fun p => ∑ k ∈ Finset.range N, ckCoordinates (G k) p) ∘ φ := by
      funext N ω
      simp only [hc, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_mk,
        Function.comp_apply, hφ, ckCoordinates]
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, hfun]
    exact hU
  have hL2 := ((sphereContinuousL2 n).continuous.tendsto _).comp hC
  rw [ckSphereSliceL2_of_continuous (G := F) (x₀ := t) (ρ := ρ) cF]
  refine hL2.congr fun N => ?_
  simp only [Function.comp_apply, hc, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ckSphereSliceL2_of_continuous (G := G k) (x₀ := t) (ρ := ρ) (cG k)]

/-- **Uniqueness including the axis** [DSS92, II.5.3.2, Theorem 5.3.4, p. 273]: if `G_k` is of
order `k` and continuous off `L × {0}` for every `k`, and `F = ∑_k G_k` in `L²` of every sphere
`{t} × S_ρ`, `ρ > 0`, then `G_k = F¹_k` on all of `(ℝ × ℝⁿ) ∖ (L × {0})`. -/
theorem ckGeneralizedLaurentTerm_unique_of_continuousOn
    {G : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : ∀ k, IsGeneralizedLaurentOrder k (G k))
    (hGc : ∀ k, ContinuousOn (ckCoordinates (G k)) (ckAxisComplement n L))
    (hsum : ∀ t ρ : ℝ, 0 < ρ → HasSum (fun k => ckSphereSliceL2 (G k) t ρ) (ckSphereSliceL2 F t ρ))
    (k : ℕ) {p : ℝ × EuclideanPoint n} (hp : p ∈ ckAxisComplement n L) :
    G k p = (ckGeneralizedLaurentTerm hn L F k p).1 :=
  eq_of_eq_offAxis_of_continuousWithinAt (g₁ := G k)
    (g₂ := fun q => (ckGeneralizedLaurentTerm hn L F k q).1) hn (hGc k p hp)
    (continuousOn_ckGeneralizedLaurentTerm_fst hn hL hF k p hp)
    fun _ hq => ckGeneralizedLaurentTerm_unique hn hL hF hG hsum k hq

/-- **Uniqueness among locally uniformly convergent decompositions** [DSS92, II.5.3.2,
Theorem 5.3.4, p. 273]: if `G_k` is of order `k` and continuous off `L × {0}` for every `k`, and
`∑_{k<N} G_k → F` locally uniformly there, then `G_k = F¹_k` there. -/
theorem ckGeneralizedLaurentTerm_unique_of_tendstoLocallyUniformlyOn
    {G : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : ∀ k, IsGeneralizedLaurentOrder k (G k))
    (hGc : ∀ k, ContinuousOn (ckCoordinates (G k)) (ckAxisComplement n L))
    (hsum : TendstoLocallyUniformlyOn (fun N p => ∑ k ∈ Finset.range N, ckCoordinates (G k) p)
      (ckCoordinates F) atTop (ckAxisComplement n L))
    (k : ℕ) {p : ℝ × EuclideanPoint n} (hp : p ∈ ckAxisComplement n L) :
    G k p = (ckGeneralizedLaurentTerm hn L F k p).1 := by
  have hord := fun j => (isGeneralizedLaurentOrder_ckGeneralizedLaurentTerm hn hL hF j).1
  refine eq_of_eq_offAxis_of_continuousWithinAt (g₁ := G k)
    (g₂ := fun q => (ckGeneralizedLaurentTerm hn L F k q).1) hn (hGc k p hp)
    (continuousOn_ckGeneralizedLaurentTerm_fst hn hL hF k p hp) fun q hq => ?_
  obtain ⟨ρ, hρ, ξ, hξ, hx⟩ := exists_pos_smul_unit hq
  have he := eq_of_tendsto_sum_range_of_mem_sphericalMonogenicPairL2
    (fun j => (hG j).ckSphereSliceL2_mem q.1 hρ) (fun j => (hord j).ckSphereSliceL2_mem q.1 hρ)
    (tendsto_sum_ckSphereSliceL2_of_tendstoLocallyUniformlyOn hF hGc hsum q.1 hρ)
    (hasSum_ckSphereSliceL2_ckGeneralizedLaurentTerm hn hL hF q.1 hρ).1.tendsto_sum_nat k
  obtain ⟨R, -, hR, hv⟩ := (hG k).exists_ckSphereSliceL2_eq q.1 hρ
  obtain ⟨R', -, hR', hv'⟩ := (hord k).exists_ckSphereSliceL2_eq q.1 hρ
  rw [hR, hR', ← sub_eq_zero, ← map_sub] at he
  have h0 := congrFun (sphereRestrict_eq_zero_of_sphereRestrictL2_eq_zero he)
  obtain ⟨ω, hω⟩ := exists_unitSphere_eq hξ
  have := h0 ω
  rw [sphereRestrict_apply, hω, map_sub, Pi.sub_apply, ← hv ξ hξ, ← hv' ξ hξ, Pi.zero_apply,
    sub_eq_zero] at this
  rwa [show q = (q.1, ρ • ξ) from Prod.ext rfl hx]

/-- **Theorem 5.3.4 in the `(x₀, x)` model with the source's convergence** [DSS92, II.5.3.2,
Definition 5.3.3 and Theorem 5.3.4, p. 273]: the `F¹_k` are CK-monogenic off `L × {0}` and of
order `k`, `F = ∑_k F¹_k` locally uniformly there, and any family `G_k` of functions of order `k`,
continuous off `L × {0}`, summing to `F` locally uniformly there equals it; the second
components `F²_k` vanish off `L × {0}`. -/
theorem ckGeneralizedLaurentSeries_locallyUniform :
    (∀ k, SmoothCKMonogenicOnNhd (fun p => (ckGeneralizedLaurentTerm hn L F k p).1)
        (ckAxisComplement n L)) ∧
    (∀ k, IsGeneralizedLaurentOrder k (fun p => (ckGeneralizedLaurentTerm hn L F k p).1)) ∧
    TendstoLocallyUniformlyOn
      (fun N p => ∑ k ∈ Finset.range N,
        euclideanCliffordCoordinateEquiv n (ckGeneralizedLaurentTerm hn L F k p).1)
      (ckCoordinates F) atTop (ckAxisComplement n L) ∧
    (∀ G : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ k, IsGeneralizedLaurentOrder k (G k)) →
      (∀ k, ContinuousOn (ckCoordinates (G k)) (ckAxisComplement n L)) →
      TendstoLocallyUniformlyOn (fun N p => ∑ k ∈ Finset.range N, ckCoordinates (G k) p)
        (ckCoordinates F) atTop (ckAxisComplement n L) →
      ∀ k, ∀ p ∈ ckAxisComplement n L, G k p = (ckGeneralizedLaurentTerm hn L F k p).1) ∧
    ∀ k, ∀ p ∈ ckAxisComplement n L, (ckGeneralizedLaurentTerm hn L F k p).2 = 0 :=
  ⟨fun k => (smoothCKMonogenicOnNhd_ckGeneralizedLaurentTerm hn hL hF k).1,
    fun k => (isGeneralizedLaurentOrder_ckGeneralizedLaurentTerm hn hL hF k).1,
    tendstoLocallyUniformlyOn_ckGeneralizedLaurentTerm hn hL hF,
    fun _ hG hGc hsum k _ hp =>
      ckGeneralizedLaurentTerm_unique_of_tendstoLocallyUniformlyOn hn hL hF hG hGc hsum k hp,
    fun k _ hp => ckGeneralizedLaurentTerm_snd_eq_zero hn hL hF k hp⟩

end Series

end CliffordAnalysis
