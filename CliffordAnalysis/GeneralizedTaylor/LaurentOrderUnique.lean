/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentOrderTerms

/-!
# The generalized Laurent series in the `(x₀, x)` model: `F²_k = 0` and uniqueness

[DSS92, II.5.3.2, Theorem 5.3.4, p. 273; II, Theorem 1.3.4, p. 165]. The series of `F`,
CK-monogenic off `L × {0}`, is constructed with the axis last and carried back as pairs
`(F¹_k, F²_k)` (`ckGeneralizedLaurentTerm`), both of order `k`
(`isGeneralizedLaurentOrder_ckGeneralizedLaurentTerm`). On every sphere `{t} × S_ρ` the series
converges in `L²(S^{n−1}; Cl_{0,n})`, and the orders are orthogonal there
(`hasSum_ckSphereSliceL2_ckGeneralizedLaurentTerm`, `GeneralizedTaylor/LaurentSeriesCKSphere.lean`),
which settles what the sums left open:

* `IsGeneralizedLaurentOrder.exists_ckSphereSliceL2_eq`,
  `IsGeneralizedLaurentOrder.ckSphereSliceL2_mem` — the slice (`ckSphereSliceL2`, the class of
  `ξ ↦ g(t, ρξ)` in `L²(S^{n−1}; Cl_{0,n})`) of a function of order `k` is the restriction of an
  element of `M⁺(n, k) ⊕ ξ M⁺(n, k)`, so it lies in `M(k)` (`sphericalMonogenicPairL2`);
  `ckSphereSliceL2_zero`.
* `eq_zero_of_hasSum_zero_of_mem_sphericalMonogenicPairL2` — a series of elements of the
  mutually orthogonal `M(k)` summing to `0` has vanishing terms.
* `ckGeneralizedLaurentTerm_snd_eq_zero` — **the second components vanish termwise**: `F²_k = 0` off
  `L × {0}` (off the axis by orthogonality, on it by continuity).
* `ckGeneralizedLaurentTerm_unique` — **uniqueness**: if `G_k` are of order `k` and `F = ∑_k G_k` in
  `L²` of every sphere `{t} × S_ρ`, then `G_k = F¹_k` off the axis.
* `ckGeneralizedLaurentSeries` — **Theorem 5.3.4 in the `(x₀, x)` model, on the spheres**: the
  `F¹_k` are CK-monogenic off `L × {0}`, of order `k`, sum to `F` in `L²` of every sphere about the
  axis (and pointwise on the axis region), and are the only such family of functions of order
  `k`; the carried-back second components vanish.

## Deviations from the source

The source's decomposition `M_{l,0}(ℝ^{n+1} ∖ K) = ⊕ₖ L_{l,k}` is topological, through the
duality of Theorem 5.3.2; here the convergence is in `L²` of each sphere `{t} × S_ρ` (and
pointwise on the axis region), and uniqueness is among the families of order `k` converging in
that sense. The termwise vanishing of `F²_k` is proved through the orthogonality on the spheres,
not through the commutation of `D(k)` with right multiplication by `e₀`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈ₙ" => euclideanCliffordCoordinateEquiv n

/-! ## Slices on the spheres `{t} × S_ρ` -/

theorem ckSphereSliceL2_zero (t ρ : ℝ) :
    ckSphereSliceL2 (0 : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) t ρ = 0 := by
  have h : Continuous fun ω : unitSphere n =>
      𝔈ₙ ((0 : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
        (t, ρ • euclideanSpaceEquiv n ω)) := by
    simp only [Pi.zero_apply, map_zero]; exact continuous_const
  rw [ckSphereSliceL2_of_continuous h]
  convert map_zero (sphereContinuousL2 n)
  ext1 ω
  simp

/-- **The slice of a function of order `k`** is the restriction of an element of
`M⁺(n, k) ⊕ ξ M⁺(n, k)`, which also gives the values on the sphere. -/
theorem IsGeneralizedLaurentOrder.exists_ckSphereSliceL2_eq {k : ℕ}
    {g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : IsGeneralizedLaurentOrder k g)
    (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ R ∈ generalizedLaurentOrderSubmodule n k, ckSphereSliceL2 g t ρ = sphereRestrictL2 n R ∧
      ∀ ξ : EuclideanPoint n, euclideanNormSq ξ = 1 →
        g (t, ρ • ξ) = cliffordPolynomialRealize n R ξ := by
  obtain ⟨R, hR, he⟩ := hg t ρ hρ
  refine ⟨R, hR, ?_, he⟩
  have hpt : ∀ ω : unitSphere n, 𝔈ₙ (g (t, ρ • euclideanSpaceEquiv n ω)) =
      sphereRestrictCoord n R ω := fun ω => by
    rw [sphereRestrictCoord_apply, sphereCoordinates_apply, sphereRestrict_apply,
      he _ (euclideanNormSq_euclideanSpaceEquiv ω)]
  have hc : Continuous fun ω : unitSphere n => 𝔈ₙ (g (t, ρ • euclideanSpaceEquiv n ω)) :=
    (sphereRestrictCoord n R).continuous.congr fun ω => (hpt ω).symm
  rw [ckSphereSliceL2_of_continuous hc]
  change _ = sphereContinuousL2 n (sphereRestrictCoord n R)
  congr 1
  ext1 ω
  exact hpt ω

/-- The slice of a function of order `k` lies in `M(k)`. -/
theorem IsGeneralizedLaurentOrder.ckSphereSliceL2_mem {k : ℕ}
    {g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : IsGeneralizedLaurentOrder k g)
    (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ckSphereSliceL2 g t ρ ∈ sphericalMonogenicPairL2 n k := by
  obtain ⟨R, hR, he, -⟩ := hg.exists_ckSphereSliceL2_eq t hρ
  rw [he]
  exact sphereRestrictL2_mem_sphericalMonogenicPairL2 hR

/-! ## The series on the spheres -/

/-- **Orthogonality**: a series of elements of the mutually orthogonal `M(k)` of
`L²(S^{n−1}; Cl_{0,n})` summing to `0` has vanishing terms [DSS92, II, Theorem 1.3.4, p. 165]. -/
theorem eq_zero_of_hasSum_zero_of_mem_sphericalMonogenicPairL2 {g : ℕ → CliffordSphereL2 n}
    (hg : ∀ k, g k ∈ sphericalMonogenicPairL2 n k) (hs : HasSum g 0) (k : ℕ) : g k = 0 := by
  have h1 := (innerSL ℝ (g k)).hasSum hs
  simp only [innerSL_apply_apply, inner_zero_right] at h1
  have h2 : HasSum (fun j => inner ℝ (g k) (g j)) (inner ℝ (g k) (g k)) := by
    refine hasSum_single k fun j hj => ?_
    exact (sphericalMonogenicPairL2_isOrtho (Ne.symm hj)).inner_eq (hg k) (hg j)
  exact inner_self_eq_zero.1 (h2.unique h1)

section Terms

variable (hn : 0 < n) {L : Set ℝ} (hL : IsClosed L)
  {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
  (hF : SmoothCKMonogenicOnNhd F (ckAxisComplement n L))
include hL hF

/-- **The second components vanish termwise** [DSS92, II.5.3.2, Theorem 5.3.4, p. 273]: the
carried-back `F²_k` is `0` off `L × {0}` — off the axis because its slices are orthogonal and sum
to `0`, on the axis by continuity. -/
theorem ckGeneralizedLaurentTerm_snd_eq_zero (k : ℕ) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ ckAxisComplement n L) : (ckGeneralizedLaurentTerm hn L F k p).2 = 0 := by
  have hord := fun j => (isGeneralizedLaurentOrder_ckGeneralizedLaurentTerm hn hL hF j).2
  have off : ∀ q : ℝ × EuclideanPoint n, q.2 ≠ 0 → (ckGeneralizedLaurentTerm hn L F k q).2 = 0 := by
    intro q hq
    obtain ⟨ρ, hρ, ξ, hξ, hx⟩ := exists_pos_smul_unit hq
    have hz := eq_zero_of_hasSum_zero_of_mem_sphericalMonogenicPairL2
      (fun j => (hord j).ckSphereSliceL2_mem q.1 hρ)
      (hasSum_ckSphereSliceL2_ckGeneralizedLaurentTerm hn hL hF q.1 hρ).2 k
    obtain ⟨R, -, he, hv⟩ := (hord k).exists_ckSphereSliceL2_eq q.1 hρ
    rw [he] at hz
    have h0 := congrFun (sphereRestrict_eq_zero_of_sphereRestrictL2_eq_zero hz)
    obtain ⟨ω, hω⟩ := exists_unitSphere_eq hξ
    have := h0 ω
    rw [sphereRestrict_apply, hω, ← hv ξ hξ] at this
    rwa [show q = (q.1, ρ • ξ) from Prod.ext rfl hx]
  by_cases h2 : p.2 = 0
  · -- by continuity, along `(t, εv)`, `ε → 0`
    have hc := ((smoothCKMonogenicOnNhd_ckGeneralizedLaurentTerm hn hL hF k).2 p hp).1.continuousAt
    set v : EuclideanPoint n := fun _ => 1
    have hv : v ≠ 0 := fun h => by
      have := congrFun h ⟨0, hn⟩; simp [v] at this
    have hseq : Tendsto (fun m : ℕ => (p.1, (1 / ((m : ℝ) + 1)) • v)) atTop (𝓝 p) := by
      rw [show p = (p.1, (0 : ℝ) • v) by rw [zero_smul, ← h2]]
      exact tendsto_const_nhds.prodMk_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const v)
    have hlim := hc.tendsto.comp hseq
    have hz : (fun m : ℕ => ckCoordinates (fun q => (ckGeneralizedLaurentTerm hn L F k q).2)
        (p.1, (1 / ((m : ℝ) + 1)) • v)) = fun _ => 0 := by
      funext m
      simp only [ckCoordinates]
      rw [off _ (smul_ne_zero (by positivity) hv), map_zero]
    rw [Function.comp_def, hz] at hlim
    have := tendsto_nhds_unique hlim tendsto_const_nhds
    simpa [ckCoordinates] using this
  · exact off p h2

/-- **Uniqueness** [DSS92, II.5.3.2, Theorem 5.3.4, p. 273, the directness of `⊕ₖ L_{l,k}`]: if
`G_k` is of order `k` for every `k` and `F = ∑_k G_k` in `L²` of every sphere `{t} × S_ρ`,
`ρ > 0`, then `G_k = F¹_k` off the axis. -/
theorem ckGeneralizedLaurentTerm_unique {G : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : ∀ k, IsGeneralizedLaurentOrder k (G k))
    (hsum : ∀ t ρ : ℝ, 0 < ρ → HasSum (fun k => ckSphereSliceL2 (G k) t ρ) (ckSphereSliceL2 F t ρ))
    (k : ℕ) {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0) :
    G k p = (ckGeneralizedLaurentTerm hn L F k p).1 := by
  have hord := fun j => (isGeneralizedLaurentOrder_ckGeneralizedLaurentTerm hn hL hF j).1
  obtain ⟨ρ, hρ, ξ, hξ, hx⟩ := exists_pos_smul_unit hp
  have hd := (hsum p.1 ρ hρ).sub (hasSum_ckSphereSliceL2_ckGeneralizedLaurentTerm hn hL hF p.1 hρ).1
  rw [sub_self] at hd
  have hz := eq_zero_of_hasSum_zero_of_mem_sphericalMonogenicPairL2
    (fun j => sub_mem ((hG j).ckSphereSliceL2_mem p.1 hρ) ((hord j).ckSphereSliceL2_mem p.1 hρ))
    hd k
  obtain ⟨R, hR, he, hv⟩ := (hG k).exists_ckSphereSliceL2_eq p.1 hρ
  obtain ⟨R', hR', he', hv'⟩ := (hord k).exists_ckSphereSliceL2_eq p.1 hρ
  rw [he, he', ← map_sub] at hz
  have h0 := congrFun (sphereRestrict_eq_zero_of_sphereRestrictL2_eq_zero hz)
  obtain ⟨ω, hω⟩ := exists_unitSphere_eq hξ
  have := h0 ω
  rw [sphereRestrict_apply, hω, map_sub, Pi.sub_apply, ← hv ξ hξ, ← hv' ξ hξ, Pi.zero_apply,
    sub_eq_zero] at this
  rwa [show p = (p.1, ρ • ξ) from Prod.ext rfl hx]

/-- **Theorem 5.3.4 in the `(x₀, x)` model, on the spheres** [DSS92, II.5.3.2, Definition 5.3.3
and Theorem 5.3.4, p. 273]: the `F¹_k` are CK-monogenic off `L × {0}` and of order `k`, sum to
`F` in `L²` of every sphere `{t} × S_ρ`, `ρ > 0`, and any family `G_k` of functions of order `k`
summing to `F` in that sense agrees with them off the axis; the carried-back second components
`F²_k` vanish off `L × {0}`. -/
theorem ckGeneralizedLaurentSeries :
    (∀ k, SmoothCKMonogenicOnNhd (fun p => (ckGeneralizedLaurentTerm hn L F k p).1)
        (ckAxisComplement n L)) ∧
    (∀ k, IsGeneralizedLaurentOrder k (fun p => (ckGeneralizedLaurentTerm hn L F k p).1)) ∧
    (∀ t ρ : ℝ, 0 < ρ → HasSum
      (fun k => ckSphereSliceL2 (fun p => (ckGeneralizedLaurentTerm hn L F k p).1) t ρ)
      (ckSphereSliceL2 F t ρ)) ∧
    (∀ G : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ k, IsGeneralizedLaurentOrder k (G k)) →
      (∀ t ρ : ℝ, 0 < ρ →
        HasSum (fun k => ckSphereSliceL2 (G k) t ρ) (ckSphereSliceL2 F t ρ)) →
      ∀ k, ∀ p : ℝ × EuclideanPoint n, p.2 ≠ 0 → G k p = (ckGeneralizedLaurentTerm hn L F k p).1) ∧
    ∀ k, ∀ p ∈ ckAxisComplement n L, (ckGeneralizedLaurentTerm hn L F k p).2 = 0 :=
  ⟨fun k => (smoothCKMonogenicOnNhd_ckGeneralizedLaurentTerm hn hL hF k).1,
    fun k => (isGeneralizedLaurentOrder_ckGeneralizedLaurentTerm hn hL hF k).1,
    fun t _ hρ => (hasSum_ckSphereSliceL2_ckGeneralizedLaurentTerm hn hL hF t hρ).1,
    fun _ hG hsum k _ hp => ckGeneralizedLaurentTerm_unique hn hL hF hG hsum k hp,
    fun k _ hp => ckGeneralizedLaurentTerm_snd_eq_zero hn hL hF k hp⟩

end Terms

end CliffordAnalysis
