/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.DomainLaurent
public import CliffordAnalysis.Harmonic.MonogenicLimitC1

/-!
# Monogenic functions on polyaxial and invariant domains as Laurent series

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, this file characterizes the monogenic
functions on the region `Ω_W` of an open set of radii `W`, and on an open invariant `Ω` off the
block axes, through the Laurent equations (2.9) of [DSS92, II.2.3.4, p. 239]: they are exactly
the locally uniform limits of finite sums over the orders of radial sums
`∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` with `C¹` coefficients whose building blocks `r^{σ+k} G_{σ,i}(r²)`
satisfy (2.9). The ball about the origin, block axes included, is
`Polyaxial/LaurentBallSeries.lean`.

* `polyDomain_eq_preimage_polySqRadiusSet` — `Ω_W = {x : r²(x) ∈ s(W)}`.
* `cliffordContDiffOn_one_polyRadialSum` — a radial sum with `C¹` coefficients on `s(W)` is `C¹`
  on `Ω_W`.
* `polyaxial_series_smoothMonogenicOnNhd_polyDomain` — **the series converse on `Ω_W`**: a
  locally uniform limit on `Ω_W` of finite sums over the orders of radial sums with `C¹`
  coefficients satisfying (2.9) on `W` is monogenic on `Ω_W`; through
  `smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1`.
* `polyaxial_series_of_monogenic_polyDomain` — **the forward direction**: for `f` of class `C¹`
  and monogenic near `Ω_W` and an enumeration `e` of the orders, the coefficients
  `G_{σ,i}` of the components `Π_{e(n)} f` (`polyComponentG`) are `C¹`, satisfy (2.9) on `W`, and
  their radial sums sum to `f` locally uniformly on `Ω_W`.
* `smoothMonogenicOnNhd_polyDomain_iff`, `smoothMonogenicOnNhd_invariant_iff` — **the
  characterization** on `Ω_W` and on an open invariant `Ω` off the block axes.

## Deviations from the source

The source states (2.9) for the pieces of a monogenic function and gives no converse; the
coefficients are read through bases `P_i` of the `M⁺_{(k)}`; the series is indexed by an
enumeration of the orders. Invariance is under `SO(m_j)`, with `O(1)` on blocks of size one, and
the block axes are removed (`Polyaxial/InvariantDomain.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- **`Ω_W` in the squared radii**: `Ω_W = {x : r²(x) ∈ s(W)}`, `s(W) = {s > 0 : √s ∈ W}`. -/
theorem polyDomain_eq_preimage_polySqRadiusSet (W : Set (Fin N → ℝ)) :
    polyDomain m W = polyBlockRadiusSq m ⁻¹' polySqRadiusSet W := by
  ext x
  have h0 : ∀ j, 0 ≤ polyRadius m x j := fun j => Real.sqrt_nonneg _
  have hsqrt : (fun j => √(polyBlockRadiusSq m x j)) = polyRadius m x := funext fun j => by
    rw [polyBlockRadiusSq_eq_polyRadius_sq, Real.sqrt_sq (h0 j)]
  simp only [polyDomain, polySqRadiusSet, mem_preimage, mem_ofPred_eq, hsqrt]
  refine and_congr_left fun _ => forall_congr' fun j => ?_
  rw [polyBlockRadiusSq_eq_polyRadius_sq]
  exact ⟨fun h => pow_pos h 2, fun h => lt_of_le_of_ne (h0 j) fun e => by
    rw [← e] at h; simp at h⟩

/-- **A radial sum with `C¹` coefficients on `s(W)` is `C¹` on `Ω_W`**. -/
theorem cliffordContDiffOn_one_polyRadialSum (k : Fin N → ℕ)
    {G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ} {W : Set (Fin N → ℝ)}
    (hG : ∀ σ i, ContDiffOn ℝ 1 (G σ i) (polySqRadiusSet W)) :
    CliffordContDiffOn 1 (polyRadialSum m k G) (polyDomain m W) := by
  rw [polyDomain_eq_preimage_polySqRadiusSet]
  unfold CliffordContDiffOn
  have hc : cliffordCoordinates (polyRadialSum m k G) = fun y => ∑ σ, ∑ i,
      G σ i (polyBlockRadiusSq m y) • cliffordCoordinates
        (cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i)) y := by
    funext y
    simp [cliffordCoordinates, polyRadialSum, map_sum, map_smul]
  rw [hc]
  exact ContDiffOn.sum fun σ _ => ContDiffOn.sum fun i _ =>
    ((hG σ i).comp contDiff_polyBlockRadiusSq.contDiffOn fun _ hx => hx).smul
      ((cliffordPolynomialRealize_smooth _).of_le (by exact_mod_cast le_top)).contDiffOn

/-- **Polyaxial Laurent series on `Ω_W`** ([DSS92, II.2.3.4, (2.9), p. 239; II.0.2.2,
Theorem 2 (i), p. 148]), `m_j ≥ 1`, `m ≥ 2`: for an open `W` of radii, orders
`e(0), e(1), …` and coefficients `G_{n,σ,i}` of class `C¹` on the squared radii of `W` whose
building blocks `r^{σ+e(n)} G_{n,σ,i}(r²)` satisfy (2.9) at every point of `W` with positive
coordinates, a locally uniform limit `f` on `Ω_W` of the partial sums
`∑_{n < M} ∑_σ x^σ ∑_i G_{n,σ,i}(r²) P_i` is monogenic on `Ω_W`. -/
theorem polyaxial_series_smoothMonogenicOnNhd_polyDomain (hm : ∀ j, 0 < m j)
    (hn : 2 ≤ polyDim m) (e : ℕ → Fin N → ℕ)
    (G : (n : ℕ) → (Fin N → Bool) → Fin (polySignDim m (e n)) → (Fin N → ℝ) → ℝ)
    {W : Set (Fin N → ℝ)} (hW : IsOpen W)
    (hG : ∀ n σ i, ContDiffOn ℝ 1 (G n σ i) (polySqRadiusSet W))
    (h29 : ∀ n τ i, ∀ ρ ∈ W, (∀ l, 0 < ρ l) →
      polyaxialLaurentRadial m (e n)
        (fun σ r => (∏ l, r l ^ ((σ l).toNat + e n l)) * G n σ i (fun l => r l ^ 2)) τ ρ = 0)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hlim : TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinates (fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (G n) x))
      (cliffordCoordinates f) atTop (polyDomain m W)) :
    SmoothMonogenicOnNhd f (polyDomain m W) := by
  have hΩ : IsOpen (polyDomain m W) := isOpen_polyDomain hW
  have hV := isOpen_polySqRadiusSet hW
  have hVpos : ∀ s ∈ polySqRadiusSet W, ∀ j, 0 < s j := fun s hs => hs.1
  have hC1 : ∀ n, CliffordContDiffOn 1 (polyRadialSum m (e n) (G n)) (polyDomain m W) :=
    fun n => cliffordContDiffOn_one_polyRadialSum (e n) (hG n)
  have hD : ∀ n, Set.EqOn (smoothDirac (polyRadialSum m (e n) (G n))) 0 (polyDomain m W) :=
    fun n => by
    rw [polyDomain_eq_preimage_polySqRadiusSet]
    refine (smoothDirac_polyRadialSum_eq_zero_iff_laurentRadial hm (e n) (G n) hVpos
      (fun σ i => (hG n σ i).differentiableOn one_ne_zero) hV).2 fun τ i ρ hρ hρV => ?_
    have hsq : (fun l => √(ρ l ^ 2)) = ρ := funext fun l => Real.sqrt_sq (hρ l).le
    have hρW : ρ ∈ W := by
      have h := hρV.2
      rw [hsq] at h
      exact h
    exact h29 n τ i ρ hρW hρ
  have hS : ∀ M, CliffordContDiffOn 1 (fun x => ∑ n ∈ Finset.range M,
      polyRadialSum m (e n) (G n) x) (polyDomain m W) ∧
      Set.EqOn (smoothDirac fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (G n) x) 0 (polyDomain m W) := fun M =>
    ⟨CliffordContDiffOn.finset_sum fun n _ => hC1 n, fun x hx => by
      rw [smoothDirac_finset_sum_apply _ hΩ (fun n _ => hC1 n) hx]
      simp [hD _ hx]⟩
  exact smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1 hn hΩ hS hlim

/-- **Monogenic functions on `Ω_W` are polyaxial Laurent series** ([DSS92, II.2.3.3, Theorem,
pp. 237–238; II.2.3.4, (2.9), p. 239]), `m_j ≥ 1`, `m ≥ 1`: for `f` of class `C¹` and monogenic
on an open set containing the products of spheres of radii in an open `W ⊆ (0, ∞)ᴺ` and an
enumeration `e` of the orders, the coefficients `G_{σ,i}` of the components `Π_{e(n)} f` satisfy
every hypothesis of `polyaxial_series_smoothMonogenicOnNhd_polyDomain`. -/
theorem polyaxial_series_of_monogenic_polyDomain (hm : ∀ j, 0 < m j) (hd : 0 < polyDim m)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (hD : ∀ x ∈ U, smoothDirac f x = 0) {W : Set (Fin N → ℝ)} (hW : IsOpen W)
    (hpos : ∀ ρ ∈ W, ∀ j, 0 < ρ j) (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U)
    (e : ℕ ≃ (Fin N → ℕ)) :
    (∀ n σ i, ContDiffOn ℝ 1 (polyComponentG hm f (e n) σ i) (polySqRadiusSet W)) ∧
    (∀ n τ i, ∀ ρ ∈ W, (∀ l, 0 < ρ l) →
      polyaxialLaurentRadial m (e n) (fun σ r => (∏ l, r l ^ ((σ l).toNat + e n l)) *
        polyComponentG hm f (e n) σ i (fun l => r l ^ 2)) τ ρ = 0) ∧
    TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinates (fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (polyComponentG hm f (e n)) x))
      (cliffordCoordinates f) atTop (polyDomain m W) := by
  classical
  refine ⟨fun n σ i => contDiffOn_polyComponentG hU hf hW hS σ i, fun n τ i ρ hρ _ => ?_, ?_⟩
  · rw [← polyaxialLaurentRadial_polyComponentCoeff hm hU hf hD hW hpos hS (e n) τ i hρ]
    refine polyaxialLaurentRadial_congr m (e n) (fun σ => ?_) τ
    filter_upwards [hW.mem_nhds hρ] with r hr
    exact (polyComponentCoeff_eq_radialProfile hm f (e n) σ i (hpos r hr)).symm
  · have hF := tendstoLocallyUniformlyOn_polyComponent hm hU hf hD hW hpos hS hd
    have hidx : Tendsto (fun M => (Finset.range M).image e) atTop atTop :=
      (tendsto_finset_image_atTop_atTop (i := e.symm) (j := e)
        (fun k => e.apply_symm_apply k)).comp tendsto_finset_range
    have hcomp : TendstoLocallyUniformlyOn (fun M x => euclideanCliffordCoordinateEquiv
        (polyDim m) (∑ k ∈ (Finset.range M).image e, polyComponent hm f k x))
        (cliffordCoordinates f) atTop (polyDomain m W) := fun u hu x hx => by
      obtain ⟨t, ht, h⟩ := hF u hu x hx
      exact ⟨t, ht, hidx.eventually h⟩
    refine hcomp.congr fun M x _ => ?_
    simp only [cliffordCoordinates]
    rw [Finset.sum_image fun a _ b _ h => e.injective h]
    rfl

/-- The products of spheres of radii in `W` lie in `Ω_W`. -/
theorem polySphereRadialPoint_mem_polyDomain {W : Set (Fin N → ℝ)} {ρ : Fin N → ℝ}
    (hρ : ρ ∈ W) (hpos : ∀ j, 0 < ρ j) (q : PolySphere m) :
    polySphereRadialPoint m ρ q ∈ polyDomain m W := by
  have hr := polyRadius_polySphereRadialPoint (fun j => (hpos j).le) q
  refine ⟨fun j => ?_, ?_⟩
  · rw [hr]
    exact hpos j
  · rw [hr]
    exact hρ

/-- **The characterization on `Ω_W`** ([DSS92, II.2.3.3–2.3.4, pp. 237–239]), `m_j ≥ 1`,
`m ≥ 2`: for an open `W ⊆ (0, ∞)ᴺ` and an enumeration `e` of the orders, `f` is monogenic on
`Ω_W` iff it is a locally uniform limit on `Ω_W` of the partial sums over `n` of radial sums of
order `e(n)` with `C¹` coefficients satisfying (2.9) on `W`. -/
theorem smoothMonogenicOnNhd_polyDomain_iff (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
    {W : Set (Fin N → ℝ)} (hW : IsOpen W) (hpos : ∀ ρ ∈ W, ∀ j, 0 < ρ j)
    (e : ℕ ≃ (Fin N → ℕ))
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)} :
    SmoothMonogenicOnNhd f (polyDomain m W) ↔
      ∃ G : (n : ℕ) → (Fin N → Bool) → Fin (polySignDim m (e n)) → (Fin N → ℝ) → ℝ,
        (∀ n σ i, ContDiffOn ℝ 1 (G n σ i) (polySqRadiusSet W)) ∧
        (∀ n τ i, ∀ ρ ∈ W, (∀ l, 0 < ρ l) →
          polyaxialLaurentRadial m (e n)
            (fun σ r => (∏ l, r l ^ ((σ l).toNat + e n l)) * G n σ i (fun l => r l ^ 2)) τ ρ =
              0) ∧
        TendstoLocallyUniformlyOn
          (fun M => cliffordCoordinates (fun x => ∑ n ∈ Finset.range M,
            polyRadialSum m (e n) (G n) x))
          (cliffordCoordinates f) atTop (polyDomain m W) := by
  constructor
  · intro hfm
    have hU : IsOpen (polyDomain m W) := isOpen_polyDomain hW
    obtain ⟨hsm, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hfm
    exact ⟨fun n => polyComponentG hm f (e n),
      polyaxial_series_of_monogenic_polyDomain hm (by omega) hU
        (hsm.of_le (by exact_mod_cast le_top)) (fun x hx => hD hx) hW hpos
        (fun ρ hρ q => polySphereRadialPoint_mem_polyDomain hρ (hpos ρ hρ) q) e⟩
  · rintro ⟨G, hG, h29, hlim⟩
    exact polyaxial_series_smoothMonogenicOnNhd_polyDomain hm hn (fun n => e n) G hW hG h29
      hlim

/-- **The characterization on an invariant domain** ([DSS92, II.2.3, p. 235; II.2.3.3–2.3.4,
pp. 237–239]), `m_j ≥ 1`, `m ≥ 2`: for `Ω` open and invariant under `SO(m_1) × ⋯ × SO(m_N)`
(`O(1)` on blocks of size one), `W` its radii and an enumeration `e` of the orders, `f` is
monogenic on `Ω` off the block axes iff it is a locally uniform limit there of the partial sums
over `n` of radial sums of order `e(n)` with `C¹` coefficients satisfying (2.9) on `W`. -/
theorem smoothMonogenicOnNhd_invariant_iff (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩo : IsOpen Ω) (hΩ : PolyBlockInvariant m Ω)
    (e : ℕ ≃ (Fin N → ℕ))
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)} :
    SmoothMonogenicOnNhd f (Ω ∩ {x | ∀ j, 0 < polyRadius m x j}) ↔
      ∃ G : (n : ℕ) → (Fin N → Bool) → Fin (polySignDim m (e n)) → (Fin N → ℝ) → ℝ,
        (∀ n σ i, ContDiffOn ℝ 1 (G n σ i) (polySqRadiusSet (polyInvariantRadii m Ω))) ∧
        (∀ n τ i, ∀ ρ ∈ polyInvariantRadii m Ω, (∀ l, 0 < ρ l) →
          polyaxialLaurentRadial m (e n)
            (fun σ r => (∏ l, r l ^ ((σ l).toNat + e n l)) * G n σ i (fun l => r l ^ 2)) τ ρ =
              0) ∧
        TendstoLocallyUniformlyOn
          (fun M => cliffordCoordinates (fun x => ∑ n ∈ Finset.range M,
            polyRadialSum m (e n) (G n) x))
          (cliffordCoordinates f) atTop (Ω ∩ {x | ∀ j, 0 < polyRadius m x j}) := by
  rw [← polyDomain_polyInvariantRadii hΩ]
  exact smoothMonogenicOnNhd_polyDomain_iff hm hn (isOpen_polyInvariantRadii hm hΩo hΩ)
    (fun ρ hρ => hρ.1) e

end CliffordAnalysis
