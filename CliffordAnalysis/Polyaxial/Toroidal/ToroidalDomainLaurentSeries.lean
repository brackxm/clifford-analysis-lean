/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.DomainLaurentSeries

/-!
# Toroidally monogenic functions on polyaxial and invariant domains as Laurent series

For blocks of size `m_j = 2`, `ℝ^{2N} = ℝ² × ⋯ × ℝ²`, `N ≥ 1`, this file restates the
characterization of `Polyaxial/DomainLaurentSeries.lean` through the toroidal Laurent
equations (2.14) of [DSS92, II.2.4.3, p. 242]: the monogenic functions on the region `Ω_W` of an
open set of radii `W ⊆ (0, ∞)ᴺ`, and on an open `SO(2) × ⋯ × SO(2)`-invariant `Ω` off the block
axes, are exactly the locally uniform limits of finite sums over the orders of radial sums
`∑_σ x^σ ∑_i H_{γ(σ, (k)),i}(r²) P_i` with `C¹` coefficients whose building blocks
`r^{|γ|} H_{γ,i}(r²)` satisfy (2.14). The ball about the origin is
`Polyaxial/Toroidal/ToroidalLaurentBallSeriesC1.lean`.

* `polyaxialLaurentRadial_eq_toroidalLaurent` — for blocks of size `2`, (2.9) for
  `r^{σ+k} H_{γ(σ,k)}(r²)` is (2.14) for `r^{|γ|} H_γ(r²)` at `γ(τ, k)`.
* `toroidal_series_smoothMonogenicOnNhd_polyDomain` — **the series converse on `Ω_W`**.
* `toroidal_series_of_monogenic_polyDomain` — **the forward direction**: the families
  `H_{n,γ,i} = G_{[γ < 0],i}` of the components `Π_{e(n)} f`.
* `smoothMonogenicOnNhd_polyDomain_iff_toroidal`, `smoothMonogenicOnNhd_invariant_iff_toroidal`
  — **the characterization** on `Ω_W` and on an open invariant `Ω` off the block axes.

## Deviations from the source

The source gives (2.14) for the pieces of a toroidally monogenic function and no converse; the
coefficients are read through bases `P_i` of the `M⁺_{(k)}`, the families are indexed by
`γ ∈ ℤᴺ` at each order of an enumeration, with `sgn 0 = 1`; the block axes are removed.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- **(2.9) is (2.14) for blocks of size `2`** ([DSS92, II.2.4.3, (2.14), p. 242]): with
`A^σ(r) = r^{σ+k} H_{γ(σ,k)}(r²)`, the left side of (2.9) at `τ` is the left side of (2.14) for
`A_γ(r) = r^{|γ|} H_γ(r²)` at `γ(τ, k)`. -/
theorem polyaxialLaurentRadial_eq_toroidalLaurent (hm2 : ∀ j, m j = 2) (k : Fin N → ℕ)
    (H : (Fin N → ℤ) → (Fin N → ℝ) → ℝ) (τ : Fin N → Bool) (ρ : Fin N → ℝ) :
    polyaxialLaurentRadial m k
        (fun σ r => (∏ l, r l ^ ((σ l).toNat + k l)) * H (toroidalIndex σ k) (fun l => r l ^ 2))
        τ ρ =
      toroidalLaurent (fun γ r => (∏ l, r l ^ (γ l).natAbs) * H γ (fun l => r l ^ 2))
        (toroidalIndex τ k) ρ := by
  have e : polyaxialLaurentRadial m k = polyaxialLaurentRadial (fun _ => 2) k := by
    rw [show m = fun _ => 2 from funext hm2]
  rw [e, ← polyaxialLaurentRadial_two_eq_toroidalLaurent]
  simp only [natAbs_toroidalIndex]

/-- The sign vector of `γ(σ, k)` is `σ`. -/
theorem decide_toroidalIndex_neg (σ : Fin N → Bool) (k : Fin N → ℕ) :
    (fun j => decide (toroidalIndex σ k j < 0)) = σ :=
  funext fun j => by simp [toroidalIndex_neg_iff]

/-- **Toroidal Laurent series on `Ω_W`** ([DSS92, II.2.4.3, (2.14), p. 242; II.0.2.2, Theorem 2
(i), p. 148]): for blocks of size `2`, `N ≥ 1`, an open `W` of radii, orders `e(0), e(1), …` and
families `H_{n,γ,i}` of class `C¹` on the squared radii of `W` whose building blocks
`r^{|γ|} H_{n,γ,i}(r²)` satisfy (2.14) at every `γ(τ, e(n))` and every point of `W` with positive
coordinates, a locally uniform limit `f` on `Ω_W` of the partial sums
`∑_{n < M} ∑_σ x^σ ∑_i H_{n,γ(σ,e(n)),i}(r²) P_i` is monogenic on `Ω_W`. -/
theorem toroidal_series_smoothMonogenicOnNhd_polyDomain (hm2 : ∀ j, m j = 2) (hN : 1 ≤ N)
    (e : ℕ → Fin N → ℕ)
    (H : (n : ℕ) → (Fin N → ℤ) → Fin (polySignDim m (e n)) → (Fin N → ℝ) → ℝ)
    {W : Set (Fin N → ℝ)} (hW : IsOpen W)
    (hH : ∀ n γ i, ContDiffOn ℝ 1 (H n γ i) (polySqRadiusSet W))
    (h214 : ∀ n τ i, ∀ ρ ∈ W, (∀ l, 0 < ρ l) →
      toroidalLaurent (fun γ r => (∏ l, r l ^ (γ l).natAbs) * H n γ i (fun l => r l ^ 2))
        (toroidalIndex τ (e n)) ρ = 0)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hlim : TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinates (fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (fun σ => H n (toroidalIndex σ (e n))) x))
      (cliffordCoordinates f) atTop (polyDomain m W)) :
    SmoothMonogenicOnNhd f (polyDomain m W) := by
  have hm : ∀ j, 0 < m j := fun j => by rw [hm2 j]; norm_num
  have hn : 2 ≤ polyDim m := by
    have h := polyDim_eq_sum m
    simp only [hm2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega
  refine polyaxial_series_smoothMonogenicOnNhd_polyDomain hm hn e
    (fun n σ => H n (toroidalIndex σ (e n))) hW (fun n σ i => hH n _ i)
    (fun n τ i ρ hρ hρ0 => ?_) hlim
  rw [polyaxialLaurentRadial_eq_toroidalLaurent hm2 (e n) (fun γ => H n γ i)]
  exact h214 n τ i ρ hρ hρ0

/-- **Toroidally monogenic functions on `Ω_W` are toroidal Laurent series** ([DSS92, II.2.4.3,
(2.14), p. 242]): for blocks of size `2`, `f` of class `C¹` and monogenic on an open set
containing the products of spheres of radii in an open `W ⊆ (0, ∞)ᴺ` and an enumeration `e` of
the orders, the families `H_{n,γ,i} = G_{[γ < 0],i}` of the components `Π_{e(n)} f` satisfy every
hypothesis of `toroidal_series_smoothMonogenicOnNhd_polyDomain`. -/
theorem toroidal_series_of_monogenic_polyDomain (hm2 : ∀ j, m j = 2) (hm : ∀ j, 0 < m j)
    (hd : 0 < polyDim m)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (hD : ∀ x ∈ U, smoothDirac f x = 0) {W : Set (Fin N → ℝ)} (hW : IsOpen W)
    (hpos : ∀ ρ ∈ W, ∀ j, 0 < ρ j) (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U)
    (e : ℕ ≃ (Fin N → ℕ)) :
    (∀ n (γ : Fin N → ℤ) i, ContDiffOn ℝ 1
      (polyComponentG hm f (e n) (fun j => decide (γ j < 0)) i) (polySqRadiusSet W)) ∧
    (∀ n τ i, ∀ ρ ∈ W, (∀ l, 0 < ρ l) →
      toroidalLaurent (fun γ r => (∏ l, r l ^ (γ l).natAbs) *
        polyComponentG hm f (e n) (fun j => decide (γ j < 0)) i (fun l => r l ^ 2))
        (toroidalIndex τ (e n)) ρ = 0) ∧
    TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinates (fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (fun σ => fun i => polyComponentG hm f (e n)
          (fun j => decide (toroidalIndex σ (e n) j < 0)) i) x))
      (cliffordCoordinates f) atTop (polyDomain m W) := by
  obtain ⟨hG, h29, hlim⟩ := polyaxial_series_of_monogenic_polyDomain hm hd hU hf hD hW hpos hS e
  simp only [decide_toroidalIndex_neg]
  refine ⟨fun n γ i => hG n _ i, fun n τ i ρ hρ hρ0 => ?_, hlim⟩
  rw [← polyaxialLaurentRadial_eq_toroidalLaurent hm2 (e n)
    (fun γ => polyComponentG hm f (e n) (fun j => decide (γ j < 0)) i)]
  simp only [decide_toroidalIndex_neg]
  exact h29 n τ i ρ hρ hρ0

/-- **The toroidal characterization on `Ω_W`** ([DSS92, II.2.4, p. 240; II.2.4.3, (2.14),
p. 242]): for blocks of size `2`, `N ≥ 1`, an open `W ⊆ (0, ∞)ᴺ` and an enumeration `e` of the
orders, `f` is monogenic on `Ω_W` iff it is a locally uniform limit on `Ω_W` of the partial sums
over `n` of toroidal radial sums of order `e(n)` with `C¹` families satisfying (2.14) on `W`. -/
theorem smoothMonogenicOnNhd_polyDomain_iff_toroidal (hm2 : ∀ j, m j = 2) (hN : 1 ≤ N)
    {W : Set (Fin N → ℝ)} (hW : IsOpen W) (hpos : ∀ ρ ∈ W, ∀ j, 0 < ρ j)
    (e : ℕ ≃ (Fin N → ℕ))
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)} :
    SmoothMonogenicOnNhd f (polyDomain m W) ↔
      ∃ H : (n : ℕ) → (Fin N → ℤ) → Fin (polySignDim m (e n)) → (Fin N → ℝ) → ℝ,
        (∀ n γ i, ContDiffOn ℝ 1 (H n γ i) (polySqRadiusSet W)) ∧
        (∀ n τ i, ∀ ρ ∈ W, (∀ l, 0 < ρ l) →
          toroidalLaurent (fun γ r => (∏ l, r l ^ (γ l).natAbs) * H n γ i (fun l => r l ^ 2))
            (toroidalIndex τ (e n)) ρ = 0) ∧
        TendstoLocallyUniformlyOn
          (fun M => cliffordCoordinates (fun x => ∑ n ∈ Finset.range M,
            polyRadialSum m (e n) (fun σ => H n (toroidalIndex σ (e n))) x))
          (cliffordCoordinates f) atTop (polyDomain m W) := by
  have hm : ∀ j, 0 < m j := fun j => by rw [hm2 j]; norm_num
  constructor
  · intro hfm
    have hU : IsOpen (polyDomain m W) := isOpen_polyDomain hW
    obtain ⟨hsm, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hfm
    have hd : 0 < polyDim m := by
      have h := polyDim_eq_sum m
      simp only [hm2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
      omega
    exact ⟨fun n γ => polyComponentG hm f (e n) (fun j => decide (γ j < 0)),
      toroidal_series_of_monogenic_polyDomain hm2 hm hd hU
        (hsm.of_le (by exact_mod_cast le_top)) (fun x hx => hD hx) hW hpos
        (fun ρ hρ q => polySphereRadialPoint_mem_polyDomain hρ (hpos ρ hρ) q) e⟩
  · rintro ⟨H, hH, h214, hlim⟩
    exact toroidal_series_smoothMonogenicOnNhd_polyDomain hm2 hN (fun n => e n) H hW hH h214
      hlim

/-- **The toroidal characterization on an invariant domain** ([DSS92, II.2.4, p. 240; II.2.4.3,
(2.14), p. 242]): for blocks of size `2`, `N ≥ 1`, `Ω` open and invariant under
`SO(2) × ⋯ × SO(2)`, `W` its radii and an enumeration `e` of the orders, `f` is monogenic on `Ω`
off the block axes iff it is a locally uniform limit there of the partial sums over `n` of
toroidal radial sums of order `e(n)` with `C¹` families satisfying (2.14) on `W`. -/
theorem smoothMonogenicOnNhd_invariant_iff_toroidal (hm2 : ∀ j, m j = 2) (hN : 1 ≤ N)
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩo : IsOpen Ω) (hΩ : PolyBlockInvariant m Ω)
    (e : ℕ ≃ (Fin N → ℕ))
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)} :
    SmoothMonogenicOnNhd f (Ω ∩ {x | ∀ j, 0 < polyRadius m x j}) ↔
      ∃ H : (n : ℕ) → (Fin N → ℤ) → Fin (polySignDim m (e n)) → (Fin N → ℝ) → ℝ,
        (∀ n γ i, ContDiffOn ℝ 1 (H n γ i) (polySqRadiusSet (polyInvariantRadii m Ω))) ∧
        (∀ n τ i, ∀ ρ ∈ polyInvariantRadii m Ω, (∀ l, 0 < ρ l) →
          toroidalLaurent (fun γ r => (∏ l, r l ^ (γ l).natAbs) * H n γ i (fun l => r l ^ 2))
            (toroidalIndex τ (e n)) ρ = 0) ∧
        TendstoLocallyUniformlyOn
          (fun M => cliffordCoordinates (fun x => ∑ n ∈ Finset.range M,
            polyRadialSum m (e n) (fun σ => H n (toroidalIndex σ (e n))) x))
          (cliffordCoordinates f) atTop (Ω ∩ {x | ∀ j, 0 < polyRadius m x j}) := by
  have hm : ∀ j, 0 < m j := fun j => by rw [hm2 j]; norm_num
  rw [← polyDomain_polyInvariantRadii hΩ]
  exact smoothMonogenicOnNhd_polyDomain_iff_toroidal hm2 hN
    (isOpen_polyInvariantRadii hm hΩo hΩ) (fun ρ hρ => hρ.1) e

end CliffordAnalysis
