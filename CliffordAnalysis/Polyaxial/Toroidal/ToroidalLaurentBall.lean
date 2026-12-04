/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentOrthant

/-!
# Toroidally monogenic functions on a ball from their Laurent families

[DSS92, II.2.4.3, (2.14), p. 242] states the toroidal Laurent equations at positive radii, off the
block axes. `smoothDirac_toroidalRadialSum_eq_zero_iff` (`Polyaxial/Toroidal/ToroidalLaurentVector.lean`)
shows that they characterize monogenicity of a toroidal radial sum off the axes. This file carries
the monogenicity across the axes, for building blocks `A_γ(r) = r^{|γ|} H_γ(r²)` whose coefficients
`H_γ` are `C¹` in `s = r²` on an open set, up to and across `s_j = 0`, and passes to infinitely
many orders by locally uniform convergence ([DSS92, II.0.2.2, Corollary 1, p. 149]). The proofs
are those of `Polyaxial/Toroidal/ToroidalLaurentOrthant.lean`, which needs the coefficients only on the
closed orthant.

* `continuousOn_polyaxialLaurentCoeffSmooth`, `eq_zero_of_forall_pos_eq_zero` — the Laurent
  coefficients `c_j(G)` of a `C¹` coefficient are continuous, and a function continuous on an
  open `U` vanishing at the points of `U` in the open orthant vanishes at the points of `U` in
  the closed orthant.
* `smoothDirac_sum_polyRadialSum_eq_zero_of_laurent_pos` — **across the axes**: for `C¹`
  coefficients `G_{k,σ,i}` on an open `U`, the Laurent systems at the points of `U` with all
  `s_j > 0` make `∑_{(k) ∈ K} ∑_σ x^σ ∑_i G_{k,σ,i}(r²) P_{k,i}` monogenic on all of
  `{x : r²(x) ∈ U}`, block axes included.
* `smoothDirac_toroidalRadialSum_eq_zero_of_toroidalLaurent`,
  `smoothDirac_toroidalRadialSum_eq_zero_on_ball` — **(2.14) at positive radii gives
  monogenicity on the ball**: for `m_j = 2`, finitely many orders and `H_{γ(σ, (k))}` valued in
  `M⁺_{(k)}` and `C¹` on an open `U` containing the squared radii of `B(0, R)`, (2.14) in
  `M⁺_{(k)}` at all positive radii with `r² ∈ U` makes the toroidal sum monogenic on `B(0, R)`.
* `cliffordContDiffOn_toroidalRadialSum` — the sums are `C^n` where the coefficients are.
* `toroidal_series_monogenic` — **all orders**: for orders `e(0), e(1), …` (an enumeration of
  ℕᴺ, or any sequence) whose blocks are `C²` on `U` and satisfy (2.14), a locally uniform limit `f`
  of the partial sums `∑_{n < M} ∑_σ x^σ H_{γ(σ, e(n))}(r²)` on `{x : r²(x) ∈ U}` is `C²` and
  monogenic there; `toroidal_series_monogenic_of_summable` — the same for the series summed in
  coordinates when the order sums are bounded on compact sets by a summable sequence.

## Deviations from the source

The source does not state this converse. The building blocks are read through their
coefficients in `s = r²`, `A_γ(r) = r^{|γ|} H_γ(r²)`: this encodes the parity
`A_γ(…, −r_j, …) = (−1)^{|γ_j|} A_γ(r)` (`polySignProfile_update_neg`) and the regularity at the
axes, both assumed through `H_γ` being `C¹` (`C²` for series) on an open set of squared radii
that contains the points with `s_j = 0`. Convergence of the series over the orders is assumed,
locally uniformly in coordinates or through summable bounds on compact sets, not derived from the
`H_γ`; the sup bounds of `Spherical/Polyaxial/PolySphereSupBound.lean` go the other way, bounding the
pieces of a given function.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-! ## Extension of the Laurent system to the closed orthant -/

/-- The Laurent coefficient `c_j(G)` of a `C¹` function `G` on an open `U` is continuous on `U`. -/
theorem continuousOn_polyaxialLaurentCoeffSmooth (m k : Fin N → ℕ) (j : Fin N) (b : Bool)
    {G : (Fin N → ℝ) → ℝ} {U : Set (Fin N → ℝ)} (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) :
    ContinuousOn (polyaxialLaurentCoeffSmooth m k j b G) U := by
  have hd : ContinuousOn (fun s => fderiv ℝ G s (Pi.single j 1)) U :=
    (hG.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  unfold polyaxialLaurentCoeffSmooth
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact continuousOn_const.mul hd
  · simp only [↓reduceIte]
    exact ((continuousOn_const.mul hG.continuousOn).add
      ((continuousOn_const.mul (continuous_apply j).continuousOn).mul hd)).neg

/-- A function continuous on an open `U` and vanishing at the points of `U` with all `s_j > 0`
vanishes at the points of `U` with all `s_j ≥ 0`: they are limits of `s + t(1, …, 1)`,
`t → 0⁺`. -/
theorem eq_zero_of_forall_pos_eq_zero {B : (Fin N → ℝ) → ℝ} {U : Set (Fin N → ℝ)}
    (hU : IsOpen U) (hB : ContinuousOn B U) (h0 : ∀ s ∈ U, (∀ j, 0 < s j) → B s = 0)
    {s : Fin N → ℝ} (hs : s ∈ U) (hs0 : ∀ j, 0 ≤ s j) : B s = 0 :=
  eq_zero_of_forall_pos_eq_zero_orthant hU (hB.mono Set.inter_subset_right) h0
    ⟨mem_polyOrthant.2 hs0, hs⟩

/-- **Monogenic across the axes** ([DSS92, II.2.3.4, (2.9), p. 239]): for coefficients
`G_{k,σ,i}` that are `C¹` on an open `U` of squared radii, if the Laurent system of every order
`(k) ∈ K` holds at the points of `U` with all `s_j > 0`, then
`∑_{(k) ∈ K} ∑_σ x^σ ∑_i G_{k,σ,i}(r²) P_{k,i}` is monogenic on all of `{x : r²(x) ∈ U}`,
the points on the block axes included. -/
theorem smoothDirac_sum_polyRadialSum_eq_zero_of_laurent_pos (K : Finset (Fin N → ℕ))
    (G : (k : Fin N → ℕ) → (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) (hG : ∀ k ∈ K, ∀ σ i, ContDiffOn ℝ 1 (G k σ i) U)
    (hL : ∀ k ∈ K, ∀ τ i, ∀ s ∈ U, (∀ j, 0 < s j) → ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
      polyaxialLaurentCoeffSmooth m k j (!τ j) (G k (blockFlip j τ) i) s = 0) :
    Set.EqOn (smoothDirac fun y => ∑ k ∈ K, polyRadialSum m k (G k) y) 0
      (polyBlockRadiusSq m ⁻¹' U) :=
  smoothDirac_sum_polyRadialSum_eq_zero_of_laurent_pos_orthant K G hU
    (fun k hk σ i => (hG k hk σ i).mono Set.inter_subset_right) hL

/-! ## Toroidal sums on the ball -/

attribute [local instance] blockMonogenicNormedAddCommGroup blockMonogenicNormedSpace

/-- **(2.14) at positive radii makes a toroidal sum monogenic across the axes**
([DSS92, II.2.4.3, (2.14), p. 242]): for blocks of size `m_j = 2`, finitely many orders `K` and
`H_{γ(σ, (k))}` valued in `M⁺_{(k)}` and `C¹` (in `M⁺_{(k)}`) on an open `U` of squared radii,
if the blocks `A_γ(r) = r^{|γ|} H_γ(r²)` satisfy (2.14) in `M⁺_{(k)}` at every `γ(τ, (k))`,
`(k) ∈ K`, and every `r` with `r_j > 0`, `r² ∈ U`, then the toroidal sum is monogenic on all of
`{x : r²(x) ∈ U}`. -/
theorem smoothDirac_toroidalRadialSum_eq_zero_of_toroidalLaurent (hm2 : ∀ j, m j = 2)
    (K : Finset (Fin N → ℕ)) (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m))
    {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    (hmem : ∀ k ∈ K, ∀ σ s, H (toroidalIndex σ k) s ∈ blockMonogenicSubmodule (polyBlock m) k)
    (hH : ∀ k ∈ K, ∀ σ,
      ContDiffOn ℝ 1 (fun s => polyMonogenicProj m k (H (toroidalIndex σ k) s)) U)
    (hL : ∀ k ∈ K, ∀ τ, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → (fun l => ρ l ^ 2) ∈ U →
        toroidalLaurentVec (fun γ r => polyMonogenicProj m k
          ((∏ l, r l ^ (γ l).natAbs) • H γ (fun l => r l ^ 2))) (toroidalIndex τ k) ρ = 0) :
    Set.EqOn (smoothDirac (toroidalRadialSum m K H)) 0 (polyBlockRadiusSq m ⁻¹' U) :=
  smoothDirac_toroidalRadialSum_eq_zero_of_toroidalLaurent_orthant hm2 K H hU hmem
    (fun k hk σ => (hH k hk σ).mono Set.inter_subset_right) hL

/-- **Toroidally monogenic on the ball from (2.14)** ([DSS92, II.2.4.3, (2.14), p. 242]): under
the hypotheses of `smoothDirac_toroidalRadialSum_eq_zero_of_toroidalLaurent`, if `U` contains
every `s` with `s_j ≥ 0` and `√(∑_j s_j) < R` (the squared radii of `B(0, R)`), the toroidal sum
is monogenic on `B(0, R)`. -/
theorem smoothDirac_toroidalRadialSum_eq_zero_on_ball (hm2 : ∀ j, m j = 2)
    (K : Finset (Fin N → ℕ)) (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m))
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {R : ℝ}
    (hUR : ∀ s : Fin N → ℝ, (∀ j, 0 ≤ s j) → Real.sqrt (∑ j, s j) < R → s ∈ U)
    (hmem : ∀ k ∈ K, ∀ σ s, H (toroidalIndex σ k) s ∈ blockMonogenicSubmodule (polyBlock m) k)
    (hH : ∀ k ∈ K, ∀ σ,
      ContDiffOn ℝ 1 (fun s => polyMonogenicProj m k (H (toroidalIndex σ k) s)) U)
    (hL : ∀ k ∈ K, ∀ τ, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → (fun l => ρ l ^ 2) ∈ U →
        toroidalLaurentVec (fun γ r => polyMonogenicProj m k
          ((∏ l, r l ^ (γ l).natAbs) • H γ (fun l => r l ^ 2))) (toroidalIndex τ k) ρ = 0) :
    Set.EqOn (smoothDirac (toroidalRadialSum m K H)) 0
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) :=
  smoothDirac_toroidalRadialSum_eq_zero_on_ball_orthant hm2 K H hU hUR hmem
    (fun k hk σ => (hH k hk σ).mono Set.inter_subset_right) hL

/-! ## All orders -/

/-- **A toroidal sum is `C^n` where its coefficients are**, in `M⁺_{(k)}`. -/
theorem cliffordContDiffOn_toroidalRadialSum (K : Finset (Fin N → ℕ)) {n : ℕ}
    (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m)) {U : Set (Fin N → ℝ)}
    (hmem : ∀ k ∈ K, ∀ σ s, H (toroidalIndex σ k) s ∈ blockMonogenicSubmodule (polyBlock m) k)
    (hH : ∀ k ∈ K, ∀ σ,
      ContDiffOn ℝ n (fun s => polyMonogenicProj m k (H (toroidalIndex σ k) s)) U) :
    CliffordContDiffOn n (toroidalRadialSum m K H) (polyBlockRadiusSq m ⁻¹' U) :=
  cliffordContDiffOn_toroidalRadialSum_orthant K H hmem fun k hk σ =>
    (hH k hk σ).mono Set.inter_subset_right

/-- **Toroidal Laurent series** ([DSS92, II.2.4.3, (2.14), p. 242; II.0.2.2, Corollary 1,
p. 149]): for blocks of size `m_j = 2`, a sequence of orders `e(0), e(1), …`, and `H_{γ(σ, e(n))}`
valued in `M⁺_{(e(n))}` and `C²` on an open `U` of squared radii, satisfying (2.14) in
`M⁺_{(e(n))}` at all positive radii with `r² ∈ U`: if the partial sums
`∑_{n < M} ∑_σ x^σ H_{γ(σ, e(n))}(r²)` converge locally uniformly on `{x : r²(x) ∈ U}` to `f`,
then `f` is `C²` and monogenic there. -/
theorem toroidal_series_monogenic (hm2 : ∀ j, m j = 2) (hn : 2 ≤ polyDim m)
    (e : ℕ → Fin N → ℕ) (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m))
    {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    (hmem : ∀ n σ s, H (toroidalIndex σ (e n)) s ∈ blockMonogenicSubmodule (polyBlock m) (e n))
    (hH : ∀ n σ,
      ContDiffOn ℝ 2 (fun s => polyMonogenicProj m (e n) (H (toroidalIndex σ (e n)) s)) U)
    (hL : ∀ n τ, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → (fun l => ρ l ^ 2) ∈ U →
        toroidalLaurentVec (fun γ r => polyMonogenicProj m (e n)
          ((∏ l, r l ^ (γ l).natAbs) • H γ (fun l => r l ^ 2))) (toroidalIndex τ (e n)) ρ = 0)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hlim : TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinatesL2
        (fun x => ∑ n ∈ Finset.range M, toroidalRadialSum m {e n} H x))
      (cliffordCoordinatesL2 f) atTop
      (euclideanSpaceEquiv (polyDim m) ⁻¹' (polyBlockRadiusSq m ⁻¹' U))) :
    CliffordContDiffOn 2 f (polyBlockRadiusSq m ⁻¹' U) ∧
      Set.EqOn (smoothDirac f) 0 (polyBlockRadiusSq m ⁻¹' U) :=
  toroidal_series_monogenic_orthant hm2 hn e H hU hmem
    (fun n σ => (hH n σ).mono Set.inter_subset_right) hL hlim

/-- **Toroidal Laurent series with summable bounds** (the Weierstrass test): under the hypotheses
of `toroidal_series_monogenic`, if on every compact subset of `{x : r²(x) ∈ U}` the coordinates of
the `n`-th order sum `∑_σ x^σ H_{γ(σ, e(n))}(r²)` are bounded by a summable `u_n`, then the series
`f = ∑_n ∑_σ x^σ H_{γ(σ, e(n))}(r²)`, summed in coordinates, is `C²` and monogenic on
`{x : r²(x) ∈ U}`. -/
theorem toroidal_series_monogenic_of_summable (hm2 : ∀ j, m j = 2) (hn : 2 ≤ polyDim m)
    (e : ℕ → Fin N → ℕ) (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m))
    {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    (hmem : ∀ n σ s, H (toroidalIndex σ (e n)) s ∈ blockMonogenicSubmodule (polyBlock m) (e n))
    (hH : ∀ n σ,
      ContDiffOn ℝ 2 (fun s => polyMonogenicProj m (e n) (H (toroidalIndex σ (e n)) s)) U)
    (hL : ∀ n τ, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → (fun l => ρ l ^ 2) ∈ U →
        toroidalLaurentVec (fun γ r => polyMonogenicProj m (e n)
          ((∏ l, r l ^ (γ l).natAbs) • H γ (fun l => r l ^ 2))) (toroidalIndex τ (e n)) ρ = 0)
    (hbound : ∀ C ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' (polyBlockRadiusSq m ⁻¹' U),
      IsCompact C → ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ v ∈ C,
        ‖cliffordCoordinatesL2 (toroidalRadialSum m {e n} H) v‖ ≤ u n) :
    CliffordContDiffOn 2 (fun x => (euclideanCliffordCoordinateEquiv (polyDim m)).symm
        (∑' n, cliffordCoordinates (toroidalRadialSum m {e n} H) x))
        (polyBlockRadiusSq m ⁻¹' U) ∧
      Set.EqOn (smoothDirac fun x => (euclideanCliffordCoordinateEquiv (polyDim m)).symm
        (∑' n, cliffordCoordinates (toroidalRadialSum m {e n} H) x)) 0
        (polyBlockRadiusSq m ⁻¹' U) := by
  have hΩ : IsOpen (euclideanSpaceEquiv (polyDim m) ⁻¹' (polyBlockRadiusSq m ⁻¹' U)) :=
    (hU.preimage continuous_polyBlockRadiusSq).preimage
      (euclideanSpaceEquiv (polyDim m)).continuous
  refine toroidal_series_monogenic hm2 hn e H hU hmem hH hL ?_
  have hsum : ∀ M, cliffordCoordinatesL2
      (fun x => ∑ n ∈ Finset.range M, toroidalRadialSum m {e n} H x) =
      fun v => ∑ n ∈ Finset.range M, cliffordCoordinatesL2 (toroidalRadialSum m {e n} H) v := by
    intro M
    funext v
    simp only [cliffordCoordinatesL2, cliffordCoordinates_finset_sum, Finset.sum_apply]
  have htsum : cliffordCoordinatesL2 (fun x => (euclideanCliffordCoordinateEquiv (polyDim m)).symm
      (∑' n, cliffordCoordinates (toroidalRadialSum m {e n} H) x)) =
      fun v => ∑' n, cliffordCoordinatesL2 (toroidalRadialSum m {e n} H) v := by
    funext v
    simp only [cliffordCoordinatesL2, cliffordCoordinates, LinearEquiv.apply_symm_apply]
  simp only [hsum, htsum]
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
  intro C hC hCc
  obtain ⟨u, hu, hbd⟩ := hbound C hC hCc
  exact tendstoUniformlyOn_tsum_nat hu fun n v hv => hbd n v hv

end CliffordAnalysis
