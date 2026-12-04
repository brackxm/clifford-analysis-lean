/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialSumAxes

/-!
# Toroidal Laurent series on a ball

For blocks of size `m_j = 2`, `Polyaxial/Toroidal/ToroidalLaurentBallCharacterization.lean` shows that a
radially regular family satisfying the toroidal Laurent equations (2.14) of
[DSS92, II.2.4.3, p. 242] at positive radii has a radial sum monogenic on the whole ball. This
file sums over the orders: a locally uniform limit of finite sums of such radial sums, each
`C²` on the ball, is monogenic on the ball ([DSS92, II.0.2.2, Corollary 1, p. 149]); and for a
monogenic `f` the radial sums of its own families are `C²` on the ball, being the pieces
`Π_{(k)} f` (`cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries`).

* `toroidal_series_monogenic_on_ball` — **the series converse**: for orders `e(0), e(1), …`,
  families `H_{n,γ,i}` radially regular with partial derivatives `D_j H_{n,γ,i}`, differentiable
  where all `s_j > 0`, satisfying (2.14) at positive radii, with radial sums `C²` on `B(0, R)`, a
  locally uniform limit `f` on `B(0, R)` of the partial sums over `n` is `C²` and monogenic there.
* `tendstoLocallyUniformlyOn_sum_polyRadialSum_polySignRadialSeries`,
  `toroidal_series_of_monogenic` — **conversely**, a monogenic `f` is such a series: its families
  satisfy all the hypotheses and their partial sums tend to `f` locally uniformly on the ball.
* `cliffordContDiffOn_polyRadialSum_polySignRadialSeries` — for `f` monogenic near `B(0, R)` the
  radial sum of its radial coefficients `G̃` of every order is `C²` on `B(0, R)`.

## Deviations from the source

The source states the Laurent equations for a given monogenic function and does not state a
converse. The `C²` regularity of each order's radial sum is a hypothesis of the converse; it is
proved for the families of a monogenic function, whose radial sums are its pieces `Π_{(k)} f`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- **Toroidal Laurent series on a ball** ([DSS92, II.2.4.3, (2.14), p. 242; II.0.2.2,
Corollary 1, p. 149]): for blocks of size `m_j = 2`, orders `e(0), e(1), …`, and families
`H_{n,γ,i}` with partial derivatives `D_j H_{n,γ,i}` that are radially regular on
`{s ≥ 0, √(∑_j s_j) < R}`, differentiable with derivative `(D_j H_{n,γ,i})_j` where all `s_j > 0`,
satisfy (2.14) at positive radii, and have radial sums `C²` on `B(0, R)`: if the partial sums
`∑_{n < M} ∑_σ x^σ ∑_i H_{n,γ(σ,e(n)),i}(r²) P_i` converge locally uniformly on `B(0, R)` to `f`,
then `f` is `C²` and monogenic on `B(0, R)`. -/
theorem toroidal_series_monogenic_on_ball (hm2 : ∀ j, m j = 2) (hn : 2 ≤ polyDim m)
    (e : ℕ → Fin N → ℕ)
    (H : (n : ℕ) → (Fin N → ℤ) → Fin (polySignDim m (e n)) → (Fin N → ℝ) → ℝ)
    (DH : (n : ℕ) → (Fin N → ℤ) → Fin (polySignDim m (e n)) → Fin N → (Fin N → ℝ) → ℝ)
    {R : ℝ}
    (hreg : ∀ n γ i, RadialRegular (H n γ i) (DH n γ i) {s | Real.sqrt (∑ j, s j) < R})
    (hdiff : ∀ n γ i, ∀ s ∈ polyRadialDomain N R,
      HasFDerivAt (H n γ i) (radialDerivCLM (DH n γ i) s) s)
    (h214 : ∀ n τ i, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → Real.sqrt (∑ l, ρ l ^ 2) < R →
      toroidalLaurent (fun γ r => (∏ l, r l ^ (γ l).natAbs) * H n γ i (fun l => r l ^ 2))
        (toroidalIndex τ (e n)) ρ = 0)
    (hC2 : ∀ n, CliffordContDiffOn 2
      (polyRadialSum m (e n) fun σ => H n (toroidalIndex σ (e n)))
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R))
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hlim : TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinatesL2 (fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (fun σ => H n (toroidalIndex σ (e n))) x))
      (cliffordCoordinatesL2 f) atTop (ball 0 R)) :
    CliffordContDiffOn 2 f ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) ∧
      Set.EqOn (smoothDirac f) 0 ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) := by
  have hΩ : IsOpen ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) :=
    isOpen_ball.preimage (euclideanSpaceEquiv (polyDim m)).symm.continuous
  have hpre : euclideanSpaceEquiv (polyDim m) ⁻¹'
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) = ball 0 R := by
    ext v; simp
  refine (smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum hn hΩ (fun n => ⟨hC2 n, ?_⟩)
    (by rw [hpre]; exact hlim)).1
  exact (smoothDirac_polyRadialSum_eq_zero_on_ball_iff_toroidalLaurent hm2 (e n) (H n) (DH n)
    (hreg n) (hdiff n)).2 (h214 n)

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The radial sums of a monogenic function are `C²` on the ball**: for every order `(k)`,
`∑_σ x^σ ∑_i G̃_{σ,i}(r²) P_i = Π_{(k)} f` on `B(0, R)`, which is `C²` there. -/
theorem cliffordContDiffOn_polyRadialSum_polySignRadialSeries (k : Fin N → ℕ) :
    CliffordContDiffOn 2 (polyRadialSum m k fun σ i => polySignRadialSeries m f σ k i)
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) := by
  refine (polyBlockComponent_monogenic hm hn hΩ hf hD hB k).1.congr fun x hx => ?_
  have h := cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries hm hn hΩ hf hD hB k
    (v := (euclideanSpaceEquiv (polyDim m)).symm x) hx
  simpa [cliffordCoordinatesL2] using h

/-- **The partial sums over the orders converge locally uniformly on the ball**: for an
enumeration `e` of the orders, `∑_{n < M} ∑_σ x^σ ∑_i G̃_{σ,i}(r²) P_i` (order `e(n)`) tends to
`f` locally uniformly on `B(0, R)`, in coordinates. -/
theorem tendstoLocallyUniformlyOn_sum_polyRadialSum_polySignRadialSeries
    (e : ℕ ≃ (Fin N → ℕ)) :
    TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinatesL2 (fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (fun σ i => polySignRadialSeries m f σ (e n) i) x))
      (cliffordCoordinatesL2 f) atTop (ball 0 R) := by
  classical
  have hF := tendstoLocallyUniformlyOn_sum_polyBlockComponent hm hn hΩ hf hD hB
  have hidx : Tendsto (fun M => (Finset.range M).image e) atTop atTop :=
    (tendsto_finset_image_atTop_atTop (i := e.symm) (j := e)
      (fun k => e.apply_symm_apply k)).comp tendsto_finset_range
  have hcomp : TendstoLocallyUniformlyOn (fun M v =>
      ∑ k ∈ (Finset.range M).image e, cliffordCoordinatesL2 (polyBlockComponent m f k) v)
      (cliffordCoordinatesL2 f) atTop (ball 0 R) := fun u hu x hx => by
    obtain ⟨t, ht, h⟩ := hF u hu x hx
    exact ⟨t, ht, hidx.eventually h⟩
  refine hcomp.congr fun M v hv => ?_
  simp only
  rw [Finset.sum_image fun a _ b _ h => e.injective h]
  have hsum : cliffordCoordinatesL2 (fun x => ∑ n ∈ Finset.range M,
      polyRadialSum m (e n) (fun σ i => polySignRadialSeries m f σ (e n) i) x) v =
      ∑ n ∈ Finset.range M, cliffordCoordinatesL2
        (polyRadialSum m (e n) fun σ i => polySignRadialSeries m f σ (e n) i) v := by
    simp only [cliffordCoordinatesL2, cliffordCoordinates_finset_sum, Finset.sum_apply]
  rw [hsum]
  exact Finset.sum_congr rfl fun n _ =>
    (cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries hm hn hΩ hf hD hB (e n) hv).symm

/-- **Monogenic functions on the ball are toroidal Laurent series** ([DSS92, II.2.4.3, (2.14),
p. 242]): for blocks of size `m_j = 2`, `f` monogenic near `B(0, R)` and an enumeration `e` of
the orders, the families `H_{n,γ,i} = G̃_{[γ<0],i}` of order `e(n)` of `f` satisfy every
hypothesis of `toroidal_series_monogenic_on_ball`: radially regular, differentiable at positive
radii, (2.14) at positive radii, radial sums `C²` on the ball, and partial sums tending to `f`
locally uniformly on the ball. -/
theorem toroidal_series_of_monogenic (hm2 : ∀ j, m j = 2) (e : ℕ ≃ (Fin N → ℕ)) :
    (∀ n (γ : Fin N → ℤ) i, RadialRegular
      (polySignRadialSeries m f (fun j => decide (γ j < 0)) (e n) i)
      (polySignRadialSeriesDeriv m f (fun j => decide (γ j < 0)) (e n) i)
      {s | Real.sqrt (∑ j, s j) < R}) ∧
    (∀ n (γ : Fin N → ℤ) i, ∀ s ∈ polyRadialDomain N R,
      HasFDerivAt (polySignRadialSeries m f (fun j => decide (γ j < 0)) (e n) i)
        (radialDerivCLM (polySignRadialSeriesDeriv m f (fun j => decide (γ j < 0)) (e n) i) s)
        s) ∧
    (∀ n τ i, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → Real.sqrt (∑ l, ρ l ^ 2) < R →
      toroidalLaurent (fun γ r => (∏ l, r l ^ (γ l).natAbs) *
        polySignRadialSeries m f (fun j => decide (γ j < 0)) (e n) i (fun l => r l ^ 2))
        (toroidalIndex τ (e n)) ρ = 0) ∧
    (∀ n, CliffordContDiffOn 2 (polyRadialSum m (e n) fun σ =>
        fun i => polySignRadialSeries m f (fun j => decide (toroidalIndex σ (e n) j < 0)) (e n) i)
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R)) ∧
    TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinatesL2 (fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (fun σ i =>
          polySignRadialSeries m f (fun j => decide (toroidalIndex σ (e n) j < 0)) (e n) i) x))
      (cliffordCoordinatesL2 f) atTop (ball 0 R) := by
  have hsgn : ∀ (k : Fin N → ℕ) (σ : Fin N → Bool),
      (fun j => decide (toroidalIndex σ k j < 0)) = σ := fun k σ =>
    funext fun j => by simp [toroidalIndex_neg_iff]
  refine ⟨fun n γ i => (toroidal_characterization hm hn hΩ hf hD hB hm2 (e n)).1 γ i,
    fun n γ i => (toroidal_characterization hm hn hΩ hf hD hB hm2 (e n)).2.1 γ i,
    fun n => (toroidal_characterization hm hn hΩ hf hD hB hm2 (e n)).2.2.2.1, fun n => ?_, ?_⟩
  · simp only [hsgn]
    exact cliffordContDiffOn_polyRadialSum_polySignRadialSeries hm hn hΩ hf hD hB (e n)
  · simp only [hsgn]
    exact tendstoLocallyUniformlyOn_sum_polyRadialSum_polySignRadialSeries hm hn hΩ hf hD hB e

end Expansion

end CliffordAnalysis
