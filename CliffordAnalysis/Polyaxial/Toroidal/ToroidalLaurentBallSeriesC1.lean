/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentBallSeries
public import CliffordAnalysis.Polyaxial.Block.BlockRadialSumC1
public import CliffordAnalysis.Harmonic.MonogenicLimitC1

/-!
# Toroidal Laurent series on a ball, without a `C²` hypothesis

`toroidal_series_monogenic_on_ball` (`Polyaxial/Toroidal/ToroidalLaurentBallSeries.lean`) assumes the radial
sum of every order to be `C²`. Radially regular coefficients already make each radial sum `C¹`
(`cliffordContDiffOn_one_polyRadialSum_of_radialRegular`), and a locally uniform limit of `C¹`
monogenic functions is monogenic (`smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1`, Morera's
theorem with spheres), so the hypothesis can be dropped ([DSS92, II.2.4.3, (2.14), p. 242;
II.0.2.2, Theorem 2 (i), p. 148]).

* `polyBlockRadiusSq_preimage_eq_ball` — `{x : √(∑_j r_j²) < R}` is the ball.
* `polyRadialSum_series_smoothMonogenicOnNhd` — a locally uniform limit on `B(0, R)` of sums of
  radial sums with radially regular coefficients, each monogenic, is monogenic.
* `toroidal_series_smoothMonogenicOnNhd` — **the series converse without `C²`**: for blocks of
  size 2, families radially regular, differentiable where all `s_j > 0`, satisfying (2.14) at
  positive radii, whose partial sums over the orders converge locally uniformly on `B(0, R)` to
  `f`: `f` is monogenic (smooth, `D f = 0`) on `B(0, R)`.

With `toroidal_series_of_monogenic` this characterizes the monogenic functions on `B(0, R)`, for
blocks of size 2, as the locally uniformly convergent toroidal Laurent series of radially regular
families satisfying (2.14).

## Deviations from the source

The source does not state the converse; the families are read through bases `P_i` of the
`M⁺_{(k)}`, and the regularity is `RadialRegular` with differentiability at positive radii.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- `{x : √(∑_j r_j(x)²) < R}` is the ball. -/
theorem polyBlockRadiusSq_preimage_eq_ball (R : ℝ) :
    polyBlockRadiusSq m ⁻¹' {s : Fin N → ℝ | Real.sqrt (∑ j, s j) < R} =
      (euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_ball_zero_iff,
    norm_symm_eq_sqrt_sum_polyBlockRadiusSq]

/-- **A locally uniform limit of radial sums monogenic on a ball** ([DSS92, II.0.2.2, Theorem 2
(i), p. 148]): for orders `e(0), e(1), …` and coefficients `G_{n,σ,i}` radially regular on
`{s ≥ 0, √(∑_j s_j) < R}` whose radial sums `∑_σ x^σ ∑_i G_{n,σ,i}(r²) P_i` are monogenic on
`B(0, R)`, a locally uniform limit `f` on `B(0, R)` of their partial sums is monogenic there: each
radial sum is `C¹` (`cliffordContDiffOn_one_polyRadialSum_of_radialRegular`), and Morera's theorem
with spheres (`smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1`). -/
theorem polyRadialSum_series_smoothMonogenicOnNhd (hn : 2 ≤ polyDim m) (e : ℕ → Fin N → ℕ)
    (G : (n : ℕ) → (Fin N → Bool) → Fin (polySignDim m (e n)) → (Fin N → ℝ) → ℝ)
    (DG : (n : ℕ) → (Fin N → Bool) → Fin (polySignDim m (e n)) → Fin N → (Fin N → ℝ) → ℝ)
    {R : ℝ}
    (hreg : ∀ n σ i, RadialRegular (G n σ i) (DG n σ i) {s | Real.sqrt (∑ j, s j) < R})
    (hD : ∀ n, Set.EqOn (smoothDirac (polyRadialSum m (e n) (G n))) 0
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R))
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hlim : TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinatesL2 (fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (G n) x))
      (cliffordCoordinatesL2 f) atTop (ball 0 R)) :
    SmoothMonogenicOnNhd f ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) := by
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : Set (EuclideanPoint (polyDim m)),
      Ω = (euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R := ⟨_, rfl⟩
  rw [← hΩdef] at hD ⊢
  have hΩ : IsOpen Ω := by
    rw [hΩdef]; exact isOpen_ball.preimage (euclideanSpaceEquiv (polyDim m)).symm.continuous
  have hU : IsOpen {s : Fin N → ℝ | Real.sqrt (∑ j, s j) < R} :=
    isOpen_lt (by fun_prop) continuous_const
  have hC1 : ∀ n, CliffordContDiffOn 1 (polyRadialSum m (e n) (G n)) Ω := fun n => by
    have h := cliffordContDiffOn_one_polyRadialSum_of_radialRegular (e n) (G n) (DG n) hU
      (hreg n)
    rwa [polyBlockRadiusSq_preimage_eq_ball, ← hΩdef] at h
  have hS : ∀ M, CliffordContDiffOn 1 (fun x => ∑ n ∈ Finset.range M,
      polyRadialSum m (e n) (G n) x) Ω ∧
      Set.EqOn (smoothDirac fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (G n) x) 0 Ω := fun M =>
    ⟨CliffordContDiffOn.finset_sum fun n _ => hC1 n, fun x hx => by
      rw [smoothDirac_finset_sum_apply _ hΩ (fun n _ => hC1 n) hx]
      simp [hD _ hx]⟩
  have hmaps : MapsTo (euclideanSpaceEquiv (polyDim m)).symm Ω (ball 0 R) := fun x hx => by
    rw [hΩdef] at hx; exact hx
  have hlim' := hlim.comp (euclideanSpaceEquiv (polyDim m)).symm hmaps
    (euclideanSpaceEquiv (polyDim m)).symm.continuous.continuousOn
  have hcomp : ∀ F : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m),
      cliffordCoordinatesL2 F ∘ (euclideanSpaceEquiv (polyDim m)).symm = cliffordCoordinates F :=
    fun F => funext fun x => by simp [cliffordCoordinatesL2]
  simp only [hcomp] at hlim'
  exact smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1 hn hΩ hS hlim'

/-- **Toroidal Laurent series on a ball, without `C²`** ([DSS92, II.2.4.3, (2.14), p. 242;
II.0.2.2, Theorem 2 (i), p. 148]): for blocks of size `m_j = 2`, orders `e(0), e(1), …` and
families `H_{n,γ,i}` with partial derivatives `D_j H_{n,γ,i}` radially regular on
`{s ≥ 0, √(∑_j s_j) < R}`, differentiable with derivative `(D_j H_{n,γ,i})_j` where all `s_j > 0`,
and satisfying (2.14) at positive radii: if the partial sums
`∑_{n < M} ∑_σ x^σ ∑_i H_{n,γ(σ,e(n)),i}(r²) P_i` converge locally uniformly on `B(0, R)` to `f`,
then `f` is monogenic on `B(0, R)`. -/
theorem toroidal_series_smoothMonogenicOnNhd (hm2 : ∀ j, m j = 2) (hn : 2 ≤ polyDim m)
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
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hlim : TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinatesL2 (fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (fun σ => H n (toroidalIndex σ (e n))) x))
      (cliffordCoordinatesL2 f) atTop (ball 0 R)) :
    SmoothMonogenicOnNhd f ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) :=
  polyRadialSum_series_smoothMonogenicOnNhd hn e (fun n σ => H n (toroidalIndex σ (e n)))
    (fun n σ => DH n (toroidalIndex σ (e n))) (fun n _ i => hreg n _ i)
    (fun n => (smoothDirac_polyRadialSum_eq_zero_on_ball_iff_toroidalLaurent hm2 (e n) (H n)
      (DH n) (hreg n) (hdiff n)).2 (h214 n)) hlim

end CliffordAnalysis
