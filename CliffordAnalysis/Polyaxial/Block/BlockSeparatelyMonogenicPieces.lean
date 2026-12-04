/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockSeparatelyMonogenic

/-!
# The system (3.4) for the pieces of a separately monogenic function on a ball

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, and `f` separately monogenic on an open
set containing `B(0, R)`, write `Π_{(k)} f = ∑_σ x^σ A^σ_{(k)}` (`polySignComponent`). Since
`∂_{x_j}` maps the pieces of sign `σ` to pieces of sign `σ ± e_j`
(`blockDirac_mem_polyaxialSignSpace`), the equation `∂_{x_j} Π_{(k)} f = 0` splits into one
equation per sign: `∂_{x_j}(x^σ A^σ_{(k)}) = 0` on `B(0, R)` for every `σ` and every `j` — the
system (3.4) of [DSS92, II.3.4.1, pp. 248–249], in the Cartesian form. In particular every piece
`x^σ A^σ_{(k)}` is separately monogenic on the ball. In the source's radial form
`∂_{x_j}(x^{σ ± e_j} A^{σ ± e_j}_{(k)})` is `±x^σ` times
`(∂_{r_j} + ((−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1))/r_j) A^{σ ± e_j}_{(k)}`
([DSS92, II.3.4.1, display before (3.4), p. 249]), so (3.4) reads

  `(∂_{r_j} + (1/r_j)((−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1))) A^{σ'}_{(k)} = 0`,
  `σ' = (σ_1, …, 1 − σ_j, …, σ_N)`.

* `polyaxialSignProjection_blockFlip_blockDirac` — for polynomials,
  `Π^{σ ± e_j}_{(k)} ∂_{x_j} = ∂_{x_j} Π^σ_{(k)}`.
* `blockDirac_polyaxialSignProjection_eq_zero` — if `∂_{x_j} P = 0`, then
  `∂_{x_j} Π^σ_{(k)} P = 0` for every `σ` and `(k)`.
* `smoothBlockDirac_polySignComponent_eq_zero` — **(3.4) on the ball**:
  `∂_{x_j}(x^σ A^σ_{(k)}) = 0` on `B(0, R)` for every `σ`, `(k)` and `j`.
* `polySignComponent_isPolyBlockSeparatelyMonogenicOn` — every piece `x^σ A^σ_{(k)}` is separately
  monogenic on `B(0, R)`.

## Deviations from the source

The source's (3.4) as printed on p. 249 reads `(−1)^{σ_j} k_j (1 − σ_j)(m_j − 1)` in the
coefficient of `1/r_j`; the display just above it, from which it is read off, has
`(−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1)`: a `+` dropped in print, corrected above. The equations are
proved in the Cartesian form `∂_{x_j}(x^σ A^σ_{(k)}) = 0`, polynomial in `x` and so valid on the
whole ball, block axes included; the radial form is singular on the axes `r_j = 0`, and its
polynomial version is `separatelyMonogenic_polyaxialSum_iff` (`Polynomial/PolyaxialLaurent.lean`).
The domain is a ball about the origin, and "separately monogenic" is read as in
`Polyaxial/Block/BlockSeparatelyMonogenic.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

section Polynomials

variable {n N : ℕ}

/-- **`∂_{x_j}` intertwines the sign projections**: `Π^{σ ± e_j}_{(k)} ∂_{x_j} f =
∂_{x_j} Π^σ_{(k)} f` for disjoint nonempty blocks — `∂_{x_j}` maps the sign space of `σ` into that
of `σ ± e_j` ([DSS92, II.2.3.4, p. 239]; `blockDirac_mem_polyaxialSignSpace`). -/
theorem polyaxialSignProjection_blockFlip_blockDirac {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N) (f : CliffordPolynomial n) :
    polyaxialSignProjection M (blockFlip j σ) k (blockDirac (M j) f) =
      blockDirac (M j) (polyaxialSignProjection M σ k f) := by
  induction f using polyaxialFischer_induction hdisj hne with
  | piece i s l P hP =>
      rw [polyaxialSignProjection_of_mem_polyaxialSignSpace hdisj hne _ k
        (blockDirac_mem_polyaxialSignSpace hdisj j
          (polyaxialFischerPiece_mem_polyaxialSignSpace M i s hP)),
        polyaxialSignProjection_piece hdisj hne σ k l i s hP]
      have hiff : (blockFlip j s, l) = (blockFlip j σ, k) ↔ (s, l) = (σ, k) := by
        simp only [Prod.mk.injEq, (blockFlip j).injective.eq_iff]
      simp only [hiff]
      split_ifs <;> simp
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]

/-- **The sign projections of a polynomial with `∂_{x_j} P = 0`**: `∂_{x_j} Π^σ_{(k)} P = 0` for
every `σ` and `(k)`, disjoint nonempty blocks. -/
theorem blockDirac_polyaxialSignProjection_eq_zero {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N) {P : CliffordPolynomial n}
    (hP : blockDirac (M j) P = 0) :
    blockDirac (M j) (polyaxialSignProjection M σ k P) = 0 := by
  rw [← polyaxialSignProjection_blockFlip_blockDirac hdisj hne, hP, map_zero]

end Polynomials

section Pieces

variable {N : ℕ} {m : Fin N → ℕ}

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω)
  (hf : IsPolyBlockSeparatelyMonogenicOn m f Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hB

/-- **The system (3.4) on the ball** ([DSS92, II.3.4.1, (3.4), pp. 248–249], in the Cartesian
form), `m_j ≥ 1`, `m ≥ 2`: for `f` separately monogenic on an open set containing `B(0, R)`,
`∂_{x_j}(x^σ A^σ_{(k)}) = 0` on `B(0, R)` for every `σ`, `(k)` and `j`. The partial sums
`∑_{d<L} Π^σ_{(k)} f_d` satisfy it (`blockDirac_polyaxialSignProjection_eq_zero`, the Taylor
polynomials being separately monogenic), and their first derivatives converge
(`tendsto_polySignComponent`). Read through `x^σ`, it is the source's
`(∂_{r_j} + (1/r_j)((−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1))) A^{σ ± e_j}_{(k)} = 0` for the flipped
sign, with the `+` the printed (3.4) drops. -/
theorem smoothBlockDirac_polySignComponent_eq_zero (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N)
    {x : EuclideanPoint (polyDim m)}
    (hx : (euclideanSpaceEquiv (polyDim m)).symm x ∈ ball 0 R) :
    smoothBlockDirac (polyBlock m j) (polySignComponent m f σ k) x = 0 := by
  have hR : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hx)
  have h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω := hB (mem_ball_self hR)
  have hT := tendsto_finsetSum (polyBlock m j) fun i _ =>
    tendsto_euclideanCliffordCoordinateEquiv_linearMap
      (LinearMap.mulLeft ℝ (euclideanCliffordGenerator i))
      ((tendsto_polySignComponent hm hn hΩ hf.1 hf.smoothDirac_eqOn_zero hB σ k hx).2 i)
  have hzero : ∀ L, blockDirac (polyBlock m j) (polyaxialSignProjection (polyBlock m) σ k
      (∑ d ∈ Finset.range L, taylorPolynomial f 0 d)) = 0 := fun L => by
    refine blockDirac_polyaxialSignProjection_eq_zero (polyBlock_disjoint m)
      (polyBlock_nonempty hm) σ k j ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      blockDirac_taylorPolynomial_polyBlock_eq_zero hn hΩ hf h0 j d
  simp only [← map_sum, ← smoothBlockDirac_apply_eq_sum,
    smoothBlockDirac_cliffordPolynomialRealize, hzero, map_zero, Pi.zero_apply] at hT
  apply (euclideanCliffordCoordinateEquiv (polyDim m)).injective
  rw [map_zero]
  exact tendsto_nhds_unique hT tendsto_const_nhds

/-- **Every piece `x^σ A^σ_{(k)}` of a separately monogenic function is separately monogenic** on
`B(0, R)` ([DSS92, II.3.4.1, pp. 248–249]), `m_j ≥ 1`, `m ≥ 2`: it is a locally uniform limit of
harmonic polynomials, hence `C²`, and `smoothBlockDirac_polySignComponent_eq_zero`. -/
theorem polySignComponent_isPolyBlockSeparatelyMonogenicOn (σ : Fin N → Bool)
    (k : Fin N → ℕ) :
    IsPolyBlockSeparatelyMonogenicOn m (polySignComponent m f σ k)
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) := by
  refine ⟨?_, fun j x hx => smoothBlockDirac_polySignComponent_eq_zero hm hn hΩ hf hB σ k j hx⟩
  rcases le_or_gt R 0 with hR | hR
  · intro x hx
    exact absurd (mem_ball_zero_iff.1 hx) (not_lt.2 (hR.trans (norm_nonneg _)))
  have h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω := hB (mem_ball_self hR)
  have hD := hf.smoothDirac_eqOn_zero
  have hharm : ∀ L, InnerProductSpace.HarmonicOnNhd
      (cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialSignProjection (polyBlock m) σ k
          (∑ d ∈ Finset.range L, taylorPolynomial f 0 d)))) (ball 0 R) := fun L => by
    refine (harmonicOnNhd_cliffordCoordinatesL2_realize ?_).mono (Set.subset_univ _)
    rw [← polyaxialSignProjection_polynomialLaplacian (polyBlock_disjoint m)
      (polyBlock_nonempty hm) polyBlock_cover, polynomialLaplacian_eq_zero_of_polynomialMonogenic
      (polynomialMonogenic_sum_taylorPolynomial hn hΩ hf.1 hD h0 L), map_zero]
  have hlim : TendstoLocallyUniformlyOn (fun L => cliffordCoordinatesL2
      (cliffordPolynomialRealize (polyDim m) (polyaxialSignProjection (polyBlock m) σ k
        (∑ d ∈ Finset.range L, taylorPolynomial f 0 d))))
      (cliffordCoordinatesL2 (polySignComponent m f σ k)) atTop (ball 0 R) :=
    (tendstoLocallyUniformlyOn_polySignComponent hm hn hΩ hf.1 hD hB σ k).congr fun L v _ => by
      simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  have hH := harmonicOnNhd_of_tendstoLocallyUniformlyOn_pi hn isOpen_ball
    (Eventually.of_forall hharm) hlim
  have hC : ContDiffOn ℝ 2 (cliffordCoordinatesL2 (polySignComponent m f σ k)) (ball 0 R) :=
    fun z hz => (hH z hz).1.contDiffWithinAt
  have hcomp : cliffordCoordinates (polySignComponent m f σ k) =
      cliffordCoordinatesL2 (polySignComponent m f σ k) ∘
        (euclideanSpaceEquiv (polyDim m)).symm := by
    funext x; simp [cliffordCoordinatesL2]
  change ContDiffOn ℝ 2 (cliffordCoordinates (polySignComponent m f σ k)) _
  rw [hcomp]
  exact hC.comp (euclideanSpaceEquiv (polyDim m)).symm.contDiff.contDiffOn fun _ hx => hx

end Pieces

end CliffordAnalysis
