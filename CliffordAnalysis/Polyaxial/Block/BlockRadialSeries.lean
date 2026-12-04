/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockLaurentRadial

/-!
# The radial coefficients of a monogenic function as series of polynomials

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, and `f` monogenic near `B(0, R)`,
[DSS92, II.2.3.4, p. 239] writes the piece `x^σ A^σ_{(k)}` of `Π_{(k)} f` as
`x^σ ∑_i G_{σ,i}(r²) P_i` with radial coefficients `G_{σ,i}` (`polySignRadialCoeff`,
`Polyaxial/Block/BlockLaurentRadial.lean`, defined at positive radii). This file shows that the piece is
built degree by degree from polynomials: each `Π^σ_{(k)} f_d`, `f_d` the Taylor polynomials of
`f` at `0`, is `x^σ ∑_i G_{d,i}(r²) P_i` with real polynomials `G_{d,i}`, and the profiles and
radial coefficients are the sums of the series of these polynomials.

* `eval_blockRadial_polyBlock` — `G(r_1², …, r_N²)` evaluated through `blockRadial`.
* `exists_eq_sum_polySignPoly` — **every element of the sign space is radial**: an element of
  `polyaxialSignSpace` (the `r^{2i} x^σ P`, `P ∈ M⁺_{(k)}`) is `∑_i G_i(r²) x^σ P_i` with real
  polynomials `G_i`.
* `polySignTaylorCoeff`, `polySignTaylorTerm`, `polyaxialSignProjection_taylorPolynomial_eq_sum`
  — **the polynomial radial coefficients** `G_{d,i}` of `Π^σ_{(k)} f_d = ∑_i G_{d,i}(r²) x^σ P_i`.
* `cliffordPolynomialRealize_polyaxialSignProjection_taylorPolynomial` — on the product of spheres
  of radii `ρ`, `Π^σ_{(k)} f_d = ω^σ ∑_i ρ^{σ+k} G_{d,i}(ρ²) P_i(ω)`; `polySignFrameCoord` is the
  frame at one point of `S`, as a continuous linear map.
* `polySignProfile_eq_tsum` — **the profiles are the series** `A_{σ,i}(ρ) =
  ∑_d ρ^{σ+k} G_{d,i}(ρ²)` at every `ρ` with `√(∑_j ρ_j²) < R`, the block axes included; the
  series converges (`summable_polySignTaylorTerm`).
* `polySignRadialCoeff_eq_tsum` — **the radial coefficients are power series of polynomials**:
  `G_{σ,i}(s) = ∑_d G_{d,i}(s)` at every `s` with `s_j > 0`, `√(∑_j s_j) < R`.

## Deviations from the source

The source reads `A^σ_{(k)}` through `L₂` on products of spheres and does not expand the radial
coefficients; here they are summed degree by degree from the Taylor polynomials at `0`. The series
`∑_d G_{d,i}(s)` is shown to converge at `s` in the open orthant only, where it is the radial
coefficient; its convergence and continuity at `s_j = 0` are
`Polyaxial/Block/BlockRadialCoefficientBound.lean`, its regularity there
`Polyaxial/Block/BlockRadialCoefficientRegular.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- `G(r²)` through `blockRadial`: `eval_x (G(r_{M_1}², …, r_{M_N}²)) = G(r_1(x)², …, r_N(x)²)`. -/
theorem eval_blockRadial_polyBlock (G : MvPolynomial (Fin N) ℝ) (x : EuclideanPoint (polyDim m)) :
    MvPolynomial.eval x (blockRadial (polyBlock m) G) =
      MvPolynomial.eval (polyBlockRadiusSq m x) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [blockRadial]
  | add p q hp hq => simp only [blockRadial, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p j hp =>
    simp only [blockRadial, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at hp ⊢
    rw [hp, eval_blockRadiusSq_polyBlock]

/-- **Every element of the sign space is radial**: an element of `polyaxialSignSpace`, the span
of the `r^{2i} x^σ P`, `P ∈ M⁺_{(k)}`, is `∑_i G_i(r²) x^σ P_i` with real polynomials `G_i`. -/
theorem exists_eq_sum_polySignPoly (σ : Fin N → Bool) (k : Fin N → ℕ)
    {Q : CliffordPolynomial (polyDim m)} (hQ : Q ∈ polyaxialSignSpace (polyBlock m) σ k) :
    ∃ G : Fin (polySignDim m k) → MvPolynomial (Fin N) ℝ,
      Q = ∑ i, polynomialScalarMul (blockRadial (polyBlock m) (G i)) (polySignPoly m σ k i) := by
  refine Submodule.iSup_induction _ (motive := fun Q => ∃ G : Fin (polySignDim m k) →
    MvPolynomial (Fin N) ℝ, Q = ∑ i, polynomialScalarMul (blockRadial (polyBlock m) (G i))
      (polySignPoly m σ k i)) hQ ?_ ?_ ?_
  · intro a Q hQ
    obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
    obtain ⟨P', hP'⟩ : ∃ P' : blockMonogenicSubmodule (polyBlock m) k,
        (P' : CliffordPolynomial (polyDim m)) = P := ⟨⟨P, hP⟩, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = (polySignBasis m k).equivFun P' := ⟨_, rfl⟩
    have hPsum : P = ∑ i, c i • (polySignBasis m k i : CliffordPolynomial (polyDim m)) := by
      rw [← hP', hc]
      conv_lhs => rw [← (polySignBasis m k).sum_equivFun P']
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    refine ⟨fun i => c i • MvPolynomial.monomial a 1, ?_⟩
    rw [hPsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, polyaxialFischerPiece_apply, blockRadial, polynomialScalarMul_smul,
      polySignPoly]
  · exact ⟨0, by simp [blockRadial, polynomialScalarMul_zero]⟩
  · intro Q Q' hQ hQ'
    obtain ⟨G, rfl⟩ := hQ
    obtain ⟨G', rfl⟩ := hQ'
    refine ⟨G + G', ?_⟩
    simp only [Pi.add_apply, blockRadial, map_add, polynomialScalarMul_add,
      Finset.sum_add_distrib]

open Classical in
/-- **The polynomial radial coefficients of `Π^σ_{(k)} f_d`**: real polynomials `G_{d,i}` with
`Π^σ_{(k)} f_d = ∑_i G_{d,i}(r²) x^σ P_i` (`0` if there are none, which does not happen for
`m_j ≥ 1`). -/
def polySignTaylorCoeff (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (d : ℕ) : Fin (polySignDim m k) → MvPolynomial (Fin N) ℝ :=
  if h : ∃ G : Fin (polySignDim m k) → MvPolynomial (Fin N) ℝ,
      polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d) =
        ∑ i, polynomialScalarMul (blockRadial (polyBlock m) (G i)) (polySignPoly m σ k i)
  then h.choose else 0

/-- **`Π^σ_{(k)} f_d = ∑_i G_{d,i}(r²) x^σ P_i`**, `m_j ≥ 1`. -/
theorem polyaxialSignProjection_taylorPolynomial_eq_sum (hm : ∀ j, 0 < m j)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (d : ℕ) :
    polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d) =
      ∑ i, polynomialScalarMul (blockRadial (polyBlock m) (polySignTaylorCoeff m f σ k d i))
        (polySignPoly m σ k i) := by
  have h := exists_eq_sum_polySignPoly σ k (polyaxialSignProjection_mem_polyaxialSignSpace
    (polyBlock_disjoint m) (polyBlock_nonempty hm) σ k (taylorPolynomial f 0 d))
  simp only [polySignTaylorCoeff, h, ↓reduceDIte]
  exact h.choose_spec

/-- The term `ρ^{σ+k} G_{d,i}(ρ²)` of the profile series. -/
def polySignTaylorTerm (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (ρ : Fin N → ℝ) (d : ℕ) : Fin (polySignDim m k) → ℝ :=
  fun i => (∏ j, ρ j ^ (k j + (σ j).toNat)) *
    MvPolynomial.eval (fun j => ρ j ^ 2) (polySignTaylorCoeff m f σ k d i)

/-- **`Π^σ_{(k)} f_d` on the product of spheres of radii `ρ`** is the frame of
`(ρ^{σ+k} G_{d,i}(ρ²))_i`: `ω^σ ∑_i ρ^{σ+k} G_{d,i}(ρ²) P_i(ω)`. -/
theorem cliffordPolynomialRealize_polyaxialSignProjection_taylorPolynomial (hm : ∀ j, 0 < m j)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (d : ℕ) (ρ : Fin N → ℝ) (q : PolySphere m) :
    cliffordPolynomialRealize (polyDim m)
        (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d))
        (polySphereRadialPoint m ρ q) =
      polySignFrame m σ k (polySignTaylorTerm m f σ k ρ d) q := by
  rw [polyaxialSignProjection_taylorPolynomial_eq_sum hm, polySignFrame_apply_eq_sum, map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordPolynomialRealize_polynomialScalarMul, eval_blockRadial_polyBlock,
    cliffordPolynomialRealize_polySphereRadialPoint (blockEuler_polySignPoly σ k i), smul_smul,
    polySignTaylorTerm]
  congr 1
  have hs : polyBlockRadiusSq m (polySphereRadialPoint m ρ q) = fun j => ρ j ^ 2 :=
    funext fun j => polyBlockRadiusSq_polySphereRadialPoint ρ q j
  rw [hs, mul_comm]

/-- The coordinates of the frame at one point `q` of `S`, `c ↦ ω^σ ∑_i c_i P_i(q)`, a continuous
linear map. -/
def polySignFrameCoord (m : Fin N → ℕ) (σ : Fin N → Bool) (k : Fin N → ℕ) (q : PolySphere m) :
    (Fin (polySignDim m k) → ℝ) →L[ℝ] EuclideanCliffordCoordinates (polyDim m) :=
  LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv (polyDim m)).toLinearMap ∘ₗ
    (LinearMap.proj q ∘ₗ polySignFrame m σ k))

theorem polySignFrameCoord_apply (σ : Fin N → Bool) (k : Fin N → ℕ) (q : PolySphere m)
    (c : Fin (polySignDim m k) → ℝ) :
    polySignFrameCoord m σ k q c =
      euclideanCliffordCoordinateEquiv (polyDim m) (polySignFrame m σ k c q) := rfl

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- The series `∑_d Π^σ_{(k)} f_d` converges at every point of `B(0, R)`, in coordinates. -/
theorem summable_cliffordCoordinatesL2_polyaxialSignProjection (σ : Fin N → Bool)
    (k : Fin N → ℕ) {v : EuclideanSpace ℝ (Fin (polyDim m))} (hv : v ∈ ball 0 R) :
    Summable fun d => cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
      (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d))) v := by
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_norm_taylorPolynomial_le_of_polySphereRadial hm hn
    (fun k => polyaxialSignProjection (polyBlock m) σ k) (polyaxialSignProjection_bound hm σ)
    (polyaxialSignProjection_polyBlock_eq_zero_of_lt hm σ) hΩ hf hD hB
    (r := ‖v‖) (mem_ball_zero_iff.1 hv)
  have hu : Summable fun d : ℕ =>
      if ∑ j, k j ≤ d then C * ((d : ℝ) + 2) ^ polyDim m * q ^ d else 0 :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs <;> [exact le_of_eq (by ring); positivity])
      ((summable_add_two_pow_mul_geometric (polyDim m) hq0 hq1).mul_left C)
  exact Summable.of_norm_bounded hu fun d => hbd k d v le_rfl

/-- **The profile series converges** at every `ρ` with `√(∑_j ρ_j²) < R`, block axes included. -/
theorem summable_polySignTaylorTerm (σ : Fin N → Bool) (k : Fin N → ℕ) {ρ : Fin N → ℝ}
    (hρ : Real.sqrt (∑ j, ρ j ^ 2) < R) :
    Summable (polySignTaylorTerm m f σ k ρ) := by
  obtain ⟨F, L, hL⟩ := exists_finset_leftInverse _ (polySignFrame_injective hm σ k)
  obtain ⟨L', hL'⟩ : ∃ L' : (F → EuclideanCliffordCoordinates (polyDim m)) →ₗ[ℝ]
      Fin (polySignDim m k) → ℝ, L' = L ∘ₗ LinearMap.pi fun x : F =>
        (euclideanCliffordCoordinateEquiv (polyDim m)).symm.toLinearMap ∘ₗ LinearMap.proj x :=
    ⟨_, rfl⟩
  have heq : ∀ d, polySignTaylorTerm m f σ k ρ d = L' fun x : F => cliffordCoordinatesL2
      (cliffordPolynomialRealize (polyDim m)
        (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d)))
      ((euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m ρ x)) := by
    intro d
    rw [← hL (polySignTaylorTerm m f σ k ρ d), hL']
    simp only [LinearMap.coe_comp, Function.comp_apply, cliffordCoordinatesL2, cliffordCoordinates,
      ContinuousLinearEquiv.apply_symm_apply]
    congr 1
    funext x
    rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,
      cliffordPolynomialRealize_polyaxialSignProjection_taylorPolynomial hm]
  have hs : Summable fun d => (fun x : F => cliffordCoordinatesL2
      (cliffordPolynomialRealize (polyDim m)
        (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d)))
      ((euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m ρ x))) :=
    Pi.summable.2 fun x => summable_cliffordCoordinatesL2_polyaxialSignProjection hm hn hΩ hf hD
      hB σ k (by rw [mem_ball_zero_iff, norm_symm_polySphereRadialPoint]; exact hρ)
  have h := hs.mapL (LinearMap.toContinuousLinearMap L')
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', ← heq] using h

/-- **The profiles are the sums of their polynomial terms** ([DSS92, II.2.3.4, p. 239]): at every
`ρ` with `√(∑_j ρ_j²) < R`, the block axes included,
`A_{σ,i}(ρ) = ∑_d ρ^{σ+k} G_{d,i}(ρ²)`, `G_{d,i}` the polynomial radial coefficients of
`Π^σ_{(k)} f_d`. -/
theorem polySignProfile_eq_tsum (σ : Fin N → Bool) (k : Fin N → ℕ) {ρ : Fin N → ℝ}
    (hρ : Real.sqrt (∑ j, ρ j ^ 2) < R) :
    polySignProfile m f σ k ρ = ∑' d, polySignTaylorTerm m f σ k ρ d := by
  have hsum := summable_polySignTaylorTerm hm hn hΩ hf hD hB σ k hρ
  refine polySignProfile_eq_of_frame hm hn hΩ hf hD hB σ k hρ fun q => ?_
  apply (euclideanCliffordCoordinateEquiv (polyDim m)).injective
  rw [← polySignFrameCoord_apply, (polySignFrameCoord m σ k q).map_tsum hsum, polySignComponent,
    LinearEquiv.apply_symm_apply]
  refine tsum_congr fun d => ?_
  rw [polySignFrameCoord_apply,
    ← cliffordPolynomialRealize_polyaxialSignProjection_taylorPolynomial hm]
  simp only [cliffordCoordinatesL2, cliffordCoordinates, ContinuousLinearEquiv.apply_symm_apply]

/-- **The radial coefficients are series of polynomials** ([DSS92, II.2.3.4, p. 239]): at every
`s` with `s_j > 0` and `√(∑_j s_j) < R`, `G_{σ,i}(s) = ∑_d G_{d,i}(s)`. -/
theorem polySignRadialCoeff_eq_tsum (σ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) {s : Fin N → ℝ} (hs : ∀ j, 0 < s j)
    (hR : Real.sqrt (∑ j, s j) < R) :
    polySignRadialCoeff m f σ k i s =
      ∑' d, MvPolynomial.eval s (polySignTaylorCoeff m f σ k d i) := by
  have hsq : (fun j => √(s j) ^ 2) = s := funext fun j => Real.sq_sqrt (hs j).le
  have hρ : Real.sqrt (∑ j, √(s j) ^ 2) < R := by
    rw [show (∑ j, √(s j) ^ 2) = ∑ j, s j from congrArg (fun t => ∑ j, t j) hsq]
    exact hR
  have hne : (∏ j, √(s j) ^ (k j + (σ j).toNat)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (Real.sqrt_pos.2 (hs j)).ne'
  rw [polySignRadialCoeff, polySignProfile_eq_tsum hm hn hΩ hf hD hB σ k hρ,
    Pi.tsum_apply (summable_polySignTaylorTerm hm hn hΩ hf hD hB σ k hρ)]
  simp only [polySignTaylorTerm, hsq]
  rw [tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end Expansion

end CliffordAnalysis
