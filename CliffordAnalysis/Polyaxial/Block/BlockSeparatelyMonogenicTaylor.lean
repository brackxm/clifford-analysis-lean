/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockSeparatelyMonogenicPolynomial
public import CliffordAnalysis.FunctionTheory.OuterBasis

/-!
# The Taylor series of a separately monogenic function in separately spherical monogenics

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, and `f` separately monogenic on an open
set containing `B(0, R)`, `R > 0`, the component `Π_{(k)} f` is a polynomial `P_{(k)} ∈ M⁺_{(k)}`
on the ball (`exists_polyBlockComponent_eq_of_separatelyMonogenic`, (3.4) of
[DSS92, II.3.4.1, p. 249] solved on a ball). Here `P_{(k)}` is identified and the expansion is
shown to be unique:

* `polyaxialProjection_taylorPolynomial_eq_of_separatelyMonogenic` — `Π_{(k)} f_d = P_{(k)}` for
  `d = |k| = k_1 + ⋯ + k_N` and `Π_{(k)} f_d = 0` otherwise, `f_d` the Taylor polynomials of `f`
  at `0`: `∑_d t^d (Π_{(k)} f_d)(x) = t^{|k|} P_{(k)}(x)` for `0 < t < 1`, and the coefficients of
  a power series are unique (`eq_of_hasSum_pow_smul`).
* `polyaxialProjection_taylorPolynomial_mem_of_separatelyMonogenic`,
  `polyBlockComponent_eq_of_separatelyMonogenic` — **`P_{(k)} = Π_{(k)} f_{|k|}`**: it lies in
  `M⁺_{(k)}` and `Π_{(k)} f = Π_{(k)} f_{|k|}` on `B(0, R)`.
* `hasSum_polyaxialProjection_taylorPolynomial_of_separatelyMonogenic` — **the Taylor series**
  `f = ∑_{(k)} Π_{(k)} f_{|k|}` pointwise on `B(0, R)`.
* `eq_polyaxialProjection_taylorPolynomial_of_hasSum` — **uniqueness**: if
  `f = ∑_{(k)} Q_{(k)}` on `B(0, R)` with `Q_{(k)} ∈ M⁺_{(k)}`, then `Q_{(k)} = Π_{(k)} f_{|k|}`:
  grouped by total degree, `∑_{|k| = d} (Q_{(k)} − P_{(k)})` vanishes on the ball, hence as a
  polynomial, and `Π_{(k)}` picks out its term of degree `(k)`.

## Deviations from the source

The source states the Taylor series of a separately monogenic function in separately spherical
monogenics for two blocks, with its coefficients as mixed derivatives ([DSS92, II.3.3,
Theorem 3.3.2, pp. 245–246]); for `N` blocks it derives (3.4) from the Laurent expansion
([DSS92, II.3.4.1, p. 249]). Here the `N`-block series on a ball is obtained from (3.4), and its
terms are named through the projections `Π_{(k)}` of the Taylor polynomials, not through a Fueter
basis. Statements are in coordinates, as `hasSum_polyBlockComponent_of_separatelyMonogenic` is.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

namespace CliffordAnalysis

/-! ## Homogeneous polynomials on a ball -/

section Homogeneous

variable {n : ℕ}

/-- The coordinates of the realization of a homogeneous polynomial of degree `d` scale by `t^d`. -/
theorem cliffordCoordinatesL2_realize_smul_of_homogeneous {d : ℕ} {Q : CliffordPolynomial n}
    (hQ : Q ∈ homogeneousCliffordSubmodule n d) (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    cliffordCoordinatesL2 (cliffordPolynomialRealize n Q) (t • v) =
      t ^ d • cliffordCoordinatesL2 (cliffordPolynomialRealize n Q) v := by
  simp only [cliffordCoordinatesL2, cliffordCoordinates, map_smul,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hQ]

/-- **Homogeneous polynomials agreeing on a ball are equal**: if `Q₁`, `Q₂` are homogeneous of
degree `d` and their realizations agree on `B(0, R)`, `R > 0`, then `Q₁ = Q₂`, every point being
a positive multiple of a point of the ball. -/
theorem eq_of_cliffordCoordinatesL2_realize_eq {d : ℕ} {Q₁ Q₂ : CliffordPolynomial n}
    (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule n d) (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule n d)
    {R : ℝ} (hR : 0 < R)
    (h : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      cliffordCoordinatesL2 (cliffordPolynomialRealize n Q₁) v =
        cliffordCoordinatesL2 (cliffordPolynomialRealize n Q₂) v) :
    Q₁ = Q₂ := by
  refine cliffordPolynomialRealize_injective n (funext fun x => ?_)
  obtain ⟨v, rfl⟩ : ∃ v, euclideanSpaceEquiv n v = x :=
    ⟨(euclideanSpaceEquiv n).symm x, by simp⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = R / (2 * (‖v‖ + 1)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hmem : t • v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le, ht]
    have h1 : 0 < ‖v‖ + 1 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have h2 := h _ hmem
  rw [cliffordCoordinatesL2_realize_smul_of_homogeneous hQ₁,
    cliffordCoordinatesL2_realize_smul_of_homogeneous hQ₂] at h2
  have h3 := smul_right_injective _ (pow_ne_zero d ht0.ne') h2
  exact (euclideanCliffordCoordinateEquiv n).injective h3

end Homogeneous

/-! ## Grouping a series over `(k)` by total degree -/

/-- **Grouping by total degree**: `∑_{(k)} F_{(k)} = ∑_d ∑_{|k| = d} F_{(k)}`. -/
theorem hasSum_sum_antidiagonalTuple {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    {F : (Fin N → ℕ) → V} {s : V} (h : HasSum F s) :
    HasSum (fun d => ∑ k ∈ Finset.Nat.antidiagonalTuple N d, F k) s := by
  obtain ⟨e, he⟩ : ∃ e, e = Equiv.sigmaFiberEquiv fun k : Fin N → ℕ => ∑ j, k j := ⟨_, rfl⟩
  have h1 : HasSum (F ∘ e) s := (e.hasSum_iff).2 h
  refine h1.sigma fun d => ?_
  have h2 := (Equiv.hasSum_iff (Equiv.subtypeEquivRight fun k =>
    (Finset.Nat.mem_antidiagonalTuple (k := N) (n := d) (x := k)).symm)).2
      ((Finset.Nat.antidiagonalTuple N d).hasSum F)
  rw [he]
  exact h2

/-! ## The terms of the Taylor series -/

section Blocks

variable {N : ℕ} {m : Fin N → ℕ}

/-- `M⁺_{(k)}` consists of homogeneous polynomials of degree `|k| = k_1 + ⋯ + k_N`. -/
theorem mem_homogeneous_of_mem_blockMonogenicSubmodule {k : Fin N → ℕ}
    {P : CliffordPolynomial (polyDim m)} (hP : P ∈ blockMonogenicSubmodule (polyBlock m) k) :
    P ∈ homogeneousCliffordSubmodule (polyDim m) (∑ j, k j) := by
  refine mem_homogeneous_of_polynomialEuler_eq ?_
  rw [polynomialEuler_eq_sum_blockEuler_polyBlock]
  simp only [fun j => (hP j).2, ← Finset.sum_smul, Nat.cast_sum]

/-- **`Π_{(k)}` on `M⁺_{(l)}`**, `m_j ≥ 1`: the identity if `(l) = (k)`, `0` otherwise. -/
theorem polyaxialProjection_of_mem_blockMonogenicSubmodule (hm : ∀ j, 0 < m j)
    (k l : Fin N → ℕ) {P : CliffordPolynomial (polyDim m)}
    (hP : P ∈ blockMonogenicSubmodule (polyBlock m) l) :
    polyaxialProjection (polyBlock m) k P = if l = k then P else 0 := by
  have h := polyaxialProjection_piece (polyBlock_disjoint m) (polyBlock_nonempty hm) k l 0
    (fun _ => false) hP
  rwa [polyaxialFischerPiece_zero, blockPositionMonomial_false] at h

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω)
  (hf : IsPolyBlockSeparatelyMonogenicOn m f Ω) {R : ℝ} (hR : 0 < R)
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hR hB

/-- **`Π_{(k)} f_d = P_{(k)}` for `d = |k|` and `0` otherwise** ([DSS92, II.3.4.1, p. 249], (3.4)
solved on a ball), `m_j ≥ 1`, `m ≥ 2`, `f` separately monogenic near `B(0, R)`, `R > 0`: with
`P_{(k)} ∈ M⁺_{(k)}` the polynomial `Π_{(k)} f` is on the ball
(`exists_polyBlockComponent_eq_of_separatelyMonogenic`), at every `x` in the ball
`∑_d t^d (Π_{(k)} f_d)(x) = (Π_{(k)} f)(tx) = t^{|k|} P_{(k)}(x)` for `0 < t < 1`, so
`(Π_{(k)} f_d)(x) = δ_{d,|k|} P_{(k)}(x)` (`eq_of_hasSum_pow_smul`), and homogeneous polynomials
agreeing on the ball are equal. -/
theorem polyaxialProjection_taylorPolynomial_eq_of_separatelyMonogenic (k : Fin N → ℕ) :
    ∃ P ∈ blockMonogenicSubmodule (polyBlock m) k,
      (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R,
        cliffordCoordinatesL2 (polyBlockComponent m f k) v =
          cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) P) v) ∧
      ∀ d, polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d) =
        if d = ∑ j, k j then P else 0 := by
  obtain ⟨P, hP, hPeq⟩ := exists_polyBlockComponent_eq_of_separatelyMonogenic hm hn hΩ hf hB k
  refine ⟨P, hP, hPeq, fun d => ?_⟩
  have hPh := mem_homogeneous_of_mem_blockMonogenicSubmodule hP
  have hTh : ∀ d, polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d) ∈
      homogeneousCliffordSubmodule (polyDim m) d := fun d =>
    polyaxialProjection_polyBlock_mem_homogeneous hm k (taylorPolynomial_mem f 0 d)
  have hRh : (if d = ∑ j, k j then P else 0) ∈ homogeneousCliffordSubmodule (polyDim m) d := by
    split_ifs with hd
    · exact hd ▸ hPh
    · exact Submodule.zero_mem _
  refine eq_of_cliffordCoordinatesL2_realize_eq (hTh d) hRh hR fun v hv => ?_
  obtain ⟨a, ha⟩ : ∃ a : ℕ → EuclideanCliffordCoordinates (polyDim m), a = fun d =>
      cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d))) v := ⟨_, rfl⟩
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_norm_polyaxialProjection_polyBlock_taylorPolynomial_le
    hm hn hΩ hf.1 hf.smoothDirac_eqOn_zero hB (r := ‖v‖) (mem_ball_zero_iff.1 hv)
  have hu : Summable fun d : ℕ =>
      if ∑ j, k j ≤ d then C * ((d : ℝ) + 2) ^ polyDim m * q ^ d else 0 :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs <;> [exact le_of_eq (by ring); positivity])
      ((summable_add_two_pow_mul_geometric (polyDim m) hq0 hq1).mul_left C)
  have hsum : ∀ w : EuclideanSpace ℝ (Fin (polyDim m)), ‖w‖ ≤ ‖v‖ → Summable fun d =>
      cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d))) w := fun w hw =>
    Summable.of_norm_bounded hu fun d => hbd k d w hw
  obtain ⟨B, hB'⟩ : ∃ B, ∀ d, ‖a d‖ ≤ B := by
    obtain ⟨B, hB'⟩ := ((ha ▸ hsum v le_rfl).tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
    exact ⟨B, fun d => hB' ⟨d, rfl⟩⟩
  have hpow : ∀ t : ℝ, 0 < t → t < 1 → HasSum (fun d => t ^ d • a d)
      (t ^ (∑ j, k j) • cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) P) v) := by
    intro t ht0 ht1
    have htv : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1.le
    have hmem : t • v ∈ ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R :=
      mem_ball_zero_iff.2 (htv.trans_lt (mem_ball_zero_iff.1 hv))
    have h1 := (hsum _ htv).hasSum
    rw [← cliffordCoordinatesL2_polyBlockComponent, hPeq _ hmem,
      cliffordCoordinatesL2_realize_smul_of_homogeneous hPh] at h1
    rw [ha]
    simpa only [cliffordCoordinatesL2_realize_smul_of_homogeneous (hTh _)] using h1
  have hc := eq_of_hasSum_pow_smul (k := ∑ j, k j) (ρ := 1) (C := B) (r := 1) one_pos zero_le_one
    (fun d => by rw [one_pow, mul_one]; exact hB' d) hpow d
  rw [ha] at hc
  simp only at hc
  rw [hc]
  split_ifs <;> simp [cliffordCoordinatesL2, cliffordCoordinates]

/-- **`Π_{(k)} f_{|k|}` is an inner separately spherical monogenic of degree `(k)`**
([DSS92, II.3.4.1, p. 249], (3.4) solved on a ball): `Π_{(k)} f_{|k|} ∈ M⁺_{(k)}`. -/
theorem polyaxialProjection_taylorPolynomial_mem_of_separatelyMonogenic (k : Fin N → ℕ) :
    polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 (∑ j, k j)) ∈
      blockMonogenicSubmodule (polyBlock m) k := by
  obtain ⟨P, hP, -, hd⟩ :=
    polyaxialProjection_taylorPolynomial_eq_of_separatelyMonogenic hm hn hΩ hf hR hB k
  rw [hd]
  simp only [↓reduceIte]
  exact hP

/-- **`Π_{(k)} f = Π_{(k)} f_{|k|}` on `B(0, R)`** ([DSS92, II.3.4.1, p. 249], (3.4) solved on a
ball): the component of degree `(k)` of `f` is the projection of its Taylor polynomial of degree
`|k|`, an inner separately spherical monogenic polynomial. -/
theorem polyBlockComponent_eq_of_separatelyMonogenic (k : Fin N → ℕ)
    {v : EuclideanSpace ℝ (Fin (polyDim m))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 (polyBlockComponent m f k) v =
      cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 (∑ j, k j)))) v := by
  obtain ⟨P, -, hPeq, hd⟩ :=
    polyaxialProjection_taylorPolynomial_eq_of_separatelyMonogenic hm hn hΩ hf hR hB k
  rw [hd]
  simp only [↓reduceIte]
  exact hPeq v hv

/-- **`Π_{(k)} f_d = 0` for `d ≠ |k|`** ([DSS92, II.3.4.1, p. 249], (3.4) solved on a ball): the
pieces `r^{2i} x^σ P` with `i ≠ 0` or `σ ≠ 0` do not occur in the Taylor polynomials of a
separately monogenic function. -/
theorem polyaxialProjection_taylorPolynomial_eq_zero_of_separatelyMonogenic (k : Fin N → ℕ)
    {d : ℕ} (hd : d ≠ ∑ j, k j) :
    polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d) = 0 := by
  obtain ⟨P, -, -, h⟩ :=
    polyaxialProjection_taylorPolynomial_eq_of_separatelyMonogenic hm hn hΩ hf hR hB k
  simp only [h, hd, ↓reduceIte]

/-- **The Taylor series of a separately monogenic function in separately spherical monogenics**
([DSS92, II.3.4.1, p. 249], (3.4) solved on a ball; compare Theorem 3.3.2, pp. 245–246, for two
blocks), `m_j ≥ 1`, `m ≥ 2`: `f = ∑_{(k)} Π_{(k)} f_{|k|}` pointwise on `B(0, R)`, in coordinates,
with `Π_{(k)} f_{|k|} ∈ M⁺_{(k)}`. -/
theorem hasSum_polyaxialProjection_taylorPolynomial_of_separatelyMonogenic
    {v : EuclideanSpace ℝ (Fin (polyDim m))} (hv : v ∈ ball 0 R) :
    HasSum (fun k => cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 (∑ j, k j)))) v)
      (cliffordCoordinatesL2 f v) :=
  ((hasSum_polyBlockComponent_of_separatelyMonogenic hm hn hΩ hf hB).2 v hv).congr_fun fun k =>
    (polyBlockComponent_eq_of_separatelyMonogenic hm hn hΩ hf hR hB k hv).symm

/-- **Uniqueness of the Taylor series in separately spherical monogenics** ([DSS92, II.3.4.1,
p. 249]; compare Theorem 3.3.2, pp. 245–246), `m_j ≥ 1`, `m ≥ 2`, `f` separately monogenic near
`B(0, R)`, `R > 0`: if `f = ∑_{(k)} Q_{(k)}` pointwise on `B(0, R)` with `Q_{(k)} ∈ M⁺_{(k)}`,
then `Q_{(k)} = Π_{(k)} f_{|k|}`. The differences `E_{(k)} = Π_{(k)} f_{|k|} − Q_{(k)}` sum to `0`
on the ball; grouped by total degree (`hasSum_sum_antidiagonalTuple`),
`∑_d t^d ∑_{|k|=d} E_{(k)}(x) = 0` for `0 < t < 1`, so every `∑_{|k|=d} E_{(k)}` vanishes on the
ball (`eq_of_hasSum_pow_smul`), hence as a polynomial, and `Π_{(k)}` of it is `E_{(k)}`. -/
theorem eq_polyaxialProjection_taylorPolynomial_of_hasSum
    {Q : (Fin N → ℕ) → CliffordPolynomial (polyDim m)}
    (hQ : ∀ k, Q k ∈ blockMonogenicSubmodule (polyBlock m) k)
    (hsum : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R,
      HasSum (fun k => cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) (Q k)) v)
        (cliffordCoordinatesL2 f v))
    (k : Fin N → ℕ) :
    Q k = polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 (∑ j, k j)) := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : (Fin N → ℕ) → CliffordPolynomial (polyDim m), E = fun k =>
      polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 (∑ j, k j)) - Q k := ⟨_, rfl⟩
  have hEm : ∀ k, E k ∈ blockMonogenicSubmodule (polyBlock m) k := fun k => by
    rw [hE]
    exact Submodule.sub_mem _
      (polyaxialProjection_taylorPolynomial_mem_of_separatelyMonogenic hm hn hΩ hf hR hB k) (hQ k)
  obtain ⟨G, hG⟩ : ∃ G : ℕ → CliffordPolynomial (polyDim m),
      G = fun d => ∑ k ∈ Finset.Nat.antidiagonalTuple N d, E k := ⟨_, rfl⟩
  have hGh : ∀ d, G d ∈ homogeneousCliffordSubmodule (polyDim m) d := fun d => by
    rw [hG]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [← (Finset.Nat.mem_antidiagonalTuple.1 hk)]
    exact mem_homogeneous_of_mem_blockMonogenicSubmodule (hEm k)
  have hGsum : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R,
      HasSum (fun d => cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) (G d)) v)
        0 := fun v hv => by
    have h1 := (hasSum_polyaxialProjection_taylorPolynomial_of_separatelyMonogenic hm hn hΩ hf hR
      hB hv).sub (hsum v hv)
    rw [sub_self] at h1
    have h2 := hasSum_sum_antidiagonalTuple h1
    convert h2 using 2 with d
    simp [hG, hE, cliffordCoordinatesL2, cliffordCoordinates, map_sum, map_sub]
  have hG0 : ∀ d, G d = 0 := fun d => by
    refine eq_of_cliffordCoordinatesL2_realize_eq (hGh d) (Submodule.zero_mem _) hR
      fun v hv => ?_
    obtain ⟨B, hB'⟩ : ∃ B, ∀ d,
        ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) (G d)) v‖ ≤ B := by
      obtain ⟨B, hB'⟩ :=
        ((hGsum v hv).summable.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
      exact ⟨B, fun d => hB' ⟨d, rfl⟩⟩
    have hpow : ∀ t : ℝ, 0 < t → t < 1 → HasSum (fun d => t ^ d •
        cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) (G d)) v)
        (t ^ 0 • (0 : EuclideanCliffordCoordinates (polyDim m))) := by
      intro t ht0 ht1
      have hmem : t • v ∈ ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht1.le).trans_lt (mem_ball_zero_iff.1 hv)
      rw [smul_zero]
      simpa only [cliffordCoordinatesL2_realize_smul_of_homogeneous (hGh _)] using hGsum _ hmem
    have hc := eq_of_hasSum_pow_smul (k := 0) (ρ := 1) (C := B) (r := 1) one_pos zero_le_one
      (fun d => by rw [one_pow, mul_one]; exact hB' d) hpow d
    rw [hc]
    simp [cliffordCoordinatesL2, cliffordCoordinates]
  have hP := congrArg (polyaxialProjection (polyBlock m) k) (hG0 (∑ j, k j))
  rw [hG, map_zero, map_sum, Finset.sum_eq_single k] at hP
  · rw [polyaxialProjection_of_mem_blockMonogenicSubmodule hm k k (hEm k)] at hP
    simp only [↓reduceIte, hE, sub_eq_zero] at hP
    exact hP.symm
  · intro l _ hl
    simp only [polyaxialProjection_of_mem_blockMonogenicSubmodule hm k l (hEm l), hl, ↓reduceIte]
  · intro h
    exact absurd (Finset.Nat.mem_antidiagonalTuple.2 rfl) h

end Blocks

end CliffordAnalysis
