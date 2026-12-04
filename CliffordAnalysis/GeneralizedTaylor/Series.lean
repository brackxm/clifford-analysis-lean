/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.PolyaxialExpansion
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialProjectionProduct

/-!
# The generalized Taylor series of a monogenic function on a ball

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` monogenic on an open set containing the ball
`B(0, R)`, the projection `Π(k)` onto spherical degree `k` in `x ∈ ℝ^a` alone, `y ∈ ℝ^b` a parameter,
gives monogenic functions `f_k` with `f = ∑_k f_k` uniformly on compact subsets — [DSS92, II.5.2,
Definition 5.2.1 and Theorem 5.2.2 (i), p. 269] on a ball about the origin. The source's proof
refers the convergence to 2.3.3; here it is drawn from the polyaxial expansion of
`Polyaxial/PolyaxialExpansion.lean`.

* `Π(k)` on polynomials is `blockProjection (twoBlocks a b) 0 k`, the projection of the block
  Fischer decomposition for the single block `x` (`Spherical/Polyaxial/PolyaxialProjectionProduct.lean`), with
  `Π(k₁) = ∑_{k₂} Π_{(k₁,k₂)}`; `Π(k) f_d = 0` for `d < k` (`blockProjection_twoBlocks_eq_zero_of_lt`),
  and `Π(k)` keeps monogenic polynomials monogenic.
* `generalizedTaylorFunction` — `f_k = ∑_d Π(k) f_d`, `f_d` the Taylor polynomials of `f` at `0`.
* `exists_norm_blockProjection_taylorPolynomial_le` — `|(Π(k) f_d)(x)| ≤ C (d + 2)^{a+b+1} q^d`
  on `B̄(0, r)`, `r < R`, `q < 1`, from the bound for the `Π_{(k)} f_d`.
* `tendstoLocallyUniformlyOn_generalizedTaylorFunction`, `generalizedTaylorFunction_monogenic` —
  the series converges locally uniformly on `B(0, R)` and `f_k` is monogenic there.
* `hasSum_generalizedTaylorFunction`, `tendstoLocallyUniformlyOn_sum_generalizedTaylorFunction` —
  **the generalized Taylor series** `f = ∑_k f_k` on `B(0, R)`, pointwise and uniformly on compact
  subsets.
* `hasSum_polyaxialComponent_generalizedTaylorFunction` — `f_k = ∑_{k₂} Π_{(k,k₂)} f` on `B(0, R)`.

## Deviations from the source

A ball about the origin rather than an `SO(p)`-invariant domain `Ω`; `Π(k)` acts on the Taylor
polynomials rather than through the projections onto `M⁺(p; k)` on `S^{p−1}` for fixed `(ρ, y)`.
The uniqueness of the expansion within the classes `T_k` is `GeneralizedTaylor/Decomposition.lean`,
part (ii), the generalized Taylor coefficients, `GeneralizedTaylor/Coefficient.lean` and
`GeneralizedTaylor/Uniqueness.lean`.

Values are compared through their coordinates (`cliffordCoordinatesL2`), with the sup norm.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

/-! ## The projection in the first block -/

/-- `Π(k) = ∑_{k₂} Π_{(k,k₂)}` vanishes on homogeneous polynomials of degree `d < k`, and is a
sum over `k₂ ≤ d` on those of degree `d`. -/
theorem blockProjection_twoBlocks_eq_sum_range (ha : 0 < a) (hb : 0 < b) (k : ℕ) {d : ℕ}
    {P : CliffordPolynomial (a + b)} (hP : P ∈ homogeneousCliffordSubmodule (a + b) d) :
    blockProjection (twoBlocks a b) 0 k P =
      ∑ k₂ ∈ Finset.range (d + 1), polyaxialProjection (twoBlocks a b) ![k, k₂] P := by
  rw [blockProjection_twoBlocks_eq_finsum ha hb]
  refine finsum_eq_sum_of_support_subset _ fun k₂ hk₂ => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hk₂ (polyaxialProjection_eq_zero_of_lt ha hb hP (by simp; omega))

theorem blockProjection_twoBlocks_eq_zero_of_lt (ha : 0 < a) (hb : 0 < b) {k d : ℕ}
    {P : CliffordPolynomial (a + b)} (hP : P ∈ homogeneousCliffordSubmodule (a + b) d)
    (hk : d < k) : blockProjection (twoBlocks a b) 0 k P = 0 := by
  rw [blockProjection_twoBlocks_eq_sum_range ha hb k hP]
  exact Finset.sum_eq_zero fun k₂ _ => polyaxialProjection_eq_zero_of_lt ha hb hP (by simp; omega)

/-- A monogenic polynomial has monogenic `Π(k)`, `0 < a`, `0 < b`. -/
theorem polynomialMonogenic_blockProjection_twoBlocks (ha : 0 < a) (hb : 0 < b) (k : ℕ) {d : ℕ}
    {P : CliffordPolynomial (a + b)} (hP : P ∈ homogeneousMonogenicSubmodule (a + b) d) :
    PolynomialMonogenic (blockProjection (twoBlocks a b) 0 k P) := by
  obtain ⟨hh, hm⟩ := (mem_homogeneousMonogenicSubmodule _).1 hP
  rw [blockProjection_twoBlocks_eq_sum_range ha hb k hh, PolynomialMonogenic,
    ← polynomialDiracLinearMap_apply, map_sum]
  refine Finset.sum_eq_zero fun k₂ _ => ?_
  rw [polynomialDiracLinearMap_apply]
  exact polynomialMonogenic_polyaxialProjection (twoBlocks_disjoint a b) (twoBlocks_nonempty ha hb)
    twoBlocks_cover _ hm

/-! ## The generalized Taylor series -/

/-- **The generalized Taylor function `f_k` of order `k`** ([DSS92, II.5.2, Definition 5.2.1 and
Theorem 5.2.2, p. 269]): `∑_d Π(k) f_d`, `f_d` the Taylor polynomials of `f` at `0`, in coordinates. -/
def generalizedTaylorFunction (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b))
    (k : ℕ) : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) :=
  fun x => (euclideanCliffordCoordinateEquiv (a + b)).symm (∑' d, cliffordCoordinatesL2
    (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d)))
    ((euclideanSpaceEquiv (a + b)).symm x))

theorem cliffordCoordinatesL2_generalizedTaylorFunction
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ)
    (v : EuclideanSpace ℝ (Fin (a + b))) :
    cliffordCoordinatesL2 (generalizedTaylorFunction f k) v = ∑' d, cliffordCoordinatesL2
      (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d))) v := by
  simp [cliffordCoordinatesL2, cliffordCoordinates, generalizedTaylorFunction]

/-- The majorant of the generalized Taylor series is summable:
`∑_{d, k ≤ d} C (d + 2)^p q^d < ∞`. -/
theorem summable_generalizedTaylorMajorant (p : ℕ) {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q)
    (hq : q < 1) :
    Summable fun x : ℕ × ℕ => if x.2 ≤ x.1 then C * ((x.1 : ℝ) + 2) ^ p * q ^ x.1 else 0 := by
  have hnn : 0 ≤ fun x : ℕ × ℕ => if x.2 ≤ x.1 then C * ((x.1 : ℝ) + 2) ^ p * q ^ x.1 else 0 :=
    fun x => by dsimp only; split_ifs <;> positivity
  have hzero : ∀ d k, k ∉ Finset.range (d + 1) →
      (if k ≤ d then C * ((d : ℝ) + 2) ^ p * q ^ d else 0) = 0 := fun d k hk => by
    simp only [Finset.mem_range] at hk
    simp only [ite_eq_right_iff]; intro h; omega
  refine (summable_prod_of_nonneg hnn).2 ⟨fun d => summable_of_ne_finset_zero (hzero d), ?_⟩
  refine Summable.of_nonneg_of_le (fun d => tsum_nonneg fun k => hnn (d, k)) (fun d => ?_)
    ((summable_add_two_pow_mul_geometric (p + 1) hq0 hq).mul_left C)
  rw [tsum_eq_sum (hzero d)]
  calc ∑ k ∈ Finset.range (d + 1), (if k ≤ d then C * ((d : ℝ) + 2) ^ p * q ^ d else 0)
      ≤ ∑ _k ∈ Finset.range (d + 1), C * ((d : ℝ) + 2) ^ p * q ^ d :=
        Finset.sum_le_sum fun k _ => by split_ifs <;> [exact le_rfl; positivity]
    _ = ((d : ℝ) + 1) * (C * ((d : ℝ) + 2) ^ p * q ^ d) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((d : ℝ) + 2) * (C * ((d : ℝ) + 2) ^ p * q ^ d) := by gcongr; linarith
    _ = C * (((d : ℝ) + 2) ^ (p + 1) * q ^ d) := by ring

section Expansion

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hB

/-- **The terms `Π(k) f_d` are geometrically small**: for `r < R`, `|(Π(k) f_d)(x)| ≤
C (d + 2)^{a+b+1} q^d` on `B̄(0, r)`, `q < 1`, and `Π(k) f_d = 0` for `d < k`. -/
theorem exists_norm_blockProjection_taylorPolynomial_le {r : ℝ} (hr : r < R) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (k d : ℕ) (v : EuclideanSpace ℝ (Fin (a + b))),
      ‖v‖ ≤ r → ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
        (blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d))) v‖ ≤
        if k ≤ d then C * ((d : ℝ) + 2) ^ (a + b + 1) * q ^ d else 0 := by
  have hn : 2 ≤ a + b := by omega
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ :=
    exists_norm_polyaxialProjection_taylorPolynomial_le ha hb hΩ hf hD hB hr
  refine ⟨C, q, hC, hq0, hq1, fun k d v hv => ?_⟩
  have hR : 0 < R := (norm_nonneg v).trans_lt (hv.trans_lt hr)
  have hT := ((mem_homogeneousMonogenicSubmodule _).1
    (taylorPolynomial_spec hn hΩ hf hD (hB (mem_ball_self hR)) d).1).1
  split_ifs with hkd
  · rw [blockProjection_twoBlocks_eq_sum_range ha hb k hT]
    have hsum : ∀ Q : ℕ → CliffordPolynomial (a + b),
        cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
          (∑ k₂ ∈ Finset.range (d + 1), Q k₂)) v =
        ∑ k₂ ∈ Finset.range (d + 1), cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (Q k₂)) v :=
      fun Q => by simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
    rw [hsum fun k₂ => polyaxialProjection (twoBlocks a b) ![k, k₂] (taylorPolynomial f 0 d)]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k₂ ∈ Finset.range (d + 1), ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
          (polyaxialProjection (twoBlocks a b) ![k, k₂] (taylorPolynomial f 0 d))) v‖
        ≤ ∑ _k₂ ∈ Finset.range (d + 1), C * ((d : ℝ) + 2) ^ (a + b) * q ^ d :=
          Finset.sum_le_sum fun k₂ _ => (hbd _ d v hv).trans (by split_ifs <;> [exact le_rfl; positivity])
      _ = ((d : ℝ) + 1) * (C * ((d : ℝ) + 2) ^ (a + b) * q ^ d) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ((d : ℝ) + 2) * (C * ((d : ℝ) + 2) ^ (a + b) * q ^ d) := by gcongr; linarith
      _ = C * ((d : ℝ) + 2) ^ (a + b + 1) * q ^ d := by ring
  · rw [blockProjection_twoBlocks_eq_zero_of_lt ha hb hT (not_le.1 hkd)]
    simp [cliffordCoordinatesL2, cliffordCoordinates]

/-- **`∑_d Π(k) f_d` converges locally uniformly on `B(0, R)`** to `f_k`, in coordinates. -/
theorem tendstoLocallyUniformlyOn_generalizedTaylorFunction (k : ℕ) :
    TendstoLocallyUniformlyOn (fun N v => ∑ d ∈ Finset.range N, cliffordCoordinatesL2
        (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d))) v)
      (cliffordCoordinatesL2 (generalizedTaylorFunction f k)) atTop (ball 0 R) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK hKc => ?_
  obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hKc.isClosed hK
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ :=
    exists_norm_blockProjection_taylorPolynomial_le ha hb hΩ hf hD hB hr
  have hu : Summable fun d : ℕ => if k ≤ d then C * ((d : ℝ) + 2) ^ (a + b + 1) * q ^ d else 0 :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs <;> [exact le_of_eq (by ring); positivity])
      ((summable_add_two_pow_mul_geometric (a + b + 1) hq0 hq1).mul_left C)
  refine ((tendstoUniformlyOn_tsum_nat hu fun d v hv => hbd k d v
    (mem_ball_zero_iff.1 hv).le).congr_right fun v _ => ?_).mono hKr
  exact (cliffordCoordinatesL2_generalizedTaylorFunction f k v).symm

/-- **`f_k` is monogenic on `B(0, R)`** ([DSS92, II.5.2, p. 269]): a locally uniform limit of the
monogenic polynomials `∑_{d<N} Π(k) f_d` (Weierstrass). -/
theorem generalizedTaylorFunction_monogenic (k : ℕ) :
    CliffordContDiffOn 2 (generalizedTaylorFunction f k)
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball 0 R) ∧
      Set.EqOn (smoothDirac (generalizedTaylorFunction f k)) 0
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball 0 R) := by
  have hn : 2 ≤ a + b := by omega
  set e := euclideanSpaceEquiv (a + b)
  have hΩ' : IsOpen (e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (a + b))) R) :=
    isOpen_ball.preimage e.symm.continuous
  have hΩe : e ⁻¹' (e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (a + b))) R) = ball 0 R := by
    ext v; simp [e]
  rcases le_or_gt R 0 with hR | hR
  · have hempty : e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (a + b))) R = ∅ := by
      ext x; simp [ball_eq_empty.2 hR]
    rw [hempty]
    exact ⟨fun x hx => absurd hx (Set.notMem_empty x), fun x hx => absurd hx (Set.notMem_empty x)⟩
  have h0 : e 0 ∈ Ω := hB (mem_ball_self hR)
  set F : ℕ → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) := fun d =>
    cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d))
  have hF : ∀ d, CliffordContDiffOn 2 (F d) (e.symm ⁻¹' ball 0 R) ∧
      Set.EqOn (smoothDirac (F d)) 0 (e.symm ⁻¹' ball 0 R) := fun d => by
    obtain ⟨hs, hd⟩ := polynomialMonogenic_realize_smoothMonogenic
      (polynomialMonogenic_blockProjection_twoBlocks ha hb k (taylorPolynomial_spec hn hΩ hf hD h0 d).1)
    exact ⟨(hs.cliffordContDiff 2).contDiffOn, fun x _ => by
      change smoothDirac (F d) x = 0
      rw [show F d = _ from rfl, hd]; rfl⟩
  refine (smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum hn hΩ' hF ?_).1
  rw [hΩe]
  refine (tendstoLocallyUniformlyOn_generalizedTaylorFunction ha hb hΩ hf hD hB k).congr
    fun N v _ => ?_
  simp [F, cliffordCoordinatesL2, cliffordCoordinates, map_sum]

/-- **The generalized Taylor series `f = ∑_k f_k` on `B(0, R)`** ([DSS92, II.5.2, Theorem 5.2.2 (i),
p. 269]), pointwise, in coordinates: the double series `∑_{d, k} Π(k) f_d` converges absolutely;
summed over `k` first it is the Taylor series of `f`, over `d` first the `f_k`. -/
theorem hasSum_generalizedTaylorFunction {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    HasSum (fun k => cliffordCoordinatesL2 (generalizedTaylorFunction f k) v)
      (cliffordCoordinatesL2 f v) := by
  have hn : 2 ≤ a + b := by omega
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_norm_blockProjection_taylorPolynomial_le ha hb hΩ
    hf hD hB (r := ‖v‖) (mem_ball_zero_iff.1 hv)
  set φ : ℕ × ℕ → EuclideanCliffordCoordinates (a + b) := fun x =>
    cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
      (blockProjection (twoBlocks a b) 0 x.2 (taylorPolynomial f 0 x.1))) v
  have hφ : Summable φ := Summable.of_norm_bounded
    (summable_generalizedTaylorMajorant (a + b + 1) hC hq0 hq1) fun x => hbd x.2 x.1 v le_rfl
  -- summing over `k` first: the Taylor series
  have hfiber : ∀ d, HasSum (fun k => φ (d, k))
      (cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (taylorPolynomial f 0 d)) v) := by
    intro d
    have hT := ((mem_homogeneousMonogenicSubmodule _).1
      (taylorPolynomial_spec hn hΩ hf hD h0 d).1).1
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
      (s := Finset.range (d + 1)) (f := fun k => φ (d, k)) fun k hk => by
        simp only [Finset.mem_range, not_lt] at hk
        simp [φ, blockProjection_twoBlocks_eq_zero_of_lt ha hb hT (by omega : d < k),
          cliffordCoordinatesL2, cliffordCoordinates]
    convert h using 1
    obtain ⟨hfin, hsum⟩ := finsum_blockProjection (j := 0) (twoBlocks_nonempty ha hb 0)
      (taylorPolynomial f 0 d)
    have hT' : ∑ k ∈ Finset.range (d + 1), blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d) =
        taylorPolynomial f 0 d :=
      (finsum_eq_sum_of_support_subset _ fun k hk => by
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra h
        exact hk (blockProjection_twoBlocks_eq_zero_of_lt ha hb hT (by omega))).symm.trans hsum
    conv_lhs => rw [← hT']
    simp [φ, cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  have h1 := hφ.hasSum.prod_fiberwise hfiber
  have htaylor : HasSum (fun d =>
      cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (taylorPolynomial f 0 d)) v)
      (cliffordCoordinatesL2 f v) := by
    have h := hasSum_cliffordTaylorTerm_of_ball_subset hn hΩ hf hD hB (y₀ := 0) hv
    simp only [sub_zero] at h
    exact h.congr_fun fun d => (taylorPolynomial_spec hn hΩ hf hD h0 d).2 v
  have htot : ∑' x, φ x = cliffordCoordinatesL2 f v := h1.unique htaylor
  -- summing over `d` first: the generalized Taylor functions
  have hψ : Summable (φ ∘ Prod.swap) := (Equiv.prodComm ℕ ℕ).summable_iff.2 hφ
  have h2 := hψ.hasSum.prod_fiberwise fun k => by
    have := (hψ.prod_factor k).hasSum
    rwa [show (∑' d, (φ ∘ Prod.swap) (k, d)) = cliffordCoordinatesL2 (generalizedTaylorFunction f k) v
      from (cliffordCoordinatesL2_generalizedTaylorFunction f k v).symm] at this
  rwa [show ∑' x, (φ ∘ Prod.swap) x = ∑' x, φ x from (Equiv.prodComm ℕ ℕ).tsum_eq φ, htot] at h2

/-- **The generalized Taylor series converges uniformly on compact subsets of `B(0, R)`**
([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]): `∑_{k<N} f_k → f`. -/
theorem tendstoLocallyUniformlyOn_sum_generalizedTaylorFunction :
    TendstoLocallyUniformlyOn
      (fun N v => ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (generalizedTaylorFunction f k) v)
      (cliffordCoordinatesL2 f) atTop (ball 0 R) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK hKc => ?_
  obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hKc.isClosed hK
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ :=
    exists_norm_blockProjection_taylorPolynomial_le ha hb hΩ hf hD hB hr
  set m : ℕ × ℕ → ℝ := fun x =>
    if x.2 ≤ x.1 then C * ((x.1 : ℝ) + 2) ^ (a + b + 1) * q ^ x.1 else 0
  have hm' : Summable (m ∘ Prod.swap) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 (summable_generalizedTaylorMajorant (a + b + 1) hC hq0 hq1)
  have hbound : ∀ k, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) r,
      ‖cliffordCoordinatesL2 (generalizedTaylorFunction f k) v‖ ≤ ∑' d, (m ∘ Prod.swap) (k, d) := by
    intro k v hv
    rw [cliffordCoordinatesL2_generalizedTaylorFunction]
    exact tsum_of_norm_bounded (hm'.prod_factor k).hasSum fun d => hbd k d v (mem_ball_zero_iff.1 hv).le
  refine ((tendstoUniformlyOn_tsum_nat hm'.prod hbound).congr_right fun v hv => ?_).mono hKr
  exact (hasSum_generalizedTaylorFunction ha hb hΩ hf hD hB (ball_subset_ball hr.le hv)).tsum_eq

/-- **`f_k = ∑_{k₂} Π_{(k,k₂)} f` on `B(0, R)`** ([DSS92, II.2.2, Remarks 2.2.2 (2), p. 235]): the
generalized Taylor function of order `k` is the sum of the polyaxial components
(`Polyaxial/PolyaxialExpansion.lean`) of first degree `k`, in coordinates. -/
theorem hasSum_polyaxialComponent_generalizedTaylorFunction (k : ℕ)
    {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    HasSum (fun k₂ => cliffordCoordinatesL2 (polyaxialComponent f ![k, k₂]) v)
      (cliffordCoordinatesL2 (generalizedTaylorFunction f k) v) := by
  have hn : 2 ≤ a + b := by omega
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_norm_polyaxialProjection_taylorPolynomial_le ha hb hΩ
    hf hD hB (r := ‖v‖) (mem_ball_zero_iff.1 hv)
  have hι : Function.Injective fun x : ℕ × ℕ => ((x.1, ![k, x.2]) : ℕ × (Fin 2 → ℕ)) :=
    fun x y h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by simpa using congrFun h.2 1)
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℕ × ℕ → EuclideanCliffordCoordinates (a + b), φ = fun x =>
      cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
        (polyaxialProjection (twoBlocks a b) ![k, x.2] (taylorPolynomial f 0 x.1))) v := ⟨_, rfl⟩
  have hφ : Summable φ := Summable.of_norm_bounded
    ((summable_polyaxialMajorant (a + b) hC hq0 hq1).comp_injective hι)
    fun x => by rw [hφdef]; exact hbd ![k, x.2] x.1 v le_rfl
  -- summing over `k₂` first: `Π(k) f_d`
  have hfiber : ∀ d, HasSum (fun k₂ => φ (d, k₂)) (cliffordCoordinatesL2
      (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d))) v) := by
    intro d
    have hT := ((mem_homogeneousMonogenicSubmodule _).1
      (taylorPolynomial_spec hn hΩ hf hD h0 d).1).1
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
      (s := Finset.range (d + 1)) (f := fun k₂ => φ (d, k₂)) fun k₂ hk₂ => by
        simp only [Finset.mem_range, not_lt] at hk₂
        have hz := polyaxialProjection_eq_zero_of_lt ha hb hT (k := ![k, k₂]) (by simp; omega)
        simp [hφdef, hz, cliffordCoordinatesL2, cliffordCoordinates]
    convert h using 1
    rw [blockProjection_twoBlocks_eq_sum_range ha hb k hT]
    simp [hφdef, cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  have h1 := hφ.hasSum.prod_fiberwise hfiber
  have htot : ∑' x, φ x = cliffordCoordinatesL2 (generalizedTaylorFunction f k) v := by
    rw [cliffordCoordinatesL2_generalizedTaylorFunction]
    exact h1.tsum_eq.symm
  -- summing over `d` first: the polyaxial components
  have hψ : Summable (φ ∘ Prod.swap) := (Equiv.prodComm ℕ ℕ).summable_iff.2 hφ
  have h2 := hψ.hasSum.prod_fiberwise fun k₂ => by
    have := (hψ.prod_factor k₂).hasSum
    rwa [show (∑' d, (φ ∘ Prod.swap) (k₂, d)) = cliffordCoordinatesL2 (polyaxialComponent f ![k, k₂]) v
      by rw [cliffordCoordinatesL2_polyaxialComponent, hφdef]; rfl] at this
  rwa [show ∑' x, (φ ∘ Prod.swap) x = ∑' x, φ x from (Equiv.prodComm ℕ ℕ).tsum_eq φ, htot] at h2

end Expansion

end CliffordAnalysis
