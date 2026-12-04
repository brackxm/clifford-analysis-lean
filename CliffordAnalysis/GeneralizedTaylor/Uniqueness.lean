/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Coefficient
public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsDerivatives

/-!
# A monogenic function is determined by its generalized Taylor coefficients

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` monogenic on an open set containing `B(0, R)`:
if every generalized Taylor coefficient `T_k(f)` (`GeneralizedTaylor/Coefficient.lean`) vanishes
at the points `(x, y)` with `(0, y) ∈ B(0, R)`, then every generalized Taylor function `f_k` and `f`
itself vanish on `B(0, R)` — the last assertion of [DSS92, II.5.2, Theorem 5.2.2 (ii), p. 269], on a
ball about the origin.

* `eq_zero_of_blockComponent_le_eq_zero` — **for polynomials** ([DSS92, II.5.1, Theorem 5.1.3 (ii),
  p. 268]): a monogenic `G` with `Π(k) G = G` and no part of `x`-degree at most `k` is `0`; its part
  of lowest `x`-degree `m > k` would be monogenic in `x`, in `M⁺(m)` of the block `x`, which `Π(k)` kills.
* `blockProjection_mem_homogeneous`, `blockEuler_secondBlock_blockComponent` — `Π(k)` keeps degrees,
  and the part of `x`-degree `k` of a polynomial of degree `d` has degree `d − k` in `y`.
* `tendsto_sum_blockComponent_generalizedTaylorCoefficient` — `T_k(f)(x, y) = ∑_d H_d(x, y)`, `H_d` the
  part of `x`-degree `k` of `Π(k) f_d`.
* `blockProjection_taylorPolynomial_eq_zero` — if `T_k(f)` vanishes near the axis, every
  `Π(k) f_d = 0`: along `(x, t y)` the `H_d` form a power series in `t`, convergent near `0` by Abel's
  lemma, with sum `0`.
* `eq_zero_of_generalizedTaylorCoefficient_eq_zero` — if all `T_k(f)` vanish near the axis, `f = 0`
  on `B(0, R)`.
* `monogenic_sub`, `taylorPolynomial_sub`, `cliffordCoordinatesL2_generalizedTaylorFunction_sub`,
  `generalizedTaylorCoefficient_sub` — the Taylor polynomials, the generalized Taylor functions and
  coefficients are additive in `f`.
* `eq_of_generalizedTaylorCoefficient_eq` — **`f` is determined by its generalized Taylor
  coefficients**: two monogenic functions with the same `T_k` near the axis coincide on `B(0, R)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

/-! ## Polynomials -/

/-- `x`-degree components commute with the projection `Π(k)` of the block `x`. -/
theorem blockComponent_blockProjection_comm (ha : 0 < a) (hb : 0 < b) (k m : ℕ)
    (G : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 k (blockComponent (firstBlock a b) m G) =
      blockComponent (firstBlock a b) m (blockProjection (twoBlocks a b) 0 k G) := by
  refine polyaxialProjection_comm_of_mapsTo (singleBlock_disjoint (twoBlocks a b 0))
    (fun _ => twoBlocks_nonempty ha hb 0) _ (fun i s l P hP => ?_) _ G
  have hEP := blockEuler_polyaxialFischerPiece (singleBlock_disjoint (twoBlocks a b 0)) l
    (fun j => (hP j).2) i s 0
  rw [show firstBlock a b = (fun _ : Fin 1 => twoBlocks a b 0) 0 from rfl,
    blockComponent_of_blockEuler hEP m]
  split_ifs
  · exact polyaxialFischerPiece_mem_degreeSpace i s hP
  · exact zero_mem _

/-- The piece `r^0 x^0 P` is `P`. -/
theorem polyaxialFischerPiece_zero_false {n N : ℕ} (M : Fin N → Finset (Fin n))
    (P : CliffordPolynomial n) : polyaxialFischerPiece M 0 (fun _ => false) P = P := by
  rw [polyaxialFischerPiece_apply, blockRadial_monomial]
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one]
  rw [polynomialScalarMul_one]
  have h : ∀ l : List (Fin N), blockPositionProd M (fun _ => 0) l P = P := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih => rw [blockPositionProd, Function.iterate_zero, id, ih]
  simpa [blockPositionMonomial] using h (List.finRange N)

/-- **A monogenic polynomial of first degree `k` is determined by its part of `x`-degree `k`**
([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268, for polynomials]), `0 < a`, `0 < b`: if
`Π(k) G = G`, `∂ₓ G = 0` and `G` has no part of `x`-degree at most `k`, then `G = 0`. The part of
lowest `x`-degree `m > k` would be monogenic in `x`, hence in `M⁺(m)` of the block `x`, which
`Π(k)` kills. -/
theorem eq_zero_of_blockComponent_le_eq_zero (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {G : CliffordPolynomial (a + b)} (hG : blockProjection (twoBlocks a b) 0 k G = G)
    (hmono : PolynomialMonogenic G) (hlow : ∀ e ≤ k, blockComponent (firstBlock a b) e G = 0) :
    G = 0 := by
  have hdisj : Disjoint (firstBlock a b) (secondBlock a b) := twoBlocks_disjoint a b 0 1 (by decide)
  have hall : ∀ m, blockComponent (firstBlock a b) m G = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases le_or_gt m k with hm | hm
      · exact hlow m hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      set H := blockComponent (firstBlock a b) (m' + 1) G
      -- `H` is monogenic in `x`
      have hD : blockDirac (firstBlock a b) H = 0 := by
        have h := congrArg (blockComponent (firstBlock a b) m') (show polynomialDirac G = 0 from hmono)
        rw [polynomialDirac_eq_blockDirac_add hdisj firstBlock_union_secondBlock,
          map_add, blockComponent_blockDirac_self, blockComponent_blockDirac_of_disjoint hdisj,
          ih m' (by omega), map_zero, add_zero, map_zero] at h
        exact h
      have hmem : H ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0)
          (fun _ => m' + 1) := fun _ => ⟨hD, blockEuler_blockComponent _ _ _⟩
      -- and of first degree `k`, so killed by `Π(k)`
      have hk : blockProjection (twoBlocks a b) 0 k H = H := by
        rw [blockComponent_blockProjection_comm ha hb, hG]
      rw [← hk, blockProjection, ← polyaxialFischerPiece_zero_false _ H,
        polyaxialProjection_piece (singleBlock_disjoint (twoBlocks a b 0))
          (fun _ => twoBlocks_nonempty ha hb 0) _ _ 0 _ hmem]
      have hne : ¬((fun _ : Fin 1 => m' + 1) = fun _ => k) := fun h => by
        have := congrFun h 0; omega
      simp [hne]
  obtain ⟨D, hD⟩ := exists_blockComponent_eq_zero (firstBlock a b) G
  rw [← sum_blockComponent hD]
  exact Finset.sum_eq_zero fun m _ => hall m

/-- `Π(k)` keeps homogeneous polynomials homogeneous of the same degree, `0 < a`, `0 < b`. -/
theorem blockProjection_mem_homogeneous (ha : 0 < a) (hb : 0 < b) (k : ℕ) {d : ℕ}
    {P : CliffordPolynomial (a + b)} (hP : P ∈ homogeneousCliffordSubmodule (a + b) d) :
    blockProjection (twoBlocks a b) 0 k P ∈ homogeneousCliffordSubmodule (a + b) d := by
  have hdisj := twoBlocks_disjoint a b
  have hne := twoBlocks_nonempty ha hb
  have hd01 : Disjoint (firstBlock a b) (secondBlock a b) := hdisj 0 1 (by decide)
  rw [blockProjection_twoBlocks_eq_sum_range ha hb k hP]
  refine Submodule.sum_mem _ fun k₂ _ => mem_homogeneous_of_polynomialEuler_eq ?_
  have hE : ∀ F : CliffordPolynomial (a + b), polynomialEuler F =
      blockEuler (twoBlocks a b 0) F + blockEuler (twoBlocks a b 1) F := fun F =>
    polynomialEuler_eq_blockEuler_add hd01 firstBlock_union_secondBlock F
  rw [hE, ← polyaxialProjection_blockEuler hdisj hne, ← polyaxialProjection_blockEuler hdisj hne,
    ← map_add, ← hE, polynomialEuler_eq_nsmul_of_mem_homogeneous hP, ← Nat.cast_smul_eq_nsmul ℝ,
    map_smul]

/-- **The part of `x`-degree `k` of a homogeneous polynomial of degree `d` has degree `d − k` in
`y`**. -/
theorem blockEuler_secondBlock_blockComponent {k d : ℕ} (hkd : k ≤ d)
    {P : CliffordPolynomial (a + b)} (hP : P ∈ homogeneousCliffordSubmodule (a + b) d) :
    blockEuler (secondBlock a b) (blockComponent (firstBlock a b) k P) =
      ((d - k : ℕ) : ℝ) • blockComponent (firstBlock a b) k P := by
  have hd01 : Disjoint (firstBlock a b) (secondBlock a b) := twoBlocks_disjoint a b 0 1 (by decide)
  have hE := polynomialEuler_eq_blockEuler_add hd01 firstBlock_union_secondBlock
    (blockComponent (firstBlock a b) k P)
  have hEd : polynomialEuler (blockComponent (firstBlock a b) k P) =
      (d : ℝ) • blockComponent (firstBlock a b) k P := by
    rw [polynomialEuler_eq_blockEuler_add hd01 firstBlock_union_secondBlock,
      ← blockComponent_blockEuler, ← blockComponent_blockEuler, ← map_add,
      ← polynomialEuler_eq_blockEuler_add hd01 firstBlock_union_secondBlock,
      polynomialEuler_eq_nsmul_of_mem_homogeneous hP, ← Nat.cast_smul_eq_nsmul ℝ, map_smul]
  rw [blockEuler_blockComponent, hEd] at hE
  rw [Nat.cast_sub hkd]
  calc blockEuler (secondBlock a b) (blockComponent (firstBlock a b) k P)
      = (d : ℝ) • blockComponent (firstBlock a b) k P - (k : ℝ) • blockComponent (firstBlock a b) k P := by
        rw [hE]; abel
    _ = ((d : ℝ) - k) • blockComponent (firstBlock a b) k P := by module

/-- Scaling `y` moves the axis point `(0, y)` along its ray: `(0, t y) = t (0, y)`. -/
theorem blockScale_zero_blockScale_secondBlock (t : ℝ) (z : EuclideanPoint (a + b)) :
    blockScale (firstBlock a b) 0 (blockScale (secondBlock a b) t z) =
      t • blockScale (firstBlock a b) 0 z := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [blockScale, castAdd_mem_firstBlock]
  · simp [blockScale, natAdd_not_mem_firstBlock, natAdd_mem_secondBlock]

/-! ## Functions -/

section Uniqueness

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hB

/-- `T_k(f)(x, y) = ∑_d H_d(x, y)`, `H_d` the part of `x`-degree `k` of `Π(k) f_d`, as a limit of
partial sums. -/
theorem tendsto_sum_blockComponent_generalizedTaylorCoefficient (k : ℕ)
    {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R)
    (s : Finset (Fin (a + b))) :
    Tendsto (fun N => ∑ d ∈ Finset.range N, cliffordCoordinates (cliffordPolynomialRealize (a + b)
        (blockComponent (firstBlock a b) k
          (blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d)))) z s) atTop
      (𝓝 (generalizedTaylorCoefficient f k z s)) := by
  have h := (tendsto_iteratedDeriv_blockScale_partialSum ha hb hΩ hf hD hB k k hz s).div_const
    (k.factorial : ℝ)
  refine h.congr fun N => ?_
  rw [iteratedDeriv_blockScale]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hk]
  simp [cliffordCoordinates, map_sum]

/-- **If the generalized Taylor coefficient `T_k(f)` vanishes near the axis, so does every
`Π(k) f_d`**, `R > 0`: the values of the parts `H_d` of `x`-degree `k` along `(x, t y)` form a power
series `∑_d t^{d−k} H_d(x, y)` in `t`, convergent near `0` (Abel's lemma) with sum `0`, so every
`H_d = 0`, and `Π(k) f_d = 0` (`eq_zero_of_blockComponent_le_eq_zero`). -/
theorem blockProjection_taylorPolynomial_eq_zero (hR : 0 < R) (k : ℕ)
    (hT : ∀ z : EuclideanPoint (a + b),
      (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R →
      generalizedTaylorCoefficient f k z = 0) (d : ℕ) :
    blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d) = 0 := by
  have hn : 2 ≤ a + b := by omega
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  have hTd : ∀ d, taylorPolynomial f 0 d ∈ homogeneousCliffordSubmodule (a + b) d := fun d =>
    ((mem_homogeneousMonogenicSubmodule _).1 (taylorPolynomial_spec hn hΩ hf hD h0 d).1).1
  set H : ℕ → CliffordPolynomial (a + b) := fun d => blockComponent (firstBlock a b) k
    (blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d))
  have hHlow : ∀ d < k, H d = 0 := fun d hd => by
    simp only [H, blockProjection_twoBlocks_eq_zero_of_lt ha hb (hTd d) hd, map_zero]
  -- homogeneity in `y`
  have hHy : ∀ d (t : ℝ) (z : EuclideanPoint (a + b)) (s : Finset (Fin (a + b))),
      cliffordCoordinates (cliffordPolynomialRealize (a + b) (H d))
        (blockScale (secondBlock a b) t z) s =
        t ^ (d - k) * cliffordCoordinates (cliffordPolynomialRealize (a + b) (H d)) z s := by
    intro d t z s
    rcases lt_or_ge d k with hdk | hdk
    · simp [hHlow d hdk, cliffordCoordinates]
    · rw [cliffordCoordinates_apply, cliffordCoordinates_apply,
        cliffordPolynomialRealize_blockScale_of_blockEuler _
          (blockEuler_secondBlock_blockComponent hdk (blockProjection_mem_homogeneous ha hb k (hTd d))),
        map_smul, Pi.smul_apply, smul_eq_mul]
  -- every `H_d` vanishes
  have hH : H d = 0 := by
    rcases lt_or_ge d k with hdk | hdk
    · exact hHlow d hdk
    refine cliffordPolynomialRealize_injective (a + b) (funext fun z => ?_)
    refine (euclideanCliffordCoordinateEquiv (a + b)).injective (funext fun s => ?_)
    simp only [map_zero, Pi.zero_apply]
    change cliffordCoordinates (cliffordPolynomialRealize (a + b) (H d)) z s = 0
    set c : ℕ → ℝ := fun d => cliffordCoordinates (cliffordPolynomialRealize (a + b) (H d)) z s
    set v₀ := (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z)
    set ε := R / (‖v₀‖ + 1)
    have hε : 0 < ε := div_pos hR (by positivity)
    have hax : ∀ t : ℝ, |t| < ε → (euclideanSpaceEquiv (a + b)).symm
        (blockScale (firstBlock a b) 0 (blockScale (secondBlock a b) t z)) ∈ ball 0 R := by
      intro t ht
      rw [blockScale_zero_blockScale_secondBlock, map_smul, mem_ball_zero_iff, norm_smul,
        Real.norm_eq_abs]
      calc |t| * ‖v₀‖ ≤ |t| * (‖v₀‖ + 1) := by gcongr; linarith
        _ < ε * (‖v₀‖ + 1) := by gcongr
        _ = R := div_mul_cancel₀ _ (by positivity)
    -- the partial sums along `t ↦ (x, t y)` tend to `0`
    have hsum0 : ∀ t : ℝ, |t| < ε → Tendsto (fun N => ∑ m ∈ Finset.range N, c (m + k) * t ^ m)
        atTop (𝓝 0) := by
      intro t ht
      have h : Tendsto (fun N => ∑ d ∈ Finset.range N, cliffordCoordinates
          (cliffordPolynomialRealize (a + b) (H d)) (blockScale (secondBlock a b) t z) s) atTop
          (𝓝 (generalizedTaylorCoefficient f k (blockScale (secondBlock a b) t z) s)) :=
        tendsto_sum_blockComponent_generalizedTaylorCoefficient ha hb hΩ hf hD hB k (hax t ht) s
      rw [hT _ (hax t ht), Pi.zero_apply] at h
      refine (h.comp (tendsto_add_atTop_nat k)).congr fun N => ?_
      simp only [Function.comp_apply, add_comm N k, Finset.sum_range_add]
      rw [Finset.sum_eq_zero fun d hd => by
        simp [hHlow d (Finset.mem_range.1 hd), cliffordCoordinates], zero_add]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hHy, Nat.add_sub_cancel_left, add_comm k m, mul_comm]
    -- Abel's lemma at `t₀ = ε / 2`
    set t₀ := ε / 2
    have ht₀ : 0 < t₀ := half_pos hε
    have ht₀lt : t₀ < ε := half_lt_self hε
    have ht₀ε : |t₀| < ε := by rwa [abs_of_pos ht₀]
    clear_value t₀
    have hterm : Tendsto (fun m => c (m + k) * t₀ ^ m) atTop (𝓝 0) := by
      have h := hsum0 t₀ ht₀ε
      simpa only [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left, sub_zero] using
        (h.comp (tendsto_add_atTop_nat 1)).sub h
    obtain ⟨M, hM⟩ := hterm.norm.bddAbove_range
    have hsum : ∀ t : ℝ, |t| < t₀ → HasSum (fun m => c (m + k) * t ^ m) 0 := by
      intro t ht
      have hq : |t| / t₀ < 1 := (div_lt_one ht₀).2 ht
      have hsummable : Summable fun m => c (m + k) * t ^ m := by
        refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hq).mul_left M)
          fun m => ?_
        have hm := hM ⟨m, rfl⟩
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        calc |c (m + k)| * |t| ^ m = (|c (m + k)| * t₀ ^ m) * (|t| / t₀) ^ m := by
              rw [div_pow]; field_simp
          _ ≤ M * (|t| / t₀) ^ m := by
              gcongr
              simpa [Real.norm_eq_abs, abs_mul, abs_of_pos ht₀] using hm
      have := hsummable.hasSum
      rwa [tendsto_nhds_unique this.tendsto_sum_nat (hsum0 t (ht.trans ht₀lt))] at this
    have hcoef := eq_of_eventually_hasSum_pow_mul (a := fun m => c (m + k)) (b := fun _ => 0)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) ht₀) fun t ht => ⟨0, hsum t (by
        simpa [Real.dist_eq] using ht), by simp only [zero_mul]; exact hasSum_zero⟩)
    simpa only [Nat.sub_add_cancel hdk] using congrFun hcoef (d - k)
  -- `Π(k) f_d` vanishes
  refine eq_zero_of_blockComponent_le_eq_zero ha hb (k := k) ?_
    (polynomialMonogenic_blockProjection_twoBlocks ha hb k (taylorPolynomial_spec hn hΩ hf hD h0 d).1)
    fun (e : ℕ) (he : e ≤ k) => ?_
  · exact polyaxialProjection_idem (singleBlock_disjoint (twoBlocks a b 0))
      (fun _ => twoBlocks_nonempty ha hb 0) _ _
  · rcases lt_or_eq_of_le he with he | rfl
    · exact blockComponent_blockProjection_eq_zero ha hb he _
    · exact hH

/-- **A monogenic function on a ball is determined by its generalized Taylor coefficients**
([DSS92, II.5.2, Theorem 5.2.2 (ii), p. 269]), `0 < a`, `0 < b`: if every `T_k(f)` vanishes at the
points `(x, y)` with `(0, y) ∈ B(0, R)`, then `f = 0` on `B(0, R)`, in coordinates — each `f_k`
vanishes, and `f = ∑_k f_k`. -/
theorem eq_zero_of_generalizedTaylorCoefficient_eq_zero
    (hT : ∀ (k : ℕ) (z : EuclideanPoint (a + b)),
      (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R →
      generalizedTaylorCoefficient f k z = 0)
    {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 f v = 0 := by
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have hk : ∀ k, cliffordCoordinatesL2 (generalizedTaylorFunction f k) v = 0 := fun k => by
    rw [cliffordCoordinatesL2_generalizedTaylorFunction]
    simp [blockProjection_taylorPolynomial_eq_zero ha hb hΩ hf hD hB hR k (hT k), cliffordCoordinatesL2,
      cliffordCoordinates]
  exact (hasSum_generalizedTaylorFunction ha hb hΩ hf hD hB hv).unique (by simp only [hk]; exact hasSum_zero)

end Uniqueness

/-! ## Two functions -/

/-- The difference of two monogenic functions is monogenic. -/
theorem monogenic_sub {n : ℕ} {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hDf : Set.EqOn (smoothDirac f) 0 Ω) (hg : CliffordContDiffOn 2 g Ω)
    (hDg : Set.EqOn (smoothDirac g) 0 Ω) :
    CliffordContDiffOn 2 (fun y => f y - g y) Ω ∧ Set.EqOn (smoothDirac fun y => f y - g y) 0 Ω := by
  have hc : cliffordCoordinates (fun y => f y - g y) = cliffordCoordinates f - cliffordCoordinates g := by
    funext y; simp [cliffordCoordinates, map_sub]
  refine ⟨by unfold CliffordContDiffOn; rw [hc]; exact hf.sub hg, fun x hx => ?_⟩
  have hdf : DifferentiableAt ℝ (cliffordCoordinates f) x :=
    CliffordContDiffOn.differentiableAt (show CliffordContDiffOn 1 f Ω from hf.of_le (by norm_num)) hΩ hx
  have hdg : DifferentiableAt ℝ (cliffordCoordinates fun y => -g y) x := by
    have h : cliffordCoordinates (fun y => -g y) = -cliffordCoordinates g := by
      funext y; simp [cliffordCoordinates, map_neg]
    rw [h]
    exact (CliffordContDiffOn.differentiableAt
      (show CliffordContDiffOn 1 g Ω from hg.of_le (by norm_num)) hΩ hx).neg
  have hneg : smoothDirac (fun y => -g y) x = -smoothDirac g x := by
    simp [smoothDirac, smoothPartial_neg, Finset.sum_neg_distrib]
  simp only [sub_eq_add_neg]
  rw [smoothDirac_add_apply hdf hdg, hneg, hDf hx, hDg hx]
  simp

/-- **The Taylor polynomials are additive** for monogenic functions, `n ≥ 2`. -/
theorem taylorPolynomial_sub {n : ℕ} (hn : 2 ≤ n) {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hDf : Set.EqOn (smoothDirac f) 0 Ω) (hg : CliffordContDiffOn 2 g Ω)
    (hDg : Set.EqOn (smoothDirac g) 0 Ω) (h0 : euclideanSpaceEquiv n 0 ∈ Ω) (d : ℕ) :
    taylorPolynomial (fun y => f y - g y) 0 d = taylorPolynomial f 0 d - taylorPolynomial g 0 d := by
  have hsmooth : ∀ {u : EuclideanPoint n → EuclideanCliffordAlgebra n}, CliffordContDiffOn 2 u Ω →
      Set.EqOn (smoothDirac u) 0 Ω → ContDiffAt ℝ d (cliffordCoordinatesL2 u) 0 := fun hu hDu =>
    (contDiffAt_of_harmonicAt_pi hn (hu.harmonicOnNhd hΩ hDu 0 h0)).of_le (by exact_mod_cast le_top)
  have hc : cliffordCoordinatesL2 (fun y => f y - g y) =
      cliffordCoordinatesL2 f - cliffordCoordinatesL2 g := by
    funext y; simp [cliffordCoordinatesL2, cliffordCoordinates, map_sub]
  refine cliffordPolynomialRealize_injective n ?_
  rw [map_sub, cliffordPolynomialRealize_taylorPolynomial, cliffordPolynomialRealize_taylorPolynomial,
    cliffordPolynomialRealize_taylorPolynomial, ← smul_sub]
  congr 1
  funext x
  simp only [cliffordTaylorTerm, hc, iteratedFDeriv_sub_apply (hsmooth hf hDf) (hsmooth hg hDg),
    sub_apply, map_sub, Pi.sub_apply]

section TwoFunctions

variable (ha : 0 < a) (hb : 0 < b)
  {f g : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hDf : Set.EqOn (smoothDirac f) 0 Ω)
  (hg : CliffordContDiffOn 2 g Ω) (hDg : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hDf hg hDg hB

/-- **The generalized Taylor functions are additive** on `B(0, R)`, in coordinates. -/
theorem cliffordCoordinatesL2_generalizedTaylorFunction_sub (k : ℕ)
    {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 (generalizedTaylorFunction (fun y => f y - g y) k) v =
      cliffordCoordinatesL2 (generalizedTaylorFunction f k) v -
        cliffordCoordinatesL2 (generalizedTaylorFunction g k) v := by
  have hn : 2 ≤ a + b := by omega
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  have hsum : ∀ {u : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)},
      CliffordContDiffOn 2 u Ω → Set.EqOn (smoothDirac u) 0 Ω →
      Summable fun d => cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
        (blockProjection (twoBlocks a b) 0 k (taylorPolynomial u 0 d))) v := fun hu hDu => by
    obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_norm_blockProjection_taylorPolynomial_le ha hb hΩ hu
      hDu hB (r := ‖v‖) (mem_ball_zero_iff.1 hv)
    refine Summable.of_norm_bounded (Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs <;> [exact le_of_eq (by ring); positivity])
      ((summable_add_two_pow_mul_geometric (a + b + 1) hq0 hq1).mul_left C)) fun d => hbd k d v le_rfl
  rw [cliffordCoordinatesL2_generalizedTaylorFunction, cliffordCoordinatesL2_generalizedTaylorFunction,
    cliffordCoordinatesL2_generalizedTaylorFunction, ← (hsum hf hDf).tsum_sub (hsum hg hDg)]
  congr 1
  funext d
  rw [taylorPolynomial_sub hn hΩ hf hDf hg hDg h0, map_sub, map_sub]
  simp [cliffordCoordinatesL2, cliffordCoordinates, map_sub]

/-- **The generalized Taylor coefficients are additive**: `T_k(f − g) = T_k(f) − T_k(g)` at the
points `(x, y)` with `(0, y) ∈ B(0, R)`. -/
theorem generalizedTaylorCoefficient_sub (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R) :
    generalizedTaylorCoefficient (fun y => f y - g y) k z =
      generalizedTaylorCoefficient f k z - generalizedTaylorCoefficient g k z := by
  obtain ⟨hfg, hDfg⟩ := monogenic_sub hΩ hf hDf hg hDg
  have h1 := tendsto_generalizedTaylorCoefficient ha hb hΩ hfg hDfg hB k hz
  have h2 := (tendsto_generalizedTaylorCoefficient ha hb hΩ hf hDf hB k hz).sub
    (tendsto_generalizedTaylorCoefficient ha hb hΩ hg hDg hB k hz)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  have hcont : Continuous fun t : ℝ =>
      (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) t z) := by
    have : (fun t : ℝ => (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) t z)) =
        fun t => (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) +
          t • (euclideanSpaceEquiv (a + b)).symm (z - blockScale (firstBlock a b) 0 z) := by
      funext t; rw [blockScale_eq_add_smul, map_add, map_smul]
    rw [this]; fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) t z) ∈ ball 0 R :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz)
  filter_upwards [nhdsWithin_le_nhds hev] with t ht
  have h := cliffordCoordinatesL2_generalizedTaylorFunction_sub ha hb hΩ hf hDf hg hDg hB k ht
  simp only [cliffordCoordinatesL2, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [← smul_sub, h]

/-- **Two monogenic functions on a ball with the same generalized Taylor coefficients coincide**
([DSS92, II.5.2, Theorem 5.2.2 (ii), p. 269]): if `T_k(f) = T_k(g)` at the points `(x, y)` with
`(0, y) ∈ B(0, R)` for every `k`, then `f = g` on `B(0, R)`, in coordinates. -/
theorem eq_of_generalizedTaylorCoefficient_eq
    (hT : ∀ (k : ℕ) (z : EuclideanPoint (a + b)),
      (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R →
      generalizedTaylorCoefficient f k z = generalizedTaylorCoefficient g k z)
    {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 f v = cliffordCoordinatesL2 g v := by
  obtain ⟨hfg, hDfg⟩ := monogenic_sub hΩ hf hDf hg hDg
  have h := eq_zero_of_generalizedTaylorCoefficient_eq_zero ha hb hΩ hfg hDfg hB (fun k z hz => by
    rw [generalizedTaylorCoefficient_sub ha hb hΩ hf hDf hg hDg hB k hz, hT k z hz, sub_self]) hv
  have hc : cliffordCoordinatesL2 (fun y => f y - g y) v =
      cliffordCoordinatesL2 f v - cliffordCoordinatesL2 g v := by
    simp [cliffordCoordinatesL2, cliffordCoordinates, map_sub]
  rw [hc] at h
  exact sub_eq_zero.1 h

end TwoFunctions

end CliffordAnalysis
