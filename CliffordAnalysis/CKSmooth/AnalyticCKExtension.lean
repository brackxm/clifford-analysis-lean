/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GeneralizedCKExtension
public import CliffordAnalysis.CK.SymmetrizedGeneral

/-!
# The CK extension of a convergent multiple power series

[BDS82, 14.2, pp. 108–109; 14.4, p. 110; 14.6, p. 111]. The CK extension of the monomial `x^α` is
the Fueter polynomial `V_α = (1/k!) ∑_π z_{π(1)} ⋯ z_{π(k)}`, `zᵢ = xᵢ − x₀ eᵢ`, `k = |α|`
(`CK/SymmetrizedGeneral.lean`). So a Clifford-valued multiple power series
`f(x) = ∑_α (x − c)^α a_α` has the CK extension

`f*(x₀, x) = ∑_α V_α(x₀, x − c) a_α`   (`ckAnalyticSeries`),

and the source's estimate `|zᵢ v| ≤ (|xᵢ| + |x₀|) |v|` bounds its terms by
`(K ‖(x₀, x − c)‖)^{|α|} |a_α|` in coordinates, `K = ckFueterConst n` (`norm_ckAnalyticTerm_le`).
Hence, for `n ≥ 1`, if `∑_α |a_α| r^{|α|}` converges for every `r < R`, the series converges and is
monogenic on the ball `‖(x₀, x − c)‖ < R/K` (`smoothCKMonogenicOnNhd_ckAnalyticSeries`, Weierstrass'
theorem), is `f` on `x₀ = 0` (`ckAnalyticSeries_zero_fst`), and is the only monogenic function on
that ball with these values (`eqOn_ckAnalyticSeries`); for an entire series it is monogenic on
`ℝ^{n+1}` (`smoothCKMonogenicOnNhd_univ_ckAnalyticSeries`, 14.6). A function given by such series
near every point of an open `Ω ⊆ ℝⁿ` has a monogenic extension to an open neighbourhood of
`{0} × Ω` (`exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt`, 14.4): the local extensions
agree on the overlaps of their balls, which are convex and meet `x₀ = 0`.

The norm `‖(x₀, x)‖ = max(|x₀|, maxᵢ |xᵢ|)` is the sup norm of `ℝ × EuclideanPoint n`, so the
ball is a cube; the source's domain is the curved pyramid `x₀² + xᵢ² < 2^{−m} ρᵢ²` over a box
with half-edges `ρᵢ`. The neighbourhood of `{0} × Ω` is the union of the balls, not the maximal
`x₀`-normal neighbourhood of 14.4; an `x₀`-normal one, with uniqueness on it, is in
`CKSmooth/NormalNeighbourhood.lean`; the source's pyramid and the maximal neighbourhood are
`CKSmooth/PyramidCKExtension.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The bound on the Fueter polynomials -/

/-- `K = 2(1 + ∑ᵢ ‖Mᵢ‖)`, `Mᵢ` left multiplication by `eᵢ` in coordinates. -/
def ckFueterConst (n : ℕ) : ℝ := 2 * (1 + ∑ i, ‖cliffordCoordinateMulι (n := n) i‖)

theorem two_le_ckFueterConst : 2 ≤ ckFueterConst n := by
  unfold ckFueterConst
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    norm_nonneg (cliffordCoordinateMulι (n := n) i)]

theorem ckFueterConst_pos : 0 < ckFueterConst n := lt_of_lt_of_le two_pos two_le_ckFueterConst

/-- `|eᵢ v| ≤ (K/2) |v|` in coordinates. -/
theorem norm_ι_standardBasisVector_mul_le (i : Fin n) (v : EuclideanCliffordAlgebra n) :
    ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * v)‖ ≤
      ckFueterConst n / 2 * ‖𝔈 v‖ := by
  have h : 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * v) =
      cliffordCoordinateMulι i (𝔈 v) := by
    change _ = 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
      (𝔈).symm (𝔈 v))
    rw [LinearEquiv.symm_apply_apply]
  rw [h]
  refine ((cliffordCoordinateMulι i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [ckFueterConst, mul_div_cancel_left₀ _ two_ne_zero]
  exact le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (f := fun j => ‖cliffordCoordinateMulι (n := n) j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i))

/-- `zᵢ = xᵢ − x₀ eᵢ`, realized. -/
theorem ckRealize_ckFueterVariable (i : Fin n) (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckFueterVariable i) p =
      p.2 i • 1 - p.1 • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
  rw [ckFueterVariable_eq_ckExtension_coordinate,
    ckExtension_coordinate_eq_spatial_sub_time_generator,
    map_sub, Pi.sub_apply, CKPolynomial.spatialCoordinate]
  change ckRealize n (CKPolynomial.tmul 1 (MvPolynomial.X (some i))) p - _ = _
  rw [ckRealize_tmul, ckRealize_tmul, MvPolynomial.eval_X, MvPolynomial.eval_X]
  rfl

/-- **`|zᵢ v| ≤ K ‖(x₀, x)‖ |v|`** [BDS82, 14.2, p. 109] in coordinates. -/
theorem norm_ckRealize_ckFueterVariable_mul_le (i : Fin n) (p : ℝ × EuclideanPoint n)
    (v : EuclideanCliffordAlgebra n) :
    ‖𝔈 (ckRealize n (ckFueterVariable i) p * v)‖ ≤ ckFueterConst n * ‖p‖ * ‖𝔈 v‖ := by
  rw [ckRealize_ckFueterVariable, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_sub,
    map_smul, map_smul]
  have h1 : |p.2 i| ≤ ‖p‖ := (norm_le_pi_norm p.2 i).trans (norm_snd_le p)
  have h2 : |p.1| ≤ ‖p‖ := norm_fst_le p
  have hK := two_le_ckFueterConst (n := n)
  have hv := norm_nonneg (𝔈 v)
  have hp := norm_nonneg p
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 := norm_ι_standardBasisVector_mul_le i v
  calc |p.2 i| * ‖𝔈 v‖ + |p.1| * ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n)
        (standardBasisVector i) * v)‖
      ≤ ‖p‖ * ‖𝔈 v‖ + ‖p‖ * (ckFueterConst n / 2 * ‖𝔈 v‖) :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hv)
          (mul_le_mul h2 h3 (norm_nonneg _) hp)
    _ ≤ _ := by nlinarith [mul_nonneg hp hv]

/-- A product of Fueter variables: `|z_{l₁} ⋯ z_{lₖ} v| ≤ (K ‖(x₀, x)‖)ᵏ |v|`. -/
theorem norm_ckRealize_ckFueterWordProduct_mul_le (l : List (Fin n)) (p : ℝ × EuclideanPoint n)
    (v : EuclideanCliffordAlgebra n) :
    ‖𝔈 (ckRealize n (ckFueterWordProduct l) p * v)‖ ≤
      (ckFueterConst n * ‖p‖) ^ l.length * ‖𝔈 v‖ := by
  induction l generalizing v with
  | nil => simp [ckFueterWordProduct]
  | cons i l ih =>
    have h : ckRealize n (ckFueterWordProduct (i :: l)) p =
        ckRealize n (ckFueterVariable i) p * ckRealize n (ckFueterWordProduct l) p := by
      simp [ckFueterWordProduct, map_mul]
    rw [h, mul_assoc, List.length_cons, pow_succ]
    refine (norm_ckRealize_ckFueterVariable_mul_le i p _).trans ?_
    have hK : 0 ≤ ckFueterConst n * ‖p‖ := mul_nonneg ckFueterConst_pos.le (norm_nonneg _)
    calc ckFueterConst n * ‖p‖ * ‖𝔈 (ckRealize n (ckFueterWordProduct l) p * v)‖
        ≤ ckFueterConst n * ‖p‖ * ((ckFueterConst n * ‖p‖) ^ l.length * ‖𝔈 v‖) :=
          mul_le_mul_of_nonneg_left (ih v) hK
      _ = _ := by ring

/-- A sum of word products of one length `m`: at most `#L (K ‖(x₀, x)‖)ᵐ |v|`. -/
theorem norm_ckRealize_sum_ckFueterWordProduct_mul_le (L : List (List (Fin n))) (m : ℕ)
    (hL : ∀ l ∈ L, l.length = m) (p : ℝ × EuclideanPoint n) (v : EuclideanCliffordAlgebra n) :
    ‖𝔈 (ckRealize n (L.map ckFueterWordProduct).sum p * v)‖ ≤
      L.length * ((ckFueterConst n * ‖p‖) ^ m * ‖𝔈 v‖) := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons, List.sum_cons, map_add, Pi.add_apply, add_mul, map_add, List.length_cons]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_ckRealize_ckFueterWordProduct_mul_le l p v
    rw [hL l List.mem_cons_self] at h1
    have h2 := ih fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')
    push_cast
    linarith

/-- The length of the word of `α` is `|α|`. -/
theorem length_ckFueterExponentWord (α : Fin n →₀ ℕ) :
    (ckFueterExponentWord α).length = α.degree := by
  rw [ckFueterExponentWord, Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree,
    Finsupp.sum]
  rfl

/-- **The Fueter polynomials are bounded** [BDS82, 14.2, p. 109]:
`|V_α(x₀, x) v| ≤ (K ‖(x₀, x)‖)^{|α|} |v|` in coordinates, `V_α = CK(x^α)`. -/
theorem norm_ckRealize_ckFueterMonomial_mul_le (α : Fin n →₀ ℕ) (p : ℝ × EuclideanPoint n)
    (v : EuclideanCliffordAlgebra n) :
    ‖𝔈 (ckRealize n (ckFueterMonomial 1 α) p * v)‖ ≤
      (ckFueterConst n * ‖p‖) ^ α.degree * ‖𝔈 v‖ := by
  rw [← ckFueterPolynomial_eq_ckFueterMonomial, ckFueterPolynomial,
    ckFueterSymmetrized_eq_inv_smul_sum,
    ckFueterSymmetrizedSum, map_smul, Pi.smul_apply, smul_mul_assoc, map_smul, norm_smul,
    Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  set l := ckFueterExponentWord α
  have h := norm_ckRealize_sum_ckFueterWordProduct_mul_le l.permutations l.length
    (fun l' hl' => (List.mem_permutations.1 hl').length_eq) p v
  rw [List.length_permutations] at h
  rw [← length_ckFueterExponentWord α]
  have hf : (0 : ℝ) < l.length.factorial := by exact_mod_cast Nat.factorial_pos _
  calc (l.length.factorial : ℝ)⁻¹ *
        ‖𝔈 (ckRealize n (l.permutations.map ckFueterWordProduct).sum p * v)‖
      ≤ (l.length.factorial : ℝ)⁻¹ *
          (l.length.factorial * ((ckFueterConst n * ‖p‖) ^ l.length * ‖𝔈 v‖)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hf.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]

/-! ## The series -/

/-- The term `V_α(x₀, x − c) a` of the CK extension of `∑_α (x − c)^α a_α`. -/
def ckAnalyticTerm (c : EuclideanPoint n) (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  ckRealize n (ckFueterMonomial 1 α) (p.1, p.2 - c) * a

theorem smoothCKMonogenicAt_ckAnalyticTerm (c : EuclideanPoint n) (a : EuclideanCliffordAlgebra n)
    (α : Fin n →₀ ℕ) (p : ℝ × EuclideanPoint n) : SmoothCKMonogenicAt (ckAnalyticTerm c a α) p := by
  have hV : SmoothCKMonogenicOnNhd (ckRealize n (ckFueterMonomial 1 α)) Set.univ :=
    (smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2
      (mem_ckMonogenicSubmodule.2 (ckDirac_ckFueterMonomial 1 α))
  have h := ((hV (p - (0, c)) trivial).comp_sub (a := (0, c))).mul_const a
  convert h using 2 with q
  rw [ckAnalyticTerm, show q - ((0 : ℝ), c) = (q.1, q.2 - c) from Prod.ext (sub_zero _) rfl]

/-- On `x₀ = 0` the term is `(x − c)^α a`. -/
theorem ckAnalyticTerm_zero_fst (c : EuclideanPoint n) (a : EuclideanCliffordAlgebra n)
    (α : Fin n →₀ ℕ) (x : EuclideanPoint n) :
    ckAnalyticTerm c a α (0, x) = (α.prod fun i e => (x - c) i ^ e) • a := by
  rw [ckAnalyticTerm, ckRealize_zero_fst, ckFueterMonomial, ckBoundaryEval_ckExtension,
    cliffordPolynomialRealize_tmul, MvPolynomial.eval_monomial, one_mul, smul_mul_assoc, one_mul]

theorem norm_ckAnalyticTerm_le (c : EuclideanPoint n) (a : EuclideanCliffordAlgebra n)
    (α : Fin n →₀ ℕ) (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (ckAnalyticTerm c a α p)‖ ≤ (ckFueterConst n * ‖p - (0, c)‖) ^ α.degree * ‖𝔈 a‖ := by
  rw [ckAnalyticTerm, show (p.1, p.2 - c) = p - ((0 : ℝ), c) from Prod.ext (sub_zero _).symm rfl]
  exact norm_ckRealize_ckFueterMonomial_mul_le α _ a

/-- **The CK extension of `∑_α (x − c)^α a_α`**: `∑_α V_α(x₀, x − c) a_α`, summed in coordinates. -/
def ckAnalyticSeries (c : EuclideanPoint n) (a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (∑' α, 𝔈 (ckAnalyticTerm c (a α) α p))

/-- **On `x₀ = 0` the CK extension is `f`**: `∑_α (x − c)^α a_α`. -/
theorem ckAnalyticSeries_zero_fst (c : EuclideanPoint n)
    (a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) :
    ckAnalyticSeries c a (0, x) = (𝔈).symm (∑' α, (α.prod fun i e => (x - c) i ^ e) • 𝔈 (a α)) := by
  simp only [ckAnalyticSeries, ckAnalyticTerm_zero_fst, map_smul]

/-- **The CK extension of a convergent multiple power series** [BDS82, 14.2, pp. 108–109], `n ≥ 1`:
if `∑_α |a_α| r^{|α|}` converges for every `r < R`, then `∑_α V_α(x₀, x − c) a_α` converges and is
monogenic on the ball `‖(x₀, x − c)‖ < R/K`, and is `∑_α (x − c)^α a_α` on `x₀ = 0`
(`ckAnalyticSeries_zero_fst`). -/
theorem smoothCKMonogenicOnNhd_ckAnalyticSeries (hn : n ≠ 0) (c : EuclideanPoint n) {R : ℝ}
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → r < R → Summable fun α => ‖𝔈 (a α)‖ * r ^ α.degree) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries c a) (Metric.ball (0, c) (R / ckFueterConst n)) := by
  have hK := ckFueterConst_pos (n := n)
  set S : ℝ → Set (ℝ × EuclideanPoint n) := fun r => Metric.ball (0, c) (r / ckFueterConst n)
  have hΩ : Metric.ball ((0 : ℝ), c) (R / ckFueterConst n) = ⋃ r ∈ Set.Ico (0 : ℝ) R, S r := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_Ico, exists_prop, S, Metric.mem_ball]
    constructor
    · intro h
      have h' := (lt_div_iff₀ hK).1 h
      have hd : 0 ≤ ckFueterConst n * dist p (0, c) := mul_nonneg hK.le dist_nonneg
      refine ⟨(ckFueterConst n * dist p (0, c) + R) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [lt_div_iff₀ hK]
      linarith
    · rintro ⟨r, ⟨-, hr⟩, hp⟩
      exact hp.trans_le (div_le_div_of_nonneg_right hr.le hK.le)
  refine (smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn (Nat.one_le_iff_ne_zero.mpr hn)
    Metric.isOpen_ball (l := atTop)
    (F := fun s p => ∑ α ∈ s, ckAnalyticTerm c (a α) α p)
    (Eventually.of_forall fun s => smoothCKMonogenicOnNhd_finset_sum _ Metric.isOpen_ball
      fun α _ p _ => smoothCKMonogenicAt_ckAnalyticTerm c (a α) α p) ?_)
  rw [hΩ]
  refine tendstoLocallyUniformlyOn_biUnion (fun r _ => Metric.isOpen_ball) fun r hr => ?_
  have hT := tendstoUniformlyOn_tsum (ha r hr.1 hr.2)
    (f := fun α p => 𝔈 (ckAnalyticTerm c (a α) α p)) (s := S r) fun α p hp => by
      refine (norm_ckAnalyticTerm_le c (a α) α p).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (norm_nonneg _)
      have : dist p (0, c) < r / ckFueterConst n := hp
      rw [← dist_eq_norm, mul_comm]
      exact ((lt_div_iff₀ hK).1 this).le
  refine hT.tendstoLocallyUniformlyOn.congr_right ?_ |>.congr ?_
  · intro p _
    simp [ckCoordinates, ckAnalyticSeries]
  · intro s p _
    simp [ckCoordinates, map_sum]

/-- **The CK extension of an entire multiple power series is entire** [BDS82, 14.6, p. 111],
`n ≥ 1`:
if `∑_α |a_α| r^{|α|}` converges for every `r`, then `∑_α V_α(x₀, x − c) a_α` is monogenic on
`ℝ^{n+1}`. -/
theorem smoothCKMonogenicOnNhd_univ_ckAnalyticSeries (hn : n ≠ 0) (c : EuclideanPoint n)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → Summable fun α => ‖𝔈 (a α)‖ * r ^ α.degree) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries c a) Set.univ := fun p _ => by
  have hK := ckFueterConst_pos (n := n)
  refine smoothCKMonogenicOnNhd_ckAnalyticSeries hn c (R := ckFueterConst n * (dist p (0, c) + 1))
    (fun r hr _ => ha r hr) p ?_
  rw [Metric.mem_ball, mul_div_cancel_left₀ _ hK.ne']
  linarith

/-- **The CK extension is unique** [BDS82, 14.4, p. 110], `n ≥ 1`: a monogenic function on the ball
`‖(x₀, x − c)‖ < R/K` that is `∑_α (x − c)^α a_α` on `x₀ = 0` is `∑_α V_α(x₀, x − c) a_α`, by unique
continuation from the hyperplane. -/
theorem eqOn_ckAnalyticSeries (hn : n ≠ 0) (c : EuclideanPoint n) {R : ℝ} (hR : 0 < R)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → r < R → Summable fun α => ‖𝔈 (a α)‖ * r ^ α.degree)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G (Metric.ball (0, c) (R / ckFueterConst n)))
    (h0 : ∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ Metric.ball ((0 : ℝ), c) (R / ckFueterConst n) →
      G (0, x) = (𝔈).symm (∑' α, (α.prod fun i e => (x - c) i ^ e) • 𝔈 (a α))) :
    Set.EqOn (ckAnalyticSeries c a) G (Metric.ball (0, c) (R / ckFueterConst n)) := by
  have hK := ckFueterConst_pos (n := n)
  refine eqOn_of_smoothCKMonogenicOnNhd (Nat.one_le_iff_ne_zero.mpr hn) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (smoothCKMonogenicOnNhd_ckAnalyticSeries hn c ha) hG
    Metric.isOpen_ball subset_rfl (p₀ := (0, c)) (Metric.mem_ball_self (by positivity)) rfl ?_
  intro p hp hp0
  obtain ⟨t, x⟩ := p
  simp only at hp0
  subst hp0
  rw [ckAnalyticSeries_zero_fst, h0 x hp]

/-! ## Real-analytic data on an open set -/

/-- `f` is given near `y` by a multiple power series `∑_α (x − y)^α a_α`, absolutely convergent
on `‖x − y‖ < R` in the sense `∑_α |a_α| r^{|α|} < ∞` for `r < R`. -/
def HasMultiPowerSeriesAt (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (y : EuclideanPoint n) : Prop :=
  ∃ R > 0, ∃ a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n,
    (∀ r, 0 ≤ r → r < R → Summable fun α => ‖𝔈 (a α)‖ * r ^ α.degree) ∧
      ∀ x, ‖x - y‖ < R → f x = (𝔈).symm (∑' α, (α.prod fun i e => (x - y) i ^ e) • 𝔈 (a α))

/-- **The CK extension of a real-analytic function on an open set** [BDS82, 14.4, p. 110],
`n ≥ 1`: if `f` is given near every point of `Ω ⊆ ℝⁿ` by a convergent multiple power series, then
some `F`, monogenic on an open `U ⊆ ℝ^{n+1}` containing `{0} × Ω`, is `f` on `{0} × Ω`. The local
extensions `∑_α V_α(x₀, x − y) a_α` on the balls `‖(x₀, x − y)‖ < R_y/K` agree on their overlaps,
which are convex and meet `x₀ = 0`, by unique continuation from the hyperplane. -/
theorem exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt (hn : n ≠ 0)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U : Set (ℝ × EuclideanPoint n), IsOpen U ∧ (∀ x ∈ Ω, ((0 : ℝ), x) ∈ U) ∧
      ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x := by
  choose! R hR a ha hfa using hf
  have hK := ckFueterConst_pos (n := n)
  have hK2 := two_le_ckFueterConst (n := n)
  set C : EuclideanPoint n → Set (ℝ × EuclideanPoint n) :=
    fun y => Metric.ball ((0 : ℝ), y) (R y / ckFueterConst n)
  set S : EuclideanPoint n → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun y => ckAnalyticSeries y (a y)
  have hS : ∀ y ∈ Ω, SmoothCKMonogenicOnNhd (S y) (C y) := fun y hy =>
    smoothCKMonogenicOnNhd_ckAnalyticSeries hn y (ha y hy)
  -- on the hyperplane every local extension is `f`
  have hS0 : ∀ y ∈ Ω, ∀ x, ((0 : ℝ), x) ∈ C y → S y (0, x) = f x := by
    intro y hy x hx
    have hx' : ‖x - y‖ < R y := by
      have h1 : dist ((0 : ℝ), x) ((0 : ℝ), y) < R y / ckFueterConst n := hx
      rw [Prod.dist_eq, dist_self, dist_eq_norm] at h1
      have h2 : R y / ckFueterConst n ≤ R y :=
        div_le_self (hR y hy).le (by linarith)
      exact (le_max_right _ _).trans_lt (h1.trans_le h2)
    simp only [S]
    rw [ckAnalyticSeries_zero_fst, hfa y hy x hx']
  -- two local extensions agree on the overlap of their balls
  have hagree : ∀ y ∈ Ω, ∀ z ∈ Ω, Set.EqOn (S y) (S z) (C y ∩ C z) := by
    intro y hy z hz q hq
    have hW : IsOpen (C y ∩ C z) := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hq0 : ((0 : ℝ), q.2) ∈ C y ∩ C z := by
      have hproj : ∀ w : EuclideanPoint n,
          dist ((0 : ℝ), q.2) ((0 : ℝ), w) ≤ dist q ((0 : ℝ), w) := fun w => by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self]
        exact max_le (le_max_of_le_left dist_nonneg) (le_max_right _ _)
      exact ⟨(hproj y).trans_lt hq.1, (hproj z).trans_lt hq.2⟩
    refine eqOn_of_smoothCKMonogenicOnNhd (Nat.one_le_iff_ne_zero.mpr hn) hW
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      (fun p hp => hS y hy p hp.1) (fun p hp => hS z hz p hp.2) hW subset_rfl hq0 rfl ?_ hq
    intro p hp hp0
    obtain ⟨t, x⟩ := p
    simp only at hp0
    subst hp0
    rw [hS0 y hy x hp.1, hS0 z hz x hp.2]
  set U := ⋃ y ∈ Ω, C y
  classical
  set F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun p =>
    if h : ∃ y ∈ Ω, p ∈ C y then S h.choose p else 0
  have hFeq : ∀ y ∈ Ω, ∀ p ∈ C y, F p = S y p := by
    intro y hy p hp
    have h : ∃ y ∈ Ω, p ∈ C y := ⟨y, hy, hp⟩
    simp only [F, h, ↓reduceDIte]
    exact hagree _ h.choose_spec.1 y hy ⟨h.choose_spec.2, hp⟩
  refine ⟨U, isOpen_biUnion fun y _ => Metric.isOpen_ball, fun x hx => ?_, F, ?_, fun x hx => ?_⟩
  · exact Set.mem_biUnion hx (Metric.mem_ball_self (div_pos (hR x hx) hK))
  · intro p hp
    obtain ⟨y, hy, hpy⟩ := Set.mem_iUnion₂.1 hp
    refine (hS y hy p hpy).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hpy] with q hq
    exact (hFeq y hy q hq).symm
  · have hx0 : ((0 : ℝ), x) ∈ C x := Metric.mem_ball_self (div_pos (hR x hx) hK)
    rw [hFeq x hx _ hx0, hS0 x hx x hx0]

end CliffordAnalysis
