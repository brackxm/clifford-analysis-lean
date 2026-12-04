/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.BasisSplit
public import CliffordAnalysis.GeneralizedTaylor.PolynomialExpansion

/-!
# The closing expansion of Theorem 5.2.4

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, `f` monogenic on an open set containing `B(0, R)`,
`R > 0`, and a basis `(P_{k,α})` of `W_k`: near the origin, the generalized Taylor function `f_k`
is the finite sum `f_k = ∑_α f_{k,α}` of monogenic functions `f_{k,α}` of the class `T_k` whose
generalized Taylor coefficients are `T_k(f_{k,α})(x, y) = T_{k,α}(f)(y) P_{k,α}(x)` — the closing
expansion of [DSS92, II.5.2, Theorem 5.2.4, p. 270], on a ball `B(0, R')`, `0 < R' ≤ R`.

Each Taylor polynomial `Π(k) f_d` of `f_k` is split along the basis,
`Π(k) f_d = ∑_α G_{d,α}` (`GeneralizedTaylor/BasisSplit.lean`), and `f_{k,α} = ∑_d G_{d,α}`.
The coefficients of `Π(k) f_d` word by word are bounded by `C / r^d` (Cauchy estimates for the
analytic coordinates of `f_k`), so `‖G_{d,α}(z)‖ ≤ K_α (1/2)^{d−k}` for
`‖z‖ < R' = min(R/2, r/(2 (a + b) C'))`, `C'` the constant of the generalized CK extension
(`generalizedCKRadiusConst`); the series converge uniformly on `B(0, R')`.

* `exists_taylorPolynomial_eq_sum_word_le` — the Taylor polynomials word by word, with Cauchy
  bounds `|c_{d,j,s}| ≤ C / r^d`.
* `exists_generalizedTaylorFunction_eq_sum_basis_series` — **the expansion**: `R'`, the `G_{d,α}`,
  the `f_{k,α}`, the locally uniform convergence on `B(0, R')`, monogenicity there, the Taylor
  polynomials `G_{d,α}` of `f_{k,α}` (so `f_{k,α} ∈ T_k`), `f_k = ∑_α f_{k,α}` on `B(0, R')`, and
  `T_k(f_{k,α})(x, y) = T_{k,α}(f)(y) P_{k,α}(x)` for `(0, y) ∈ B(0, R')`.

## Deviations from the source

On a ball `B(0, R')` about the origin, `R'` given by the Cauchy bounds and the constant of the
generalized CK extension, not on the source's neighbourhood of the axis region `Ω`; `f_{k,α}` built
from the splitting of the Taylor polynomials word by word, not as the generalized CK extension of
`P_{k,α} T_{k,α}(f)` with `T_{k,α}(f)` analytic on `Ω`; that identification, near the origin, is
`GeneralizedTaylor/BasisExtension.lean`; a real basis of the real span `W_k` and real
coefficients.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

section Coefficients

variable {n : ℕ}

/-- **Word coefficients of the Taylor polynomials, with Cauchy bounds**: for coordinates analytic
at `0`, `g_d = ∑_s ∑_j c_{d,j,s} e_s x^{γ_j}` with `|c_{d,j,s}| ≤ C / r^d`, `r > 0`. -/
theorem exists_taylorPolynomial_eq_sum_word_le {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : AnalyticAt ℝ (cliffordCoordinatesL2 g) 0) :
    ∃ (c : (d : ℕ) → (Fin d → Fin n) → Finset (Fin n) → ℝ) (C r : ℝ), 0 ≤ C ∧ 0 < r ∧
      (∀ d, taylorPolynomial g 0 d = ∑ s, ∑ j : Fin d → Fin n,
        c d j s • cliffordMonomialBasis n (s, wordExponent j Finset.univ)) ∧
      ∀ d j s, |c d j s| ≤ C / r ^ d := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨R, hR⟩ := hp
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hR.r_pos
  have hrp : (r : ENNReal) < p.radius := hrR.trans_le hR.r_le
  obtain ⟨C, hCpos, hC⟩ := p.norm_mul_pow_le_of_lt_radius hrp
  have hr : (0 : ℝ) < r := by exact_mod_cast ENNReal.coe_pos.1 hr0
  refine ⟨fun d j s => p d (fun i => EuclideanSpace.single (j i) (1 : ℝ)) s, C, r, hCpos.le, hr,
    fun d => taylorPolynomial_eq_sum_word hR d, fun d j s => ?_⟩
  exact (abs_apply_single_le (p d) j s).trans ((le_div_iff₀ (pow_pos hr d)).2 (hC d))

end Coefficients

section Expansion

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hB

/-- **The closing expansion of Theorem 5.2.4** ([DSS92, II.5.2, Theorem 5.2.4, p. 270]),
`0 < a`, `0 < b`, `f` monogenic near `B(0, R)`, `R > 0`: for a basis `(P_{k,α})` of `W_k` there are
`0 < R' ≤ R`, polynomials `G_{d,α}` of `T_k` homogeneous of degree `d` with
`∑_α G_{d,α} = Π(k) f_d`, and functions `f_{k,α} = ∑_d G_{d,α}`, the series converging locally
uniformly on `B(0, R')`, such that each `f_{k,α}` is monogenic on `B(0, R')` with Taylor polynomials
`G_{d,α}` (so in `T_k`), `f_k = ∑_α f_{k,α}` on `B(0, R')`, and
`T_k(f_{k,α})(x, y) = T_{k,α}(f)(y) P_{k,α}(x)` for `(0, y) ∈ B(0, R')`, in coordinates. -/
theorem exists_generalizedTaylorFunction_eq_sum_basis_series (hR : 0 < R) (k : ℕ) {ι : Type*}
    [Fintype ι] (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) :
    ∃ R' : ℝ, 0 < R' ∧ R' ≤ R ∧
      ∃ (G : ℕ → ι → CliffordPolynomial (a + b))
        (fα : ι → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)),
      (∀ d α, G d α ∈ generalizedTaylorPolynomialSpace a b k d) ∧
      (∀ d, ∑ α, G d α = blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d)) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun N v => ∑ d ∈ Finset.range N,
        cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (G d α)) v)
        (cliffordCoordinatesL2 (fα α)) atTop (ball (0 : EuclideanSpace ℝ (Fin (a + b))) R')) ∧
      (∀ α, CliffordContDiffOn 2 (fα α) ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball 0 R') ∧
        Set.EqOn (smoothDirac (fα α)) 0 ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball 0 R')) ∧
      (∀ α d, taylorPolynomial (fα α) 0 d = G d α) ∧
      (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R',
        cliffordCoordinatesL2 (generalizedTaylorFunction f k) v =
          ∑ α, cliffordCoordinatesL2 (fα α) v) ∧
      ∀ α (x : EuclideanPoint a) (y : EuclideanPoint b),
        (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R' →
        generalizedTaylorCoefficient (fα α) k (Fin.append x y) =
          generalizedTaylorBasisCoeff β f y α •
            (β α : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x := by
  classical
  have hn : 2 ≤ a + b := by omega
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  -- `f_k` is analytic at `0`
  obtain ⟨hfk, hDk⟩ := generalizedTaylorFunction_monogenic ha hb hΩ hf hD hB k
  have han : AnalyticAt ℝ (cliffordCoordinatesL2 (generalizedTaylorFunction f k)) 0 :=
    analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn
      (isOpen_ball.preimage (euclideanSpaceEquiv (a + b)).symm.continuous) hfk hDk 0 (by simp [hR])
  obtain ⟨c, C0, r0, hC0, hr0, hc_eq, hc_le⟩ := exists_taylorPolynomial_eq_sum_word_le han
  -- its Taylor polynomials are `Π(k) f_d`, monogenic and kept by `Π(k)`
  have hFd : ∀ d, taylorPolynomial (generalizedTaylorFunction f k) 0 d =
      blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d) :=
    taylorPolynomial_generalizedTaylorFunction ha hb hΩ hf hD hB hR k
  have hFm : ∀ d, PolynomialMonogenic (taylorPolynomial (generalizedTaylorFunction f k) 0 d) :=
    fun d => by
      rw [hFd]
      exact polynomialMonogenic_blockProjection ha hb k
        ((mem_homogeneousMonogenicSubmodule _).1 (taylorPolynomial_spec hn hΩ hf hD h0 d).1).2
  have hFP : ∀ d, blockProjection (twoBlocks a b) 0 k
      (taylorPolynomial (generalizedTaylorFunction f k) 0 d) =
        taylorPolynomial (generalizedTaylorFunction f k) 0 d := fun d => by
    rw [hFd, blockProjection_twoBlocks_blockProjection ha hb k k]
    simp only [↓reduceIte]
  -- the splitting along the basis
  obtain ⟨Q, hQ⟩ := exists_generalizedTaylorBasisPolynomial_free β
  have hQ' : ∀ α, Q α ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q α) = 0 :=
    fun α => ⟨(hQ α).1, (hQ α).2.2⟩
  obtain ⟨Spts, cα, hc⟩ := exists_basis_repr_eq_sum_eval β
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ι → CliffordPolynomial (a + b),
      G = fun d α => splitPiece k Q cα (c d) α := ⟨_, rfl⟩
  have hGsum : ∀ d, ∑ α, G d α = taylorPolynomial (generalizedTaylorFunction f k) 0 d :=
    fun d => by
      have hm := hFm d
      have hP := hFP d
      rw [hc_eq d] at hm hP ⊢
      rw [hG]; exact sum_splitPiece ha hb β hQ cα hc (c d) hm hP
  have hGmem : ∀ d α, G d α ∈ generalizedTaylorPolynomialSpace a b k d := fun d α => by
    rw [hG]; exact splitPiece_mem ha hb hQ' cα (c d) α
  have hGlt : ∀ d α, d < k → G d α = 0 := fun d α hdk => by
    rw [hG]; exact Finset.sum_eq_zero fun j hj => absurd (le_of_mem_wordsOfDegree hj) (by omega)
  -- the radius
  obtain ⟨Cg, hCgdef⟩ : ∃ Cg, Cg = generalizedCKRadiusConst (a + b) (secondBlock a b) := ⟨_, rfl⟩
  have hCg : 1 ≤ Cg := hCgdef ▸ one_le_generalizedCKRadiusConst _
  have hab : (0 : ℝ) < a + b := by positivity
  obtain ⟨R', hR'def⟩ : ∃ R', R' = min (R / 2) (r0 / (2 * (a + b) * Cg)) := ⟨_, rfl⟩
  have hR'0 : 0 < R' := by rw [hR'def]; exact lt_min (by linarith) (by positivity)
  have hR'R : R' ≤ R := by rw [hR'def]; exact (min_le_left _ _).trans (by linarith)
  have hq : (a + b : ℝ) * Cg * R' / r0 ≤ 1 / 2 := by
    rw [div_le_iff₀ hr0]
    have : R' ≤ r0 / (2 * (a + b) * Cg) := hR'def ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- a bound of the `Q_α` near `0`
  have hQb : ∀ α, ∃ M, ∀ z ∈ closedBall (0 : EuclideanPoint (a + b)) R',
      ‖euclideanCliffordCoordinateEquiv (a + b) (cliffordPolynomialRealize (a + b) (Q α) z)‖ ≤ M :=
    fun α => (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((cliffordPolynomialRealize_smooth (Q α)).continuous.continuousOn)
  choose MQ hMQ using hQb
  -- the majorant
  obtain ⟨K, hKdef⟩ : ∃ K : ι → ℝ, K = fun α => C0 * (∑ p : Spts × Finset (Fin (a + b)),
      |cα α p| * ‖(p.1 : EuclideanPoint a)‖ ^ k) * max (MQ α) 0 * ((a + b : ℝ) / r0) ^ k :=
    ⟨_, rfl⟩
  have hK : ∀ α, 0 ≤ K α := fun α => by rw [hKdef]; positivity
  have hbound : ∀ α d, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R',
      ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (G d α)) v‖ ≤
        K α * (1 / 2) ^ (d - k) := by
    intro α d v hv
    rcases lt_or_ge d k with hdk | hdk
    · rw [hGlt d α hdk]
      have := hK α
      simp [cliffordCoordinatesL2, cliffordCoordinates]
      positivity
    have hz : ∀ i, |euclideanSpaceEquiv (a + b) v i| ≤ R' := fun i => by
      have h1 := PiLp.norm_apply_le v i
      rw [mem_ball_zero_iff] at hv
      simp only [euclideanSpaceEquiv, PiLp.continuousLinearEquiv_apply]
      rw [← Real.norm_eq_abs]; linarith
    have hzb : euclideanSpaceEquiv (a + b) v ∈ closedBall (0 : EuclideanPoint (a + b)) R' := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR'0.le]
      exact fun i => (Real.norm_eq_abs _).le.trans (hz i)
    have h := norm_splitPiece_le ha hQ' cα (c d) (hc_le d) α hR'0.le hz
    rw [← hCgdef] at h
    change ‖euclideanCliffordCoordinateEquiv (a + b)
      (cliffordPolynomialRealize (a + b) (G d α) (euclideanSpaceEquiv (a + b) v))‖ ≤ _
    rw [hG]
    refine h.trans ?_
    obtain ⟨m, rfl⟩ : ∃ m, d = k + m := ⟨d - k, by omega⟩
    rw [Nat.add_sub_cancel_left]
    have hQv := (hMQ α _ hzb).trans (le_max_left (MQ α) 0)
    have hA : 0 ≤ ∑ p : Spts × Finset (Fin (a + b)), |cα α p| * ‖(p.1 : EuclideanPoint a)‖ ^ k :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc (a + b : ℝ) ^ (k + m) * (C0 / r0 ^ (k + m) * ∑ p : Spts × Finset (Fin (a + b)),
          |cα α p| * ‖(p.1 : EuclideanPoint a)‖ ^ k) * (Cg * R') ^ m *
          ‖euclideanCliffordCoordinateEquiv (a + b)
            (cliffordPolynomialRealize (a + b) (Q α) (euclideanSpaceEquiv (a + b) v))‖
        ≤ (a + b : ℝ) ^ (k + m) * (C0 / r0 ^ (k + m) * ∑ p : Spts × Finset (Fin (a + b)),
          |cα α p| * ‖(p.1 : EuclideanPoint a)‖ ^ k) * (Cg * R') ^ m * max (MQ α) 0 :=
          mul_le_mul_of_nonneg_left hQv (by positivity)
      _ = K α * ((a + b : ℝ) * Cg * R' / r0) ^ m := by
          rw [hKdef]
          simp only [div_pow, mul_pow, pow_add]
          field_simp
      _ ≤ K α * (1 / 2) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq m) (hK α)
  have hsum : ∀ α, Summable fun d => K α * (1 / 2 : ℝ) ^ (d - k) := fun α =>
    (summable_nat_add_iff k).1 (by
      simpa only [Nat.add_sub_cancel] using summable_geometric_two.mul_left (K α))
  -- the pieces `f_{k,α} = ∑_d G_{d,α}`
  obtain ⟨fα, hfα⟩ : ∃ fα : ι → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b),
      fα = fun α x => (euclideanCliffordCoordinateEquiv (a + b)).symm (∑' d, cliffordCoordinatesL2
        (cliffordPolynomialRealize (a + b) (G d α)) ((euclideanSpaceEquiv (a + b)).symm x)) :=
    ⟨_, rfl⟩
  have hcoord : ∀ α, cliffordCoordinatesL2 (fα α) =
      fun v => ∑' d, cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (G d α)) v :=
    fun α => funext fun v => by simp [hfα, cliffordCoordinatesL2, cliffordCoordinates]
  have hconv : ∀ α, TendstoLocallyUniformlyOn (fun N v => ∑ d ∈ Finset.range N,
      cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (G d α)) v)
      (cliffordCoordinatesL2 (fα α)) atTop (ball (0 : EuclideanSpace ℝ (Fin (a + b))) R') :=
    fun α => by
      rw [hcoord]
      exact (tendstoUniformlyOn_tsum_nat (hsum α) (hbound α)).tendstoLocallyUniformlyOn
  have hP : ∀ α d, G d α ∈ homogeneousMonogenicSubmodule (a + b) d := fun α d =>
    (mem_homogeneousMonogenicSubmodule _).2
      ⟨(mem_generalizedTaylorPolynomialSpace.1 (hGmem d α)).1,
        (mem_generalizedTaylorPolynomialSpace.1 (hGmem d α)).2.1⟩
  have hmt := fun α => monogenic_and_taylor_of_tendstoLocallyUniformlyOn hn (P := fun d => G d α)
    (hP α) hR'0 (hconv α)
  have htaylor : ∀ α d, taylorPolynomial (fα α) 0 d = G d α := fun α d =>
    cliffordPolynomialRealize_injective _ (by
      rw [cliffordPolynomialRealize_taylorPolynomial, (hmt α).2 d])
  refine ⟨R', hR'0, hR'R, G, fα, hGmem, fun d => by rw [hGsum, hFd], hconv,
    fun α => (hmt α).1, htaylor, fun v hv => ?_, ?_⟩
  · have hs : ∀ α, Summable fun d =>
        cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (G d α)) v := fun α =>
      Summable.of_norm_bounded (hsum α) fun d => hbound α d v hv
    rw [cliffordCoordinatesL2_generalizedTaylorFunction]
    have h : ∀ d, cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
        (blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d))) v =
        ∑ α, cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (G d α)) v := fun d => by
      rw [← hFd, ← hGsum]
      simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
    simp only [h, hcoord]
    exact Summable.tsum_finsetSum fun α _ => hs α
  · intro α x y hy
    have hyR : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R :=
      ball_subset_ball hR'R hy
    -- `T_{k,α}(f)(y) = ∑_d b_{d,α}(y)`
    have hmem := generalizedTaylorCoefficient_mem ha hb hΩ hf hD hB k hyR
    have hTf : Tendsto (fun N => ∑ d ∈ Finset.range N, splitLeadCoeff k cα (c d) α y) atTop
        (𝓝 (generalizedTaylorBasisCoeff β f y α)) := by
      rw [generalizedTaylorBasisCoeff_of_mem β f hmem, hc]
      have hlim := tendsto_finsetSum (Finset.univ : Finset (Spts × Finset (Fin (a + b))))
        fun p _ => ((tendsto_sum_blockComponent_generalizedTaylorCoefficient ha hb hΩ hf hD hB k
          (z := Fin.append (p.1 : EuclideanPoint a) y)
          (by rwa [blockScale_firstBlock_append, zero_smul]) p.2).const_mul (cα α p))
      refine hlim.congr fun N => ?_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← sum_mul_blockComponent_eq_splitLeadCoeff, ← hc_eq d, hFd]
    -- `T_k(f_{k,α})(x, y) = ∑_d b_{d,α}(y) P_{k,α}(x)`
    funext s
    have hTα := tendsto_sum_blockComponent_generalizedTaylorCoefficient ha hb
      (isOpen_ball.preimage (euclideanSpaceEquiv (a + b)).symm.continuous) (hmt α).1.1
      (hmt α).1.2 (fun v hv => by simpa using hv) k (z := Fin.append x y)
      (by rwa [blockScale_firstBlock_append, zero_smul]) s
    have hlim := hTf.mul_const ((β α : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x s)
    rw [Pi.smul_apply, smul_eq_mul]
    refine tendsto_nhds_unique hTα (hlim.congr fun N => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [htaylor, (mem_generalizedTaylorPolynomialSpace.1 (hGmem d α)).2.2, hG,
      blockComponent_splitPiece hQ' cα (c d) α,
      cliffordCoordinates_splitLead β (fun α y => (hQ α).2.1 y) cα (c d) α x y, Pi.smul_apply,
      smul_eq_mul]

end Expansion

end CliffordAnalysis
