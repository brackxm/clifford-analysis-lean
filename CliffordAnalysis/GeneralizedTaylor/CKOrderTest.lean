/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CauchyKernelTerms
public import CliffordAnalysis.CKSmooth.AxialUniquenessClifford
public import CliffordAnalysis.Polynomial.PositionPowerDirac
public import CliffordAnalysis.Polynomial.Almansi
public import CliffordAnalysis.Spherical.Restriction

/-!
# The test functions `ψ = T_k⁻¹(φ)` of Theorem 5.4.2 for polynomial `φ`

[DSS92, II.5.4, proof of Theorem 5.4.2, (5.5)–(5.6), pp. 275–276; II.5.1, Theorem 5.1.3 (ii),
p. 268], `q = 1`, in the `(x₀, x)` model. The source pairs `f ∈ L_{l,k}` with
`ψ = T_k⁻¹(φ) ∈ T_{r,k}(U)`, the generalized Taylor function of order `k` whose coefficient is
`φ`, and uses that on `S_ρ × U` it splits as `ψ¹_ρ − ψ²_ρ ξ` with `ρ^{−k} ψ¹_ρ → φ`,
`ρ^{−k} ψ²_ρ → 0` (5.5). For `φ(x₀) Pₖ(x)` with `φ` a real polynomial of degree `≤ N` and
`Pₖ ∈ M⁺(n, k)`, the generalized CK extension is the finite sum

`GCK_k[φ Pₖ](x₀, x) = ∑_{j ≤ N} φ⁽ʲ⁾(x₀)/Π_j · xʲ Pₖ(x)`,   `Π_j = κ(1) ⋯ κ(j)`,

`κ(t)` the constant of `D(xᵗ Pₖ) = −κ(t) x^{t−1} Pₖ` (`positionPowerDiracConstant`):

* `generalizedCKOrderConst`, `generalizedCKOrderConst_pos`, `generalizedCKOrderConst_ne_zero` —
  `Π_j`, positive for `n ≥ 1`.
* `smoothCKDirac_smul_realize` — `(∂₀ + D)(a(x₀) Q(x)) = a′(x₀) Q(x) + a(x₀) (D Q)(x)`.
* `generalizedCKOrderPoly`, `smoothCKDirac_generalizedCKOrderPoly` — **`GCK_k[φ Pₖ]` is monogenic**
  for `∂₀ + D` on `ℝ^{n+1}`: the terms telescope, `φ⁽ᴺ⁺¹⁾ = 0`.
* `generalizedCKOrderPolyRight`, `smoothCKRightDirac_generalizedCKOrderPolyRight` — its reverse
  `∑_j φ⁽ʲ⁾/Π_j P̃ₖ xʲ` is right monogenic: the source's `ψ = T_k⁻¹(φ)`.
* `generalizedCKOrderPolyEven`, `generalizedCKOrderPolyOdd`,
  `generalizedCKOrderPolyEven_add_generalizedCKOrderPolyOdd` — the parts even and odd in `x`.
* `generalizedCKOrderPoly_smul_unit` — on the sphere of radius `ρ > 0`,
  `ρ^{−k} GCK_k[φ Pₖ](x₀, ρξ) = ∑_j ρʲ φ⁽ʲ⁾(x₀)/Π_j ξʲ Pₖ(ξ)`, by homogeneity.
* `tendstoUniformlyOn_sum_pow_smul` — `∑_{j<N} ρʲ c_j(t) → c_0(t)` uniformly on a set where the
  `c_j` are bounded.
* `generalizedCKSphereEvenCoeff`, `generalizedCKSphereOddCoeff`,
  `generalizedCKOrderPolyRight_smul_unit` — **the right version on the spheres**:
  `ψ(t, ρξ) = ρᵏ (A_ρ(t) P̃ₖ(ξ) + B_ρ(t) P̃ₖ(ξ) ξ)` with real `A_ρ`, `B_ρ` (`ι_pow_two_mul_of_unit`:
  `ξ^{2i} = (−1)^i`; `cliffordReverse_pow`).
* `tendstoUniformlyOn_generalizedCKOrderPoly`, `tendstoUniformlyOn_generalizedCKOrderPolyOdd` —
  **(5.5)–(5.6)**: uniformly for `x₀` in a compact interval, `ρ^{−k} ψ(x₀, ρξ) → φ(x₀) Pₖ(ξ)` and
  the part odd in `ξ` (the source's `ψ²_ρ ξ`), `ρ^{−k} ψ_odd(x₀, ρξ) → 0`, as `ρ → 0+`; the even
  part (the source's `ψ¹_ρ`) tends to `φ Pₖ(ξ)` (`tendstoUniformlyOn_generalizedCKOrderPolyEven`).

## Deviations from the source

The source's `φ` is analytic, `M_r^+(p, k; C)`-valued, on a neighbourhood of `K`; here `φ` is a
real polynomial times one `Pₖ` (finite sums of these are linear combinations), so that the
generalized CK extension is a finite sum, monogenic on all of `ℝ^{n+1}`; the left version is
constructed and the right one obtained by reversion. The decomposition of (5.5) is the split of
the sum by the parity of `j`, `ξ^{2i} = (−1)^i`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Metric
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- `Π_j = κ(1) ⋯ κ(j)`. -/
def generalizedCKOrderConst (n k : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => generalizedCKOrderConst n k j * positionPowerDiracConstant n k (j + 1)

theorem generalizedCKOrderConst_pos (hn : 0 < n) (k : ℕ) : ∀ j, 0 < generalizedCKOrderConst n k j
  | 0 => one_pos
  | j + 1 => mul_pos (generalizedCKOrderConst_pos hn k j)
      (positionPowerDiracConstant_succ_pos hn k j)

theorem generalizedCKOrderConst_ne_zero (hn : 0 < n) (k j : ℕ) :
    generalizedCKOrderConst n k j ≠ 0 :=
  (generalizedCKOrderConst_pos hn k j).ne'

/-- **`(∂₀ + D)(a(x₀) Q(x)) = a′(x₀) Q(x) + a(x₀) (D Q)(x)`** for `a` real differentiable and
`Q` a polynomial. -/
theorem smoothCKDirac_smul_realize {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    (Q : CliffordPolynomial n) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (fun q => a q.1 • cliffordPolynomialRealize n Q q.2) p =
      deriv a p.1 • cliffordPolynomialRealize n Q p.2 +
        a p.1 • cliffordPolynomialRealize n (polynomialDirac Q) p.2 := by
  rw [smoothCKDirac, smoothCKSpatialDirac]
  congr 1
  · rw [smoothCKTimeDerivative, LinearEquiv.symm_apply_eq]
    funext s
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact deriv_mul_const (ha p.1) _
  · have hd : DifferentiableAt ℝ (cliffordCoordinates (cliffordPolynomialRealize n Q)) p.2 :=
      ((cliffordPolynomialRealize_smooth Q).differentiable (by simp)) p.2
    show smoothDirac (fun y => a p.1 • cliffordPolynomialRealize n Q y) p.2 = _
    rw [smoothDirac_const_smul_apply hd, smoothDirac_cliffordPolynomialRealize]

section Extension

variable (n) (k N : ℕ) (P : CliffordPolynomial n) (φ : ℝ → ℝ)

/-- **The generalized CK extension of `φ(x₀) Pₖ(x)`** for `φ` of degree `≤ N`:
`∑_{j ≤ N} φ⁽ʲ⁾(x₀)/Π_j xʲ Pₖ(x)`. -/
def generalizedCKOrderPoly (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  ∑ j ∈ Finset.range (N + 1), (iteratedDeriv j φ p.1 / generalizedCKOrderConst n k j) •
    cliffordPolynomialRealize n (polynomialPositionPower j P) p.2

/-- Its terms odd in `x`, the source's `ψ²_ρ ξ` on the spheres. -/
def generalizedCKOrderPolyOdd (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  ∑ j ∈ Finset.range (N + 1) with Odd j, (iteratedDeriv j φ p.1 / generalizedCKOrderConst n k j) •
    cliffordPolynomialRealize n (polynomialPositionPower j P) p.2

/-- Its terms even in `x`, the source's `ψ¹_ρ` on the spheres. -/
def generalizedCKOrderPolyEven (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  ∑ j ∈ Finset.range (N + 1) with ¬Odd j, (iteratedDeriv j φ p.1 / generalizedCKOrderConst n k j) •
    cliffordPolynomialRealize n (polynomialPositionPower j P) p.2

/-- The right monogenic version `∑_j φ⁽ʲ⁾/Π_j P̃ₖ xʲ`, the reverse: the source's `ψ = T_k⁻¹(φ)`. -/
def generalizedCKOrderPolyRight (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  CliffordAlgebra.reverse (generalizedCKOrderPoly n k N P φ p)

theorem generalizedCKOrderPolyEven_add_generalizedCKOrderPolyOdd (p : ℝ × EuclideanPoint n) :
    generalizedCKOrderPolyEven n k N P φ p + generalizedCKOrderPolyOdd n k N P φ p =
        generalizedCKOrderPoly n k N P φ p := by
  rw [generalizedCKOrderPolyEven, generalizedCKOrderPolyOdd, generalizedCKOrderPoly]
  exact Finset.sum_filter_not_add_sum_filter _ _ _

end Extension

variable {k N : ℕ} {P : CliffordPolynomial n} {φ : ℝ → ℝ}

/-- **`GCK_k[φ Pₖ]` is monogenic**: `(∂₀ + D) GCK_k[φ Pₖ] = 0` on `ℝ^{n+1}`, for `Pₖ` homogeneous
monogenic of degree `k`, `n ≥ 1`, and `φ` smooth with `φ⁽ᴺ⁺¹⁾ = 0` (a polynomial of degree
`≤ N`). -/
theorem smoothCKDirac_generalizedCKOrderPoly (hn : 0 < n)
    (hP : P ∈ homogeneousMonogenicSubmodule n k)
    (hφ : ContDiff ℝ ∞ φ) (hN : ∀ t, iteratedDeriv (N + 1) φ t = 0)
    (p : ℝ × EuclideanPoint n) : smoothCKDirac (generalizedCKOrderPoly n k N P φ) p = 0 := by
  obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hdiffj : ∀ j, Differentiable ℝ (fun t => iteratedDeriv j φ t /
      generalizedCKOrderConst n k j) :=
    fun j => (hφ.differentiable_iteratedDeriv j
      (by exact_mod_cast ENat.natCast_lt_top j)).div_const _
  have hderiv : ∀ j t, deriv (fun t => iteratedDeriv j φ t / generalizedCKOrderConst n k j) t =
      iteratedDeriv (j + 1) φ t / generalizedCKOrderConst n k j := fun j t => by
    rw [deriv_div_const, iteratedDeriv_succ]
  set G : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun j q =>
    (iteratedDeriv j φ q.1 / generalizedCKOrderConst n k j) •
      cliffordPolynomialRealize n (polynomialPositionPower j P) q.2 with hG
  have hGd : ∀ j ∈ Finset.range (N + 1), DifferentiableAt ℝ (ckCoordinates (G j)) p := by
    intro j _
    have hc : ckCoordinates (G j) = fun q => (iteratedDeriv j φ q.1 /
        generalizedCKOrderConst n k j) •
        cliffordCoordinates (cliffordPolynomialRealize n (polynomialPositionPower j P)) q.2 := by
      funext q; simp [hG, ckCoordinates, cliffordCoordinates_apply]
    rw [hc]
    exact ((hdiffj j).comp differentiable_fst).smul
      (((cliffordPolynomialRealize_smooth _).differentiable (by simp)).comp differentiable_snd) p
  have hsum := smoothCKDirac_sum_mul_const (Finset.range (N + 1)) (G := G) (fun _ => 1) hGd
  simp only [mul_one] at hsum
  have hfun : generalizedCKOrderPoly n k N P φ = fun q => ∑ j ∈ Finset.range (N + 1), G j q := rfl
  rw [hfun, hsum]
  -- telescoping
  set B : ℕ → EuclideanCliffordAlgebra n := fun j => match j with
    | 0 => 0
    | i + 1 => (iteratedDeriv (i + 1) φ p.1 / generalizedCKOrderConst n k i) •
        cliffordPolynomialRealize n (polynomialPositionPower i P) p.2 with hB
  have hterm : ∀ j, smoothCKDirac (G j) p = B (j + 1) - B j := by
    intro j
    rw [hG]
    dsimp only
    rw [smoothCKDirac_smul_realize (hdiffj j), hderiv]
    rcases j with _ | i
    · rw [show polynomialPositionPower 0 P = P from rfl, show polynomialDirac P = 0 from hmono]
      simp [hB]
    · rw [polynomialDirac_polynomialPositionPower_succ hhom hmono i]
      simp only [map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, smul_neg, smul_smul]
      have hc : iteratedDeriv (i + 1) φ p.1 / generalizedCKOrderConst n k (i + 1) *
          positionPowerDiracConstant n k (i + 1) =
          iteratedDeriv (i + 1) φ p.1 / generalizedCKOrderConst n k i := by
        rw [generalizedCKOrderConst]
        field_simp [generalizedCKOrderConst_ne_zero hn k i,
            (positionPowerDiracConstant_succ_pos hn k i).ne']
      simp only [hB, hc]
      abel
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_range_sub]
  simp [hB, hN]

/-- **The right version is right monogenic**: `GCK_k[φ Pₖ]˜ (∂₀ + D_r) = 0`, the source's
`ψ = T_k⁻¹(φ) ∈ T_{r,k}`. -/
theorem smoothCKRightDirac_generalizedCKOrderPolyRight (hn : 0 < n)
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (hφ : ContDiff ℝ ∞ φ)
    (hN : ∀ t, iteratedDeriv (N + 1) φ t = 0) (p : ℝ × EuclideanPoint n) :
    smoothCKRightDirac (generalizedCKOrderPolyRight n k N P φ) p = 0 := by
  have hd0 : DifferentiableAt ℝ (cliffordCoordinates fun x =>
      generalizedCKOrderPoly n k N P φ (p.1, x))
      p.2 := by
    have hc : (cliffordCoordinates fun x => generalizedCKOrderPoly n k N P φ (p.1, x)) =
        fun x => ∑ j ∈ Finset.range (N + 1), (iteratedDeriv j φ p.1 /
            generalizedCKOrderConst n k j) •
          cliffordCoordinates (cliffordPolynomialRealize n (polynomialPositionPower j P)) x := by
      funext x
      simp [generalizedCKOrderPoly, cliffordCoordinates_apply]
    rw [hc]
    exact DifferentiableAt.fun_sum fun j _ =>
      (((cliffordPolynomialRealize_smooth _).differentiable (by simp)) p.2).fun_const_smul _
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun x =>
      generalizedCKOrderPolyRight n k N P φ (p.1, x))
      p.2 := by
    have hc : (cliffordCoordinates fun x => generalizedCKOrderPolyRight n k N P φ (p.1, x)) =
        cliffordCoordinates (smoothReverse fun x =>
            generalizedCKOrderPoly n k N P φ (p.1, x)) := rfl
    rw [hc, cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv n).differentiableAt.comp _ hd0
  rw [smoothCKRightDirac_eq_reverse_smoothCKDirac hd]
  have hrev : (fun q => CliffordAlgebra.reverse (generalizedCKOrderPolyRight n k N P φ q)) =
      generalizedCKOrderPoly n k N P φ := by
    funext q; simp [generalizedCKOrderPolyRight]
  rw [hrev, smoothCKDirac_generalizedCKOrderPoly hn hP hφ hN, map_zero]

/-! ## The limits (5.5)–(5.6) -/

/-- **A polynomial in `ρ` tends uniformly to its constant term**: `∑_{j ≤ N} ρʲ c_j(t) → c_0(t)` as
`ρ → 0`, uniformly on a set where every `c_j` is bounded. -/
theorem tendstoUniformlyOn_sum_pow_smul {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set α} (N : ℕ) (c : ℕ → α → V) (hc : ∀ j, ∃ M, ∀ t ∈ S, ‖c j t‖ ≤ M) :
    TendstoUniformlyOn (fun ρ : ℝ => fun t => ∑ j ∈ Finset.range (N + 1), ρ ^ j • c j t) (c 0)
      (𝓝 0) S := by
  choose M hM using hc
  set C : ℝ := ∑ j ∈ Finset.range N, |M (j + 1)| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => abs_nonneg _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < min 1 (ε / (C + 1)) := lt_min one_pos (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ρ hρ t ht
  rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff] at hρ
  rw [Finset.sum_range_succ', pow_zero, one_smul, dist_eq_norm, sub_add_cancel_right, norm_neg]
  calc ‖∑ j ∈ Finset.range N, ρ ^ (j + 1) • c (j + 1) t‖
      ≤ ∑ j ∈ Finset.range N, |ρ| * |M (j + 1)| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        have h1 : |ρ| ^ (j + 1) ≤ |ρ| := by
          calc |ρ| ^ (j + 1) = |ρ| * |ρ| ^ j := by ring
            _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left
                (pow_le_one₀ (abs_nonneg _) hρ.1.le) (abs_nonneg _)
            _ = |ρ| := mul_one _
        exact mul_le_mul h1 ((hM _ t ht).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
    _ = |ρ| * C := by rw [hC, Finset.mul_sum]
    _ ≤ ε / (C + 1) * C := mul_le_mul_of_nonneg_right hρ.2.le hC0
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

/-- **`GCK_k[φ Pₖ]` on the spheres, by homogeneity**: for `ρ > 0`,
`ρ^{−k} GCK_k[φ Pₖ](t, ρξ) = ∑_j ρʲ φ⁽ʲ⁾(t)/Π_j ξʲ Pₖ(ξ)`, in coordinates. -/
theorem generalizedCKOrderPoly_smul_unit (hP : P ∈ homogeneousCliffordSubmodule n k) {ρ : ℝ}
    (hρ : 0 < ρ)
    (ξ : EuclideanPoint n) (t : ℝ) (S : ℕ → Prop) [DecidablePred S] :
    (ρ ^ k)⁻¹ • 𝔈 (∑ j ∈ Finset.range (N + 1) with S j,
        (iteratedDeriv j φ t / generalizedCKOrderConst n k j) •
          cliffordPolynomialRealize n (polynomialPositionPower j P) (ρ • ξ)) =
      ∑ j ∈ Finset.range (N + 1), ρ ^ j • (if S j then
        𝔈 ((iteratedDeriv j φ t / generalizedCKOrderConst n k j) •
          cliffordPolynomialRealize n (polynomialPositionPower j P) ξ) else 0) := by
  rw [Finset.sum_filter, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
      (polynomialPositionPower_mem_homogeneous j hP)]
    simp only [map_smul, smul_smul]
    congr 1
    rw [pow_add]
    field_simp
  · simp

theorem exists_bound_generalizedCKOrderPoly_coeff (hφ : ContDiff ℝ ∞ φ) (ξ : EuclideanPoint n)
    (a b : ℝ) (S : ℕ → Prop) [DecidablePred S] (j : ℕ) :
    ∃ M, ∀ t ∈ Icc a b, ‖(if S j then 𝔈 ((iteratedDeriv j φ t / generalizedCKOrderConst n k j) •
      cliffordPolynomialRealize n (polynomialPositionPower j P) ξ) else 0)‖ ≤ M := by
  have hc : Continuous fun t => 𝔈 ((iteratedDeriv j φ t / generalizedCKOrderConst n k j) •
      cliffordPolynomialRealize n (polynomialPositionPower j P) ξ) := by
    simp only [map_smul]
    exact ((hφ.continuous_iteratedDeriv j (by exact_mod_cast le_top)).div_const _).smul
      continuous_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, fun t ht => ?_⟩
  split_ifs
  · exact (hM t ht).trans (le_max_left _ _)
  · simp

/-- **(5.5)**: uniformly for `t ∈ [a, b]`, `ρ^{−k} GCK_k[φ Pₖ](t, ρξ) → φ(t) Pₖ(ξ)` as
`ρ → 0+`. -/
theorem tendstoUniformlyOn_generalizedCKOrderPoly (hP : P ∈ homogeneousCliffordSubmodule n k)
    (hφ : ContDiff ℝ ∞ φ) (ξ : EuclideanPoint n) (a b : ℝ) :
    TendstoUniformlyOn (fun ρ : ℝ => fun t => (ρ ^ k)⁻¹ •
        𝔈 (generalizedCKOrderPoly n k N P φ (t, ρ • ξ)))
      (fun t => 𝔈 (φ t • cliffordPolynomialRealize n P ξ)) (𝓝[>] 0) (Icc a b) := by
  have h := (tendstoUniformlyOn_sum_pow_smul N _ (exists_bound_generalizedCKOrderPoly_coeff (k := k)
    (P := P) hφ ξ a b (fun _ => True)))
  replace h : TendstoUniformlyOn _ _ (𝓝[>] (0 : ℝ)) _ := fun u hu =>
    (h u hu).filter_mono nhdsWithin_le_nhds
  refine (h.congr ?_).congr_right fun t _ => ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ t _
    have e := generalizedCKOrderPoly_smul_unit (N := N) (φ := φ) hP hρ ξ t (fun _ => True)
    simp only [Finset.filter_true] at e
    exact e.symm
  · simp [generalizedCKOrderConst, polynomialPositionPower]

/-- **(5.6)**: uniformly for `t ∈ [a, b]`, the part of `ρ^{−k} GCK_k[φ Pₖ](t, ρξ)` odd in `ξ`
(the source's `ρ^{−k} ψ²_ρ ξ`) tends to `0` as `ρ → 0+`. -/
theorem tendstoUniformlyOn_generalizedCKOrderPolyOdd (hP : P ∈ homogeneousCliffordSubmodule n k)
    (hφ : ContDiff ℝ ∞ φ) (ξ : EuclideanPoint n) (a b : ℝ) :
    TendstoUniformlyOn
      (fun ρ : ℝ => fun t => (ρ ^ k)⁻¹ • 𝔈 (generalizedCKOrderPolyOdd n k N P φ (t, ρ • ξ)))
      (fun _ => 0) (𝓝[>] 0) (Icc a b) := by
  have h := (tendstoUniformlyOn_sum_pow_smul N _ (exists_bound_generalizedCKOrderPoly_coeff (k := k)
    (P := P) hφ ξ a b (fun j => Odd j)))
  replace h : TendstoUniformlyOn _ _ (𝓝[>] (0 : ℝ)) _ := fun u hu =>
    (h u hu).filter_mono nhdsWithin_le_nhds
  refine (h.congr ?_).congr_right fun t _ => ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ t _
    exact (generalizedCKOrderPoly_smul_unit (N := N) (φ := φ) hP hρ ξ t (fun j => Odd j)).symm
  · simp

/-- **(5.5) for the even part**: uniformly for `t ∈ [a, b]`, the part of
`ρ^{−k} GCK_k[φ Pₖ](t, ρξ)` even in `ξ` (the source's `ρ^{−k} ψ¹_ρ`) tends to `φ(t) Pₖ(ξ)`. -/
theorem tendstoUniformlyOn_generalizedCKOrderPolyEven (hP : P ∈ homogeneousCliffordSubmodule n k)
    (hφ : ContDiff ℝ ∞ φ) (ξ : EuclideanPoint n) (a b : ℝ) :
    TendstoUniformlyOn
      (fun ρ : ℝ => fun t => (ρ ^ k)⁻¹ • 𝔈 (generalizedCKOrderPolyEven n k N P φ (t, ρ • ξ)))
      (fun t => 𝔈 (φ t • cliffordPolynomialRealize n P ξ)) (𝓝[>] 0) (Icc a b) := by
  have h := (tendstoUniformlyOn_generalizedCKOrderPoly (N := N) hP hφ ξ a b).sub
    (tendstoUniformlyOn_generalizedCKOrderPolyOdd (N := N) hP hφ ξ a b)
  refine (h.congr (Eventually.of_forall fun ρ t _ => ?_)).congr_right fun t _ => ?_
  · simp only [Pi.sub_apply]
    rw [← smul_sub, ← map_sub, ← generalizedCKOrderPolyEven_add_generalizedCKOrderPolyOdd,
        add_sub_cancel_right]
  · simp

/-! ## The right version on the spheres -/

/-- The scalar coefficient of `P̃ₖ(ξ)` in `ρ^{−k} GCK_k[φ Pₖ]˜(t, ρξ)`: the terms even in `ξ`,
`∑_{j even} ρʲ (−1)^{j/2} φ⁽ʲ⁾(t)/Π_j`. -/
def generalizedCKSphereEvenCoeff (n k N : ℕ) (φ : ℝ → ℝ) (ρ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    ρ ^ j * (if Odd j then 0 else (-1) ^ (j / 2) *
        (iteratedDeriv j φ t / generalizedCKOrderConst n k j))

/-- The scalar coefficient of `P̃ₖ(ξ) ξ`: the terms odd in `ξ`,
`∑_{j odd} ρʲ (−1)^{(j−1)/2} φ⁽ʲ⁾(t)/Π_j`. -/
def generalizedCKSphereOddCoeff (n k N : ℕ) (φ : ℝ → ℝ) (ρ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    ρ ^ j * (if Odd j then (-1) ^ (j / 2) * (iteratedDeriv j φ t /
        generalizedCKOrderConst n k j) else 0)

theorem ι_pow_two_mul_of_unit {ξ : EuclideanPoint n} (hξ : euclideanSqNorm ξ = 1) (i : ℕ) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) ξ ^ (2 * i) =
      ((-1 : ℝ) ^ i) • (1 : EuclideanCliffordAlgebra n) := by
  rw [pow_mul, sq, ι_mul_ι_self, hξ, smul_pow, one_pow]

theorem cliffordReverse_pow (a : EuclideanCliffordAlgebra n) (j : ℕ) :
    CliffordAlgebra.reverse (a ^ j) = CliffordAlgebra.reverse a ^ j := by
  induction j with
  | zero => simp [CliffordAlgebra.reverse.map_one]
  | succ j ih => rw [pow_succ, CliffordAlgebra.reverse.map_mul, ih, ← pow_succ']

/-- **The right version on the spheres**: for `ρ > 0` and `|ξ| = 1`,
`GCK_k[φ Pₖ]˜(t, ρξ) = ρᵏ (A_ρ(t) P̃ₖ(ξ) + B_ρ(t) P̃ₖ(ξ) ξ)` with the real coefficients
`A_ρ = generalizedCKSphereEvenCoeff`, `B_ρ = generalizedCKSphereOddCoeff`: the source's
`ψ¹_ρ − ψ²_ρ ξ`. -/
theorem generalizedCKOrderPolyRight_smul_unit (hP : P ∈ homogeneousCliffordSubmodule n k) {ρ : ℝ}
    (ξ : EuclideanPoint n) (hξ : euclideanSqNorm ξ = 1) (t : ℝ) :
    generalizedCKOrderPolyRight n k N P φ (t, ρ • ξ) = ρ ^ k •
      (generalizedCKSphereEvenCoeff n k N φ ρ t • CliffordAlgebra.reverse
          (cliffordPolynomialRealize n P ξ) +
        generalizedCKSphereOddCoeff n k N φ ρ t • (CliffordAlgebra.reverse
            (cliffordPolynomialRealize n P ξ) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) ξ)) := by
  simp only [generalizedCKOrderPolyRight, generalizedCKOrderPoly, generalizedCKSphereEvenCoeff,
      generalizedCKSphereOddCoeff, map_sum,
    map_smul, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
    (polynomialPositionPower_mem_homogeneous j hP),
    cliffordPolynomialRealize_polynomialPositionPower, map_smul, CliffordAlgebra.reverse.map_mul,
    cliffordReverse_pow, CliffordAlgebra.reverse_ι]
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · have hodd : ¬Odd (2 * i) := Nat.not_odd_iff_even.2 (even_two_mul i)
    rw [ι_pow_two_mul_of_unit hξ, mul_smul_comm, mul_one]
    simp only [hodd, ite_false, Nat.mul_div_cancel_left i two_pos]
    module
  · have hodd : Odd (2 * i + 1) := odd_two_mul_add_one i
    have hdiv : (2 * i + 1) / 2 = i := by omega
    rw [pow_succ, ι_pow_two_mul_of_unit hξ, smul_mul_assoc, one_mul, mul_smul_comm]
    simp only [hodd, ite_true, hdiv]
    module

end CliffordAnalysis
