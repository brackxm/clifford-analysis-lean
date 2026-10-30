/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Series
public import CliffordAnalysis.Spherical.GeneralizedTaylor
public import CliffordAnalysis.Harmonic.HarmonicRegularity

/-!
# The generalized Taylor coefficients of a monogenic function on a ball

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, `f` monogenic on an open set containing `B(0, R)` and
`f_k` its generalized Taylor functions (`GeneralizedTaylor/Series.lean`), the generalized Taylor
coefficient `T_k(f)(x, y) = lim_{t→0+} t^{−k} f_k(t x, y)` exists at every `(x, y)` with
`(0, y) ∈ B(0, R)`, is homogeneous of degree `k` in `x`, and for each `y` is an inner spherical
monogenic of degree `k` in `x` — [DSS92, II.5.2, Theorem 5.2.2 (ii), p. 269; II.5.1, Definition 5.1.4
and Theorem 5.1.3 (i), p. 268] on a ball about the origin.

The polynomials `∑_{d<N} Π(k) f_d` have no part of `x`-degree below `k`
(`blockComponent_blockProjection_eq_zero`), so along `t ↦ (t x, y)` their derivatives of order
below `k` vanish at `t = 0` (`iteratedDeriv_blockScale_eq_zero`); the iterated directional derivatives
of the partial sums converge to those of `f_k` (`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`),
so those of `f_k` vanish too, and Taylor's theorem in `t` gives the limit
(`tendsto_div_pow_of_iteratedDeriv_eq_zero`).

* `contDiffOn_iteratedDirDeriv`, `iteratedDeriv_line_eqOn` — iterated directional derivatives of a
  function smooth on an open set, and the derivatives of `t ↦ u(v₀ + t w)` as `∂_w^j u`, locally.
* `tendsto_div_pow_of_iteratedDeriv_eq_zero` — `g(t)/tᵏ → g^{(k)}(0)/k!` when `g^{(j)}(0) = 0`, `j < k`.
* `generalizedTaylorCoefficient`, `tendsto_generalizedTaylorFunction_div_pow`,
  `tendsto_generalizedTaylorCoefficient` — **`t^{−k} f_k(t x, y) → T_k(f)(x, y) = (1/k!) ∂_t^k f_k(t x, y)|_{t=0}`**.
* `generalizedTaylorCoefficient_blockScale` — `T_k(f)(r x, y) = r^k T_k(f)(x, y)`, `r > 0`.
* `iteratedDeriv_blockScale`, `blockComponent_blockProjection_self_mem`,
  `tendsto_iteratedDeriv_blockScale_partialSum` — for polynomials `∂_t^j` at `0` along `(t x, y)` is
  `j!` times the part of `x`-degree `j`; that of `Π(k) G` of degree `k` is monogenic of degree `k` in
  `x`; the derivatives of the partial sums converge to those of `f_k`.
* `exists_generalizedTaylorCoefficient_eq` — **`T_k(f)(·, y)` is an inner spherical monogenic of degree
  `k` in `x`**: `T_k(f)(x, y) = P(x, y)` with `∂_x P = 0`, `E_x P = k P`, as a pointwise limit in a
  finite-dimensional, hence closed, space of functions of `x`.

## Deviations from the source

A ball about the origin; the limit through Taylor's theorem in `t` rather than the source's formula
`r^k lim ρ^{−k} P(k) f(ρ, ξ, y)`. That `f` is determined by its coefficients is
`GeneralizedTaylor/Uniqueness.lean`.

Values are compared through their coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric
open scoped ContDiff

namespace CliffordAnalysis

/-! ## Derivatives along a line, locally -/

section Line

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The iterated directional derivatives of a function smooth on an open set are smooth there. -/
theorem contDiffOn_iteratedDirDeriv {U : Set 𝔼} (hU : IsOpen U) {u : 𝔼 → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (vs : List 𝔼) : ContDiffOn ℝ ∞ (iteratedDirDeriv vs u) U := by
  induction vs with
  | nil => exact hu
  | cons v vs ih =>
      rw [iteratedDirDeriv_cons]
      exact (ih.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

/-- **Along a line, locally**: if `u` is smooth on an open `U` containing `v₀ + t w` for `t` in an open
`I`, then the `j`-th derivative of `t ↦ u(v₀ + t w)` is `∂_w^j u(v₀ + t w)` on `I`. -/
theorem iteratedDeriv_line_eqOn {U : Set 𝔼} (hU : IsOpen U) {u : 𝔼 → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (v₀ w : 𝔼) {I : Set ℝ} (hI : IsOpen I)
    (hIU : ∀ t ∈ I, v₀ + t • w ∈ U) (j : ℕ) :
    Set.EqOn (iteratedDeriv j fun t => u (v₀ + t • w))
      (fun t => iteratedDirDeriv (List.replicate j w) u (v₀ + t • w)) I := by
  induction j with
  | zero => intro t _; simp [iteratedDirDeriv]
  | succ j ih =>
      intro t ht
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs => ih hs)]
      have hd : DifferentiableAt ℝ (iteratedDirDeriv (List.replicate j w) u) (v₀ + t • w) :=
        ((contDiffOn_iteratedDirDeriv hU hu _).differentiableOn (by simp)).differentiableAt
          (hU.mem_nhds (hIU t ht))
      have hl : HasDerivAt (fun s : ℝ => v₀ + s • w) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add v₀
      exact (hd.hasFDerivAt.comp_hasDerivAt t hl).deriv.trans (by
        rw [List.replicate_succ, iteratedDirDeriv_cons])

end Line

/-! ## Polynomials of first degree `k` vanish to order `k` on the axis -/

/-- The `j`-th derivative at `0` of `t ↦ ∑_{e ≤ D} c_e tᵉ` is `j! c_j` (with `c_j = 0` for `j > D`). -/
theorem iteratedDeriv_sum_pow_mul (D : ℕ) (c : ℕ → ℝ) {j : ℕ} (hj : D < j → c j = 0) :
    iteratedDeriv j (fun t : ℝ => ∑ e ∈ Finset.range (D + 1), t ^ e * c e) 0 = j.factorial * c j := by
  set p : Polynomial ℝ := ∑ e ∈ Finset.range (D + 1), Polynomial.C (c e) * Polynomial.X ^ e
  have hp : (fun t : ℝ => ∑ e ∈ Finset.range (D + 1), t ^ e * c e) = fun t => p.eval t := by
    funext t
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun e _ => by simp only [Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]; ring
  have hit : ∀ (j : ℕ) (q : Polynomial ℝ),
      iteratedDeriv j (fun t => q.eval t) = fun t => (Polynomial.derivative^[j] q).eval t := by
    intro j
    induction j with
    | zero => intro q; simp
    | succ j ih =>
        intro q
        rw [iteratedDeriv_succ', show deriv (fun t => q.eval t) = fun t => q.derivative.eval t from
          funext fun t => Polynomial.deriv q, ih, Function.iterate_succ_apply]
  have hc : p.coeff j = c j := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hjD : j ≤ D
    · rw [Finset.sum_eq_single j (fun e _ he => by simp [Ne.symm he]) (fun h => absurd
        (Finset.mem_range.2 (Nat.lt_succ_of_le hjD)) h)]
      simp
    · rw [hj (not_le.1 hjD)]
      exact Finset.sum_eq_zero fun e he => by
        simp only [ite_eq_right_iff]
        intro h; subst h; exact absurd (Nat.lt_succ_iff.1 (Finset.mem_range.1 he)) hjD
  rw [hp, hit]
  dsimp only
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, hc,
    Nat.descFactorial_self, nsmul_eq_mul]

variable {a b : ℕ}

/-- **`Π(k)` has no part of `x`-degree below `k`**: its pieces `r₁^{2i} x₁^σ P` have `x`-degree
`2i + σ + k`. -/
theorem blockComponent_blockProjection_eq_zero (ha : 0 < a) (hb : 0 < b) {k e : ℕ} (he : e < k)
    (G : CliffordPolynomial (a + b)) :
    blockComponent (firstBlock a b) e (blockProjection (twoBlocks a b) 0 k G) = 0 := by
  have hmem := polyaxialProjection_mem (singleBlock_disjoint (twoBlocks a b 0))
    (fun _ => twoBlocks_nonempty ha hb 0) (fun _ => k) G
  refine Submodule.iSup_induction _ (motive := fun H => blockComponent (firstBlock a b) e H = 0) hmem
    (fun t x hx => ?_) (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  obtain ⟨P, hP, rfl⟩ := hx
  have hEP := blockEuler_polyaxialFischerPiece (singleBlock_disjoint (twoBlocks a b 0)) (fun _ => k)
    (fun j => (hP j).2) t.1 t.2 0
  rw [show firstBlock a b = (fun _ : Fin 1 => twoBlocks a b 0) 0 from rfl,
    blockComponent_of_blockEuler hEP e]
  have hne : ((2 * t.1 0 + (t.2 0).toNat + k : ℕ) : ℝ) ≠ e := by
    intro h; have := Nat.cast_injective h; omega
  exact ite_eq_right_iff.2 fun h => absurd h hne

/-- **Along `t ↦ (t x, y)`, the `j`-th derivative at `0` is `j!` times the part of `x`-degree `j`**,
coordinatewise. -/
theorem iteratedDeriv_blockScale (F : CliffordPolynomial (a + b)) (z : EuclideanPoint (a + b))
    (s : Finset (Fin (a + b))) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => cliffordCoordinates (cliffordPolynomialRealize (a + b) F)
      (blockScale (firstBlock a b) t z) s) 0 =
      j.factorial * cliffordCoordinates (cliffordPolynomialRealize (a + b)
        (blockComponent (firstBlock a b) j F)) z s := by
  obtain ⟨D, hD⟩ := exists_blockComponent_eq_zero (firstBlock a b) F
  have hsum := sum_blockComponent (S := firstBlock a b) hD
  have hfun : (fun t : ℝ => cliffordCoordinates (cliffordPolynomialRealize (a + b) F)
      (blockScale (firstBlock a b) t z) s) = fun t => ∑ e ∈ Finset.range (D + 1), t ^ e *
        cliffordCoordinates (cliffordPolynomialRealize (a + b)
          (blockComponent (firstBlock a b) e F)) z s := by
    funext t
    conv_lhs => rw [← hsum]
    simp only [cliffordCoordinates_apply, map_sum, Finset.sum_apply,
      cliffordPolynomialRealize_blockScale_of_blockEuler _ (blockEuler_blockComponent _ _ _),
      map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact iteratedDeriv_sum_pow_mul D _ fun hj => by simp [hD j hj]

/-- **Along `t ↦ (t x, y)`, a polynomial with no part of `x`-degree below `k` vanishes to order `k`
at `t = 0`**, coordinatewise. -/
theorem iteratedDeriv_blockScale_eq_zero {F : CliffordPolynomial (a + b)} {k : ℕ}
    (hF : ∀ e < k, blockComponent (firstBlock a b) e F = 0) (z : EuclideanPoint (a + b))
    (s : Finset (Fin (a + b))) {j : ℕ} (hj : j < k) :
    iteratedDeriv j (fun t : ℝ => cliffordCoordinates (cliffordPolynomialRealize (a + b) F)
      (blockScale (firstBlock a b) t z) s) 0 = 0 := by
  rw [iteratedDeriv_blockScale, hF j hj]
  simp [cliffordCoordinates]

/-- **The part of `x`-degree `k` of `Π(k) G` is monogenic of degree `k` in `x`**: of the pieces
`r₁^{2i} x₁^σ P`, those of `x`-degree `k` have `i = 0`, `σ = 0`. -/
theorem blockComponent_blockProjection_self_mem (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (G : CliffordPolynomial (a + b)) :
    blockComponent (firstBlock a b) k (blockProjection (twoBlocks a b) 0 k G) ∈
      blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k := by
  have hmem := polyaxialProjection_mem (singleBlock_disjoint (twoBlocks a b 0))
    (fun _ => twoBlocks_nonempty ha hb 0) (fun _ => k) G
  refine Submodule.iSup_induction _ (motive := fun H => blockComponent (firstBlock a b) k H ∈
    blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) hmem
    (fun t x hx => ?_) (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by
      rw [map_add]; exact add_mem hx hy)
  obtain ⟨P, hP, rfl⟩ := hx
  have hEP := blockEuler_polyaxialFischerPiece (singleBlock_disjoint (twoBlocks a b 0)) (fun _ => k)
    (fun j => (hP j).2) t.1 t.2 0
  rw [show firstBlock a b = (fun _ : Fin 1 => twoBlocks a b 0) 0 from rfl,
    blockComponent_of_blockEuler hEP k]
  split_ifs with h
  · have h' : 2 * t.1 0 + (t.2 0).toNat = 0 := by
      have := Nat.cast_injective h; omega
    have hi : t.1 = 0 := Finsupp.ext fun j => by
      rw [Subsingleton.elim j 0, Finsupp.coe_zero, Pi.zero_apply]; omega
    have hs : t.2 = fun _ => false := by
      funext j; fin_cases j; cases h2 : t.2 0 <;> simp_all
    rw [hi, hs]
    simpa [polyaxialFischerPiece_apply, blockRadial_monomial, blockPositionMonomial,
      blockPositionProd, List.finRange_succ, blockRadial, polynomialScalarMul_one] using hP
  · exact zero_mem _

/-! ## A function vanishing to order `k` -/

/-- **A function vanishing to order `k` at `0`**: if the iterated derivatives of `g` are
differentiable on an open `I ∋ 0` and `g^{(j)}(0) = 0` for `j < k`, then
`g(t)/tᵏ → g^{(k)}(0)/k!` as `t → 0+` (Taylor's theorem with the remainder bound). -/
theorem tendsto_div_pow_of_iteratedDeriv_eq_zero {g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hI0 : (0 : ℝ) ∈ I) (hdiff : ∀ j, ∀ t ∈ I, DifferentiableAt ℝ (iteratedDeriv j g) t) {k : ℕ}
    (hvan : ∀ j < k, iteratedDeriv j g 0 = 0) :
    Tendsto (fun t => g t / t ^ k) (𝓝[>] 0) (𝓝 (iteratedDeriv k g 0 / k.factorial)) := by
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.1 hI 0 hI0
  have hδ : 0 < ε / 2 := half_pos hε
  have hIcc : Set.Icc 0 (ε / 2) ⊆ I := fun t ht => hεI (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
  have hcont : ContinuousOn (iteratedDeriv (k + 1) g) (Set.Icc 0 (ε / 2)) := fun t ht =>
    (hdiff (k + 1) t (hIcc ht)).continuousAt.continuousWithinAt
  obtain ⟨Bd, hBd⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hkey : ∀ t ∈ Set.Ioc 0 (ε / 2),
      |g t / t ^ k - iteratedDeriv k g 0 / k.factorial| ≤ Bd / (k + 1).factorial * t := by
    intro t ht
    have htk : 0 < t ^ k := pow_pos ht.1 k
    have hT := abs_sub_taylorSum_le (g := g) (t := t)
      (fun j s hs => hdiff j s (hIcc ⟨hs.1, hs.2.trans ht.2⟩)) k ht.1.le
      (fun s hs => by simpa [Real.norm_eq_abs] using hBd s ⟨hs.1, hs.2.trans ht.2⟩)
    have hsum : ∑ j ∈ Finset.range (k + 1), iteratedDeriv j g 0 * t ^ j / j.factorial =
        iteratedDeriv k g 0 * t ^ k / k.factorial := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
        rw [hvan j (Finset.mem_range.1 hj)]; simp, zero_add]
    rw [hsum] at hT
    have : g t / t ^ k - iteratedDeriv k g 0 / k.factorial =
        (g t - iteratedDeriv k g 0 * t ^ k / k.factorial) / t ^ k := by
      field_simp
    rw [this, abs_div, abs_of_pos htk, div_le_iff₀ htk]
    calc |g t - iteratedDeriv k g 0 * t ^ k / k.factorial| ≤ Bd * t ^ (k + 1) / (k + 1).factorial := hT
      _ = Bd / (k + 1).factorial * t * t ^ k := by rw [pow_succ]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlin : Tendsto (fun t : ℝ => Bd / (k + 1).factorial * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Bd / (k + 1).factorial * t) (𝓝 0) (𝓝 (Bd / (k + 1).factorial * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlin
  filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
  rw [Real.norm_eq_abs]
  exact hkey t ht

/-! ## The generalized Taylor coefficient as a limit -/

/-- **The generalized Taylor coefficient of order `k`** ([DSS92, II.5.1, Definition 5.1.4, p. 268]) of
`f`, at `z = (x, y)`, in coordinates: `T_k(f)(x, y) = (1/k!) ∂_t^k f_k(t x, y)|_{t=0}`, the limit of
`t^{−k} f_k(t x, y)` as `t → 0+` (`tendsto_generalizedTaylorCoefficient`). -/
def generalizedTaylorCoefficient (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b))
    (k : ℕ) (z : EuclideanPoint (a + b)) : EuclideanCliffordCoordinates (a + b) :=
  fun s => iteratedDeriv k (fun t : ℝ => cliffordCoordinates (generalizedTaylorFunction f k)
    (blockScale (firstBlock a b) t z) s) 0 / k.factorial

/-- Scaling a block twice: `(t (r x), y) = (t r x, y)`. -/
theorem blockScale_blockScale (S : Finset (Fin (a + b))) (t r : ℝ) (z : EuclideanPoint (a + b)) :
    blockScale S t (blockScale S r z) = blockScale S (t * r) z := by
  funext i
  simp only [blockScale]
  split_ifs <;> ring


/-- `(t x, y) = (0, y) + t (x, 0)`: scaling the first block is affine in the scale. -/
theorem blockScale_eq_add_smul (S : Finset (Fin (a + b))) (t : ℝ) (z : EuclideanPoint (a + b)) :
    blockScale S t z = blockScale S 0 z + t • (z - blockScale S 0 z) := by
  funext i
  simp only [blockScale, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  split_ifs <;> ring

section Coefficient

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hB

/-- **Along `t ↦ (t x, y)`, the derivatives at `0` of the partial sums `∑_{d<N} Π(k) f_d` converge to
those of `f_k`**, for `(0, y) ∈ B(0, R)`, coordinatewise: the iterated directional derivatives of
the partial sums converge locally uniformly (`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`). -/
theorem tendsto_iteratedDeriv_blockScale_partialSum (k j : ℕ) {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R)
    (s : Finset (Fin (a + b))) :
    Tendsto (fun N => iteratedDeriv j (fun t : ℝ => cliffordCoordinates (cliffordPolynomialRealize
        (a + b) (∑ d ∈ Finset.range N, blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d)))
        (blockScale (firstBlock a b) t z) s) 0) atTop
      (𝓝 (iteratedDeriv j (fun t : ℝ => cliffordCoordinates (generalizedTaylorFunction f k)
        (blockScale (firstBlock a b) t z) s) 0)) := by
  have hn : 2 ≤ a + b := by omega
  set e := euclideanSpaceEquiv (a + b)
  set B := ball (0 : EuclideanSpace ℝ (Fin (a + b))) R
  set v₀ := e.symm (blockScale (firstBlock a b) 0 z)
  set w := e.symm (z - blockScale (firstBlock a b) 0 z)
  have hline : ∀ t : ℝ, e.symm (blockScale (firstBlock a b) t z) = v₀ + t • w := fun t => by
    rw [blockScale_eq_add_smul, map_add, map_smul]
  have hR : 0 < R := (norm_nonneg v₀).trans_lt (mem_ball_zero_iff.1 hz)
  set Ω' : Set (EuclideanPoint (a + b)) := e.symm ⁻¹' B
  have hΩ' : IsOpen Ω' := isOpen_ball.preimage e.symm.continuous
  have hΩe : e ⁻¹' Ω' = B := by ext v; simp [Ω', e]
  have h0 : e 0 ∈ Ω := hB (mem_ball_self hR)
  set F : ℕ → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) := fun d =>
    cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d))
  have hF : ∀ d, CliffordContDiffOn 2 (F d) Ω' ∧ Set.EqOn (smoothDirac (F d)) 0 Ω' := fun d => by
    obtain ⟨hs, hd⟩ := polynomialMonogenic_realize_smoothMonogenic
      (polynomialMonogenic_blockProjection_twoBlocks ha hb k (taylorPolynomial_spec hn hΩ hf hD h0 d).1)
    exact ⟨(hs.cliffordContDiff 2).contDiffOn, fun x _ => by
      change smoothDirac (F d) x = 0
      rw [show F d = _ from rfl, hd]; rfl⟩
  have hlim : TendstoLocallyUniformlyOn
      (fun N => cliffordCoordinatesL2 (fun x => ∑ d ∈ Finset.range N, F d x))
      (cliffordCoordinatesL2 (generalizedTaylorFunction f k)) atTop (e ⁻¹' Ω') := by
    rw [hΩe]
    refine (tendstoLocallyUniformlyOn_generalizedTaylorFunction ha hb hΩ hf hD hB k).congr
      fun N v _ => ?_
    simp [F, cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  obtain ⟨hmono, hderiv⟩ := smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum hn hΩ' hF hlim
  set u : EuclideanSpace ℝ (Fin (a + b)) → ℝ := fun v =>
    cliffordCoordinatesL2 (generalizedTaylorFunction f k) v s
  have hu : ContDiffOn ℝ ∞ u B := by
    have hh := hmono.1.harmonicOnNhd hΩ' hmono.2
    rw [hΩe] at hh
    exact fun v hv => (contDiffAt_pi.1 (contDiffAt_of_harmonicAt_pi hn (hh v hv)) s).contDiffWithinAt
  set I : Set ℝ := {t | v₀ + t • w ∈ B}
  have hI : IsOpen I := isOpen_ball.preimage (by fun_prop)
  have hI0 : (0 : ℝ) ∈ I := by simpa [I] using hz
  have he : euclideanSpaceEquiv (a + b) = e := rfl
  have hφ : (fun t : ℝ => cliffordCoordinates (generalizedTaylorFunction f k)
      (blockScale (firstBlock a b) t z) s) = fun t => u (v₀ + t • w) := by
    funext t
    simp only [u, ← hline t, cliffordCoordinatesL2, he, ContinuousLinearEquiv.apply_symm_apply]
  have hline_eq := iteratedDeriv_line_eqOn (U := B) (u := u) isOpen_ball hu v₀ w hI
    (fun t ht => ht)
  rw [hφ, hline_eq j hI0]
  simp only [zero_smul, add_zero]
  have hv₀ : v₀ ∈ e ⁻¹' Ω' := by rw [hΩe]; exact hz
  refine ((hderiv s (List.replicate j w)).tendsto_at hv₀).congr fun N => ?_
  set G := ∑ d ∈ Finset.range N, blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d)
  have hG : (fun x => ∑ d ∈ Finset.range N, F d x) = cliffordPolynomialRealize (a + b) G := by
    funext x; simp [F, G, map_sum]
  have hGs : ContDiff ℝ ∞ (fun v => cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) G) v s) :=
    (contDiff_apply ℝ (fun _ => ℝ) s).comp ((cliffordPolynomialRealize_smooth G).comp e.contDiff)
  have h := iteratedDeriv_line_eqOn isOpen_univ hGs.contDiffOn v₀ w isOpen_univ
    (fun _ _ => trivial) j (Set.mem_univ 0)
  simp only [zero_smul, add_zero] at h
  have hcomp : (fun t : ℝ => cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) G)
      (v₀ + t • w) s) = fun t => cliffordCoordinates (cliffordPolynomialRealize (a + b) G)
        (blockScale (firstBlock a b) t z) s := by
    funext t
    simp only [← hline t, cliffordCoordinatesL2, he, ContinuousLinearEquiv.apply_symm_apply]
  rw [hG, ← h, hcomp]

/-- **The generalized Taylor coefficient exists** ([DSS92, II.5.2, Theorem 5.2.2 (ii), p. 269;
Definition 5.1.4, p. 268]): for `f` monogenic near `B(0, R)` and `(0, y) ∈ B(0, R)`, the limit
`T_k(f_k)(x, y) = lim_{t→0+} t^{−k} f_k(t x, y)` exists, in coordinates, and is
`(1/k!) ∂_t^k f_k(t x, y)|_{t=0}`: the Taylor polynomials of `f_k` in `t` vanish to order `k`, being
limits, with their derivatives, of polynomials without parts of `x`-degree below `k`. -/
theorem tendsto_generalizedTaylorFunction_div_pow (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R)
    (s : Finset (Fin (a + b))) :
    Tendsto (fun t : ℝ => cliffordCoordinates (generalizedTaylorFunction f k)
        (blockScale (firstBlock a b) t z) s / t ^ k) (𝓝[>] 0)
      (𝓝 (iteratedDeriv k (fun t : ℝ => cliffordCoordinates (generalizedTaylorFunction f k)
        (blockScale (firstBlock a b) t z) s) 0 / k.factorial)) := by
  have hn : 2 ≤ a + b := by omega
  set e := euclideanSpaceEquiv (a + b)
  set B := ball (0 : EuclideanSpace ℝ (Fin (a + b))) R
  set v₀ := e.symm (blockScale (firstBlock a b) 0 z)
  set w := e.symm (z - blockScale (firstBlock a b) 0 z)
  have hline : ∀ t : ℝ, e.symm (blockScale (firstBlock a b) t z) = v₀ + t • w := fun t => by
    rw [blockScale_eq_add_smul, map_add, map_smul]
  have hmono := generalizedTaylorFunction_monogenic ha hb hΩ hf hD hB k
  have hΩe : e ⁻¹' (e.symm ⁻¹' B) = B := by ext v; simp [e]
  set u : EuclideanSpace ℝ (Fin (a + b)) → ℝ := fun v =>
    cliffordCoordinatesL2 (generalizedTaylorFunction f k) v s
  have hu : ContDiffOn ℝ ∞ u B := by
    have hh := hmono.1.harmonicOnNhd (isOpen_ball.preimage e.symm.continuous) hmono.2
    rw [hΩe] at hh
    exact fun v hv => (contDiffAt_pi.1 (contDiffAt_of_harmonicAt_pi hn (hh v hv)) s).contDiffWithinAt
  set I : Set ℝ := {t | v₀ + t • w ∈ B}
  have hI : IsOpen I := isOpen_ball.preimage (by fun_prop)
  have hI0 : (0 : ℝ) ∈ I := by simpa [I] using hz
  have he : euclideanSpaceEquiv (a + b) = e := rfl
  have hφ : (fun t : ℝ => cliffordCoordinates (generalizedTaylorFunction f k)
      (blockScale (firstBlock a b) t z) s) = fun t => u (v₀ + t • w) := by
    funext t
    simp only [u, ← hline t, cliffordCoordinatesL2, he, ContinuousLinearEquiv.apply_symm_apply]
  have hline_eq := iteratedDeriv_line_eqOn (U := B) (u := u) isOpen_ball hu v₀ w hI
    (fun t ht => ht)
  -- the derivatives of order below `k` vanish at `0`
  have hvan : ∀ j < k, iteratedDeriv j (fun t : ℝ => u (v₀ + t • w)) 0 = 0 := by
    intro j hj
    rw [← hφ]
    refine tendsto_nhds_unique (tendsto_iteratedDeriv_blockScale_partialSum ha hb hΩ hf hD hB k j hz s)
      (tendsto_const_nhds.congr fun N => ?_)
    rw [iteratedDeriv_blockScale_eq_zero (fun e' he' => by
      simp only [map_sum]
      exact Finset.sum_eq_zero fun d _ => blockComponent_blockProjection_eq_zero ha hb he' _) z s hj]
  -- Taylor's theorem
  have hpt : ∀ t : ℝ, cliffordCoordinates (generalizedTaylorFunction f k)
      (blockScale (firstBlock a b) t z) s = u (v₀ + t • w) := fun t => congrFun hφ t
  simp only [hpt]
  refine tendsto_div_pow_of_iteratedDeriv_eq_zero (g := fun t : ℝ => u (v₀ + t • w)) hI hI0
    (fun j t ht => ?_) hvan
  have hd : DifferentiableAt ℝ (iteratedDirDeriv (List.replicate j w) u) (v₀ + t • w) :=
    ((contDiffOn_iteratedDirDeriv isOpen_ball hu _).differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds ht)
  have hl : DifferentiableAt ℝ (fun s : ℝ => v₀ + s • w) t := by fun_prop
  have hev : (iteratedDeriv j fun t : ℝ => u (v₀ + t • w)) =ᶠ[𝓝 t]
      fun s => iteratedDirDeriv (List.replicate j w) u (v₀ + s • w) :=
    Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs => hline_eq j hs
  exact hev.differentiableAt_iff.2 (hd.comp t hl)

/-- **`t^{−k} f_k(t x, y) → T_k(f)(x, y)`** as `t → 0+` ([DSS92, II.5.2, Theorem 5.2.2 (ii),
p. 269]), for `(0, y) ∈ B(0, R)`, in coordinates. -/
theorem tendsto_generalizedTaylorCoefficient (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R) :
    Tendsto (fun t : ℝ => (t ^ k)⁻¹ • cliffordCoordinates (generalizedTaylorFunction f k)
        (blockScale (firstBlock a b) t z)) (𝓝[>] 0) (𝓝 (generalizedTaylorCoefficient f k z)) := by
  refine tendsto_pi_nhds.2 fun s => ?_
  refine (tendsto_generalizedTaylorFunction_div_pow ha hb hΩ hf hD hB k hz s).congr fun t => ?_
  simp [div_eq_inv_mul]

/-- **The generalized Taylor coefficient is homogeneous of degree `k` in `x`** ([DSS92, II.5.1,
Definition 5.1.4, p. 268, `T_k(f)(rξ, y) = r^k lim_{ρ→0} ρ^{−k} f(ρξ, y)`]): `T_k(f)(r x, y) =
r^k T_k(f)(x, y)` for `r > 0` and `(0, y) ∈ B(0, R)`. -/
theorem generalizedTaylorCoefficient_blockScale (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R)
    {r : ℝ} (hr : 0 < r) :
    generalizedTaylorCoefficient f k (blockScale (firstBlock a b) r z) =
      r ^ k • generalizedTaylorCoefficient f k z := by
  have hz' : (euclideanSpaceEquiv (a + b)).symm
      (blockScale (firstBlock a b) 0 (blockScale (firstBlock a b) r z)) ∈ ball 0 R := by
    rwa [blockScale_blockScale, zero_mul]
  have h1 := tendsto_generalizedTaylorCoefficient ha hb hΩ hf hD hB k hz'
  have hmul : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun t : ℝ => t * r := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos ht hr
  have h2 := ((tendsto_generalizedTaylorCoefficient ha hb hΩ hf hD hB k hz).comp hmul).const_smul
    (r ^ k)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : ℝ) ≠ 0 := ne_of_gt ht
  simp only [Function.comp_apply, blockScale_blockScale, smul_smul]
  congr 1
  rw [mul_pow]
  field_simp

/-- **`T_k(f)(·, y)` is an inner spherical monogenic of degree `k` in `x`** ([DSS92, II.5.1,
Theorem 5.1.3 (i), p. 268, `T_k(f)(·, y)` inner monogenic; II.5.2, Theorem 5.2.2 (ii), p. 269]): for
`(0, y) ∈ B(0, R)` there is a polynomial `P` with `∂_x P = 0` and `E_x P = k P` such that
`T_k(f)(x, y) = P(x, y)` for every `x`. `T_k(f)(·, y)` is the pointwise limit of the parts of
`x`-degree `k` of the partial sums, which are such polynomials; restricted to `y`, they span a
finite-dimensional, hence closed, space of functions of `x`. -/
theorem exists_generalizedTaylorCoefficient_eq (k : ℕ) {y : EuclideanPoint b}
    (hy : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R) :
    ∃ P ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) (fun _ => k),
      ∀ x : EuclideanPoint a, generalizedTaylorCoefficient f k (Fin.append x y) =
        cliffordCoordinates (cliffordPolynomialRealize (a + b) P) (Fin.append x y) := by
  classical
  -- the restriction to `y`, as a linear map to functions of `x`
  let L : CliffordPolynomial (a + b) →ₗ[ℝ] (EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) :=
    { toFun := fun P x => cliffordCoordinates (cliffordPolynomialRealize (a + b) P) (Fin.append x y)
      map_add' := fun P Q => by funext x; simp [cliffordCoordinates]
      map_smul' := fun c P => by funext x; simp [cliffordCoordinates] }
  set M := blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) (fun _ => k)
  set V := M.map L
  -- `V` lies in the finite-dimensional space of homogeneous polynomial maps of degree `k` in `x`
  let Q : (Finset (Fin (a + b)) → MvPolynomial.homogeneousSubmodule (Fin a) ℝ k) →ₗ[ℝ]
      (EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) :=
    { toFun := fun q x s => MvPolynomial.eval x (q s : MvPolynomial (Fin a) ℝ)
      map_add' := fun q q' => by funext x s; simp
      map_smul' := fun c q => by funext x s; simp }
  have hVQ : V ≤ LinearMap.range Q := by
    rintro _ ⟨P, hP, rfl⟩
    have hD : blockDirac (firstBlock a b) (blockDirac (firstBlock a b) P) = 0 := by
      rw [show blockDirac (firstBlock a b) P = 0 from (hP 0).1, map_zero]
    have hE : blockEuler (firstBlock a b) P = (k : ℝ) • P := (hP 0).2
    refine ⟨fun s => ⟨sliceFirst y (cliffordPolynomialCoordinate (a + b) P s),
      (MvPolynomial.mem_homogeneousSubmodule _ _).2 ((mem_scalarHarmonicSubmodule _).1
        (sliceFirst_coordinate_mem_scalarHarmonicSubmodule hD hE s y)).1⟩, ?_⟩
    funext x s
    simp only [Q, L, LinearMap.coe_mk, AddHom.coe_mk, cliffordCoordinates_apply,
      euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, eval_sliceFirst]
  have : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le hVQ
  have hclosed : IsClosed (V : Set (EuclideanPoint a → EuclideanCliffordCoordinates (a + b))) :=
    V.closed_of_finiteDimensional
  -- the partial sums: their parts of `x`-degree `k` lie in `M` and converge to `T_k(f)(·, y)`
  set H : ℕ → CliffordPolynomial (a + b) := fun N => blockComponent (firstBlock a b) k
    (∑ d ∈ Finset.range N, blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d))
  have hH : ∀ N, L (H N) ∈ V := fun N => by
    refine ⟨H N, ?_, rfl⟩
    simp only [H, ← map_sum]
    exact blockComponent_blockProjection_self_mem ha hb k _
  have hlim : Tendsto (fun N => L (H N)) atTop
      (𝓝 fun x => generalizedTaylorCoefficient f k (Fin.append x y)) := by
    refine tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun s => ?_
    have hz : (euclideanSpaceEquiv (a + b)).symm
        (blockScale (firstBlock a b) 0 (Fin.append x y)) ∈ ball 0 R := by
      rwa [blockScale_firstBlock_append, zero_smul]
    have h := (tendsto_iteratedDeriv_blockScale_partialSum ha hb hΩ hf hD hB k k hz s).div_const
      (k.factorial : ℝ)
    refine h.congr fun N => ?_
    rw [iteratedDeriv_blockScale]
    simp only [H, L, LinearMap.coe_mk, AddHom.coe_mk]
    field_simp
  obtain ⟨P, hP, hPeq⟩ := hclosed.mem_of_tendsto hlim (Eventually.of_forall hH)
  exact ⟨P, hP, fun x => (congrFun hPeq x).symm⟩

end Coefficient

end CliffordAnalysis
