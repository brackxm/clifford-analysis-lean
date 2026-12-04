/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Uniqueness

/-!
# The generalized Taylor series is unique

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` monogenic on an open set containing `B(0, R)`,
the generalized Taylor functions `f_k` (`GeneralizedTaylor/Series.lean`) lie in the class `T_k`
of monogenic functions whose Taylor polynomials at `0` are kept by `Π(k)`, and they are the only
such decomposition: if `f = ∑_k h_k` locally uniformly on `B(0, R)` with `h_k ∈ T_k`, then
`h_k = f_k` — the uniqueness of [DSS92, II.5.2, Theorem 5.2.2 (i), p. 269], on a ball about the
origin.

* `iteratedDirDeriv_replicate_eqOn`, `cliffordCoordinatesL2_taylorPolynomial` — on an open set where
  `u` is smooth, `∂_x^j u(y) = D^j u(y)(x, …, x)`; so the Taylor polynomials of a monogenic function
  are `f_d(v) = (1/d!) ∂_v^d f(0)`, coordinatewise.
* `taylorPolynomial_generalizedTaylorFunction` — **`f_k ∈ T_k`**: the Taylor polynomials of `f_k`
  are the `Π(k) f_d` (the converse of the Taylor expansion,
  `monogenic_and_taylor_of_tendstoLocallyUniformlyOn`).
* `eq_generalizedTaylorFunction_of_tendstoLocallyUniformlyOn` — **uniqueness**: the derivatives of
  the partial sums converge, so `f_d = ∑_{j ≤ d} (h_j)_d`, the terms with `j > d` vanishing; hence
  `Π(k) f_d = (h_k)_d` and `f_k = ∑_d (h_k)_d = h_k`.
* `generalizedTaylorFunction_generalizedTaylorFunction` — **`(f_k)_j = δ_{jk} f_k`**: `f ↦ f_k` is a
  projection, idempotent and mutually orthogonal, as `Π(j)Π(k) = δ_{jk} Π(k)`.
* `generalizedTaylorCoefficient_generalizedTaylorFunction` — **`T_k(f_j) = δ_{jk} T_k(f)`**: the
  coefficient of `f` is that of `f_k`, the source's Definition 5.2.3.
* `eq_zero_of_sum_eq_zero_of_mem_taylorClass` — **the `T_k` are linearly independent**: a finite sum
  `∑_{j ∈ s} h_j = 0` on `B(0, R)` with `h_j ∈ T_j` has every `h_j = 0`, the uniqueness for `f = 0`.

## Deviations from the source

The class `T_k` through the Taylor polynomials at `0` rather than as the image of `Π(k)` on the
monogenic functions of an `SO(p)`-invariant domain; a ball about the origin. The source derives the
uniqueness from the linear independence of the `T_k`; here the independence is derived from the
uniqueness.

Values are compared through their coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Taylor polynomials through directional derivatives -/

section Directional

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `∂_x^j u(y) = D^j u(y)(x, …, x)` on an open set where `u` is smooth. -/
theorem iteratedDirDeriv_replicate_eqOn {U : Set 𝔼} (hU : IsOpen U) {u : 𝔼 → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (j : ℕ) (x : 𝔼) :
    Set.EqOn (iteratedDirDeriv (List.replicate j x) u)
      (fun y => iteratedFDeriv ℝ j u y (fun _ => x)) U := by
  induction j with
  | zero => intro y _; simp [iteratedDirDeriv]
  | succ j ih =>
    intro y hy
    rw [List.replicate_succ, iteratedDirDeriv_cons]
    dsimp only
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => ih hz),
      iteratedFDeriv_succ_apply_left]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j u) y :=
      (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top _)
    rw [fderiv_continuousMultilinear_apply_const_apply hd]
    rfl

/-- **The Taylor polynomial of a monogenic function through directional derivatives**, `n ≥ 2`:
`f_d(v) = (1/d!) ∂_v^d f(0)`, coordinatewise. -/
theorem cliffordCoordinatesL2_taylorPolynomial (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω)
    (h0 : euclideanSpaceEquiv n 0 ∈ Ω) (d : ℕ) (v : 𝔼) (s : Finset (Fin n)) :
    cliffordCoordinatesL2 (cliffordPolynomialRealize n (taylorPolynomial f 0 d)) v s =
      ((d.factorial : ℝ))⁻¹ * iteratedDirDeriv (List.replicate d v)
        (fun y => cliffordCoordinatesL2 f y s) 0 := by
  have hΩ' : IsOpen (euclideanSpaceEquiv n ⁻¹' Ω) := hΩ.preimage (euclideanSpaceEquiv n).continuous
  have hh := hf.harmonicOnNhd hΩ hD
  have hsm : ContDiffOn ℝ ∞ (fun y => cliffordCoordinatesL2 f y s) (euclideanSpaceEquiv n ⁻¹' Ω) :=
    fun y hy => (contDiffAt_pi.1 (contDiffAt_of_harmonicAt_pi hn (hh y hy)) s).contDiffWithinAt
  have hat : ContDiffAt ℝ ∞ (cliffordCoordinatesL2 f) 0 := contDiffAt_of_harmonicAt_pi hn (hh 0 h0)
  rw [(taylorPolynomial_spec hn hΩ hf hD h0 d).2, iteratedDirDeriv_replicate_eqOn hΩ' hsm d v h0,
    cliffordCoordinatesL2_cliffordTaylorTerm]
  rw [show (fun y => cliffordCoordinatesL2 f y s) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s) ∘
        cliffordCoordinatesL2 f from rfl]
  beta_reduce
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hat (by exact_mod_cast le_top)]
  simp

end Directional

/-! ## Uniqueness -/

variable {a b : ℕ}

section Decomposition

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hB

/-- **`f_k` lies in `T_k`** ([DSS92, II.5.2, p. 269]): its Taylor polynomials are `Π(k) f_d`, so
`Π(k)` keeps them, for `R > 0`. -/
theorem taylorPolynomial_generalizedTaylorFunction (hR : 0 < R) (k d : ℕ) :
    taylorPolynomial (generalizedTaylorFunction f k) 0 d =
      blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d) := by
  have hn : 2 ≤ a + b := by omega
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  have hP : ∀ d, blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d) ∈
      homogeneousMonogenicSubmodule (a + b) d := fun d => by
    have hT := taylorPolynomial_spec hn hΩ hf hD h0 d
    exact (mem_homogeneousMonogenicSubmodule _).2
      ⟨blockProjection_mem_homogeneous ha hb k ((mem_homogeneousMonogenicSubmodule _).1 hT.1).1,
        polynomialMonogenic_blockProjection_twoBlocks ha hb k hT.1⟩
  have h := (monogenic_and_taylor_of_tendstoLocallyUniformlyOn hn hP hR
    (tendstoLocallyUniformlyOn_generalizedTaylorFunction ha hb hΩ hf hD hB k)).2 d
  refine cliffordPolynomialRealize_injective (a + b) ?_
  rw [cliffordPolynomialRealize_taylorPolynomial, h]

/-- **The generalized Taylor series is unique** ([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269, "in a
unique way"]), `0 < a`, `0 < b`: if `f = ∑_k h_k` locally uniformly on `B(0, R)`, each `h_k`
monogenic on `Ω` with Taylor polynomials kept by `Π(k)` (the class `T_k`, to which `f_k` belongs,
`taylorPolynomial_generalizedTaylorFunction`), then `h_k = f_k` on `B(0, R)`, in coordinates. The
Taylor polynomials of the limit are the sums of those of the `h_j`, by the convergence of the
derivatives, and `f_d = ∑_{j ≤ d} (h_j)_d`; so `Π(k) f_d = (h_k)_d`, and `f_k = ∑_d (h_k)_d = h_k`.
-/
theorem eq_generalizedTaylorFunction_of_tendstoLocallyUniformlyOn
    {h : ℕ → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hh : ∀ j, CliffordContDiffOn 2 (h j) Ω) (hDh : ∀ j, Set.EqOn (smoothDirac (h j)) 0 Ω)
    (hclass : ∀ j d, blockProjection (twoBlocks a b) 0 j (taylorPolynomial (h j) 0 d) =
      taylorPolynomial (h j) 0 d)
    (hconv : TendstoLocallyUniformlyOn
      (fun N v => ∑ j ∈ Finset.range N, cliffordCoordinatesL2 (h j) v)
      (cliffordCoordinatesL2 f) atTop (ball 0 R))
    (k : ℕ) {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 (h k) v = cliffordCoordinatesL2 (generalizedTaylorFunction f k) v := by
  have hn : 2 ≤ a + b := by omega
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  set e := euclideanSpaceEquiv (a + b)
  have h0 : e 0 ∈ Ω := hB (mem_ball_self hR)
  set Ω' : Set (EuclideanPoint (a + b)) := e.symm ⁻¹' ball 0 R
  have hΩ' : IsOpen Ω' := isOpen_ball.preimage e.symm.continuous
  have hΩe : e ⁻¹' Ω' = ball 0 R := by ext w; simp [Ω', e]
  have h0' : e 0 ∈ Ω' := by simp [Ω', e, hR]
  have hΩ'Ω : Ω' ⊆ Ω := fun x hx => by simpa [e] using hB (show e.symm x ∈ ball 0 R from hx)
  have hhΩ' : ∀ j, CliffordContDiffOn 2 (h j) Ω' ∧ Set.EqOn (smoothDirac (h j)) 0 Ω' := fun j =>
    ⟨(hh j).mono hΩ'Ω, fun x hx => hDh j (hΩ'Ω hx)⟩
  -- the Taylor polynomials of `h_j` of degree `d < j` vanish
  have hvan : ∀ j d, d < j → taylorPolynomial (h j) 0 d = 0 := fun j d hdj => by
    rw [← hclass j d]
    exact blockProjection_twoBlocks_eq_zero_of_lt ha hb ((mem_homogeneousMonogenicSubmodule _).1
      (taylorPolynomial_spec hn hΩ (hh j) (hDh j) h0 d).1).1 hdj
  -- the Taylor polynomials of the limit
  have hTf : ∀ d, taylorPolynomial f 0 d =
      ∑ j ∈ Finset.range (d + 1), taylorPolynomial (h j) 0 d := fun d => by
    have hlim : TendstoLocallyUniformlyOn
        (fun N => cliffordCoordinatesL2 (fun x => ∑ j ∈ Finset.range N, h j x))
        (cliffordCoordinatesL2 f) atTop (e ⁻¹' Ω') := by
      rw [hΩe]
      refine hconv.congr fun N w _ => ?_
      simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
    have hderiv := (smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum hn hΩ' hhΩ' hlim).2
    refine cliffordPolynomialRealize_injective (a + b) (funext fun x => ?_)
    refine (euclideanCliffordCoordinateEquiv (a + b)).injective (funext fun s => ?_)
    set w := e.symm x
    have hxw : x = e w := by simp [w, e]
    have hcoord : ∀ P : CliffordPolynomial (a + b), euclideanCliffordCoordinateEquiv (a + b)
        (cliffordPolynomialRealize (a + b) P x) s =
        cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) P) w s := fun P => by
      rw [hxw]; rfl
    set D : ℕ → ℝ := fun j => iteratedDirDeriv (List.replicate d w)
      (fun y => cliffordCoordinatesL2 (h j) y s) 0
    have hDj : ∀ j, d < j → D j = 0 := fun j hdj => by
      have h1 := cliffordCoordinatesL2_taylorPolynomial hn hΩ (hh j) (hDh j) h0 d w s
      rw [hvan j d hdj, map_zero] at h1
      simp only [cliffordCoordinatesL2, cliffordCoordinates, Pi.zero_apply, map_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (by positivity)
    have hv0 : (0 : EuclideanSpace ℝ (Fin (a + b))) ∈ e ⁻¹' Ω' := hΩe ▸ mem_ball_self hR
    have hU : IsOpen (e ⁻¹' Ω') := hΩ'.preimage e.continuous
    have hT : Tendsto (fun N => ∑ j ∈ Finset.range N, D j) atTop
        (𝓝 (iteratedDirDeriv (List.replicate d w) (fun y => cliffordCoordinatesL2 f y s) 0)) := by
      refine ((hderiv s (List.replicate d w)).tendsto_at hv0).congr fun N => ?_
      have hfun : (fun y => cliffordCoordinatesL2 (fun x => ∑ j ∈ Finset.range N, h j x) y s) =
          fun y => ∑ j ∈ Finset.range N, cliffordCoordinatesL2 (h j) y s := by
        funext y; simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
      rw [hfun]
      exact iteratedDirDeriv_finset_sum_eqOn hn _ hU (fun j _ y hy =>
        ((hhΩ' j).1.harmonicOnNhd hΩ' (hhΩ' j).2 y hy).comp_CLM
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (a + b)) => ℝ) s)) _ hv0
    have hDf : iteratedDirDeriv (List.replicate d w) (fun y => cliffordCoordinatesL2 f y s) 0 =
        ∑ j ∈ Finset.range (d + 1), D j := by
      refine tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop (d + 1)] with N hN
      exact Finset.sum_subset (Finset.range_mono hN) fun j hj hj' => hDj j (by
        simp only [Finset.mem_range, not_lt] at hj'; omega)
    rw [hcoord, hcoord, cliffordCoordinatesL2_taylorPolynomial hn hΩ hf hD h0, hDf, Finset.mul_sum,
      map_sum]
    have hsumc : ∀ (t : Finset ℕ) (P : ℕ → CliffordPolynomial (a + b)),
        cliffordCoordinatesL2 (∑ j ∈ t, cliffordPolynomialRealize (a + b) (P j)) w s =
        ∑ j ∈ t, cliffordCoordinatesL2
          (cliffordPolynomialRealize (a + b) (P j)) w s := fun t P => by
      simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
    rw [hsumc]
    exact Finset.sum_congr rfl fun j _ =>
      (cliffordCoordinatesL2_taylorPolynomial hn hΩ (hh j) (hDh j) h0 d w s).symm
  -- `Π(k) f_d = (h_k)_d`
  have hproj : ∀ d, blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d) =
      taylorPolynomial (h k) 0 d := fun d => by
    rw [hTf d, map_sum]
    have hterm : ∀ j, blockProjection (twoBlocks a b) 0 k (taylorPolynomial (h j) 0 d) =
        if j = k then taylorPolynomial (h k) 0 d else 0 := fun j => by
      split_ifs with hjk
      · subst hjk; exact hclass j d
      · rw [← hclass j d, blockProjection, blockProjection,
          polyaxialProjection_polyaxialProjection_of_ne (singleBlock_disjoint (twoBlocks a b 0))
            (fun _ => twoBlocks_nonempty ha hb 0) (fun h' => hjk (congrFun h' 0).symm)]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hkd
    · rfl
    · exact (hvan k d (by omega)).symm
  -- summing over `d`
  rw [cliffordCoordinatesL2_generalizedTaylorFunction]
  simp only [hproj]
  have hTay := hasSum_cliffordTaylorTerm_of_ball_subset hn hΩ (hh k) (hDh k) hB (y₀ := 0) hv
  simp only [sub_zero] at hTay
  exact (hTay.congr_fun fun d => (taylorPolynomial_spec hn hΩ (hh k) (hDh k) h0 d).2 v).tsum_eq.symm

/-- **The generalized Taylor projections are idempotent and mutually orthogonal**: `(f_k)_j = f_k`
for `j = k` and `0` otherwise, for `R > 0` — `f ↦ f_k` is a projection onto `T_k`, the functions
analogue of `Π(j)Π(k) = δ_{jk} Π(k)`, through the Taylor polynomials `Π(k) f_d` of `f_k`. -/
theorem generalizedTaylorFunction_generalizedTaylorFunction (hR : 0 < R) (j k : ℕ) :
    generalizedTaylorFunction (generalizedTaylorFunction f k) j =
      if j = k then generalizedTaylorFunction f k else 0 := by
  have hdisj := singleBlock_disjoint (twoBlocks a b 0)
  have hne : ∀ _ : Fin 1, (twoBlocks a b 0).Nonempty := fun _ => twoBlocks_nonempty ha hb 0
  have hT := taylorPolynomial_generalizedTaylorFunction ha hb hΩ hf hD hB hR k
  split_ifs with hjk
  · subst hjk
    funext x
    simp only [generalizedTaylorFunction, hT]
    simp only [blockProjection, polyaxialProjection_idem hdisj hne]
  · funext x
    have h0 : ∀ d, blockProjection (twoBlocks a b) 0 j
        (blockProjection (twoBlocks a b) 0 k (taylorPolynomial f 0 d)) = 0 := fun d =>
      polyaxialProjection_polyaxialProjection_of_ne hdisj hne
        (fun h' => hjk (congrFun h' 0)) _
    simp only [generalizedTaylorFunction, hT, h0, map_zero]
    simp [cliffordCoordinatesL2, cliffordCoordinates]

/-- **The generalized Taylor coefficients of `f_j`** ([DSS92, II.5.2, Definition 5.2.3, p. 270]):
`T_k(f_j) = T_k(f)` for `k = j` and `0` otherwise, for `R > 0` — so the coefficient of `f` of order
`k`, the source's `T_k(f_k)`, is the coefficient of its generalized Taylor function `f_k`. -/
theorem generalizedTaylorCoefficient_generalizedTaylorFunction (hR : 0 < R) (j k : ℕ)
    (z : EuclideanPoint (a + b)) :
    generalizedTaylorCoefficient (generalizedTaylorFunction f j) k z =
      if k = j then generalizedTaylorCoefficient f k z else 0 := by
  have h := generalizedTaylorFunction_generalizedTaylorFunction ha hb hΩ hf hD hB hR k j
  split_ifs at h ⊢ with hkj
  · subst hkj; unfold generalizedTaylorCoefficient; rw [h]
  · funext s
    unfold generalizedTaylorCoefficient
    rw [h]
    simp [cliffordCoordinates]

end Decomposition

section Independence

variable (ha : 0 < a) (hb : 0 < b) {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hB

/-- **The classes `T_k` are linearly independent** ([DSS92, II.5.2, proof of Theorem 5.2.2, p. 270,
"the spaces `T_k(Ω)` are linearly independent"]), `0 < a`, `0 < b`: if `∑_{j ∈ s} h_j = 0` on
`B(0, R)`, each `h_j` monogenic on `Ω` with Taylor polynomials kept by `Π(j)`, then every `h_k`,
`k ∈ s`, vanishes on `B(0, R)`, in coordinates — the uniqueness of the series for `f = 0`. -/
theorem eq_zero_of_sum_eq_zero_of_mem_taylorClass {s : Finset ℕ}
    {h : ℕ → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hh : ∀ j ∈ s, CliffordContDiffOn 2 (h j) Ω) (hDh : ∀ j ∈ s, Set.EqOn (smoothDirac (h j)) 0 Ω)
    (hclass : ∀ j ∈ s, ∀ d, blockProjection (twoBlocks a b) 0 j (taylorPolynomial (h j) 0 d) =
      taylorPolynomial (h j) 0 d)
    (hsum : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R,
      ∑ j ∈ s, cliffordCoordinatesL2 (h j) v = 0)
    {k : ℕ} (hk : k ∈ s) {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 (h k) v = 0 := by
  classical
  have hn : 2 ≤ a + b := by omega
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  -- the zero function, as `h_k − h_k`
  set z : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) := fun _ => 0
  have hz : (fun y => h k y - h k y) = z := funext fun _ => sub_self _
  obtain ⟨hzc, hzD⟩ := monogenic_sub hΩ (hh k hk) (hDh k hk) (hh k hk) (hDh k hk)
  rw [hz] at hzc hzD
  have hzT : ∀ d, taylorPolynomial z 0 d = 0 := fun d => by
    rw [← hz, taylorPolynomial_sub hn hΩ (hh k hk) (hDh k hk) (hh k hk) (hDh k hk) h0, sub_self]
  have hzcoord : ∀ w, cliffordCoordinatesL2 z w = 0 := fun w => by
    funext t; simp [z, cliffordCoordinatesL2, cliffordCoordinates]
  -- the family extended by zero
  set h' : ℕ → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) :=
    fun j => if j ∈ s then h j else z
  have hh' : ∀ j, CliffordContDiffOn 2 (h' j) Ω ∧ Set.EqOn (smoothDirac (h' j)) 0 Ω ∧
      ∀ d, blockProjection (twoBlocks a b) 0 j (taylorPolynomial (h' j) 0 d) =
        taylorPolynomial (h' j) 0 d := fun j => by
    by_cases hj : j ∈ s
    · simp only [h', hj, ↓reduceIte]; exact ⟨hh j hj, hDh j hj, hclass j hj⟩
    · simp only [h', hj, ↓reduceIte, hzT, map_zero]; exact ⟨hzc, hzD, fun _ => trivial⟩
  have hconv : TendstoLocallyUniformlyOn
      (fun N w => ∑ j ∈ Finset.range N, cliffordCoordinatesL2 (h' j) w)
      (cliffordCoordinatesL2 z) atTop (ball 0 R) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn
      (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
    filter_upwards [eventually_ge_atTop (s.sup id + 1)] with N hN w hw
    have hsN : s ⊆ Finset.range N := fun j hj => Finset.mem_range.2
      (lt_of_le_of_lt (Finset.le_sup (f := id) hj) (by omega))
    have : ∑ j ∈ Finset.range N, cliffordCoordinatesL2 (h' j) w = 0 := by
      rw [← Finset.sum_subset hsN fun j _ hj => by simp only [h', hj, ↓reduceIte, hzcoord],
        ← hsum w hw]
      exact Finset.sum_congr rfl fun j hj => by simp only [h', hj, ↓reduceIte]
    rwa [this, hzcoord, dist_self]
  have := eq_generalizedTaylorFunction_of_tendstoLocallyUniformlyOn ha hb hΩ hzc hzD hB
    (fun j => (hh' j).1) (fun j => (hh' j).2.1) (fun j => (hh' j).2.2) hconv k hv
  simp only [h', hk, ↓reduceIte] at this
  rw [this, cliffordCoordinatesL2_generalizedTaylorFunction]
  simp only [hzT, map_zero]
  funext t
  simp [cliffordCoordinatesL2, cliffordCoordinates]

end Independence

end CliffordAnalysis
