/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.AxisPolynomial
public import CliffordAnalysis.GeneralizedTaylor.FinsetSum

/-!
# The generalized Taylor series on balls centred on the axis

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` monogenic on an open set containing a ball
`B(c, R)`: the generalized Taylor functions of `f` about `c`, `f_k^{(c)}(x) = (f(· + c))_k(x − c)`,
built from the Taylor polynomials of `f` at `c`, give `f = ∑_k f_k^{(c)}` on `B(c, R)`; and for
centres `c`, `c'` on the axis `{x = 0}` with `B(c', r) ⊆ B(c, R)`, `f_k^{(c)} = f_k^{(c')}` on
`B(c', r)` — [DSS92, II.5.2, Definition 5.2.1 and Theorem 5.2.2 (i), p. 269] moved from balls about
the origin (`GeneralizedTaylor/Series.lean`, `GeneralizedTaylor/Decomposition.lean`) to
balls centred on the axis. The compatibility rests on the invariance of the classes `T_k` under
translations along the axis ([DSS92, II.5.1, Definition 5.1.2, p. 267]), proved from
`Π(k) τ_c = τ_c Π(k)` (`GeneralizedTaylor/AxisPolynomial.lean`).

* `monogenic_comp_add`, `taylorPolynomial_comp_add` — `f(· + c)` is monogenic, and its Taylor
  polynomials at `0` are those of `f` at `c`.
* `generalizedTaylorFunctionAt`, `generalizedTaylorCoefficientAt` — `f_k^{(c)}` and
  `T_k^{(c)}(f)(z) = T_k(f(· + c))(z − c)`; for `c = 0` they are `f_k` and `T_k(f)`.
* `hasSum_generalizedTaylorFunctionAt`, `tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionAt`
  — **`f = ∑_k f_k^{(c)}` on `B(c, R)`**, pointwise and uniformly on compact subsets.
* `generalizedTaylorFunctionAt_monogenic`, `taylorPolynomial_generalizedTaylorFunctionAt` —
  `f_k^{(c)}` is monogenic on `B(c, R)`, with Taylor polynomials at `c` the `Π(k) f_d^{(c)}`.
* `taylorPolynomial_mem_of_mem_axis` — **`T_k` is invariant under translations along the axis**:
  a function monogenic near `B(0, R)` with Taylor polynomials at `0` in `T_k` has its Taylor
  polynomials at every axis point `c ∈ B(0, R)` in `T_k`.
* `generalizedTaylorFunctionAt_eq_of_ball_subset` — **compatibility**: for `c`, `c'` on the axis
  and `B(c', r) ⊆ B(c, R)`, `f_k^{(c)} = f_k^{(c')}` on `B(c', r)`.

## Deviations from the source

Balls centred on the axis rather than the source's `SO(p)`-invariant domain `Ω` with convex
sections; the gluing over the axis balls of a domain is `GeneralizedTaylor/AxisGlue.lean`.
The class `T_k` is read through the Taylor polynomials at the centre. The translation invariance of
`T_k`, implicit in the source (the projections are taken on `S^{p−1}` for fixed `(ρ, y)`), is
proved here through the convergence of the translated Taylor series with all its derivatives and
the closedness of the finite-dimensional spaces of polynomials of `T_k` of a given degree. Values in
coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric
open scoped ContDiff

namespace CliffordAnalysis

/-! ## Translates of monogenic functions -/

section Translate

variable {n : ℕ}

theorem cliffordCoordinatesL2_comp_add (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (c : EuclideanPoint n) (v : EuclideanSpace ℝ (Fin n)) :
    cliffordCoordinatesL2 (fun x => f (x + c)) v =
      cliffordCoordinatesL2 f (v + (euclideanSpaceEquiv n).symm c) := by
  simp [cliffordCoordinatesL2, cliffordCoordinates]

theorem isOpen_preimage_add {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (c : EuclideanPoint n) :
    IsOpen ((· + c) ⁻¹' Ω) :=
  hΩ.preimage (continuous_id.add continuous_const)

/-- A translate of a monogenic function is monogenic. -/
theorem monogenic_comp_add {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) (c : EuclideanPoint n) :
    CliffordContDiffOn 2 (fun x => f (x + c)) ((· + c) ⁻¹' Ω) ∧
      Set.EqOn (smoothDirac fun x => f (x + c)) 0 ((· + c) ⁻¹' Ω) := by
  refine ⟨?_, fun x hx => ?_⟩
  · unfold CliffordContDiffOn
    have : cliffordCoordinates (fun x => f (x + c)) = cliffordCoordinates f ∘ fun x => x + c :=
      rfl
    rw [this]
    exact hf.comp (contDiff_id.add contDiff_const).contDiffOn fun x hx => hx
  · rw [smoothDirac_comp_add]; exact hD hx

/-- **The Taylor polynomials of `f` at `c` are those of `f(· + c)` at `0`.** -/
theorem taylorPolynomial_comp_add (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (c : EuclideanPoint n) (d : ℕ) :
    taylorPolynomial (fun x => f (x + c)) 0 d =
      taylorPolynomial f ((euclideanSpaceEquiv n).symm c) d := by
  refine cliffordPolynomialRealize_injective n ?_
  rw [cliffordPolynomialRealize_taylorPolynomial, cliffordPolynomialRealize_taylorPolynomial]
  congr 1
  funext x
  simp only [cliffordTaylorTerm]
  have h : cliffordCoordinatesL2 (fun x => f (x + c)) =
      fun v => cliffordCoordinatesL2 f (v + (euclideanSpaceEquiv n).symm c) :=
    funext (cliffordCoordinatesL2_comp_add f c)
  rw [h, iteratedFDeriv_comp_add_right, zero_add]

end Translate

/-! ## The generalized Taylor functions about a point -/

variable {a b : ℕ}

/-- **The generalized Taylor function of order `k` about `c`**:
`f_k^{(c)}(x) = (f(· + c))_k(x − c)`, built from the Taylor polynomials of `f` at `c`
(`taylorPolynomial_comp_add`). For `c` on the axis `{x = 0}` this is the source's `f_k` on a ball
about `c` ([DSS92, II.5.2, Definition 5.2.1, p. 269]). -/
def generalizedTaylorFunctionAt (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b))
    (c : EuclideanPoint (a + b)) (k : ℕ) :
    EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) :=
  fun x => generalizedTaylorFunction (fun z => f (z + c)) k (x - c)

/-- **The generalized Taylor coefficient of order `k` about `c`**:
`T_k^{(c)}(f)(z) = T_k(f(· + c))(z − c)`. -/
def generalizedTaylorCoefficientAt
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (c : EuclideanPoint (a + b))
    (k : ℕ) (z : EuclideanPoint (a + b)) : EuclideanCliffordCoordinates (a + b) :=
  generalizedTaylorCoefficient (fun x => f (x + c)) k (z - c)

theorem generalizedTaylorFunctionAt_zero
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ) :
    generalizedTaylorFunctionAt f 0 k = generalizedTaylorFunction f k := by
  funext x; simp only [generalizedTaylorFunctionAt, add_zero, sub_zero]

theorem generalizedTaylorCoefficientAt_zero
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ) :
    generalizedTaylorCoefficientAt f 0 k = generalizedTaylorCoefficient f k := by
  funext z; simp only [generalizedTaylorCoefficientAt, add_zero, sub_zero]

theorem cliffordCoordinatesL2_generalizedTaylorFunctionAt
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (c : EuclideanPoint (a + b))
    (k : ℕ) (v : EuclideanSpace ℝ (Fin (a + b))) :
    cliffordCoordinatesL2 (generalizedTaylorFunctionAt f c k) v =
      cliffordCoordinatesL2 (generalizedTaylorFunction (fun z => f (z + c)) k)
        (v - (euclideanSpaceEquiv (a + b)).symm c) := by
  simp [generalizedTaylorFunctionAt, cliffordCoordinatesL2, cliffordCoordinates]

theorem generalizedTaylorFunctionAt_comp_add
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (c : EuclideanPoint (a + b))
    (k : ℕ) :
    (fun x => generalizedTaylorFunctionAt f c k (x + c)) =
      generalizedTaylorFunction (fun z => f (z + c)) k := by
  funext x; simp [generalizedTaylorFunctionAt]

section Ball

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {c : EuclideanPoint (a + b)} {R : ℝ}
  (hB : ball ((euclideanSpaceEquiv (a + b)).symm c) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hB

omit ha hb hΩ hf hD in
theorem ball_zero_subset_preimage_add :
    ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆
      euclideanSpaceEquiv (a + b) ⁻¹' ((· + c) ⁻¹' Ω) := fun v hv => by
  have h := hB (show v + (euclideanSpaceEquiv (a + b)).symm c ∈
      ball ((euclideanSpaceEquiv (a + b)).symm c) R by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_right, ← mem_ball_zero_iff])
  simpa using h

/-- **The generalized Taylor series about `c`**, `f = ∑_k f_k^{(c)}` pointwise on `B(c, R)`
([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]), in coordinates. -/
theorem hasSum_generalizedTaylorFunctionAt {v : EuclideanSpace ℝ (Fin (a + b))}
    (hv : v ∈ ball ((euclideanSpaceEquiv (a + b)).symm c) R) :
    HasSum (fun k => cliffordCoordinatesL2 (generalizedTaylorFunctionAt f c k) v)
      (cliffordCoordinatesL2 f v) := by
  obtain ⟨hf', hD'⟩ := monogenic_comp_add hf hD c
  have h := hasSum_generalizedTaylorFunction ha hb (isOpen_preimage_add hΩ c) hf' hD'
    (ball_zero_subset_preimage_add hB)
    (v := v - (euclideanSpaceEquiv (a + b)).symm c) (by rwa [mem_ball_zero_iff, ← dist_eq_norm])
  simp only [cliffordCoordinatesL2_generalizedTaylorFunctionAt]
  convert h using 1
  rw [cliffordCoordinatesL2_comp_add, sub_add_cancel]

/-- **The generalized Taylor series about `c` converges uniformly on compact subsets of
`B(c, R)`** ([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]). -/
theorem tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionAt :
    TendstoLocallyUniformlyOn
      (fun N v => ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (generalizedTaylorFunctionAt f c k) v)
      (cliffordCoordinatesL2 f) atTop (ball ((euclideanSpaceEquiv (a + b)).symm c) R) := by
  obtain ⟨hf', hD'⟩ := monogenic_comp_add hf hD c
  have h := (tendstoLocallyUniformlyOn_sum_generalizedTaylorFunction ha hb
    (isOpen_preimage_add hΩ c) hf' hD' (ball_zero_subset_preimage_add hB)).comp
    (fun v => v - (euclideanSpaceEquiv (a + b)).symm c) (fun v hv => by
      rwa [mem_ball_zero_iff, ← dist_eq_norm]) (continuous_sub_right _).continuousOn
  refine (h.congr fun N v _ => ?_).congr_right fun v _ => ?_
  · simp only [Function.comp_apply, cliffordCoordinatesL2_generalizedTaylorFunctionAt]
  · simp only [Function.comp_apply, cliffordCoordinatesL2_comp_add, sub_add_cancel]

/-- **`f_k^{(c)}` is monogenic on `B(c, R)`.** -/
theorem generalizedTaylorFunctionAt_monogenic (k : ℕ) :
    CliffordContDiffOn 2 (generalizedTaylorFunctionAt f c k)
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball ((euclideanSpaceEquiv (a + b)).symm c) R) ∧
      Set.EqOn (smoothDirac (generalizedTaylorFunctionAt f c k)) 0
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball ((euclideanSpaceEquiv (a + b)).symm c) R) := by
  obtain ⟨hf', hD'⟩ := monogenic_comp_add hf hD c
  obtain ⟨h1, h2⟩ := monogenic_comp_add (generalizedTaylorFunction_monogenic ha hb
    (isOpen_preimage_add hΩ c) hf' hD' (ball_zero_subset_preimage_add hB) k).1
    (generalizedTaylorFunction_monogenic ha hb (isOpen_preimage_add hΩ c) hf' hD'
      (ball_zero_subset_preimage_add hB) k).2 (-c)
  have hset : (· + -c) ⁻¹' ((euclideanSpaceEquiv (a + b)).symm ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin (a + b))) R) =
      (euclideanSpaceEquiv (a + b)).symm ⁻¹' ball ((euclideanSpaceEquiv (a + b)).symm c) R := by
    ext x; simp [dist_eq_norm, sub_eq_add_neg]
  have hfun : (fun x => generalizedTaylorFunction (fun z => f (z + c)) k (x + -c)) =
      generalizedTaylorFunctionAt f c k := by
    funext x; simp [generalizedTaylorFunctionAt, sub_eq_add_neg]
  rw [hset, hfun] at h1 h2
  exact ⟨h1, h2⟩

/-- **The Taylor polynomials of `f_k^{(c)}` at `c` are `Π(k)` of those of `f`**: `f_k^{(c)}`
lies in the class `T_k` about `c`, for `R > 0`. -/
theorem taylorPolynomial_generalizedTaylorFunctionAt (hR : 0 < R) (k d : ℕ) :
    taylorPolynomial (generalizedTaylorFunctionAt f c k) ((euclideanSpaceEquiv (a + b)).symm c) d =
      blockProjection (twoBlocks a b) 0 k
        (taylorPolynomial f ((euclideanSpaceEquiv (a + b)).symm c) d) := by
  obtain ⟨hf', hD'⟩ := monogenic_comp_add hf hD c
  rw [← taylorPolynomial_comp_add, generalizedTaylorFunctionAt_comp_add,
    ← taylorPolynomial_comp_add, taylorPolynomial_generalizedTaylorFunction ha hb
      (isOpen_preimage_add hΩ c) hf' hD' (ball_zero_subset_preimage_add hB) hR]

end Ball

/-! ## `T_k` is invariant under translations along the axis -/

theorem cliffordCoordinatesL2_realize_polynomialTranslate (c : EuclideanPoint (a + b))
    (P : CliffordPolynomial (a + b)) (w : EuclideanSpace ℝ (Fin (a + b))) :
    cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (polynomialTranslate c P)) w =
      cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) P)
        (w + (euclideanSpaceEquiv (a + b)).symm c) := by
  simp [cliffordCoordinatesL2, cliffordCoordinates, cliffordPolynomialRealize_polynomialTranslate]

section Invariance

variable (ha : 0 < a) (hb : 0 < b) {k : ℕ}
  {g : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hg : CliffordContDiffOn 2 g Ω)
  (hD : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
  (hgT : ∀ d, taylorPolynomial g 0 d ∈ generalizedTaylorPolynomialSpace a b k d)
include ha hb hΩ hg hD hB hgT

/-- **`T_k` is invariant under translations along the axis** ([DSS92, II.5.1, Definition 5.1.2,
p. 267; II.5.2, Definition 5.2.1, p. 269]): for `g`
monogenic near `B(0, R)` with Taylor polynomials at `0` in `T_k` and `c` on the axis `{x = 0}`
inside `B(0, R)`, the Taylor polynomials of `g` at `c` lie in `T_k`. The translated Taylor series
`∑_d (τ_c g_d)` converges to `g(· + c)` locally uniformly near `0`, with all derivatives; the parts
of degree `m` of its partial sums lie in the finite-dimensional, hence closed, space of the
polynomials of `T_k` of degree `m` (`cliffordHomogeneousComponent_polynomialTranslate_mem`), and
converge to the Taylor polynomial of degree `m` of `g(· + c)` at `0`. -/
theorem taylorPolynomial_mem_of_mem_axis {c : EuclideanPoint (a + b)}
    (hc : ∀ i ∈ firstBlock a b, c i = 0)
    (hcR : (euclideanSpaceEquiv (a + b)).symm c ∈ ball 0 R) (m : ℕ) :
    taylorPolynomial g ((euclideanSpaceEquiv (a + b)).symm c) m ∈
      generalizedTaylorPolynomialSpace a b k m := by
  have hn : 2 ≤ a + b := by omega
  set e := euclideanSpaceEquiv (a + b) with he
  set c' := e.symm c with hc'
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R - ‖c'‖ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [mem_ball_zero_iff] at hcR; linarith
  have hkeep : ∀ d, blockProjection (twoBlocks a b) 0 k (taylorPolynomial g 0 d) =
      taylorPolynomial g 0 d := fun d => (hgT d).2.2
  -- the Taylor series of `g` converges locally uniformly on `B(0, R)`
  have hconv : TendstoLocallyUniformlyOn (fun N v => ∑ d ∈ Finset.range N,
        cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) (taylorPolynomial g 0 d)) v)
      (cliffordCoordinatesL2 g) atTop (ball 0 R) := by
    refine ((tendstoLocallyUniformlyOn_generalizedTaylorFunction ha hb hΩ hg hD hB k).congr
      fun N v _ => ?_).congr_right fun v hv => ?_
    · simp only [hkeep]
    · exact cliffordCoordinatesL2_generalizedTaylorFunction_of_taylorPolynomial_mem ha hb hΩ hg hD
        hB hgT hv
  -- the translated series
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b),
      F = fun d => cliffordPolynomialRealize (a + b)
        (polynomialTranslate c (taylorPolynomial g 0 d)) := ⟨_, rfl⟩
  have hFm : ∀ d, PolynomialMonogenic (polynomialTranslate c (taylorPolynomial g 0 d)) := fun d =>
    polynomialMonogenic_polynomialTranslate c (hgT d).2.1
  have hFu : ∀ d, CliffordContDiffOn 2 (F d) Set.univ ∧ Set.EqOn (smoothDirac (F d)) 0 Set.univ :=
    fun d => by
      obtain ⟨hs, hd⟩ := polynomialMonogenic_realize_smoothMonogenic (hFm d)
      subst hFdef
      exact ⟨(hs.cliffordContDiff 2).contDiffOn, fun x _ => by rw [hd]⟩
  obtain ⟨Ω', hΩ'def⟩ : ∃ Ω' : Set (EuclideanPoint (a + b)), Ω' = e.symm ⁻¹' ball 0 ρ := ⟨_, rfl⟩
  have hΩ' : IsOpen Ω' := hΩ'def ▸ isOpen_ball.preimage e.symm.continuous
  have hΩe : e ⁻¹' Ω' = ball 0 ρ := by ext w; simp [hΩ'def]
  have hF : ∀ d, CliffordContDiffOn 2 (F d) Ω' ∧ Set.EqOn (smoothDirac (F d)) 0 Ω' := fun d =>
    ⟨(hFu d).1.mono (Set.subset_univ _), fun x _ => (hFu d).2 (Set.mem_univ x)⟩
  have hmaps : Set.MapsTo (fun w => w + c') (ball 0 ρ) (ball 0 R) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    calc ‖w + c'‖ ≤ ‖w‖ + ‖c'‖ := norm_add_le _ _
      _ < R := by linarith
  have hlim : TendstoLocallyUniformlyOn
      (fun N => cliffordCoordinatesL2 (fun x => ∑ d ∈ Finset.range N, F d x))
      (cliffordCoordinatesL2 (fun x => g (x + c))) atTop (e ⁻¹' Ω') := by
    rw [hΩe]
    refine ((hconv.comp (fun w => w + c') hmaps
      (continuous_id.add continuous_const).continuousOn).congr fun N w _ => ?_).congr_right
        fun w _ => ?_
    · have hsum : cliffordCoordinatesL2 (fun x => ∑ d ∈ Finset.range N, F d x) w =
          ∑ d ∈ Finset.range N, cliffordCoordinatesL2 (F d) w := by
        simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
      rw [hsum]
      simp only [Function.comp_apply, hFdef, cliffordCoordinatesL2_realize_polynomialTranslate, he,
        hc']
    · simp only [Function.comp_apply, cliffordCoordinatesL2_comp_add, he, hc']
  have hderiv := (smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum hn hΩ' hF hlim).2
  -- the translate `g(· + c)` is monogenic near `0`
  obtain ⟨hh, hhD⟩ := monogenic_comp_add hg hD c
  have hΩh : IsOpen ((· + c) ⁻¹' Ω) := hΩ.preimage (continuous_id.add continuous_const)
  have h0 : e 0 ∈ (· + c) ⁻¹' Ω := by
    simpa [he, hc'] using hB hcR
  have hv0 : (0 : EuclideanSpace ℝ (Fin (a + b))) ∈ e ⁻¹' Ω' := by
    rw [hΩe]; exact mem_ball_self hρ0
  have hU : IsOpen (e ⁻¹' Ω') := hΩ'.preimage e.continuous
  -- the parts of degree `m` of the partial sums converge to the Taylor polynomial of `g(· + c)`
  have hT : ∀ w s, Tendsto (fun N => ∑ d ∈ Finset.range N, cliffordCoordinatesL2
      (cliffordPolynomialRealize (a + b)
        (cliffordHomogeneousComponent m (polynomialTranslate c (taylorPolynomial g 0 d)))) w s)
      atTop (𝓝 (cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
        (taylorPolynomial (fun x => g (x + c)) 0 m)) w s)) := by
    intro w s
    rw [cliffordCoordinatesL2_taylorPolynomial hn hΩh hh hhD h0 m w s]
    refine (((hderiv s (List.replicate m w)).tendsto_at hv0).const_mul
      ((m.factorial : ℝ))⁻¹).congr fun N => ?_
    have hfun : (fun y => cliffordCoordinatesL2 (fun x => ∑ d ∈ Finset.range N, F d x) y s) =
        fun y => ∑ d ∈ Finset.range N, cliffordCoordinatesL2 (F d) y s := by
      funext y; simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
    rw [hfun, iteratedDirDeriv_finset_sum_eqOn (g := fun d y => cliffordCoordinatesL2 (F d) y s) hn
      _ hU (fun d _ y hy =>
        ((hF d).1.harmonicOnNhd hΩ' (hF d).2 y hy).comp_CLM
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (a + b)) => ℝ) s)) _ hv0,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← taylorPolynomial_cliffordPolynomialRealize hn (hFm d) m]
    have hFd := cliffordCoordinatesL2_taylorPolynomial hn isOpen_univ (hFu d).1 (hFu d).2
      (Set.mem_univ _) m w s
    rw [hFdef] at hFd ⊢
    exact hFd.symm
  -- the polynomials of `T_k` of degree `m` form a closed set of functions
  let L : CliffordPolynomial (a + b) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (a + b)) → EuclideanCliffordCoordinates (a + b)) :=
    { toFun := fun P w => cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) P) w
      map_add' := fun P Q => by funext w; simp [cliffordCoordinatesL2, cliffordCoordinates]
      map_smul' := fun r P => by funext w; simp [cliffordCoordinatesL2, cliffordCoordinates] }
  have hKfin : FiniteDimensional ℝ (generalizedTaylorPolynomialSpace a b k m) :=
    Submodule.finiteDimensional_of_le (show generalizedTaylorPolynomialSpace a b k m ≤
      (homogeneousCliffordSubmodule (a + b) m).restrictScalars ℝ from fun G hG => hG.1)
  have hclosed : IsClosed ((generalizedTaylorPolynomialSpace a b k m).map L :
      Set (EuclideanSpace ℝ (Fin (a + b)) → EuclideanCliffordCoordinates (a + b))) :=
    Submodule.closed_of_finiteDimensional _
  have hA : ∀ N, L (∑ d ∈ Finset.range N, cliffordHomogeneousComponent m
      (polynomialTranslate c (taylorPolynomial g 0 d))) ∈
        (generalizedTaylorPolynomialSpace a b k m).map L := fun N =>
    ⟨_, Submodule.sum_mem _ fun d _ => cliffordHomogeneousComponent_polynomialTranslate_mem ha hb
      hc (hgT d).2.1 (hgT d).2.2 m, rfl⟩
  have hlimL : Tendsto (fun N => L (∑ d ∈ Finset.range N, cliffordHomogeneousComponent m
      (polynomialTranslate c (taylorPolynomial g 0 d)))) atTop
      (𝓝 (L (taylorPolynomial (fun x => g (x + c)) 0 m))) := by
    refine tendsto_pi_nhds.2 fun w => tendsto_pi_nhds.2 fun s => (hT w s).congr fun N => ?_
    simp [L, map_sum, cliffordCoordinatesL2, cliffordCoordinates]
  obtain ⟨Q, hQ, hQL⟩ := hclosed.mem_of_tendsto hlimL (Eventually.of_forall hA)
  have hQeq : Q = taylorPolynomial (fun x => g (x + c)) 0 m := by
    refine cliffordPolynomialRealize_injective (a + b) (funext fun x => ?_)
    have h1 := congrFun hQL (e.symm x)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, cliffordCoordinatesL2, cliffordCoordinates, he,
      ContinuousLinearEquiv.apply_symm_apply] at h1
    exact (euclideanCliffordCoordinateEquiv (a + b)).injective h1
  rw [hc', he, ← taylorPolynomial_comp_add, ← hQeq]
  exact hQ

end Invariance

/-! ## Compatibility on nested balls centred on the axis -/

section Compatibility

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
include ha hb hΩ hf hD

/-- The Taylor polynomials at `0` of `f_k` lie in `T_k`, for `R > 0`. -/
theorem taylorPolynomial_generalizedTaylorFunction_mem {R : ℝ}
    (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
    (hR : 0 < R) (k d : ℕ) :
    taylorPolynomial (generalizedTaylorFunction f k) 0 d ∈
      generalizedTaylorPolynomialSpace a b k d := by
  have hn : 2 ≤ a + b := by omega
  have hT := (taylorPolynomial_spec hn hΩ hf hD (hB (mem_ball_self hR)) d).1
  rw [taylorPolynomial_generalizedTaylorFunction ha hb hΩ hf hD hB hR]
  refine mem_generalizedTaylorPolynomialSpace.2 ⟨blockProjection_mem_homogeneous ha hb k
    ((mem_homogeneousMonogenicSubmodule _).1 hT).1,
    polynomialMonogenic_blockProjection_twoBlocks ha hb k hT, ?_⟩
  rw [blockProjection_twoBlocks_blockProjection ha hb]
  simp only [↓reduceIte]

/-- **The generalized Taylor functions about two centres on the axis agree** ([DSS92, II.5.2,
Theorem 5.2.2 (i), p. 269, the uniqueness, read about two centres]): for `c`, `c'` on the axis
`{x = 0}`, `B(c, R)` in the domain and `B(c', r) ⊆ B(c, R)`, `f_k^{(c)} = f_k^{(c')}` on
`B(c', r)`. On `B(c', r)`, `f = ∑_k f_k^{(c)}` locally uniformly, and `f_k^{(c)}` has its Taylor
polynomials at `c'` in `T_k` (`taylorPolynomial_mem_of_mem_axis`, `c' − c` on the axis); the
uniqueness of the decomposition about `c'`
(`eq_generalizedTaylorFunction_of_tendstoLocallyUniformlyOn`) gives `f_k^{(c)} = f_k^{(c')}`. -/
theorem generalizedTaylorFunctionAt_eq_of_ball_subset {c c' : EuclideanPoint (a + b)}
    (hc : ∀ i ∈ firstBlock a b, c i = 0) (hc' : ∀ i ∈ firstBlock a b, c' i = 0) {R r : ℝ}
    (hB : ball ((euclideanSpaceEquiv (a + b)).symm c) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
    (hrR : ball ((euclideanSpaceEquiv (a + b)).symm c') r ⊆
      ball ((euclideanSpaceEquiv (a + b)).symm c) R) (k : ℕ)
    {v : EuclideanSpace ℝ (Fin (a + b))}
    (hv : v ∈ ball ((euclideanSpaceEquiv (a + b)).symm c') r) :
    cliffordCoordinatesL2 (generalizedTaylorFunctionAt f c k) v =
      cliffordCoordinatesL2 (generalizedTaylorFunctionAt f c' k) v := by
  set e := euclideanSpaceEquiv (a + b) with he
  obtain ⟨hF, hFD⟩ := monogenic_comp_add hf hD c
  have hΩF : IsOpen ((· + c) ⁻¹' Ω) := hΩ.preimage (continuous_id.add continuous_const)
  have hB0 := ball_zero_subset_preimage_add (Ω := Ω) (c := c) hB
  have hcc' : e.symm c' ∈ ball (e.symm c) R := hrR (mem_ball_self (pos_of_mem_ball hv))
  have hR : 0 < R := pos_of_mem_ball hcc'
  -- the shift `δ = c' − c` along the axis
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = c' - c := ⟨_, rfl⟩
  have hδax : ∀ i ∈ firstBlock a b, δ i = 0 := fun i hi => by
    simp [hδ, hc i hi, hc' i hi]
  have hδe : e.symm δ = e.symm c' - e.symm c := by rw [hδ, map_sub]
  have hδR : e.symm δ ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R := by
    rwa [hδe, mem_ball_zero_iff, ← dist_eq_norm]
  -- the generalized Taylor functions about `c`, monogenic on `B(c, R)`
  obtain ⟨B, hBdef⟩ : ∃ B : Set (EuclideanPoint (a + b)),
      B = e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (a + b))) R := ⟨_, rfl⟩
  have hBo : IsOpen B := hBdef ▸ isOpen_ball.preimage e.symm.continuous
  have hBB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ e ⁻¹' B := fun w hw => by
    simpa [hBdef] using hw
  have hmono : ∀ j, CliffordContDiffOn 2 (generalizedTaylorFunction (fun z => f (z + c)) j) B ∧
      Set.EqOn (smoothDirac (generalizedTaylorFunction (fun z => f (z + c)) j)) 0 B := fun j => by
    rw [hBdef]; exact generalizedTaylorFunction_monogenic ha hb hΩF hF hFD hB0 j
  -- their translates by `δ`
  obtain ⟨h, hhdef⟩ : ∃ h : ℕ → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b),
      h = fun j x => generalizedTaylorFunction (fun z => f (z + c)) j (x + δ) := ⟨_, rfl⟩
  have hclass : ∀ j d, blockProjection (twoBlocks a b) 0 j (taylorPolynomial (h j) 0 d) =
      taylorPolynomial (h j) 0 d := fun j d => by
    rw [hhdef]
    simp only
    rw [taylorPolynomial_comp_add]
    exact (taylorPolynomial_mem_of_mem_axis ha hb hBo (hmono j).1 (hmono j).2 hBB
      (taylorPolynomial_generalizedTaylorFunction_mem ha hb hΩF hF hFD hB0 hR j) hδax hδR d).2.2
  -- `f(· + c')` is the translate of `f(· + c)` by `δ`
  have hG : (fun x => f (x + c')) = fun x => f (x + δ + c) := by
    funext x; rw [hδ, add_assoc, sub_add_cancel]
  obtain ⟨hGc, hGD⟩ := monogenic_comp_add hf hD c'
  obtain ⟨Ω₂, hΩ₂def⟩ : ∃ Ω₂ : Set (EuclideanPoint (a + b)),
      Ω₂ = (· + δ) ⁻¹' B ∩ (· + c') ⁻¹' Ω := ⟨_, rfl⟩
  have hΩ₂ : IsOpen Ω₂ := hΩ₂def ▸ (hBo.preimage (continuous_id.add continuous_const)).inter
    (hΩ.preimage (continuous_id.add continuous_const))
  have hΩ₂l : Ω₂ ⊆ (· + δ) ⁻¹' B := hΩ₂def ▸ Set.inter_subset_left
  have hΩ₂r : Ω₂ ⊆ (· + c') ⁻¹' Ω := hΩ₂def ▸ Set.inter_subset_right
  have hmaps : Set.MapsTo (fun w => w + e.symm δ) (ball (0 : EuclideanSpace ℝ (Fin (a + b))) r)
      (ball 0 R) := fun w hw => by
    have h1 : w + e.symm c' ∈ ball (e.symm c') r := by
      rwa [mem_ball, dist_eq_norm, add_sub_cancel_right, ← mem_ball_zero_iff]
    have h2 := hrR h1
    rw [mem_ball, dist_eq_norm] at h2
    rw [mem_ball_zero_iff, hδe]
    convert h2 using 2; abel_nf
  have hB2 : ball (0 : EuclideanSpace ℝ (Fin (a + b))) r ⊆ e ⁻¹' Ω₂ := fun w hw => by
    rw [hΩ₂def]
    have h1 : w + e.symm c' ∈ ball (e.symm c') r := by
      rwa [mem_ball, dist_eq_norm, add_sub_cancel_right, ← mem_ball_zero_iff]
    exact ⟨by simpa [hBdef] using hmaps hw, by simpa using hB (hrR h1)⟩
  have hhm : ∀ j, CliffordContDiffOn 2 (h j) Ω₂ ∧ Set.EqOn (smoothDirac (h j)) 0 Ω₂ := fun j => by
    obtain ⟨h1, h2⟩ := monogenic_comp_add (hmono j).1 (hmono j).2 δ
    rw [hhdef]
    exact ⟨h1.mono hΩ₂l, fun x hx => h2 (hΩ₂l hx)⟩
  have hconv0 := (tendstoLocallyUniformlyOn_sum_generalizedTaylorFunction ha hb hΩF hF hFD
    hB0).comp (fun w => w + e.symm δ) hmaps (continuous_id.add continuous_const).continuousOn
  have hconv : TendstoLocallyUniformlyOn
      (fun N w => ∑ j ∈ Finset.range N, cliffordCoordinatesL2 (h j) w)
      (cliffordCoordinatesL2 fun x => f (x + c')) atTop (ball 0 r) := by
    refine (hconv0.congr fun N w _ => ?_).congr_right fun w _ => ?_
    · simp only [Function.comp_apply, hhdef, cliffordCoordinatesL2_comp_add]
      rfl
    · simp only [Function.comp_apply, hG, cliffordCoordinatesL2_comp_add (fun x => f (x + c)),
        cliffordCoordinatesL2_comp_add f]
      rfl
  have hw : v - e.symm c' ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) r := by
    rwa [mem_ball_zero_iff, ← dist_eq_norm]
  have key := eq_generalizedTaylorFunction_of_tendstoLocallyUniformlyOn ha hb hΩ₂
    (hGc.mono hΩ₂r) (fun x hx => hGD (hΩ₂r hx)) hB2
    (fun j => (hhm j).1) (fun j => (hhm j).2) hclass hconv k hw
  rw [cliffordCoordinatesL2_generalizedTaylorFunctionAt,
    cliffordCoordinatesL2_generalizedTaylorFunctionAt, ← key, hhdef]
  simp only
  rw [cliffordCoordinatesL2_comp_add, hδe]
  congr 1; abel

end Compatibility

end CliffordAnalysis
