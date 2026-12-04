/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Decomposition

/-!
# The polyaxial expansion is unique

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` monogenic on an open set containing `B(0, R)`,
the components `Π_{(k)} f` of the polyaxial expansion (`Polyaxial/PolyaxialExpansion.lean`) are the only
locally uniform decomposition `f = ∑_{(k)} h_{(k)}` into monogenic functions whose Taylor
polynomials at `0` are kept by `Π_{(k)}` — [DSS92, II.2.3.3, p. 237], whose components are unique in
`L₂` by Lemma 2.3.1, here locally uniformly on a ball about the origin.

* `blockProjection_polyaxialProjection_twoBlocks`, `polyaxialProjection_blockProjection_twoBlocks` —
  `Π(j)Π_{(k)} = Π_{(k)}Π(j) = δ_{j k₁} Π_{(k)}` on polynomials.
* `taylorPolynomial_polyaxialComponent` — the Taylor polynomials of `Π_{(k)} f` are the
  `Π_{(k)} f_d` (the converse of the Taylor expansion).
* `eq_polyaxialComponent_of_tendstoLocallyUniformlyOn` — **uniqueness**: along finite sets of
  indices the derivatives of the partial sums converge, so `f_d = ∑_{j₁+j₂ ≤ d} (h_{(j)})_d`, and
  `Π_{(k)} f_d = (h_{(k)})_d`, `Π_{(k)} f = ∑_d (h_{(k)})_d = h_{(k)}`.
* `polyaxialComponent_polyaxialComponent` — **`Π_{(j)}(Π_{(k)} f) = δ_{(j)(k)} Π_{(k)} f`**: the
  components are idempotent and mutually orthogonal, as on polynomials.
* `generalizedTaylorFunction_polyaxialComponent` — **`(Π_{(k)} f)_j = δ_{j k₁} Π_{(k)} f`**: the
  polyaxial components refine the generalized Taylor functions [DSS92, II.5.2, p. 269].
* `polyaxialComponent_generalizedTaylorFunction` — **`Π_{(k)}(f_j) = δ_{j k₁} Π_{(k)} f`**.

The argument is that of `GeneralizedTaylor/Decomposition.lean` with the two-block projections.
Values are compared through their coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

/-- `Π(j)Π_{(k)} = δ_{j k₁} Π_{(k)}` on polynomials, `Π(j)` the projection of the first block:
`Π_{(k)} = Π(k₁)Π(k₂)` (`polyaxialProjection_eq_prod_blockProjection`) and
`Π(j)Π(k₁) = δ_{j k₁} Π(k₁)`. -/
theorem blockProjection_polyaxialProjection_twoBlocks (ha : 0 < a) (hb : 0 < b) (j : ℕ)
    (k : Fin 2 → ℕ) (P : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 j (polyaxialProjection (twoBlocks a b) k P) =
      if j = k 0 then polyaxialProjection (twoBlocks a b) k P else 0 := by
  have hne := twoBlocks_nonempty ha hb
  rw [polyaxialProjection_eq_prod_blockProjection (twoBlocks_disjoint a b) hne k [0, 1]
    (fun i => by fin_cases i <;> simp)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    mul_apply_eq_comp]
  split_ifs with hjk
  · subst hjk
    exact polyaxialProjection_idem (singleBlock_disjoint _) (fun _ => hne 0) _ _
  · exact polyaxialProjection_polyaxialProjection_of_ne (singleBlock_disjoint _) (fun _ => hne 0)
      (fun h' => hjk (congrFun h' 0)) _

/-- `Π_{(k)}Π(j) = δ_{j k₁} Π_{(k)}` on polynomials: `Π(j)` commutes with `Π(k₂)`
(`blockProjection_comm`). -/
theorem polyaxialProjection_blockProjection_twoBlocks (ha : 0 < a) (hb : 0 < b) (j : ℕ)
    (k : Fin 2 → ℕ) (P : CliffordPolynomial (a + b)) :
    polyaxialProjection (twoBlocks a b) k (blockProjection (twoBlocks a b) 0 j P) =
      if j = k 0 then polyaxialProjection (twoBlocks a b) k P else 0 := by
  have hd := twoBlocks_disjoint a b
  have hne := twoBlocks_nonempty ha hb
  rw [polyaxialProjection_eq_prod_blockProjection hd hne k [0, 1]
    (fun i => by fin_cases i <;> simp)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    mul_apply_eq_comp]
  rw [blockProjection_comm hd hne 1 0 (k 1) j]
  split_ifs with hjk
  · subst hjk
    rw [show blockProjection (twoBlocks a b) 0 (k 0) (blockProjection (twoBlocks a b) 0 (k 0)
        (blockProjection (twoBlocks a b) 1 (k 1) P)) =
        blockProjection (twoBlocks a b) 0 (k 0) (blockProjection (twoBlocks a b) 1 (k 1) P) from
      polyaxialProjection_idem (singleBlock_disjoint _) (fun _ => hne 0) _ _]
  · exact polyaxialProjection_polyaxialProjection_of_ne (singleBlock_disjoint _) (fun _ => hne 0)
      (fun h' => hjk (congrFun h' 0).symm) _

section Decomposition

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hB

/-- **The Taylor polynomials of `Π_{(k)} f` are the `Π_{(k)} f_d`**, `R > 0`: so `Π_{(k)}` keeps
them. -/
theorem taylorPolynomial_polyaxialComponent (hR : 0 < R) (k : Fin 2 → ℕ) (d : ℕ) :
    taylorPolynomial (polyaxialComponent f k) 0 d =
      polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d) := by
  have hn : 2 ≤ a + b := by omega
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω := hB (mem_ball_self hR)
  have hP : ∀ d, polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d) ∈
      homogeneousMonogenicSubmodule (a + b) d := fun d => by
    have hT := (mem_homogeneousMonogenicSubmodule _).1 (taylorPolynomial_spec hn hΩ hf hD h0 d).1
    exact (mem_homogeneousMonogenicSubmodule _).2
      ⟨polyaxialProjection_mem_homogeneous ha hb k hT.1,
        polynomialMonogenic_polyaxialProjection (twoBlocks_disjoint a b) (twoBlocks_nonempty ha hb)
          twoBlocks_cover k hT.2⟩
  have h := (monogenic_and_taylor_of_tendstoLocallyUniformlyOn hn hP hR
    (tendstoLocallyUniformlyOn_polyaxialComponent ha hb hΩ hf hD hB k)).2 d
  refine cliffordPolynomialRealize_injective (a + b) ?_
  rw [cliffordPolynomialRealize_taylorPolynomial, h]

/-- **The polyaxial expansion is unique** ([DSS92, II.2.3.3, p. 237]), `0 < a`, `0 < b`: if
`f = ∑_{(k)} h_{(k)}` locally uniformly on `B(0, R)` along finite sets of indices, each `h_{(k)}`
monogenic on `Ω` with Taylor polynomials kept by `Π_{(k)}` (as those of `Π_{(k)} f` are,
`taylorPolynomial_polyaxialComponent`), then `h_{(k)} = Π_{(k)} f` on `B(0, R)`, in coordinates. -/
theorem eq_polyaxialComponent_of_tendstoLocallyUniformlyOn
    {h : (Fin 2 → ℕ) → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hh : ∀ j, CliffordContDiffOn 2 (h j) Ω) (hDh : ∀ j, Set.EqOn (smoothDirac (h j)) 0 Ω)
    (hclass : ∀ j d, polyaxialProjection (twoBlocks a b) j (taylorPolynomial (h j) 0 d) =
      taylorPolynomial (h j) 0 d)
    (hconv : TendstoLocallyUniformlyOn
      (fun t : Finset (Fin 2 → ℕ) => fun v => ∑ j ∈ t, cliffordCoordinatesL2 (h j) v)
      (cliffordCoordinatesL2 f) atTop (ball 0 R))
    (k : Fin 2 → ℕ) {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 (h k) v = cliffordCoordinatesL2 (polyaxialComponent f k) v := by
  classical
  have hn : 2 ≤ a + b := by omega
  have hR : 0 < R := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  set e := euclideanSpaceEquiv (a + b)
  have h0 : e 0 ∈ Ω := hB (mem_ball_self hR)
  set Ω' : Set (EuclideanPoint (a + b)) := e.symm ⁻¹' ball 0 R
  have hΩ' : IsOpen Ω' := isOpen_ball.preimage e.symm.continuous
  have hΩe : e ⁻¹' Ω' = ball 0 R := by ext w; simp [Ω', e]
  have hΩ'Ω : Ω' ⊆ Ω := fun x hx => by simpa [e] using hB (show e.symm x ∈ ball 0 R from hx)
  have hhΩ' : ∀ j, CliffordContDiffOn 2 (h j) Ω' ∧ Set.EqOn (smoothDirac (h j)) 0 Ω' := fun j =>
    ⟨(hh j).mono hΩ'Ω, fun x hx => hDh j (hΩ'Ω hx)⟩
  have hhom : ∀ j d, taylorPolynomial (h j) 0 d ∈ homogeneousCliffordSubmodule (a + b) d :=
    fun j d => ((mem_homogeneousMonogenicSubmodule _).1
      (taylorPolynomial_spec hn hΩ (hh j) (hDh j) h0 d).1).1
  -- the Taylor polynomials of `h_{(j)}` of degree `d < j₁ + j₂` vanish
  have hvan : ∀ j d, d < j 0 + j 1 → taylorPolynomial (h j) 0 d = 0 := fun j d hdj => by
    rw [← hclass j d]; exact polyaxialProjection_eq_zero_of_lt ha hb (hhom j d) hdj
  set S : ℕ → Finset (Fin 2 → ℕ) := fun d => Fintype.piFinset fun _ => Finset.range (d + 1)
  have hS : ∀ d j, j ∉ S d → taylorPolynomial (h j) 0 d = 0 := fun d j hj => by
    refine hvan j d ?_
    simp only [S, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hj
    obtain ⟨i, hi⟩ := hj
    fin_cases i <;> simp at hi <;> omega
  -- the Taylor polynomials of the limit
  have hTf : ∀ d, taylorPolynomial f 0 d = ∑ j ∈ S d, taylorPolynomial (h j) 0 d := fun d => by
    have hF : ∀ᶠ t in (atTop : Filter (Finset (Fin 2 → ℕ))),
        CliffordContDiffOn 2 (fun x => ∑ j ∈ t, h j x) Ω' ∧
          Set.EqOn (smoothDirac fun x => ∑ j ∈ t, h j x) 0 Ω' :=
      Eventually.of_forall fun t => ⟨CliffordContDiffOn.finset_sum fun j _ => (hhΩ' j).1,
        fun x hx => by
          rw [smoothDirac_finset_sum_apply _ hΩ' (fun j _ => (hhΩ' j).1.of_le (by norm_num)) hx]
          simp [(hhΩ' _).2 hx]⟩
    have hlim : TendstoLocallyUniformlyOn
        (fun t : Finset (Fin 2 → ℕ) => cliffordCoordinatesL2 (fun x => ∑ j ∈ t, h j x))
        (cliffordCoordinatesL2 f) atTop (e ⁻¹' Ω') := by
      rw [hΩe]
      refine hconv.congr fun t w _ => ?_
      simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
    refine cliffordPolynomialRealize_injective (a + b) (funext fun x => ?_)
    refine (euclideanCliffordCoordinateEquiv (a + b)).injective (funext fun s => ?_)
    set w := e.symm x
    have hxw : x = e w := by simp [w, e]
    have hcoord : ∀ P : CliffordPolynomial (a + b), euclideanCliffordCoordinateEquiv (a + b)
        (cliffordPolynomialRealize (a + b) P x) s =
        cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b) P) w s := fun P => by
      rw [hxw]; rfl
    set Dj : (Fin 2 → ℕ) → ℝ := fun j => iteratedDirDeriv (List.replicate d w)
      (fun y => cliffordCoordinatesL2 (h j) y s) 0
    have hDj : ∀ j, j ∉ S d → Dj j = 0 := fun j hj => by
      have h1 := cliffordCoordinatesL2_taylorPolynomial hn hΩ (hh j) (hDh j) h0 d w s
      rw [hS d j hj, map_zero] at h1
      simp only [cliffordCoordinatesL2, cliffordCoordinates, Pi.zero_apply, map_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (by positivity)
    have hv0 : (0 : EuclideanSpace ℝ (Fin (a + b))) ∈ e ⁻¹' Ω' := hΩe ▸ mem_ball_self hR
    have hU : IsOpen (e ⁻¹' Ω') := hΩ'.preimage e.continuous
    have hT : Tendsto (fun t : Finset (Fin 2 → ℕ) => ∑ j ∈ t, Dj j) atTop
        (𝓝 (iteratedDirDeriv (List.replicate d w) (fun y => cliffordCoordinatesL2 f y s) 0)) := by
      refine ((tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothDirac hn hΩ' hF hlim s
        (List.replicate d w)).tendsto_at hv0).congr fun t => ?_
      have hfun : (fun y => cliffordCoordinatesL2 (fun x => ∑ j ∈ t, h j x) y s) =
          fun y => ∑ j ∈ t, cliffordCoordinatesL2 (h j) y s := by
        funext y; simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
      rw [hfun]
      exact iteratedDirDeriv_finset_sum_eqOn hn _ hU (fun j _ y hy =>
        ((hhΩ' j).1.harmonicOnNhd hΩ' (hhΩ' j).2 y hy).comp_CLM
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (a + b)) => ℝ) s)) _ hv0
    have hDf : iteratedDirDeriv (List.replicate d w) (fun y => cliffordCoordinatesL2 f y s) 0 =
        ∑ j ∈ S d, Dj j := by
      refine tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop (S d)] with t ht
      exact Finset.sum_subset ht fun j _ hj => hDj j hj
    rw [hcoord, hcoord, cliffordCoordinatesL2_taylorPolynomial hn hΩ hf hD h0, hDf, Finset.mul_sum,
      map_sum]
    have hsumc : ∀ (t : Finset (Fin 2 → ℕ)) (P : (Fin 2 → ℕ) → CliffordPolynomial (a + b)),
        cliffordCoordinatesL2 (∑ j ∈ t, cliffordPolynomialRealize (a + b) (P j)) w s =
        ∑ j ∈ t, cliffordCoordinatesL2
          (cliffordPolynomialRealize (a + b) (P j)) w s := fun t P => by
      simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
    rw [hsumc]
    exact Finset.sum_congr rfl fun j _ =>
      (cliffordCoordinatesL2_taylorPolynomial hn hΩ (hh j) (hDh j) h0 d w s).symm
  -- `Π_{(k)} f_d = (h_{(k)})_d`
  have hproj : ∀ d, polyaxialProjection (twoBlocks a b) k (taylorPolynomial f 0 d) =
      taylorPolynomial (h k) 0 d := fun d => by
    rw [hTf d, map_sum]
    have hterm : ∀ j, polyaxialProjection (twoBlocks a b) k (taylorPolynomial (h j) 0 d) =
        if j = k then taylorPolynomial (h k) 0 d else 0 := fun j => by
      split_ifs with hjk
      · subst hjk; exact hclass j d
      · rw [← hclass j d, polyaxialProjection_polyaxialProjection_of_ne (twoBlocks_disjoint a b)
          (twoBlocks_nonempty ha hb) (Ne.symm hjk)]
    simp only [hterm, Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · exact (hS d k hk).symm
  -- summing over `d`
  rw [cliffordCoordinatesL2_polyaxialComponent]
  simp only [hproj]
  have hTay := hasSum_cliffordTaylorTerm_of_ball_subset hn hΩ (hh k) (hDh k) hB (y₀ := 0) hv
  simp only [sub_zero] at hTay
  exact (hTay.congr_fun fun d => (taylorPolynomial_spec hn hΩ (hh k) (hDh k) h0 d).2 v).tsum_eq.symm

/-- **The polyaxial components are idempotent and mutually orthogonal**:
`Π_{(j)}(Π_{(k)} f) = Π_{(k)} f` for `(j) = (k)` and `0` otherwise, for `R > 0` — the functions
analogue of `Π_{(j)}Π_{(k)} = δ_{(j)(k)} Π_{(k)}` [DSS92, II.2.3, Remarks 2.2.2 (1), p. 234, the
`Π_{(k)}` orthogonal projections], through the Taylor polynomials `Π_{(k)} f_d` of `Π_{(k)} f`. -/
theorem polyaxialComponent_polyaxialComponent (hR : 0 < R) (j k : Fin 2 → ℕ) :
    polyaxialComponent (polyaxialComponent f k) j =
      if j = k then polyaxialComponent f k else 0 := by
  have hdisj := twoBlocks_disjoint a b
  have hne := twoBlocks_nonempty ha hb
  have hT := taylorPolynomial_polyaxialComponent ha hb hΩ hf hD hB hR k
  split_ifs with hjk
  · subst hjk
    funext x
    simp only [polyaxialComponent, hT, polyaxialProjection_idem hdisj hne]
  · funext x
    simp only [polyaxialComponent, hT, polyaxialProjection_polyaxialProjection_of_ne hdisj hne hjk,
      map_zero]
    simp [cliffordCoordinatesL2, cliffordCoordinates]

/-- **The generalized Taylor functions of a polyaxial component**: `(Π_{(k)} f)_j = Π_{(k)} f` for
`j = k₁` and `0` otherwise, for `R > 0` — so `Π_{(k)} f ∈ T_{k₁}`, the functions form of
`Π(j)Π_{(k)} = δ_{j k₁} Π_{(k)}` and of `Π(k₁) = ∑_{k₂} Π_{(k₁,k₂)}` [DSS92, II.5.2, p. 269]. -/
theorem generalizedTaylorFunction_polyaxialComponent (hR : 0 < R) (j : ℕ) (k : Fin 2 → ℕ) :
    generalizedTaylorFunction (polyaxialComponent f k) j =
      if j = k 0 then polyaxialComponent f k else 0 := by
  have hT := taylorPolynomial_polyaxialComponent ha hb hΩ hf hD hB hR k
  split_ifs with hjk
  · funext x
    simp only [generalizedTaylorFunction, polyaxialComponent, hT,
      blockProjection_polyaxialProjection_twoBlocks ha hb, hjk, ↓reduceIte]
  · funext x
    simp only [generalizedTaylorFunction, hT, blockProjection_polyaxialProjection_twoBlocks ha hb,
      hjk, ↓reduceIte, map_zero]
    simp [cliffordCoordinatesL2, cliffordCoordinates]

/-- **The polyaxial components of a generalized Taylor function**: `Π_{(k)}(f_j) = Π_{(k)} f` for
`j = k₁` and `0` otherwise, for `R > 0` — the functions form of `Π_{(k)}Π(j) = δ_{j k₁} Π_{(k)}`
[DSS92, II.5.2, p. 269]. -/
theorem polyaxialComponent_generalizedTaylorFunction (hR : 0 < R) (j : ℕ) (k : Fin 2 → ℕ) :
    polyaxialComponent (generalizedTaylorFunction f j) k =
      if j = k 0 then polyaxialComponent f k else 0 := by
  have hT := taylorPolynomial_generalizedTaylorFunction ha hb hΩ hf hD hB hR j
  split_ifs with hjk
  · funext x
    simp only [polyaxialComponent, hT]
    simp only [polyaxialProjection_blockProjection_twoBlocks ha hb, hjk, ↓reduceIte]
  · funext x
    simp only [polyaxialComponent, hT]
    simp only [polyaxialProjection_blockProjection_twoBlocks ha hb, hjk, ↓reduceIte, map_zero]
    simp [cliffordCoordinatesL2, cliffordCoordinates]

end Decomposition

end CliffordAnalysis
