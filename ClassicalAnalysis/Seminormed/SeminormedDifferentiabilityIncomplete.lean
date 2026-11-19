/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Seminormed.SeminormedDifferentiability
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nowhere uniform differentiability on an incomplete space

[Bra78s, Lemma 3.3] states that the sets `G_{p,α}(f)` of points of `(p, α)`-uniform
differentiability are dense in `Ω` for every separable normed space `V`; its proof takes a point
in the intersection of a nested sequence of closed balls, which needs `V` complete.  On the space
`finiteSupportSeq` of finitely supported real sequences with the `ℓ²` norm, separable (the
instance below, through the finite-dimensional spans of `e₀, …, e_{N−1}`) and not complete, the
function `oscSum x = ∑ₖ xₖ² sin(1/xₖ)` is differentiable everywhere
(`hasSeminormDerivAt_oscSum`), with derivative `oscSumDeriv x z = ∑_{xₖ ≠ 0} φ'(xₖ) zₖ`, but
no point is one of `(‖·‖, 1/2)`-uniform differentiability
(`uniformDifferentiabilitySet_oscSum_eq_empty`): next to any `x₀` lies `x = x₀ + s eₙ`, `n`
beyond the support of `x₀` and `1/s` an odd multiple of `π`, where the remainder from `x` to `x₀`
is `s = ‖x₀ - x‖`.  So the printed Lemma 3.3 fails
(`not_forall_isOpen_and_subset_closure_uniformDifferentiabilitySet_printed`), and
`finiteSupportSeq` is not complete (`not_completeSpace_finiteSupportSeq`).

The paper's own statements: `Literature/Brackx1978SeminormedDifferentiability.lean`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology Real

namespace ClassicalAnalysis

/-- The finitely supported sequences in `ℓ²(ℕ)`. -/
def finiteSupportSeq : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) where
  carrier := {x | (Function.support ⇑x).Finite}
  add_mem' {x y} hx hy := (hx.union hy).subset (by
    rw [lp.coeFn_add]; exact Function.support_add _ _)
  zero_mem' := by
    show (Function.support ⇑(0 : lp (fun _ : ℕ => ℝ) 2)).Finite
    rw [lp.coeFn_zero, Function.support_zero]
    exact finite_empty
  smul_mem' c x hx := hx.subset (by
    rw [lp.coeFn_smul]; exact Function.support_const_smul_subset c _)

namespace finiteSupportSeq

/-- The `k`-th term of a finitely supported sequence. -/
def coeff (x : finiteSupportSeq) (k : ℕ) : ℝ := (x : lp (fun _ : ℕ => ℝ) 2) k

theorem coeff_add (x y : finiteSupportSeq) (k : ℕ) : coeff (x + y) k = coeff x k + coeff y k :=
  rfl

theorem coeff_sub (x y : finiteSupportSeq) (k : ℕ) : coeff (x - y) k = coeff x k - coeff y k :=
  rfl

theorem coeff_smul (c : ℝ) (x : finiteSupportSeq) (k : ℕ) : coeff (c • x) k = c * coeff x k :=
  rfl

theorem abs_coeff_le (x : finiteSupportSeq) (k : ℕ) : |coeff x k| ≤ ‖x‖ := by
  have := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
    (x : lp (fun _ : ℕ => ℝ) 2) k
  rwa [Real.norm_eq_abs] at this

theorem sum_sq_coeff_le (x : finiteSupportSeq) (s : Finset ℕ) :
    ∑ k ∈ s, coeff x k ^ 2 ≤ ‖x‖ ^ 2 := by
  have := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ENNReal).toReal)
    (x : lp (fun _ : ℕ => ℝ) 2) s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at this
  exact this

/-- The support of a finitely supported sequence. -/
def supp (x : finiteSupportSeq) : Finset ℕ := (show (Function.support
  ⇑(x : lp (fun _ : ℕ => ℝ) 2)).Finite from x.2).toFinset

theorem mem_supp {x : finiteSupportSeq} {k : ℕ} : k ∈ supp x ↔ coeff x k ≠ 0 := by
  simp [supp, coeff]

/-- The unit sequence `eₙ`. -/
def unit (n : ℕ) : finiteSupportSeq :=
  ⟨lp.single 2 n 1, (Set.finite_singleton n).subset fun k hk => by
    by_contra h
    exact hk (lp.single_apply_ne 2 n 1 h)⟩

theorem coeff_unit (n k : ℕ) : coeff (unit n) k = if k = n then 1 else 0 := by
  by_cases h : k = n
  · subst h; simp [coeff, unit]
  · simp [coeff, unit, h]

theorem norm_unit (n : ℕ) : ‖unit n‖ = 1 := by
  rw [← Submodule.norm_coe]
  simp [unit, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

theorem coeff_sum {s : Finset ℕ} (x : ℕ → finiteSupportSeq) (k : ℕ) :
    coeff (∑ j ∈ s, x j) k = ∑ j ∈ s, coeff (x j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

theorem eq_sum_coeff_smul_unit (x : finiteSupportSeq) :
    x = ∑ k ∈ supp x, coeff x k • unit k := by
  refine Subtype.ext (lp.ext (funext fun j => ?_))
  change coeff x j = coeff (∑ k ∈ supp x, coeff x k • unit k) j
  rw [coeff_sum]
  simp only [coeff_smul, coeff_unit, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have h0 : coeff x j = 0 := by
      by_contra h'
      exact h (mem_supp.2 h')
    rw [h0]

/-- `finiteSupportSeq` is separable: the union of the finite-dimensional spans of
`e₀, …, e_{N-1}`. -/
instance : TopologicalSpace.SeparableSpace finiteSupportSeq := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hF : ∀ N : ℕ, TopologicalSpace.IsSeparable
      (Submodule.span ℝ (Set.range fun k : Fin N => unit k) : Set finiteSupportSeq) := by
    intro N
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun k : Fin N => unit k)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have : ProperSpace (Submodule.span ℝ (Set.range fun k : Fin N => unit k)) :=
      FiniteDimensional.proper_real (Submodule.span ℝ (Set.range fun k : Fin N => unit k))
    have : SecondCountableTopology (Submodule.span ℝ (Set.range fun k : Fin N => unit k)) :=
      secondCountable_of_proper
    exact TopologicalSpace.IsSeparable.of_subtype _
  refine (TopologicalSpace.isSeparable_iUnion.2 hF).mono fun x _ => mem_iUnion.2
    ⟨(supp x).sup id + 1, ?_⟩
  have hx := eq_sum_coeff_smul_unit x
  obtain ⟨N, hN⟩ : ∃ N, N = (supp x).sup id + 1 := ⟨_, rfl⟩
  rw [← hN, SetLike.mem_coe, hx]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨k, ?_⟩, rfl⟩)
  have := Finset.le_sup (f := id) hk
  simp only [id] at this
  omega

end finiteSupportSeq

open finiteSupportSeq

/-- `φ(t) = t² sin(1/t)`, with `φ(0) = 0`. -/
def oscSq (t : ℝ) : ℝ := t ^ 2 * sin t⁻¹

/-- `φ'(t) = 2t sin(1/t) − cos(1/t)` for `t ≠ 0`. -/
def oscSqDeriv (t : ℝ) : ℝ := 2 * t * sin t⁻¹ - cos t⁻¹

theorem oscSq_zero : oscSq 0 = 0 := by simp [oscSq]

theorem abs_oscSq_le (t : ℝ) : |oscSq t| ≤ t ^ 2 := by
  rw [oscSq, abs_mul, abs_of_nonneg (sq_nonneg t)]
  exact mul_le_of_le_one_right (sq_nonneg t) (abs_sin_le_one _)

theorem hasDerivAt_oscSq {t : ℝ} (ht : t ≠ 0) : HasDerivAt oscSq (oscSqDeriv t) t := by
  have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
  have h3 := (hasDerivAt_pow 2 t).mul ((Real.hasDerivAt_sin t⁻¹).comp t h1)
  refine HasDerivAt.congr_deriv (f := fun t : ℝ => t ^ 2 * sin t⁻¹) h3 ?_
  simp only [Function.comp_apply, oscSqDeriv]
  field_simp
  ring

/-- `oscSum x = ∑ₖ φ(xₖ)`. -/
def oscSum (x : finiteSupportSeq) : ℝ := ∑ k ∈ supp x, oscSq (coeff x k)

theorem oscSum_eq {x : finiteSupportSeq} {T : Finset ℕ} (hT : supp x ⊆ T) :
    oscSum x = ∑ k ∈ T, oscSq (coeff x k) := by
  refine Finset.sum_subset hT fun k _ hk => ?_
  have : coeff x k = 0 := by
    by_contra h
    exact hk (mem_supp.2 h)
  rw [this, oscSq_zero]

/-- The linear map `z ↦ ∑_{xₖ ≠ 0} φ'(xₖ) zₖ`. -/
def oscSumDerivLinear (x : finiteSupportSeq) : finiteSupportSeq →ₗ[ℝ] ℝ where
  toFun z := ∑ k ∈ supp x, oscSqDeriv (coeff x k) * coeff z k
  map_add' z w := by simp [coeff_add, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [coeff_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The derivative of `oscSum` at `x`. -/
def oscSumDeriv (x : finiteSupportSeq) : finiteSupportSeq →L[ℝ] ℝ :=
  (oscSumDerivLinear x).mkContinuous (∑ k ∈ supp x, |oscSqDeriv (coeff x k)|) fun z => by
    rw [Real.norm_eq_abs, Finset.sum_mul]
    calc |∑ k ∈ supp x, oscSqDeriv (coeff x k) * coeff z k|
        ≤ ∑ k ∈ supp x, |oscSqDeriv (coeff x k) * coeff z k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ supp x, |oscSqDeriv (coeff x k)| * ‖z‖ := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_coeff_le z k) (abs_nonneg _)

theorem oscSumDeriv_apply (x z : finiteSupportSeq) :
    oscSumDeriv x z = ∑ k ∈ supp x, oscSqDeriv (coeff x k) * coeff z k :=
  rfl

/-- `oscSum` is differentiable at every point, with derivative `oscSumDeriv`. -/
theorem hasSeminormDerivAt_oscSum (x : finiteSupportSeq) :
    HasSeminormDerivAt (fun _ : Unit => normSeminorm ℝ ℝ) univ oscSum (oscSumDeriv x) x := by
  intro _ ε hε
  set S := supp x
  have hη : 0 < ε / (2 * (S.card + 1)) := by positivity
  have hk : ∀ k ∈ S, ∃ δ > 0, ∀ t, |t - coeff x k| < δ →
      |oscSq t - oscSq (coeff x k) - oscSqDeriv (coeff x k) * (t - coeff x k)| ≤
        ε / (2 * (S.card + 1)) * |t - coeff x k| := by
    intro k hkS
    have hd := hasDerivAt_iff_isLittleO.1 (hasDerivAt_oscSq (mem_supp.1 hkS))
    rw [Asymptotics.isLittleO_iff] at hd
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hd hη)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have := h (show dist t (coeff x k) < δ by rwa [Real.dist_eq])
    simpa [smul_eq_mul, mul_comm, Real.norm_eq_abs] using this
  choose! δ hδ hδk using hk
  obtain ⟨δ', hδ'S, hδ'⟩ : ∃ δ', (∀ k ∈ S, δ' ≤ δ k) ∧ 0 < δ' :=
    (((Filter.eventually_all_finset S).2 fun k hkS =>
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (hδ k hkS)) fun r hr => hr.2.le).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨min δ' (ε / 2), lt_min hδ' (by positivity), fun y _ hy => ?_⟩
  have hyx1 : ‖y - x‖ < δ' := hy.trans_le (min_le_left _ _)
  have hyx2 : ‖y - x‖ ≤ ε / 2 := hy.le.trans (min_le_right _ _)
  set T := S ∪ supp y
  rw [coe_normSeminorm, Real.norm_eq_abs, oscSum_eq (Finset.subset_union_right : supp y ⊆ T),
    oscSum_eq (Finset.subset_union_left : S ⊆ T), oscSumDeriv_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_sdiff (Finset.subset_union_left : S ⊆ T), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  have h1 : |∑ k ∈ S, (oscSq (coeff y k) - oscSq (coeff x k) -
      oscSqDeriv (coeff x k) * coeff (y - x) k)| ≤ ε / 2 * ‖y - x‖ := by
    calc _ ≤ ∑ k ∈ S, |oscSq (coeff y k) - oscSq (coeff x k) -
          oscSqDeriv (coeff x k) * coeff (y - x) k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ S, ε / (2 * (S.card + 1)) * ‖y - x‖ := Finset.sum_le_sum fun k hkS => by
          rw [coeff_sub]
          have hc : |coeff y k - coeff x k| ≤ ‖y - x‖ := by
            rw [← coeff_sub]; exact abs_coeff_le _ k
          exact (hδk k hkS _ (hc.trans_lt (hyx1.trans_le (hδ'S k hkS)))).trans
            (mul_le_mul_of_nonneg_left hc hη.le)
      _ = S.card * (ε / (2 * (S.card + 1))) * ‖y - x‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ε / 2 * ‖y - x‖ := by
          gcongr
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
  have h2 : |∑ k ∈ T \ S, (oscSq (coeff y k) - oscSq (coeff x k))| ≤ ε / 2 * ‖y - x‖ := by
    have hzero : ∀ k ∈ T \ S, coeff x k = 0 := fun k hk => by
      by_contra h
      exact (Finset.mem_sdiff.1 hk).2 (mem_supp.2 h)
    calc _ ≤ ∑ k ∈ T \ S, |oscSq (coeff y k) - oscSq (coeff x k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ T \ S, coeff (y - x) k ^ 2 := Finset.sum_le_sum fun k hk => by
          rw [hzero k hk, oscSq_zero, sub_zero, coeff_sub, hzero k hk, sub_zero]
          exact abs_oscSq_le _
      _ ≤ ‖y - x‖ ^ 2 := sum_sq_coeff_le _ _
      _ ≤ ε / 2 * ‖y - x‖ := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hyx2 (norm_nonneg _)
  calc |∑ k ∈ T \ S, (oscSq (coeff y k) - oscSq (coeff x k)) + ∑ k ∈ S, (oscSq (coeff y k) -
        oscSq (coeff x k) - oscSqDeriv (coeff x k) * coeff (y - x) k)|
      ≤ |∑ k ∈ T \ S, (oscSq (coeff y k) - oscSq (coeff x k))| + |∑ k ∈ S, (oscSq (coeff y k) -
        oscSq (coeff x k) - oscSqDeriv (coeff x k) * coeff (y - x) k)| := abs_add_le _ _
    _ ≤ ε / 2 * ‖y - x‖ + ε / 2 * ‖y - x‖ := add_le_add h2 h1
    _ = ε * ‖y - x‖ := by ring

/-- `oscSum` is differentiable in `V`. -/
theorem hasSeminormDerivOn_oscSum :
    HasSeminormDerivOn (fun _ : Unit => normSeminorm ℝ ℝ) univ oscSum oscSumDeriv :=
  fun x _ => hasSeminormDerivAt_oscSum x

/-- No point of `finiteSupportSeq` is one of `(‖·‖, 1/2)`-uniform differentiability of
`oscSum`. -/
theorem uniformDifferentiabilitySet_oscSum_eq_empty :
    uniformDifferentiabilitySet (fun _ : Unit => normSeminorm ℝ ℝ) univ oscSum oscSumDeriv ()
      (1 / 2) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro x₀ ⟨-, U, hU, -, δ, hδ, hrem⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  -- an index beyond the support of `x₀`
  set n := (supp x₀).sup id + 1
  have hn : n ∉ supp x₀ := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  have hx₀n : coeff x₀ n = 0 := by
    by_contra h
    exact hn (mem_supp.2 h)
  -- a step `s` with `1/s` an odd multiple of `π`
  have hc : 0 < min r δ := lt_min hr hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (min r δ)⁻¹
  set s := ((2 * m + 1 : ℕ) * π)⁻¹ with hs_def
  have hπ : 0 < ((2 * m + 1 : ℕ) : ℝ) * π := by positivity
  have hs0 : 0 < s := inv_pos.2 hπ
  have hsc : s < min r δ := by
    rw [hs_def, inv_lt_comm₀ hπ hc]
    calc (min r δ)⁻¹ < m := hm
      _ ≤ ((2 * m + 1 : ℕ) : ℝ) * 1 := by push_cast; linarith
      _ ≤ ((2 * m + 1 : ℕ) : ℝ) * π := by gcongr; linarith [Real.two_le_pi]
  have hsin : sin s⁻¹ = 0 := by rw [hs_def, inv_inv, sin_nat_mul_pi]
  have hcos : cos s⁻¹ = -1 := by
    rw [hs_def, inv_inv, cos_nat_mul_pi]
    exact Odd.neg_one_pow ⟨m, rfl⟩
  set x := x₀ + s • unit n with hx_def
  have hxn : coeff x n = s := by
    rw [hx_def, coeff_add, coeff_smul, coeff_unit, hx₀n]; simp
  have hxk : ∀ k, k ≠ n → coeff x k = coeff x₀ k := fun k hk => by
    rw [hx_def, coeff_add, coeff_smul, coeff_unit]; simp [hk]
  have hdist : ‖x₀ - x‖ = s := by
    rw [show x₀ - x = -(s • unit n) by rw [hx_def]; abel, norm_neg, norm_smul, norm_unit,
      mul_one, Real.norm_of_nonneg hs0.le]
  have hxU : x ∈ U := hrU (by
    rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub, hdist]
    exact hsc.trans_le (min_le_left _ _))
  have h := hrem x hxU x₀ (mem_univ _) (by rw [hdist]; exact hsc.trans_le (min_le_right _ _))
  -- the three terms of the remainder
  have hsum : oscSum x = oscSum x₀ + oscSq s := by
    have hT : supp x ⊆ insert n (supp x₀) := fun k hk => by
      rw [Finset.mem_insert]
      by_cases hkn : k = n
      · exact Or.inl hkn
      · rw [mem_supp, hxk k hkn] at hk
        exact Or.inr (mem_supp.2 hk)
    rw [oscSum_eq hT, Finset.sum_insert hn, hxn, add_comm, oscSum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hxk k (fun h' => hn (h' ▸ hk))]
  have hder : oscSumDeriv x (x₀ - x) = oscSqDeriv s * (-s) := by
    have hnx : n ∈ supp x := by
      rw [mem_supp, hxn]; exact hs0.ne'
    rw [oscSumDeriv_apply, Finset.sum_eq_single n]
    · rw [hxn, coeff_sub, hxn, hx₀n]; ring
    · intro k _ hk
      rw [coeff_sub, hxk k hk]; ring
    · exact fun h' => absurd hnx h'
  simp only [coe_normSeminorm, Real.norm_eq_abs, hdist, hsum, hder, oscSq, oscSqDeriv, hsin,
    hcos] at h
  rw [show oscSum x₀ - (oscSum x₀ + s ^ 2 * 0) - (2 * s * 0 - -1) * -s = s by ring,
    abs_of_pos hs0] at h
  linarith

/-- [Bra78s, Lemma 3.3] as printed, for a separable normed space `V`, fails: on the incomplete
space `finiteSupportSeq` the set `G_{‖·‖,1/2}(oscSum)` is empty although `oscSum` is
differentiable in `Ω = V`. -/
theorem not_forall_isOpen_and_subset_closure_uniformDifferentiabilitySet_printed :
    ¬ ∀ (Ω : Set finiteSupportSeq) (f : finiteSupportSeq → ℝ)
        (Df : finiteSupportSeq → finiteSupportSeq →L[ℝ] ℝ), IsOpen Ω →
      HasSeminormDerivOn (fun _ : Unit => normSeminorm ℝ ℝ) Ω f Df →
      ∀ (i : Unit) (α : ℝ), 0 < α →
        IsOpen (uniformDifferentiabilitySet (fun _ : Unit => normSeminorm ℝ ℝ) Ω f Df i α) ∧
          Ω ⊆ closure (uniformDifferentiabilitySet (fun _ : Unit => normSeminorm ℝ ℝ) Ω f Df i
            α) := by
  intro h
  have := (h univ oscSum oscSumDeriv isOpen_univ hasSeminormDerivOn_oscSum () (1 / 2)
    (by norm_num)).2 (mem_univ 0)
  rw [uniformDifferentiabilitySet_oscSum_eq_empty, closure_empty] at this
  exact this

/-- `finiteSupportSeq` is not complete: otherwise it would be a Baire space and [Bra78s,
Lemma 3.3] (`subset_closure_uniformDifferentiabilitySet`) would make `G_{‖·‖,1/2}(oscSum)`
dense. -/
theorem not_completeSpace_finiteSupportSeq : ¬ CompleteSpace finiteSupportSeq := by
  intro hc
  have := subset_closure_uniformDifferentiabilitySet (norm_withSeminorms ℝ ℝ) isOpen_univ
    hasSeminormDerivOn_oscSum () (by norm_num : (0 : ℝ) < 1 / 2) (mem_univ 0)
  rw [uniformDifferentiabilitySet_oscSum_eq_empty, closure_empty] at this
  exact this

end ClassicalAnalysis
