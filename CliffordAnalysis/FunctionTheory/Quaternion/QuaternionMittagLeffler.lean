/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionPrincipalPart

/-!
# Mittag-Leffler's theorem for `Dᵏ`

[Bra76b, Theorem 5.2, p. 145]: given points `a_i` without accumulation point in `ℝ⁴` and principal
parts `G_i` of orders `p_i > 0` at them, some `f` is left-`(k)`-meromorphic in `ℝ⁴`, with a
left-`(k)`-pole of order `p_i` and principal part `G_i` at each `a_i`
(`exists_quaternionMeromorphic_principalPart`).

## The argument

The paper's.  A principal part at `a ≠ 0` is left-`(k)`-monogenic in `B(0, |a|)`; each of its terms is
`((x₀ − a₀)ʲ/j!)` times a left monogenic function, whose Taylor series converges normally in
`|x| ≤ |a|/2` (`exists_summable_norm_taylor_le`), so a partial sum `V` of it approximates within any
`ε` there, and `((x₀ − a₀)ʲ/j!) V` is left-`(k)`-entire for `j < k`
(`exists_isQuaternionEntire_approx_quaternionPrincipalPart`).  Take `V_i` within `2⁻ⁱ` of `G_i` in
`|x| < |a_i|/2` and `f = ∑ᵢ (G_i − V_i)`: in `B(0, R)` only finitely many `a_i` have `|a_i| ≤ 2R`
(`finite_setOf_euclideanNorm_le`), and the other terms converge uniformly there, to a
left-`(k)`-monogenic function by Weierstrass's theorem (Theorem 1.7).  The poles and their order
come from `isQuaternionPole_of_eqOn`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

theorem euclideanNorm_zero_four : euclideanNorm (0 : EuclideanPoint 4) = 0 := by
  rw [show (0 : EuclideanPoint 4) = 𝔢 0 from (map_zero _).symm, euclideanNorm_euclideanSpaceEquiv,
    norm_zero]

/-! ## Approximation by entire functions -/

/-- **A left monogenic function is approximated by its Taylor polynomials**: for `g` left monogenic
on `U ⊇ B(0, R)` and `0 < ρ < R`, some left-monogenic entire `V` is within `ε` of `g` in `|x| ≤ ρ`. -/
theorem exists_isQuaternionEntire_approx {g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) (hD : EqOn (quaternionDirac g) 0 U) {R ρ ε : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hB : euclideanBall 0 R ⊆ U) (hε : 0 < ε) :
    ∃ V, IsQuaternionEntire 1 V ∧ ∀ x, euclideanNorm x ≤ ρ → ‖g x - V x‖ < ε := by
  obtain ⟨C, hC, hCb⟩ := exists_summable_norm_taylor_le hU hg hD hρ hρR hB
  have h0U : (0 : EuclideanPoint 4) ∈ U := hB (show euclideanNorm (0 - 0) < R by
    rw [sub_zero, euclideanNorm_zero_four]; linarith)
  have hA : AnalyticOnNhd ℝ g U :=
    analyticOnNhd_of_quaternionDirac_iterate_eqOn_zero (k := 1) hU (by exact_mod_cast hg) hD
  obtain ⟨N, hN⟩ : ∃ N, ∑' n, C (n + N) < ε :=
    ((tendsto_order.1 (tendsto_sum_nat_add C)).2 ε hε).exists
  refine ⟨fun x => ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ • quaternionTaylorTerm g 0 n x,
    isQuaternionEntire_sum _ fun n _ => ⟨(contDiff_quaternionTaylorTerm g 0 n).const_smul _,
      fun y => ?_⟩, fun x hx => ?_⟩
  · have h1 := quaternionDirac_iterate_quaternionTaylorTerm_eq_zero (k := 1) hU hA hD h0U n y
    rw [show min 1 (n + 1) = 1 by omega] at h1
    simp only [Function.iterate_one] at h1 ⊢
    rw [quaternionDirac_const_smul _ ((contDiff_quaternionTaylorTerm g 0 n).differentiable
      (by simp) y), h1, smul_zero]
  · have hxB : x ∈ euclideanBall (0 : EuclideanPoint 4) R :=
      show euclideanNorm (x - 0) < R by rw [sub_zero]; linarith
    have hs := hasSum_taylor_of_euclideanBall_subset (k := 1) hU (by exact_mod_cast hg) hD hB hxB
    simp only [sub_zero] at hs
    have ht := (hasSum_nat_add_iff' N).2 hs
    change ‖g x - ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n g 0 (fun _ => x)‖ < ε
    rw [← ht.tsum_eq]
    exact lt_of_le_of_lt (tsum_of_norm_bounded ((summable_nat_add_iff N).2 hC).hasSum
      fun n => hCb (n + N) x hx) hN

/-- **An outer term at `a` is approximated by entire functions**: for `j < k` and `0 < ρ < |a|`,
some left-`(k)`-entire `V` is within `ε` of `((x₀ − a₀)ʲ/j!) Q_s(x − a) c` in `|x| ≤ ρ`. -/
theorem exists_isQuaternionEntire_approx_outerTerm {k j : ℕ} (hj : j < k) {d : ℕ}
    (s : Fin d → Fin 3) (c : ℍ) {a : EuclideanPoint 4} {ρ ε : ℝ} (hρ : 0 < ρ)
    (hρa : ρ < euclideanNorm a) (hε : 0 < ε) :
    ∃ V, IsQuaternionEntire k V ∧ ∀ x, euclideanNorm x ≤ ρ →
      ‖axisPower j ((x - a) 0) • (quaternionOuterFunction s (x - a) * c) - V x‖ < ε := by
  set g : EuclideanPoint 4 → ℍ := fun x => quaternionOuterFunction s (x - a) * c with hg_def
  have hg : ContDiffOn ℝ ∞ g {x | x ≠ a} :=
    (contDiffOn_quaternionOuterFunction_mul s c).comp (contDiff_id.sub contDiff_const).contDiffOn
      fun _ hx => sub_ne_zero.2 hx
  have hgD : EqOn (quaternionDirac g) 0 {x | x ≠ a} := fun x hx => by
    have := congrFun (quaternionDirac_iterate_comp_sub a (fun y => quaternionOuterFunction s y * c) 1) x
    simp only [Function.iterate_one] at this
    rw [hg_def, this]
    exact quaternionDirac_quaternionOuterFunction_mul s c (sub_ne_zero.2 hx)
  have hB : euclideanBall 0 (euclideanNorm a) ⊆ {x | x ≠ a} := fun x hx hxa => by
    have : euclideanNorm (x - 0) < euclideanNorm a := hx
    rw [sub_zero, hxa] at this
    exact lt_irrefl _ this
  have hax : ContDiff ℝ ∞ fun x : EuclideanPoint 4 => axisPower j ((x - a) 0) := by
    simp only [axisPower]; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_euclideanClosedBall (0 : EuclideanPoint 4) ρ).exists_bound_of_continuousOn
    hax.continuous.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  obtain ⟨V', hV', hV'b⟩ := exists_isQuaternionEntire_approx isOpen_ne
    (hg.of_le (by exact_mod_cast le_top)) hgD hρ hρa hB (ε := ε / (max M 0 + 1)) (by positivity)
  refine ⟨fun x => axisPower j ((x - a) 0) • V' x, ⟨ContDiff.smul hax hV'.1, fun x => ?_⟩,
    fun x hx => ?_⟩
  · -- translate to `0`
    set P : EuclideanPoint 4 → ℍ := fun y => V' (y + a)
    have hP : ContDiff ℝ ∞ P := hV'.1.comp (contDiff_id.add contDiff_const)
    have hPD : ∀ y, quaternionDirac P y = 0 := fun y => by
      have := congrFun (quaternionDirac_iterate_comp_sub (-a) V' 1) y
      simp only [Function.iterate_one, sub_neg_eq_add] at this
      rw [this]
      exact hV'.2 (y + a)
    have hfun : (fun x => axisPower j ((x - a) 0) • V' x) =
        fun x => (fun y => axisPower j (y 0) • P y) (x - a) := by
      funext x; simp [P]
    rw [hfun, quaternionDirac_iterate_comp_sub a (fun y => axisPower j (y 0) • P y)]
    exact quaternionDirac_iterate_axisPower_smul_eqOn_zero isOpen_univ hP.contDiffOn
      (fun y _ => hPD y) hj (mem_univ _)
  · have hxc : x ∈ euclideanClosedBall (0 : EuclideanPoint 4) ρ :=
      show euclideanNorm (x - 0) ≤ ρ by rwa [sub_zero]
    rw [← smul_sub, norm_smul]
    have h1 : ‖axisPower j ((x - a) 0)‖ ≤ max M 0 := (hM x hxc).trans (le_max_left _ _)
    calc ‖axisPower j ((x - a) 0)‖ * ‖g x - V' x‖ ≤ max M 0 * (ε / (max M 0 + 1)) :=
          mul_le_mul h1 (hV'b x hx).le (norm_nonneg _) hM0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith

/-- Approximation by entire functions is preserved by finite sums. -/
theorem exists_isQuaternionEntire_approx_sum {k : ℕ} {ι : Type*} (t : Finset ι)
    {F : ι → EuclideanPoint 4 → ℍ} {K : Set (EuclideanPoint 4)}
    (hF : ∀ i ∈ t, ∀ ε > 0, ∃ V, IsQuaternionEntire k V ∧ ∀ x ∈ K, ‖F i x - V x‖ < ε) :
    ∀ ε > 0, ∃ V, IsQuaternionEntire k V ∧ ∀ x ∈ K, ‖∑ i ∈ t, F i x - V x‖ < ε := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro ε hε
    exact ⟨fun _ => 0, ⟨contDiff_const, fun x =>
      quaternionDirac_iterate_eqOn_zero_of_eqOn_zero isOpen_univ (fun _ _ => rfl) k (mem_univ x)⟩,
      fun x _ => by simpa using hε⟩
  | insert i t hi ih =>
    intro ε hε
    obtain ⟨V₁, hV₁, hb₁⟩ := hF i (Finset.mem_insert_self i t) (ε / 2) (half_pos hε)
    obtain ⟨V₂, hV₂, hb₂⟩ := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)) (ε / 2) (half_pos hε)
    refine ⟨fun x => V₁ x + V₂ x, ⟨hV₁.1.add hV₂.1, fun x => ?_⟩, fun x hx => ?_⟩
    · rw [quaternionDirac_iterate_add_eqOn isOpen_univ hV₁.1.contDiffOn hV₂.1.contDiffOn k (mem_univ x)]
      simp [hV₁.2 x, hV₂.2 x]
    · rw [Finset.sum_insert hi]
      have h := norm_add_le (F i x - V₁ x) (∑ j ∈ t, F j x - V₂ x)
      rw [show F i x - V₁ x + (∑ j ∈ t, F j x - V₂ x) = F i x + ∑ j ∈ t, F j x - (V₁ x + V₂ x) by
        abel] at h
      linarith [hb₁ x hx, hb₂ x hx]

/-- **A principal part at `a ≠ 0` is approximated by entire functions** in `|x| ≤ ρ < |a|`. -/
theorem exists_isQuaternionEntire_approx_quaternionPrincipalPart (k p : ℕ)
    (b : (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ) {a : EuclideanPoint 4} {ρ ε : ℝ} (hρ : 0 < ρ)
    (hρa : ρ < euclideanNorm a) (hε : 0 < ε) :
    ∃ V, IsQuaternionEntire k V ∧ ∀ x, euclideanNorm x ≤ ρ →
      ‖quaternionPrincipalPart k p b (x - a) - V x‖ < ε := by
  obtain ⟨V, hV, hb⟩ := exists_isQuaternionEntire_approx_sum (K := {x | euclideanNorm x ≤ ρ})
    (Finset.range p) (F := fun d x => ∑ j ∈ Finset.range k, ∑ s : Fin d → Fin 3,
      axisPower j ((x - a) 0) • (quaternionOuterFunction s (x - a) * b d j s))
    (fun d _ => exists_isQuaternionEntire_approx_sum (Finset.range k) fun j hj =>
      exists_isQuaternionEntire_approx_sum Finset.univ fun s _ ε hε =>
        have ⟨V, hV, hb⟩ := exists_isQuaternionEntire_approx_outerTerm (Finset.mem_range.1 hj) s
          (b d j s) hρ hρa hε
        ⟨V, hV, fun x hx => hb x hx⟩) ε hε
  exact ⟨V, hV, fun x hx => hb x hx⟩

/-! ## Mittag-Leffler's theorem -/

/-- Points without accumulation point: only finitely many lie in each closed ball. -/
theorem finite_setOf_euclideanNorm_le {a : ℕ → EuclideanPoint 4} (ha : Function.Injective a)
    (hacc : ∀ x, ¬ AccPt x (𝓟 (range a))) (R : ℝ) : {i | euclideanNorm (a i) ≤ R}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := (Set.Infinite.image ha.injOn hinf).exists_accPt_of_subset_isCompact
    (isCompact_euclideanClosedBall 0 R) (by
      rintro _ ⟨i, hi, rfl⟩
      show euclideanNorm (a i - 0) ≤ R
      rw [sub_zero]; exact hi)
  exact hacc x (hx.mono (principal_mono.2 (image_subset_range _ _)))

/-- **Mittag-Leffler's theorem** [Bra76b, Theorem 5.2]: for distinct points `a_i` without
accumulation point in `ℝ⁴` and principal parts `G_i(x) = ∑_{d<p_i} ∑_{j<k} ∑_s ((x₀ − a_{i,0})ʲ/j!)
Q_s(x − a_i) b^{(i)}_{d,j,s}`, `p_i > 0`, each with `a_i` a non-left-`(k)`-monogenic point, some `f` is
left-`(k)`-meromorphic in `ℝ⁴` with a left-`(k)`-pole of order `p_i` at each `a_i`, `f − G_i` being
left-`(k)`-monogenic near `a_i`. -/
theorem exists_quaternionMeromorphic_principalPart {k : ℕ} {a : ℕ → EuclideanPoint 4}
    (ha : Function.Injective a) (hacc : ∀ x, ¬ AccPt x (𝓟 (range a))) {p : ℕ → ℕ}
    (hp : ∀ i, 0 < p i) (b : ℕ → (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ)
    (hG : ∀ i, IsQuaternionNonMonogenicPoint k
      (fun x => quaternionPrincipalPart k (p i) (b i) (x - a i)) (a i)) :
    ∃ f : EuclideanPoint 4 → ℍ, IsQuaternionMeromorphic k f univ ∧ ∀ i,
      IsQuaternionPole k f (a i) (p i) ∧ ∃ r > 0, ∃ h : EuclideanPoint 4 → ℍ,
        ContDiffOn ℝ ∞ h (euclideanBall (a i) r) ∧
        EqOn (quaternionDirac^[k] h) 0 (euclideanBall (a i) r) ∧
        EqOn f (fun x => quaternionPrincipalPart k (p i) (b i) (x - a i) + h x)
          (euclideanBall (a i) r) := by
  set G : ℕ → EuclideanPoint 4 → ℍ := fun i x => quaternionPrincipalPart k (p i) (b i) (x - a i)
    with hG_def
  have hGs : ∀ i, ContDiffOn ℝ ∞ (G i) {x | x ≠ a i} := fun i =>
    contDiffOn_quaternionPrincipalPart_sub k (p i) (b i) (a i)
  have hGD : ∀ i, EqOn (quaternionDirac^[k] (G i)) 0 {x | x ≠ a i} := fun i =>
    quaternionDirac_iterate_quaternionPrincipalPart_sub_eqOn_zero k (p i) (b i) (a i)
  -- the approximations
  have happrox : ∀ i, ∃ V, IsQuaternionEntire k V ∧ ∀ x, euclideanNorm x < euclideanNorm (a i) / 2 →
      ‖G i x - V x‖ ≤ (1 / 2 : ℝ) ^ i := by
    intro i
    rcases eq_or_ne (a i) 0 with h0 | h0
    · refine ⟨fun _ => 0, ⟨contDiff_const, fun x => quaternionDirac_iterate_eqOn_zero_of_eqOn_zero
        isOpen_univ (fun _ _ => rfl) k (mem_univ x)⟩, fun x hx => ?_⟩
      rw [h0, euclideanNorm_zero_four, zero_div] at hx
      exact absurd hx (not_lt.2 (euclideanNorm_nonneg x))
    · have hpos : 0 < euclideanNorm (a i) := euclideanNorm_pos_of_ne_zero h0
      obtain ⟨V, hV, hb⟩ := exists_isQuaternionEntire_approx_quaternionPrincipalPart k (p i) (b i)
        (half_pos hpos) (half_lt_self hpos) (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) i)
      exact ⟨V, hV, fun x hx => (hb x hx.le).le⟩
  choose V hV hVb using happrox
  set f : EuclideanPoint 4 → ℍ := fun x => ∑' i, (G i x - V i x) with hf_def
  have hfin := finite_setOf_euclideanNorm_le ha hacc
  -- the structure of `f` in `B(0, R)`
  have hloc : ∀ R, 0 < R → ∃ H : EuclideanPoint 4 → ℍ, ContDiffOn ℝ ∞ H (euclideanBall 0 R) ∧
      EqOn (quaternionDirac^[k] H) 0 (euclideanBall 0 R) ∧
      ∀ x ∈ euclideanBall (0 : EuclideanPoint 4) R,
        f x = ∑ i ∈ (hfin (2 * R)).toFinset, G i x + H x := by
    intro R hR
    set T := (hfin (2 * R)).toFinset with hT_def
    have hT : ∀ i, i ∉ T → R < euclideanNorm (a i) / 2 := fun i hi => by
      have : ¬ euclideanNorm (a i) ≤ 2 * R := by simpa [hT_def] using hi
      linarith
    have hball : IsOpen (euclideanBall (0 : EuclideanPoint 4) R) := isOpen_euclideanBall 0 R
    set u : ℕ → EuclideanPoint 4 → ℍ := fun i x => if i ∈ T then 0 else G i x - V i x with hu_def
    have hub : ∀ i, ∀ x ∈ euclideanBall (0 : EuclideanPoint 4) R, ‖u i x‖ ≤ (1 / 2 : ℝ) ^ i :=
      fun i x hx => by
        by_cases hi : i ∈ T
        · simp [hu_def, hi]
        · simp only [hu_def, hi, ↓reduceIte]
          have hx' : euclideanNorm x < R := by simpa [euclideanBall] using hx
          exact hVb i x (hx'.trans (hT i hi))
    have hgeo : Summable fun i : ℕ => (1 / 2 : ℝ) ^ i := summable_geometric_two
    have hus : ∀ i, ContDiffOn ℝ ∞ (u i) (euclideanBall 0 R) ∧
        EqOn (quaternionDirac^[k] (u i)) 0 (euclideanBall 0 R) := by
      intro i
      by_cases hi : i ∈ T
      · have : u i = fun _ => 0 := funext fun x => by simp [hu_def, hi]
        rw [this]
        exact ⟨contDiffOn_const, quaternionDirac_iterate_eqOn_zero_of_eqOn_zero hball (fun _ _ => rfl) k⟩
      · have : u i = fun x => G i x - V i x := funext fun x => by simp [hu_def, hi]
        rw [this]
        have hsub : euclideanBall (0 : EuclideanPoint 4) R ⊆ {x | x ≠ a i} := fun x hx hxa => by
          have hx' : euclideanNorm x < R := by simpa [euclideanBall] using hx
          have := hT i hi
          rw [hxa] at hx'
          linarith [euclideanNorm_nonneg (a i)]
        refine ⟨((hGs i).mono hsub).sub (hV i).1.contDiffOn, fun x hx => ?_⟩
        rw [quaternionDirac_iterate_sub_eqOn hball ((hGs i).mono hsub) (hV i).1.contDiffOn k hx]
        simp [hGD i (hsub hx), (hV i).2 x]
    -- the tail is left-`(k)`-monogenic, by Weierstrass's theorem
    have htail := quaternionDirac_iterate_eqOn_zero_of_tendstoLocallyUniformlyOn hball
      (Eventually.of_forall fun t => ⟨(ContDiffOn.sum fun i _ => (hus i).1).of_le
        (by exact_mod_cast le_top), fun x hx => by
          rw [quaternionDirac_iterate_finset_sum hball (fun i _ => (hus i).1) k hx]
          exact Finset.sum_eq_zero fun i _ => (hus i).2 hx⟩)
      (tendstoUniformlyOn_tsum hgeo hub).tendstoLocallyUniformlyOn
    have hVs : ContDiff ℝ ∞ fun x => ∑ i ∈ T, V i x := ContDiff.sum fun i _ => (hV i).1
    refine ⟨fun x => (∑' i, u i x) - ∑ i ∈ T, V i x, htail.1.sub hVs.contDiffOn, fun x hx => ?_,
      fun x hx => ?_⟩
    · rw [quaternionDirac_iterate_sub_eqOn hball htail.1 hVs.contDiffOn k hx]
      simp only [htail.2 hx, (isQuaternionEntire_sum T fun i _ => hV i).2 x, Pi.zero_apply, sub_zero]
    · have hs1 : HasSum (fun i => if i ∈ T then G i x - V i x else 0) (∑ i ∈ T, (G i x - V i x)) := by
        have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := T)
          (f := fun i => if i ∈ T then G i x - V i x else 0) fun i hi => by simp [hi]
        convert this using 1
        exact Finset.sum_congr rfl fun i hi => by simp [hi]
      have hs2 : HasSum (fun i => u i x) (∑' i, u i x) :=
        (Summable.of_norm_bounded hgeo fun i => hub i x hx).hasSum
      have hs : HasSum (fun i => G i x - V i x) (∑ i ∈ T, (G i x - V i x) + ∑' i, u i x) :=
        (hs1.add hs2).congr_fun fun i => by
        by_cases hi : i ∈ T <;> simp [hu_def, hi]
      rw [hf_def]
      simp only
      rw [hs.tsum_eq, Finset.sum_sub_distrib]
      abel
  -- `f` is left-`(k)`-monogenic off the points
  have hoff : ∀ x, x ∉ range a → ∃ W, IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ ∞ f W ∧
      EqOn (quaternionDirac^[k] f) 0 W := by
    intro x hx
    have hR : 0 < euclideanNorm x + 1 := by linarith [euclideanNorm_nonneg x]
    obtain ⟨H, hHs, hHD, hfH⟩ := hloc _ hR
    set T := (hfin (2 * (euclideanNorm x + 1))).toFinset
    set W := euclideanBall (0 : EuclideanPoint 4) (euclideanNorm x + 1) ∩ ⋂ i ∈ T, {y | y ≠ a i}
    have hW : IsOpen W := (isOpen_euclideanBall _ _).inter (isOpen_biInter_finset fun i _ => isOpen_ne)
    have hxW : x ∈ W := ⟨show euclideanNorm (x - 0) < _ by rw [sub_zero]; linarith,
      mem_iInter₂.2 fun i _ h => hx ⟨i, h.symm⟩⟩
    have hWs : ∀ i ∈ T, W ⊆ {y | y ≠ a i} := fun i hi y hy => mem_iInter₂.1 hy.2 i hi
    have hsum : ContDiffOn ℝ ∞ (fun y => ∑ i ∈ T, G i y) W :=
      ContDiffOn.sum fun i hi => (hGs i).mono (hWs i hi)
    have heq : EqOn f (fun y => ∑ i ∈ T, G i y + H y) W := fun y hy => hfH y hy.1
    refine ⟨W, hW, hxW, (hsum.add (hHs.mono inter_subset_left)).congr heq, fun y hy => ?_⟩
    rw [quaternionDirac_iterate_eqOn_of_eqOn hW heq k hy,
      quaternionDirac_iterate_add_eqOn hW hsum (hHs.mono inter_subset_left) k hy]
    beta_reduce
    rw [quaternionDirac_iterate_finset_sum hW (fun i hi => (hGs i).mono (hWs i hi)) k hy]
    have h0 : ∑ i ∈ T, (quaternionDirac^[k] (G i)) y = 0 :=
      Finset.sum_eq_zero fun i hi => hGD i (hWs i hi hy)
    simp only [h0, hHD hy.1, Pi.zero_apply, add_zero]
  -- the poles and principal parts
  have hpole : ∀ i, IsQuaternionPole k f (a i) (p i) ∧ ∃ r > 0, ∃ h : EuclideanPoint 4 → ℍ,
      ContDiffOn ℝ ∞ h (euclideanBall (a i) r) ∧
      EqOn (quaternionDirac^[k] h) 0 (euclideanBall (a i) r) ∧
      EqOn f (fun x => G i x + h x) (euclideanBall (a i) r) := by
    intro i
    have hR : 0 < euclideanNorm (a i) + 1 := by linarith [euclideanNorm_nonneg (a i)]
    obtain ⟨H, hHs, hHD, hfH⟩ := hloc _ hR
    set T := (hfin (2 * (euclideanNorm (a i) + 1))).toFinset with hT_def
    have hiT : i ∈ T := by
      rw [hT_def, Set.Finite.mem_toFinset]
      show euclideanNorm (a i) ≤ _
      linarith [euclideanNorm_nonneg (a i)]
    set W := euclideanBall (0 : EuclideanPoint 4) (euclideanNorm (a i) + 1) ∩
      ⋂ j ∈ T.erase i, {y | y ≠ a j}
    have hW : IsOpen W := (isOpen_euclideanBall _ _).inter (isOpen_biInter_finset fun j _ => isOpen_ne)
    have haW : a i ∈ W := ⟨show euclideanNorm (a i - 0) < _ by rw [sub_zero]; linarith,
      mem_iInter₂.2 fun j hj h => (Finset.ne_of_mem_erase hj) (ha h).symm⟩
    obtain ⟨r, hr, hrW⟩ := exists_euclideanBall_subset hW haW
    have hWs : ∀ j ∈ T.erase i, W ⊆ {y | y ≠ a j} := fun j hj y hy => mem_iInter₂.1 hy.2 j hj
    have hsum : ContDiffOn ℝ ∞ (fun y => ∑ j ∈ T.erase i, G j y) W :=
      ContDiffOn.sum fun j hj => (hGs j).mono (hWs j hj)
    have hhW : ContDiffOn ℝ ∞ (fun y => ∑ j ∈ T.erase i, G j y + H y) W :=
      hsum.add (hHs.mono inter_subset_left)
    have hhD : EqOn (quaternionDirac^[k] fun y => ∑ j ∈ T.erase i, G j y + H y) 0 W := fun y hy => by
      rw [quaternionDirac_iterate_add_eqOn hW hsum (hHs.mono inter_subset_left) k hy]
      beta_reduce
      rw [quaternionDirac_iterate_finset_sum hW (fun j hj => (hGs j).mono (hWs j hj)) k hy]
      have h0 : ∑ j ∈ T.erase i, (quaternionDirac^[k] (G j)) y = 0 :=
        Finset.sum_eq_zero fun j hj => hGD j (hWs j hj hy)
      simp only [h0, hHD hy.1, Pi.zero_apply, add_zero]
    have hfeq : EqOn f (fun x => G i x + (∑ j ∈ T.erase i, G j x + H x)) (euclideanBall (a i) r) :=
      fun y hy => by
        rw [hfH y (hrW hy).1, ← Finset.add_sum_erase T _ hiT, add_assoc]
    exact ⟨isQuaternionPole_of_eqOn (hp i) hr (hhW.mono hrW) (fun y hy => hhD (hrW hy)) hfeq (hG i),
      r, hr, _, hhW.mono hrW, fun y hy => hhD (hrW hy), hfeq⟩
  refine ⟨f, ⟨range a, subset_univ _, fun x _ => hacc x, ?_, fun x hx => ?_,
    fun _ ⟨i, hi⟩ => hi ▸ ⟨p i, (hpole i).1⟩⟩, hpole⟩
  · refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    obtain ⟨W, hW, hxW, hfW, -⟩ := hoff x hx.2
    exact ⟨W, hW, hxW, (hfW.of_le (by exact_mod_cast le_top)).mono inter_subset_right⟩
  · obtain ⟨W, -, hxW, -, hDW⟩ := hoff x hx.2
    exact hDW hxW

end CliffordAnalysis
