/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.QuaternionBergmanSeparable

/-!
# A complete orthonormal system of `A_k(Ω, ℍ)`

**[BraHM, §6]** (`exists_quaternionBergman_orthonormal_basis`): for `Ω` bounded and connected,
`A_k(Ω, ℍ)` has a denumerable complete orthonormal system `(ψᵢ)`: `⟨ψᵢ, ψⱼ⟩_k = δᵢⱼ` and
`f = ∑ᵢ ψᵢ ⟨ψᵢ, f⟩_k` in `‖·‖_k`.

## The argument

By Zorn's lemma there is a maximal family `S` orthonormal for the quaternion inner product
(`exists_maximal_isQOrthonormal`), and only `0` is orthogonal to it (`eq_zero_of_maximal`). The
real family `s eᵤ`, `s ∈ S`, `eᵤ = 1, i, j, k`, is orthonormal for `Re ⟨·, ·⟩_k`, and complete, since
`⟨s, f⟩_k = ∑ᵤ eᵤ Re ⟨s eᵤ, f⟩_k`: a real Hilbert basis (`realHilbertBasis`), whose expansion regroups
into `∑ₛ s ⟨s, f⟩_k` (`sum_inner_realFamily_smul`, `tendsto_norm_sub_sum`). `S` is countable, its
points `√2` apart in a separable space (`IsQOrthonormal.countable`), and infinite: the monogenic
polynomials `z₁(x − c)ᵐ`, `c ∈ Ω`, equal to `tᵐ` on the line `c + te₁`, are linearly independent
(`linearIndependent_linePower`), so `A_k(Ω, ℍ)` is not finite-dimensional.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

variable {k : ℕ} {Ω : Set (EuclideanPoint 4)}

/-- `⟨h, F⟩_k` depends only on `F` in `Ω`. -/
theorem quaternionBergmanInner_congr_right (hΩ : IsOpen Ω) (h : EuclideanPoint 4 → ℍ)
    {F G : EuclideanPoint 4 → ℍ} (hFG : EqOn F G Ω) :
    quaternionBergmanInner k Ω h F = quaternionBergmanInner k Ω h G := by
  unfold quaternionBergmanInner
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => Finset.sum_congr rfl fun j _ => ?_
  rw [(quaternionDirac_iterate_eventuallyEq j (eventually_of_mem (hΩ.mem_nhds hx)
    fun y hy => hFG hy)).eq_of_nhds]

/-- The basis `1, i, j, k` of `ℍ`. -/
def quaternionBasisUnit : Fin 4 → ℍ := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

theorem re_star_quaternionBasisUnit_mul (u v : Fin 4) :
    (star (quaternionBasisUnit u) * quaternionBasisUnit v).re = if u = v then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> simp [quaternionBasisUnit]

/-- `q = ∑ᵤ Re(ēᵤ q) eᵤ`. -/
theorem sum_re_star_quaternionBasisUnit_mul_smul (q : ℍ) :
    ∑ u : Fin 4, (star (quaternionBasisUnit u) * q).re • quaternionBasisUnit u = q := by
  ext <;> simp [Fin.sum_univ_four, quaternionBasisUnit]

theorem eq_zero_of_re_star_quaternionBasisUnit_mul {q : ℍ}
    (h : ∀ u, (star (quaternionBasisUnit u) * q).re = 0) : q = 0 := by
  rw [← sum_re_star_quaternionBasisUnit_mul_smul q]
  simp only [h, zero_smul, Finset.sum_const_zero]

/-- `D` commutes with translation. -/
theorem quaternionDirac_comp_sub_const (f : EuclideanPoint 4 → ℍ) (c x : EuclideanPoint 4) :
    quaternionDirac (fun y => f (y - c)) x = quaternionDirac f (x - c) := by
  have h : fderiv ℝ (fun y => f (y - c)) x = fderiv ℝ f (x - c) := by
    simp only [sub_eq_add_neg]
    exact fderiv_comp_add_right (-c)
  simp only [quaternionDirac, quaternionPartial, h]

/-- The monogenic polynomial `z₁(x − c)ᵐ`, `z₁ = x₁ − x₀ i`. -/
def quaternionLinePower (c : EuclideanPoint 4) (m : ℕ) (x : EuclideanPoint 4) : ℍ :=
  quaternionW (Pi.single 0 1) (x - c) ^ m

theorem quaternionLinePower_line (c : EuclideanPoint 4) (m : ℕ) (s : ℝ) :
    quaternionLinePower c m (c + s • standardBasisVector 1) = ((s ^ m : ℝ) : ℍ) := by
  rw [quaternionLinePower, add_sub_cancel_left, quaternionW_eq]
  simp [standardBasisVector, Fin.sum_univ_three, Pi.single_apply]

theorem contDiff_quaternionLinePower (c : EuclideanPoint 4) (m : ℕ) :
    ContDiff ℝ ∞ (quaternionLinePower c m) :=
  (contDiff_quaternionW_pow _ m).comp (contDiff_id.sub contDiff_const)

theorem quaternionDirac_quaternionLinePower (c : EuclideanPoint 4) (m : ℕ) :
    quaternionDirac (quaternionLinePower c m) = fun _ => 0 := by
  funext x
  exact (quaternionDirac_comp_sub_const (fun z => quaternionW (Pi.single 0 1) z ^ m) c x).trans
    (quaternionDirac_quaternionW_pow _ _ _)

/-- `z₁(x − c)ᵐ ∈ A_k(Ω, ℍ)` for `Ω` bounded, `k ≥ 1`. -/
theorem isQuaternionBergman_quaternionLinePower (hk : 0 < k)
    (hb : Bornology.IsBounded Ω) (c : EuclideanPoint 4) (m : ℕ) :
    IsQuaternionBergman k Ω (quaternionLinePower c m) := by
  have hD : ∀ j, 0 < j → quaternionDirac^[j] (quaternionLinePower c m) = fun _ => 0 := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply, quaternionDirac_quaternionLinePower, quaternionDirac_iterate_zero]
  refine ⟨(contDiff_quaternionLinePower c m).contDiffOn.of_le (by exact_mod_cast le_top),
    fun x _ => by rw [hD k hk]; rfl, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have hc : Continuous fun x => ‖quaternionLinePower c m x‖ ^ 2 :=
      ((contDiff_quaternionLinePower c m).continuous.norm).pow 2
    exact (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  · rw [hD j hj0]
    simp


namespace QuaternionBergmanSpace

variable {hΩ : IsOpen Ω} [Fact (0 < k)]

/-- The quaternion inner product `⟨f, g⟩_k` of two elements. -/
abbrev qInner (f g : QuaternionBergmanSpace k hΩ) : ℍ := quaternionBergmanInner k Ω f.val g.val

omit [Fact (0 < k)] in
theorem val_mulRight (f : QuaternionBergmanSpace k hΩ) (c : ℍ) :
    (mulRight f c).val = fun x => f.val x * c := val_mk _ _ _

omit [Fact (0 < k)] in
theorem qInner_mulRight_right (f g : QuaternionBergmanSpace k hΩ) (c : ℍ) :
    qInner f (mulRight g c) = qInner f g * c := by
  rw [qInner, val_mulRight, quaternionBergmanInner_mul_const hΩ f.val_mem g.val_mem]

omit [Fact (0 < k)] in
theorem qInner_mulRight_left (f g : QuaternionBergmanSpace k hΩ) (c : ℍ) :
    qInner (mulRight f c) g = star c * qInner f g := by
  rw [qInner, quaternionBergmanInner_comm, ← qInner, qInner_mulRight_right, star_mul, qInner,
    ← quaternionBergmanInner_comm]

theorem qInner_self (f : QuaternionBergmanSpace k hΩ) : qInner f f = ((‖f‖ ^ 2 : ℝ) : ℍ) := by
  rw [qInner, quaternionBergmanInner_self f.val_mem, norm_eq]

omit [Fact (0 < k)] in
theorem qInner_comm (f g : QuaternionBergmanSpace k hΩ) : qInner f g = star (qInner g f) :=
  quaternionBergmanInner_comm _ _

theorem inner_eq_re_qInner (f g : QuaternionBergmanSpace k hΩ) : ⟪f, g⟫_ℝ = (qInner f g).re :=
  inner_eq f g

/-- A family orthonormal for the quaternion inner product. -/
def IsQOrthonormal (S : Set (QuaternionBergmanSpace k hΩ)) : Prop :=
  ∀ s ∈ S, qInner s s = 1 ∧ ∀ s' ∈ S, s ≠ s' → qInner s s' = 0

omit [Fact (0 < k)] in
/-- **A maximal `ℍ`-orthonormal family exists** (Zorn). -/
theorem exists_maximal_isQOrthonormal :
    ∃ S : Set (QuaternionBergmanSpace k hΩ), Maximal IsQOrthonormal S := by
  obtain ⟨m, hm⟩ := zorn_subset {S : Set (QuaternionBergmanSpace k hΩ) | IsQOrthonormal S}
    fun c hc hch => by
      refine ⟨⋃₀ c, fun s hs => ?_, fun s hs => subset_sUnion_of_mem hs⟩
      obtain ⟨A, hA, hsA⟩ := hs
      refine ⟨(hc hA s hsA).1, fun s' hs' hne => ?_⟩
      obtain ⟨B, hB, hsB⟩ := hs'
      rcases hch.total hA hB with h | h
      · exact (hc hB s (h hsA)).2 s' hsB hne
      · exact (hc hA s hsA).2 s' (h hsB) hne
  exact ⟨m, hm⟩

/-- **A maximal `ℍ`-orthonormal family is complete**: only `0` is orthogonal to it. -/
theorem eq_zero_of_maximal {S : Set (QuaternionBergmanSpace k hΩ)} (hS : Maximal IsQOrthonormal S)
    {f : QuaternionBergmanSpace k hΩ} (hf : ∀ s ∈ S, qInner s f = 0) : f = 0 := by
  by_contra hne
  have hn : 0 < ‖f‖ := norm_pos_iff.2 hne
  set c : ℍ := ((‖f‖⁻¹ : ℝ) : ℍ)
  set f' := mulRight f c
  have hc : star c = c := Quaternion.star_coe _
  have hsf' : ∀ s ∈ S, qInner s f' = 0 := fun s hs => by
    rw [qInner_mulRight_right, hf s hs, zero_mul]
  have hf'f' : qInner f' f' = 1 := by
    rw [qInner_mulRight_left, qInner_mulRight_right, qInner_self, hc]
    have h1 : (‖f‖⁻¹ * (‖f‖ ^ 2 * ‖f‖⁻¹) : ℝ) = 1 := by field_simp
    rw [show c * (((‖f‖ ^ 2 : ℝ) : ℍ) * c) = ((‖f‖⁻¹ * (‖f‖ ^ 2 * ‖f‖⁻¹) : ℝ) : ℍ) by
      simp only [c, Quaternion.coe_mul], h1, Quaternion.coe_one]
  have hf'S : f' ∉ S := fun h => by
    have := hsf' f' h
    rw [hf'f'] at this
    exact one_ne_zero this
  have hins : IsQOrthonormal (insert f' S) := by
    intro s hs
    rcases hs with rfl | hs
    · refine ⟨hf'f', fun s' hs' hne => ?_⟩
      rcases hs' with rfl | hs'
      · exact absurd rfl hne
      · rw [qInner_comm, hsf' s' hs', star_zero]
    · refine ⟨(hS.prop s hs).1, fun s' hs' hne => ?_⟩
      rcases hs' with rfl | hs'
      · exact hsf' s hs
      · exact (hS.prop s hs).2 s' hs' hne
  exact hf'S (hS.eq_of_subset hins (subset_insert _ _) ▸ mem_insert f' S)

/-- The real family `(s eᵤ)` of an `ℍ`-orthonormal family `S`. -/
def realFamily (S : Set (QuaternionBergmanSpace k hΩ)) : S × Fin 4 → QuaternionBergmanSpace k hΩ :=
  fun p => mulRight p.1.1 (quaternionBasisUnit p.2)

theorem inner_realFamily (S : Set (QuaternionBergmanSpace k hΩ)) (p : S × Fin 4)
    (f : QuaternionBergmanSpace k hΩ) :
    ⟪realFamily S p, f⟫_ℝ = (star (quaternionBasisUnit p.2) * qInner p.1.1 f).re := by
  rw [inner_eq_re_qInner, realFamily, qInner_mulRight_left]

theorem orthonormal_realFamily {S : Set (QuaternionBergmanSpace k hΩ)} (hS : IsQOrthonormal S) :
    Orthonormal ℝ (realFamily S) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨s, u⟩ ⟨s', v⟩
  rw [inner_realFamily, realFamily, qInner_mulRight_right]
  by_cases hss : s = s'
  · subst hss
    rw [(hS s.1 s.2).1, one_mul, re_star_quaternionBasisUnit_mul]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  · have hne : s.1 ≠ s'.1 := fun h => hss (Subtype.ext h)
    rw [(hS s.1 s.2).2 s'.1 s'.2 hne, zero_mul, mul_zero, Quaternion.re_zero]
    simp [hss]

/-- **The real family of a maximal `ℍ`-orthonormal family is a Hilbert basis.** -/
def realHilbertBasis {S : Set (QuaternionBergmanSpace k hΩ)} (hS : Maximal IsQOrthonormal S) :
    HilbertBasis (S × Fin 4) ℝ (QuaternionBergmanSpace k hΩ) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_realFamily hS.prop) (by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine eq_zero_of_maximal hS fun s hs => eq_zero_of_re_star_quaternionBasisUnit_mul fun u => ?_
    rw [← inner_realFamily S (⟨s, hs⟩, u)]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self ((⟨s, hs⟩, u) : S × Fin 4))) hf)

theorem coe_realHilbertBasis {S : Set (QuaternionBergmanSpace k hΩ)}
    (hS : Maximal IsQOrthonormal S) : ⇑(realHilbertBasis hS) = realFamily S :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- **An `ℍ`-orthonormal family is countable**: its points are `√2` apart. -/
theorem IsQOrthonormal.countable {S : Set (QuaternionBergmanSpace k hΩ)} (hS : IsQOrthonormal S) :
    S.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun s => Metric.ball s (1 / 2))
    (fun s hs s' hs' hne => ?_) (fun _ _ => Metric.isOpen_ball)
    (fun _ _ => Metric.nonempty_ball.2 (by norm_num))
  refine Metric.ball_disjoint_ball ?_
  have hn : ∀ t ∈ S, ‖t‖ = 1 := fun t ht => by
    have h := (hS t ht).1
    rw [qInner_self] at h
    have h' : ‖t‖ ^ 2 = 1 := by
      have := congrArg (fun q : ℍ => q.re) h
      simp only [Quaternion.re_coe, Quaternion.re_one] at this
      exact this
    nlinarith [norm_nonneg t]
  have hi : ⟪s, s'⟫_ℝ = 0 := by rw [inner_eq_re_qInner, (hS s hs).2 s' hs' hne, Quaternion.re_zero]
  have hd : ‖s - s'‖ ^ 2 = 2 := by
    rw [@norm_sub_sq_real, hi, hn s hs, hn s' hs']; ring
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (s - s')]

omit [Fact (0 < k)] in
theorem val_zero_eq : (0 : QuaternionBergmanSpace k hΩ).val = fun _ => 0 := by
  have h := val_sub (0 : QuaternionBergmanSpace k hΩ) 0
  rw [sub_self] at h
  funext x
  have := congrFun h x
  simpa using this

omit [Fact (0 < k)] in
theorem val_sum {ι : Type*} (t : Finset ι) (f : ι → QuaternionBergmanSpace k hΩ)
    (x : EuclideanPoint 4) : (∑ i ∈ t, f i).val x = ∑ i ∈ t, (f i).val x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [val_zero_eq]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, val_add]
    show (f a).val x + (∑ i ∈ t, f i).val x = _
    rw [Finset.sum_insert ha, ih]

/-- The polynomial `z₁(x − c)ᵐ` as an element of `A_k(Ω, ℍ)`. -/
def linePower (hk : 0 < k) (hb : Bornology.IsBounded Ω) (c : EuclideanPoint 4) (m : ℕ) :
    QuaternionBergmanSpace k hΩ :=
  mk (Ω.indicator (quaternionLinePower c m))
    ((isQuaternionBergman_quaternionLinePower hk hb c m).indicator hΩ)
    fun _ hx => indicator_of_notMem hx _

omit [Fact (0 < k)] in
/-- **The `z₁(x − c)ᵐ` are linearly independent** for `c ∈ Ω`: on the line `c + t e₁` they are
`tᵐ`. -/
theorem linearIndependent_linePower (hk : 0 < k) (hb : Bornology.IsBounded Ω) {c : EuclideanPoint 4}
    (hc : c ∈ Ω) (N : ℕ) :
    LinearIndependent ℝ (fun m : Fin N => linePower (hΩ := hΩ) hk hb c m) := by
  classical
  rw [linearIndependent_iff']
  intro t a hsum i hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ c hc
  set p : Polynomial ℝ := ∑ j ∈ t, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)
  have hroot : ∀ s ∈ Set.Ioo (-ε) ε, p.IsRoot s := by
    intro s hs
    have hx : c + s • standardBasisVector 1 ∈ Ω := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, standardBasisVector,
        Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_lt]
      exact hs)
    have h := congrArg (fun f : QuaternionBergmanSpace k hΩ => f.val (c + s • standardBasisVector 1))
      hsum
    simp only [val_sum, val_smul, val_zero_eq, linePower, val_mk, indicator_of_mem hx,
      quaternionLinePower_line] at h
    have h' := congrArg (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) h
    rw [map_sum, map_zero] at h'
    simp only [Polynomial.IsRoot, p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Quaternion.coe_mul, QuaternionAlgebra.reₗ_apply, Quaternion.re_coe, mul_comm]
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.Ioo_infinite (by linarith)).mono fun s hs => hroot s hs)
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff (i : ℕ)) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]
    at hcoeff
  rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right_iff.2 (fun h => absurd (Fin.ext h.symm) hji))
    (fun h => absurd hi h), ite_eq_left_iff.2 (fun h => absurd rfl h)] at hcoeff
  exact hcoeff

/-- A maximal `ℍ`-orthonormal family is infinite, `Ω` nonempty and bounded. -/
theorem infinite_of_maximal (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    {S : Set (QuaternionBergmanSpace k hΩ)} (hS : Maximal IsQOrthonormal S) : S.Infinite := by
  intro hfin
  have : Fintype S := hfin.fintype
  have hk : 0 < k := Fact.out
  set b := (realHilbertBasis hS).toOrthonormalBasis
  have : FiniteDimensional ℝ (QuaternionBergmanSpace k hΩ) :=
    Module.Basis.finiteDimensional_of_finite b.toBasis
  obtain ⟨c, hc⟩ := hne
  have h := (linearIndependent_linePower (hΩ := hΩ) hk hb hc
    (Module.finrank ℝ (QuaternionBergmanSpace k hΩ) + 1)).fintype_card_le_finrank
  simp at h

/-- The partial sums of the real expansion over `s eᵤ`, `u < 4`, are `s ⟨s, f⟩`. -/
theorem sum_inner_realFamily_smul (S : Set (QuaternionBergmanSpace k hΩ)) (s : S)
    (f : QuaternionBergmanSpace k hΩ) :
    ∑ u : Fin 4, ⟪realFamily S (s, u), f⟫_ℝ • realFamily S (s, u) = mulRight s.1 (qInner s.1 f) := by
  apply val_injective
  funext x
  rw [val_sum, val_mulRight]
  rw [← sum_re_star_quaternionBasisUnit_mul_smul (qInner s.1 f)]
  show _ = s.1.val x * _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [val_smul, inner_realFamily, realFamily, val_mulRight]
  dsimp only
  rw [mul_assoc, Quaternion.mul_coe_eq_smul, mul_smul_comm]

/-- **The expansion converges**: `f = ∑ᵢ ψᵢ ⟨ψᵢ, f⟩_k` for a maximal `ℍ`-orthonormal family
enumerated by `e`. -/
theorem tendsto_norm_sub_sum {S : Set (QuaternionBergmanSpace k hΩ)} (hS : Maximal IsQOrthonormal S)
    (e : ℕ ≃ S) (F : QuaternionBergmanSpace k hΩ) :
    Tendsto (fun N => ‖F - ∑ i ∈ Finset.range N, mulRight (e i).1 (qInner (e i).1 F)‖) atTop
      (𝓝 0) := by
  obtain ⟨b, hb⟩ : ∃ b : HilbertBasis (S × Fin 4) ℝ (QuaternionBergmanSpace k hΩ),
      ⇑b = realFamily S := ⟨realHilbertBasis hS, coe_realHilbertBasis hS⟩
  let σ : ℕ × Fin 4 ≃ S × Fin 4 := e.prodCongr (Equiv.refl _)
  have hsum' : HasSum (fun q => b.repr F (σ q) • b (σ q)) F :=
    (σ.hasSum_iff (f := fun p => b.repr F p • b p)).2 (b.hasSum_repr F)
  have ht : Tendsto (fun N : ℕ => Finset.range N ×ˢ (Finset.univ : Finset (Fin 4))) atTop atTop :=
    Filter.tendsto_atTop_finset_of_monotone
      (fun a b hab => Finset.product_subset_product (Finset.range_mono hab) le_rfl)
      fun q => ⟨q.1 + 1, by simp⟩
  have hpart : ∀ N, ∑ q ∈ Finset.range N ×ˢ Finset.univ, b.repr F (σ q) • b (σ q) =
      ∑ i ∈ Finset.range N, mulRight (e i).1 (qInner (e i).1 F) := fun N => by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ u, b.repr F (σ (i, u)) • b (σ (i, u)) =
        ⟪realFamily S (e i, u), F⟫_ℝ • realFamily S (e i, u) := fun u => by
      rw [HilbertBasis.repr_apply_apply, hb]
      rfl
    simp only [h1]
    exact sum_inner_realFamily_smul S (e i) F
  have hlim : Tendsto (fun N => ∑ i ∈ Finset.range N, mulRight (e i).1 (qInner (e i).1 F)) atTop
      (𝓝 F) := by
    have h := hsum'.comp ht
    simpa only [Function.comp_def, hpart] using h
  have h := tendsto_iff_norm_sub_tendsto_zero.1 hlim
  exact h.congr fun N => norm_sub_rev _ _

end QuaternionBergmanSpace

/-- **[BraHM, §6]**: for `Ω` bounded and connected, `A_k(Ω, ℍ)` has a denumerable complete
orthonormal system `(ψ_i)`, `⟨ψ_i, ψ_j⟩_k = δ_{ij}` and `f = ∑_i ψ_i ⟨ψ_i, f⟩_k` in `‖·‖_k`. -/
theorem exists_quaternionBergman_orthonormal_basis {k : ℕ} (hk : 0 < k)
    {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) :
    ∃ ψ : ℕ → EuclideanPoint 4 → ℍ, (∀ i, IsQuaternionBergman k Ω (ψ i)) ∧
      (∀ i j, quaternionBergmanInner k Ω (ψ i) (ψ j) = if i = j then 1 else 0) ∧
      ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f →
        Tendsto (fun N => quaternionBergmanNorm k Ω (fun x => f x -
          ∑ i ∈ Finset.range N, ψ i x * quaternionBergmanInner k Ω (ψ i) f)) atTop (𝓝 0) := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨S, hS⟩ := QuaternionBergmanSpace.exists_maximal_isQOrthonormal (k := k) (hΩ := hΩ)
  have hcount := hS.prop.countable
  have hinf := QuaternionBergmanSpace.infinite_of_maximal hb hc.nonempty hS
  have := hcount.to_subtype
  have := hinf.to_subtype
  have := Encodable.ofCountable S
  have := Denumerable.ofEncodableOfInfinite S
  set e : ℕ ≃ S := (Denumerable.eqv S).symm
  refine ⟨fun i => (e i).1.val, fun i => (e i).1.val_mem, fun i j => ?_, fun f hf => ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [ite_eq_left_iff.2 fun h => absurd rfl h]; exact (hS.prop _ (e i).2).1
    · rw [ite_eq_right_iff.2 fun h => absurd h hij]
      exact (hS.prop _ (e i).2).2 _ (e j).2 fun h => hij (e.injective (Subtype.ext h))
  set F : QuaternionBergmanSpace k hΩ :=
    QuaternionBergmanSpace.mk (Ω.indicator f) (hf.indicator hΩ) fun x hx => indicator_of_notMem hx f
  have hFΩ : EqOn F.val f Ω := fun x hx => by
    simp only [F, QuaternionBergmanSpace.val_mk, indicator_of_mem hx]
  refine (QuaternionBergmanSpace.tendsto_norm_sub_sum hS e F).congr fun N => ?_
  rw [QuaternionBergmanSpace.norm_eq, QuaternionBergmanSpace.val_sub]
  refine quaternionBergmanNorm_congr hΩ fun x hx => ?_
  simp only [QuaternionBergmanSpace.val_sum, QuaternionBergmanSpace.val_mulRight, hFΩ hx]
  rw [Finset.sum_congr rfl fun i _ => by
    rw [QuaternionBergmanSpace.qInner, quaternionBergmanInner_congr_right hΩ _ hFΩ]]

end CliffordAnalysis
