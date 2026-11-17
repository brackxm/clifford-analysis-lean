/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Differentiability of functions with values in a space with a system of seminorms

[Bra78s, §§1–3]: functions `f` on an open set `Ω` of a normed real space `V` with values in a real
vector space `E` carrying a family of seminorms `p` (`p : SeminormFamily ℝ E ι`, the topology of
`E` the one it generates, `WithSeminorms p`).

* `opSeminormFun q T = sup_{‖x‖ = 1} q (T x)` is the seminorm `q_p` of `L(V, E)` ([Bra78s, §1]);
  `opSeminorm` bundles it, `IsSeminormSystem` is a filtering and separating family, and
  `isSeminormSystem_opSeminorm` proves that the `q_p` form one when the `p` do.
* `HasSeminormDerivAt p Ω f D c` is [Bra78s, Definition 2.1]: for each `p` and `ε > 0` there is
  `δ > 0` with `p (f x - f c - D (x - c)) ≤ ε ‖x - c‖` for `x ∈ Ω`, `‖x - c‖ < δ`; the derivative is
  unique (`HasSeminormDerivAt.unique`), lies in the closed span of `f(Ω)`
  (`HasSeminormDerivAt.range_subset_closure_span`), commutes with continuous functionals
  (`HasSeminormDerivAt.hasFDerivWithinAt_clm_comp`), and gives continuity
  (`HasSeminormDerivAt.continuousWithinAt`); its difference quotients converge to it
  (`HasSeminormDerivAt.tendsto_slope`), and for a normed `E` and the one seminorm `‖·‖` it is
  mathlib's derivative (`hasSeminormDerivAt_normSeminorm_iff`).
* `seminorm_sub_sub_le_of_segment` is the mean value inequality for one seminorm, through a
  Hahn–Banach functional dominated by it (`exists_linear_eq_seminorm`) and the real mean value
  theorem (`exists_eq_fderiv_apply_segment`, [Bra78s, Lemma 2.4]).
* `IsUniformlyDifferentiableOn`, `IsUniformDifferentiabilityPoint` ([Bra78s, Definitions 2.2,
  2.3]); `opSeminormContinuousWithinAt_iff_isUniformDifferentiabilityPoint` is [Bra78s,
  Theorem 2.1], the derivative continuous at `x₀` for the seminorms `q_p` exactly when `x₀` is a
  point of uniform differentiability; its two corollaries
  `IsUniformlyDifferentiableOn.opSeminormContinuousWithinAt` and
  `isUniformlyDifferentiableOn_of_opSeminormContinuousWithinAt`.
* `uniformDifferentiabilitySet p Ω f Df i α`, the set `G_{p,α}(f)` of [Bra78s, Definition 3.3], is
  open and dense in `Ω` when `V` is a Baire space (`isOpen_uniformDifferentiabilitySet`,
  `subset_closure_uniformDifferentiabilitySet`, [Bra78s, Lemma 3.3]), and for a countable family
  the points where the derivative is discontinuous form a meagre set
  (`isMeagre_setOf_not_opSeminormContinuousWithinAt`, [Bra78s, Theorem 3.1]).

The paper's own statements: `Literature/Brackx1978SeminormedDifferentiability.lean`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

/-! ### Systems of seminorms -/

/-- [Bra78s, §1]: a *system of seminorms* is a family of seminorms that is filtering (any two are
dominated by a third) and separating. -/
def IsSeminormSystem {F : Type*} [AddCommGroup F] [Module ℝ F] (p : SeminormFamily ℝ F ι) :
    Prop :=
  (∀ i j, ∃ k, p i ≤ p k ∧ p j ≤ p k) ∧ ∀ x, (∀ i, p i x = 0) → x = 0

/-- [Bra78s, §1]: a separating family of seminorms makes `E` a separated locally convex space. -/
theorem t2Space_and_locallyConvexSpace_of_separating [TopologicalSpace E]
    {p : SeminormFamily ℝ E ι} (hp : WithSeminorms p) (hsep : ∀ x, (∀ i, p i x = 0) → x = 0) :
    T2Space E ∧ LocallyConvexSpace ℝ E := by
  have := hp.isTopologicalAddGroup
  have : T1Space E := hp.T1_of_separating fun x hx => by
    by_contra h
    exact hx (hsep x fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  exact ⟨inferInstance, hp.toLocallyConvexSpace⟩

section OpSeminorm

variable [TopologicalSpace E]

/-- [Bra78s, §1]: `q_p(T) = sup_{‖x‖ = 1} p[T(x)]` for `T ∈ L(V, E)`. -/
def opSeminormFun (q : Seminorm ℝ E) (T : V →L[ℝ] E) : ℝ :=
  sSup ((fun x => q (T x)) '' sphere (0 : V) 1)

theorem opSeminormFun_nonneg (q : Seminorm ℝ E) (T : V →L[ℝ] E) : 0 ≤ opSeminormFun q T :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact apply_nonneg q _)

theorem opSeminormFun_le {q : Seminorm ℝ E} {T : V →L[ℝ] E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : V, ‖x‖ = 1 → q (T x) ≤ C) : opSeminormFun q T ≤ C :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x (by simpa using hx)) hC

@[simp]
theorem opSeminormFun_zero (q : Seminorm ℝ E) : opSeminormFun q (0 : V →L[ℝ] E) = 0 :=
  le_antisymm (opSeminormFun_le le_rfl fun x _ => by simp) (opSeminormFun_nonneg q 0)

/-- [Bra78s, §1]: a continuous linear operator is bounded for each continuous seminorm. -/
theorem exists_seminorm_apply_le {q : Seminorm ℝ E} (hq : Continuous q) (T : V →L[ℝ] E) :
    ∃ C, 0 < C ∧ ∀ x, q (T x) ≤ C * ‖x‖ :=
  (q.comp T.toLinearMap).bound_of_continuous_normedSpace (hq.comp T.continuous)

theorem seminorm_apply_le_opSeminormFun_mul {q : Seminorm ℝ E} (hq : Continuous q)
    (T : V →L[ℝ] E) (x : V) : q (T x) ≤ opSeminormFun q T * ‖x‖ := by
  obtain ⟨C, -, hC⟩ := exists_seminorm_apply_le hq T
  have hbdd : BddAbove ((fun x => q (T x)) '' sphere (0 : V) 1) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := hC y
    rwa [mem_sphere_zero_iff_norm.1 hy, mul_one] at this
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu : ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
      simp [norm_smul, hn.ne']
    have h1 : q (T (‖x‖⁻¹ • x)) ≤ opSeminormFun q T := le_csSup hbdd ⟨_, hu, rfl⟩
    have hx' : T x = ‖x‖ • T (‖x‖⁻¹ • x) := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [hx', map_smul_eq_mul, Real.norm_of_nonneg hn.le, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hn.le

theorem opSeminormFun_le_iff {q : Seminorm ℝ E} (hq : Continuous q) {T : V →L[ℝ] E} {C : ℝ}
    (hC : 0 ≤ C) : opSeminormFun q T ≤ C ↔ ∀ x, q (T x) ≤ C * ‖x‖ :=
  ⟨fun h x => (seminorm_apply_le_opSeminormFun_mul hq T x).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg x)),
    fun h => opSeminormFun_le hC fun x hx => by simpa [hx] using h x⟩

theorem opSeminormFun_mono {q₁ q₂ : Seminorm ℝ E} (hq₂ : Continuous q₂) (h : q₁ ≤ q₂)
    (T : V →L[ℝ] E) : opSeminormFun q₁ T ≤ opSeminormFun q₂ T :=
  opSeminormFun_le (opSeminormFun_nonneg _ _) fun x hx =>
    (h (T x)).trans <| by simpa [hx] using seminorm_apply_le_opSeminormFun_mul hq₂ T x

/-- [Bra78s, §1]: `q_p` as a seminorm on `L(V, E)`, for a continuous seminorm `q`. -/
def opSeminorm [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] (q : Seminorm ℝ E)
    (hq : Continuous q) : Seminorm ℝ (V →L[ℝ] E) :=
  Seminorm.of (opSeminormFun q)
    (fun S T => opSeminormFun_le (add_nonneg (opSeminormFun_nonneg q S)
        (opSeminormFun_nonneg q T)) fun x hx => by
      have h1 := seminorm_apply_le_opSeminormFun_mul hq S x
      have h2 := seminorm_apply_le_opSeminormFun_mul hq T x
      rw [hx, mul_one] at h1 h2
      calc q ((S + T) x) = q (S x + T x) := rfl
        _ ≤ q (S x) + q (T x) := map_add_le_add q _ _
        _ ≤ _ := add_le_add h1 h2)
    (fun a T => by
      have key : ∀ (b : ℝ) (S : V →L[ℝ] E), opSeminormFun q (b • S) ≤ ‖b‖ * opSeminormFun q S :=
        fun b S => opSeminormFun_le (mul_nonneg (norm_nonneg b) (opSeminormFun_nonneg q S))
          fun x hx => by
            have h1 := seminorm_apply_le_opSeminormFun_mul hq S x
            rw [hx, mul_one] at h1
            calc q ((b • S) x) = ‖b‖ * q (S x) := by
                  rw [smul_apply, map_smul_eq_mul]
              _ ≤ _ := mul_le_mul_of_nonneg_left h1 (norm_nonneg b)
      refine le_antisymm (key a T) ?_
      rcases eq_or_ne a 0 with rfl | ha
      · rw [norm_zero, zero_mul]
        exact opSeminormFun_nonneg q _
      · have h2 := key a⁻¹ (a • T)
        rw [smul_smul, inv_mul_cancel₀ ha, one_smul, norm_inv] at h2
        have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
        calc ‖a‖ * opSeminormFun q T ≤ ‖a‖ * (‖a‖⁻¹ * opSeminormFun q (a • T)) :=
              mul_le_mul_of_nonneg_left h2 hpos.le
          _ = opSeminormFun q (a • T) := by field_simp)

@[simp]
theorem opSeminorm_apply [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] (q : Seminorm ℝ E)
    (hq : Continuous q) (T : V →L[ℝ] E) :
    opSeminorm q hq T = opSeminormFun q T :=
  rfl

/-- [Bra78s, §1]: for a system of seminorms `P` on `E`, `Q = {q_p : p ∈ P}` is a system of
seminorms on `L(V, E)`. -/
theorem isSeminormSystem_opSeminorm [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]
    {p : SeminormFamily ℝ E ι} (hp : WithSeminorms p)
    (hP : IsSeminormSystem p) :
    IsSeminormSystem (fun i => opSeminorm (V := V) (p i) (hp.continuous_seminorm i)) := by
  refine ⟨fun i j => ?_, fun T hT => ?_⟩
  · obtain ⟨k, hik, hjk⟩ := hP.1 i j
    exact ⟨k, fun T => opSeminormFun_mono (hp.continuous_seminorm k) hik T,
      fun T => opSeminormFun_mono (hp.continuous_seminorm k) hjk T⟩
  · ext x
    refine hP.2 _ fun i => le_antisymm ?_ (apply_nonneg _ _)
    have h := seminorm_apply_le_opSeminormFun_mul (hp.continuous_seminorm i) T x
    have h0 : opSeminormFun (p i) T = 0 := hT i
    rw [h0, zero_mul] at h
    exact h

end OpSeminorm

/-! ### Differentiability -/

section Deriv

variable [TopologicalSpace E]

/-- [Bra78s, Definition 2.1 (i)]: `D ∈ L(V, E)` is the derivative of `f` at `c` relative to `Ω`:
for every seminorm `p i` and `ε > 0` there is `δ > 0` such that
`p (f x - f c - D (x - c)) ≤ ε ‖x - c‖` whenever `‖x - c‖ < δ` and `x ∈ Ω`. -/
def HasSeminormDerivAt (p : SeminormFamily ℝ E ι) (Ω : Set V) (f : V → E) (D : V →L[ℝ] E)
    (c : V) : Prop :=
  ∀ i, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - c‖ < δ → p i (f x - f c - D (x - c)) ≤ ε * ‖x - c‖

/-- [Bra78s, Definition 2.1 (i)]: `f` is differentiable at `c`. -/
def SeminormDifferentiableAt (p : SeminormFamily ℝ E ι) (Ω : Set V) (f : V → E) (c : V) : Prop :=
  ∃ D : V →L[ℝ] E, HasSeminormDerivAt p Ω f D c

/-- [Bra78s, Definition 2.1 (ii)]: `f` is differentiable in `Ω`. -/
def SeminormDifferentiableOn (p : SeminormFamily ℝ E ι) (Ω : Set V) (f : V → E) : Prop :=
  ∀ c ∈ Ω, SeminormDifferentiableAt p Ω f c

/-- [Bra78s, Definition 2.1 (iii)]: `Df : Ω → L(V, E)` is the derivative of `f` in `Ω`. -/
def HasSeminormDerivOn (p : SeminormFamily ℝ E ι) (Ω : Set V) (f : V → E)
    (Df : V → V →L[ℝ] E) : Prop :=
  ∀ c ∈ Ω, HasSeminormDerivAt p Ω f (Df c) c

variable {p : SeminormFamily ℝ E ι} {Ω : Set V} {f : V → E} {D : V →L[ℝ] E} {c : V}

theorem hasSeminormDerivAt_iff_eventually :
    HasSeminormDerivAt p Ω f D c ↔
      ∀ i, ∀ ε > 0, ∀ᶠ x in 𝓝[Ω] c, p i (f x - f c - D (x - c)) ≤ ε * ‖x - c‖ := by
  refine forall_congr' fun i => forall₂_congr fun ε _ => ?_
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine exists_congr fun δ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · intro x hx
    exact h x hx.2 (by simpa [dist_eq_norm] using hx.1)
  · intro x hxΩ hx
    exact h ⟨by simpa [dist_eq_norm] using hx, hxΩ⟩

theorem HasSeminormDerivAt.eventually (h : HasSeminormDerivAt p Ω f D c) (i : ι) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in 𝓝[Ω] c, p i (f x - f c - D (x - c)) ≤ ε * ‖x - c‖ :=
  hasSeminormDerivAt_iff_eventually.1 h i ε hε

theorem HasSeminormDerivAt.mono {Ω' : Set V} (h : HasSeminormDerivAt p Ω f D c) (hs : Ω' ⊆ Ω) :
    HasSeminormDerivAt p Ω' f D c := fun i ε hε => by
  obtain ⟨δ, hδ, h⟩ := h i ε hε
  exact ⟨δ, hδ, fun x hx => h x (hs hx)⟩

/-- The estimate of [Bra78s, Definition 2.1] for a finite supremum of the seminorms. -/
theorem HasSeminormDerivAt.eventually_finset_sup (h : HasSeminormDerivAt p Ω f D c)
    (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[Ω] c, s.sup p (f x - f c - D (x - c)) ≤ ε * ‖x - c‖ := by
  filter_upwards [(Filter.eventually_all_finset s).2 fun i _ => h.eventually i hε] with x hx
  exact Seminorm.finset_sup_apply_le (by positivity) hx

omit [TopologicalSpace E] in
/-- The ray `t ↦ c + t • v`, `t > 0`, enters an open set `Ω ∋ c`. -/
theorem tendsto_add_smul_nhdsGT (hΩ : IsOpen Ω) (hc : c ∈ Ω) (v : V) :
    Tendsto (fun t : ℝ => c + t • v) (𝓝[>] 0) (𝓝[Ω] c) := by
  have hcont : Continuous fun t : ℝ => c + t • v := by fun_prop
  have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [zero_smul, add_zero] at h0
  exact tendsto_nhdsWithin_iff.2 ⟨h0, h0 (hΩ.mem_nhds hc)⟩

/-- [Bra78s, Definition 2.1 (iii)]: for a separating family and open `Ω`, the derivative is
unique, so that `D_{f,c}` is well defined. -/
theorem HasSeminormDerivAt.unique (hsep : ∀ x, (∀ i, p i x = 0) → x = 0) (hΩ : IsOpen Ω)
    (hc : c ∈ Ω) {D' : V →L[ℝ] E} (h : HasSeminormDerivAt p Ω f D c)
    (h' : HasSeminormDerivAt p Ω f D' c) : D = D' := by
  ext v
  rw [← sub_eq_zero]
  refine hsep _ fun i => le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (apply_nonneg _ _)
  rw [zero_add]
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using hε.le
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hline := tendsto_add_smul_nhdsGT hΩ hc v
  have hε2 : 0 < ε / ‖v‖ / 2 := by positivity
  obtain ⟨t, h1, h2, ht0⟩ := ((hline.eventually (h.eventually i hε2)).and
    ((hline.eventually (h'.eventually i hε2)).and self_mem_nhdsWithin)).exists
  have ht0 : 0 < t := ht0
  simp only [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ht0.le] at h1 h2
  have key : t • (D v - D' v) =
      (f (c + t • v) - f c - t • D' v) - (f (c + t • v) - f c - t • D v) := by
    rw [smul_sub]; abel
  have h3 : t * p i (D v - D' v) ≤ t * ε := by
    rw [← Real.norm_of_nonneg ht0.le, ← map_smul_eq_mul, key, Real.norm_of_nonneg ht0.le]
    calc _ ≤ p i (f (c + t • v) - f c - t • D' v) + p i (f (c + t • v) - f c - t • D v) :=
          map_sub_le_add _ _ _
      _ ≤ ε / ‖v‖ / 2 * (t * ‖v‖) + ε / ‖v‖ / 2 * (t * ‖v‖) := add_le_add h2 h1
      _ = t * ε := by field_simp; ring
  exact le_of_mul_le_mul_left h3 ht0

/-- [Bra78s, Lemma 2.3]: a function differentiable at `c` is continuous at `c`. -/
theorem HasSeminormDerivAt.continuousWithinAt (hp : WithSeminorms p)
    (h : HasSeminormDerivAt p Ω f D c) : ContinuousWithinAt f Ω c := by
  rw [ContinuousWithinAt, hp.tendsto_nhds]
  intro i ε hε
  obtain ⟨C, hC, hCb⟩ := exists_seminorm_apply_le (hp.continuous_seminorm i) D
  have hball : ∀ᶠ x in 𝓝[Ω] c, ‖x - c‖ < ε / (1 + C) := by
    have : ball c (ε / (1 + C)) ∈ 𝓝 c := ball_mem_nhds c (by positivity)
    filter_upwards [nhdsWithin_le_nhds this] with x hx
    rwa [mem_ball, dist_eq_norm] at hx
  filter_upwards [h.eventually i one_pos, hball] with x hx hxb
  calc p i (f x - f c) = p i ((f x - f c - D (x - c)) + D (x - c)) := by rw [sub_add_cancel]
    _ ≤ p i (f x - f c - D (x - c)) + p i (D (x - c)) := map_add_le_add _ _ _
    _ ≤ 1 * ‖x - c‖ + C * ‖x - c‖ := add_le_add hx (hCb _)
    _ = (1 + C) * ‖x - c‖ := by ring
    _ < ε := by
      rw [lt_div_iff₀ (by positivity)] at hxb
      linarith

/-- A difference quotient of `f` along `u` approximates `D u` ([Bra78s, proofs of Lemma 2.1
and Lemma 3.3]). -/
theorem HasSeminormDerivAt.exists_seminorm_slope_sub_le (h : HasSeminormDerivAt p Ω f D c)
    (i : ι) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (u : V) (t : ℝ), 0 < t → t * ‖u‖ < δ → c + t • u ∈ Ω →
      p i (t⁻¹ • (f (c + t • u) - f c) - D u) ≤ η * ‖u‖ := by
  obtain ⟨δ, hδ, hrem⟩ := h i η hη
  refine ⟨δ, hδ, fun u t ht htu hΩ => ?_⟩
  have h1 := hrem _ hΩ (by rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le])
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, map_smul] at h1
  have heq : t⁻¹ • (f (c + t • u) - f c) - D u = t⁻¹ • (f (c + t • u) - f c - t • D u) := by
    rw [smul_sub (t⁻¹) _ (t • D u), smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rw [heq, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  calc t⁻¹ * p i (f (c + t • u) - f c - t • D u) ≤ t⁻¹ * (η * (t * ‖u‖)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht.le)
    _ = η * ‖u‖ := by field_simp

/-- [Bra78s, proof of Lemma 2.1]: `D_{f,c}(u) = lim_{h → 0} (f(c + hu) - f(c))/h`, `h > 0`. -/
theorem HasSeminormDerivAt.tendsto_slope (hp : WithSeminorms p) (hΩ : IsOpen Ω) (hc : c ∈ Ω)
    (h : HasSeminormDerivAt p Ω f D c) (u : V) :
    Tendsto (fun t : ℝ => t⁻¹ • (f (c + t • u) - f c)) (𝓝[>] 0) (𝓝 (D u)) := by
  rw [hp.tendsto_nhds]
  intro i ε hε
  obtain ⟨δ, hδ, hsl⟩ := h.exists_seminorm_slope_sub_le i
    (η := ε / (2 * (‖u‖ + 1))) (by positivity)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖u‖ < δ := by
    have h0 : Tendsto (fun t : ℝ => t * ‖u‖) (𝓝[>] 0) (𝓝 0) := by
      have hc' : Continuous fun t : ℝ => t * ‖u‖ := by fun_prop
      simpa using (hc'.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact h0 (Iio_mem_nhds hδ)
  filter_upwards [(tendsto_add_smul_nhdsGT hΩ hc u).eventually self_mem_nhdsWithin, hsmall,
    self_mem_nhdsWithin] with t h1 h2 h3
  calc _ ≤ ε / (2 * (‖u‖ + 1)) * ‖u‖ := hsl u t h3 h2 h1
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg u]

/-- [Bra78s, Lemma 2.1]: `D_{f,c}` takes its values in the closure of the linear hull of
`f(Ω)`: `D_{f,c}(u) = lim_{h → 0} (f(c + hu) - f(c))/h`. -/
theorem HasSeminormDerivAt.range_subset_closure_span (hp : WithSeminorms p) (hΩ : IsOpen Ω)
    (hc : c ∈ Ω) (h : HasSeminormDerivAt p Ω f D c) :
    range D ⊆ closure (Submodule.span ℝ (f '' Ω) : Set E) := by
  rintro _ ⟨y, rfl⟩
  refine mem_closure_of_tendsto (h.tendsto_slope hp hΩ hc y) ?_
  filter_upwards [(tendsto_add_smul_nhdsGT hΩ hc y).eventually self_mem_nhdsWithin] with t ht
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
  · exact Submodule.subset_span ⟨_, ht, rfl⟩
  · exact Submodule.subset_span ⟨_, hc, rfl⟩

/-- [Bra78s, Lemma 2.2]: for a continuous linear functional `T ∈ E*`, `g = T ∘ f` is
differentiable with `D_{g,c} = T ∘ D_{f,c}`. -/
theorem HasSeminormDerivAt.hasFDerivWithinAt_clm_comp (hp : WithSeminorms p)
    (h : HasSeminormDerivAt p Ω f D c) (T : E →L[ℝ] ℝ) :
    HasFDerivWithinAt (fun x => T (f x)) (T.comp D) Ω c := by
  obtain ⟨s, C, hC0, hC⟩ := Seminorm.bound_of_continuous hp
    ((normSeminorm ℝ ℝ).comp T.toLinearMap) (continuous_norm.comp T.continuous)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hCpos : (0 : ℝ) < C := by positivity
  filter_upwards [h.eventually_finset_sup s (div_pos hε hCpos)] with x hx
  have h1 := hC (f x - f c - D (x - c))
  simp only [Seminorm.comp_apply, coe_normSeminorm, smul_apply, NNReal.smul_def,
    smul_eq_mul, map_sub, ContinuousLinearMap.coe_coe] at h1
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  calc ‖T (f x) - T (f c) - T (D (x - c))‖ ≤ C * (s.sup p) (f x - f c - D (x - c)) := by
        simpa using h1
    _ ≤ C * (ε / C * ‖x - c‖) := mul_le_mul_of_nonneg_left hx hCpos.le
    _ = ε * ‖x - c‖ := by field_simp

/-- [Bra78s, Lemma 2.3] for open `Ω`: `f` is continuous at `c`. -/
theorem HasSeminormDerivAt.continuousAt (hp : WithSeminorms p) (hΩ : IsOpen Ω) (hc : c ∈ Ω)
    (h : HasSeminormDerivAt p Ω f D c) : ContinuousAt f c :=
  (h.continuousWithinAt hp).continuousAt (hΩ.mem_nhds hc)

/-- [Bra78s, Lemma 2.2] for open `Ω`: `g = T ∘ f` is differentiable in `Ω` with
`D_{g,c} = T ∘ D_{f,c}`. -/
theorem HasSeminormDerivOn.hasFDerivAt_clm_comp {Df : V → V →L[ℝ] E} (hp : WithSeminorms p)
    (hΩ : IsOpen Ω) (hf : HasSeminormDerivOn p Ω f Df) (T : E →L[ℝ] ℝ) :
    ∀ c ∈ Ω, HasFDerivAt (fun x => T (f x)) (T.comp (Df c)) c := fun c hc =>
  ((hf c hc).hasFDerivWithinAt_clm_comp hp T).hasFDerivAt (hΩ.mem_nhds hc)

/-- For a normed space `F`, the derivative of [Bra78s, Definition 2.1] for the single seminorm
`‖·‖` is mathlib's derivative within `Ω`. -/
theorem hasSeminormDerivAt_normSeminorm_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set V} {f : V → F} {D : V →L[ℝ] F} {c : V} :
    HasSeminormDerivAt (fun _ : Unit => normSeminorm ℝ F) Ω f D c ↔ HasFDerivWithinAt f D Ω c := by
  rw [hasSeminormDerivAt_iff_eventually, hasFDerivWithinAt_iff_isLittleO,
    Asymptotics.isLittleO_iff]
  simp only [coe_normSeminorm]
  exact ⟨fun h ε hε => h 0 ε hε, fun h _ ε hε => h hε⟩

/-! ### The mean value inequality for one seminorm -/

/-- Hahn–Banach for one seminorm: a linear functional `T` with `T e = q e` and `|T| ≤ q`. -/
theorem exists_linear_eq_seminorm {F : Type*} [AddCommGroup F] [Module ℝ F] (q : Seminorm ℝ F)
    (e : F) : ∃ T : F →ₗ[ℝ] ℝ, T e = q e ∧ ∀ w, |T w| ≤ q w := by
  by_cases he : q e = 0
  · exact ⟨0, by simp [he], fun w => by simp⟩
  have he0 : e ≠ 0 := fun h => he (by simp [h])
  let g : Module.Dual ℝ (ℝ ∙ e) := q e • (LinearEquiv.coord ℝ F e he0).toLinearMap
  have hcoord : ∀ (a : ℝ) (hx : a • e ∈ ℝ ∙ e),
      LinearEquiv.coord ℝ F e he0 ⟨a • e, hx⟩ = a := fun a hx => by
    apply smul_left_injective ℝ he0
    simp [LinearEquiv.coord_apply_smul (R := ℝ) (M := F) e he0 ⟨a • e, hx⟩]
  obtain ⟨T, hT, hTq⟩ := g.exists_extension_of_le_seminorm_real (ℝ ∙ e) (p := q) (fun x => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 x.2
    have hx : x = ⟨a • e, ha ▸ x.2⟩ := Subtype.ext ha.symm
    rw [hx]
    simp only [g, LinearMap.smul_apply, LinearEquiv.coe_coe, hcoord, smul_eq_mul,
      map_smul_eq_mul, Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self a) (apply_nonneg q e))
  refine ⟨T, ?_, hTq⟩
  have h1 := hT ⟨e, Submodule.mem_span_singleton_self e⟩
  simpa [g, LinearEquiv.coord_self] using h1

/-- Along a line, a linear functional dominated by one seminorm turns the derivative of
[Bra78s, Definition 2.1] into a real derivative. -/
theorem HasSeminormDerivAt.hasDerivWithinAt_comp_line {i : ι} (T : E →ₗ[ℝ] ℝ)
    (hT : ∀ w, |T w| ≤ p i w) {x v : V} {s : Set ℝ} {t : ℝ}
    (h : HasSeminormDerivAt p Ω f D (x + t • v)) (hs : ∀ t' ∈ s, x + t' • v ∈ Ω) :
    HasDerivWithinAt (fun t' => T (f (x + t' • v))) (T (D v)) s t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont : Continuous fun t' : ℝ => x + t' • v := by fun_prop
  have hline : Tendsto (fun t' : ℝ => x + t' • v) (𝓝[s] t) (𝓝[Ω] (x + t • v)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono hs⟩
  have hε' : 0 < ε / (‖v‖ + 1) := by positivity
  filter_upwards [hline.eventually (h.eventually i hε')] with t' ht'
  have hd : x + t' • v - (x + t • v) = (t' - t) • v := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]
  rw [hd, map_smul, norm_smul] at ht'
  have heq : T (f (x + t' • v)) - T (f (x + t • v)) - (t' - t) • T (D v) =
      T (f (x + t' • v) - f (x + t • v) - (t' - t) • D v) := by
    simp only [map_sub, map_smul, smul_eq_mul]
  rw [heq, Real.norm_eq_abs]
  calc |T (f (x + t' • v) - f (x + t • v) - (t' - t) • D v)|
      ≤ p i (f (x + t' • v) - f (x + t • v) - (t' - t) • D v) := hT _
    _ ≤ ε / (‖v‖ + 1) * (‖t' - t‖ * ‖v‖) := ht'
    _ ≤ ε * ‖t' - t‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (t' - t), norm_nonneg v, mul_nonneg hε.le (norm_nonneg (t' - t))]

/-- [Bra78s, Lemma 2.4]: the mean value theorem for a real function on `V`: if `g` is
differentiable in `Ω` and the segment `[x, y]` lies in `Ω`, then
`g(y) - g(x) = D_{g, x + θ(y - x)}(y - x)` for some `0 < θ < 1`. -/
theorem exists_eq_fderiv_apply_segment {g : V → ℝ} {Dg : V → V →L[ℝ] ℝ}
    (hg : ∀ z ∈ Ω, HasFDerivAt g (Dg z) z) {x y : V} (hxy : segment ℝ x y ⊆ Ω) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, g y - g x = Dg (x + θ • (y - x)) (y - x) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ht =>
    hxy (by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => g (x + t • (y - x)))
      (Dg (x + t • (y - x)) (y - x)) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact (hg _ (hmem t ht)).comp_hasDerivAt t hl
  obtain ⟨θ, hθ, h⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => g (x + t • (y - x)))
    (fun t => Dg (x + t • (y - x)) (y - x)) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  refine ⟨θ, hθ, ?_⟩
  rw [h]
  simp

/-- The mean value inequality for one seminorm `p i` ([Bra78s, proof of Theorem 2.1]): if `f` has
the derivatives `Df z` on the segment `[x, y] ⊆ Ω` and `p i (Df z v - L v) ≤ C ‖v‖` there, then
`p i (f y - f x - L (y - x)) ≤ C ‖y - x‖`.  Through a functional dominated by `p i`
(`exists_linear_eq_seminorm`) and the real mean value theorem. -/
theorem seminorm_sub_sub_le_of_segment {Df : V → V →L[ℝ] E} {x y : V} (i : ι)
    (hD : ∀ z ∈ segment ℝ x y, HasSeminormDerivAt p Ω f (Df z) z) (hxy : segment ℝ x y ⊆ Ω)
    (L : V →L[ℝ] E) {C : ℝ} (hC : ∀ z ∈ segment ℝ x y, ∀ v, p i (Df z v - L v) ≤ C * ‖v‖) :
    p i (f y - f x - L (y - x)) ≤ C * ‖y - x‖ := by
  obtain ⟨T, hTe, hT⟩ := exists_linear_eq_seminorm (p i) (f y - f x - L (y - x))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ segment ℝ x y := fun t ht => by
    rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => T (f (x + t • (y - x))))
      (T (Df (x + t • (y - x)) (y - x))) (Icc 0 1) t := fun t ht =>
    (hD _ (hmem t ht)).hasDerivWithinAt_comp_line T hT fun t' ht' => hxy (hmem t' ht')
  obtain ⟨θ, hθ, h⟩ := exists_hasDerivAt_eq_slope (fun t => T (f (x + t • (y - x))))
    (fun t => T (Df (x + t • (y - x)) (y - x))) zero_lt_one
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have h1 : T (f y) - T (f x) = T (Df (x + θ • (y - x)) (y - x)) := by
    rw [h]
    simp
  rw [← hTe, map_sub, map_sub, h1, ← map_sub]
  exact (le_abs_self _).trans ((hT _).trans (hC _ (hmem θ (Ioo_subset_Icc_self hθ)) _))

/-! ### Uniform differentiability -/

/-- [Bra78s, Definition 2.2]: `f`, with derivative `Df` in `Ω`, is uniformly differentiable in
`K`: for every seminorm `p i` and `ε > 0` there is `δ > 0` with
`p (f y - f x - Df x (y - x)) ≤ ε ‖y - x‖` for `x ∈ K`, `y ∈ Ω`, `‖y - x‖ < δ`. -/
def IsUniformlyDifferentiableOn (p : SeminormFamily ℝ E ι) (Ω : Set V) (f : V → E)
    (Df : V → V →L[ℝ] E) (K : Set V) : Prop :=
  ∀ i, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ Ω, ‖y - x‖ < δ →
    p i (f y - f x - Df x (y - x)) ≤ ε * ‖y - x‖

/-- [Bra78s, Definition 2.3]: `x₀` is a point of uniform differentiability of `f`: for every
seminorm `p i` and `ε > 0` there are a neighbourhood `U ⊆ Ω` of `x₀` and `δ > 0` with
`p (f y - f x - Df x (y - x)) ≤ ε ‖y - x‖` for `x ∈ U`, `y ∈ Ω`, `‖y - x‖ < δ`. -/
def IsUniformDifferentiabilityPoint (p : SeminormFamily ℝ E ι) (Ω : Set V) (f : V → E)
    (Df : V → V →L[ℝ] E) (x₀ : V) : Prop :=
  ∀ i, ∀ ε > 0, ∃ U ∈ 𝓝 x₀, U ⊆ Ω ∧ ∃ δ > 0, ∀ x ∈ U, ∀ y ∈ Ω, ‖y - x‖ < δ →
    p i (f y - f x - Df x (y - x)) ≤ ε * ‖y - x‖

/-- [Bra78s, Theorem 2.1]: `Df : Ω → L(V, E)` is continuous at `x₀` (within `Ω`) for the
seminorms `q_p` of `L(V, E)`. -/
def OpSeminormContinuousWithinAt [IsTopologicalAddGroup E] (p : SeminormFamily ℝ E ι)
    (Df : V → V →L[ℝ] E) (Ω : Set V) (x₀ : V) : Prop :=
  ∀ i, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ → opSeminormFun (p i) (Df x - Df x₀) < ε

/-- Two points `a`, `b` at which the remainder estimate holds with the same `ε`, `δ` have
derivatives within `4ε` for `q_p`, once `‖b - a‖ ≤ δ/3` and `B̄(b, δ/3) ⊆ Ω`.  This replaces the
compact neighbourhood of [Bra78s, proof of Theorem 2.1, sufficiency], which an
infinite-dimensional `V` does not have. -/
theorem seminorm_apply_sub_le_of_remainders {Da Db : V →L[ℝ] E} {a b : V} {i : ι} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ)
    (ha : ∀ y ∈ Ω, ‖y - a‖ < δ → p i (f y - f a - Da (y - a)) ≤ ε * ‖y - a‖)
    (hb : ∀ y ∈ Ω, ‖y - b‖ < δ → p i (f y - f b - Db (y - b)) ≤ ε * ‖y - b‖)
    (hbΩ : b ∈ Ω) (hball : closedBall b (δ / 3) ⊆ Ω) (hab : ‖b - a‖ ≤ δ / 3) (v : V) :
    p i (Db v - Da v) ≤ 4 * ε * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hs0 : 0 < δ / 3 := by positivity
  have hun : ‖(δ / 3 / ‖v‖) • v‖ = δ / 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']
  set u := (δ / 3 / ‖v‖) • v with hu
  have hy : b + u ∈ Ω := hball (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hun])
  have hsplit : b + u - a = (b - a) + u := by abel
  have h2s : ‖b + u - a‖ ≤ 2 * (δ / 3) := by
    rw [hsplit]
    calc ‖(b - a) + u‖ ≤ ‖b - a‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 2 * (δ / 3) := by rw [hun]; linarith
  have ea := ha (b + u) hy (by linarith)
  have eb := hb (b + u) hy (by rw [add_sub_cancel_left, hun]; linarith)
  have ew := ha b hbΩ (by linarith)
  rw [add_sub_cancel_left, hun] at eb
  have key : Db u - Da u = (f (b + u) - f a - Da (b + u - a)) - (f (b + u) - f b - Db u) -
      (f b - f a - Da (b - a)) := by
    have : Da (b + u - a) = Da (b - a) + Da u := by
      rw [← map_add, hsplit]
    rw [this]
    abel
  have hpu : p i (Db u - Da u) ≤ 4 * ε * (δ / 3) := by
    rw [key]
    calc _ ≤ p i (f (b + u) - f a - Da (b + u - a)) + p i (f (b + u) - f b - Db u) +
          p i (f b - f a - Da (b - a)) :=
          (map_sub_le_add _ _ _).trans (add_le_add_left (map_sub_le_add _ _ _) _)
      _ ≤ ε * ‖b + u - a‖ + ε * (δ / 3) + ε * ‖b - a‖ := add_le_add (add_le_add ea eb) ew
      _ ≤ ε * (2 * (δ / 3)) + ε * (δ / 3) + ε * (δ / 3) := by gcongr
      _ = 4 * ε * (δ / 3) := by ring
  have hu' : Db u - Da u = (δ / 3 / ‖v‖) • (Db v - Da v) := by
    rw [hu, map_smul, map_smul, smul_sub]
  rw [hu', map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at hpu
  have h2 : p i (Db v - Da v) = ‖v‖ / (δ / 3) * (δ / 3 / ‖v‖ * p i (Db v - Da v)) := by
    field_simp
  rw [h2]
  calc ‖v‖ / (δ / 3) * (δ / 3 / ‖v‖ * p i (Db v - Da v)) ≤ ‖v‖ / (δ / 3) * (4 * ε * (δ / 3)) :=
        mul_le_mul_of_nonneg_left hpu (by positivity)
    _ = 4 * ε * ‖v‖ := by field_simp

variable {Df : V → V →L[ℝ] E} {x₀ : V} {K : Set V}

/-- If the remainder estimate holds with the same `ε`, `δ` at the points of `S` and
`B(x₀, r) ⊆ Ω`, then `q_p(Df x - Df x₀) ≤ 4ε` for `x₀, x ∈ S`, `x ∈ Ω`, `‖x - x₀‖ < min δ r / 3`
(`seminorm_apply_sub_le_of_remainders`). -/
theorem opSeminormFun_sub_le_of_remainders [IsTopologicalAddGroup E] {S : Set V} {i : ι}
    {ε δ r : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hr : 0 < r) (hrΩ : ball x₀ r ⊆ Ω)
    (hrem : ∀ x ∈ S, ∀ y ∈ Ω, ‖y - x‖ < δ → p i (f y - f x - Df x (y - x)) ≤ ε * ‖y - x‖)
    (hx₀ : x₀ ∈ S) {x : V} (hx : x ∈ S) (hxΩ : x ∈ Ω) (hxx₀ : ‖x - x₀‖ < min δ r / 3) :
    opSeminormFun (p i) (Df x - Df x₀) ≤ 4 * ε := by
  have hδ' : 0 < min δ r := lt_min hδ hr
  have hball : closedBall x (min δ r / 3) ⊆ Ω := fun z hz => hrΩ (by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    calc ‖z - x₀‖ = ‖(z - x) + (x - x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_add_le _ _
      _ < r := by linarith [min_le_right δ r])
  have key := seminorm_apply_sub_le_of_remainders (a := x₀) (b := x) (Da := Df x₀) (Db := Df x)
    hε hδ' (fun y hy hy' => hrem x₀ hx₀ y hy (hy'.trans_le (min_le_left _ _)))
    (fun y hy hy' => hrem x hx y hy (hy'.trans_le (min_le_left _ _))) hxΩ hball hxx₀.le
  exact opSeminormFun_le (by positivity) fun v hv => by simpa [hv] using key v

/-- [Bra78s, Theorem 2.1, sufficiency]: at a point of uniform differentiability the derivative
is continuous for the seminorms `q_p`. -/
theorem IsUniformDifferentiabilityPoint.opSeminormContinuousWithinAt [IsTopologicalAddGroup E]
    (h : IsUniformDifferentiabilityPoint p Ω f Df x₀) :
    OpSeminormContinuousWithinAt p Df Ω x₀ := by
  intro i ε hε
  obtain ⟨U, hU, hUΩ, δ, hδ, hrem⟩ := h i (ε / 8) (by positivity)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hδ' : 0 < min δ r := lt_min hδ hr
  refine ⟨min δ r / 3, by positivity, fun x hxΩ hx => ?_⟩
  have hxU : x ∈ U := hrU (by rw [mem_ball, dist_eq_norm]; linarith [min_le_right δ r])
  calc _ ≤ 4 * (ε / 8) := opSeminormFun_sub_le_of_remainders (by positivity) hδ hr
        (hrU.trans hUΩ) hrem (mem_of_mem_nhds hU) hxU hxΩ hx
    _ < ε := by linarith

/-- [Bra78s, Theorem 2.1, necessity]: where the derivative is continuous for the seminorms `q_p`,
`x₀` is a point of uniform differentiability. -/
theorem OpSeminormContinuousWithinAt.isUniformDifferentiabilityPoint [IsTopologicalAddGroup E]
    (hp : WithSeminorms p) (hΩ : IsOpen Ω) (hf : HasSeminormDerivOn p Ω f Df) (hx₀ : x₀ ∈ Ω)
    (h : OpSeminormContinuousWithinAt p Df Ω x₀) :
    IsUniformDifferentiabilityPoint p Ω f Df x₀ := by
  intro i ε hε
  obtain ⟨δ₀, hδ₀, hcont⟩ := h i (ε / 2) (by positivity)
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  have hδ₁ : 0 < min δ₀ r := lt_min hδ₀ hr
  have hB : ball x₀ (min δ₀ r) ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hrΩ
  have hq : ∀ z ∈ ball x₀ (min δ₀ r), ∀ v, p i (Df z v - Df x₀ v) ≤ ε / 2 * ‖v‖ := by
    intro z hz v
    have hz' := hz
    rw [mem_ball, dist_eq_norm] at hz'
    have h1 := hcont z (hB hz) (hz'.trans_le (min_le_left _ _))
    have h2 := seminorm_apply_le_opSeminormFun_mul (hp.continuous_seminorm i) (Df z - Df x₀) v
    rw [show (Df z - Df x₀) v = Df z v - Df x₀ v from rfl] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _))
  refine ⟨ball x₀ (min δ₀ r / 2), ball_mem_nhds _ (by positivity),
    (ball_subset_ball (by linarith)).trans hB, min δ₀ r / 2, by positivity,
    fun x hx y hyΩ hy => ?_⟩
  have hxB : x ∈ ball x₀ (min δ₀ r) := ball_subset_ball (by linarith) hx
  have hyB : y ∈ ball x₀ (min δ₀ r) := by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
      _ < min δ₀ r := by linarith
  have hseg : segment ℝ x y ⊆ ball x₀ (min δ₀ r) := (convex_ball x₀ _).segment_subset hxB hyB
  refine seminorm_sub_sub_le_of_segment i (fun z hz => hf z (hB (hseg hz))) (hseg.trans hB)
    (Df x) fun z hz v => ?_
  calc p i (Df z v - Df x v) = p i ((Df z v - Df x₀ v) - (Df x v - Df x₀ v)) := by
        congr 1; abel
    _ ≤ p i (Df z v - Df x₀ v) + p i (Df x v - Df x₀ v) := map_sub_le_add _ _ _
    _ ≤ ε / 2 * ‖v‖ + ε / 2 * ‖v‖ := add_le_add (hq z (hseg hz) v) (hq x hxB v)
    _ = ε * ‖v‖ := by ring

/-- [Bra78s, Theorem 2.1]: for `f` differentiable in `Ω` and `x₀ ∈ Ω`, the derivative `Df` is
continuous at `x₀` iff `x₀` is a point of uniform differentiability of `f`. -/
theorem opSeminormContinuousWithinAt_iff_isUniformDifferentiabilityPoint
    [IsTopologicalAddGroup E] (hp : WithSeminorms p) (hΩ : IsOpen Ω)
    (hf : HasSeminormDerivOn p Ω f Df) (hx₀ : x₀ ∈ Ω) :
    OpSeminormContinuousWithinAt p Df Ω x₀ ↔ IsUniformDifferentiabilityPoint p Ω f Df x₀ :=
  ⟨fun h => h.isUniformDifferentiabilityPoint hp hΩ hf hx₀,
    fun h => h.opSeminormContinuousWithinAt⟩

/-- [Bra78s, Theorem 2.1, Corollary 1]: if `f` is uniformly differentiable in `K`, the restriction
of `Df` to `K` is continuous.  No compactness is needed. -/
theorem IsUniformlyDifferentiableOn.opSeminormContinuousWithinAt [IsTopologicalAddGroup E]
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (h : IsUniformlyDifferentiableOn p Ω f Df K) (hx₀ : x₀ ∈ K) :
    OpSeminormContinuousWithinAt p Df K x₀ := by
  intro i ε hε
  obtain ⟨δ, hδ, hrem⟩ := h i (ε / 8) (by positivity)
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ (hKΩ hx₀)
  have hδ' : 0 < min δ r := lt_min hδ hr
  refine ⟨min δ r / 3, by positivity, fun x hxK hx => ?_⟩
  calc _ ≤ 4 * (ε / 8) := opSeminormFun_sub_le_of_remainders (by positivity) hδ hr hrΩ hrem hx₀
        hxK (hKΩ hxK) hx
    _ < ε := by linarith

/-- [Bra78s, Theorem 2.1, Corollary 2]: if `Df` is continuous at every point of the compact set
`K`, then `f` is uniformly differentiable in `K`. -/
theorem isUniformlyDifferentiableOn_of_opSeminormContinuousWithinAt [IsTopologicalAddGroup E]
    (hp : WithSeminorms p) (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hf : HasSeminormDerivOn p Ω f Df) (h : ∀ x ∈ K, OpSeminormContinuousWithinAt p Df Ω x) :
    IsUniformlyDifferentiableOn p Ω f Df K := by
  intro i ε hε
  have hu : ∀ x ∈ K, IsUniformDifferentiabilityPoint p Ω f Df x := fun x hx =>
    (h x hx).isUniformDifferentiabilityPoint hp hΩ hf (hKΩ hx)
  choose U hU _ δ hδ hrem using fun x (hx : x ∈ K) => hu x hx i ε hε
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hU
  obtain ⟨δ', hδt, hδ'⟩ : ∃ δ', (∀ z ∈ t, δ' ≤ δ z z.2) ∧ 0 < δ' :=
    (((Filter.eventually_all_finset t).2 fun z _ =>
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (hδ z z.2)) fun r hr => hr.2.le).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨δ', hδ', fun x hx y hy hxy => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
  exact hrem z z.2 x hxz y hy (hxy.trans_le (hδt z hz))

/-! ### Nonuniform differentiability -/

/-- [Bra78s, Definition 3.1]: `x₀ ∈ Ω` is a point of nonuniform differentiability of `f`. -/
def IsNonuniformDifferentiabilityPoint (p : SeminormFamily ℝ E ι) (Ω : Set V) (f : V → E)
    (Df : V → V →L[ℝ] E) (x₀ : V) : Prop :=
  x₀ ∈ Ω ∧ ¬ IsUniformDifferentiabilityPoint p Ω f Df x₀

/-- [Bra78s, Definition 3.2]: `x₀` is a point of `(p, α)`-uniform differentiability of `f`: there
are a neighbourhood `U ⊆ Ω` of `x₀` and `δ > 0` with `p (f y - f x - Df x (y - x)) ≤ α ‖y - x‖`
for `x ∈ U`, `y ∈ Ω`, `‖y - x‖ < δ`. -/
def IsUniformDifferentiabilityPointOf (p : SeminormFamily ℝ E ι) (Ω : Set V) (f : V → E)
    (Df : V → V →L[ℝ] E) (i : ι) (α : ℝ) (x₀ : V) : Prop :=
  ∃ U ∈ 𝓝 x₀, U ⊆ Ω ∧ ∃ δ > 0, ∀ x ∈ U, ∀ y ∈ Ω, ‖y - x‖ < δ →
    p i (f y - f x - Df x (y - x)) ≤ α * ‖y - x‖

/-- [Bra78s, Definition 3.3]: `G_{p,α}(f)`, the points of `Ω` of `(p, α)`-uniform
differentiability of `f`. -/
def uniformDifferentiabilitySet (p : SeminormFamily ℝ E ι) (Ω : Set V) (f : V → E)
    (Df : V → V →L[ℝ] E) (i : ι) (α : ℝ) : Set V :=
  {x | x ∈ Ω ∧ IsUniformDifferentiabilityPointOf p Ω f Df i α x}

/-- [Bra78s, Lemma 3.1]: `x₀ ∈ Ω` is a point of uniform differentiability of `f` iff
`x₀ ∈ ⋂_{p ∈ P} ⋂_{n ∈ ℕ} G_{p,1/n}(f)`. -/
theorem isUniformDifferentiabilityPoint_iff_mem_iInter (hx₀ : x₀ ∈ Ω) :
    IsUniformDifferentiabilityPoint p Ω f Df x₀ ↔
      x₀ ∈ ⋂ i, ⋂ (n : ℕ) (_ : 0 < n), uniformDifferentiabilitySet p Ω f Df i (1 / n) := by
  simp only [mem_iInter]
  refine ⟨fun h i n hn => ⟨hx₀, h i _ (by positivity)⟩, fun h i ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨-, U, hU, hUΩ, δ, hδ, hrem⟩ := h i (n + 1) n.succ_pos
  refine ⟨U, hU, hUΩ, δ, hδ, fun x hx y hy hxy => (hrem x hx y hy hxy).trans ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

/-- [Bra78s, Lemma 3.2]: `Df` is discontinuous at `x₀ ∈ Ω` iff `x₀` is a point of nonuniform
differentiability of `f`. -/
theorem not_opSeminormContinuousWithinAt_iff [IsTopologicalAddGroup E] (hp : WithSeminorms p)
    (hΩ : IsOpen Ω) (hf : HasSeminormDerivOn p Ω f Df) (hx₀ : x₀ ∈ Ω) :
    ¬ OpSeminormContinuousWithinAt p Df Ω x₀ ↔
      IsNonuniformDifferentiabilityPoint p Ω f Df x₀ := by
  rw [opSeminormContinuousWithinAt_iff_isUniformDifferentiabilityPoint hp hΩ hf hx₀]
  exact ⟨fun h => ⟨hx₀, h⟩, fun h => h.2⟩

/-- [Bra78s, Lemma 3.3, openness]: `G_{p,α}(f)` is open. -/
theorem isOpen_uniformDifferentiabilitySet (i : ι) (α : ℝ) :
    IsOpen (uniformDifferentiabilitySet p Ω f Df i α) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨-, U, hU, hUΩ, δ, hδ, hrem⟩
  refine Filter.mem_of_superset (interior_mem_nhds.2 hU) fun z hz => ?_
  exact ⟨hUΩ (interior_subset hz), U, mem_interior_iff_mem_nhds.1 hz, hUΩ, δ, hδ, hrem⟩

/-- [Bra78s, Lemma 3.3, density]: when `V` is a Baire space, `G_{p,α}(f)` is dense in `Ω`.  The
paper's nested closed balls need `V` complete; the proof here applies the Baire theorem to the
closed sets `A_k` where the difference quotients of steps in `]0, r/(k+1)]` stay within `α` of
one another. -/
theorem subset_closure_uniformDifferentiabilitySet [BaireSpace V] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (hp : WithSeminorms p) (hΩ : IsOpen Ω)
    (hf : HasSeminormDerivOn p Ω f Df) (i : ι) {α : ℝ} (hα : 0 < α) :
    Ω ⊆ closure (uniformDifferentiabilitySet p Ω f Df i α) := by
  intro x₀ hx₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  have hm : 0 < min ε R := lt_min hε hR
  obtain ⟨r, hr, hrε, hrR⟩ : ∃ r > 0, r < ε ∧ 2 * r < R :=
    ⟨min ε R / 3, by positivity, by linarith [min_le_left ε R],
      by linarith [min_le_right ε R]⟩
  have hfc : ContinuousOn f Ω := fun x hx => (hf x hx).continuousWithinAt hp
  have hin : ∀ x ∈ closedBall x₀ r, ∀ w : V, ‖w‖ ≤ r → x + w ∈ Ω := by
    intro x hx w hw
    apply hRΩ
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    calc ‖x + w - x₀‖ = ‖(x - x₀) + w‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖w‖ := norm_add_le _ _
      _ < R := by linarith
  have hsub : closedBall x₀ r ⊆ Ω := fun x hx => by
    simpa using hin x hx 0 (by simpa using hr.le)
  have hinu : ∀ x ∈ closedBall x₀ r, ∀ (u : V) (t : ℝ), ‖u‖ = 1 → 0 ≤ t → t ≤ r →
      x + t • u ∈ Ω := fun x hx u t hu ht0 htr =>
    hin x hx _ (by rwa [norm_smul, hu, mul_one, Real.norm_of_nonneg ht0])
  -- the step lengths `r/(k+1)`
  have hh0 : ∀ k : ℕ, 0 < r / (k + 1) := fun k => by positivity
  have hhr : ∀ k : ℕ, r / (k + 1) ≤ r := fun k =>
    div_le_self hr.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hcontΔ : ∀ (u : V) (t : ℝ), ‖u‖ = 1 → 0 ≤ t → t ≤ r →
      ContinuousOn (fun x => t⁻¹ • (f (x + t • u) - f x)) (closedBall x₀ r) := by
    intro u t hu ht0 htr
    have h1 : ContinuousOn (fun x => f (x + t • u)) (closedBall x₀ r) :=
      hfc.comp (by fun_prop : Continuous fun x : V => x + t • u).continuousOn
        fun x hx => hinu x hx u t hu ht0 htr
    exact (h1.sub (hfc.mono hsub)).const_smul t⁻¹
  let A : ℕ → Set V := fun k => closedBall x₀ r ∩
    ⋂ (u : V) (_ : ‖u‖ = 1), ⋂ t ∈ Ioc (0 : ℝ) (r / (k + 1)), ⋂ s ∈ Ioc (0 : ℝ) (r / (k + 1)),
      closedBall x₀ r ∩
        {x | p i (t⁻¹ • (f (x + t • u) - f x) - s⁻¹ • (f (x + s • u) - f x)) ≤ α}
  have hclosed : ∀ k, IsClosed (A k) := by
    intro k
    refine isClosed_closedBall.inter (isClosed_iInter fun u => isClosed_iInter fun hu =>
      isClosed_iInter fun t => isClosed_iInter fun ht => isClosed_iInter fun s =>
        isClosed_iInter fun hs => ?_)
    have hc : ContinuousOn (fun x => p i (t⁻¹ • (f (x + t • u) - f x) -
        s⁻¹ • (f (x + s • u) - f x))) (closedBall x₀ r) :=
      (hp.continuous_seminorm i).comp_continuousOn
        ((hcontΔ u t hu ht.1.le (ht.2.trans (hhr k))).sub
          (hcontΔ u s hu hs.1.le (hs.2.trans (hhr k))))
    exact hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hcover : ∀ x ∈ closedBall x₀ r, ∃ k, x ∈ A k := by
    intro x hx
    obtain ⟨δ, hδ, hsl⟩ := (hf x (hsub hx)).exists_seminorm_slope_sub_le i (half_pos hα)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hδ hr)
    have hhk : r / (k + 1) < δ := by
      calc r / (k + 1) = r * (1 / (k + 1)) := by ring
        _ < r * (δ / r) := mul_lt_mul_of_pos_left hk hr
        _ = δ := by field_simp
    refine ⟨k, hx, ?_⟩
    simp only [mem_iInter]
    intro u hu t ht s hs
    refine ⟨hx, ?_⟩
    have e1 := hsl u t ht.1 (by rw [hu, mul_one]; exact ht.2.trans_lt hhk)
      (hinu x hx u t hu ht.1.le (ht.2.trans (hhr k)))
    have e2 := hsl u s hs.1 (by rw [hu, mul_one]; exact hs.2.trans_lt hhk)
      (hinu x hx u s hu hs.1.le (hs.2.trans (hhr k)))
    rw [hu, mul_one] at e1 e2
    show p i (t⁻¹ • (f (x + t • u) - f x) - s⁻¹ • (f (x + s • u) - f x)) ≤ α
    calc p i (t⁻¹ • (f (x + t • u) - f x) - s⁻¹ • (f (x + s • u) - f x))
        = p i ((t⁻¹ • (f (x + t • u) - f x) - Df x u) -
            (s⁻¹ • (f (x + s • u) - f x) - Df x u)) := by congr 1; abel
      _ ≤ p i (t⁻¹ • (f (x + t • u) - f x) - Df x u) +
            p i (s⁻¹ • (f (x + s • u) - f x) - Df x u) := map_sub_le_add _ _ _
      _ ≤ α / 2 + α / 2 := add_le_add e1 e2
      _ = α := by ring
  -- the Baire theorem
  let S : Option ℕ → Set V := fun o => o.elim (ball x₀ r)ᶜ A
  have hSc : ∀ o, IsClosed (S o) := by
    rintro (_ | k)
    · exact isOpen_ball.isClosed_compl
    · exact hclosed k
  have hSu : ⋃ o, S o = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_cases hx : x ∈ ball x₀ r
    · obtain ⟨k, hk⟩ := hcover x (ball_subset_closedBall hx)
      exact ⟨some k, hk⟩
    · exact ⟨none, hx⟩
  obtain ⟨z, hzB, hzS⟩ := (dense_iUnion_interior_of_closed hSc hSu).inter_open_nonempty
    (ball x₀ r) isOpen_ball (nonempty_ball.2 hr)
  obtain ⟨o, hzo⟩ := mem_iUnion.1 hzS
  rcases o with _ | k
  · exact absurd hzB (interior_subset hzo)
  have hzo : z ∈ interior (A k) := hzo
  refine ⟨z, ⟨hRΩ (ball_subset_ball (by linarith) hzB), interior (A k),
    isOpen_interior.mem_nhds hzo, fun y hy => hsub (interior_subset hy).1, r / (k + 1), hh0 k,
    fun x hx y hyΩ hxy => ?_⟩, ?_⟩
  · have hxA : x ∈ A k := interior_subset hx
    have hxB : x ∈ closedBall x₀ r := hxA.1
    rcases eq_or_ne y x with rfl | hyx
    · simp
    have ht : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    have hu : ‖‖y - x‖⁻¹ • (y - x)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ht.ne']
    have hyu : x + ‖y - x‖ • (‖y - x‖⁻¹ • (y - x)) = y := by
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
    set t := ‖y - x‖ with ht_def
    set u := t⁻¹ • (y - x) with hu_def
    have hmem : ∀ s ∈ Ioc (0 : ℝ) (r / (k + 1)),
        p i (t⁻¹ • (f (x + t • u) - f x) - s⁻¹ • (f (x + s • u) - f x)) ≤ α := by
      intro s hs
      have h2 := hxA.2
      simp only [mem_iInter] at h2
      exact (h2 u hu t ⟨ht, hxy.le⟩ s hs).2
    have hmain : p i (t⁻¹ • (f (x + t • u) - f x) - Df x u) ≤ α := by
      by_contra hcon
      rw [not_le] at hcon
      set η := (p i (t⁻¹ • (f (x + t • u) - f x) - Df x u) - α) / 2 with hη_def
      have hη : 0 < η := by rw [hη_def]; linarith
      obtain ⟨δ, hδ, hsl⟩ := (hf x (hsub hxB)).exists_seminorm_slope_sub_le i hη
      have hs0 : 0 < min (δ / 2) (r / (k + 1)) := lt_min (half_pos hδ) (hh0 k)
      have hsk : min (δ / 2) (r / (k + 1)) ≤ r / (k + 1) := min_le_right _ _
      have e1 := hmem _ ⟨hs0, hsk⟩
      have e2 := hsl u (min (δ / 2) (r / (k + 1))) hs0
        (by rw [hu, mul_one]; linarith [min_le_left (δ / 2) (r / (k + 1))])
        (hinu x hxB u _ hu hs0.le (hsk.trans (hhr k)))
      rw [hu, mul_one] at e2
      set s := min (δ / 2) (r / (k + 1)) with hs_def
      have hle : p i (t⁻¹ • (f (x + t • u) - f x) - Df x u) ≤ α + η := by
        calc p i (t⁻¹ • (f (x + t • u) - f x) - Df x u)
            = p i ((t⁻¹ • (f (x + t • u) - f x) - s⁻¹ • (f (x + s • u) - f x)) +
              (s⁻¹ • (f (x + s • u) - f x) - Df x u)) := by congr 1; abel
          _ ≤ _ := map_add_le_add _ _ _
          _ ≤ α + η := add_le_add e1 e2
      linarith
    have hrem : f y - f x - Df x (y - x) = t • (t⁻¹ • (f (x + t • u) - f x) - Df x u) := by
      rw [hyu, smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, ← map_smul, hu_def,
        smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [hrem, map_smul_eq_mul, Real.norm_of_nonneg ht.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hmain ht.le
  · rw [dist_comm]
    exact (mem_ball.1 hzB).trans hrε

/-- [Bra78s, Theorem 3.1]: for a countable system of seminorms and `V` a Baire space, the points
of `Ω` where the derivative of `f` is discontinuous form a set of first category. -/
theorem isMeagre_setOf_not_opSeminormContinuousWithinAt [Countable ι] [BaireSpace V]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (hp : WithSeminorms p) (hΩ : IsOpen Ω)
    (hf : HasSeminormDerivOn p Ω f Df) :
    IsMeagre {x | x ∈ Ω ∧ ¬ OpSeminormContinuousWithinAt p Df Ω x} := by
  -- `Ω \ G ⊆ frontier G` for `G` open and dense in `Ω`, and the frontier of an open set is
  -- nowhere dense
  have hnd : ∀ i (n : ℕ),
      IsNowhereDense (Ω \ uniformDifferentiabilitySet p Ω f Df i (1 / ((n : ℝ) + 1))) := by
    intro i n
    have hG := isOpen_uniformDifferentiabilitySet (p := p) (Ω := Ω) (f := f) (Df := Df) i
      (1 / ((n : ℝ) + 1))
    have hfr : IsNowhereDense (frontier (uniformDifferentiabilitySet p Ω f Df i
        (1 / ((n : ℝ) + 1)))) := by
      rw [isClosed_frontier.isNowhereDense_iff, ← frontier_compl]
      exact interior_frontier hG.isClosed_compl
    refine hfr.mono fun x hx => ?_
    rw [hG.frontier_eq]
    exact ⟨subset_closure_uniformDifferentiabilitySet hp hΩ hf i (by positivity) hx.1, hx.2⟩
  refine IsMeagre.mono ?_ (isMeagre_iUnion fun i => isMeagre_iUnion fun n : ℕ =>
    (hnd i n).isMeagre)
  rintro x ⟨hxΩ, hx⟩
  rw [not_opSeminormContinuousWithinAt_iff hp hΩ hf hxΩ] at hx
  have h := hx.2
  rw [isUniformDifferentiabilityPoint_iff_mem_iInter hxΩ] at h
  simp only [mem_iInter, not_forall] at h
  obtain ⟨i, n, hn, hxn⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨m, hxΩ, ?_⟩⟩
  simpa [Nat.cast_succ] using hxn

end Deriv

end ClassicalAnalysis
