/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Seminormed.SeminormedDifferentiability

/-!
# Convergence and differentiability for functions with values in a space with seminorms

[Bra78s, §4]: sequences `F n : V → E` of functions on a normed real space `V` with values in a
real vector space `E` with a family of seminorms `p` (`WithSeminorms p`).

* `ConvergesOnNeighbourhoods p Ω F f x₀` is convergence on the family `W(x₀)` of neighbourhoods of
  `x₀` ([Bra78s, Definition 4.1]); for functions continuous at `x₀` and converging at `x₀`, the
  limit is continuous at `x₀` exactly when the convergence is on `W(x₀)`
  (`continuousWithinAt_iff_convergesOnNeighbourhoods`, [Bra78s, Proposition 4.1]).
* `remainderQuotient f D x₀` is the quotient `g_{x₀}(x) = (f(x) - f(x₀) - D(x - x₀))/‖x - x₀‖`
  of [Bra78s, §4.1], `0` at `x₀`; `D` is the derivative of `f` at `x₀` exactly when it is
  continuous at `x₀` (`hasSeminormDerivAt_iff_continuousWithinAt_remainderQuotient`), whence
  [Bra78s, Theorem 4.1]
  (`hasSeminormDerivAt_iff_convergesOnNeighbourhoods_remainderQuotient`).
* `ConvergesQuasiUniformlyOn p F f K` is quasi-uniform convergence on `K` ([Bra78s,
  Definition 4.2]); Arzelà's theorem `continuousOn_iff_convergesQuasiUniformlyOn` ([Bra78s,
  Proposition 4.2]); and [Bra78s, Theorem 4.2] with differentiability relative to the compact set
  `K` (`hasSeminormDerivAt_iff_convergesQuasiUniformlyOn`), its direction (i) ⇒ (ii) as printed
  (`convergesQuasiUniformlyOn_of_hasSeminormDerivAt`), and the printed equivalence refuted at
  `K = {0}` (`not_forall_hasSeminormDerivAt_iff_convergesQuasiUniformlyOn_printed`).

The paper's own statements: `Literature/Brackx1978SeminormedDifferentiability.lean`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {ι : Type*}
  {p : SeminormFamily ℝ E ι}

/-- `p (a - d) ≤ p (a - b) + p (b - c) + p (c - d)`. -/
theorem seminorm_sub_le_add_add {F : Type*} [AddCommGroup F] [Module ℝ F] (q : Seminorm ℝ F)
    (a b c d : F) : q (a - d) ≤ q (a - b) + q (b - c) + q (c - d) := by
  have h : a - d = (a - b) + (b - c) + (c - d) := by abel
  rw [h]
  exact (map_add_le_add _ _ _).trans (add_le_add_left (map_add_le_add _ _ _) _)

omit [NormedSpace ℝ V] in
/-- Continuity within `Ω` at `x₀` through the seminorms `p` and the norm of `V`. -/
theorem continuousWithinAt_iff_seminorm (hp : WithSeminorms p) {g : V → E} {Ω : Set V} {x₀ : V} :
    ContinuousWithinAt g Ω x₀ ↔
      ∀ i, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ → p i (g x - g x₀) < ε := by
  rw [ContinuousWithinAt, hp.tendsto_nhds]
  refine forall_congr' fun i => forall₂_congr fun ε _ => ?_
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine exists_congr fun δ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · intro x hxΩ hx
    exact h ⟨by simpa [dist_eq_norm] using hx, hxΩ⟩
  · intro x hx
    exact h x hx.2 (by simpa [dist_eq_norm] using hx.1)

/-! ### Convergence on a family of neighbourhoods -/

/-- [Bra78s, Definition 4.1]: `F n` converges to `f` on the family `W(x₀)` of neighbourhoods of
`x₀`: for every seminorm `p i` and `ε > 0` there is `N` such that for each `n > N` some `δₙ > 0`
gives `p (F n x - f x) < ε` for `x ∈ Ω`, `‖x - x₀‖ < δₙ`. -/
def ConvergesOnNeighbourhoods (p : SeminormFamily ℝ E ι) (Ω : Set V) (F : ℕ → V → E)
    (f : V → E) (x₀ : V) : Prop :=
  ∀ i, ∀ ε > 0, ∃ N : ℕ, ∀ n > N, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ → p i (F n x - f x) < ε

omit [NormedSpace ℝ V] in
/-- [Bra78s, Proposition 4.1]: if `F n x₀ → f x₀` and every `F n` is continuous at `x₀`, then `f`
is continuous at `x₀` iff `F n → f` on `W(x₀)`. -/
theorem continuousWithinAt_iff_convergesOnNeighbourhoods (hp : WithSeminorms p) {Ω : Set V}
    {F : ℕ → V → E} {f : V → E} {x₀ : V} (hpt : Tendsto (fun n => F n x₀) atTop (𝓝 (f x₀)))
    (hF : ∀ n, ContinuousWithinAt (F n) Ω x₀) :
    ContinuousWithinAt f Ω x₀ ↔ ConvergesOnNeighbourhoods p Ω F f x₀ := by
  rw [hp.tendsto_nhds_atTop] at hpt
  constructor
  · intro hf i ε hε
    obtain ⟨M, hM⟩ := hpt i (ε / 3) (by positivity)
    refine ⟨M, fun n hn => ?_⟩
    obtain ⟨δ₁, hδ₁, h₁⟩ := (continuousWithinAt_iff_seminorm hp).1 (hF n) i (ε / 3)
      (by positivity)
    obtain ⟨δ₂, hδ₂, h₂⟩ := (continuousWithinAt_iff_seminorm hp).1 hf i (ε / 3) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hxd => ?_⟩
    have e1 := h₁ x hx (hxd.trans_le (min_le_left _ _))
    have e2 := h₂ x hx (hxd.trans_le (min_le_right _ _))
    have e3 := hM n hn.le
    rw [← map_neg_eq_map, neg_sub] at e2
    calc p i (F n x - f x) ≤ p i (F n x - F n x₀) + p i (F n x₀ - f x₀) + p i (f x₀ - f x) :=
          seminorm_sub_le_add_add _ _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
      _ = ε := by ring
  · intro h
    rw [continuousWithinAt_iff_seminorm hp]
    intro i ε hε
    obtain ⟨M, hM⟩ := hpt i (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := h i (ε / 3) (by positivity)
    obtain ⟨δ₁, hδ₁, h₁⟩ := hN (max M N + 1) (by omega)
    obtain ⟨δ₂, hδ₂, h₂⟩ := (continuousWithinAt_iff_seminorm hp).1 (hF (max M N + 1)) i (ε / 3)
      (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hxd => ?_⟩
    have e1 := h₁ x hx (hxd.trans_le (min_le_left _ _))
    have e2 := h₂ x hx (hxd.trans_le (min_le_right _ _))
    have e3 := hM (max M N + 1) (by omega)
    rw [← map_neg_eq_map, neg_sub] at e1
    calc p i (f x - f x₀) ≤ p i (f x - F (max M N + 1) x) +
          p i (F (max M N + 1) x - F (max M N + 1) x₀) + p i (F (max M N + 1) x₀ - f x₀) :=
          seminorm_sub_le_add_add _ _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
      _ = ε := by ring

/-! ### The remainder quotients -/

/-- [Bra78s, §4.1]: `g_{x₀}(x) = (f(x) - f(x₀) - D(x - x₀))/‖x - x₀‖` for `x ≠ x₀`, and
`g_{x₀}(x₀) = 0` (`remainderQuotient_self`): with `‖0‖⁻¹ = 0` one formula covers both cases. -/
def remainderQuotient (f : V → E) (D : V →L[ℝ] E) (x₀ x : V) : E :=
  ‖x - x₀‖⁻¹ • (f x - f x₀ - D (x - x₀))

@[simp]
theorem remainderQuotient_self (f : V → E) (D : V →L[ℝ] E) (x₀ : V) :
    remainderQuotient f D x₀ x₀ = 0 := by
  simp [remainderQuotient]

/-- [Bra78s, proof of Theorem 4.1]: `D` is the derivative of `f` at `x₀` relative to `Ω` iff the
remainder quotient `g_{x₀}` is continuous at `x₀`. -/
theorem hasSeminormDerivAt_iff_continuousWithinAt_remainderQuotient (hp : WithSeminorms p)
    {Ω : Set V} {f : V → E} {D : V →L[ℝ] E} {x₀ : V} :
    HasSeminormDerivAt p Ω f D x₀ ↔ ContinuousWithinAt (remainderQuotient f D x₀) Ω x₀ := by
  rw [continuousWithinAt_iff_seminorm hp]
  simp only [remainderQuotient_self, sub_zero]
  constructor
  · intro h i ε hε
    obtain ⟨δ, hδ, hrem⟩ := h i (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun x hx hxd => ?_⟩
    rcases eq_or_ne x x₀ with rfl | hne
    · simpa using hε
    have hn : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [remainderQuotient, map_smul_eq_mul, norm_inv, norm_norm]
    calc ‖x - x₀‖⁻¹ * p i (f x - f x₀ - D (x - x₀)) ≤ ‖x - x₀‖⁻¹ * (ε / 2 * ‖x - x₀‖) :=
          mul_le_mul_of_nonneg_left (hrem x hx hxd) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  · intro h i ε hε
    obtain ⟨δ, hδ, hg⟩ := h i ε hε
    refine ⟨δ, hδ, fun x hx hxd => ?_⟩
    rcases eq_or_ne x x₀ with rfl | hne
    · simp
    have hn : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h1 := hg x hx hxd
    rw [remainderQuotient, map_smul_eq_mul, norm_inv, norm_norm] at h1
    have h2 : p i (f x - f x₀ - D (x - x₀)) =
        ‖x - x₀‖ * (‖x - x₀‖⁻¹ * p i (f x - f x₀ - D (x - x₀))) := by
      field_simp
    rw [h2, mul_comm ε]
    exact mul_le_mul_of_nonneg_left h1.le hn.le

/-- [Bra78s, Theorem 4.1]: if every `F n` is differentiable at `x₀` with derivative `D n`, then `f`
is differentiable at `x₀` with derivative `L` iff the remainder quotients `g_{n,x₀}` converge to
`g_{x₀}` on the family `W(x₀)` of neighbourhoods of `x₀`. -/
theorem hasSeminormDerivAt_iff_convergesOnNeighbourhoods_remainderQuotient
    (hp : WithSeminorms p) {Ω : Set V} {F : ℕ → V → E} {D : ℕ → V →L[ℝ] E} {f : V → E}
    {L : V →L[ℝ] E} {x₀ : V} (hF : ∀ n, HasSeminormDerivAt p Ω (F n) (D n) x₀) :
    HasSeminormDerivAt p Ω f L x₀ ↔ ConvergesOnNeighbourhoods p Ω
      (fun n => remainderQuotient (F n) (D n) x₀) (remainderQuotient f L x₀) x₀ := by
  rw [hasSeminormDerivAt_iff_continuousWithinAt_remainderQuotient hp]
  exact continuousWithinAt_iff_convergesOnNeighbourhoods hp (by simpa using tendsto_const_nhds)
    fun n => (hasSeminormDerivAt_iff_continuousWithinAt_remainderQuotient hp).1 (hF n)

/-- Away from `x₀`, `g_{x₀}` is continuous wherever `f` is. -/
theorem continuousWithinAt_remainderQuotient_of_ne [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {s : Set V} {f : V → E} {D : V →L[ℝ] E} {x₀ x : V} (hf : ContinuousWithinAt f s x)
    (hx : x ≠ x₀) : ContinuousWithinAt (remainderQuotient f D x₀) s x := by
  have hn : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have h1 : ContinuousWithinAt (fun y : V => ‖y - x₀‖⁻¹) s x :=
    ((continuous_norm.comp (continuous_sub_right x₀)).continuousAt.inv₀ hn).continuousWithinAt
  have h2 : ContinuousWithinAt (fun y => f y - f x₀ - D (y - x₀)) s x :=
    (hf.sub continuousWithinAt_const).sub
      (D.continuous.comp (continuous_sub_right x₀)).continuousWithinAt
  exact h1.smul h2

/-- At `x ≠ x₀`, `g_{n,x₀}(x) → g_{x₀}(x)` when `F n → f` at `x` and at `x₀` and `D n → L` for the
seminorms `q_p`. -/
theorem tendsto_remainderQuotient [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (hp : WithSeminorms p) {F : ℕ → V → E} {D : ℕ → V →L[ℝ] E} {f : V → E} {L : V →L[ℝ] E}
    {x₀ x : V} (hx : Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hx₀ : Tendsto (fun n => F n x₀) atTop (𝓝 (f x₀)))
    (hD : ∀ i, Tendsto (fun n => opSeminormFun (p i) (D n - L)) atTop (𝓝 0)) :
    Tendsto (fun n => remainderQuotient (F n) (D n) x₀ x) atTop
      (𝓝 (remainderQuotient f L x₀ x)) := by
  have hDv : Tendsto (fun n => D n (x - x₀)) atTop (𝓝 (L (x - x₀))) := by
    rw [hp.tendsto_nhds]
    intro i ε hε
    have h0 : Tendsto (fun n => opSeminormFun (p i) (D n - L) * ‖x - x₀‖) atTop (𝓝 0) := by
      simpa using (hD i).mul_const ‖x - x₀‖
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn
    exact (seminorm_apply_le_opSeminormFun_mul (hp.continuous_seminorm i) (D n - L) _).trans_lt hn
  exact ((hx.sub hx₀).sub hDv).const_smul _

/-! ### Quasi-uniform convergence -/

/-- [Bra78s, Definition 4.2]: `F n` converges quasi-uniformly on `K` to `f`: (i) pointwise on
`K`, and (ii) for every seminorm `p i`, `ε > 0` and `n` there are finitely many indices
`n₁, …, n_k ≥ n` with `min_j p (F n_j x - f x) < ε` at every `x ∈ K`. -/
def ConvergesQuasiUniformlyOn (p : SeminormFamily ℝ E ι) (F : ℕ → V → E) (f : V → E)
    (K : Set V) : Prop :=
  (∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
    ∀ i, ∀ ε > 0, ∀ n : ℕ, ∃ s : Finset ℕ, (∀ m ∈ s, n ≤ m) ∧
      ∀ x ∈ K, ∃ m ∈ s, p i (F m x - f x) < ε

omit [NormedSpace ℝ V] in
/-- [Bra78s, Proposition 4.2] (Arzelà): for functions `F n` continuous on the compact set `K` and
converging pointwise to `f` on `K`, `f` is continuous on `K` iff the convergence is
quasi-uniform. -/
theorem continuousOn_iff_convergesQuasiUniformlyOn [IsTopologicalAddGroup E]
    (hp : WithSeminorms p) {F : ℕ → V → E} {f : V → E} {K : Set V} (hK : IsCompact K)
    (hF : ∀ n, ContinuousOn (F n) K)
    (hpt : ∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ContinuousOn f K ↔ ConvergesQuasiUniformlyOn p F f K := by
  constructor
  · intro hf
    refine ⟨hpt, fun i ε hε n => ?_⟩
    have hex : ∀ x ∈ K, ∃ m, n ≤ m ∧ p i (F m x - f x) < ε := fun x hx => by
      obtain ⟨M, hM⟩ := (hp.tendsto_nhds_atTop _ _).1 (hpt x hx) i ε hε
      exact ⟨max n M, le_max_left _ _, hM _ (le_max_right _ _)⟩
    choose m hmn hm using hex
    have hω : ∀ x (hx : x ∈ K), {y | p i (F (m x hx) y - f y) < ε} ∈ 𝓝[K] x := fun x hx =>
      (((hp.continuous_seminorm i).continuousAt).comp_continuousWithinAt
        ((hF _ x hx).sub (hf x hx))).preimage_mem_nhdsWithin (Iio_mem_nhds (hm x hx))
    obtain ⟨t, ht⟩ := hK.elim_nhdsWithin_subcover' _ hω
    refine ⟨t.image fun x : K => m x x.2, ?_, fun x hx => ?_⟩
    · simp only [Finset.mem_image]
      rintro _ ⟨y, -, rfl⟩
      exact hmn (y : V) y.2
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      exact ⟨m y y.2, Finset.mem_image_of_mem _ hy, hxy⟩
  · rintro ⟨-, h⟩ x₀ hx₀
    rw [ContinuousWithinAt, hp.tendsto_nhds]
    intro i ε hε
    obtain ⟨N, hN⟩ := (hp.tendsto_nhds_atTop _ _).1 (hpt x₀ hx₀) i (ε / 3) (by positivity)
    obtain ⟨s, hsN, hs⟩ := h i (ε / 3) (by positivity) N
    have hcont : ∀ᶠ x in 𝓝[K] x₀, ∀ m ∈ s, p i (F m x - F m x₀) < ε / 3 :=
      (Filter.eventually_all_finset s).2 fun m _ =>
        (hp.tendsto_nhds _ _).1 (hF m x₀ hx₀) i (ε / 3) (by positivity)
    filter_upwards [hcont, self_mem_nhdsWithin] with x hx hxK
    obtain ⟨m, hms, hm⟩ := hs x hxK
    have e1 : p i (f x - F m x) < ε / 3 := by rwa [← map_neg_eq_map, neg_sub]
    calc p i (f x - f x₀) ≤ p i (f x - F m x) + p i (F m x - F m x₀) + p i (F m x₀ - f x₀) :=
          seminorm_sub_le_add_add _ _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by gcongr; exacts [hx m hms, hN m (hsN m hms)]
      _ = ε := by ring

/-- [Bra78s, Theorem 4.2], with differentiability relative to `K`: let `F n` converge pointwise to
`f` on the compact set `K`, each `F n` differentiable (relative to `K`) at the points `x` of `K`
with derivative `D n x → L x` for the seminorms `q_p`.  Then `f` is differentiable relative to `K`
at every `x ∈ K` with derivative `L x` iff for every `x₀ ∈ K` the remainder quotients `g_{n,x₀}`
converge quasi-uniformly on `K` to `g_{x₀}`. -/
theorem hasSeminormDerivAt_iff_convergesQuasiUniformlyOn [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (hp : WithSeminorms p) {K : Set V} (hK : IsCompact K)
    {F : ℕ → V → E} {D : ℕ → V → V →L[ℝ] E} {f : V → E} {L : V → V →L[ℝ] E}
    (hF : ∀ n, ∀ x ∈ K, HasSeminormDerivAt p K (F n) (D n x) x)
    (hpt : ∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hL : ∀ x ∈ K, ∀ i, Tendsto (fun n => opSeminormFun (p i) (D n x - L x)) atTop (𝓝 0)) :
    (∀ x ∈ K, HasSeminormDerivAt p K f (L x) x) ↔
      ∀ x₀ ∈ K, ConvergesQuasiUniformlyOn p (fun n => remainderQuotient (F n) (D n x₀) x₀)
        (remainderQuotient f (L x₀) x₀) K := by
  have key : ∀ x₀ ∈ K, ContinuousOn (remainderQuotient f (L x₀) x₀) K ↔
      ConvergesQuasiUniformlyOn p (fun n => remainderQuotient (F n) (D n x₀) x₀)
        (remainderQuotient f (L x₀) x₀) K := by
    intro x₀ hx₀
    refine continuousOn_iff_convergesQuasiUniformlyOn hp hK (fun n x hx => ?_) fun x hx => ?_
    · rcases eq_or_ne x x₀ with rfl | hne
      · exact (hasSeminormDerivAt_iff_continuousWithinAt_remainderQuotient hp).1 (hF n x hx)
      · exact continuousWithinAt_remainderQuotient_of_ne ((hF n x hx).continuousWithinAt hp) hne
    · rcases eq_or_ne x x₀ with rfl | hne
      · simpa using tendsto_const_nhds
      · exact tendsto_remainderQuotient hp (hpt x hx) (hpt x₀ hx₀) (hL x₀ hx₀)
  constructor
  · intro h x₀ hx₀
    refine (key x₀ hx₀).1 fun x hx => ?_
    rcases eq_or_ne x x₀ with rfl | hne
    · exact (hasSeminormDerivAt_iff_continuousWithinAt_remainderQuotient hp).1 (h x hx)
    · exact continuousWithinAt_remainderQuotient_of_ne ((h x hx).continuousWithinAt hp) hne
  · intro h x₀ hx₀
    exact (hasSeminormDerivAt_iff_continuousWithinAt_remainderQuotient hp).2
      ((key x₀ hx₀).2 (h x₀ hx₀) x₀ hx₀)

/-- [Bra78s, Theorem 4.2, (i) ⇒ (ii)] as printed: if `f` is differentiable in `K` (relative to
`Ω ⊇ K`) with `D_{f,x} = lim D_{F n,x}`, the remainder quotients converge quasi-uniformly. -/
theorem convergesQuasiUniformlyOn_of_hasSeminormDerivAt [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (hp : WithSeminorms p) {Ω K : Set V} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {F : ℕ → V → E} {D : ℕ → V → V →L[ℝ] E} {f : V → E} {L : V → V →L[ℝ] E}
    (hF : ∀ n, ∀ x ∈ K, HasSeminormDerivAt p Ω (F n) (D n x) x)
    (hpt : ∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hL : ∀ x ∈ K, ∀ i, Tendsto (fun n => opSeminormFun (p i) (D n x - L x)) atTop (𝓝 0))
    (hf : ∀ x ∈ K, HasSeminormDerivAt p Ω f (L x) x) :
    ∀ x₀ ∈ K, ConvergesQuasiUniformlyOn p (fun n => remainderQuotient (F n) (D n x₀) x₀)
      (remainderQuotient f (L x₀) x₀) K :=
  (hasSeminormDerivAt_iff_convergesQuasiUniformlyOn hp hK
    (fun n x hx => (hF n x hx).mono hKΩ) hpt hL).1 fun x hx => (hf x hx).mono hKΩ

/-- [Bra78s, Theorem 4.2] as printed fails: with `V = E = ℝ`, `K = {0}`, `F n = 0` and
`f = |·|`, the remainder quotients converge quasi-uniformly on `{0}` (trivially), but `|·|` is
not differentiable at `0`.  Quasi-uniform convergence on `K` sees `f` only on `K`, so (ii) gives
differentiability relative to `K` (`hasSeminormDerivAt_iff_convergesQuasiUniformlyOn`). -/
theorem not_forall_hasSeminormDerivAt_iff_convergesQuasiUniformlyOn_printed :
    ¬ ∀ (Ω K : Set ℝ) (F : ℕ → ℝ → ℝ) (D : ℕ → ℝ → ℝ →L[ℝ] ℝ) (f : ℝ → ℝ)
        (L : ℝ → ℝ →L[ℝ] ℝ), IsOpen Ω → IsCompact K → K ⊆ Ω →
      (∀ n, ∀ x ∈ K, HasSeminormDerivAt (fun _ : Unit => normSeminorm ℝ ℝ) Ω (F n) (D n x) x) →
      (∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
      (∀ x ∈ K, ∀ i, Tendsto (fun n => opSeminormFun ((fun _ : Unit => normSeminorm ℝ ℝ) i)
        (D n x - L x)) atTop (𝓝 0)) →
      ((∀ x ∈ K, HasSeminormDerivAt (fun _ : Unit => normSeminorm ℝ ℝ) Ω f (L x) x) ↔
        ∀ x₀ ∈ K, ConvergesQuasiUniformlyOn (fun _ : Unit => normSeminorm ℝ ℝ)
          (fun n => remainderQuotient (F n) (D n x₀) x₀) (remainderQuotient f (L x₀) x₀) K) := by
  intro h
  have h1 := (h univ {0} (fun _ _ => 0) (fun _ _ => 0) (fun x => |x|) (fun _ => 0) isOpen_univ
    isCompact_singleton (subset_univ _)
    (fun n x _ i ε hε => ⟨1, one_pos, fun y _ _ => by simp; positivity⟩)
    (fun x hx => by rw [mem_singleton_iff.1 hx]; simp)
    (fun x _ i => by simp [opSeminormFun_zero])).2
    (fun x₀ hx₀ => by
      rw [mem_singleton_iff.1 hx₀]
      refine ⟨fun x hx => by rw [mem_singleton_iff.1 hx]; simp,
        fun i ε hε n => ⟨{n}, by simp, fun x hx => ⟨n, by simp, ?_⟩⟩⟩
      rw [mem_singleton_iff.1 hx]
      simpa using hε) 0 rfl
  obtain ⟨δ, hδ, hrem⟩ := h1 () (1 / 2) (by norm_num)
  have h2 := hrem (δ / 2) (mem_univ _) (by
    rw [sub_zero, Real.norm_of_nonneg (by positivity)]; linarith)
  rw [show ((0 : ℝ →L[ℝ] ℝ) (δ / 2 - 0)) = 0 from rfl] at h2
  simp only [coe_normSeminorm, sub_zero, abs_zero, Real.norm_eq_abs,
    abs_of_pos (half_pos hδ)] at h2
  linarith

end ClassicalAnalysis
