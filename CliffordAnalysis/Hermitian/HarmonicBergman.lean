/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HarmonicL2Orthogonality
public import CliffordAnalysis.AnalyticFunctional.HarmonicBallExpansion

/-!
# The harmonic Bergman space of the unit ball of `ℂⁿ` and its Gel'fand–Tsetlin basis

[BDeSL15, §3]: the harmonic Bergman space `𝓑²(B_{2n}; ℂ)` of the complex valued functions harmonic
in the open unit ball `B_{2n}` of `ℂⁿ = ℝ^{2n}` and square integrable there, as a subspace of
`L²(B_{2n}; ℂ)` (`harmonicBergman n`), and its orthogonal basis `h_μ`, all patterns `μ` of all tops
`(a, b)` (`gtBallL2`).

* `hzBallL2` — the class in `L²(B_{2n}; ℂ)` of a polynomial in `z`, `zᶜ`;
* `inner_hzBallL2` — `⟪P, Q⟫ = (2n + a + b + c + d)⁻¹ ∫_{S^{2n−1}} Q P̄ dσ` for bihomogeneous `P`,
  `Q`, so the orthogonality on the sphere is orthogonality in the ball;
* `gtBallL2_mem_harmonicBergman`, `inner_gtBallL2_eq_zero`, `gtBallL2_ne_zero` — **the `h_μ` lie in
  the Bergman space, are mutually orthogonal and nonzero**;
* `mem_closure_span_gtBallL2` — **they span a dense subspace**: the real and imaginary parts of a
  function of the Bergman space are the `L²` limits of their expansions in spherical harmonics
  (`tendsto_setIntegral_ball_sub_sum_sq`), and every real harmonic of degree `k` is a sum of
  harmonics of bidegree `(a, k − a)` (`exists_hzHarm_sum_eq`), each in the span of the `h_μ`;
* `hasSum_gtBallL2` — **Theorem 1**: `G = ∑_μ t_μ[G] h_μ` in the Bergman space with
  `t_μ[G] = ⟨G, h_μ⟩/‖h_μ‖²`.

Clifford-free in content; it lives here for the expansion in spherical harmonics on the ball
(`AnalyticFunctional/HarmonicBallExpansion.lean`). See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial Set Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Fourier series in a closed span -/

/-- An element of the closed span of an orthonormal family is the sum of its Fourier series. -/
theorem hasSum_inner_smul_of_mem_topologicalClosure {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] {e : ι → E}
    (he : Orthonormal 𝕜 e) {f : E} (hf : f ∈ (Submodule.span 𝕜 (Set.range e)).topologicalClosure) :
    HasSum (fun i => inner 𝕜 (e i) f • e i) f := by
  classical
  set U := (Submodule.span 𝕜 (Set.range e)).topologicalClosure
  have : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let v : ι → U := fun i => ⟨e i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hv : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite] at he ⊢
    intro i j
    rw [Submodule.coe_inner]
    exact he i j
  have himage : ((↑) : U → E) '' (Submodule.span 𝕜 (Set.range v) : Set U) =
      Submodule.span 𝕜 (Set.range e) := by
    have h := Submodule.map_span U.subtype (Set.range v)
    rw [← Set.range_comp] at h
    have hc : (U.subtype ∘ v) = e := rfl
    rw [hc] at h
    rw [← h]
    rfl
  have hsp : ⊤ ≤ (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
    intro x _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage, himage,
      ← Submodule.topologicalClosure_coe]
    exact x.2
  let b := HilbertBasis.mk hv hsp
  have h := (b.hasSum_repr ⟨f, hf⟩).mapL U.subtypeL
  simp only [b, HilbertBasis.repr_apply_apply, HilbertBasis.coe_mk, map_smul] at h
  simpa [v, Submodule.coe_inner] using h

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))

/-! ## The space -/

/-- `L²(B_{2n}; ℂ)`, the unit ball of `ℂⁿ = ℝ^{2n}`. -/
abbrev HzBallL2 (n : ℕ) :=
  Lp ℂ 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + n))) 1))

instance : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + n))) 1)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

/-- **The harmonic Bergman space** `𝓑²(B_{2n}; ℂ)`: the classes of the functions harmonic in the
ball. -/
def harmonicBergman (n : ℕ) : Submodule ℂ (HzBallL2 n) where
  carrier := {F | ∃ u : EuclideanSpace ℝ (Fin (n + n)) → ℂ,
    InnerProductSpace.HarmonicOnNhd u (ball 0 1) ∧
    (F : EuclideanSpace ℝ (Fin (n + n)) → ℂ) =ᵐ[volume.restrict (ball 0 1)] u}
  add_mem' := by
    rintro F G ⟨u, hu, hF⟩ ⟨v, hv, hG⟩
    exact ⟨u + v, hu.add hv, (Lp.coeFn_add F G).trans (hF.add hG)⟩
  zero_mem' := ⟨fun _ => 0, InnerProductSpace.harmonicOnNhd_const 0, Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c F ⟨u, hu, hF⟩
    refine ⟨c • u, fun x hx => ?_, (Lp.coeFn_smul c F).trans (hF.const_smul c)⟩
    have h := (hu x hx).comp_CLM (c • ContinuousLinearMap.id ℝ ℂ)
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun y => ?_)).1 h
    simp

/-- A polynomial in `z`, `zᶜ` on the ball, a function of `x ∈ ℝ^{2n}`. -/
def hzBallFn (P : HZPoly n) (x : 𝔼) : ℂ := hzFn P (euclideanSpaceEquiv (n + n) x)

private theorem continuous_hzBallFn (P : HZPoly n) : Continuous (hzBallFn P) :=
  (continuous_hzFn P).comp (euclideanSpaceEquiv (n + n)).continuous

theorem memLp_hzBallFn (P : HZPoly n) :
    MemLp (hzBallFn P) 2 (volume.restrict (ball (0 : 𝔼) 1)) := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : 𝔼) 1).exists_bound_of_continuousOn
    (continuous_hzBallFn P).continuousOn
  exact MemLp.of_bound (continuous_hzBallFn P).aestronglyMeasurable K
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx => hK x (ball_subset_closedBall hx))

/-- **The class of a polynomial** in `L²(B_{2n}; ℂ)`. -/
def hzBallL2 (n : ℕ) : HZPoly n →ₗ[ℂ] HzBallL2 n where
  toFun P := (memLp_hzBallFn P).toLp _
  map_add' P Q := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => hzFn_add P Q _)
  map_smul' c P := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => hzFn_smul_poly c P _)

theorem hzBallL2_ae_eq (P : HZPoly n) :
    (hzBallL2 n P : 𝔼 → ℂ) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)] hzBallFn P :=
  (memLp_hzBallFn P).coeFn_toLp

/-- The `L²(B)` norm through a representative. -/
theorem norm_sq_eq_integral_of_ae_eq {F : HzBallL2 n} {f : 𝔼 → ℂ}
    (hF : (F : 𝔼 → ℂ) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)] f) :
    ‖F‖ ^ 2 = ∫ x in ball (0 : 𝔼) 1, ‖f x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  have : ∫ a, inner ℂ (F a) (F a) ∂(volume.restrict (ball (0 : 𝔼) 1)) =
      ((∫ x in ball (0 : 𝔼) 1, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [this]
  simp

/-! ## Inner products and the sphere -/

/-- The radial factor of the ball: `∫₀¹ r^m dr`, complex. -/
private theorem integral_Ioi_pow_ite_lt_one_complex (m : ℕ) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ m * (if r < 1 then 1 else 0) = 1 / (m + 1) := by
  have h := (integral_Ioi_pow_ite_lt_one m).2
  have : ∀ r : ℝ, (r : ℂ) ^ m * (if r < 1 then 1 else 0) = ((if r < 1 then r ^ m else 0 : ℝ) : ℂ) :=
    fun r => by split_ifs <;> simp
  simp only [this, integral_complex_ofReal, h]
  push_cast; rfl

/-- **The ball integral of `P Q̄`** is `(2n + a + b + c + d)⁻¹` times the sphere integral. -/
theorem setIntegral_ball_hzBallFn_mul_conj {a b c d : ℕ} {P Q : HZPoly n} (hn : 0 < n)
    (hP : P ∈ hzBihom n a b) (hQ : Q ∈ hzBihom n c d) :
    ∫ x in ball (0 : 𝔼) 1, hzBallFn P x * starRingEnd ℂ (hzBallFn Q x) =
      (1 / ((n + n - 1 + (a + b + (c + d)) : ℕ) + 1 : ℂ)) * hzSphereInner P Q := by
  set g : ℝ → ℂ := fun r => if r < 1 then 1 else 0 with hg
  set f : EuclideanPoint (n + n) → ℂ := fun y => hzFn P y * starRingEnd ℂ (hzFn Q y) with hf
  rw [← integral_indicator measurableSet_ball]
  have htr : ∫ x : 𝔼, (ball (0 : 𝔼) 1).indicator
      (fun x => hzBallFn P x * starRingEnd ℂ (hzBallFn Q x)) x =
      ∫ y : EuclideanPoint (n + n), g (euclideanNorm y) * f y := by
    rw [← integral_euclideanSpaceEquiv]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [indicator, mem_ball_zero_iff, euclideanNorm_euclideanSpaceEquiv, hzBallFn, hg, hf]
    split_ifs <;> simp
  rw [htr, integral_radial_mul_homogeneous (N := n + n) (by omega) g f (a + b + (c + d))
    fun ω r _ => by
      simp only [hf]; rw [hzFn_mul_conj_smul hP hQ r _, Complex.real_smul]; push_cast; rfl]
  rw [show ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (n + n - 1 + (a + b + (c + d))) * g r =
      1 / ((n + n - 1 + (a + b + (c + d)) : ℕ) + 1 : ℂ) from
    integral_Ioi_pow_ite_lt_one_complex _]
  rfl

/-- **The inner product of two classes**: `⟪P, Q⟫ = ∫_B P̄ Q`. -/
theorem inner_hzBallL2 (P Q : HZPoly n) :
    inner ℂ (hzBallL2 n P) (hzBallL2 n Q) =
      ∫ x in ball (0 : 𝔼) 1, hzBallFn Q x * starRingEnd ℂ (hzBallFn P x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hzBallL2_ae_eq P, hzBallL2_ae_eq Q] with x h1 h2
  rw [h1, h2, RCLike.inner_apply]

/-! ## The basis -/

/-- The patterns of all tops `(a, b)`, `n = m + 1`. -/
abbrev GTPAll (m : ℕ) := Σ ab : ℕ × ℕ, GTP m ab.1 ab.2

/-- **The Gel'fand–Tsetlin basis** `h_μ` of the Bergman space, all patterns of all tops. -/
def gtBallL2 (m : ℕ) (μ : GTPAll m) : HzBallL2 (m + 1) := hzBallL2 (m + 1) (gtB μ.2)

/-- `h_μ` is harmonic in `ℝ^{2n}`. -/
theorem harmonicAt_hzBallFn {a b : ℕ} {P : HZPoly n} (hP : P ∈ hzHarm n a b) (x : 𝔼) :
    InnerProductSpace.HarmonicAt (hzBallFn P) x := by
  have hr := hzReal_mem_harmonicSubmodule hP
  have h1 := (ScalarHarmonic.harmonicAtL2 ((mem_harmonicSubmodule.1
    (polyRe_mem_harmonicSubmodule hr)).2) x).comp_CLM Complex.ofRealCLM
  have h2 := (ScalarHarmonic.harmonicAtL2 ((mem_harmonicSubmodule.1
    (polyIm_mem_harmonicSubmodule hr)).2) x).comp_CLM (Complex.I • Complex.ofRealCLM)
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun y => ?_)).1 (h1.add h2)
  simp only [hzBallFn, hzFn_eq_re_add_im, Function.comp_apply, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.ofRealCLM_apply, scalarRealizeL2_apply, smul_eq_mul]

private theorem hzBallL2_mem_harmonicBergman {a b : ℕ} {P : HZPoly n} (hP : P ∈ hzHarm n a b) :
    hzBallL2 n P ∈ harmonicBergman n :=
  ⟨hzBallFn P, fun x _ => harmonicAt_hzBallFn hP x, hzBallL2_ae_eq P⟩

/-- **The `h_μ` lie in the harmonic Bergman space.** -/
theorem gtBallL2_mem_harmonicBergman (m : ℕ) (μ : GTPAll m) :
    gtBallL2 m μ ∈ harmonicBergman (m + 1) :=
  hzBallL2_mem_harmonicBergman (gtB_mem μ.2)

/-- **[BDeSL15, Proposition 1], the orthogonality in `L²(B_{2n})`**: different patterns, of the
same or of different tops, give orthogonal `h_μ`. -/
theorem inner_gtBallL2_eq_zero (m : ℕ) {μ ν : GTPAll m} (h : μ ≠ ν) :
    inner ℂ (gtBallL2 m μ) (gtBallL2 m ν) = 0 := by
  obtain ⟨⟨a, b⟩, p⟩ := μ
  obtain ⟨⟨c, d⟩, q⟩ := ν
  rw [gtBallL2, gtBallL2, inner_hzBallL2,
    setIntegral_ball_hzBallFn_mul_conj (by omega) (gtB_mem q).1 (gtB_mem p).1]
  by_cases hab : a = c ∧ b = d
  · obtain ⟨rfl, rfl⟩ := hab
    have hpq : q ≠ p := fun hpq => h (by subst hpq; rfl)
    rw [hzSphereInner_gtB_eq_zero m q p hpq, mul_zero]
  · rw [hzSphereInner_eq_zero_of_ne (gtB_mem q) (gtB_mem p) fun h' => hab ⟨h'.1.symm, h'.2.symm⟩,
      mul_zero]

/-! ## Nonzero -/

/-- A complex polynomial vanishing on a box of real points is zero. -/
theorem eq_zero_of_eval_ofReal_eq_zero {N : ℕ} {Q : MvPolynomial (Fin N) ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y : Fin N → ℝ, (∀ i, |y i| < δ) → eval (fun i => (y i : ℂ)) Q = 0) : Q = 0 := by
  refine MvPolynomial.funext_set (s := fun _ => Complex.ofReal '' Ioo (-δ) δ)
    (fun _ => (Set.Ioo_infinite (by linarith)).image Complex.ofReal_injective.injOn) fun x hx => ?_
  choose y hy hyx using fun i => hx i (Set.mem_univ i)
  have : x = fun i => (y i : ℂ) := funext fun i => (hyx i).symm
  rw [this, h y fun i => abs_lt.2 ⟨(hy i).1, (hy i).2⟩, map_zero]

/-- **A nonzero polynomial has a nonzero class** in `L²(B_{2n})`. -/
theorem hzBallL2_ne_zero {P : HZPoly n} (hP : P ≠ 0) : hzBallL2 n P ≠ 0 := by
  intro h0
  have hae : hzBallFn P =ᵐ[volume.restrict (ball (0 : 𝔼) 1)] fun _ => 0 := by
    filter_upwards [(hzBallL2_ae_eq P).symm, Lp.coeFn_zero ℂ 2 (volume.restrict (ball (0 : 𝔼) 1)),
      show (hzBallL2 n P : 𝔼 → ℂ) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
        ((0 : HzBallL2 n) : 𝔼 → ℂ) from by rw [h0]] with x h1 h2 h3
    rw [h1, h3, h2]; rfl
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_ball (continuous_hzBallFn P).continuousOn
    continuousOn_const
  apply hP
  apply hzReal_injective
  rw [map_zero]
  refine eq_zero_of_eval_ofReal_eq_zero (δ := 1 / ((n + n : ℕ) + 1)) (by positivity) fun y hy => ?_
  rw [eval_hzReal]
  have hy' : (euclideanSpaceEquiv (n + n)).symm y ∈ ball (0 : 𝔼) 1 := by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, one_pow]
    calc ∑ i, ‖((euclideanSpaceEquiv (n + n)).symm y) i‖ ^ 2
        ≤ ∑ _i : Fin (n + n), (1 / ((n + n : ℕ) + 1 : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : ((euclideanSpaceEquiv (n + n)).symm y) i = y i := rfl
          rw [he, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy i).le 2
      _ < 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
            mul_one_div, div_lt_one (by positivity)]
          have : ((n + n : ℕ) : ℝ) < ((n + n : ℕ) + 1) ^ 2 := by nlinarith
          exact this
  have := heq hy'
  simpa [hzBallFn] using this

theorem gtBallL2_ne_zero (m : ℕ) (μ : GTPAll m) : gtBallL2 m μ ≠ 0 :=
  hzBallL2_ne_zero ((gtB_linearIndependent m μ.1.1 μ.1.2).ne_zero μ.2)

/-! ## Density -/

theorem hzBallL2_mem_span_of_mem_hzHarm {m a b : ℕ} {P : HZPoly (m + 1)} (hP : P ∈ hzHarm (m + 1) a b) :
    hzBallL2 (m + 1) P ∈ Submodule.span ℂ (Set.range (gtBallL2 m)) := by
  have : hzHarm (m + 1) a b ≤
      (Submodule.span ℂ (Set.range (gtBallL2 m))).comap (hzBallL2 (m + 1)) := by
    rw [← span_gtB, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨⟨(a, b), p⟩, rfl⟩
  exact this hP

/-- **A real harmonic function of `L²(B_{2n})` is in the closed span of the `h_μ`.** -/
theorem ofReal_mem_closure_span_gtBallL2 (m : ℕ) {u : EuclideanSpace ℝ (Fin (m + 1 + (m + 1))) → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1))
    (hL : MemLp (fun x => (u x : ℂ)) 2 (volume.restrict (ball 0 1))) :
    hL.toLp _ ∈ (Submodule.span ℂ (Set.range (gtBallL2 m))).topologicalClosure := by
  have hsq : IntegrableOn (fun x => u x ^ 2) (ball 0 1) := by
    refine (hL.integrable_norm_pow two_ne_zero).congr (Eventually.of_forall fun x => ?_)
    simp [Complex.norm_real, sq_abs]
  obtain ⟨p, hp, -, hlim⟩ := tendsto_setIntegral_ball_sub_sum_sq (by omega) hu hsq
  choose Q hQ hQx using fun k => exists_hzHarm_sum_eq (n := m + 1) (hp k)
  set S : ℕ → HZPoly (m + 1) := fun M => ∑ k ∈ Finset.range M, ∑ a ∈ Finset.range (k + 1), Q k a
  have hSmem : ∀ M, hzBallL2 (m + 1) (S M) ∈ Submodule.span ℂ (Set.range (gtBallL2 m)) := fun M => by
    simp only [S, map_sum]
    exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun a _ =>
      hzBallL2_mem_span_of_mem_hzHarm (hQ k a)
  have hSval : ∀ M x, hzBallFn (S M) x = ((∑ k ∈ Finset.range M,
      MvPolynomial.eval (euclideanSpaceEquiv _ x) (p k) : ℝ) : ℂ) := fun M x => by
    simp only [S, hzBallFn, hzFn_sum, hQx, Complex.ofReal_sum]
  have hnorm : ∀ M, ‖hL.toLp _ - hzBallL2 (m + 1) (S M)‖ ^ 2 = ∫ x in ball 0 1,
      (u x - ∑ k ∈ Finset.range M, MvPolynomial.eval (euclideanSpaceEquiv _ x) (p k)) ^ 2 := fun M => by
    rw [norm_sq_eq_integral_of_ae_eq (f := fun x => (u x : ℂ) - hzBallFn (S M) x)]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hSval, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · filter_upwards [Lp.coeFn_sub (hL.toLp _) (hzBallL2 (m + 1) (S M)), hL.coeFn_toLp,
        hzBallL2_ae_eq (S M)] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
  have hT : Tendsto (fun M => hzBallL2 (m + 1) (S M)) atTop (𝓝 (hL.toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (Real.continuous_sqrt.tendsto 0).comp hlim
    rw [Real.sqrt_zero] at h
    refine h.congr fun M => ?_
    rw [Function.comp_apply, ← hnorm, norm_sub_rev, Real.sqrt_sq (norm_nonneg _)]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto hT (Eventually.of_forall hSmem)

/-- **The `h_μ` span a dense subspace of the harmonic Bergman space.** -/
theorem mem_closure_span_gtBallL2 (m : ℕ) {G : HzBallL2 (m + 1)} (hG : G ∈ harmonicBergman (m + 1)) :
    G ∈ (Submodule.span ℂ (Set.range (gtBallL2 m))).topologicalClosure := by
  obtain ⟨u, hu, hGu⟩ := hG
  have hmu : MemLp u 2 (volume.restrict (ball 0 1)) := (Lp.memLp G).ae_eq hGu
  have h1 : MemLp (fun x => ((u x).re : ℂ)) 2 (volume.restrict (ball 0 1)) := hmu.re.ofReal
  have h2 : MemLp (fun x => ((u x).im : ℂ)) 2 (volume.restrict (ball 0 1)) := hmu.im.ofReal
  have hre := ofReal_mem_closure_span_gtBallL2 m (u := fun x => (u x).re)
    (fun x hx => (hu x hx).comp_CLM Complex.reCLM) h1
  have him := ofReal_mem_closure_span_gtBallL2 m (u := fun x => (u x).im)
    (fun x hx => (hu x hx).comp_CLM Complex.imCLM) h2
  have hG : G = h1.toLp _ + Complex.I • h2.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [hGu, Lp.coeFn_add (h1.toLp _) (Complex.I • h2.toLp _), h1.coeFn_toLp,
      Lp.coeFn_smul Complex.I (h2.toLp _), h2.coeFn_toLp] with x hx ha h1x hs h2x
    rw [hx, ha, Pi.add_apply, hs, Pi.smul_apply, h1x, h2x, smul_eq_mul, mul_comm, Complex.re_add_im]
  rw [hG]
  exact add_mem hre (Submodule.smul_mem _ _ him)

/-! ## Theorem 1 -/

/-- **[BDeSL15, Theorem 1], corrected**: every `G` of the harmonic Bergman space of the unit ball of
`ℂⁿ`, `n = m + 1`, is the sum of its orthogonal series `G = ∑_μ t_μ[G] h_μ` in `L²(B_{2n})`, over
the patterns `μ` of all tops, with `t_μ[G] = ⟨G, h_μ⟩/‖h_μ‖²` (`⟨G, h_μ⟩ = ∫_B G h̄_μ`). -/
theorem hasSum_gtBallL2 (m : ℕ) {G : HzBallL2 (m + 1)} (hG : G ∈ harmonicBergman (m + 1)) :
    HasSum (fun μ => (inner ℂ (gtBallL2 m μ) G / (‖gtBallL2 m μ‖ ^ 2 : ℂ)) • gtBallL2 m μ) G := by
  set v := gtBallL2 m
  set w : GTPAll m → HzBallL2 (m + 1) := fun μ => ((‖v μ‖⁻¹ : ℝ) : ℂ) • v μ
  have hv0 : ∀ μ, ‖v μ‖ ≠ 0 := fun μ => norm_ne_zero_iff.2 (gtBallL2_ne_zero m μ)
  have hw : Orthonormal ℂ w := by
    classical
    rw [orthonormal_iff_ite]
    intro μ ν
    simp only [w, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    split_ifs with h
    · subst h
      rw [inner_self_eq_norm_sq_to_K]
      have : ((‖v μ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv0 μ
      push_cast
      field_simp
      rfl
    · rw [inner_gtBallL2_eq_zero m h, mul_zero, mul_zero]
  have hspan : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range w) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨μ, rfl⟩
    have : v μ = ((‖v μ‖ : ℝ) : ℂ) • w μ := by
      simp only [w, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hv0 μ), Complex.ofReal_one,
        one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)
  have h := hasSum_inner_smul_of_mem_topologicalClosure hw
    (Submodule.topologicalClosure_mono hspan (mem_closure_span_gtBallL2 m hG))
  refine h.congr_fun fun μ => ?_
  simp only [w, inner_smul_left, Complex.conj_ofReal, smul_smul]
  congr 1
  have : ((‖v μ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv0 μ
  push_cast
  field_simp

end CliffordAnalysis
