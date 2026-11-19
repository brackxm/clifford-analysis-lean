/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SmoothDomain.DefiningFunction
public import ClassicalAnalysis.Calculus.CoordinatePolynomial
public import ClassicalAnalysis.PotentialTheory.ScaleInvariantHarmonic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The surface measure of a smooth domain and the divergence theorem

For a `SmoothDomain m` (`ClassicalAnalysis/SmoothDomain/DefiningFunction.lean`) the surface
measure `σ` of `∂Ω = {ρ = 0}` is built without charts, as the Riesz–Markov–Kakutani measure of the
limit of slab functionals, and the divergence theorem is proved on `Ω⁺ = {ρ < 0}` and
`Ω⁻ = {ρ > 0}`.

* `divergence F x = tr DF(x)`, through the partials (`divergence_eq_sum`), the product rule
  (`divergence_smul`), `∫ div G = 0` for `G` of class `C¹` with compact support
  (`integral_divergence_eq_zero`), and integration by parts against a cutoff
  (`integral_mul_divergence_eq_neg`).
* Slab profiles (`IsSlabProfile q a b`: `q` monotone, `C¹`, `q'` vanishing off `[a, b]`), the
  fixed cutoff `chi` (`χ = 1` on `(−∞, −1]`, `0` on `[0, ∞)`) and the slab functionals
  `slab q ε g = ∫ g ‖∇ρ‖ q'(ρ/ε)/ε`; `Λ_ε = surfaceSlab ε` is the profile `−χ`.
* `vol {|ρ| < ε} ≤ C ε` and `vol ∂Ω = 0` (`exists_volume_abs_lt_le`, `volume_boundary`), from
  `slab q ε 1 = −∫ q(ρ/ε) div(ψ ν)` with the collar field `ψ ν` (`slab_eq_neg_integral`).
* For `C¹` `g` the slabs converge by dominated convergence (`tendsto_slab_of_contDiff`), for
  continuous `g` by uniform approximation with polynomials (`exists_tendsto_slab`); the limit is
  `(q b − q a) Λ g` for every profile. `Λ` is a positive linear functional on `C_c`
  (`surfaceFunctionalCc`), and `surfaceMeasure D = RealRMK.rieszMeasure Λ`.
* `σ` is finite and carried by `∂Ω` (`surfaceMeasure_compl_boundary`), and
  `slab q ε g → (q b − q a) ∫ g dσ` for continuous `g` (`tendsto_slab_integral`), for `g`
  continuous on a neighbourhood of `∂Ω` or on a closed set containing the slabs
  (`tendsto_slab_integral_of_continuousOn`); interior and exterior slabs give the same measure
  (`tendsto_surfaceSlab_integral`, `tendsto_exteriorSlab_integral`).
* **The divergence theorem**: `∫_{Ω⁺} div F = ∫ ⟪F, ν⟫ dσ` and `∫_{Ω⁻} div F = −∫ ⟪F, ν⟫ dσ`
  for `F` of class `C¹` with compact support (`integral_divergence_inner`,
  `integral_divergence_outer`), and for `F` of class `C¹` inside, continuous up to the boundary,
  with integrable divergence (`integral_divergence_inner_of_continuousOn`,
  `integral_divergence_outer_of_continuousOn`), by cutoffs `χ(ρ/ε + 1)`, `χ(1 − ρ/ε)` supported
  strictly inside.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology InnerProductSpace MeasureTheory
open scoped ContDiff CompactlySupported

namespace ClassicalAnalysis

/-! ## The divergence -/

section Divergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The divergence `div F x = tr (DF x)` of a vector field `F : V → V`. -/
def divergence (F : V → V) (x : V) : ℝ := LinearMap.trace ℝ V (fderiv ℝ F x : V →ₗ[ℝ] V)

/-- **The divergence of a product**: `div (φ F) = φ div F + Dφ (F)`. -/
theorem divergence_smul {φ : V → ℝ} {F : V → V} {x : V} (hφ : DifferentiableAt ℝ φ x)
    (hF : DifferentiableAt ℝ F x) :
    divergence (fun y => φ y • F y) x = φ x * divergence F x + fderiv ℝ φ x (F x) := by
  rw [divergence, show (fun y => φ y • F y) = φ • F from rfl, fderiv_smul hφ hF]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul,
    smul_eq_mul]
  exact congrArg _ (LinearMap.trace_smulRight _ _)

omit [FiniteDimensional ℝ V] in
/-- The divergence vanishes where the field vanishes near the point. -/
theorem divergence_of_eventuallyEq_zero {F : V → V} {x : V} (h : F =ᶠ[𝓝 x] 0) :
    divergence F x = 0 := by
  rw [divergence, h.fderiv_eq]
  simp

end Divergence

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The divergence through the partial derivatives: `div F x = ∑ᵢ ∂ᵢ Fᵢ (x)`. -/
theorem divergence_eq_sum (F : E → E) (x : E) :
    divergence F x = ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i := by
  rw [divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin m) ℝ)]
  simp [EuclideanSpace.inner_single_left]

/-- The divergence of a `C¹` field is continuous. -/
theorem continuousOn_divergence {F : E → E} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (divergence F) U := by
  have h := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  rw [show divergence F = fun x => ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i from
    funext (divergence_eq_sum F)]
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact (EuclideanSpace.proj i).continuous.comp_continuousOn (h.clm_apply continuousOn_const)

/-- The support of the divergence lies in the closed support of the field. -/
theorem support_divergence_subset (F : E → E) : Function.support (divergence F) ⊆ tsupport F := by
  intro x hx
  by_contra h
  exact hx (divergence_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.1 h))

/-- **The divergence of a `C¹` field of compact support integrates to zero.** -/
theorem integral_divergence_eq_zero {G : E → E} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    ∫ x, divergence G x = 0 := by
  rw [show (fun x => divergence G x) = fun x => ∑ i, fderiv ℝ G x (EuclideanSpace.single i 1) i
    from funext (divergence_eq_sum G)]
  have hcd := hG.continuous_fderiv one_ne_zero
  have hint : ∀ i, Integrable (fun x => fderiv ℝ G x (EuclideanSpace.single i 1) i) := by
    intro i
    refine Continuous.integrable_of_hasCompactSupport
      ((EuclideanSpace.proj i).continuous.comp (hcd.clm_apply continuous_const)) ?_
    refine hc.fderiv (𝕜 := ℝ) |>.mono' fun x hx => ?_
    refine subset_tsupport _ fun h0 => hx ?_
    simp [h0]
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  set g : E → ℝ := fun x => G x i
  have hg : ContDiff ℝ 1 g := (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp hG
  have hfd : ∀ x, fderiv ℝ g x (EuclideanSpace.single i 1) =
      fderiv ℝ G x (EuclideanSpace.single i 1) i := by
    intro x
    have : HasFDerivAt g ((EuclideanSpace.proj i : E →L[ℝ] ℝ).comp (fderiv ℝ G x)) x :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp x
        ((hG.differentiable one_ne_zero) x).hasFDerivAt
    rw [this.fderiv]
    rfl
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E => (1 : ℝ)) (g := g) (v := EuclideanSpace.single i 1)
    (by simp) (by simpa [hfd] using hint i)
    (by simpa using (hg.continuous.integrable_of_hasCompactSupport
      (hc.comp_left (g := EuclideanSpace.proj i) (map_zero _))))
    (fun x _ => differentiableAt_const _) (fun x _ => (hg.differentiable one_ne_zero) x)
  simpa [hfd] using h

/-- The divergence of a `C¹` field of compact support is integrable. -/
theorem integrable_divergence {G : E → E} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    Integrable (divergence G) :=
  (continuousOn_univ.1 (continuousOn_divergence isOpen_univ
    hG.contDiffOn)).integrable_of_hasCompactSupport (hc.mono' (support_divergence_subset G))

/-- A function vanishing off a closed set has its closed support in that set. -/
theorem tsupport_subset_of_eq_zero {X : Type*} [TopologicalSpace X] {f : X → ℝ} {s : Set X}
    (hs : IsClosed s) (h : ∀ x ∉ s, f x = 0) : tsupport f ⊆ s :=
  closure_minimal (fun x hx => by_contra fun h' => hx (h x h')) hs

/-- The gradient of a `C¹` function is continuous. -/
theorem continuous_gradient_of_contDiff {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) :=
  (toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

/-- The gradient vanishes off the closed support. -/
theorem gradient_eq_zero_of_notMem_tsupport {φ : E → ℝ} {x : E} (hx : x ∉ tsupport φ) :
    gradient φ x = 0 := by
  have h : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  simp [gradient, h.fderiv_eq]

/-- The closed support of the gradient lies in the closed support of the function. -/
theorem tsupport_gradient_subset (φ : E → ℝ) : tsupport (gradient φ) ⊆ tsupport φ :=
  closure_minimal (fun _ hx => by_contra fun h => hx (gradient_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport _)

/-- **Integration by parts against a cutoff**: for `F` of class `C¹` on an open `U`, `φ` of class
`C¹` with `tsupport φ ⊆ U`, and `φ` or `F` of compact support,
`∫ φ div F = − ∫ ⟪F, ∇φ⟫`. -/
theorem integral_mul_divergence_eq_neg {φ : E → ℝ} {F : E → E} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) (hφ : ContDiff ℝ 1 φ) (hφU : tsupport φ ⊆ U)
    (hc : HasCompactSupport φ ∨ HasCompactSupport F) :
    ∫ x, φ x * divergence F x = - ∫ x, ⟪F x, gradient φ x⟫_ℝ := by
  set G : E → E := fun y => φ y • F y
  have hG : ContDiff ℝ 1 G := contDiff_smul_of_tsupport_subset hU hφ hφU hF
  have hGc : HasCompactSupport G := by
    have hG' : G = φ • F := rfl
    rw [hG']
    rcases hc with h | h
    · exact h.smul_right
    · exact h.smul_left
  have hdiv : ∀ x, divergence G x = φ x * divergence F x + ⟪F x, gradient φ x⟫_ℝ := by
    intro x
    by_cases hx : x ∈ U
    · rw [divergence_smul (hφ.differentiable one_ne_zero x)
        ((hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx))]
      rw [real_inner_comm (gradient φ x) (F x), gradient, toDual_symm_apply]
    · have hxφ : x ∉ tsupport φ := fun h => hx (hφU h)
      have h : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hxφ
      rw [divergence_of_eventuallyEq_zero (by
          filter_upwards [h] with y hy; simp only [G, hy, Pi.zero_apply, zero_smul]),
        image_eq_zero_of_notMem_tsupport hxφ, gradient_eq_zero_of_notMem_tsupport hxφ]
      simp
  -- integrability of the two terms
  have hts : tsupport (fun x => ⟪F x, gradient φ x⟫_ℝ) ⊆ tsupport φ :=
    tsupport_subset_of_eq_zero (isClosed_tsupport φ) fun x hx => by
      rw [gradient_eq_zero_of_notMem_tsupport hx, inner_zero_right]
  have hcont2 : Continuous fun x => ⟪F x, gradient φ x⟫_ℝ :=
    ContinuousOn.continuous_of_tsupport_subset
      ((hF.continuousOn).inner (continuous_gradient_of_contDiff hφ).continuousOn) hU
      (hts.trans hφU)
  have hcs2 : HasCompactSupport fun x => ⟪F x, gradient φ x⟫_ℝ := by
    rcases hc with h | h
    · exact h.mono' ((subset_tsupport _).trans hts)
    · refine h.mono' fun x hx => subset_tsupport _ fun h0 => hx ?_
      simp [h0]
  have hI2 := hcont2.integrable_of_hasCompactSupport (μ := volume) hcs2
  have hIG : Integrable (divergence G) :=
    (continuousOn_univ.1 (continuousOn_divergence isOpen_univ
      hG.contDiffOn)).integrable_of_hasCompactSupport
      (hGc.mono' (support_divergence_subset G))
  have h1 : (fun x => φ x * divergence F x) =
      fun x => divergence G x - ⟪F x, gradient φ x⟫_ℝ := by
    funext x; rw [hdiv]; ring
  rw [h1, integral_sub hIG hI2, integral_divergence_eq_zero hG hGc, zero_sub]

/-! ## Two approximation lemmas -/

/-- **Limits through uniform approximation**: if `f` is, eventually along `l`, within `M/(n+1)` of
`fₙ`, and `fₙ → Lₙ` along `l`, then `Lₙ → L` and `f → L` for some `L`. -/
theorem exists_tendsto_of_approx {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ}
    {fn : ℕ → ι → ℝ} {Ln : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (happrox : ∀ n : ℕ, ∀ᶠ i in l, |f i - fn n i| ≤ M / (n + 1))
    (hlim : ∀ n, Tendsto (fn n) l (𝓝 (Ln n))) :
    ∃ L, Tendsto Ln atTop (𝓝 L) ∧ Tendsto f l (𝓝 L) := by
  have hd : ∀ n k : ℕ, |Ln n - Ln k| ≤ M / (n + 1) + M / (k + 1) := by
    intro n k
    have ht : Tendsto (fun i => |fn n i - fn k i|) l (𝓝 |Ln n - Ln k|) :=
      ((hlim n).sub (hlim k)).abs
    refine le_of_tendsto ht ?_
    filter_upwards [happrox n, happrox k] with i h1 h2
    calc |fn n i - fn k i| = |(f i - fn k i) - (f i - fn n i)| := by ring_nf
      _ ≤ |f i - fn k i| + |f i - fn n i| := abs_sub _ _
      _ ≤ _ := by linarith
  have hb1 : Tendsto (fun N : ℕ => M / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul M
    simpa [div_eq_mul_inv] using this
  have hcs : CauchySeq Ln := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 2 * (M / ((N : ℝ) + 1)))
      (fun n k N hn hk => ?_) (by simpa using hb1.const_mul 2)
    rw [Real.dist_eq]
    refine (hd n k).trans ?_
    have h1 : M / ((n : ℝ) + 1) ≤ M / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left hM (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have h2 : M / ((k : ℝ) + 1) ≤ M / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left hM (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L, hL, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := ((hb1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).and
    (Metric.tendsto_nhds.1 hL (ε / 3) (by positivity))).exists
  filter_upwards [happrox n, Metric.tendsto_nhds.1 (hlim n) (ε / 3) (by positivity)]
    with i hi1 hi2
  rw [Real.dist_eq] at hn2 hi2 ⊢
  calc |f i - L| = |(f i - fn n i) + (fn n i - Ln n) + (Ln n - L)| := by ring_nf
    _ ≤ |f i - fn n i| + |fn n i - Ln n| + |Ln n - L| := abs_add_three _ _ _
    _ < ε := by linarith

/-- **Smooth functions are uniformly dense on compacts**: a function continuous on a compact `K`
is within `η` on `K` of a smooth function (a polynomial in the coordinates). -/
theorem exists_contDiff_abs_sub_le {K : Set E} (hK : IsCompact K) {g : E → ℝ}
    (hg : ContinuousOn g K) {η : ℝ} (hη : 0 < η) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ ∀ x ∈ K, |g x - h x| ≤ η := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set c : Fin m → C(K, ℝ) := fun i => ⟨fun x => (x : E) i, by fun_prop⟩
  have hc : Function.Injective fun (x : K) i => c i x := fun x y h =>
    Subtype.ext (PiLp.ext fun i => by simpa [c] using congrFun h i)
  have hd := denseRange_aeval_of_injective c hc
  have heval : ∀ (p : MvPolynomial (Fin m) ℝ) (x : K),
      (MvPolynomial.aeval c p : C(K, ℝ)) x = MvPolynomial.eval (WithLp.ofLp (x : E)) p := by
    intro p x
    induction p using MvPolynomial.induction_on with
    | C r => simp [algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, ContinuousMap.mul_apply, hp, MvPolynomial.aeval_X,
        MvPolynomial.eval_X]
      rfl
  obtain ⟨p, hp⟩ := Metric.denseRange_iff.1 hd ⟨fun x : K => g x, hg.domRestrict⟩ η hη
  refine ⟨fun x => MvPolynomial.eval (WithLp.ofLp x) p,
    (contDiff_eval_mvPolynomial p).comp PiLp.contDiff_ofLp, fun x hx => ?_⟩
  have h := ContinuousMap.dist_apply_le_dist (f := ⟨fun x : K => g x, hg.domRestrict⟩)
    (g := MvPolynomial.aeval c p) ⟨x, hx⟩
  rw [heval, Real.dist_eq] at h
  exact h.trans hp.le

/-! ## Slab profiles -/

/-- The fixed smooth cutoff `χ(s) = smoothTransition (−s)`: `χ = 1` on `(−∞, −1]`, `χ = 0` on
`[0, ∞)`, antitone. -/
def chi (s : ℝ) : ℝ := Real.smoothTransition (-s)

/-- `χ` is smooth. -/
theorem contDiff_chi : ContDiff ℝ ∞ chi :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_neg

/-- `χ = 1` on `(−∞, −1]`. -/
theorem chi_of_le {s : ℝ} (hs : s ≤ -1) : chi s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `χ = 0` on `[0, ∞)`. -/
theorem chi_of_nonneg {s : ℝ} (hs : 0 ≤ s) : chi s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `χ` is antitone. -/
theorem antitone_chi : Antitone chi := fun _ _ h =>
  Real.smoothTransition.monotone (neg_le_neg h)

/-- `0 ≤ χ ≤ 1`. -/
theorem chi_mem_Icc (s : ℝ) : chi s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- `χ'` vanishes off `[−1, 0]`. -/
theorem deriv_chi_eq_zero {s : ℝ} (hs : s ∉ Icc (-1 : ℝ) 0) : deriv chi s = 0 := by
  rcases not_and_or.1 hs with h | h
  · push Not at h
    have : chi =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds h] with t ht using chi_of_le ht.le
    rw [this.deriv_eq, deriv_const]
  · push Not at h
    have : chi =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with t ht using chi_of_nonneg ht.le
    rw [this.deriv_eq, deriv_const]

/-- `χ' < −1/2` on a neighbourhood of a point of `(−1, 0)`. -/
theorem exists_deriv_chi_lt : ∃ s₀ η, s₀ ∈ Ioo (-1 : ℝ) 0 ∧ 0 < η ∧
    ∀ s, |s - s₀| < η → deriv chi s < -1 / 2 := by
  obtain ⟨s₀, hs₀m, hs₀⟩ := exists_deriv_eq_slope chi (by norm_num : (-1 : ℝ) < 0)
    contDiff_chi.continuous.continuousOn (contDiff_chi.differentiable (by simp)).differentiableOn
  rw [chi_of_nonneg le_rfl, chi_of_le le_rfl] at hs₀
  norm_num at hs₀
  have hcd : Continuous (deriv chi) := contDiff_chi.continuous_deriv (by simp)
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1
    (hcd.continuousAt.eventually (gt_mem_nhds (show deriv chi s₀ < -1 / 2 by rw [hs₀]; norm_num)))
  exact ⟨s₀, η, hs₀m, hη, fun s hs => hηs (by rwa [Real.dist_eq])⟩

/-- A **slab profile** on `[a, b]`: a monotone `C¹` function `q : ℝ → ℝ` with `q'` vanishing off
`[a, b]`; it is constant on `(−∞, a]` and on `[b, ∞)`. -/
structure IsSlabProfile (q : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The profile is `C¹`. -/
  contDiff : ContDiff ℝ 1 q
  /-- The profile is monotone. -/
  monotone : Monotone q
  /-- The derivative vanishes off `[a, b]`. -/
  deriv_eq_zero : ∀ s, s ∉ Icc a b → deriv q s = 0

namespace IsSlabProfile

variable {q : ℝ → ℝ} {a b : ℝ}

/-- A profile is differentiable. -/
theorem differentiable (hq : IsSlabProfile q a b) : Differentiable ℝ q :=
  hq.contDiff.differentiable one_ne_zero

/-- Its derivative is continuous. -/
theorem continuous_deriv (hq : IsSlabProfile q a b) : Continuous (deriv q) :=
  hq.contDiff.continuous_deriv le_rfl

/-- `q = q a` on `(−∞, a]`. -/
theorem eq_left (hq : IsSlabProfile q a b) {s : ℝ} (hs : s ≤ a) : q s = q a := by
  rcases hs.lt_or_eq with hs | hs
  · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope q hs hq.differentiable.continuous.continuousOn
      hq.differentiable.differentiableOn
    rw [hq.deriv_eq_zero c fun h => absurd h.1 (not_le.2 hc.2), eq_comm,
      div_eq_zero_iff, sub_eq_zero] at hcd
    rcases hcd with h | h
    · exact h.symm
    · exact absurd h (sub_ne_zero.2 (ne_of_gt hs))
  · rw [hs]

/-- `q = q b` on `[b, ∞)`. -/
theorem eq_right (hq : IsSlabProfile q a b) {s : ℝ} (hs : b ≤ s) : q s = q b := by
  rcases hs.lt_or_eq with hs | hs
  · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope q hs hq.differentiable.continuous.continuousOn
      hq.differentiable.differentiableOn
    rw [hq.deriv_eq_zero c fun h => absurd h.2 (not_le.2 hc.1), eq_comm,
      div_eq_zero_iff, sub_eq_zero] at hcd
    rcases hcd with h | h
    · exact h
    · exact absurd h (sub_ne_zero.2 (ne_of_gt hs))
  · rw [hs]

/-- `q a ≤ q s ≤ q b`. -/
theorem mem_Icc (hq : IsSlabProfile q a b) (s : ℝ) : q s ∈ Icc (q a) (q b) := by
  constructor
  · rcases le_total s a with h | h
    · rw [hq.eq_left h]
    · exact hq.monotone h
  · rcases le_total b s with h | h
    · rw [hq.eq_right h]
    · exact hq.monotone h

/-- `|q s| ≤ max |q a| |q b|`. -/
theorem abs_le (hq : IsSlabProfile q a b) (s : ℝ) : |q s| ≤ max |q a| |q b| := by
  have h := hq.mem_Icc s
  rw [_root_.abs_le]
  constructor
  · have := neg_abs_le (q a); have := le_max_left |q a| |q b|; linarith [h.1]
  · have := le_abs_self (q b); have := le_max_right |q a| |q b|; linarith [h.2]

/-- The derivative of a profile is nonnegative. -/
theorem deriv_nonneg (hq : IsSlabProfile q a b) (s : ℝ) : 0 ≤ deriv q s :=
  hq.monotone.deriv_nonneg

end IsSlabProfile

/-- The profile `s ↦ χ(α s + β)` for `α < 0` is a slab profile on every `[a, b]` containing the
affine preimage of `[−1, 0]`. -/
theorem isSlabProfile_chi_comp {α β a b : ℝ} (hα : α < 0)
    (hab : ∀ s, α * s + β ∈ Icc (-1 : ℝ) 0 → s ∈ Icc a b) :
    IsSlabProfile (fun s => chi (α * s + β)) a b where
  contDiff := (contDiff_chi.of_le (by simp)).comp ((contDiff_const.mul contDiff_id).add
    contDiff_const)
  monotone := fun s t h => antitone_chi (by nlinarith)
  deriv_eq_zero := fun s hs => by
    have hd : HasDerivAt (fun s => chi (α * s + β)) (deriv chi (α * s + β) * α) s := by
      have h1 : HasDerivAt (fun s : ℝ => α * s + β) α s := by
        simpa using ((hasDerivAt_id s).const_mul α).add_const β
      exact ((contDiff_chi.differentiable (by simp)) _).hasDerivAt.comp s h1
    rw [hd.deriv, deriv_chi_eq_zero fun h => hs (hab s h), zero_mul]

/-- The profile `s ↦ −χ(α s + β)` for `α > 0`. -/
theorem isSlabProfile_neg_chi_comp {α β a b : ℝ} (hα : 0 < α)
    (hab : ∀ s, α * s + β ∈ Icc (-1 : ℝ) 0 → s ∈ Icc a b) :
    IsSlabProfile (fun s => -chi (α * s + β)) a b where
  contDiff := ((contDiff_chi.of_le (by simp)).comp ((contDiff_const.mul contDiff_id).add
    contDiff_const)).neg
  monotone := fun s t h => neg_le_neg (antitone_chi (by nlinarith))
  deriv_eq_zero := fun s hs => by
    have hd : HasDerivAt (fun s => -chi (α * s + β)) (-(deriv chi (α * s + β) * α)) s := by
      have h1 : HasDerivAt (fun s : ℝ => α * s + β) α s := by
        simpa using ((hasDerivAt_id s).const_mul α).add_const β
      exact (((contDiff_chi.differentiable (by simp)) _).hasDerivAt.comp s h1).neg
    rw [hd.deriv, deriv_chi_eq_zero fun h => hs (hab s h), zero_mul, neg_zero]

/-- `−χ` is a slab profile on `[−1, 0]`. -/
theorem isSlabProfile_neg_chi : IsSlabProfile (fun s => -chi s) (-1) 0 := by
  simpa using isSlabProfile_neg_chi_comp (α := 1) (β := 0) one_pos (fun s hs => by simpa using hs)

namespace SmoothDomain

variable (D : SmoothDomain m)

/-! ## Slab functionals -/

/-- The slab weight `‖∇ρ x‖ q'(ρ x / ε) / ε` of a profile `q`. -/
def slabWeight (q : ℝ → ℝ) (ε : ℝ) (x : E) : ℝ := ‖gradient D.ρ x‖ * (deriv q (D.ρ x / ε) / ε)

/-- The slab functional `g ↦ ∫ g ‖∇ρ‖ q'(ρ/ε)/ε` of a profile `q`. -/
def slab (q : ℝ → ℝ) (ε : ℝ) (g : E → ℝ) : ℝ := ∫ x, g x * D.slabWeight q ε x

variable {D}

/-- The gradient of `x ↦ q(ρ x / ε)` is `q'(ρ x / ε)/ε • ∇ρ x`. -/
theorem hasGradientAt_comp_div {q : ℝ → ℝ} (hq : Differentiable ℝ q) (ε : ℝ) (x : E) :
    HasGradientAt (fun y => q (D.ρ y / ε)) ((deriv q (D.ρ x / ε) / ε) • gradient D.ρ x) x := by
  have h1 : HasFDerivAt (fun y => D.ρ y / ε) (ε⁻¹ • toDual ℝ E (gradient D.ρ x)) x := by
    have := (hasGradientAt_iff_hasFDerivAt.1 (D.hasGradientAt x)).const_mul ε⁻¹
    simpa only [div_eq_inv_mul] using this
  have h2 := ((hq (D.ρ x / ε)).hasDerivAt).comp_hasFDerivAt x h1
  have he : toDual ℝ E ((deriv q (D.ρ x / ε) / ε) • gradient D.ρ x) =
      deriv q (D.ρ x / ε) • ε⁻¹ • toDual ℝ E (gradient D.ρ x) := by
    ext v
    simp only [toDual_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, he]
  exact h2

/-- The gradient of `x ↦ q(ρ x / ε)`. -/
theorem gradient_comp_div {q : ℝ → ℝ} (hq : Differentiable ℝ q) (ε : ℝ) (x : E) :
    gradient (fun y => q (D.ρ y / ε)) x = (deriv q (D.ρ x / ε) / ε) • gradient D.ρ x :=
  (hasGradientAt_comp_div hq ε x).gradient

/-- `x ↦ q(ρ x / ε)` is `C¹` for a `C¹` profile. -/
theorem contDiff_comp_div {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (ε : ℝ) :
    ContDiff ℝ 1 (fun y => q (D.ρ y / ε)) :=
  hq.comp ((D.contDiff.of_le (by simp)).div_const ε)

/-- `⟪F, ∇(q(ρ/ε))⟫ = ⟪F, ν⟫ · w` with the slab weight `w`. -/
theorem inner_gradient_comp_div (F : E → E) {q : ℝ → ℝ} (hq : Differentiable ℝ q) (ε : ℝ)
    (x : E) : ⟪F x, gradient (fun y => q (D.ρ y / ε)) x⟫_ℝ =
      ⟪F x, D.normal x⟫_ℝ * D.slabWeight q ε x := by
  rw [gradient_comp_div hq, real_inner_smul_right, D.inner_gradient_eq, slabWeight]
  ring

variable {q : ℝ → ℝ} {a b : ℝ}

/-- The slab weight of a profile is nonnegative. -/
theorem slabWeight_nonneg (hq : IsSlabProfile q a b) {ε : ℝ} (hε : 0 < ε) (x : E) :
    0 ≤ D.slabWeight q ε x :=
  mul_nonneg (norm_nonneg _) (div_nonneg (hq.deriv_nonneg _) hε.le)

/-- Where the slab weight does not vanish, `ρ x / ε ∈ [a, b]`. -/
theorem mem_Icc_of_slabWeight_ne_zero (hq : IsSlabProfile q a b) {ε : ℝ} {x : E}
    (hx : D.slabWeight q ε x ≠ 0) : D.ρ x / ε ∈ Icc a b := by
  by_contra h
  exact hx (by simp [slabWeight, hq.deriv_eq_zero _ h])

/-- Where the slab weight does not vanish, `|ρ x| ≤ (|a| + |b|) ε`. -/
theorem abs_le_of_slabWeight_ne_zero (hq : IsSlabProfile q a b) {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : D.slabWeight q ε x ≠ 0) : |D.ρ x| ≤ (|a| + |b|) * ε := by
  have h := mem_Icc_of_slabWeight_ne_zero hq hx
  have h2 : |D.ρ x / ε| ≤ |a| + |b| := by
    rw [_root_.abs_le]
    constructor
    · linarith [neg_abs_le a, abs_nonneg b, h.1]
    · linarith [le_abs_self b, abs_nonneg a, h.2]
  rwa [abs_div, abs_of_pos hε, div_le_iff₀ hε] at h2

/-- The slab weight of a profile is continuous. -/
theorem continuous_slabWeight (hq : IsSlabProfile q a b) (ε : ℝ) :
    Continuous (D.slabWeight q ε) :=
  (continuous_norm.comp D.continuous_gradient).mul
    ((hq.continuous_deriv.comp (D.continuous.div_const ε)).div_const ε)

/-- The slab weight has compact support once `(|a| + |b|) ε ≤ 1`. -/
theorem hasCompactSupport_slabWeight (hq : IsSlabProfile q a b) {ε : ℝ} (hε : 0 < ε)
    (h1 : (|a| + |b|) * ε ≤ 1) : HasCompactSupport (D.slabWeight q ε) :=
  HasCompactSupport.intro (D.isCompact_abs_le h1) fun _ hx =>
    by_contra fun h => hx (abs_le_of_slabWeight_ne_zero hq hε h)

/-- `g · w` is integrable for continuous `g`. -/
theorem integrable_mul_slabWeight (hq : IsSlabProfile q a b) {ε : ℝ} (hε : 0 < ε)
    (h1 : (|a| + |b|) * ε ≤ 1) {g : E → ℝ} (hg : Continuous g) :
    Integrable (fun x => g x * D.slabWeight q ε x) :=
  (hg.mul (continuous_slabWeight hq ε)).integrable_of_hasCompactSupport
    (hasCompactSupport_slabWeight hq hε h1).mul_left

/-- The slab functional only sees `g` where the weight does not vanish. -/
theorem slab_congr {ε : ℝ} {g h : E → ℝ} (hgh : ∀ x, D.slabWeight q ε x ≠ 0 → g x = h x) :
    D.slab q ε g = D.slab q ε h := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hw : D.slabWeight q ε x = 0
  · simp [hw]
  · simp only [hgh x hw]

/-- The slab functional is odd in the profile. -/
theorem slab_neg_profile (ε : ℝ) (g : E → ℝ) :
    D.slab (fun s => -q s) ε g = -D.slab q ε g := by
  have : deriv (fun s => -q s) = fun s => -deriv q s := deriv.neg'
  simp only [slab, slabWeight, this, neg_div, mul_neg, integral_neg]

/-! ## The collar cutoff -/

variable (D)

/-- The collar radius `δ`: `‖∇ρ‖` is bounded below on `{|ρ| ≤ δ}`. -/
def collarRadius : ℝ := D.exists_collar.choose

/-- The collar radius is positive. -/
theorem collarRadius_pos : 0 < D.collarRadius := D.exists_collar.choose_spec.1

/-- The collar radius is at most `1`. -/
theorem collarRadius_le_one : D.collarRadius ≤ 1 := D.exists_collar.choose_spec.2.1

/-- The lower bound of `‖∇ρ‖` on the collar `{|ρ| ≤ δ}`. -/
theorem exists_le_norm_gradient_of_collar : ∃ c, 0 < c ∧
    ∀ x, |D.ρ x| ≤ D.collarRadius → c ≤ ‖gradient D.ρ x‖ :=
  D.exists_collar.choose_spec.2.2

/-- `∇ρ ≠ 0` on the collar. -/
theorem gradient_ne_zero_of_collar {x : E} (hx : |D.ρ x| ≤ D.collarRadius) :
    gradient D.ρ x ≠ 0 := by
  obtain ⟨c, hc, h⟩ := D.exists_le_norm_gradient_of_collar
  exact norm_pos_iff.1 (hc.trans_le (h x hx))

/-- The bump on `ℝ` equal to `1` on `[−δ/2, δ/2]` and supported in `[−δ, δ]`. -/
def collarBump : ContDiffBump (0 : ℝ) :=
  ⟨D.collarRadius / 2, D.collarRadius, half_pos D.collarRadius_pos,
    half_lt_self D.collarRadius_pos⟩

/-- The collar cutoff `ψ = bump ∘ ρ`: smooth, `1` on `{|ρ| ≤ δ/2}`, supported in `{|ρ| ≤ δ}`. -/
def collarCutoff (x : E) : ℝ := D.collarBump (D.ρ x)

/-- The collar field `ψ ν`, a smooth extension of the normal with compact support. -/
def collarField (x : E) : E := D.collarCutoff x • D.normal x

/-- The collar cutoff is smooth. -/
theorem contDiff_collarCutoff : ContDiff ℝ ∞ D.collarCutoff :=
  D.collarBump.contDiff.comp D.contDiff

/-- `0 ≤ ψ ≤ 1`. -/
theorem collarCutoff_mem_Icc (x : E) : D.collarCutoff x ∈ Icc (0 : ℝ) 1 :=
  ⟨D.collarBump.nonneg, D.collarBump.le_one⟩

/-- `ψ = 1` on `{|ρ| ≤ δ/2}`. -/
theorem collarCutoff_eq_one {x : E} (hx : |D.ρ x| ≤ D.collarRadius / 2) :
    D.collarCutoff x = 1 :=
  D.collarBump.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, sub_zero]; exact hx)

/-- `ψ` is supported in the collar `{|ρ| ≤ δ}`. -/
theorem tsupport_collarCutoff_subset :
    tsupport D.collarCutoff ⊆ {x | |D.ρ x| ≤ D.collarRadius} :=
  tsupport_subset_of_eq_zero (isClosed_le (continuous_abs.comp D.continuous) continuous_const)
    fun x hx => D.collarBump.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]; exact (not_le.1 hx).le)

/-- `ψ` has compact support. -/
theorem hasCompactSupport_collarCutoff : HasCompactSupport D.collarCutoff :=
  (D.isCompact_abs_le D.collarRadius_le_one).of_isClosed_subset (isClosed_tsupport _)
    D.tsupport_collarCutoff_subset

/-- The collar field `ψ ν` is smooth. -/
theorem contDiff_collarField : ContDiff ℝ ∞ D.collarField :=
  contDiff_smul_of_tsupport_subset D.isOpen_gradient_ne_zero D.contDiff_collarCutoff
    (fun _ hx => D.gradient_ne_zero_of_collar (D.tsupport_collarCutoff_subset hx))
    D.contDiffOn_normal

/-- The collar field has compact support. -/
theorem hasCompactSupport_collarField : HasCompactSupport D.collarField := by
  have : D.collarField = D.collarCutoff • D.normal := rfl
  rw [this]
  exact D.hasCompactSupport_collarCutoff.smul_right

variable {D}

/-- **The slab as a divergence integral**: for `g` of class `C¹` and `ε` small,
`slab q ε g = − ∫ q(ρ/ε) div(g ψ ν)`. -/
theorem slab_eq_neg_integral (hq : IsSlabProfile q a b) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    {ε : ℝ} (hε : 0 < ε) (hεδ : (|a| + |b|) * ε ≤ D.collarRadius / 2) :
    D.slab q ε g = -∫ x, q (D.ρ x / ε) * divergence (fun y => g y • D.collarField y) x := by
  have hG : ContDiff ℝ 1 (fun y => g y • D.collarField y) :=
    hg.smul (D.contDiff_collarField.of_le (by simp))
  have hGc : HasCompactSupport (fun y => g y • D.collarField y) := by
    have : (fun y => g y • D.collarField y) = g • D.collarField := rfl
    rw [this]
    exact D.hasCompactSupport_collarField.smul_left
  rw [integral_mul_divergence_eq_neg isOpen_univ hG.contDiffOn
    (contDiff_comp_div hq.contDiff ε) (subset_univ _) (Or.inr hGc), neg_neg, slab]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hi := inner_gradient_comp_div (D := D) (fun y => g y • D.collarField y)
    hq.differentiable ε x
  beta_reduce at hi ⊢
  rw [hi]
  by_cases hw : D.slabWeight q ε x = 0
  · simp [hw]
  have hx := abs_le_of_slabWeight_ne_zero hq hε hw
  have hν : ‖D.normal x‖ = 1 := D.norm_normal (D.gradient_ne_zero_of_collar
    (hx.trans (hεδ.trans (half_le_self D.collarRadius_pos.le))))
  rw [collarField, D.collarCutoff_eq_one (hx.trans hεδ), one_smul, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hν]
  ring

/-! ## The boundary is Lebesgue-null -/

/-- **Slab volumes**: `vol {|ρ| < ε} ≤ C ε` for small `ε > 0`. -/
theorem exists_volume_abs_lt_le : ∃ C ε₀, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
    volume.real {x | |D.ρ x| < ε} ≤ C * ε := by
  -- a point where `χ'` is negative, and a neighbourhood where `χ' ≤ −1/2`
  obtain ⟨s₀, r, -, hr, hrs⟩ := exists_deriv_chi_lt
  set η := r / 2
  have hη : 0 < η := half_pos hr
  set p : ℝ → ℝ := fun s => -chi (η * s + s₀)
  set a : ℝ := (-1 - s₀) / η
  set b : ℝ := -s₀ / η
  have hp : IsSlabProfile p a b := isSlabProfile_neg_chi_comp hη fun s hs => by
    constructor
    · rw [div_le_iff₀ hη]; linarith [hs.1]
    · rw [le_div_iff₀ hη]; linarith [hs.2]
  have hpd : ∀ s, |s| ≤ 1 → η / 2 ≤ deriv p s := by
    intro s hs
    have hd : HasDerivAt p (-(deriv chi (η * s + s₀) * η)) s := by
      have h1 : HasDerivAt (fun s : ℝ => η * s + s₀) η s := by
        simpa using ((hasDerivAt_id s).const_mul η).add_const s₀
      exact (((contDiff_chi.differentiable (by simp)) _).hasDerivAt.comp s h1).neg
    rw [hd.deriv]
    have : deriv chi (η * s + s₀) < -1 / 2 := hrs _ (by
      rw [add_sub_cancel_right, abs_mul, abs_of_pos hη]
      calc η * |s| ≤ η * 1 := by gcongr
        _ < r := by simp only [η]; linarith)
    nlinarith
  obtain ⟨c, hc, hcol⟩ := D.exists_le_norm_gradient_of_collar
  set δ := D.collarRadius
  have hδ := D.collarRadius_pos
  set ε₀ := δ / (2 * (|a| + |b| + 1))
  have hε₀ : 0 < ε₀ := by positivity
  set N : E → E := fun y => (1 : ℝ) • D.collarField y
  have hN : ContDiff ℝ 1 N := (contDiff_const (c := (1 : ℝ))).smul
    (D.contDiff_collarField.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp))
  have hNc : HasCompactSupport N := by
    have : N = (fun _ : E => (1 : ℝ)) • D.collarField := rfl
    rw [this]; exact D.hasCompactSupport_collarField.smul_left
  have hdN : Integrable (divergence N) :=
    integrable_divergence hN hNc
  set A := ∫ x, |divergence N x|
  refine ⟨2 * A / (c * η), ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  have hab1 : (|a| + |b|) * ε ≤ δ / 2 := by
    calc (|a| + |b|) * ε ≤ (|a| + |b| + 1) * ε₀ :=
          mul_le_mul (by linarith) hεε₀ hε.le (by positivity)
      _ = δ / 2 := by simp only [ε₀]; field_simp
  have hεδ : ε ≤ δ := by
    calc ε ≤ ε₀ := hεε₀
      _ ≤ δ / 2 := div_le_div_of_nonneg_left hδ.le two_pos
        (by linarith [abs_nonneg a, abs_nonneg b])
      _ ≤ δ := half_le_self hδ.le
  -- the slab of `1` is bounded by `A`
  have hslab : D.slab p ε (fun _ => 1) ≤ A := by
    rw [slab_eq_neg_integral hp contDiff_const hε hab1]
    refine (neg_le_abs _).trans ?_
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) hdN.abs (Eventually.of_forall fun x => ?_))
    simp only [abs_mul]
    have := hp.abs_le (D.ρ x / ε)
    have h1 : max |p a| |p b| ≤ 1 := by
      simp only [p]
      rw [abs_neg, abs_neg, abs_of_nonneg (chi_mem_Icc _).1, abs_of_nonneg (chi_mem_Icc _).1]
      exact max_le (chi_mem_Icc _).2 (chi_mem_Icc _).2
    nlinarith [abs_nonneg (divergence N x)]
  -- Markov's inequality on `{|ρ| < ε}`
  have hκ : 0 < c * η / (2 * ε) := by positivity
  have hsub : {x | |D.ρ x| < ε} ⊆ {x | c * η / (2 * ε) ≤ 1 * D.slabWeight p ε x} := by
    intro x (hx : |D.ρ x| < ε)
    show c * η / (2 * ε) ≤ 1 * D.slabWeight p ε x
    rw [one_mul, slabWeight]
    have h1 : c ≤ ‖gradient D.ρ x‖ := hcol x (hx.le.trans hεδ)
    have h2 : η / 2 ≤ deriv p (D.ρ x / ε) := hpd _ (by
      rw [abs_div, abs_of_pos hε, div_le_one hε]; exact hx.le)
    rw [show c * η / (2 * ε) = c * (η / 2 / ε) by field_simp]
    gcongr
  have hint := integrable_mul_slabWeight (D := D) (g := fun _ => (1 : ℝ)) hp hε
    (hab1.trans (by linarith [D.collarRadius_le_one])) continuous_const
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg zero_le_one (slabWeight_nonneg hp hε x)) hint (c * η / (2 * ε))
  have hfin : volume {x | c * η / (2 * ε) ≤ 1 * D.slabWeight p ε x} ≠ ⊤ := by
    refine ((D.isCompact_abs_le (hab1.trans (by linarith [D.collarRadius_le_one]))).measure_lt_top
      |>.trans_le' (measure_mono fun x hx => ?_)).ne
    have : D.slabWeight p ε x ≠ 0 := fun h0 => by
      have : c * η / (2 * ε) ≤ 1 * D.slabWeight p ε x := hx
      rw [h0, mul_zero] at this; linarith
    exact abs_le_of_slabWeight_ne_zero hp hε this
  have hmono := measureReal_mono hsub hfin
  have hmk' : c * η / (2 * ε) * volume.real {x | |D.ρ x| < ε} ≤ A :=
    (mul_le_mul_of_nonneg_left hmono hκ.le).trans (hmk.trans hslab)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hmk'
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- **The boundary is Lebesgue-null.** -/
theorem volume_boundary : volume D.boundary = 0 := by
  obtain ⟨C, ε₀, hε₀, h⟩ := D.exists_volume_abs_lt_le
  have hfin : volume D.boundary ≠ ⊤ := D.isCompact_boundary.measure_lt_top.ne
  rw [← measureReal_eq_zero_iff hfin]
  refine le_antisymm ?_ measureReal_nonneg
  have ht : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul C).tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioc_mem_nhdsGT (lt_min hε₀ one_pos)] with ε hε
  refine le_trans (measureReal_mono (fun x (hx : D.ρ x = 0) => ?_) ?_)
    (h ε hε.1 (hε.2.trans (min_le_left _ _)))
  · show |D.ρ x| < ε
    rw [hx, abs_zero]; exact hε.1
  · exact ((D.isCompact_abs_le (le_refl 1)).measure_lt_top.trans_le'
      (measure_mono (s := {x | |D.ρ x| < ε}) fun x (hx : |D.ρ x| < ε) =>
      show |D.ρ x| ≤ 1 from hx.le.trans (hε.2.trans (min_le_right _ _)))).ne

/-- Almost every point (for Lebesgue measure) is off the boundary. -/
theorem ae_notMem_boundary : ∀ᵐ x ∂(volume : Measure E), x ∉ D.boundary :=
  measure_eq_zero_iff_ae_notMem.1 D.volume_boundary

/-! ## Limits of slabs -/

/-- **Slabs of a `C¹` function converge**: `slab q ε g → (q b − q a) ∫_{Ω⁺} div(g ψ ν)`. -/
theorem tendsto_slab_of_contDiff (hq : IsSlabProfile q a b) {g : E → ℝ} (hg : ContDiff ℝ 1 g) :
    Tendsto (fun ε => D.slab q ε g) (𝓝[>] 0)
      (𝓝 ((q b - q a) * ∫ x in D.inner, divergence (fun y => g y • D.collarField y) x)) := by
  set G : E → E := fun y => g y • D.collarField y
  have hG : ContDiff ℝ 1 G := hg.smul (D.contDiff_collarField.of_le (by simp))
  have hGc : HasCompactSupport G := by
    have : G = g • D.collarField := rfl
    rw [this]; exact D.hasCompactSupport_collarField.smul_left
  have hd : Integrable (divergence G) :=
    integrable_divergence hG hGc
  set I := ∫ x in D.inner, divergence G x
  set L : E → ℝ := fun x => if D.ρ x < 0 then q a else q b
  set ε₀ := D.collarRadius / 2 / (|a| + |b| + 1)
  have hε₀ : 0 < ε₀ := div_pos (half_pos D.collarRadius_pos) (by positivity)
  -- the slab is a divergence integral for small `ε`
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      -∫ x, q (D.ρ x / ε) * divergence G x = D.slab q ε g := by
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    rw [slab_eq_neg_integral hq hg hε.1]
    calc (|a| + |b|) * ε ≤ (|a| + |b| + 1) * ε₀ :=
          mul_le_mul (by linarith) hε.2 hε.1.le (by positivity)
      _ = D.collarRadius / 2 := by simp only [ε₀]; field_simp
  -- dominated convergence
  have hlim : Tendsto (fun ε => ∫ x, q (D.ρ x / ε) * divergence G x) (𝓝[>] 0)
      (𝓝 (∫ x, L x * divergence G x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => max |q a| |q b| * |divergence G x|) ?_ ?_ (hd.abs.const_mul _) ?_
    · exact Eventually.of_forall fun ε =>
        ((hq.differentiable.continuous.comp (D.continuous.div_const ε)).aestronglyMeasurable).mul
          hd.aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hq.abs_le _) (abs_nonneg _)
    · filter_upwards [D.ae_notMem_boundary] with x hx
      refine Tendsto.mul ?_ tendsto_const_nhds
      rcases lt_or_gt_of_ne (show D.ρ x ≠ 0 from hx) with h | h
      · have ht : Tendsto (fun ε : ℝ => D.ρ x / ε) (𝓝[>] 0) atBot := by
          simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg h
        simp only [L, h, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ht.eventually (eventually_le_atBot a)] with ε hε
        exact (hq.eq_left hε).symm
      · have ht : Tendsto (fun ε : ℝ => D.ρ x / ε) (𝓝[>] 0) atTop := by
          simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop h
        simp only [L, not_lt.2 h.le, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ht.eventually (eventually_ge_atTop b)] with ε hε
        exact (hq.eq_right hε).symm
  have hval : ∫ x, L x * divergence G x = (q a - q b) * I := by
    have hsplit : (fun x => L x * divergence G x) =
        fun x => q b * divergence G x + (q a - q b) * D.inner.indicator (divergence G) x := by
      funext x
      by_cases h : D.ρ x < 0
      · simp only [L, h, ↓reduceIte, indicator_of_mem (show x ∈ D.inner from h)]; ring
      · simp only [L, h, ↓reduceIte, indicator_of_notMem (show x ∉ D.inner from h)]; ring
    rw [hsplit, integral_add (hd.const_mul _)
      ((hd.indicator D.isOpen_inner.measurableSet).const_mul _),
      integral_const_mul, integral_const_mul, integral_divergence_eq_zero hG hGc,
      integral_indicator D.isOpen_inner.measurableSet]
    ring
  rw [hval] at hlim
  have := hlim.neg.congr' heq
  rwa [show -((q a - q b) * I) = (q b - q a) * I by ring] at this

/-- **Slabs see only the collar**: if `|g − h| ≤ η` on `{|ρ| ≤ 1}`, then
`|slab q ε g − slab q ε h| ≤ η · slab q ε 1`. -/
theorem abs_slab_sub_le (hq : IsSlabProfile q a b) {ε : ℝ} (hε : 0 < ε)
    (h1 : (|a| + |b|) * ε ≤ 1) {g h : E → ℝ} (hg : Continuous g) (hh : Continuous h) {η : ℝ}
    (hgh : ∀ x, |D.ρ x| ≤ 1 → |g x - h x| ≤ η) :
    |D.slab q ε g - D.slab q ε h| ≤ η * D.slab q ε (fun _ => 1) := by
  rw [slab, slab, slab, ← integral_sub (integrable_mul_slabWeight hq hε h1 hg)
    (integrable_mul_slabWeight hq hε h1 hh), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := fun x => g x * D.slabWeight q ε x -
      h x * D.slabWeight q ε x)
    ((integrable_mul_slabWeight hq hε h1 continuous_const).const_mul η)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (slabWeight_nonneg hq hε x), one_mul]
  by_cases hw : D.slabWeight q ε x = 0
  · simp [hw]
  · exact mul_le_mul_of_nonneg_right (hgh x ((abs_le_of_slabWeight_ne_zero hq hε hw).trans h1))
      (slabWeight_nonneg hq hε x)

/-- **Slabs of a continuous function converge**, with a limit independent of the profile up to the
factor `q b − q a`. -/
theorem exists_tendsto_slab {g : E → ℝ} (hg : Continuous g) : ∃ L : ℝ, ∀ (q : ℝ → ℝ) (a b : ℝ),
    IsSlabProfile q a b → Tendsto (fun ε => D.slab q ε g) (𝓝[>] 0) (𝓝 ((q b - q a) * L)) := by
  choose h hh happ using fun n : ℕ => exists_contDiff_abs_sub_le (D.isCompact_abs_le le_rfl)
    hg.continuousOn (η := 1 / ((n : ℝ) + 1)) (by positivity)
  set In : ℕ → ℝ := fun n => ∫ x in D.inner, divergence (fun y => h n y • D.collarField y) x
  set I1 : ℝ := ∫ x in D.inner, divergence (fun y => (fun _ : E => (1 : ℝ)) y • D.collarField y) x
  have key : ∀ (q : ℝ → ℝ) (a b : ℝ), IsSlabProfile q a b →
      ∃ L', Tendsto (fun n => (q b - q a) * In n) atTop (𝓝 L') ∧
      Tendsto (fun ε => D.slab q ε g) (𝓝[>] 0) (𝓝 L') := by
    intro q a b hq
    have h1 := tendsto_slab_of_contDiff (D := D) hq (contDiff_const (c := (1 : ℝ)))
    have hε₁ : (0 : ℝ) < 1 / (|a| + |b| + 1) := by positivity
    refine exists_tendsto_of_approx (M := |(q b - q a) * I1| + 1) (by positivity)
      (fun n => ?_) (fun n => tendsto_slab_of_contDiff hq ((hh n).of_le (by simp)))
    filter_upwards [Ioc_mem_nhdsGT hε₁, h1.eventually (Metric.ball_mem_nhds _ one_pos)]
      with ε hε hε'
    have hε1 : (|a| + |b|) * ε ≤ 1 := by
      have := hε.2
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith [hε.1]
    have hb : D.slab q ε (fun _ => 1) ≤ |(q b - q a) * I1| + 1 := by
      have : dist (D.slab q ε (fun _ => 1)) ((q b - q a) * I1) < 1 := hε'
      rw [Real.dist_eq] at this
      linarith [le_abs_self ((q b - q a) * I1), le_abs_self (D.slab q ε (fun _ => 1) -
        (q b - q a) * I1)]
    refine (abs_slab_sub_le hq hε.1 hε1 hg (hh n).continuous fun x hx => happ n x hx).trans ?_
    rw [div_eq_mul_one_div (|(q b - q a) * I1| + 1), mul_comm (|(q b - q a) * I1| + 1)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  obtain ⟨L₀, hL₀, -⟩ := key _ _ _ isSlabProfile_neg_chi
  have hL₀' : Tendsto In atTop (𝓝 L₀) := by
    simpa [chi_of_nonneg le_rfl, chi_of_le le_rfl] using hL₀
  refine ⟨L₀, fun q a b hq => ?_⟩
  obtain ⟨L', h1, h2⟩ := key q a b hq
  rwa [tendsto_nhds_unique h1 (hL₀'.const_mul (q b - q a))] at h2

/-! ## The surface functional and the surface measure -/

variable (D)

/-- The slab functional `Λ_ε g = ∫ g ‖∇ρ‖ (−χ'(ρ/ε)/ε)` (the profile `−χ`). -/
def surfaceSlab (ε : ℝ) (g : E → ℝ) : ℝ := D.slab (fun s => -chi s) ε g

/-- The exterior slab functional `∫ g ‖∇ρ‖ (−χ'(−ρ/ε)/ε)` (the profile `χ(−·)`). -/
def exteriorSlab (ε : ℝ) (g : E → ℝ) : ℝ := D.slab (fun s => chi (-s)) ε g

/-- The surface functional `Λ g = lim_{ε → 0+} Λ_ε g`. -/
def surfaceFunctional (g : E → ℝ) : ℝ := limUnder (𝓝[>] (0 : ℝ)) fun ε => D.surfaceSlab ε g

variable {D}

/-- `Λ_ε g = ∫ g ‖∇ρ‖ (−χ'(ρ/ε)/ε)`. -/
theorem surfaceSlab_eq (ε : ℝ) (g : E → ℝ) :
    D.surfaceSlab ε g = ∫ x, g x * (‖gradient D.ρ x‖ * (-deriv chi (D.ρ x / ε) / ε)) := by
  have : deriv (fun s => -chi s) = fun s => -deriv chi s := deriv.neg'
  simp only [surfaceSlab, slab, slabWeight, this]

/-- `χ(−·)` is a slab profile on `[0, 1]`. -/
theorem isSlabProfile_chi_neg : IsSlabProfile (fun s => chi (-s)) 0 1 := by
  simpa using isSlabProfile_chi_comp (α := -1) (β := 0) (by norm_num)
    (fun s hs => by
      simp only [neg_mul, one_mul, add_zero, mem_Icc] at hs ⊢; constructor <;> linarith)

/-- **Every slab converges to `(q b − q a) Λ g`** for continuous `g`. -/
theorem tendsto_slab_surfaceFunctional (hq : IsSlabProfile q a b) {g : E → ℝ}
    (hg : Continuous g) :
    Tendsto (fun ε => D.slab q ε g) (𝓝[>] 0) (𝓝 ((q b - q a) * D.surfaceFunctional g)) := by
  obtain ⟨L, hL⟩ := D.exists_tendsto_slab hg
  have h0 : Tendsto (fun ε => D.surfaceSlab ε g) (𝓝[>] 0) (𝓝 L) := by
    simpa [surfaceSlab, chi_of_nonneg le_rfl, chi_of_le le_rfl] using
      hL _ _ _ isSlabProfile_neg_chi
  rw [show D.surfaceFunctional g = L from h0.limUnder_eq]
  exact hL q a b hq

/-- `Λ_ε g → Λ g` for continuous `g`. -/
theorem tendsto_surfaceSlab {g : E → ℝ} (hg : Continuous g) :
    Tendsto (fun ε => D.surfaceSlab ε g) (𝓝[>] 0) (𝓝 (D.surfaceFunctional g)) := by
  simpa [surfaceSlab, chi_of_nonneg le_rfl, chi_of_le le_rfl] using
    tendsto_slab_surfaceFunctional (D := D) isSlabProfile_neg_chi hg

/-- `Λ_ε` is additive on continuous functions for `ε ∈ (0, 1]`. -/
theorem surfaceSlab_add {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {f g : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) : D.surfaceSlab ε (f + g) = D.surfaceSlab ε f + D.surfaceSlab ε g := by
  have h1 : (|(-1 : ℝ)| + |(0 : ℝ)|) * ε ≤ 1 := by simpa using hε1
  simp only [surfaceSlab, slab, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_slabWeight isSlabProfile_neg_chi hε h1 hf)
    (integrable_mul_slabWeight isSlabProfile_neg_chi hε h1 hg)

/-- `Λ_ε` is homogeneous. -/
theorem surfaceSlab_smul (ε c : ℝ) (f : E → ℝ) :
    D.surfaceSlab ε (c • f) = c * D.surfaceSlab ε f := by
  simp only [surfaceSlab, slab, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- `Λ_ε g ≥ 0` for `g ≥ 0`. -/
theorem surfaceSlab_nonneg {ε : ℝ} (hε : 0 < ε) {g : E → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ D.surfaceSlab ε g :=
  integral_nonneg fun x => mul_nonneg (hg x) (slabWeight_nonneg isSlabProfile_neg_chi hε x)

/-- `Λ` is additive on continuous functions. -/
theorem surfaceFunctional_add {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    D.surfaceFunctional (f + g) = D.surfaceFunctional f + D.surfaceFunctional g := by
  refine tendsto_nhds_unique (tendsto_surfaceSlab (hf.add hg)) ?_
  refine ((tendsto_surfaceSlab hf).add (tendsto_surfaceSlab hg)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
  exact (surfaceSlab_add hε.1 hε.2 hf hg).symm

/-- `Λ` is homogeneous on continuous functions. -/
theorem surfaceFunctional_smul (c : ℝ) {f : E → ℝ} (hf : Continuous f) :
    D.surfaceFunctional (c • f) = c * D.surfaceFunctional f := by
  refine tendsto_nhds_unique (tendsto_surfaceSlab (hf.const_smul c)) ?_
  simpa only [surfaceSlab_smul] using (tendsto_surfaceSlab hf).const_mul c

/-- `Λ` is positive. -/
theorem surfaceFunctional_nonneg {g : E → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    0 ≤ D.surfaceFunctional g :=
  ge_of_tendsto (tendsto_surfaceSlab hg) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε using surfaceSlab_nonneg hε hg0)

variable (D)

/-- The surface functional as a positive linear functional on `C_c(ℝᵐ, ℝ)`. -/
def surfaceFunctionalCc : C_c(E, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => D.surfaceFunctional f
      map_add' := fun f g => by
        simp only [CompactlySupportedContinuousMap.coe_add]
        exact surfaceFunctional_add f.continuous g.continuous
      map_smul' := fun c f => by
        simp only [CompactlySupportedContinuousMap.coe_smul, RingHom.id_apply, smul_eq_mul]
        exact surfaceFunctional_smul c f.continuous }
    fun f hf => surfaceFunctional_nonneg f.continuous fun x =>
      CompactlySupportedContinuousMap.le_def.1 hf x

/-- **The surface measure** `σ` of `∂Ω`: the Riesz–Markov–Kakutani measure of `Λ`. -/
def surfaceMeasure : Measure E := RealRMK.rieszMeasure D.surfaceFunctionalCc

variable {D}

/-- `∫ f dσ = Λ f` for `f ∈ C_c`. -/
theorem integral_surfaceMeasure_cc (f : C_c(E, ℝ)) :
    ∫ x, f x ∂D.surfaceMeasure = D.surfaceFunctional f :=
  RealRMK.integral_rieszMeasure D.surfaceFunctionalCc f

/-- `σ` is regular. -/
instance : D.surfaceMeasure.Regular := RealRMK.regular_rieszMeasure _

/-- **`σ` is carried by the boundary**: `σ (∂Ω)ᶜ = 0`. -/
theorem surfaceMeasure_compl_boundary : D.surfaceMeasure D.boundaryᶜ = 0 := by
  rw [D.isClosed_boundary.isOpen_compl.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro K hKb hK
  obtain ⟨f, hf1, hfc, hfs, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK D.isClosed_boundary.isOpen_compl hKb
  set F : C_c(E, ℝ) := ⟨f, hfc⟩
  have hle := RealRMK.rieszMeasure_le_of_eq_one D.surfaceFunctionalCc (f := F)
    (fun x => (hf01 x).1) hK fun x hx => hf1 hx
  refine le_antisymm (hle.trans (le_of_eq ?_)) bot_le
  have hbU : D.boundary ⊆ (tsupport f)ᶜ := fun x hx hxs => hfs hxs hx
  obtain ⟨δ', hδ', -, hsub⟩ := D.exists_abs_le_subset (isClosed_tsupport f).isOpen_compl hbU
  have hzero : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D.surfaceSlab ε F = 0 := by
    filter_upwards [Ioc_mem_nhdsGT hδ'] with ε hε
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    by_cases hw : D.slabWeight (fun s => -chi s) ε x = 0
    · simp [hw]
    have h1 := abs_le_of_slabWeight_ne_zero isSlabProfile_neg_chi hε.1 hw
    norm_num at h1
    have hx : x ∉ tsupport f := hsub (show |D.ρ x| ≤ δ' from h1.trans hε.2)
    show f x * _ = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hΛ : D.surfaceFunctional F = 0 := tendsto_nhds_unique (tendsto_surfaceSlab F.continuous)
    (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
  show ENNReal.ofReal (D.surfaceFunctional F) = 0
  rw [hΛ, ENNReal.ofReal_zero]

/-- `σ`-almost every point lies on the boundary. -/
theorem ae_mem_boundary : ∀ᵐ x ∂D.surfaceMeasure, x ∈ D.boundary :=
  (measure_eq_zero_iff_ae_notMem.1 D.surfaceMeasure_compl_boundary).mono fun _ hx =>
    Set.notMem_compl_iff.1 hx

variable (D) in
/-- A function continuous on the boundary is integrable for the surface measure. -/
theorem integrable_of_continuousOn {V : Type*} [NormedAddCommGroup V] {g : E → V}
    (hg : ContinuousOn g D.boundary) : Integrable g D.surfaceMeasure := by
  rw [← Measure.restrict_eq_self_of_ae_mem D.ae_mem_boundary]
  exact hg.integrableOn_compact D.isCompact_boundary

/-- A function continuous on the boundary is `σ`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_of_continuousOn {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] {g : E → Z} (hg : ContinuousOn g D.boundary) :
    AEStronglyMeasurable g D.surfaceMeasure := by
  rw [← Measure.restrict_eq_self_of_ae_mem D.ae_mem_boundary]
  exact hg.aestronglyMeasurable D.isClosed_boundary.measurableSet

/-- **`σ` is finite.** -/
instance : IsFiniteMeasure D.surfaceMeasure := by
  refine ⟨(measure_mono (Set.union_compl_self D.boundary).symm.le |>.trans
    (measure_union_le _ _)).trans_lt ?_⟩
  rw [D.surfaceMeasure_compl_boundary, add_zero]
  exact D.isCompact_boundary.measure_lt_top

/-- **The slab representation of `σ`**: for every continuous `g` and every slab profile,
`slab q ε g → (q b − q a) ∫ g dσ` (only the values of `g` near `∂Ω` matter). -/
theorem tendsto_slab_integral (hq : IsSlabProfile q a b) {g : E → ℝ} (hg : Continuous g) :
    Tendsto (fun ε => D.slab q ε g) (𝓝[>] 0)
      (𝓝 ((q b - q a) * ∫ x, g x ∂D.surfaceMeasure)) := by
  have hcs : HasCompactSupport fun x => g x * D.collarCutoff x :=
    D.hasCompactSupport_collarCutoff.mul_left
  set G : C_c(E, ℝ) := ⟨⟨fun x => g x * D.collarCutoff x,
    hg.mul D.contDiff_collarCutoff.continuous⟩, hcs⟩
  have hδ := D.collarRadius_pos
  have hint : ∫ x, g x ∂D.surfaceMeasure = D.surfaceFunctional G := by
    rw [← integral_surfaceMeasure_cc G]
    refine integral_congr_ae (D.ae_mem_boundary.mono fun x hx => ?_)
    have : D.collarCutoff x = 1 := D.collarCutoff_eq_one (by
      rw [show D.ρ x = 0 from hx, abs_zero]; positivity)
    simp [G, this]
  rw [hint]
  refine (tendsto_slab_surfaceFunctional hq G.continuous).congr' ?_
  have hε₀ : 0 < D.collarRadius / 2 / (|a| + |b| + 1) := by positivity
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  refine slab_congr fun x hw => ?_
  have h1 := abs_le_of_slabWeight_ne_zero hq hε.1 hw
  have h2 : (|a| + |b|) * ε ≤ D.collarRadius / 2 := by
    have := hε.2
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [hε.1, abs_nonneg a, abs_nonneg b]
  simp [G, D.collarCutoff_eq_one (h1.trans h2)]

/-- The slab representation for `g` continuous only on a closed `T ⊇ ∂Ω` containing the slabs. -/
theorem tendsto_slab_integral_of_continuousOn (hq : IsSlabProfile q a b) {T : Set E}
    (hT : IsClosed T) (hbT : D.boundary ⊆ T) {g : E → ℝ} (hg : ContinuousOn g T)
    (hsupp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, D.slabWeight q ε x ≠ 0 → x ∈ T) :
    Tendsto (fun ε => D.slab q ε g) (𝓝[>] 0)
      (𝓝 ((q b - q a) * ∫ x, g x ∂D.surfaceMeasure)) := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hT ⟨T.domRestrict g, hg.domRestrict⟩
  have hGT : ∀ x ∈ T, G x = g x := fun x hx => by
    simpa using congrArg (fun F : C(T, ℝ) => F ⟨x, hx⟩) hG
  have hint : ∫ x, g x ∂D.surfaceMeasure = ∫ x, G x ∂D.surfaceMeasure :=
    integral_congr_ae (D.ae_mem_boundary.mono fun x hx => (hGT x (hbT hx)).symm)
  rw [hint]
  refine (tendsto_slab_integral hq G.continuous).congr' ?_
  filter_upwards [hsupp] with ε hε
  exact slab_congr fun x hw => hGT x (hε x hw)

/-- The slab representation for `g` continuous on an open `U ⊇ ∂Ω`. -/
theorem tendsto_slab_integral_of_continuousOn_isOpen (hq : IsSlabProfile q a b) {U : Set E}
    (hU : IsOpen U) (hbU : D.boundary ⊆ U) {g : E → ℝ} (hg : ContinuousOn g U) :
    Tendsto (fun ε => D.slab q ε g) (𝓝[>] 0)
      (𝓝 ((q b - q a) * ∫ x, g x ∂D.surfaceMeasure)) := by
  obtain ⟨δ', hδ', -, hsub⟩ := D.exists_abs_le_subset hU hbU
  refine tendsto_slab_integral_of_continuousOn hq
    (isClosed_le (continuous_abs.comp D.continuous) continuous_const)
    (fun x (hx : D.ρ x = 0) => show |D.ρ x| ≤ δ' by rw [hx, abs_zero]; exact hδ'.le)
    (hg.mono hsub) ?_
  have hε₀ : 0 < δ' / (|a| + |b| + 1) := by positivity
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε x hw
  have h1 := abs_le_of_slabWeight_ne_zero hq hε.1 hw
  show |D.ρ x| ≤ δ'
  have := hε.2
  rw [le_div_iff₀ (by positivity)] at this
  nlinarith [hε.1, abs_nonneg a, abs_nonneg b]

/-- **`Λ_ε g → ∫ g dσ`** for continuous `g`. -/
theorem tendsto_surfaceSlab_integral {g : E → ℝ} (hg : Continuous g) :
    Tendsto (fun ε => D.surfaceSlab ε g) (𝓝[>] 0) (𝓝 (∫ x, g x ∂D.surfaceMeasure)) := by
  simpa [surfaceSlab, chi_of_nonneg le_rfl, chi_of_le le_rfl] using
    tendsto_slab_integral (D := D) isSlabProfile_neg_chi hg

/-- **The exterior slabs give the same measure**: `∫ g ‖∇ρ‖ (−χ'(−ρ/ε)/ε) → ∫ g dσ`. -/
theorem tendsto_exteriorSlab_integral {g : E → ℝ} (hg : Continuous g) :
    Tendsto (fun ε => D.exteriorSlab ε g) (𝓝[>] 0) (𝓝 (∫ x, g x ∂D.surfaceMeasure)) := by
  simpa [exteriorSlab, chi_of_nonneg le_rfl, chi_of_le (le_refl (-1 : ℝ))] using
    tendsto_slab_integral (D := D) isSlabProfile_chi_neg hg

/-! ## The divergence theorem -/

/-- Cutoffs `φ_ε` with `|φ_ε| ≤ 1`, `φ_ε = 0` off `S` and `φ_ε → 1` on `S`:
`∫ φ_ε f → ∫_S f` for `f` integrable on `S`. -/
theorem tendsto_integral_cutoff_mul {S : Set E} {f : E → ℝ} (hf : IntegrableOn f S)
    {φ : ℝ → E → ℝ} (hφm : ∀ ε, Continuous (φ ε)) (hφb : ∀ ε x, |φ ε x| ≤ 1)
    (hφ0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∉ S, φ ε x = 0)
    (hφ1 : ∀ x ∈ S, ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ ε x = 1) (hS : MeasurableSet S) :
    Tendsto (fun ε => ∫ x, φ ε x * f x) (𝓝[>] 0) (𝓝 (∫ x in S, f x)) := by
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ x in S, φ ε x * f x = ∫ x, φ ε x * f x := by
    filter_upwards [hφ0] with ε hε
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hε x hx, zero_mul]
  refine Tendsto.congr' heq ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |f x|)
    (Eventually.of_forall fun ε => (hφm ε).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_) hf.abs ?_
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hφb ε x)
  · filter_upwards [ae_restrict_mem hS] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hφ1 x hx] with ε hε
    rw [hε, one_mul]

/-- **The divergence theorem on `Ω⁺` up to the boundary**: for `F` of class `C¹` on `Ω⁺`,
continuous on `{ρ ≤ 0}`, with `div F` integrable on `Ω⁺`, `∫_{Ω⁺} div F = ∫ ⟪F, ν⟫ dσ`. -/
theorem integral_divergence_inner_of_continuousOn {F : E → E} (hF : ContDiffOn ℝ 1 F D.inner)
    (hFc : ContinuousOn F {x | D.ρ x ≤ 0}) (hint : IntegrableOn (divergence F) D.inner) :
    ∫ x in D.inner, divergence F x = ∫ ζ, ⟪F ζ, D.normal ζ⟫_ℝ ∂D.surfaceMeasure := by
  set q : ℝ → ℝ := fun s => chi (1 * s + 1)
  have hqd : ContDiff ℝ 1 q := (contDiff_chi.of_le (by simp)).comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hp : IsSlabProfile (fun s => -q s) (-2) (-1) :=
    isSlabProfile_neg_chi_comp one_pos fun s hs => by
      simp only [one_mul, mem_Icc] at hs ⊢; constructor <;> linarith
  set φ : ℝ → E → ℝ := fun ε x => q (D.ρ x / ε)
  -- the cutoffs live in `{ρ ≤ −ε}`
  have hφ0 : ∀ ε, 0 < ε → ∀ x, -ε < D.ρ x → φ ε x = 0 := fun ε hε x hx =>
    chi_of_nonneg (by
      have : -1 < D.ρ x / ε := by rw [lt_div_iff₀ hε]; linarith
      linarith)
  have hts : ∀ ε, 0 < ε → tsupport (φ ε) ⊆ {x | D.ρ x ≤ -ε} := fun ε hε =>
    tsupport_subset_of_eq_zero (isClosed_le D.continuous continuous_const)
      fun x hx => hφ0 ε hε x (not_le.1 hx)
  have hid : ∀ ε, 0 < ε →
      ∫ x, φ ε x * divergence F x = D.slab (fun s => -q s) ε fun x => ⟪F x, D.normal x⟫_ℝ := by
    intro ε hε
    have hsub : tsupport (φ ε) ⊆ D.inner := (hts ε hε).trans fun x (hx : D.ρ x ≤ -ε) =>
      show D.ρ x < 0 by linarith
    have hcs : HasCompactSupport (φ ε) :=
      (D.isCompact_le (by linarith : -ε ≤ 1)).of_isClosed_subset (isClosed_tsupport _) (hts ε hε)
    rw [integral_mul_divergence_eq_neg D.isOpen_inner hF (contDiff_comp_div hqd ε) hsub
      (Or.inl hcs), slab_neg_profile, slab]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact inner_gradient_comp_div F (hqd.differentiable one_ne_zero) ε x
  -- the left side tends to `∫_{Ω⁺} div F`
  have hL : Tendsto (fun ε => ∫ x, φ ε x * divergence F x) (𝓝[>] 0)
      (𝓝 (∫ x in D.inner, divergence F x)) := by
    refine tendsto_integral_cutoff_mul hint
      (fun ε => hqd.continuous.comp (D.continuous.div_const ε))
      (fun ε x => by rw [abs_of_nonneg (chi_mem_Icc _).1]; exact (chi_mem_Icc _).2)
      ?_ (fun x hx => ?_) D.isOpen_inner.measurableSet
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x hx
      exact hφ0 ε hε x (by have : 0 ≤ D.ρ x := not_lt.1 hx; linarith)
    · have ht : Tendsto (fun ε : ℝ => D.ρ x / ε) (𝓝[>] 0) atBot := by
        simpa only [div_eq_mul_inv] using
          tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (show D.ρ x < 0 from hx)
      filter_upwards [ht.eventually (eventually_le_atBot (-2))] with ε hε
      exact chi_of_le (by linarith)
  -- the right side tends to `∫ ⟪F, ν⟫ dσ`
  obtain ⟨c, hc, hcol⟩ := D.exists_le_norm_gradient_of_collar
  have hδ := D.collarRadius_pos
  set T : Set E := {x | -D.collarRadius ≤ D.ρ x ∧ D.ρ x ≤ 0}
  have hT : IsClosed T := (isClosed_le continuous_const D.continuous).inter
    (isClosed_le D.continuous continuous_const)
  have hR : Tendsto (fun ε => D.slab (fun s => -q s) ε fun x => ⟪F x, D.normal x⟫_ℝ) (𝓝[>] 0)
      (𝓝 (((-q (-1)) - (-q (-2))) * ∫ ζ, ⟪F ζ, D.normal ζ⟫_ℝ ∂D.surfaceMeasure)) := by
    refine tendsto_slab_integral_of_continuousOn hp hT
      (fun x (hx : D.ρ x = 0) => ⟨by rw [hx]; linarith, hx.le⟩) ?_ ?_
    · refine (hFc.mono fun x (hx : x ∈ T) => hx.2).inner (D.continuousOn_normal.mono fun x hx => ?_)
      exact D.gradient_ne_zero_of_collar (abs_le.2 ⟨hx.1, hx.2.trans hδ.le⟩)
    · filter_upwards [Ioc_mem_nhdsGT (half_pos hδ)] with ε hε x hw
      have h := mem_Icc_of_slabWeight_ne_zero hp hw
      have h1 := h.1
      have h2 := h.2
      rw [le_div_iff₀ hε.1] at h1
      rw [div_le_iff₀ hε.1] at h2
      exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hR' := hR.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε using (hid ε hε).symm)
  have hq1 : -q (-1) - -q (-2) = 1 := by
    simp only [q, one_mul]
    rw [show (-1 : ℝ) + 1 = 0 by norm_num, show (-2 : ℝ) + 1 = -1 by norm_num,
      chi_of_nonneg le_rfl, chi_of_le le_rfl]
    norm_num
  rw [hq1, one_mul] at hR'
  exact tendsto_nhds_unique hL hR'

/-- **The divergence theorem on `Ω⁻` up to the boundary**: for `F` of compact support, of class
`C¹` on `Ω⁻`, continuous on `{ρ ≥ 0}`, with `div F` integrable on `Ω⁻`,
`∫_{Ω⁻} div F = −∫ ⟪F, ν⟫ dσ`. -/
theorem integral_divergence_outer_of_continuousOn {F : E → E} (hF : ContDiffOn ℝ 1 F D.outer)
    (hFc : ContinuousOn F {x | 0 ≤ D.ρ x}) (hcs : HasCompactSupport F)
    (hint : IntegrableOn (divergence F) D.outer) :
    ∫ x in D.outer, divergence F x = -∫ ζ, ⟪F ζ, D.normal ζ⟫_ℝ ∂D.surfaceMeasure := by
  set q : ℝ → ℝ := fun s => chi (-1 * s + 1)
  have hq : IsSlabProfile q 1 2 :=
    isSlabProfile_chi_comp (by norm_num) fun s hs => by
      simp only [neg_mul, one_mul, mem_Icc] at hs ⊢; constructor <;> linarith
  set φ : ℝ → E → ℝ := fun ε x => q (D.ρ x / ε)
  -- the cutoffs live in `{ρ ≥ ε}`
  have hφ0 : ∀ ε, 0 < ε → ∀ x, D.ρ x < ε → φ ε x = 0 := fun ε hε x hx =>
    chi_of_nonneg (by
      have : D.ρ x / ε < 1 := by rw [div_lt_iff₀ hε]; linarith
      linarith)
  have hts : ∀ ε, 0 < ε → tsupport (φ ε) ⊆ {x | ε ≤ D.ρ x} := fun ε hε =>
    tsupport_subset_of_eq_zero (isClosed_le continuous_const D.continuous)
      fun x hx => hφ0 ε hε x (not_le.1 hx)
  have hid : ∀ ε, 0 < ε →
      ∫ x, φ ε x * divergence F x = -D.slab q ε fun x => ⟪F x, D.normal x⟫_ℝ := by
    intro ε hε
    have hsub : tsupport (φ ε) ⊆ D.outer := (hts ε hε).trans fun x (hx : ε ≤ D.ρ x) =>
      show 0 < D.ρ x by linarith
    rw [integral_mul_divergence_eq_neg D.isOpen_outer hF (contDiff_comp_div hq.contDiff ε) hsub
      (Or.inr hcs), slab]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact inner_gradient_comp_div F hq.differentiable ε x
  -- the left side tends to `∫_{Ω⁻} div F`
  have hL : Tendsto (fun ε => ∫ x, φ ε x * divergence F x) (𝓝[>] 0)
      (𝓝 (∫ x in D.outer, divergence F x)) := by
    refine tendsto_integral_cutoff_mul hint
      (fun ε => hq.differentiable.continuous.comp (D.continuous.div_const ε))
      (fun ε x => by rw [abs_of_nonneg (chi_mem_Icc _).1]; exact (chi_mem_Icc _).2)
      ?_ (fun x hx => ?_) D.isOpen_outer.measurableSet
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x hx
      exact hφ0 ε hε x (by have : D.ρ x ≤ 0 := not_lt.1 hx; linarith)
    · have ht : Tendsto (fun ε : ℝ => D.ρ x / ε) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv] using
          tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < D.ρ x from hx)
      filter_upwards [ht.eventually (eventually_ge_atTop 2)] with ε hε
      exact chi_of_le (by linarith)
  -- the right side tends to `−∫ ⟪F, ν⟫ dσ`
  have hδ := D.collarRadius_pos
  set T : Set E := {x | 0 ≤ D.ρ x ∧ D.ρ x ≤ D.collarRadius}
  have hT : IsClosed T := (isClosed_le continuous_const D.continuous).inter
    (isClosed_le D.continuous continuous_const)
  have hR : Tendsto (fun ε => D.slab q ε fun x => ⟪F x, D.normal x⟫_ℝ) (𝓝[>] 0)
      (𝓝 ((q 2 - q 1) * ∫ ζ, ⟪F ζ, D.normal ζ⟫_ℝ ∂D.surfaceMeasure)) := by
    refine tendsto_slab_integral_of_continuousOn hq hT
      (fun x (hx : D.ρ x = 0) => ⟨hx.ge, by rw [hx]; exact hδ.le⟩) ?_ ?_
    · refine (hFc.mono fun x (hx : x ∈ T) => hx.1).inner (D.continuousOn_normal.mono fun x hx => ?_)
      exact D.gradient_ne_zero_of_collar (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
    · filter_upwards [Ioc_mem_nhdsGT (half_pos hδ)] with ε hε x hw
      have h := mem_Icc_of_slabWeight_ne_zero hq hw
      have h1 := h.1
      have h2 := h.2
      rw [le_div_iff₀ hε.1] at h1
      rw [div_le_iff₀ hε.1] at h2
      exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hR' := hR.neg.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε using (hid ε hε).symm)
  have hq1 : q 2 - q 1 = 1 := by
    simp only [q]
    rw [show -1 * (2 : ℝ) + 1 = -1 by norm_num, show -1 * (1 : ℝ) + 1 = 0 by norm_num,
      chi_of_nonneg le_rfl, chi_of_le le_rfl]
    norm_num
  rw [hq1, one_mul] at hR'
  exact tendsto_nhds_unique hL hR'

/-- **The divergence theorem on `Ω⁺`**: for `F` of class `C¹` with compact support,
`∫_{Ω⁺} div F = ∫ ⟪F, ν⟫ dσ`. -/
theorem integral_divergence_inner {F : E → E} (hF : ContDiff ℝ 1 F) (hcs : HasCompactSupport F) :
    ∫ x in D.inner, divergence F x = ∫ ζ, ⟪F ζ, D.normal ζ⟫_ℝ ∂D.surfaceMeasure :=
  integral_divergence_inner_of_continuousOn hF.contDiffOn hF.continuous.continuousOn
    (integrable_divergence hF hcs).integrableOn

/-- **The divergence theorem on `Ω⁻`**: for `F` of class `C¹` with compact support,
`∫_{Ω⁻} div F = −∫ ⟪F, ν⟫ dσ`. -/
theorem integral_divergence_outer {F : E → E} (hF : ContDiff ℝ 1 F) (hcs : HasCompactSupport F) :
    ∫ x in D.outer, divergence F x = -∫ ζ, ⟪F ζ, D.normal ζ⟫_ℝ ∂D.surfaceMeasure :=
  integral_divergence_outer_of_continuousOn hF.contDiffOn hF.continuous.continuousOn hcs
    (integrable_divergence hF hcs).integrableOn

end SmoothDomain

end ClassicalAnalysis
