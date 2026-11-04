/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.QuaternionExtendedMonogenic
public import Mathlib.Analysis.Complex.Tietze

/-!
# Areolar derivatives through mollification

[BraMor, §2]: for `f` continuous on an open `Ω ⊆ ℝ⁴` with a continuous areolar `D`-derivative `g`
(`IsQuaternionAreolarDerivative`),

* Stokes' formula `∫_{∂I} h dσ f = ∫_I h g dx⁴` holds on every box `I ⊆ Ω` for `h ∈ C₁(Ω)` right
  monogenic [BraMor, Lemma 2.1] (`quaternionBoxFluxMul_eq_integral_of_areolar`);
* the Cauchy–Pompeiu formula `f(x) = ∫_{∂I} g₁(u − x) dσ_u f(u) − ∫_I g₁(u − x) g(u) du⁴` holds for
  `x` inside a box `I ⊆ Ω` [BraMor, Proposition 2.5]
  (`eq_quaternionBoxFluxMul_kernel_sub_integral_of_areolar`), and for `f` of class `C¹` on `ℝ⁴`
  with `g = Df` (`eq_quaternionBoxFluxMul_kernel_sub_integral`);
* `g` is the distributional `D`-derivative of `f`, `∫ φ g = −∫ (φD) f` for every smooth `φ` with
  compact support in `Ω` [BraMor, Proposition 2.6] (`integral_mul_eq_neg_of_areolar`).

## The argument

Around a compact `T ⊆ Ω`, `f` and `g` extend continuously from `K = cthickening 2c T ⊆ Ω` to
`F` and `G` (Tietze), and the mollifications `u_k = φ_k ⋆ F`, `v_k = φ_k ⋆ G` by bumps of radius
`c/(k + 2)` are smooth, with `∫_{∂J} dσ u_k = ∫ φ_k(t) ∫_{∂(J − t)} dσ f dt = ∫ φ_k(t) ∫_{J − t} g dt
= ∫_J v_k` for the boxes `J` in `U = thickening c T` (`quaternionBoxFlux_convolution`), so
`D u_k = v_k` on `U` by Lebesgue's differentiation theorem
(`exists_quaternion_areolar_mollification`). The three statements hold for `u_k`, and pass to the
limit by dominated convergence: `u_k → f` and `v_k → g` pointwise on `U`, bounded there. For `u_k`,
Lemma 2.1 and Proposition 2.6 are Stokes' theorem on a box; the Cauchy–Pompeiu formula on a box
splits `u = ψu + (1 − ψ)u` with a bump `ψ` equal to `1` near `x`: `ψu(x) = −∫ g₁(y − x) D(ψu)` by
the formula on a ball, and `(1 − ψ)u` has Stokes' formula against `g₁(· − x)` smoothed near `x`.

[BraMor] proves Lemma 2.1 by bisecting the box, after Goursat; Proposition 2.5 by tiling `I`
minus a small cube about `x` with boxes, Lemma 2.1 on each; and Proposition 2.6 from
Proposition 2.5 through the Newtonian potentials of `f` and `g`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Convolution

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

/-! ## Fluxes of mollified functions -/

section Convolution

variable {ψ : EuclideanPoint 4 → ℝ} {F : EuclideanPoint 4 → ℍ}

/-- An integral of `ψ ⋆ F` over a compact set mapped continuously into `ℝ⁴` is `ψ` integrated
against the integrals of the translates of `F`. -/
theorem setIntegral_convolution_comp (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hF : Continuous F) {m : ℕ} {e : (Fin m → ℝ) → EuclideanPoint 4} (he : Continuous e)
    {s : Set (Fin m → ℝ)} (hs : IsCompact s) :
    ∫ x in s, (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) (e x) =
      ∫ t, ψ t • ∫ x in s, F (e x - t) := by
  simp_rw [convolution_lsmul]
  have hcont : Continuous (Function.uncurry fun (x : Fin m → ℝ) (t : EuclideanPoint 4) =>
      ψ t • F (e x - t)) := by fun_prop
  have hint : Integrable (Function.uncurry fun (x : Fin m → ℝ) (t : EuclideanPoint 4) =>
      ψ t • F (e x - t)) ((volume.restrict s).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanPoint 4))),
      Measure.prod_restrict]
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := s ×ˢ tsupport ψ)
      (hcont.continuousOn.integrableOn_compact (hs.prod hψs))
      (hs.measurableSet.prod MeasurableSet.univ) ?_
    rintro ⟨x, t⟩ ⟨⟨hx, -⟩, hn⟩
    have ht : t ∉ tsupport ψ := fun ht => hn ⟨hx, ht⟩
    simp [image_eq_zero_of_notMem_tsupport ht]
  rw [integral_integral_swap hint]
  simp_rw [integral_smul]

/-- A translated box integral is the integral over the translated box. -/
theorem setIntegral_Icc_sub (G : EuclideanPoint 4 → ℍ) (a b t : EuclideanPoint 4) :
    ∫ y in Icc a b, G (y - t) = ∫ y in Icc (a - t) (b - t), G y := by
  have := (measurePreserving_sub_right volume t).setIntegral_preimage_emb
    (measurableEmbedding_subRight t) G (Icc (a - t) (b - t))
  rw [preimage_sub_const_Icc, sub_add_cancel, sub_add_cancel] at this
  exact this

/-- A translated face integral is the face integral of the translated box. -/
theorem integral_quaternion_face_sub (G : EuclideanPoint 4 → ℍ) (i : Fin 4) (c : ℝ)
    (a' b' : Fin 3 → ℝ) (t : EuclideanPoint 4) :
    ∫ x in Icc a' b', G (Fin.insertNth (α := fun _ => ℝ) i c x - t) =
      ∫ x in Icc (a' - t ∘ i.succAbove) (b' - t ∘ i.succAbove), G (i.insertNth (c - t i) x) := by
  have hins : ∀ x : Fin 3 → ℝ,
      Fin.insertNth (α := fun _ => ℝ) i c x - t = i.insertNth (c - t i) (x - t ∘ i.succAbove) :=
    fun x => by
      funext j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp
  simp_rw [hins]
  have := (measurePreserving_sub_right volume (t ∘ i.succAbove)).setIntegral_preimage_emb
    (measurableEmbedding_subRight _) (fun x => G (i.insertNth (c - t i) x))
    (Icc (a' - t ∘ i.succAbove) (b' - t ∘ i.succAbove))
  rw [preimage_sub_const_Icc, sub_add_cancel, sub_add_cancel] at this
  exact this

/-- `∫_{∂I} dσ f = ∑ᵢ eᵢ (∫_{bᵢ-face} f − ∫_{aᵢ-face} f)` for `f` continuous on the box. -/
theorem quaternionBoxFlux_eq_sum {a b : EuclideanPoint 4} (hab : a ≤ b) {f : EuclideanPoint 4 → ℍ}
    (hf : ContinuousOn f (Icc a b)) :
    quaternionBoxFlux a b f = ∑ i, quaternionUnit i *
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (b i) x)) -
        ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (a i) x)) := by
  simp only [quaternionBoxFlux, quaternionBoxFluxMul, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub]
  congr 1
  · exact (ContinuousLinearMap.mul ℝ ℍ (quaternionUnit i)).integral_comp_comm
      (integrableOn_quaternion_face hf i ⟨hab i, le_rfl⟩)
  · exact (ContinuousLinearMap.mul ℝ ℍ (quaternionUnit i)).integral_comp_comm
      (integrableOn_quaternion_face hf i ⟨le_rfl, hab i⟩)

/-- **The flux of a mollified function** is the mollifier integrated against the fluxes through
the translated boxes. -/
theorem quaternionBoxFlux_convolution (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hF : Continuous F) {a b : EuclideanPoint 4} (hab : a ≤ b) :
    quaternionBoxFlux a b (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) =
      ∫ t, ψ t • quaternionBoxFlux (a - t) (b - t) F := by
  have hc : Continuous (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) :=
    hψs.continuous_convolution_left _ hψ hF.locallyIntegrable
  have hI : ∀ (i : Fin 4) c, Integrable fun t => ψ t •
      ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (Fin.insertNth (α := fun _ => ℝ) i c x - t) :=
    fun i c => (hψ.smul (continuous_parametric_integral_of_continuous
      (by fun_prop : Continuous fun p : EuclideanPoint 4 × (Fin 3 → ℝ) =>
        F (Fin.insertNth (α := fun _ => ℝ) i c p.2 - p.1)) isCompact_Icc)).integrable_of_hasCompactSupport
      hψs.smul_right
  have hsub : ∀ t, quaternionBoxFlux (a - t) (b - t) F = ∑ i, quaternionUnit i *
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          F (Fin.insertNth (α := fun _ => ℝ) i (b i) x - t)) -
        ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          F (Fin.insertNth (α := fun _ => ℝ) i (a i) x - t)) := fun t => by
    rw [quaternionBoxFlux_eq_sum (sub_le_sub_right hab t) hF.continuousOn]
    simp only [integral_quaternion_face_sub]
    rfl
  have hface : ∀ (i : Fin 4) (c : ℝ),
      ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) (i.insertNth c x) =
      ∫ t, ψ t • ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        F (Fin.insertNth (α := fun _ => ℝ) i c x - t) := fun i c =>
    setIntegral_convolution_comp hψ hψs hF (by fun_prop) isCompact_Icc
  rw [quaternionBoxFlux_eq_sum hab hc.continuousOn]
  simp only [hsub, hface]
  simp_rw [Finset.smul_sum, ← mul_smul_comm, smul_sub]
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_sub (hI i _) (hI i _)]
    exact ((ContinuousLinearMap.mul ℝ ℍ (quaternionUnit i)).integral_comp_comm
      ((hI i _).sub (hI i _))).symm
  · exact (ContinuousLinearMap.mul ℝ ℍ (quaternionUnit i)).integrable_comp ((hI i _).sub (hI i _))

/-- The integral of `ψ ⋆ G` over a box is `ψ` integrated against the integrals of `G` over the
translated boxes. -/
theorem setIntegral_Icc_convolution (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    {G : EuclideanPoint 4 → ℍ} (hG : Continuous G) (a b : EuclideanPoint 4) :
    ∫ y in Icc a b, (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) y =
      ∫ t, ψ t • ∫ y in Icc (a - t) (b - t), G y := by
  rw [setIntegral_convolution_comp (e := fun y => y) hψ hψs hG continuous_id isCompact_Icc]
  simp_rw [setIntegral_Icc_sub]

end Convolution

/-- The flux depends only on the values of `f` on the box. -/
theorem quaternionBoxFluxMul_congr_right {a b : EuclideanPoint 4} {h f f' : EuclideanPoint 4 → ℍ}
    (hab : a ≤ b) (hf : ∀ u ∈ Icc a b, f u = f' u) :
    quaternionBoxFluxMul a b h f = quaternionBoxFluxMul a b h f' := by
  unfold quaternionBoxFluxMul
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1 <;> refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  · rw [hf _ (insertNth_mem_Icc i ⟨hab i, le_rfl⟩ hz)]
  · rw [hf _ (insertNth_mem_Icc i ⟨le_rfl, hab i⟩ hz)]

/-- `Df` is continuous for `f` of class `C¹`. -/
theorem continuous_quaternionDirac {f : EuclideanPoint 4 → ℍ} (hf : ContDiff ℝ 1 f) :
    Continuous (quaternionDirac f) := by
  have hd := hf.continuous_fderiv one_ne_zero
  exact (continuous_finsetSum _ fun i _ => continuous_const.mul (hd.clm_apply continuous_const)).congr
    fun x => (quaternionDirac_eq_sum x).symm

/-- `fD` is continuous for `f` of class `C¹`. -/
theorem continuous_quaternionRightDirac {f : EuclideanPoint 4 → ℍ} (hf : ContDiff ℝ 1 f) :
    Continuous (quaternionRightDirac f) := by
  have hd := hf.continuous_fderiv one_ne_zero
  exact (continuous_finsetSum _ fun i _ => (hd.clm_apply continuous_const).mul continuous_const).congr
    fun x => (quaternionRightDirac_eq_sum x).symm

/-! ## Mollification -/

/-- **Mollifying an areolar derivative** [BraMor, §2]: around a compact `T ⊆ Ω`, `f` continuous with
a continuous areolar `D`-derivative `g` in `Ω` is, on an open `U` with `T ⊆ U ⊆ Ω`, the pointwise
limit of smooth `u_k` whose `D`-derivatives `v_k` are continuous and tend to `g` there, all bounded on
`U` by one constant. -/
theorem exists_quaternion_areolar_mollification {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hfg : IsQuaternionAreolarDerivative f g Ω) {T : Set (EuclideanPoint 4)} (hT : IsCompact T)
    (hTΩ : T ⊆ Ω) :
    ∃ U, IsOpen U ∧ T ⊆ U ∧ U ⊆ Ω ∧ ∃ (u v : ℕ → EuclideanPoint 4 → ℍ) (M : ℝ),
      (∀ k, ContDiff ℝ ∞ (u k)) ∧ (∀ k, Continuous (v k)) ∧
      (∀ k, EqOn (quaternionDirac (u k)) (v k) U) ∧
      (∀ k, ∀ x ∈ U, ‖u k x‖ ≤ M ∧ ‖v k x‖ ≤ M) ∧
      (∀ x ∈ U, Tendsto (fun k => u k x) atTop (𝓝 (f x))) ∧
      ∀ x ∈ U, Tendsto (fun k => v k x) atTop (𝓝 (g x)) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hT.exists_cthickening_subset_open hΩ hTΩ
  set c := δ / 2 with hc
  have hc0 : 0 < c := by positivity
  set K := cthickening (2 * c) T with hKdef
  have hKΩ : K ⊆ Ω := by
    rw [hKdef, hc, mul_div_cancel₀ _ two_ne_zero]; exact hδΩ
  have hKc : IsCompact K := hT.cthickening
  -- continuous extensions from `K`
  obtain ⟨F, hFK⟩ := ContinuousMap.exists_restrict_eq isClosed_cthickening
    (⟨K.domRestrict f, (hf.mono hKΩ).domRestrict⟩ : C(K, ℍ))
  obtain ⟨G, hGK⟩ := ContinuousMap.exists_restrict_eq isClosed_cthickening
    (⟨K.domRestrict g, (hg.mono hKΩ).domRestrict⟩ : C(K, ℍ))
  have hFf : ∀ x ∈ K, F x = f x := fun x hx => by
    exact congrArg (fun φ : C(K, ℍ) => φ ⟨x, hx⟩) hFK
  have hGg : ∀ x ∈ K, G x = g x := fun x hx => by
    exact congrArg (fun φ : C(K, ℍ) => φ ⟨x, hx⟩) hGK
  obtain ⟨Cf, hCf⟩ := hKc.exists_bound_of_continuousOn (hf.mono hKΩ)
  obtain ⟨Cg, hCg⟩ := hKc.exists_bound_of_continuousOn (hg.mono hKΩ)
  set U := thickening c T
  have hnear : ∀ x ∈ U, ∀ y, dist y x < c → y ∈ K := fun x hx y hy => by
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
    exact thickening_subset_cthickening _ _
      (mem_thickening_iff.2 ⟨z, hz, by linarith [dist_triangle y x z]⟩)
  have hUK : U ⊆ K := fun x hx => hnear x hx x (by simp [hc0])
  -- the mollifiers
  let φ : ℕ → ContDiffBump (0 : EuclideanPoint 4) := fun k =>
    ⟨c / (k + 2) / 2, c / (k + 2), by positivity, half_lt_self (by positivity)⟩
  have hrk : ∀ k, (φ k).rOut < c := fun k =>
    div_lt_self hc0 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hφ0 : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := by
    show Tendsto (fun k : ℕ => c / ((k : ℝ) + 2)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  set u : ℕ → EuclideanPoint 4 → ℍ := fun k =>
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  set v : ℕ → EuclideanPoint 4 → ℍ := fun k =>
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G
  have hus : ∀ k, ContDiff ℝ ∞ (u k) := fun k =>
    (φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed
      F.continuous.locallyIntegrable
  have hvc : ∀ k, Continuous (v k) := fun k =>
    ((φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed
      (n := 0) G.continuous.locallyIntegrable).continuous
  -- a bound near a point of `U`
  have hbound : ∀ (H : C(EuclideanPoint 4, ℍ)) (h : EuclideanPoint 4 → ℍ) (C : ℝ),
      (∀ x ∈ K, H x = h x) → (∀ x ∈ K, ‖h x‖ ≤ C) → ∀ k, ∀ x ∈ U,
        ‖((φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) x‖ ≤ 3 * C :=
    fun H h C hH hC k x hx => by
      have hxK := hUK hx
      have hd := (φ k).dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := 2 * C)
        H.continuous.aestronglyMeasurable fun y hy => by
          have hyK := hnear x hx y ((mem_ball.1 hy).trans (hrk k))
          rw [hH y hyK, hH x hxK, dist_eq_norm]
          linarith [norm_sub_le (h y) (h x), hC y hyK, hC x hxK]
      have := norm_le_of_mem_closedBall (mem_closedBall.2 hd)
      rw [hH x hxK] at this
      linarith [hC x hxK]
  refine ⟨U, isOpen_thickening, self_subset_thickening hc0 T, hUK.trans hKΩ, u, v,
    3 * Cf + 3 * Cg, hus, hvc, fun k => ?_, fun k x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · -- `D u_k = v_k` on `U`
    have hflux : ∀ a b, a ≤ b → Icc a b ⊆ U → quaternionBoxFlux a b (u k) = ∫ y in Icc a b, v k y := by
      intro a b hab hsub
      rw [quaternionBoxFlux_convolution (φ k).continuous_normed (φ k).hasCompactSupport_normed
        F.continuous hab, setIntegral_Icc_convolution (φ k).continuous_normed
        (φ k).hasCompactSupport_normed G.continuous]
      congr 1
      funext t
      by_cases ht : (φ k).normed volume t = 0
      · simp [ht]
      have htb : ‖t‖ < c := by
        have : t ∈ ball (0 : EuclideanPoint 4) (φ k).rOut := by
          rw [← (φ k).support_normed_eq (μ := volume)]; exact ht
        rw [mem_ball_zero_iff] at this
        exact this.trans (hrk k)
      have hab' : a - t ≤ b - t := sub_le_sub_right hab t
      have hJK : Icc (a - t) (b - t) ⊆ K := fun z hz => by
        have hz' : z + t ∈ Icc a b := ⟨fun j => by
            have := hz.1 j; simp only [Pi.sub_apply] at this; simp only [Pi.add_apply]; linarith,
          fun j => by
            have := hz.2 j; simp only [Pi.sub_apply] at this; simp only [Pi.add_apply]; linarith⟩
        refine hnear _ (hsub hz') z ?_
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg]; exact htb
      congr 1
      rw [quaternionBoxFlux, quaternionBoxFluxMul_congr_right hab' fun y hy => hFf y (hJK hy),
        ← quaternionBoxFlux, hfg.2.2 _ _ hab' (hJK.trans hKΩ)]
      exact setIntegral_congr_fun measurableSet_Icc fun y hy => (hGg y (hJK hy)).symm
    have hDc := continuous_quaternionDirac ((hus k).of_le (by simp))
    have hz := ae_eq_zero_of_setIntegral_Icc_eq_zero isOpen_thickening
      (u := fun y => quaternionDirac (u k) y - v k y)
      ((hDc.sub (hvc k)).locallyIntegrable.locallyIntegrableOn _) fun a b hab hsub => by
        rw [integral_sub (hDc.continuousOn.integrableOn_compact isCompact_Icc)
          ((hvc k).continuousOn.integrableOn_compact isCompact_Icc),
          ← quaternionBoxFlux_eq_integral hab isOpen_univ (subset_univ _)
            ((hus k).contDiffOn.of_le (by simp)), hflux a b hab hsub, sub_self]
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_thickening hDc.continuousOn
      (hvc k).continuousOn
    filter_upwards [hz] with y hy
    exact sub_eq_zero.1 hy
  · have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf x (hUK hx))
    have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg x (hUK hx))
    exact ⟨by linarith [hbound F f Cf hFf hCf k x hx], by linarith [hbound G g Cg hGg hCg k x hx]⟩
  · rw [← hFf x (hUK hx)]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hφ0 F.continuous x
  · rw [← hGg x (hUK hx)]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hφ0 G.continuous x

/-- Dominated convergence against an integrable weight: `∫_s w z_k → ∫_s w z` for `w` integrable on
`s` and `z_k → z` pointwise on `s`, the `z_k` bounded on `s` by one constant. -/
theorem tendsto_setIntegral_mul_of_tendsto {m : ℕ} {s : Set (Fin m → ℝ)} (hs : MeasurableSet s)
    {w : (Fin m → ℝ) → ℍ} (hw : IntegrableOn w s) {z : ℕ → (Fin m → ℝ) → ℍ}
    {z₀ : (Fin m → ℝ) → ℍ} (hz : ∀ k, AEStronglyMeasurable (z k) (volume.restrict s)) {M : ℝ}
    (hM : ∀ k, ∀ x ∈ s, ‖z k x‖ ≤ M) (hlim : ∀ x ∈ s, Tendsto (fun k => z k x) atTop (𝓝 (z₀ x))) :
    Tendsto (fun k => ∫ x in s, w x * z k x) atTop (𝓝 (∫ x in s, w x * z₀ x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖w x‖ * M)
    (fun k => hw.aestronglyMeasurable.mul (hz k)) (hw.norm.mul_const M) (fun k => ?_) ?_
  · filter_upwards [ae_restrict_mem hs] with x hx
    calc ‖w x * z k x‖ ≤ ‖w x‖ * ‖z k x‖ := norm_mul_le _ _
      _ ≤ ‖w x‖ * M := mul_le_mul_of_nonneg_left (hM k x hx) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact (hlim x hx).const_mul (w x)

/-! ## Lemma 2.1 and Proposition 2.6 -/

/-- **[BraMor, Lemma 2.1]**: for `f` continuous in `Ω` with a continuous areolar `D`-derivative `g`,
`∫_{∂I} h dσ f = ∫_I h g dx⁴` on every box `I ⊆ Ω`, for `h ∈ C₁(Ω)` right monogenic. -/
theorem quaternionBoxFluxMul_eq_integral_of_areolar {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hfg : IsQuaternionAreolarDerivative f g Ω) {h : EuclideanPoint 4 → ℍ}
    (hh : ContDiffOn ℝ 1 h Ω) (hhD : EqOn (quaternionRightDirac h) 0 Ω) {a b : EuclideanPoint 4}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Ω) :
    quaternionBoxFluxMul a b h f = ∫ x in Icc a b, h x * g x := by
  obtain ⟨U, hU, hIU, hUΩ, u, v, M, hus, hvc, hD, hM, hu, hv⟩ :=
    exists_quaternion_areolar_mollification hΩ hf hg hfg isCompact_Icc hsub
  have hk : ∀ k, quaternionBoxFluxMul a b h (u k) = ∫ x in Icc a b, h x * v k x := fun k => by
    rw [quaternionBoxFluxMul_eq_integral hab hU hIU (hh.mono hUΩ)
      ((hus k).contDiffOn.of_le (by simp))]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    rw [hhD (hsub hx), hD k (hIU hx)]
    simp
  have hface : ∀ (i : Fin 4) (c : ℝ), c ∈ Icc (a i) (b i) → Tendsto (fun k =>
      ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        h (i.insertNth c x) * quaternionUnit i * u k (i.insertNth c x)) atTop
      (𝓝 (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        h (i.insertNth c x) * quaternionUnit i * f (i.insertNth c x))) := fun i c hc => by
    have hmaps : MapsTo (fun x => (i.insertNth c x : EuclideanPoint 4))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) (Icc a b) := fun x hx => insertNth_mem_Icc i hc hx
    have hins : Continuous fun x : Fin 3 → ℝ => (i.insertNth c x : EuclideanPoint 4) := by
      fun_prop
    exact tendsto_setIntegral_mul_of_tendsto measurableSet_Icc
      ((((hh.continuousOn.mono hsub).comp hins.continuousOn hmaps).mul
        continuousOn_const).integrableOn_compact isCompact_Icc)
      (fun k => ((hus k).continuous.comp hins).aestronglyMeasurable)
      (fun k x hx => (hM k _ (hIU (hmaps hx))).1) fun x hx => hu _ (hIU (hmaps hx))
  have hL : Tendsto (fun k => quaternionBoxFluxMul a b h (u k)) atTop
      (𝓝 (quaternionBoxFluxMul a b h f)) := by
    unfold quaternionBoxFluxMul
    exact tendsto_finsetSum _ fun i _ =>
      (hface i (b i) ⟨hab i, le_rfl⟩).sub (hface i (a i) ⟨le_rfl, hab i⟩)
  have hR := tendsto_setIntegral_mul_of_tendsto measurableSet_Icc
    ((hh.continuousOn.mono hsub).integrableOn_compact isCompact_Icc)
    (fun k => (hvc k).aestronglyMeasurable) (fun k x hx => (hM k x (hIU hx)).2) fun x hx => hv x (hIU hx)
  simp_rw [← hk] at hR
  exact tendsto_nhds_unique hL hR

/-- `fD = 0` off the support of `f`. -/
theorem quaternionRightDirac_eq_zero_of_notMem_tsupport {f : EuclideanPoint 4 → ℍ}
    {x : EuclideanPoint 4} (hx : x ∉ tsupport f) : quaternionRightDirac f x = 0 := by
  have : fderiv ℝ f x = 0 := Function.notMem_support.1 fun h => hx (support_fderiv_subset ℝ h)
  rw [quaternionRightDirac_eq_sum]
  simp [this]

/-- **[BraMor, Proposition 2.6]**: for `f` continuous in `Ω` with a continuous areolar `D`-derivative
`g`, `g` is the distributional `D`-derivative of `f`: `∫ φ g = −∫ (φD) f` for every smooth `φ` with
compact support in `Ω`. -/
theorem integral_mul_eq_neg_of_areolar {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint 4 → ℍ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hfg : IsQuaternionAreolarDerivative f g Ω) {φ : EuclideanPoint 4 → ℍ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ x, φ x * g x = -∫ x, quaternionRightDirac φ x * f x := by
  obtain ⟨U, hU, hTU, hUΩ, u, v, M, hus, hvc, hD, hM, hu, hv⟩ :=
    exists_quaternion_areolar_mollification hΩ hf hg hfg hφc hφΩ
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφD := continuous_quaternionRightDirac hφ1
  -- a box with `tsupport φ` inside, `φ` vanishing on its faces
  obtain ⟨R, hR⟩ := hφc.isBounded.subset_closedBall 0
  set r := max R 0 + 1
  have hr : max R 0 < r := lt_add_one _
  have hnorm : ∀ y ∈ tsupport φ, ‖y‖ ≤ max R 0 := fun y hy => by
    have := hR hy
    rw [mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  set a : EuclideanPoint 4 := fun _ => -r
  set b : EuclideanPoint 4 := fun _ => r
  have hab : a ≤ b := fun _ => by simp only [a, b]; linarith [le_max_right R 0]
  have hTB : tsupport φ ⊆ Icc a b := fun y hy => by
    have hj := fun j => (norm_le_pi_norm y j).trans (hnorm y hy)
    refine ⟨fun j => ?_, fun j => ?_⟩ <;>
    · have := abs_le.1 ((Real.norm_eq_abs _).symm ▸ hj j)
      simp only [a, b]; linarith [this.1, this.2]
  have hzero : ∀ (i : Fin 4) (c : ℝ), |c| = r → ∀ y, φ (i.insertNth c y) = 0 := fun i c hc y =>
    image_eq_zero_of_notMem_tsupport fun hy => by
      have := (norm_le_pi_norm (i.insertNth c y : EuclideanPoint 4) i).trans (hnorm _ hy)
      rw [Fin.insertNth_apply_same, Real.norm_eq_abs, hc] at this
      linarith
  -- the identity for the mollifications
  have hk : ∀ k, ∫ x in Icc a b, φ x * v k x = -∫ x in Icc a b, quaternionRightDirac φ x * u k x :=
    fun k => by
      have hs := quaternionBoxFluxMul_eq_integral hab isOpen_univ (subset_univ _) hφ1.contDiffOn
        ((hus k).contDiffOn.of_le (by simp))
      have hflux : quaternionBoxFluxMul a b φ (u k) = 0 := by
        unfold quaternionBoxFluxMul
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [hzero i (b i) (abs_of_pos (by positivity)), hzero i (a i)
          (by simp only [a, abs_neg]; exact abs_of_pos (by positivity)), zero_mul, integral_zero,
          sub_zero]
      have hDc := continuous_quaternionDirac ((hus k).of_le (by simp))
      rw [hflux, integral_add (f := fun x => quaternionRightDirac φ x * u k x)
        (g := fun x => φ x * quaternionDirac (u k) x) ((hφD.mul (hus k).continuous).continuousOn.integrableOn_compact
        isCompact_Icc) ((hφ1.continuous.mul hDc).continuousOn.integrableOn_compact isCompact_Icc)]
        at hs
      rw [eq_neg_iff_add_eq_zero, add_comm, hs]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      by_cases hx : x ∈ tsupport φ
      · rw [hD k (hTU hx)]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  -- the integrals over the box and over `tsupport φ` are the integrals over `ℝ⁴`
  have e1 : ∀ (s : Set (EuclideanPoint 4)), tsupport φ ⊆ s → ∀ w : EuclideanPoint 4 → ℍ,
      ∫ x in s, φ x * w x = ∫ x, φ x * w x := fun s hs w =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), zero_mul]
  have e2 : ∀ (s : Set (EuclideanPoint 4)), tsupport φ ⊆ s → ∀ w : EuclideanPoint 4 → ℍ,
      ∫ x in s, quaternionRightDirac φ x * w x = ∫ x, quaternionRightDirac φ x * w x := fun s hs w =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [quaternionRightDirac_eq_zero_of_notMem_tsupport fun h => hx (hs h), zero_mul]
  have hk' : ∀ k, ∫ x, φ x * v k x = -∫ x, quaternionRightDirac φ x * u k x := fun k => by
    rw [← e1 _ hTB, ← e2 _ hTB]; exact hk k
  have hL := tendsto_setIntegral_mul_of_tendsto hφc.measurableSet
    (hφ1.continuous.continuousOn.integrableOn_compact hφc)
    (fun k => (hvc k).aestronglyMeasurable) (fun k x hx => (hM k x (hTU hx)).2) fun x hx => hv x (hTU hx)
  have hR := tendsto_setIntegral_mul_of_tendsto hφc.measurableSet
    (hφD.continuousOn.integrableOn_compact hφc)
    (fun k => (hus k).continuous.aestronglyMeasurable) (fun k x hx => (hM k x (hTU hx)).1)
    fun x hx => hu x (hTU hx)
  simp only [e1 _ subset_rfl, e2 _ subset_rfl, hk'] at hL hR
  exact tendsto_nhds_unique hL hR.neg

/-! ## Proposition 2.5 -/

theorem quaternionRightDirac_congr_of_eventuallyEq {f f' : EuclideanPoint 4 → ℍ}
    {y : EuclideanPoint 4} (h : f =ᶠ[𝓝 y] f') :
    quaternionRightDirac f y = quaternionRightDirac f' y := by
  simp only [quaternionRightDirac, quaternionPartial, h.fderiv_eq]

/-- `|z| ≤ 2‖z‖` in `ℝ⁴`, `‖·‖` the sup norm. -/
theorem euclideanNorm_le_two_mul_norm (z : EuclideanPoint 4) : euclideanNorm z ≤ 2 * ‖z‖ := by
  rw [euclideanNorm, Real.sqrt_le_left (by positivity)]
  have h : ∀ i, z i ^ 2 ≤ ‖z‖ ^ 2 := fun i => by
    have := norm_le_pi_norm z i
    rw [Real.norm_eq_abs] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc euclideanNormSq z = ∑ i, z i ^ 2 := rfl
    _ ≤ ∑ _i : Fin 4, ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = (2 * ‖z‖) ^ 2 := by simp; ring

/-- `x` inside a box: a closed ball `B̄_∞(x, 3ε)` in the box, the faces at distance at least `3ε`. -/
theorem exists_closedBall_subset_and_le_dist_face {a b x : EuclideanPoint 4}
    (hx : x ∈ interior (Icc a b)) :
    ∃ ε > 0, closedBall x (3 * ε) ⊆ Icc a b ∧ ∀ (i : Fin 4) (z : Fin 3 → ℝ) (c : ℝ),
      (c = a i ∨ c = b i) → 3 * ε ≤ dist (i.insertNth c z : EuclideanPoint 4) x := by
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have h3 : 3 * (ε₀ / 4) < ε₀ := by linarith
  refine ⟨ε₀ / 4, by positivity, fun y hy => interior_subset (hball
    (mem_ball.2 ((mem_closedBall.1 hy).trans_lt h3))), fun i z c hc => ?_⟩
  have hmem : ∀ s : ℝ, |s| ≤ 3 * (ε₀ / 4) → Function.update x i (x i + s) ∈ Icc a b :=
    fun s hs => interior_subset (hball (mem_ball.2 (lt_of_le_of_lt
      ((dist_pi_le_iff (by positivity)).2 fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simpa [Real.dist_eq] using hs
        · simp [Function.update_of_ne hj]; positivity) h3)))
  have h1 := (hmem (-(3 * (ε₀ / 4))) (by rw [abs_neg, abs_of_pos (by positivity)])).1 i
  have h2 := (hmem (3 * (ε₀ / 4)) (by rw [abs_of_pos (by positivity)])).2 i
  simp only [Function.update_self] at h1 h2
  have hd := dist_le_pi_dist (i.insertNth c z : EuclideanPoint 4) x i
  rw [Fin.insertNth_apply_same, Real.dist_eq] at hd
  rcases hc with rfl | rfl
  · linarith [neg_abs_le (a i - x i)]
  · linarith [le_abs_self (b i - x i)]

/-- The flux depends only on the values of `h` and `f` on the faces of the box. -/
theorem quaternionBoxFluxMul_congr_faces {a b : EuclideanPoint 4} {h h' f f' : EuclideanPoint 4 → ℍ}
    (H : ∀ (i : Fin 4) (c : ℝ), (c = a i ∨ c = b i) → ∀ z,
      h (i.insertNth c z) = h' (i.insertNth c z) ∧ f (i.insertNth c z) = f' (i.insertNth c z)) :
    quaternionBoxFluxMul a b h f = quaternionBoxFluxMul a b h' f' := by
  unfold quaternionBoxFluxMul
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  · simp only [(H i (b i) (Or.inr rfl) z).1, (H i (b i) (Or.inr rfl) z).2]
  · simp only [(H i (a i) (Or.inl rfl) z).1, (H i (a i) (Or.inl rfl) z).2]

/-- `y ↦ g₁(y − x)` is integrable on every box. -/
theorem integrableOn_quaternionKernel_one_sub (a b x : EuclideanPoint 4) :
    IntegrableOn (fun y => quaternionKernel 1 (y - x)) (Icc a b) := by
  have h := (locallyIntegrable_quaternionKernel 0).integrableOn_isCompact
    (isCompact_Icc (a := a - x) (b := b - x))
  rw [← (measurePreserving_sub_right volume x).integrableOn_comp_preimage
    (measurableEmbedding_subRight x), preimage_sub_const_Icc, sub_add_cancel, sub_add_cancel] at h
  exact h

/-- **The Cauchy–Pompeiu formula on a box**, for `u` of class `C¹`:
`u(x) = ∫_{∂I} g₁(y − x) dσ_y u(y) − ∫_I g₁(y − x) Du(y) dy⁴` for `x` inside `I`. With `ψ` a bump equal
to `1` near `x`, `ψu` is `−∫ g₁(y − x) D(ψu)` by the formula on a ball, and `(1 − ψ)u`, vanishing near
`x`, has Stokes' formula against `g₁(· − x)` smoothed near `x`, which is right monogenic where
`(1 − ψ)u` does not vanish. -/
theorem eq_quaternionBoxFluxMul_kernel_sub_integral {a b x : EuclideanPoint 4}
    (hx : x ∈ interior (Icc a b)) {u : EuclideanPoint 4 → ℍ} (hu : ContDiff ℝ 1 u) :
    u x = quaternionBoxFluxMul a b (fun y => quaternionKernel 1 (y - x)) u -
      ∫ y in Icc a b, quaternionKernel 1 (y - x) * quaternionDirac u y := by
  obtain ⟨ε, hε, hball, hface⟩ := exists_closedBall_subset_and_le_dist_face hx
  have hab : a ≤ b := fun i => ((interior_subset hx).1 i).trans ((interior_subset hx).2 i)
  set E : EuclideanPoint 4 → ℍ := fun y => quaternionKernel 1 (y - x) with hEdef
  let ψ : ContDiffBump x := ⟨ε, 2 * ε, hε, by linarith⟩
  let χ : ContDiffBump x := ⟨ε / 3, 2 * ε / 3, by positivity, by linarith⟩
  set w : EuclideanPoint 4 → ℍ := fun y => ψ y • u y with hwdef
  set w₁ : EuclideanPoint 4 → ℍ := fun y => u y - w y with hw₁def
  set E' : EuclideanPoint 4 → ℍ := fun y => (1 - χ y) • E y with hE'def
  have hw : ContDiff ℝ 1 w := ψ.contDiff.smul hu
  have hw₁ : ContDiff ℝ 1 w₁ := hu.sub hw
  have hw₁0 : ∀ y ∈ ball x ε, w₁ y = 0 := fun y hy => by
    simp [w₁, w, ψ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hE'E : ∀ y, 2 * ε / 3 < dist y x → E' =ᶠ[𝓝 y] E := fun y hy => by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hy]
      with z hz
    have : χ z = 0 := χ.zero_of_le_dist hz.le
    simp [E', this]
  have hE'0 : ∀ y ∈ ball x (ε / 3), E' =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    simp [E', χ.one_of_mem_closedBall (ball_subset_closedBall hz)]
  have hE' : ContDiff ℝ 1 E' := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ ball x (ε / 3)
    · exact contDiffAt_const.congr_of_eventuallyEq (hE'0 y hy)
    · have hyx : y ≠ x := fun h => hy (h ▸ mem_ball_self (by positivity))
      have hE : ContDiffAt ℝ 1 E y :=
        ((contDiffOn_quaternionKernel_sub 1 x).contDiffAt
          (isOpen_compl_singleton.mem_nhds hyx)).of_le (by simp)
      exact (contDiffAt_const.sub χ.contDiff.contDiffAt).smul hE
  -- the flux sees `E` and `u` only on the faces
  have hflux : quaternionBoxFluxMul a b E u = quaternionBoxFluxMul a b E' w₁ :=
    quaternionBoxFluxMul_congr_faces fun i c hc z => by
      have hd := hface i z c hc
      have h1 : χ (i.insertNth c z) = 0 := χ.zero_of_le_dist (by show 2 * ε / 3 ≤ _; linarith)
      have h2 : ψ (i.insertNth c z) = 0 := ψ.zero_of_le_dist (by show 2 * ε ≤ _; linarith)
      simp [E', w₁, w, h1, h2]
  -- the integrand of Stokes' formula
  have hpt : ∀ y, quaternionRightDirac E' y * w₁ y + E' y * quaternionDirac w₁ y =
      E y * quaternionDirac u y - E y * quaternionDirac w y := fun y => by
    have hD₁ : quaternionDirac w₁ y = quaternionDirac u y - quaternionDirac w y :=
      quaternionDirac_sub_apply (hu.differentiable one_ne_zero y) (hw.differentiable one_ne_zero y)
    rw [← mul_sub, ← hD₁]
    by_cases hy : y ∈ ball x ε
    · have h0 : w₁ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        exact hw₁0 z hz
      have hD0 : quaternionDirac w₁ y = 0 := by
        rw [quaternionDirac_congr_of_eventuallyEq h0]
        simp [quaternionDirac, quaternionPartial]
      rw [hD0, hw₁0 y hy]
      simp
    · have hd : 2 * ε / 3 < dist y x := by
        rw [mem_ball, not_lt] at hy; linarith
      have hyx : y ≠ x := by
        intro h; rw [h, dist_self] at hd; linarith
      have hR0 : quaternionRightDirac E y = 0 := quaternionRightDirac_quaternionKernel_one_sub x hyx
      rw [quaternionRightDirac_congr_of_eventuallyEq (hE'E y hd), (hE'E y hd).eq_of_nhds, hR0,
        zero_mul, zero_add]
  have hEi := integrableOn_quaternionKernel_one_sub a b x
  have hDu := continuous_quaternionDirac hu
  have hDw := continuous_quaternionDirac hw
  rw [hflux, quaternionBoxFluxMul_eq_integral hab isOpen_univ (subset_univ _) hE'.contDiffOn
    hw₁.contDiffOn, setIntegral_congr_fun measurableSet_Icc fun y _ => hpt y,
    integral_sub (hEi.mul_continuousOn hDu.continuousOn isCompact_Icc)
      (hEi.mul_continuousOn hDw.continuousOn isCompact_Icc), sub_sub_cancel_left]
  -- `∫_I E Dw = −u(x)` by the Cauchy–Pompeiu formula on a ball
  set R := 5 * ε
  have hDw0 : ∀ y ∉ closedBall x (2 * ε), quaternionDirac w y = 0 := fun y hy => by
    have h0 : w =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      have : ψ z = 0 := ψ.zero_of_le_dist (le_of_lt (not_le.1 fun h => hz (mem_closedBall.2 h)))
      simp [w, this]
    rw [quaternionDirac_congr_of_eventuallyEq h0]
    simp [quaternionDirac, quaternionPartial]
  have hI1 : ∫ y in Icc a b, E y * quaternionDirac w y = ∫ y, E y * quaternionDirac w y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hDw0 y fun h => hy (hball (closedBall_subset_closedBall (by linarith) h)), mul_zero]
  have hI2 : ∫ y in euclideanBall x R, E y * quaternionDirac w y = ∫ y, E y * quaternionDirac w y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      have hy' : y ∉ closedBall x (2 * ε) := fun h => hy (by
        show euclideanNorm (y - x) < R
        have := euclideanNorm_le_two_mul_norm (y - x)
        rw [mem_closedBall, dist_eq_norm] at h
        linarith)
      rw [hDw0 y hy', mul_zero]
  have hC := eq_sum_quaternionBallFlux_add (k := 1) one_pos (c := x) (x := x) (R := R)
    (show euclideanNorm (x - x) < R by simp [euclideanNorm, euclideanNormSq]; positivity)
    isOpen_univ (subset_univ _) (by simpa using hw.contDiffOn)
  have hflux0 : quaternionBallFlux x R (fun y => quaternionKernel 1 (y - x)) w = 0 := by
    have : ∀ v : unitSphere 4, ψ (x + R • 𝔢 v) = 0 := fun v => by
      refine ψ.zero_of_le_dist ?_
      show 2 * ε ≤ dist (x + R • 𝔢 v) x
      have h1 := euclideanNorm_sphere_point (n := 3) (c := x) (R := R) (by positivity) v
      have h2 := euclideanNorm_le_two_mul_norm (x + R • 𝔢 v - x)
      rw [dist_eq_norm]
      linarith
    simp [quaternionBallFlux, w, this]
  have hwx : w x = u x := by simp [w, ψ.one_of_mem_closedBall (mem_closedBall_self hε.le)]
  simp only [Finset.sum_range_one, pow_zero, one_smul, Function.iterate_zero, id, zero_add,
    pow_one, Function.iterate_one, neg_smul, hflux0, hwx] at hC
  rw [hI1, ← hI2, hC]

/-- **[BraMor, Proposition 2.5]**: for `f` continuous in `Ω` with a continuous areolar
`D`-derivative `g`, `f(x) = ∫_{∂I} g₁(u − x) dσ_u f(u) − ∫_I g₁(u − x) g(u) du⁴` for every box
`I ⊆ Ω` and `x` inside `I`. -/
theorem eq_quaternionBoxFluxMul_kernel_sub_integral_of_areolar {Ω : Set (EuclideanPoint 4)}
    (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hfg : IsQuaternionAreolarDerivative f g Ω) {a b : EuclideanPoint 4} (hsub : Icc a b ⊆ Ω)
    {x : EuclideanPoint 4} (hx : x ∈ interior (Icc a b)) :
    f x = quaternionBoxFluxMul a b (fun u => quaternionKernel 1 (u - x)) f -
      ∫ u in Icc a b, quaternionKernel 1 (u - x) * g u := by
  obtain ⟨U, hU, hIU, hUΩ, u, v, M, hus, hvc, hD, hM, hu, hv⟩ :=
    exists_quaternion_areolar_mollification hΩ hf hg hfg isCompact_Icc hsub
  obtain ⟨ε, hε, -, hfar⟩ := exists_closedBall_subset_and_le_dist_face hx
  have hab : a ≤ b := fun i => ((interior_subset hx).1 i).trans ((interior_subset hx).2 i)
  have hk : ∀ k, u k x = quaternionBoxFluxMul a b (fun y => quaternionKernel 1 (y - x)) (u k) -
      ∫ y in Icc a b, quaternionKernel 1 (y - x) * v k y := fun k => by
    rw [eq_quaternionBoxFluxMul_kernel_sub_integral hx ((hus k).of_le (by simp))]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun y hy => by rw [hD k (hIU hy)]
  have hface : ∀ (i : Fin 4) (c : ℝ), (c = a i ∨ c = b i) → Tendsto (fun k =>
      ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        quaternionKernel 1 (i.insertNth c z - x) * quaternionUnit i * u k (i.insertNth c z)) atTop
      (𝓝 (∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        quaternionKernel 1 (i.insertNth c z - x) * quaternionUnit i * f (i.insertNth c z))) :=
    fun i c hc => by
      have hc' : c ∈ Icc (a i) (b i) := by rcases hc with rfl | rfl <;> simp [hab i]
      have hmaps : MapsTo (fun z => (i.insertNth c z : EuclideanPoint 4))
          (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) (Icc a b) := fun z hz => insertNth_mem_Icc i hc' hz
      have hins : Continuous fun z : Fin 3 → ℝ => (i.insertNth c z : EuclideanPoint 4) := by
        fun_prop
      have hK : ContinuousOn (fun z : Fin 3 → ℝ => quaternionKernel 1 (i.insertNth c z - x))
          (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := fun z _ => by
        have hne : (i.insertNth c z : EuclideanPoint 4) - x ≠ 0 := sub_ne_zero.2 fun h => by
          have := hfar i z c hc; rw [h, dist_self] at this; linarith
        exact ((continuousAt_quaternionKernel 1 hne).comp
          (f := fun z : Fin 3 → ℝ => (i.insertNth c z : EuclideanPoint 4) - x)
          (hins.sub continuous_const).continuousAt).continuousWithinAt
      exact tendsto_setIntegral_mul_of_tendsto measurableSet_Icc
        ((hK.mul continuousOn_const).integrableOn_compact isCompact_Icc)
        (fun k => ((hus k).continuous.comp hins).aestronglyMeasurable)
        (fun k z hz => (hM k _ (hIU (hmaps hz))).1) fun z hz => hu _ (hIU (hmaps hz))
  have hL : Tendsto (fun k => quaternionBoxFluxMul a b (fun y => quaternionKernel 1 (y - x)) (u k))
      atTop (𝓝 (quaternionBoxFluxMul a b (fun y => quaternionKernel 1 (y - x)) f)) := by
    unfold quaternionBoxFluxMul
    exact tendsto_finsetSum _ fun i _ =>
      (hface i (b i) (Or.inr rfl)).sub (hface i (a i) (Or.inl rfl))
  have hR := tendsto_setIntegral_mul_of_tendsto measurableSet_Icc
    (integrableOn_quaternionKernel_one_sub a b x) (fun k => (hvc k).aestronglyMeasurable)
    (fun k y hy => (hM k y (hIU hy)).2) fun y hy => hv y (hIU hy)
  have := hL.sub hR
  simp_rw [← hk] at this
  exact tendsto_nhds_unique (hu x (hIU (interior_subset hx))) this

end CliffordAnalysis
