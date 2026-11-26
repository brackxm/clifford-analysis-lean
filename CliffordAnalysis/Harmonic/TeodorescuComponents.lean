/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyTransform

/-!
# The components of the Teodorescu transform

[BDeSLES12b, §§1, 3, 5]. The fundamental solution `E = ∑_α E_α e_α` of the Dirac operator on `ℝ^m`
has the scalar components `E_α(z) = −(1/a_m) z_α/|z|^m` (`fundamentalSolutionComp`,
`fundamentalSolution_eq_sum`), and the Teodorescu transform `T[u] = −∫_Ω E(y − x) u(y) dV(y)` the
components `T_α[u](x) = −∫_Ω E_α(y − x) u(y) dV(y)` (`teodorescuComp`), here for `u` with values in
any real Banach space.  For `u` of class `C¹` on an open `Ω` and integrable there:

* `differentiableAt_teodorescuComp_and_tendsto` — `T_α[u]` is differentiable in `Ω` and
  `∂_βT_α[u](x) + (δ_{αβ}/m) u(x) = lim_{ε→0⁺} ∫_{Ω, |x−y|>ε} ∂_βE_α(x − y) u(y) dV(y)`, the Cauchy
  principal value; `tendsto_setIntegral_fderiv_fundamentalSolutionComp_smul` — the same for
  `∂_{x_β} ∫_Ω E_α(y − x) u(y) dV(y)` [BDeSLES12b, (9)–(10)];
* `fderiv_teodorescuComp_eq_finitePart` — `∂_βT_α[u] = −(δ_{αβ}/m) u − (δ_{αβ}/a_m) Fp∫ u/|x − y|^m
  + (m/a_m) Fp∫ (x_α − y_α)(x_β − y_β)/|x − y|^{m+2} u` [BDeSLES12b, (7)–(8)], the finite part
  `finitePartIntegral` being the value at `x` of the convolution of `Fp K` with the extension of `u`
  by zero, cut at `|x − y| = 1` as the radial `Fp r₊^{−1}` (`pseudofunction`);
* `neg_sum_fderiv_teodorescuComp`, `fderiv_teodorescuComp_comm` — `−∑_α ∂_αT_α[u] = u` and
  `∂_αT_β[u] = ∂_βT_α[u]`: the dot part of `∂T[u]` is `u`, every term of its wedge part vanishes;
The several complex variables identities of §5 and the planar operator of §1 are read off these in
`Harmonic/TeodorescuComplexKernel.lean`; `a_{2n} = 2πⁿ/(n − 1)!` is `sphereArea_add_self`
(`Spherical/Polar.lean`), the second moments of the sphere `integral_sphere_coord_mul_coord`
(`Spherical/BallDivergence.lean`).

## The argument

Near `x ∈ Ω` a bump `χ`, `1` near `x` and supported in `Ω`, splits `u` into `χu`, of class `C¹` with
compact support, and `(1 − χ)ũ`, which vanishes near `x`.  The transform of `χu` is the convolution
`E_α ⋆ χu`, differentiated through the compactly supported factor; the divergence theorem on the
annulus `ε < |t| < R` for `E_α g e_β` (`fundamentalSolutionField`, `ballDiv_fundamentalSolutionField`)
turns `∫ E_α ∂_β g` into the principal value of `∂_βE_α g` plus the flux through `|t| = ε`,
`−(1/a_m) ∫ ω_αω_β g(εω) dσ → −(δ_{αβ}/m) g(0)` (`integral_sphere_coord_mul_coord`,
`tendsto_setIntegral_fundamentalSolutionCompDeriv_smul`).  The transform of `(1 − χ)ũ` is
differentiated under the integral.  The finite parts follow from the principal value, the flux of
`E_α e_β` being the same through every sphere (`integral_annulus_fundamentalSolutionCompDeriv`), and
from the Lipschitz bound of `u` near `x`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

namespace CliffordAnalysis

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The components `E_α` of the fundamental solution and their derivatives -/

variable (m) in
/-- **The component `E_α(z) = −(1/a_m) z_α/|z|^m`** of the fundamental solution
`E = ∑_α E_α e_α` of the Dirac operator. -/
def fundamentalSolutionComp (α : Fin m) (z : EuclideanPoint m) : ℝ :=
  -(sphereArea m)⁻¹ * cauchyKernelCoeff m α z

variable (m) in
/-- **`∂_β E_α(z) = −(1/a_m)(δ_{αβ}/|z|^m − m z_α z_β/|z|^{m+2})`**, `z ≠ 0`. -/
def fundamentalSolutionCompDeriv (α β : Fin m) (z : EuclideanPoint m) : ℝ :=
  -(sphereArea m)⁻¹ * ((if α = β then 1 else 0) / euclideanNorm z ^ m -
    m * (z α * z β) / euclideanNorm z ^ (m + 2))

/-- `E_α(z) = −(1/a_m) z_α/|z|^m`. -/
theorem fundamentalSolutionComp_eq (α : Fin m) (z : EuclideanPoint m) :
    fundamentalSolutionComp m α z = -(1 / sphereArea m) * (z α / euclideanNorm z ^ m) := by
  rw [fundamentalSolutionComp, cauchyKernelCoeff, euclideanNormSq_rpow_neg_natCast_div_two, one_div,
    div_eq_mul_inv]

/-- `E = ∑_α E_α e_α`. -/
theorem fundamentalSolution_eq_sum (z : EuclideanPoint m) :
    fundamentalSolution m z = ∑ α, fundamentalSolutionComp m α z •
      CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector α) := by
  rw [fundamentalSolution, cauchyKernel, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [smul_smul, fundamentalSolutionComp]

/-- `E_α` is odd. -/
theorem fundamentalSolutionComp_neg (α : Fin m) (z : EuclideanPoint m) :
    fundamentalSolutionComp m α (-z) = -fundamentalSolutionComp m α z := by
  simp only [fundamentalSolutionComp_eq, euclideanNorm_neg, Pi.neg_apply]
  ring

/-- `|E_α(z)| ≤ (1/a_m)|z|^{1−m}`. -/
theorem abs_fundamentalSolutionComp_le (hm : 0 < m) (α : Fin m) (z : EuclideanPoint m) :
    |fundamentalSolutionComp m α z| ≤ (sphereArea m)⁻¹ * euclideanNorm z ^ (1 - (m : ℝ)) := by
  have ha := sphereArea_pos hm
  rw [fundamentalSolutionComp_eq, abs_mul, abs_neg, abs_of_pos (by positivity), one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases eq_or_ne z 0 with rfl | hz
  · simp [euclideanNorm, euclideanNormSq, zero_pow hm.ne']
    exact Real.rpow_nonneg le_rfl _
  have hN := euclideanNorm_pos_of_ne_zero hz
  rw [abs_div, abs_of_pos (pow_pos hN m), Real.rpow_sub hN, Real.rpow_one, Real.rpow_natCast]
  exact div_le_div_of_nonneg_right (abs_apply_le_euclideanNorm z α) (by positivity)

theorem contDiffAt_fundamentalSolutionComp (α : Fin m) {z : EuclideanPoint m} (hz : z ≠ 0)
    {k : WithTop ℕ∞} : ContDiffAt ℝ k (fundamentalSolutionComp m α) z := by
  unfold fundamentalSolutionComp cauchyKernelCoeff
  refine contDiffAt_const.mul ((contDiff_apply ℝ (fun _ => ℝ) α).contDiffAt.mul ?_)
  exact contDiff_euclideanNormSq.contDiffAt.rpow_const_of_ne (euclideanNormSq_ne_zero hz)

theorem contDiffOn_fundamentalSolutionComp (α : Fin m) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fundamentalSolutionComp m α) {0}ᶜ :=
  fun _ hz => (contDiffAt_fundamentalSolutionComp α hz).contDiffWithinAt

/-- `∂_β E_α`, the derivative along the coordinate `β`. -/
theorem fderiv_fundamentalSolutionComp_single (α β : Fin m) {z : EuclideanPoint m}
    (hz : z ≠ 0) :
    fderiv ℝ (fundamentalSolutionComp m α) z (Pi.single β 1) =
      fundamentalSolutionCompDeriv m α β z := by
  have hd : HasFDerivAt (fundamentalSolutionComp m α)
      (fderiv ℝ (fundamentalSolutionComp m α) z) z :=
    ((contDiffAt_fundamentalSolutionComp α hz (k := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => Function.update z β t) (Pi.single β 1) (z β) :=
    hasDerivAt_pi.2 fun k => by
      simpa [standardBasisVector] using hasDerivAt_update_apply z β k
  have h1 := hd.comp_hasDerivAt_of_eq (z β) hl (by simp)
  have h2 := (hasDerivAt_cauchyKernelCoeff_update hz β α).const_mul (-(sphereArea m)⁻¹)
  have h := h1.unique h2
  have hN := euclideanNorm_pos_of_ne_zero hz
  rw [h, fundamentalSolutionCompDeriv, euclideanNormSq_rpow_neg_natCast_div_two,
    show -(m : ℝ) / 2 - 1 = -((m + 2 : ℕ) : ℝ) / 2 by push_cast; ring,
    euclideanNormSq_rpow_neg_natCast_div_two]
  simp only [standardBasisVector, Pi.single_apply, eq_comm (a := α)]
  field_simp
  split_ifs <;> ring

theorem measurable_fundamentalSolutionComp (α : Fin m) :
    Measurable (fundamentalSolutionComp m α) := by
  unfold fundamentalSolutionComp cauchyKernelCoeff euclideanNormSq
  fun_prop

theorem measurable_fundamentalSolutionCompDeriv (α β : Fin m) :
    Measurable (fundamentalSolutionCompDeriv m α β) := by
  unfold fundamentalSolutionCompDeriv
  have := continuous_euclideanNorm (n := m)
  fun_prop

theorem locallyIntegrable_fundamentalSolutionComp (hm : 0 < m) (α : Fin m) :
    LocallyIntegrable (fundamentalSolutionComp m α) :=
  ((locallyIntegrable_euclideanNorm_rpow_one_sub hm).smul (sphereArea m)⁻¹).mono
    (measurable_fundamentalSolutionComp α).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (abs_fundamentalSolutionComp_le hm α z).trans (le_abs_self _))

/-- `|∂_β E_α(z)| ≤ (1 + m)/(a_m |z|^m)`. -/
theorem abs_fundamentalSolutionCompDeriv_le (hm : 0 < m) (α β : Fin m) {z : EuclideanPoint m}
    (hz : z ≠ 0) :
    |fundamentalSolutionCompDeriv m α β z| ≤ (1 + m) / (sphereArea m * euclideanNorm z ^ m) := by
  have ha := sphereArea_pos hm
  have hN := euclideanNorm_pos_of_ne_zero hz
  have hα := abs_apply_le_euclideanNorm z α
  have hβ := abs_apply_le_euclideanNorm z β
  have hδ : |(if α = β then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have hzz : |z α * z β| ≤ euclideanNorm z ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hα hβ (abs_nonneg _) (euclideanNorm_nonneg z)
  rw [fundamentalSolutionCompDeriv, abs_mul, abs_neg, abs_of_pos (inv_pos.2 ha)]
  calc (sphereArea m)⁻¹ * |(if α = β then 1 else 0) / euclideanNorm z ^ m -
        m * (z α * z β) / euclideanNorm z ^ (m + 2)|
      ≤ (sphereArea m)⁻¹ * (1 / euclideanNorm z ^ m + m * euclideanNorm z ^ 2 /
          euclideanNorm z ^ (m + 2)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (by positivity)
        · rw [abs_div, abs_of_pos (pow_pos hN m)]
          exact div_le_div_of_nonneg_right hδ (by positivity)
        · rw [abs_div, abs_of_pos (pow_pos hN _), abs_mul, Nat.abs_cast]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzz (by positivity))
            (by positivity)
    _ = (1 + m) / (sphereArea m * euclideanNorm z ^ m) := by
        rw [pow_add]; field_simp

/-! ## The principal value of `∂_β E_α` against a function of compact support -/

/-- The volume of `{|t| ≤ ε}` tends to `0` with `ε`. -/
theorem tendsto_volume_euclideanNorm_le (hm : 0 < m) :
    Tendsto (fun ε : ℝ => volume {t : EuclideanPoint m | euclideanNorm t ≤ ε}) (𝓝[>] 0) (𝓝 0) := by
  have hpre : ∀ ε, {t : EuclideanPoint m | euclideanNorm t ≤ ε} =
      (euclideanSpaceEquiv m).symm ⁻¹' closedBall 0 ε := fun ε => by
    ext t; simp [norm_euclideanSpaceEquiv_symm]
  have hvol : ∀ ε, 0 < ε → volume {t : EuclideanPoint m | euclideanNorm t ≤ ε} =
      ENNReal.ofReal (ε ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) *
        volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) := fun ε hε => by
    rw [hpre, measurePreserving_euclideanSpaceEquiv_symm.measure_preimage
      measurableSet_closedBall.nullMeasurableSet, Measure.addHaar_closedBall _ _ hε.le]
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) *
      volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((0 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))) :=
      (ENNReal.continuous_ofReal.comp (continuous_pow _)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) ≠ 0 := by
      rw [finrank_euclideanSpace_fin]; exact hm.ne'
    have := ENNReal.Tendsto.mul_const h0 (Or.inr (measure_ball_lt_top (μ := volume)
      (x := (0 : EuclideanSpace ℝ (Fin m))) (r := 1)).ne)
    rwa [zero_pow hfin, ENNReal.ofReal_zero, zero_mul] at this
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε => (hvol ε hε).symm)


/-- The field `s ↦ E_α(s) g(s) e_β` on `ℝ^m` (mathlib's model), whose divergence is `∂_β(E_α g)`. -/
def fundamentalSolutionField (α β : Fin m) (g : EuclideanPoint m → F)
    (s : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) →L[ℝ] F :=
  (EuclideanSpace.proj β).smulRight
    (fundamentalSolutionComp m α (euclideanSpaceEquiv m s) • g (euclideanSpaceEquiv m s))

theorem contDiffOn_fundamentalSolutionField (α β : Fin m) {g : EuclideanPoint m → F}
    (hg : ContDiff ℝ 1 g) : ContDiffOn ℝ 1 (fundamentalSolutionField α β g) {0}ᶜ :=
  (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m)) F
    (EuclideanSpace.proj β)).contDiff.comp_contDiffOn
    (((contDiffOn_fundamentalSolutionComp α).comp (euclideanSpaceEquiv m).contDiff.contDiffOn
      (fun _ hs => EmbeddingLike.map_ne_zero_iff.2 hs)).smul
      (hg.comp (euclideanSpaceEquiv m).contDiff).contDiffOn)

/-- `div(E_α g e_β) = ∂_βE_α g + E_α ∂_β g` off the origin. -/
theorem ballDiv_fundamentalSolutionField (α β : Fin m) {g : EuclideanPoint m → F}
    (hg : ContDiff ℝ 1 g) {s : EuclideanSpace ℝ (Fin m)} (hs : s ≠ 0) :
    ballDiv (fundamentalSolutionField α β g) s =
      fundamentalSolutionCompDeriv m α β (euclideanSpaceEquiv m s) • g (euclideanSpaceEquiv m s) +
        fundamentalSolutionComp m α (euclideanSpaceEquiv m s) •
          fderiv ℝ g (euclideanSpaceEquiv m s) (Pi.single β 1) := by
  set e := euclideanSpaceEquiv m
  set k := fundamentalSolutionComp m α
  set G : EuclideanSpace ℝ (Fin m) → F := fun s => k (e s) • g (e s) with hG
  set c : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj β
  have he0 : euclideanSpaceEquiv m s ≠ 0 := EmbeddingLike.map_ne_zero_iff.2 hs
  have hk : HasFDerivAt (fun s => k (e s)) ((fderiv ℝ k (e s)).comp (e : _ →L[ℝ] _)) s :=
    (((contDiffAt_fundamentalSolutionComp α he0 (k := 1)).differentiableAt
      one_ne_zero).hasFDerivAt).comp s e.hasFDerivAt
  have hgd : HasFDerivAt (fun s => g (e s)) ((fderiv ℝ g (e s)).comp (e : _ →L[ℝ] _)) s :=
    ((hg.differentiable one_ne_zero (e s)).hasFDerivAt).comp s e.hasFDerivAt
  have hGd : HasFDerivAt G (k (e s) • (fderiv ℝ g (e s)).comp (e : _ →L[ℝ] _) +
      ((fderiv ℝ k (e s)).comp (e : _ →L[ℝ] _)).smulRight (g (e s))) s := hk.smul hgd
  have hΦd : HasFDerivAt (fundamentalSolutionField α β g)
      ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m)) F c).comp
        (k (e s) • (fderiv ℝ g (e s)).comp (e : _ →L[ℝ] _) +
          ((fderiv ℝ k (e s)).comp (e : _ →L[ℝ] _)).smulRight (g (e s)))) s :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m)) F c).hasFDerivAt.comp s hGd
  rw [ballDiv, hΦd.fderiv]
  simp only [e] at *
  simp [c, PiLp.single_apply, euclideanSpaceEquiv_single,
    fderiv_fundamentalSolutionComp_single α β he0, k, Finset.sum_add_distrib]
  rw [add_comm]

/-- The flux of `E_α g e_β` through `|t| = ρ`: `−(1/a_m) ∫ ω_α ω_β g(ρω) dσ`. -/
theorem sphereFlux_fundamentalSolutionField (hm : 0 < m) (α β : Fin m) (g : EuclideanPoint m → F)
    {ρ : ℝ} (hρ : 0 < ρ) :
    sphereFlux (fundamentalSolutionField α β g) ρ = ∫ w, (-(sphereArea m)⁻¹ *
      ((w : EuclideanSpace ℝ (Fin m)) α * (w : EuclideanSpace ℝ (Fin m)) β)) •
        g (euclideanSpaceEquiv m (ρ • (w : EuclideanSpace ℝ (Fin m)))) ∂sphereMeasure m := by
  rw [sphereFlux]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hN : euclideanNorm (euclideanSpaceEquiv m (ρ • (w : EuclideanSpace ℝ (Fin m)))) = ρ := by
    rw [euclideanNorm_euclideanSpaceEquiv, norm_smul_coe_unitSphere hρ.le]
  have hc : (euclideanSpaceEquiv m (ρ • (w : EuclideanSpace ℝ (Fin m)))) α =
      ρ * (w : EuclideanSpace ℝ (Fin m)) α := by
    simp [euclideanSpaceEquiv]
  simp only [fundamentalSolutionField, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    smul_smul, fundamentalSolutionComp_eq, hN, hc]
  congr 1
  have h1 : ρ ^ (m - 1) * ρ = ρ ^ m := pow_sub_one_mul hm.ne' ρ
  have hρ' : ρ ^ m ≠ 0 := pow_ne_zero _ hρ.ne'
  field_simp
  rw [← h1]; ring

/-- **`∫_{ε<|t|<ρ} ∂_βE_α = 0`**: the flux of `E_α e_β` through `|t| = ρ` does not depend on `ρ`. -/
theorem integral_annulus_fundamentalSolutionCompDeriv (hm : 0 < m) (α β : Fin m) {ε ρ : ℝ}
    (hε : 0 < ε) (hερ : ε < ρ) :
    ∫ t in {t : EuclideanPoint m | ε < euclideanNorm t ∧ euclideanNorm t < ρ},
      fundamentalSolutionCompDeriv m α β t = 0 := by
  have hann := integral_annulus_ballDiv (V := ℝ) hm isOpen_compl_singleton
    (contDiffOn_fundamentalSolutionField α β (contDiff_const (c := (1 : ℝ)))) hε hερ
    (fun x hx (h : x ∈ ({0} : Set _)) => by
      rw [mem_singleton_iff] at h; rw [h, norm_zero] at hx; linarith [hx.1])
  rw [sphereFlux_fundamentalSolutionField hm α β _ hε,
    sphereFlux_fundamentalSolutionField hm α β _ (hε.trans hερ), sub_self] at hann
  have hpre : {x : EuclideanSpace ℝ (Fin m) | ε < ‖x‖ ∧ ‖x‖ < ρ} =
      euclideanSpaceEquiv m ⁻¹' {t | ε < euclideanNorm t ∧ euclideanNorm t < ρ} := by
    ext x; simp [euclideanNorm_euclideanSpaceEquiv]
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin m) | ε < ‖x‖ ∧ ‖x‖ < ρ} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  rw [setIntegral_congr_fun hmeas fun x hx => by
    have hx' : ε < ‖x‖ ∧ ‖x‖ < ρ := hx
    have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx'; linarith [hx'.1]
    rw [ballDiv_fundamentalSolutionField α β (g := fun _ => (1 : ℝ)) contDiff_const hx0]] at hann
  simp only [fderiv_fun_const, Pi.zero_apply, smul_eq_mul, mul_one,
    show ∀ v, (0 : EuclideanPoint m →L[ℝ] ℝ) v = 0 from fun _ => rfl, mul_zero, add_zero] at hann
  rw [← hann, hpre]
  exact (measurePreserving_euclideanSpaceEquiv.setIntegral_preimage_emb
    (euclideanSpaceEquiv m).toHomeomorph.measurableEmbedding
    (fundamentalSolutionCompDeriv m α β) _).symm

/-- **The principal value of `∂_β E_α` against a `C¹` function `g` of compact support**:
`lim_{ε→0⁺} ∫_{|t|>ε} ∂_βE_α(t) g(t) dt = −∫ E_α ∂_β g + (δ_{αβ}/m) g(0)`, by the divergence theorem
on the annulus `ε < |t| < R` for `t ↦ E_α(t) g(t) e_β`, whose flux through `|t| = ε` is
`−(1/a_m) ∫ ω_α ω_β g(εω) dσ → −(δ_{αβ}/m) g(0)` (`integral_sphere_coord_mul_coord`). -/
theorem tendsto_setIntegral_fundamentalSolutionCompDeriv_smul [CompleteSpace F] (hm : 0 < m)
    (α β : Fin m) {g : EuclideanPoint m → F} (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) :
    Tendsto (fun ε => ∫ t in {t | ε < euclideanNorm t}, fundamentalSolutionCompDeriv m α β t • g t)
      (𝓝[>] 0) (𝓝 (-(∫ t, fundamentalSolutionComp m α t • fderiv ℝ g t (Pi.single β 1)) +
        (if α = β then (m : ℝ)⁻¹ else 0) • g 0)) := by
  set e := euclideanSpaceEquiv m
  set k := fundamentalSolutionComp m α
  set Φ := fundamentalSolutionField α β g with hΦ
  have hΦc : ContDiffOn ℝ 1 Φ {0}ᶜ := contDiffOn_fundamentalSolutionField α β hg
  obtain ⟨C, hC⟩ := hgs.isCompact.exists_bound_of_continuousOn
    (f := euclideanNorm) continuous_euclideanNorm.continuousOn
  set R := |C| + 1 with hR
  have hR0 : 0 < R := by positivity
  have hout : ∀ t, R ≤ euclideanNorm t → t ∉ tsupport g := fun t ht hts => by
    have := hC t hts
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg t)] at this
    linarith [le_abs_self C]
  set H : EuclideanPoint m → F := fun t => fundamentalSolutionCompDeriv m α β t • g t +
    k t • fderiv ℝ g t (Pi.single β 1) with hH
  have hHout : ∀ t, R ≤ euclideanNorm t → H t = 0 := fun t ht => by
    have h1 := image_eq_zero_of_notMem_tsupport (hout t ht)
    have h2 := image_eq_zero_of_notMem_tsupport
      (fun h => hout t ht (tsupport_fderiv_subset ℝ h))
    simp [hH, h1, h2]
  have hgcont : Continuous g := hg.continuous
  have hg'cont : Continuous fun t => fderiv ℝ g t (Pi.single β 1) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint2 : Integrable fun t => k t • fderiv ℝ g t (Pi.single β 1) :=
    (locallyIntegrable_fundamentalSolutionComp hm α).integrable_smul_right_of_hasCompactSupport
      hg'cont (hgs.fderiv_apply (𝕜 := ℝ) _)
  have hgint : Integrable g := hgcont.integrable_of_hasCompactSupport hgs
  have hSmeas : ∀ ε : ℝ, MeasurableSet {t : EuclideanPoint m | ε < euclideanNorm t} := fun ε =>
    measurableSet_lt measurable_const continuous_euclideanNorm.measurable
  have hint1 : ∀ ε, 0 < ε → IntegrableOn (fun t => fundamentalSolutionCompDeriv m α β t • g t)
      {t | ε < euclideanNorm t} := fun ε hε => by
    refine Integrable.mono' ((hgint.norm.const_mul ((1 + m) / (sphereArea m * ε ^ m))).integrableOn)
      ((measurable_fundamentalSolutionCompDeriv α β).aestronglyMeasurable.smul
        hgcont.aestronglyMeasurable).restrict ?_
    refine (ae_restrict_iff' (hSmeas ε)).2 (Eventually.of_forall fun t (ht : ε < _) => ?_)
    have ht0 : t ≠ 0 := fun h => by
      simp [h, euclideanNorm, euclideanNormSq] at ht; linarith
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((abs_fundamentalSolutionCompDeriv_le hm α β ht0).trans ?_)
      (norm_nonneg _)
    have := sphereArea_pos hm
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le ht.le m) this.le)
  have hkey : ∀ ε, 0 < ε → ε < R →
      (∫ t in {t | ε < euclideanNorm t}, fundamentalSolutionCompDeriv m α β t • g t) +
        ∫ t in {t | ε < euclideanNorm t}, k t • fderiv ℝ g t (Pi.single β 1) = -sphereFlux Φ ε :=
    fun ε hε hεR => by
    have hann := integral_annulus_ballDiv (V := F) hm isOpen_compl_singleton hΦc hε hεR
      (fun x hx (h : x ∈ ({0} : Set _)) => by
        rw [mem_singleton_iff] at h; rw [h, norm_zero] at hx; linarith [hx.1])
    have hRflux : sphereFlux Φ R = 0 := by
      rw [sphereFlux]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
      have : g (euclideanSpaceEquiv m (R • (w : EuclideanSpace ℝ (Fin m)))) = 0 :=
        image_eq_zero_of_notMem_tsupport (hout _ (by
          rw [euclideanNorm_euclideanSpaceEquiv, norm_smul_coe_unitSphere hR0.le]))
      simp only [hΦ, fundamentalSolutionField, ContinuousLinearMap.smulRight_apply, this, smul_zero]
      rfl
    rw [hRflux, zero_sub] at hann
    have hmeasA : MeasurableSet {x : EuclideanSpace ℝ (Fin m) | ε < ‖x‖ ∧ ‖x‖ < R} :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    have hS : ∫ x in {x : EuclideanSpace ℝ (Fin m) | ε < ‖x‖ ∧ ‖x‖ < R}, ballDiv Φ x =
        ∫ x in {x : EuclideanSpace ℝ (Fin m) | ε < ‖x‖}, H (e x) := by
      rw [setIntegral_congr_fun hmeasA fun x hx => by
        have hx' : ε < ‖x‖ ∧ ‖x‖ < R := hx
        have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx'; linarith [hx'.1]
        rw [ballDiv_fundamentalSolutionField α β hg hx0]]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_lt measurable_const measurable_norm)
        (fun x hx => (show ε < ‖x‖ ∧ ‖x‖ < R from hx).1) fun x hx => ?_).symm
      refine hHout _ ?_
      rw [euclideanNorm_euclideanSpaceEquiv]
      by_contra h
      exact hx.2 ⟨hx.1, not_le.1 h⟩
    have hpre : {x : EuclideanSpace ℝ (Fin m) | ε < ‖x‖} = e ⁻¹' {t | ε < euclideanNorm t} := by
      ext x; simp [e, euclideanNorm_euclideanSpaceEquiv]
    have htrans : ∫ x in {x : EuclideanSpace ℝ (Fin m) | ε < ‖x‖}, H (e x) =
        ∫ t in {t | ε < euclideanNorm t}, H t := by
      rw [hpre]
      exact measurePreserving_euclideanSpaceEquiv.setIntegral_preimage_emb
        e.toHomeomorph.measurableEmbedding H _
    rw [← hann, hS, htrans]
    exact (integral_add (hint1 ε hε) hint2.integrableOn).symm
  have hcont : ContinuousOn (fun ε : ℝ => ∫ w, (-(sphereArea m)⁻¹ *
      ((w : EuclideanSpace ℝ (Fin m)) α * (w : EuclideanSpace ℝ (Fin m)) β)) •
        g (e (ε • (w : EuclideanSpace ℝ (Fin m)))) ∂sphereMeasure m) univ := by
    refine continuousOn_sphereIntegral isOpen_univ (Continuous.continuousOn ?_)
    have he := e.continuous
    fun_prop
  have hlim : Tendsto (fun ε => sphereFlux Φ ε) (𝓝[>] 0)
      (𝓝 ((-(sphereArea m)⁻¹ * (if α = β then sphereArea m / m else 0)) • g 0)) := by
    have h0 : Tendsto (fun ε : ℝ => ∫ w, (-(sphereArea m)⁻¹ *
        ((w : EuclideanSpace ℝ (Fin m)) α * (w : EuclideanSpace ℝ (Fin m)) β)) •
          g (e (ε • (w : EuclideanSpace ℝ (Fin m)))) ∂sphereMeasure m) (𝓝[>] 0)
        (𝓝 (∫ w, (-(sphereArea m)⁻¹ *
          ((w : EuclideanSpace ℝ (Fin m)) α * (w : EuclideanSpace ℝ (Fin m)) β)) •
            g (e ((0 : ℝ) • (w : EuclideanSpace ℝ (Fin m)))) ∂sphereMeasure m)) :=
      (hcont.continuousAt univ_mem).tendsto.mono_left nhdsWithin_le_nhds
    simp only [zero_smul, map_zero] at h0
    rw [integral_smul_const, integral_const_mul, integral_sphere_coord_mul_coord hm] at h0
    exact h0.congr' (eventually_nhdsWithin_of_forall fun ε hε =>
      (sphereFlux_fundamentalSolutionField hm α β g hε).symm)
  have hA : Tendsto (fun ε => ∫ t in {t | ε < euclideanNorm t}, k t • fderiv ℝ g t (Pi.single β 1))
      (𝓝[>] 0) (𝓝 (∫ t, k t • fderiv ℝ g t (Pi.single β 1))) := by
    have h0 := hint2.tendsto_setIntegral_nhds_zero (s := fun ε => {t | euclideanNorm t ≤ ε})
      (tendsto_volume_euclideanNorm_le hm)
    have heq : ∀ ε : ℝ, ∫ t in {t | ε < euclideanNorm t}, k t • fderiv ℝ g t (Pi.single β 1) =
        (∫ t, k t • fderiv ℝ g t (Pi.single β 1)) -
          ∫ t in {t | euclideanNorm t ≤ ε}, k t • fderiv ℝ g t (Pi.single β 1) := fun ε => by
      rw [eq_sub_iff_add_eq, ← integral_add_compl (hSmeas ε) hint2, compl_ofPred]
      simp only [not_lt]
    simpa [heq] using (tendsto_const_nhds (x := ∫ t, k t • fderiv ℝ g t (Pi.single β 1))).sub h0
  have hfinal := hlim.neg.sub hA
  have hval : -((-(sphereArea m)⁻¹ * (if α = β then sphereArea m / m else 0)) • g 0) -
      ∫ t, k t • fderiv ℝ g t (Pi.single β 1) =
      -(∫ t, k t • fderiv ℝ g t (Pi.single β 1)) +
        (if α = β then (m : ℝ)⁻¹ else 0) • g 0 := by
    have := sphereArea_pos hm
    have hs : -(sphereArea m)⁻¹ * (if α = β then sphereArea m / m else 0) =
        -(if α = β then (m : ℝ)⁻¹ else 0) := by
      split_ifs
      · field_simp
      · simp
    rw [hs, neg_smul, neg_neg]
    abel
  rw [← hval]
  refine hfinal.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR0] with ε hε
  rw [sub_eq_iff_eq_add]
  exact (hkey ε hε.1 hε.2).symm


/-- `‖E_α'(z)‖ ≤ m(1 + m)/(a_m |z|^m)`. -/
theorem norm_fderiv_fundamentalSolutionComp_le (hm : 0 < m) (α : Fin m) {z : EuclideanPoint m}
    (hz : z ≠ 0) : ‖fderiv ℝ (fundamentalSolutionComp m α) z‖ ≤
      m * ((1 + m) / (sphereArea m * euclideanNorm z ^ m)) := by
  have ha := sphereArea_pos hm
  have hN := euclideanNorm_pos_of_ne_zero hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = ∑ β, v β • (Pi.single β 1 : EuclideanPoint m) := by
    ext i; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, fderiv_fundamentalSolutionComp_single α _ hz]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ β, ‖v β * fundamentalSolutionCompDeriv m α β z‖
      ≤ ∑ _β : Fin m, ‖v‖ * ((1 + m) / (sphereArea m * euclideanNorm z ^ m)) := by
        refine Finset.sum_le_sum fun β _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm v β)
          ((Real.norm_eq_abs _).le.trans (abs_fundamentalSolutionCompDeriv_le hm α β hz))
          (norm_nonneg _) (norm_nonneg _)
    _ = m * ((1 + m) / (sphereArea m * euclideanNorm z ^ m)) * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## The components of the Teodorescu transform -/

variable (m) in
/-- **The component `T_α[u](x) = −∫_Ω E_α(y − x) u(y) dV(y)`** of the Teodorescu transform
`T[u] = ∑_α e_α T_α[u]`. -/
def teodorescuComp (Ω : Set (EuclideanPoint m)) (α : Fin m) (u : EuclideanPoint m → F)
    (x : EuclideanPoint m) : F :=
  -∫ y in Ω, fundamentalSolutionComp m α (y - x) • u y

/-- `T_α[u](x) = ∫ E_α(x − y) ũ(y) dV(y)`, `ũ` the extension of `u` by `0`. -/
theorem teodorescuComp_eq_integral {Ω : Set (EuclideanPoint m)} (hΩ : MeasurableSet Ω) (α : Fin m)
    (u : EuclideanPoint m → F) (x : EuclideanPoint m) :
    teodorescuComp m Ω α u x = ∫ y, fundamentalSolutionComp m α (x - y) • Ω.indicator u y := by
  rw [teodorescuComp, ← integral_neg, ← integral_indicator hΩ]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Ω
  · simp only [indicator_of_mem hy, ← neg_smul, ← fundamentalSolutionComp_neg, neg_sub]
  · simp [indicator_of_notMem hy]

/-- **The derivatives of `T_α[u]` as principal values**: for `u` of class `C¹` on an open `Ω` and
integrable there, `T_α[u]` is differentiable at every `x ∈ Ω` and
`lim_{ε→0⁺} ∫_{Ω, |x−y|>ε} ∂_βE_α(x − y) u(y) dV(y) = ∂_β T_α[u](x) + (δ_{αβ}/m) u(x)`.  Near `x` a
cutoff `χ` splits `u` into `χu`, of class `C¹` with compact support, whose transform is the
convolution `E_α ⋆ χu` (`tendsto_setIntegral_fundamentalSolutionCompDeriv_smul`), and `(1 − χ)ũ`,
which vanishes near `x` and is differentiated under the integral. -/
theorem differentiableAt_teodorescuComp_and_tendsto [CompleteSpace F] (hm : 0 < m)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω)
    (α : Fin m) :
    Integrable (fun y => fundamentalSolutionComp m α (x - y) • Ω.indicator u y) ∧
    DifferentiableAt ℝ (teodorescuComp m Ω α u) x ∧ ∀ β, Tendsto (fun ε =>
      ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
        fundamentalSolutionCompDeriv m α β (x - y) • u y) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single β 1) +
        (if α = β then (m : ℝ)⁻¹ else 0) • u x)) := by
  set k := fundamentalSolutionComp m α
  set ũ := Ω.indicator u with hũ
  have ha := sphereArea_pos hm
  have hũi : Integrable ũ := (integrable_indicator_iff hΩ.measurableSet).2 hui
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  set r := r0 / 3 with hrdef
  have hr : 0 < r := by positivity
  let χ : ContDiffBump x := ⟨r, 2 * r, hr, by linarith⟩
  have hχsupp : tsupport χ ⊆ Ω := by
    rw [χ.tsupport_eq]; exact (closedBall_subset_ball (by simp only [χ]; linarith)).trans hball
  set v : EuclideanPoint m → F := fun y => χ y • u y with hv
  have hvcd : ContDiff ℝ 1 v := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ Ω
    · exact (χ.contDiff.contDiffAt).smul (hu.contDiffAt (hΩ.mem_nhds hy))
    · have : y ∉ tsupport χ := fun h => hy (hχsupp h)
      refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with z hz
      simp [hv, hz]
  have hvs : HasCompactSupport v := χ.hasCompactSupport.smul_right
  have hvũ : ∀ y, v y = χ y • ũ y := fun y => by
    by_cases hy : y ∈ Ω
    · simp [hv, hũ, hy]
    · have : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hχsupp h))
      simp [hv, this]
  set w : EuclideanPoint m → F := fun y => ũ y - v y with hw
  have hw0 : ∀ y, y ∈ closedBall x r → w y = 0 := fun y hy => by
    have h1 : χ y = 1 := χ.one_of_mem_closedBall hy
    simp [hw, hvũ, h1]
  have hvi : Integrable v := hvcd.continuous.integrable_of_hasCompactSupport hvs
  have hwi : Integrable w := hũi.sub hvi
  have hkm : Measurable k := measurable_fundamentalSolutionComp α
  have hfar : ∀ x' y, x' ∈ ball x (r / 2) → w y ≠ 0 → r / 2 < euclideanNorm (x' - y) := by
    intro x' y hx' hy
    have hy' : r < dist y x := by
      by_contra h; exact hy (hw0 y (mem_closedBall.2 (not_lt.1 h)))
    have h1 : dist x' x < r / 2 := hx'
    have h2 : r / 2 < ‖x' - y‖ := by
      rw [← dist_eq_norm]; linarith [dist_triangle y x' x, dist_comm x' y]
    exact h2.trans_le (norm_le_euclideanNorm _)
  have hkw : ∀ x' ∈ ball x (r / 2), Integrable (fun y => k (x' - y) • w y) := fun x' hx' => by
    refine Integrable.mono' (hwi.norm.const_mul ((sphereArea m)⁻¹ * (r / 2) ^ (1 - (m : ℝ))))
      (((hkm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).smul
        hwi.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    by_cases hy : w y = 0
    · simp [hy]
    have hN := hfar x' y hx' hy
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).le.trans
      ((abs_fundamentalSolutionComp_le hm α _).trans ?_)) (norm_nonneg _)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hN.le
      (by linarith)) (by positivity)
  have hkv : ∀ x', Integrable (fun y => k (x' - y) • v y) := fun x' => by
    have h := ((locallyIntegrable_fundamentalSolutionComp hm α).integrable_smul_right_of_hasCompactSupport
      (hvcd.continuous.comp (continuous_const.sub continuous_id))
      (hvs.comp_homeomorph (Homeomorph.subLeft x'))).comp_sub_left x'
    simpa [sub_sub_cancel] using h
  set Gv : EuclideanPoint m → F := fun x' => ∫ y, k (x' - y) • v y with hGvdef
  set Gw : EuclideanPoint m → F := fun x' => ∫ y, k (x' - y) • w y with hGwdef
  have hGv_conv : Gv = convolution k v (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext x'
    rw [convolution_def, hGvdef, ← integral_sub_left_eq_self _ volume x']
    simp [sub_sub_cancel]
  have hGv := hvs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (locallyIntegrable_fundamentalSolutionComp hm α) hvcd x
  rw [← hGv_conv] at hGv
  set C := m * ((1 + m) / (sphereArea m * (r / 2) ^ m)) with hC
  have hsr : ∀ (c : EuclideanPoint m →L[ℝ] ℝ) (f : F),
      ContinuousLinearMap.smulRightL ℝ (EuclideanPoint m) F c f = c.smulRight f := fun c f => by
    ext v; simp [ContinuousLinearMap.smulRightL_apply_apply]
  have hF'bound : ∀ x' y, x' ∈ ball x (r / 2) →
      ‖ContinuousLinearMap.smulRightL ℝ (EuclideanPoint m) F (fderiv ℝ k (x' - y)) (w y)‖ ≤
        C * ‖w y‖ := fun x' y hx' => by
    by_cases hy : w y = 0
    · simp [hy]
    have hN := hfar x' y hx' hy
    have hz : x' - y ≠ 0 := fun h => by
      rw [h] at hN; simp [euclideanNorm, euclideanNormSq] at hN; linarith
    rw [hsr, ContinuousLinearMap.norm_smulRight_apply]
    refine mul_le_mul_of_nonneg_right ((norm_fderiv_fundamentalSolutionComp_le hm α hz).trans ?_)
      (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN.le m) ha.le)) (by positivity)
  have hGw : HasFDerivAt Gw (∫ y, ContinuousLinearMap.smulRightL ℝ (EuclideanPoint m) F
      (fderiv ℝ k (x - y)) (w y)) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x (r / 2))
      (F := fun x' y => k (x' - y) • w y)
      (bound := fun y => C * ‖w y‖) (ball_mem_nhds x (by positivity))
      (Eventually.of_forall fun x' =>
        ((hkm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).smul
        hwi.aestronglyMeasurable) (hkw x (mem_ball_self (by positivity)))
      ((ContinuousLinearMap.smulRightL ℝ (EuclideanPoint m) F).aestronglyMeasurable_comp₂
        (((measurable_fderiv ℝ k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
        hwi.aestronglyMeasurable)
      (Eventually.of_forall fun y x' hx' => hF'bound x' y hx') (hwi.norm.const_mul C)
      (Eventually.of_forall fun y x' hx' => ?_)
    by_cases hy : w y = 0
    · simp only [hy, smul_zero, map_zero]
      exact hasFDerivAt_const _ _
    have hN := hfar x' y hx' hy
    have hz : x' - y ≠ 0 := fun h => by
      rw [h] at hN; simp [euclideanNorm, euclideanNormSq] at hN; linarith
    have hk' : HasFDerivAt (fun x' => k (x' - y)) (fderiv ℝ k (x' - y)) x' := by
      have := (((contDiffAt_fundamentalSolutionComp α hz (k := 1)).differentiableAt
        one_ne_zero).hasFDerivAt).comp x' ((hasFDerivAt_id x').sub_const y)
      simpa [Function.comp_def] using this
    rw [hsr]
    exact hk'.smul_const (w y)
  have hTeq : teodorescuComp m Ω α u =ᶠ[𝓝 x] fun x' => Gv x' + Gw x' := by
    filter_upwards [ball_mem_nhds x (half_pos hr)] with x' hx'
    rw [teodorescuComp_eq_integral hΩ.measurableSet, hGvdef, hGwdef, ← integral_add (hkv x')
      (hkw x' hx')]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [← smul_add, hw, add_sub_cancel]
    rfl
  have hT : HasFDerivAt (teodorescuComp m Ω α u) _ x := (hGv.add hGw).congr_of_eventuallyEq hTeq
  refine ⟨?_, hT.differentiableAt, fun β => ?_⟩
  · refine ((hkv x).add (hkw x (mem_ball_self (by positivity)))).congr
      (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, ← smul_add, hw, add_sub_cancel, hũ]
  set D := fundamentalSolutionCompDeriv m α β with hD
  have hDm : Measurable D := measurable_fundamentalSolutionCompDeriv α β
  have hF'meas := (ContinuousLinearMap.smulRightL ℝ (EuclideanPoint m) F).aestronglyMeasurable_comp₂
    (((measurable_fderiv ℝ k).comp ((measurable_const (a := x)).sub measurable_id)).aestronglyMeasurable
      (μ := volume)) hwi.aestronglyMeasurable
  have hDw : (∫ y, ContinuousLinearMap.smulRightL ℝ (EuclideanPoint m) F (fderiv ℝ k (x - y)) (w y))
      (Pi.single β 1) = ∫ y, D (x - y) • w y := by
    have hF'int : Integrable (fun y => ContinuousLinearMap.smulRightL ℝ (EuclideanPoint m) F
        (fderiv ℝ k (x - y)) (w y)) :=
      (hwi.norm.const_mul C).mono' hF'meas
        (Eventually.of_forall fun y => hF'bound x y (mem_ball_self (by positivity)))
    rw [ContinuousLinearMap.integral_apply hF'int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : w y = 0
    · simp [hy]
    have hN := hfar x y (mem_ball_self (by positivity)) hy
    have hz : x - y ≠ 0 := fun h => by
      rw [h] at hN; simp [euclideanNorm, euclideanNormSq] at hN; linarith
    simp only [hsr, ContinuousLinearMap.smulRight_apply, hD]
    rw [fderiv_fundamentalSolutionComp_single α β hz]
  have hfv : ∀ t, ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (EuclideanPoint m) (k t))
      (fderiv ℝ v (x - t)) = k t • fderiv ℝ v (x - t) := fun t => by
    ext1 z; simp
  have hvint : Integrable fun t => k t • fderiv ℝ v (x - t) :=
    (locallyIntegrable_fundamentalSolutionComp hm α).integrable_smul_right_of_hasCompactSupport
      ((hvcd.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
      ((hvs.fderiv (𝕜 := ℝ)).comp_homeomorph (Homeomorph.subLeft x))
  have hDv : convolution k (fderiv ℝ v) ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (EuclideanPoint m))
      volume x (Pi.single β 1) = ∫ t, k t • fderiv ℝ v (x - t) (Pi.single β 1) := by
    rw [convolution_def]
    simp_rw [hfv]
    rw [ContinuousLinearMap.integral_apply hvint]
    rfl
  -- the principal value of the compactly supported piece
  set g' : EuclideanPoint m → F := fun t => v (x - t) with hg'
  have hg'cd : ContDiff ℝ 1 g' := hvcd.comp (contDiff_const.sub contDiff_id)
  have hg's : HasCompactSupport g' := hvs.comp_homeomorph (Homeomorph.subLeft x)
  have hg'd : ∀ t, fderiv ℝ g' t (Pi.single β 1) = -fderiv ℝ v (x - t) (Pi.single β 1) := fun t => by
    have h := ((hvcd.differentiable one_ne_zero (x - t)).hasFDerivAt).comp t
      ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
    rw [show g' = v ∘ fun t => x - t from rfl, h.fderiv]
    simp
  have hg'0 : g' 0 = u x := by
    simp [hg', hv, χ.one_of_mem_closedBall (mem_closedBall_self hr.le)]
  have hlimv := tendsto_setIntegral_fundamentalSolutionCompDeriv_smul hm α β hg'cd hg's
  simp only [hg'd, smul_neg, integral_neg, neg_neg, hg'0] at hlimv
  have hS : ∀ ε, MeasurableSet {y : EuclideanPoint m | ε < euclideanNorm (x - y)} := fun ε =>
    measurableSet_lt measurable_const (continuous_euclideanNorm.comp
      (continuous_const.sub continuous_id)).measurable
  have hDint : ∀ ε, 0 < ε → ∀ f : EuclideanPoint m → F, Integrable f →
      IntegrableOn (fun y => D (x - y) • f y) {y | ε < euclideanNorm (x - y)} := by
    intro ε hε f hf
    refine Integrable.mono' ((hf.norm.const_mul ((1 + m) / (sphereArea m * ε ^ m))).integrableOn)
      (((hDm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).smul
        hf.aestronglyMeasurable).restrict ?_
    refine (ae_restrict_iff' (hS ε)).2 (Eventually.of_forall fun y (hy : ε < _) => ?_)
    have hy0 : x - y ≠ 0 := fun h => by
      rw [h] at hy; simp [euclideanNorm, euclideanNormSq] at hy; linarith
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((abs_fundamentalSolutionCompDeriv_le hm α β hy0).trans ?_)
      (norm_nonneg _)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hy.le m) ha.le)
  have hpv : ∀ ε, 0 < ε → ε < r →
      ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω, D (x - y) • u y =
        (∫ t in {t | ε < euclideanNorm t}, D t • g' t) + ∫ y, D (x - y) • w y := by
    intro ε hε hεr
    have h1 : ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω, D (x - y) • u y =
        ∫ y in {y | ε < euclideanNorm (x - y)}, D (x - y) • v y + D (x - y) • w y := by
      rw [← setIntegral_indicator hΩ.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [← smul_add, hw, add_sub_cancel, hũ]
      by_cases hy : y ∈ Ω <;> simp [hy]
    have h2 : ∫ y in {y | ε < euclideanNorm (x - y)}, D (x - y) • w y = ∫ y, D (x - y) • w y := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      have hy' : euclideanNorm (x - y) ≤ ε := not_lt.1 hy
      have : w y = 0 := hw0 y (mem_closedBall.2 (by
        rw [dist_eq_norm, ← norm_neg, neg_sub]
        exact ((norm_le_euclideanNorm _).trans hy').trans hεr.le))
      simp [this]
    have h3 : ∫ y in {y | ε < euclideanNorm (x - y)}, D (x - y) • v y =
        ∫ t in {t | ε < euclideanNorm t}, D t • g' t := by
      have h := (volume.measurePreserving_sub_left x).setIntegral_preimage_emb
        (Homeomorph.subLeft x).measurableEmbedding (fun y => D (x - y) • v y)
        {y | ε < euclideanNorm (x - y)}
      simp only [sub_sub_cancel] at h
      rw [← h, show (fun t => x - t) ⁻¹' {y : EuclideanPoint m | ε < euclideanNorm (x - y)} =
        {t | ε < euclideanNorm t} by ext t; simp]
    rw [h1, integral_add (hDint ε hε v hvi) (hDint ε hε w hwi), h2, h3]
  have hval : fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single β 1) +
      (if α = β then (m : ℝ)⁻¹ else 0) • u x =
      ((∫ t, k t • fderiv ℝ v (x - t) (Pi.single β 1)) +
        (if α = β then (m : ℝ)⁻¹ else 0) • u x) + ∫ y, D (x - y) • w y := by
    rw [hT.fderiv, _root_.add_apply, hDv, hDw]
    abel
  rw [hval]
  refine (hlimv.add tendsto_const_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  exact (hpv ε hε.1 hε.2).symm

/-! ## The dot and wedge parts of the inversion -/

theorem fundamentalSolutionCompDeriv_comm (α β : Fin m) (z : EuclideanPoint m) :
    fundamentalSolutionCompDeriv m α β z = fundamentalSolutionCompDeriv m β α z := by
  simp only [fundamentalSolutionCompDeriv, eq_comm (a := α), mul_comm (z α)]

theorem fundamentalSolutionCompDeriv_neg (α β : Fin m) (z : EuclideanPoint m) :
    fundamentalSolutionCompDeriv m α β (-z) = fundamentalSolutionCompDeriv m α β z := by
  simp only [fundamentalSolutionCompDeriv, euclideanNorm_neg, Pi.neg_apply, neg_mul_neg]

/-- `∑_α ∂_αE_α = 0` off the origin (and, with `1/0 = 0`, at it). -/
theorem sum_fundamentalSolutionCompDeriv_self (z : EuclideanPoint m) :
    ∑ α, fundamentalSolutionCompDeriv m α α z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [fundamentalSolutionCompDeriv, euclideanNorm, euclideanNormSq]
    tauto
  have hN := euclideanNorm_pos_of_ne_zero hz
  have hs : ∑ α, z α * z α = euclideanNorm z ^ 2 := by
    rw [sq_euclideanNorm, euclideanNormSq]; simp [sq]
  simp only [fundamentalSolutionCompDeriv, ↓reduceIte, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    hs]
  rw [pow_add]
  field_simp
  ring

/-- `∂_βE_α(x − y) f(y)` is integrable off `|x − y| ≤ ε`. -/
theorem integrableOn_fundamentalSolutionCompDeriv_smul (hm : 0 < m) (α β : Fin m)
    {f : EuclideanPoint m → F} {s : Set (EuclideanPoint m)} (hs : MeasurableSet s)
    (hf : IntegrableOn f s) (x : EuclideanPoint m) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => fundamentalSolutionCompDeriv m α β (x - y) • f y)
      ({y | ε < euclideanNorm (x - y)} ∩ s) := by
  have ha := sphereArea_pos hm
  have hS : MeasurableSet {y : EuclideanPoint m | ε < euclideanNorm (x - y)} :=
    measurableSet_lt measurable_const (continuous_euclideanNorm.comp
      (continuous_const.sub continuous_id)).measurable
  refine Integrable.mono' (IntegrableOn.mono_set (hf.norm.const_mul ((1 + m) / (sphereArea m * ε ^ m)))
    inter_subset_right) ((((measurable_fundamentalSolutionCompDeriv α β).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable).smul
        (hf.mono_set inter_subset_right).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' (hS.inter hs)).2 (Eventually.of_forall fun y hy => ?_)
  have hy' : ε < euclideanNorm (x - y) := hy.1
  have hy0 : x - y ≠ 0 := fun h => by
    rw [h] at hy'; simp [euclideanNorm, euclideanNormSq] at hy'; linarith
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ((abs_fundamentalSolutionCompDeriv_le hm α β hy0).trans ?_)
    (norm_nonneg _)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hy'.le m) ha.le)

/-- **`∂_β T_α[u] = ∂_α T_β[u]`** in `Ω`: each term of `∂ ∧ T[u]` vanishes. -/
theorem fderiv_teodorescuComp_comm [CompleteSpace F] (hm : 0 < m) {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) {u : EuclideanPoint m → F} (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω)
    {x : EuclideanPoint m} (hx : x ∈ Ω) (α β : Fin m) :
    fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single β 1) =
      fderiv ℝ (teodorescuComp m Ω β u) x (Pi.single α 1) := by
  have h1 := (differentiableAt_teodorescuComp_and_tendsto hm hΩ hu hui hx α).2.2 β
  have h2 := (differentiableAt_teodorescuComp_and_tendsto hm hΩ hu hui hx β).2.2 α
  simp_rw [fundamentalSolutionCompDeriv_comm β α] at h2
  have h := tendsto_nhds_unique h1 h2
  rw [show (if β = α then (m : ℝ)⁻¹ else 0) = if α = β then (m : ℝ)⁻¹ else 0 by
    simp only [eq_comm]] at h
  exact add_right_cancel h

/-- **`−∑_α ∂_α T_α[u] = u`** in `Ω`: the dot part of `∂ T[u]` is `u`. -/
theorem neg_sum_fderiv_teodorescuComp [CompleteSpace F] (hm : 0 < m) {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) {u : EuclideanPoint m → F} (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω)
    {x : EuclideanPoint m} (hx : x ∈ Ω) :
    -∑ α, fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single α 1) = u x := by
  have h := tendsto_finsetSum Finset.univ fun α _ =>
    (differentiableAt_teodorescuComp_and_tendsto hm hΩ hu hui hx α).2.2 α
  have h0 : Tendsto (fun ε => ∑ α, ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
      fundamentalSolutionCompDeriv m α α (x - y) • u y) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← integral_finsetSum _ fun α _ =>
      integrableOn_fundamentalSolutionCompDeriv_smul hm α α hΩ.measurableSet hui x hε]
    simp [← Finset.sum_smul, sum_fundamentalSolutionCompDeriv_self]
  have h' := tendsto_nhds_unique h h0
  simp only [↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at h'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm', one_smul] at h'
  exact (add_eq_zero_iff_neg_eq.1 h')

/-- **The derivatives of `∫_Ω E_α(y − x) u(y) dV(y)` as principal values** [BDeSLES12b, (9)–(10)]:
`∂_{x_β} ∫_Ω E_α(y − x) u(y) dV(y) = (δ_{αβ}/m) u(x) + pv ∫_Ω ∂_{x_β}E_α(y − x) u(y) dV(y)`. -/
theorem tendsto_setIntegral_fderiv_fundamentalSolutionComp_smul [CompleteSpace F] (hm : 0 < m)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω)
    (α β : Fin m) :
    Tendsto (fun ε => ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
        fderiv ℝ (fun x' => fundamentalSolutionComp m α (y - x')) x (Pi.single β 1) • u y)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fun x' => ∫ y in Ω, fundamentalSolutionComp m α (y - x') • u y) x
        (Pi.single β 1) - (if α = β then (m : ℝ)⁻¹ else 0) • u x)) := by
  have h := ((differentiableAt_teodorescuComp_and_tendsto hm hΩ hu hui hx α).2.2 β).neg
  have hfun : (fun x' => ∫ y in Ω, fundamentalSolutionComp m α (y - x') • u y) =
      fun x' => -teodorescuComp m Ω α u x' := by
    funext x'; rw [teodorescuComp, neg_neg]
  rw [hfun, fderiv_fun_neg, _root_.neg_apply, sub_eq_add_neg, ← neg_add]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← integral_neg]
  refine setIntegral_congr_fun ((measurableSet_lt measurable_const (continuous_euclideanNorm.comp
    (continuous_const.sub continuous_id)).measurable).inter hΩ.measurableSet) fun y hy => ?_
  have hy' : ε < euclideanNorm (x - y) := hy.1
  have hz : y - x ≠ 0 := fun h => by
    rw [← neg_sub, h, neg_zero] at hy'; simp [euclideanNorm, euclideanNormSq] at hy'; linarith
  have hd : HasFDerivAt (fun x' => fundamentalSolutionComp m α (y - x'))
      ((fderiv ℝ (fundamentalSolutionComp m α) (y - x)).comp (-ContinuousLinearMap.id ℝ _)) x := by
    have := (((contDiffAt_fundamentalSolutionComp α hz (k := 1)).differentiableAt
      one_ne_zero).hasFDerivAt).comp x ((hasFDerivAt_const y x).sub (hasFDerivAt_id x))
    simpa [Function.comp_def, sub_eq_add_neg] using this
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg, fderiv_fundamentalSolutionComp_single α β hz,
    neg_smul]
  rw [← neg_sub, fundamentalSolutionCompDeriv_neg]

/-! ## The finite parts -/

variable (m) in
/-- **The finite part `Fp ∫_Ω K(x − y) u(y) dV(y)`** of a kernel `K` homogeneous of degree `−m`, the
value at `x` of the convolution of the distribution `Fp K` with the extension `ũ` of `u` by `0`: with
the radial finite part `Fp r₊^{−1}` of the half-line cut at `r = 1` (`pseudofunction`),
`∫_{|x−y|<1} K(x − y)(ũ(y) − ũ(x)) dV(y) + ∫_{|x−y|≥1} K(x − y) ũ(y) dV(y)`. -/
def finitePartIntegral (K : EuclideanPoint m → ℝ) (Ω : Set (EuclideanPoint m))
    (u : EuclideanPoint m → F) (x : EuclideanPoint m) : F :=
  (∫ y in {y | euclideanNorm (x - y) < 1}, K (x - y) • (Ω.indicator u y - Ω.indicator u x)) +
    ∫ y in {y | 1 ≤ euclideanNorm (x - y)}, K (x - y) • Ω.indicator u y

/-- `∂_βE_α = −δ_{αβ}(1/a_m)/r^m + (m/a_m) z_αz_β/r^{m+2}`. -/
theorem fundamentalSolutionCompDeriv_eq (α β : Fin m) (z : EuclideanPoint m) :
    fundamentalSolutionCompDeriv m α β z =
      -(if α = β then (sphereArea m)⁻¹ else 0) * (euclideanNorm z ^ m)⁻¹ +
        m / sphereArea m * (z α * z β / euclideanNorm z ^ (m + 2)) := by
  rw [fundamentalSolutionCompDeriv]; split_ifs <;> ring

/-- **The derivatives of `T_α[u]` with finite parts** [BDeSLES12b, (7)–(8)]: for `u` of class `C¹` on
an open `Ω` and integrable there, and `x ∈ Ω`,
`∂_βT_α[u](x) = −(δ_{αβ}/m) u(x) − (δ_{αβ}/a_m) Fp ∫_Ω u(y)/|x − y|^m dV(y)
  + (m/a_m) Fp ∫_Ω (x_α − y_α)(x_β − y_β)/|x − y|^{m+2} u(y) dV(y)`. -/
theorem fderiv_teodorescuComp_eq_finitePart [CompleteSpace F] (hm : 0 < m)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω) {x : EuclideanPoint m} (hx : x ∈ Ω)
    (α β : Fin m) :
    fderiv ℝ (teodorescuComp m Ω α u) x (Pi.single β 1) =
      -(if α = β then (m : ℝ)⁻¹ else 0) • u x -
        (if α = β then (sphereArea m)⁻¹ else 0) •
          finitePartIntegral m (fun z => (euclideanNorm z ^ m)⁻¹) Ω u x +
        (m / sphereArea m) •
          finitePartIntegral m (fun z => z α * z β / euclideanNorm z ^ (m + 2)) Ω u x := by
  set ũ := Ω.indicator u with hũ
  set D := fundamentalSolutionCompDeriv m α β with hD
  set K0 : EuclideanPoint m → ℝ := fun z => (euclideanNorm z ^ m)⁻¹ with hK0
  set K2 : EuclideanPoint m → ℝ := fun z => z α * z β / euclideanNorm z ^ (m + 2) with hK2
  set c0 := if α = β then (sphereArea m)⁻¹ else 0 with hc0
  set c2 := (m : ℝ) / sphereArea m with hc2
  have hDK : ∀ z, D z = -c0 * K0 z + c2 * K2 z := fun z => fundamentalSolutionCompDeriv_eq α β z
  have ha := sphereArea_pos hm
  have hũi : Integrable ũ := (integrable_indicator_iff hΩ.measurableSet).2 hui
  have hũx : ũ x = u x := indicator_of_mem hx u
  -- the kernels are bounded by `|z|^{−m}`
  have hK0b : ∀ z, |K0 z| ≤ (euclideanNorm z ^ m)⁻¹ := fun z => by
    rw [abs_of_nonneg (by have := euclideanNorm_nonneg z; positivity)]
  have hK2b : ∀ z, |K2 z| ≤ (euclideanNorm z ^ m)⁻¹ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hK2, euclideanNorm, euclideanNormSq, zero_pow (show m + 2 ≠ 0 by omega)]
    have hN := euclideanNorm_pos_of_ne_zero hz
    rw [hK2, abs_div, abs_of_pos (pow_pos hN _), div_le_iff₀ (pow_pos hN _), pow_add, ← mul_assoc,
      inv_mul_cancel₀ (pow_pos hN m).ne', one_mul, abs_mul, sq]
    exact mul_le_mul (abs_apply_le_euclideanNorm z α) (abs_apply_le_euclideanNorm z β)
      (abs_nonneg _) (euclideanNorm_nonneg z)
  have hK0m : Measurable K0 := by
    have := continuous_euclideanNorm (n := m); simp only [hK0]; fun_prop
  have hK2m : Measurable K2 := by
    have := continuous_euclideanNorm (n := m); simp only [hK2]; fun_prop
  -- the local Lipschitz bound
  obtain ⟨Lc, t, ht, hL⟩ := (hu.contDiffAt (hΩ.mem_nhds hx)).exists_lipschitzOnWith
  obtain ⟨δ0, hδ0, hδsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht (hΩ.mem_nhds hx))
  have hlip : ∀ y, euclideanNorm (x - y) < δ0 → ‖ũ y - ũ x‖ ≤ Lc * euclideanNorm (x - y) := by
    intro y hy
    have hyb : y ∈ ball x δ0 := by
      rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub]
      exact (norm_le_euclideanNorm _).trans_lt hy
    have hyt := hδsub hyb
    rw [hũ, indicator_of_mem hyt.2, indicator_of_mem hx]
    refine (hL.norm_sub_le hyt.1 (mem_of_mem_nhds ht)).trans ?_
    rw [← norm_neg, neg_sub]
    exact mul_le_mul_of_nonneg_left (norm_le_euclideanNorm _) (by positivity)
  have hmp := volume.measurePreserving_sub_left x
  have hme := (Homeomorph.subLeft x).measurableEmbedding
  have hNc : Continuous fun y : EuclideanPoint m => euclideanNorm (x - y) :=
    continuous_euclideanNorm.comp (continuous_const.sub continuous_id)
  have hB1m : MeasurableSet {y : EuclideanPoint m | euclideanNorm (x - y) < 1} :=
    measurableSet_lt hNc.measurable measurable_const
  have hO1m : MeasurableSet {y : EuclideanPoint m | 1 ≤ euclideanNorm (x - y)} :=
    measurableSet_le measurable_const hNc.measurable
  have hC1 : IsCompact {y : EuclideanPoint m | euclideanNorm (x - y) ≤ 1} := by
    have h := isCompact_euclideanNorm_sub_le x 1
    have he : {y : EuclideanPoint m | euclideanNorm (x - y) ≤ 1} =
        {y | euclideanNorm (y - x) ≤ 1} := by
      ext y; simp only [mem_ofPred_eq]; rw [← euclideanNorm_neg, neg_sub]
    rw [he]; exact h
  have hB1fin : volume {y : EuclideanPoint m | euclideanNorm (x - y) < 1} ≠ ⊤ :=
    ((measure_mono (s := {y : EuclideanPoint m | euclideanNorm (x - y) < 1})
      (t := {y | euclideanNorm (x - y) ≤ 1}) fun _ hy => le_of_lt (show _ < (1 : ℝ) from hy)).trans_lt
      hC1.measure_lt_top).ne
  have hrpow : IntegrableOn (fun y => euclideanNorm (x - y) ^ (1 - (m : ℝ)))
      {y | euclideanNorm (x - y) < 1} := by
    have h0 : IntegrableOn (fun t : EuclideanPoint m => euclideanNorm t ^ (1 - (m : ℝ)))
        {t | euclideanNorm t ≤ 1} :=
      (locallyIntegrable_euclideanNorm_rpow_one_sub hm).integrableOn_isCompact
        (by simpa using isCompact_euclideanNorm_sub_le (0 : EuclideanPoint m) 1)
    have h1 := (hmp.integrableOn_comp_preimage hme).2 h0
    exact h1.mono_set fun y (hy : _ < 1) => show euclideanNorm (x - y) ≤ 1 from hy.le
  have hKloc : ∀ K : EuclideanPoint m → ℝ, Measurable K → (∀ z, |K z| ≤ (euclideanNorm z ^ m)⁻¹) →
      IntegrableOn (fun y => K (x - y) • (ũ y - ũ x)) {y | euclideanNorm (x - y) < 1} := by
    intro K hKm hKb
    have hb : IntegrableOn (fun y => (Lc : ℝ) * euclideanNorm (x - y) ^ (1 - (m : ℝ)) +
        (δ0 ^ m)⁻¹ * (‖ũ y‖ + ‖ũ x‖)) {y | euclideanNorm (x - y) < 1} :=
      (hrpow.const_mul _).add ((hũi.norm.integrableOn.add (integrableOn_const hB1fin)).const_mul _)
    refine hb.mono' ((hKm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
        (hũi.aestronglyMeasurable.sub aestronglyMeasurable_const)).restrict
      (Eventually.of_forall fun y => ?_)
    have hpos : 0 ≤ (Lc : ℝ) * euclideanNorm (x - y) ^ (1 - (m : ℝ)) :=
      mul_nonneg Lc.2 (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
    have hpos2 : 0 ≤ (δ0 ^ m)⁻¹ * (‖ũ y‖ + ‖ũ x‖) := by positivity
    rw [norm_smul, Real.norm_eq_abs]
    rcases eq_or_ne (x - y) 0 with h0 | h0
    · have : |K (x - y)| = 0 := le_antisymm ((hKb _).trans (by
        rw [h0]; simp [euclideanNorm, euclideanNormSq, zero_pow hm.ne'])) (abs_nonneg _)
      rw [this, zero_mul]; positivity
    have hN := euclideanNorm_pos_of_ne_zero h0
    by_cases hδ : euclideanNorm (x - y) < δ0
    · calc |K (x - y)| * ‖ũ y - ũ x‖ ≤ (euclideanNorm (x - y) ^ m)⁻¹ *
            (Lc * euclideanNorm (x - y)) :=
            mul_le_mul (hKb _) (hlip y hδ) (norm_nonneg _) (by positivity)
        _ = Lc * euclideanNorm (x - y) ^ (1 - (m : ℝ)) := by
            rw [Real.rpow_sub hN, Real.rpow_one, Real.rpow_natCast]; field_simp
        _ ≤ _ := le_add_of_nonneg_right hpos2
    · calc |K (x - y)| * ‖ũ y - ũ x‖ ≤ (δ0 ^ m)⁻¹ * (‖ũ y‖ + ‖ũ x‖) :=
            mul_le_mul ((hKb _).trans (inv_anti₀ (by positivity)
              (pow_le_pow_left₀ hδ0.le (not_lt.1 hδ) m))) (norm_sub_le _ _) (norm_nonneg _)
              (by positivity)
        _ ≤ _ := le_add_of_nonneg_left hpos
  have hKfar : ∀ K : EuclideanPoint m → ℝ, Measurable K → (∀ z, |K z| ≤ (euclideanNorm z ^ m)⁻¹) →
      IntegrableOn (fun y => K (x - y) • ũ y) {y | 1 ≤ euclideanNorm (x - y)} := by
    intro K hKm hKb
    refine hũi.norm.integrableOn.mono' ((hKm.comp (measurable_const.sub
      measurable_id)).aestronglyMeasurable.smul hũi.aestronglyMeasurable).restrict
      ((ae_restrict_iff' hO1m).2 (Eventually.of_forall fun y (hy : 1 ≤ _) => ?_))
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (norm_nonneg _) ((hKb _).trans ?_)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hy)
  -- the finite parts combined
  set g : EuclideanPoint m → F := fun y => D (x - y) • (ũ y - ũ x) with hg
  have hgi : IntegrableOn g {y | euclideanNorm (x - y) < 1} := by
    have h := ((hKloc K0 hK0m hK0b).smul (-c0)).add ((hKloc K2 hK2m hK2b).smul c2)
    refine IntegrableOn.congr_fun h (fun y _ => ?_) hB1m
    simp only [hg, hDK, add_smul, smul_smul, Pi.add_apply, Pi.smul_apply]
  have hfi : IntegrableOn (fun y => D (x - y) • ũ y) {y | 1 ≤ euclideanNorm (x - y)} := by
    have h := ((hKfar K0 hK0m hK0b).smul (-c0)).add ((hKfar K2 hK2m hK2b).smul c2)
    refine IntegrableOn.congr_fun h (fun y _ => ?_) hO1m
    simp only [hDK, add_smul, smul_smul, Pi.add_apply, Pi.smul_apply]
  have hL : -c0 • finitePartIntegral m K0 Ω u x + c2 • finitePartIntegral m K2 Ω u x =
      (∫ y in {y | euclideanNorm (x - y) < 1}, g y) +
        ∫ y in {y | 1 ≤ euclideanNorm (x - y)}, D (x - y) • ũ y := by
    have e1 : ∫ y in {y | euclideanNorm (x - y) < 1}, g y =
        -c0 • (∫ y in {y | euclideanNorm (x - y) < 1}, K0 (x - y) • (ũ y - ũ x)) +
          c2 • ∫ y in {y | euclideanNorm (x - y) < 1}, K2 (x - y) • (ũ y - ũ x) := by
      have i1 : IntegrableOn (fun a => -c0 • (K0 (x - a) • (ũ a - ũ x)))
          {y | euclideanNorm (x - y) < 1} := (hKloc K0 hK0m hK0b).smul (-c0)
      have i2 : IntegrableOn (fun a => c2 • (K2 (x - a) • (ũ a - ũ x)))
          {y | euclideanNorm (x - y) < 1} := (hKloc K2 hK2m hK2b).smul c2
      rw [← integral_smul, ← integral_smul, ← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hg, hDK, add_smul, smul_smul]
    have e2 : ∫ y in {y | 1 ≤ euclideanNorm (x - y)}, D (x - y) • ũ y =
        -c0 • (∫ y in {y | 1 ≤ euclideanNorm (x - y)}, K0 (x - y) • ũ y) +
          c2 • ∫ y in {y | 1 ≤ euclideanNorm (x - y)}, K2 (x - y) • ũ y := by
      have i1 : IntegrableOn (fun a => -c0 • (K0 (x - a) • ũ a))
          {y | 1 ≤ euclideanNorm (x - y)} := (hKfar K0 hK0m hK0b).smul (-c0)
      have i2 : IntegrableOn (fun a => c2 • (K2 (x - a) • ũ a))
          {y | 1 ≤ euclideanNorm (x - y)} := (hKfar K2 hK2m hK2b).smul c2
      rw [← integral_smul, ← integral_smul, ← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hDK, add_smul, smul_smul]
    rw [e1, e2]
    simp only [finitePartIntegral, smul_add, ← hũ]
    abel
  have hmain := (differentiableAt_teodorescuComp_and_tendsto hm hΩ hu hui hx α).2.2 β
  have hBm : ∀ ε : ℝ, MeasurableSet {y : EuclideanPoint m | euclideanNorm (x - y) ≤ ε} := fun ε =>
    measurableSet_le hNc.measurable measurable_const
  have hAm : ∀ ε : ℝ, MeasurableSet {y : EuclideanPoint m | ε < euclideanNorm (x - y) ∧
      euclideanNorm (x - y) < 1} := fun ε =>
    (measurableSet_lt measurable_const hNc.measurable).inter hB1m
  have hvol : Tendsto (fun ε => volume {y : EuclideanPoint m | euclideanNorm (x - y) ≤ ε})
      (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_volume_euclideanNorm_le hm).congr fun ε => ?_
    rw [← hmp.measure_preimage (measurableSet_le continuous_euclideanNorm.measurable
      measurable_const).nullMeasurableSet]
    rfl
  have hgB : Integrable ({y | euclideanNorm (x - y) < 1}.indicator g) :=
    (integrable_indicator_iff hB1m).2 hgi
  have hsmall := hgB.tendsto_setIntegral_nhds_zero hvol
  have hpv : ∀ ε, 0 < ε → ε < 1 →
      ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω, D (x - y) • u y =
        (∫ y in {y | euclideanNorm (x - y) < 1}, g y) +
          (∫ y in {y | 1 ≤ euclideanNorm (x - y)}, D (x - y) • ũ y) -
            ∫ y in {y | euclideanNorm (x - y) ≤ ε}, {y | euclideanNorm (x - y) < 1}.indicator g y := by
    intro ε hε hε1
    have h1 : ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω, D (x - y) • u y =
        ∫ y in {y | ε < euclideanNorm (x - y)}, D (x - y) • ũ y := by
      rw [← setIntegral_indicator hΩ.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Ω <;> simp [hy, hũ]
    have hA : {y : EuclideanPoint m | ε < euclideanNorm (x - y)} =
        {y | ε < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < 1} ∪
          {y | 1 ≤ euclideanNorm (x - y)} := by
      ext y; simp only [mem_ofPred_eq, mem_union]
      constructor
      · intro h; by_cases h' : euclideanNorm (x - y) < 1
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr (not_lt.1 h')
      · rintro (h | h)
        · exact h.1
        · linarith
    have hSi : IntegrableOn (fun y => D (x - y) • ũ y) {y | ε < euclideanNorm (x - y)} := by
      have h := integrableOn_fundamentalSolutionCompDeriv_smul hm α β MeasurableSet.univ
        hũi.integrableOn x hε
      rwa [inter_univ] at h
    have hAi : IntegrableOn (fun y => D (x - y) • ũ y)
        {y | ε < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < 1} :=
      hSi.mono_set fun y hy => hy.1
    have hci : IntegrableOn (fun y => D (x - y) • ũ x)
        {y | ε < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < 1} :=
      (integrableOn_fundamentalSolutionCompDeriv_smul hm α β hB1m
        (integrableOn_const (C := ũ x) hB1fin) x hε).mono_set fun y hy => ⟨hy.1, hy.2⟩
    have hdisj : Disjoint {y : EuclideanPoint m | ε < euclideanNorm (x - y) ∧
        euclideanNorm (x - y) < 1} {y | 1 ≤ euclideanNorm (x - y)} :=
      Set.disjoint_left.2 fun y h1 h2 => absurd h1.2 (not_lt.2 h2)
    rw [h1, hA, setIntegral_union hdisj hO1m hAi hfi]
    have hann : ∫ y in {y | ε < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < 1},
        D (x - y) = 0 :=
      (hmp.setIntegral_preimage_emb hme D {t | ε < euclideanNorm t ∧ euclideanNorm t < 1}).trans
        (integral_annulus_fundamentalSolutionCompDeriv hm α β hε hε1)
    have h2 : ∫ y in {y | ε < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < 1},
        D (x - y) • ũ y = ∫ y in {y | ε < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < 1}, g y := by
      simp only [hg, smul_sub]
      rw [integral_sub hAi hci, integral_smul_const, hann, zero_smul, sub_zero]
    have hBA : {y : EuclideanPoint m | euclideanNorm (x - y) < 1} =
        {y | euclideanNorm (x - y) ≤ ε} ∪
          {y | ε < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < 1} := by
      ext y; simp only [mem_ofPred_eq, mem_union]
      constructor
      · intro h; by_cases h' : euclideanNorm (x - y) ≤ ε
        · exact Or.inl h'
        · exact Or.inr ⟨not_le.1 h', h⟩
      · rintro (h | h)
        · linarith
        · exact h.2
    have h3 : ∫ y in {y | euclideanNorm (x - y) < 1}, g y =
        (∫ y in {y | euclideanNorm (x - y) ≤ ε}, {y | euclideanNorm (x - y) < 1}.indicator g y) +
          ∫ y in {y | ε < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < 1}, g y := by
      rw [setIntegral_congr_fun (hBm ε) fun y (hy : _ ≤ ε) => indicator_of_mem
        (show euclideanNorm (x - y) < 1 from lt_of_le_of_lt hy hε1) g]
      have hd : Disjoint {y : EuclideanPoint m | euclideanNorm (x - y) ≤ ε}
          {y | ε < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < 1} :=
        Set.disjoint_left.2 fun y h1 h2 =>
          absurd (show euclideanNorm (x - y) ≤ ε from h1)
            (not_le.2 (show ε < euclideanNorm (x - y) ∧ _ from h2).1)
      have hi1 : IntegrableOn g {y | euclideanNorm (x - y) ≤ ε} :=
        hgi.mono_set fun y hy => show euclideanNorm (x - y) < 1 from
          lt_of_le_of_lt (show euclideanNorm (x - y) ≤ ε from hy) hε1
      have hi2 : IntegrableOn g {y | ε < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < 1} :=
        hgi.mono_set fun y hy => show euclideanNorm (x - y) < 1 from
          (show ε < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < 1 from hy).2
      rw [← setIntegral_union hd (hAm ε) hi1 hi2, ← hBA]
    rw [h2, h3]
    abel
  have hlim : Tendsto (fun ε => ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω, D (x - y) • u y)
      (𝓝[>] 0) (𝓝 (-c0 • finitePartIntegral m K0 Ω u x + c2 • finitePartIntegral m K2 Ω u x)) := by
    rw [hL]
    have h := (tendsto_const_nhds (x := (∫ y in {y | euclideanNorm (x - y) < 1}, g y) +
      ∫ y in {y | 1 ≤ euclideanNorm (x - y)}, D (x - y) • ũ y)).sub hsmall
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    exact (hpv ε hε.1 hε.2).symm
  have h := tendsto_nhds_unique hmain hlim
  rw [eq_sub_of_add_eq h]
  simp only [neg_smul]
  abel


end CliffordAnalysis
