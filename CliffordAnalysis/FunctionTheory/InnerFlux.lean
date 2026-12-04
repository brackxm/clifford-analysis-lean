/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.OuterBasis

/-!
# The Taylor coefficients of a homogeneous monogenic are fluxes against `∂ᵢ E`

[DSS92, II.1.5.7 (i), p. 176]: for the basis `V_α` of the inner and `W_β` of the outer spherical
monogenics, `∫_{∂B(R)} W_β dσ V_α = δ_{αβ}`. The source's proof is Cauchy's formula
`V_α(z) = ∫ E(u − z) dσ_u V_α(u)` differentiated at `z = 0`, with `∂^β V_α(0) = δ_{αβ}`. In this
library's model on `ℝ^{n+1}` the statement is about every entire monogenic `V` homogeneous of
degree `k` and the derivatives `∂ᵢ E = ∂_{i₁} ⋯ ∂_{iₖ} E` of the Cauchy kernel (`cauchyKernelPartial`),
`n ≥ 1`:

* **the Taylor coefficients are the fluxes**:
  `V(x) = ∑ᵢ (∏ⱼ −x_{iⱼ})/k! · (−σ⁻¹) ∫_{|y|=R} ∂ᵢ E dσ V` on every sphere
  (`cliffordCoordinates_eq_sum_ballFluxMul_cauchyKernelPartial`,
  `cliffordCoordinates_eq_sum_ballFluxMul_cauchyKernelPartial_of_pos`) — the source's identity
  `∂^β V(0) = ∫ W_β dσ V`, written through the Taylor expansion of `V`;
* **only equal degrees pair**: `∫_{|y|=R} ∂ᵢ E dσ V = 0` when `i` has length `t ≠ k`
  (`ballFluxMul_cauchyKernelPartial_eq_zero_of_ne`); the flux is the same on every sphere
  (`ballFluxMul_cauchyKernelPartial_eq_ballFluxMul_one`) and scales as `R^{k−t}`.

The proof follows `exists_eq_sum_cauchyKernelPartial_of_isOuterSphericalMonogenic` inside the
sphere: Cauchy's formula at `t x` (`ballFluxMul_fundamentalSolution_sub`), the expansion
`E(u − t x) = ∑ⱼ tʲ qⱼ(x, u)` on `|u| = 1` (`hasSum_laurentKernel`, `laurentKernel_smul`), termwise
integration, and the coefficient of `tᵏ` (`eq_of_hasSum_pow_smul`), `V(t x) = tᵏ V(x)`; then
`q_k(x, u)` in the derivatives (`laurentKernel_eq_sum_iteratedFDeriv`).

Part (ii), `∫ W dσ W = 0`, is `ballFluxMul_cauchyKernelPartial_eq_zero`
(`FunctionTheory/OuterBasis.lean`), and `∫ V dσ V = 0` for entire two-sided monogenics is
`ballFluxMul_eq_zero_of_entire`. The basis `V_α` of the source's Cauchy–Kovalevskaya model is not
transported to this model, so the `δ_{αβ}` form itself is not stated; in kernel form, `−σ⁻¹ ∫ qₜ dσ
V = δₜₗ V`, it is `ballFluxMul_laurentKernel_eq_ite` in
`FunctionTheory/CauchyKernelPartialHarmonic.lean`, and in derivative form
`ballFluxMul_cauchyKernelPartial_eq_ite` in `FunctionTheory/TaylorCoefficientFlux.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The inner reproducing formula** [DSS92, II.1.5.7 (i), p. 176], `n ≥ 1`: an entire monogenic
`V`, homogeneous of degree `k`, is `V(x) = ∑ᵢ (∏ⱼ −x_{iⱼ})/k! · (−σ⁻¹) ∫_{|y|=1} ∂_{i₁} ⋯ ∂_{iₖ} E dσ V`. -/
theorem cliffordCoordinates_eq_sum_ballFluxMul_cauchyKernelPartial (hn : 1 ≤ n) {k : ℕ}
    {V : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hVc : CliffordContDiffOn 1 V univ) (hVD : ∀ x, smoothDirac V x = 0)
    (hVh : ∀ s : ℝ, 0 < s → ∀ y, V (s • y) = s ^ k • V y) (x : EuclideanPoint (n + 1)) :
    cliffordCoordinates V x = ∑ i : Fin k → Fin (n + 1),
      ((k.factorial : ℝ)⁻¹ * ∏ m, -x (i m)) •
        ((-((sphereMeasure (n + 1)).real univ)⁻¹) •
          ballFluxMul 0 1 (cauchyKernelPartial k i 0 1) V) := by
  classical
  have hn2 : 2 ≤ n + 1 := by omega
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  rw [← hσdef]
  -- the data on the sphere
  have hQc : ∀ u : unitSphere (n + 1), ContinuousAt (cliffordCoordinates V) (𝔢 (u : 𝔼)) := fun u =>
    (hVc.continuousOn).continuousAt Filter.univ_mem
  obtain ⟨h, hhdef⟩ : ∃ h : unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1),
      h = fun u : unitSphere (n + 1) => 𝕄 (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 (u : 𝔼))))
        (cliffordCoordinates V (𝔢 (u : 𝔼))) := ⟨_, rfl⟩
  have hιc : Continuous fun v : 𝔼 => 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 v)) :=
    LinearMap.continuous_of_finiteDimensional
      ((𝔈).toLinearMap ∘ₗ (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))) ∘ₗ (𝔢).toLinearMap)
  have hhc : Continuous h := by
    rw [hhdef]
    exact (𝕄).continuous₂.comp₂ (hιc.comp continuous_subtype_val)
      (continuous_iff_continuousAt.2 fun u => (hQc u).comp
        (f := fun u : unitSphere (n + 1) => 𝔢 (u : 𝔼)) ((𝔢).continuous.comp continuous_subtype_val).continuousAt)
  obtain ⟨Hb, hHb⟩ := isCompact_univ.exists_bound_of_continuousOn hhc.continuousOn
  -- the point and the coefficients
  obtain ⟨X, hXdef⟩ : ∃ X : 𝔼, X = (𝔢).symm x := ⟨_, rfl⟩
  have hxX : 𝔢 X = x := by rw [hXdef]; exact ContinuousLinearEquiv.apply_symm_apply _ x
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → EuclideanCliffordCoordinates (n + 1),
      a = fun j => (-σ⁻¹) • ∫ u, 𝕄 (laurentKernel (n + 1) j X (u : 𝔼)) (h u) ∂sphereMeasure (n + 1) :=
    ⟨_, rfl⟩
  -- the Laurent estimate on the unit sphere
  obtain ⟨C0, hC0, hq⟩ := exists_norm_laurentKernel_le_pow_of_le_norm (m := n + 1) hn2
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 2 * ((n + 1 : ℕ) : ℝ) * Real.exp 1 * ‖X‖ := ⟨_, rfl⟩
  have hr : 0 ≤ r := by rw [hrdef]; positivity
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ‖𝕄‖ * C0 * |Hb| := ⟨_, rfl⟩
  have hFb : ∀ (j : ℕ) (u : unitSphere (n + 1)), ‖𝕄 (laurentKernel (n + 1) j X (u : 𝔼)) (h u)‖ ≤ B * r ^ j := by
    intro j u
    have h1 := hq j X (u : 𝔼) one_pos (by rw [mem_unitSphere_iff.1 u.2])
    rw [Real.one_rpow, mul_one, div_one, ← hrdef] at h1
    have h2 : ‖h u‖ ≤ |Hb| := (hHb u (mem_univ _)).trans (le_abs_self _)
    calc ‖𝕄 (laurentKernel (n + 1) j X (u : 𝔼)) (h u)‖
        ≤ ‖𝕄‖ * ‖laurentKernel (n + 1) j X (u : 𝔼)‖ * ‖h u‖ := (𝕄).le_opNorm₂ _ _
      _ ≤ ‖𝕄‖ * (C0 * r ^ j) * |Hb| := by gcongr
      _ = B * r ^ j := by rw [hBdef]; ring
  have hDc : ∀ j, ContinuousOn (iteratedFDeriv ℝ j (cliffordCoordinatesL2 (cauchyKernel (n + 1))))
      ({0}ᶜ : Set 𝔼) := fun j =>
    ((contDiffOn_cliffordCoordinatesL2_cauchyKernel (n := n)).continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) isOpen_compl_singleton.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton).symm
  have hu0 : ∀ u : unitSphere (n + 1), (u : 𝔼) ∈ ({0}ᶜ : Set 𝔼) := fun u h0 => by
    have := mem_unitSphere_iff.1 u.2
    rw [Set.mem_singleton_iff.mp h0, norm_zero] at this
    exact zero_ne_one this
  have hDu : ∀ j, Continuous fun u : unitSphere (n + 1) =>
      iteratedFDeriv ℝ j (cliffordCoordinatesL2 (cauchyKernel (n + 1))) (u : 𝔼) := fun j =>
    (hDc j).comp_continuous continuous_subtype_val hu0
  have hlc : ∀ j, Continuous fun u : unitSphere (n + 1) => laurentKernel (n + 1) j X (u : 𝔼) := by
    intro j
    simp_rw [laurentKernel_eq_sum_iteratedFDeriv]
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun u : unitSphere (n + 1) =>
        iteratedFDeriv ℝ j (cliffordCoordinatesL2 (cauchyKernel (n + 1))) (u : 𝔼)
          (fun m => EuclideanSpace.single (i m) 1) :=
      (continuous_eval_const (fun m => EuclideanSpace.single (i m) (1 : ℝ))).comp (hDu j)
    exact h1.const_smul (((j.factorial : ℝ))⁻¹ * ∏ m, -X (i m))
  have hFc : ∀ j, Continuous fun u : unitSphere (n + 1) => 𝕄 (laurentKernel (n + 1) j X (u : 𝔼)) (h u) :=
    fun j => (𝕄).continuous₂.comp₂ (hlc j) hhc
  have ha : ∀ j, ‖a j‖ ≤ (|σ⁻¹| * (B * σ)) * r ^ j := by
    intro j
    rw [hadef, norm_smul, norm_neg, Real.norm_eq_abs]
    have h1 := norm_integral_le_of_norm_le_const (μ := sphereMeasure (n + 1)) (C := B * r ^ j)
      (Eventually.of_forall (hFb j))
    rw [← hσdef] at h1
    calc |σ⁻¹| * ‖∫ u, 𝕄 (laurentKernel (n + 1) j X (u : 𝔼)) (h u) ∂sphereMeasure (n + 1)‖
        ≤ |σ⁻¹| * (B * r ^ j * σ) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |σ⁻¹| * (B * σ) * r ^ j := by ring
  -- the sweep over `t x`
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = 1 / (4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1 * (‖X‖ + 1)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hsweep : ∀ t, 0 < t → t < ρ → HasSum (fun j => t ^ j • a j) (t ^ k • cliffordCoordinates V x) := by
    intro t ht htρ
    have hN : (1 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have hX0 : 0 ≤ ‖X‖ := norm_nonneg _
    have htr : t * r ≤ 1 / 2 := by
      have h1 : t * r ≤ ρ * r := mul_le_mul_of_nonneg_right htρ.le hr
      refine h1.trans ?_
      rw [hρdef, hrdef]
      rw [show 1 / (4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1 * (‖X‖ + 1)) *
          (2 * ((n + 1 : ℕ) : ℝ) * Real.exp 1 * ‖X‖) = ‖X‖ / (2 * (‖X‖ + 1)) by
        field_simp; ring]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have htX : ‖t • X‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      calc t * ‖X‖ ≤ ρ * (‖X‖ + 1) := by nlinarith
        _ = 1 / (4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1) := by rw [hρdef]; field_simp
        _ < 1 := by rw [div_lt_one (by positivity)]; exact hN
    -- Cauchy's formula inside `|y| = 1`
    have hcf := ballFluxMul_fundamentalSolution_sub (c := 0) (x := t • x) (R := 1)
      (by
        show euclideanNorm (t • x - 0) < 1
        rw [sub_zero, ← hxX, ← map_smul, ← sub_zero (𝔢 (t • X)), euclideanNorm_euclideanSpaceEquiv_sub,
          map_zero, sub_zero]
        exact htX)
      isOpen_univ (subset_univ _) hVc (fun y _ => hVD y)
    rw [cliffordCoordinates_apply, hVh t ht, map_smul, ← cliffordCoordinates_apply] at hcf
    have hpt : ∀ u : unitSphere (n + 1),
        HasSum (fun j => t ^ j • ((-σ⁻¹) • 𝕄 (laurentKernel (n + 1) j X (u : 𝔼)) (h u)))
          ((1 : ℝ) ^ n • cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - t • x) *
            CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 (u : 𝔼)) * V y)
              (0 + (1 : ℝ) • 𝔢 (u : 𝔼))) := by
      intro u
      have hu1 : ‖(u : 𝔼)‖ = 1 := mem_unitSphere_iff.1 u.2
      have hlk := (hasSum_laurentKernel hn2 (u := t • X) (y := (u : 𝔼))
        (by rw [hu1]; exact htX)).mapL ((𝕄).flip (h u))
      have hlk' := hlk.const_smul (-σ⁻¹)
      convert hlk' using 1
      · funext j
        simp only [ContinuousLinearMap.flip_apply,
          laurentKernel_smul hn2 (hu0 u),
          map_smul, smul_comm (t ^ j)]
      · rw [zero_add, one_smul, one_pow, one_smul, cliffordCoordinates_apply, fundamentalSolution,
          ← hσdef]
        have hk : 𝔈 (cauchyKernel (n + 1) (𝔢 (u : 𝔼) - t • x)) =
            cliffordCoordinatesL2 (cauchyKernel (n + 1)) ((u : 𝔼) - t • X) := by
          simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, map_sub, map_smul, hxX]
        have hhu : h u = 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 (u : 𝔼)) *
            V (𝔢 (u : 𝔼))) := by
          simp only [hhdef]
          rw [cliffordCoordinates_apply, cliffordMulCoord_apply]
        simp only [ContinuousLinearMap.flip_apply, ← hk, hhu, cliffordMulCoord_apply, smul_mul_assoc,
          mul_assoc, map_smul]
    have hint := hasSum_integral_of_dominated_convergence (μ := sphereMeasure (n + 1))
      (F := fun j u => t ^ j • ((-σ⁻¹) • 𝕄 (laurentKernel (n + 1) j X (u : 𝔼)) (h u)))
      (fun j _ => |σ⁻¹| * B * (1 / 2) ^ j)
      (fun j => (((hFc j).const_smul (-σ⁻¹)).const_smul (t ^ j)).aestronglyMeasurable)
      (fun j => Eventually.of_forall fun u => by
        rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos ht]
        calc t ^ j * (|σ⁻¹| * ‖𝕄 (laurentKernel (n + 1) j X (u : 𝔼)) (h u)‖)
            ≤ t ^ j * (|σ⁻¹| * (B * r ^ j)) := by gcongr; exact hFb j u
          _ = |σ⁻¹| * B * (t * r) ^ j := by ring
          _ ≤ |σ⁻¹| * B * (1 / 2) ^ j := by
              have hB : 0 ≤ B := (norm_nonneg _).trans ((hFb 0 u).trans_eq (by simp))
              gcongr)
      (Eventually.of_forall fun _ => (summable_geometric_two).mul_left _)
      (integrable_const _)
      (Eventually.of_forall hpt)
    convert hint using 1
    · funext j
      rw [integral_smul, integral_smul, hadef]
    · rw [← hcf]
      rfl
  have hak : a k = cliffordCoordinates V x := by simpa using eq_of_hasSum_pow_smul hρ hr ha hsweep k
  rw [← hak, hadef]
  simp only
  obtain ⟨D, hDdef⟩ : ∃ D : (Fin k → Fin (n + 1)) → unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1),
      D = fun (i : Fin k → Fin (n + 1)) (u : unitSphere (n + 1)) =>
        𝕄 (iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel (n + 1))) (u : 𝔼)
          (fun m => EuclideanSpace.single (i m) 1)) (h u) := ⟨_, rfl⟩
  have hDint : ∀ i, Integrable (D i) (sphereMeasure (n + 1)) := fun i => by
    rw [hDdef]
    exact integrable_sphereMeasure_of_continuous ((𝕄).continuous₂.comp₂
      ((continuous_eval_const (fun m => EuclideanSpace.single (i m) (1 : ℝ))).comp (hDu k)) hhc)
  have hexp : ∀ u : unitSphere (n + 1), 𝕄 (laurentKernel (n + 1) k X (u : 𝔼)) (h u) =
      ∑ i, ((k.factorial : ℝ)⁻¹ * ∏ m, -X (i m)) • D i u := fun u => by
    rw [laurentKernel_eq_sum_iteratedFDeriv, ← ContinuousLinearMap.flip_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ContinuousLinearMap.flip_apply, hDdef]
  have hflux : ∀ i, ballFluxMul 0 1 (cauchyKernelPartial k i 0 1) V = ∫ u, D i u ∂sphereMeasure (n + 1) :=
    fun i => by
      unfold ballFluxMul
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hu : 𝔢 (u : 𝔼) ≠ 𝔢 0 := fun h0 => hu0 u ((𝔢).injective h0)
      simp only [zero_add, one_smul, one_pow, cliffordCoordinates_apply, hDdef, hhdef]
      rw [cauchyKernelPartial, ite_eq_right hu, mul_one, ContinuousLinearEquiv.symm_apply_apply,
        sub_zero, mul_assoc, ← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply,
        cliffordMulCoord_apply (CliffordAlgebra.ι _ _) (V _)]
  simp_rw [hexp]
  rw [integral_finsetSum]
  swap
  · intro i _
    exact (hDint i).smul (((k.factorial : ℝ))⁻¹ * ∏ m, -X (i m))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul, hflux, smul_comm]
  congr 2
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [hXdef]
  rfl
/-- The flux of `∂_{i₁} ⋯ ∂_{iₜ} E` against an entire monogenic `V` does not depend on the radius. -/
theorem ballFluxMul_cauchyKernelPartial_eq_ballFluxMul_one {t : ℕ}
    (i : Fin t → Fin (n + 1)) {V : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hVc : CliffordContDiffOn 1 V univ) (hVD : ∀ x, smoothDirac V x = 0) {R : ℝ} (hR : 0 < R) :
    ballFluxMul 0 R (cauchyKernelPartial t i 0 1) V = ballFluxMul 0 1 (cauchyKernelPartial t i 0 1) V := by
  have hR' := smoothRightMonogenicOnNhd_cauchyKernelPartial_one (n := n) i
  have hWs : CliffordSmoothOn (cauchyKernelPartial t i 0 1) {0}ᶜ :=
    (cliffordSmoothOn_iff_forall_cliffordSmoothAt isOpen_compl_singleton).2 fun x hx => (hR' x hx).1
  have hsub : ∀ R₁ R₂ : ℝ, 0 < R₁ →
      euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) R₁ R₂ ⊆ {0}ᶜ :=
    fun R₁ R₂ h1 x hx h0 => by
      have := hx.1
      rw [Set.mem_singleton_iff.mp h0, sub_zero,
        show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
          simp [euclideanNorm, euclideanNormSq]]
        at this
      linarith
  have key : ∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ →
      ballFluxMul 0 R₂ (cauchyKernelPartial t i 0 1) V = ballFluxMul 0 R₁ (cauchyKernelPartial t i 0 1) V :=
    fun R₁ R₂ h1 h12 => ballFluxMul_eq_ballFluxMul_of_annulus h1 h12 isOpen_compl_singleton
      (hsub R₁ R₂ h1) (hWs.cliffordContDiffOn 1) (hVc.mono (subset_univ _))
      (fun x hx => (hR' x hx).2) (fun x _ => hVD x)
  rcases lt_trichotomy R 1 with h | h | h
  · exact (key R 1 hR h).symm
  · rw [h]
  · exact key 1 R one_pos h

/-- **The flux pairs only equal degrees** [DSS92, II.1.5.7, p. 176]: for `V` entire monogenic,
homogeneous of degree `k`, and `t ≠ k`, `∫_{|y|=R} ∂_{i₁} ⋯ ∂_{iₜ} E dσ V = 0`; the flux is the same
on every sphere and scales as `R^{k−t}`. -/
theorem ballFluxMul_cauchyKernelPartial_eq_zero_of_ne (hn : 1 ≤ n) {t k : ℕ}
    (i : Fin t → Fin (n + 1)) {V : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hVc : CliffordContDiffOn 1 V univ) (hVD : ∀ x, smoothDirac V x = 0)
    (hVh : ∀ s : ℝ, 0 < s → ∀ y, V (s • y) = s ^ k • V y) (htk : t ≠ k) {R : ℝ} (hR : 0 < R) :
    ballFluxMul 0 R (cauchyKernelPartial t i 0 1) V = 0 := by
  rw [ballFluxMul_cauchyKernelPartial_eq_ballFluxMul_one i hVc hVD hR]
  have h2 := ballFluxMul_cauchyKernelPartial_eq_ballFluxMul_one i hVc hVD two_pos
  have hW := (isOuterSphericalMonogenic_cauchyKernelPartial hn i 1).2
  have hV' : ∀ s : ℝ, 0 < s → ∀ y, V (s • y) = s ^ (k : ℝ) • V y := fun s hs y => by
    rw [Real.rpow_natCast]; exact hVh s hs y
  rw [ballFluxMul_zero_eq_smul_of_homogeneous hW hV' two_pos] at h2
  have hc : (2 : ℝ) ^ n * (2 : ℝ) ^ (-((t : ℝ) + (n + 1 : ℕ) - 1)) * (2 : ℝ) ^ (k : ℝ) ≠ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    have he : ((n : ℕ) : ℝ) + (-((t : ℝ) + (n + 1 : ℕ) - 1)) + (k : ℝ) = (k : ℝ) - t := by
      push_cast; ring
    rw [he]
    rcases lt_or_gt_of_ne (show (t : ℝ) ≠ k by exact_mod_cast htk) with h | h
    · exact (Real.one_lt_rpow one_lt_two (by linarith)).ne'
    · exact (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)).ne
  have h' : ((2 : ℝ) ^ n * (2 : ℝ) ^ (-((t : ℝ) + (n + 1 : ℕ) - 1)) * (2 : ℝ) ^ (k : ℝ) - 1) •
      ballFluxMul 0 1 (cauchyKernelPartial t i 0 1) V = 0 := by
    rw [sub_smul, h2, one_smul, sub_self]
  exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hc)

/-- **The Taylor coefficients of a homogeneous monogenic are its fluxes against the derivatives of
`E`** [DSS92, II.1.5.7 (i), p. 176], on every sphere `|y| = R`, `n ≥ 1`:
`V(x) = ∑ᵢ (∏ⱼ −x_{iⱼ})/k! · (−σ⁻¹) ∫_{|y|=R} ∂_{i₁} ⋯ ∂_{iₖ} E dσ V`. -/
theorem cliffordCoordinates_eq_sum_ballFluxMul_cauchyKernelPartial_of_pos (hn : 1 ≤ n) {k : ℕ}
    {V : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hVc : CliffordContDiffOn 1 V univ) (hVD : ∀ x, smoothDirac V x = 0)
    (hVh : ∀ s : ℝ, 0 < s → ∀ y, V (s • y) = s ^ k • V y) {R : ℝ} (hR : 0 < R)
    (x : EuclideanPoint (n + 1)) :
    cliffordCoordinates V x = ∑ i : Fin k → Fin (n + 1),
      ((k.factorial : ℝ)⁻¹ * ∏ m, -x (i m)) •
        ((-((sphereMeasure (n + 1)).real univ)⁻¹) •
          ballFluxMul 0 R (cauchyKernelPartial k i 0 1) V) := by
  rw [cliffordCoordinates_eq_sum_ballFluxMul_cauchyKernelPartial hn hVc hVD hVh x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ballFluxMul_cauchyKernelPartial_eq_ballFluxMul_one i hVc hVD hR]

end CliffordAnalysis
