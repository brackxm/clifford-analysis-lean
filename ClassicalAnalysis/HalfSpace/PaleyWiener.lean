/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.OperatorMultiplierL2
public import ClassicalAnalysis.HalfSpace.FourierExtension
public import ClassicalAnalysis.HalfSpace.SlicePairing
public import ClassicalAnalysis.PotentialTheory.ScaleInvariantHarmonic

/-!
# The `L²` Paley–Wiener theorem of the upper half space

A solution `u : ℝⁿ × ℝ → F` of class `C¹` of a first-order system `∂_z u = ∑ⱼ Aⱼ∂ⱼu` on the upper
half space `z > 0`, with values in a complex inner product space and symbol `A(ξ) = ∑ⱼ ξⱼAⱼ`
satisfying `A(ξ)² = −|ξ|²` (the Clifford relations; `diracSymbol`), whose slices `u(·, z)` are
square integrable with `∫|u(·, z)|² ≤ M`, is the extension `𝓕⁻(e^{−2π|ξ|z}G)` of the slice
Fourier transforms (`halfSpaceExt`, `ClassicalAnalysis/HalfSpace/FourierExtension.lean`) of a
square-integrable `G` in the decaying eigenspace of `2πiA(ξ)`, and conversely:

* `hasDerivAt_integral_inner_fourier_slice` — with `v_t = 𝓕u(·, t)` (`halfSpaceSlice`),
  `d/dt ∫⟪G, v_t⟫ = ∫⟪G, 2πiA(ξ)v_t⟫` for every Schwartz `G`, from the slice pairing of
  `ClassicalAnalysis/HalfSpace/SlicePairing.lean` and Parseval
  (`integral_inner_eq_integral_inner_fourier`);
* `halfSpaceProj` — `Q_c(ξ) = 1 + ciA(ξ/|ξ|)`, `c = ±1`, twice the spectral projections of
  `2πiA(ξ)`, with `Q_c(ξ)·2πiA(ξ) = 2πc|ξ|Q_c(ξ)` (`halfSpaceProj_diracSymbol`);
* `integral_halfSpaceProj_eq`, `ae_halfSpaceProj_eq` — **`e^{−2πc|ξ|z}Q_c v_z` does not depend on
  `z`**, by the product rule against smooth test functions supported off the origin;
* `exists_eq_halfSpaceExt` — **the representation**: the growing part `Q₁v_z` vanishes (it would
  grow like `e^{2π|ξ|z}` in `L²`), `G = e^{2π|ξ|}v₁` is square integrable by Fatou's lemma with
  `∫|G|²` the least bound of `∫|u(·, z)|²`, and `u = 𝓕⁻(e^{−2π|ξ|z}G)` everywhere, both sides
  being continuous;
* `fderiv_halfSpaceExt_system` — **conversely the extension of `G` with `Q₁G = 0` solves the
  system**; `halfSpaceTrace` — the boundary value `𝓕⁻G`, `integral_norm_sq_halfSpaceTrace`,
  `integral_norm_sq_halfSpaceExt_le`.

Clifford-free; read in `ℝ_{3,0}` in `Hardy/SpaceHardyHalfSpace.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Filter Topology SchwartzMap
open scoped InnerProductSpace ContDiff LineDeriv

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ## The slices and their Fourier transforms -/

open scoped Classical in
/-- The slice `u(·, z)` in `L²` (`0` when it is not square integrable). -/
def halfSpaceSlice (u : 𝔼 × ℝ → F) (z : ℝ) : Lp F 2 (volume : Measure 𝔼) :=
  if h : MemLp (fun x => u (x, z)) 2 then h.toLp _ else 0

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
theorem halfSpaceSlice_of_memLp {u : 𝔼 × ℝ → F} {z : ℝ} (h : MemLp (fun x => u (x, z)) 2) :
    halfSpaceSlice u z = h.toLp _ := by
  simp only [halfSpaceSlice, h, dite_true]

open scoped Classical in
/-- **The boundary value** `𝓕⁻G ∈ L²` of the extension `𝓕⁻(e^{−2π|ξ|z}G)` (`0` if `G ∉ L²`). -/
def halfSpaceTrace (G : 𝔼 → F) : 𝔼 → F :=
  if hG : MemLp G 2 then ((𝓕⁻ (hG.toLp G) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) else 0

theorem halfSpaceTrace_of_memLp {G : 𝔼 → F} (hG : MemLp G 2) :
    halfSpaceTrace G = ((𝓕⁻ (hG.toLp G) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) := by
  simp only [halfSpaceTrace, hG, dite_true]

theorem memLp_halfSpaceTrace (G : 𝔼 → F) : MemLp (halfSpaceTrace G) 2 := by
  by_cases hG : MemLp G 2
  · rw [halfSpaceTrace_of_memLp hG]; exact Lp.memLp _
  · simp only [halfSpaceTrace, hG, dite_false]; exact MemLp.zero

/-- **Plancherel for the boundary value**: `∫ |𝓕⁻G|² = ∫ |G|²`. -/
theorem integral_norm_sq_halfSpaceTrace {G : 𝔼 → F} (hG : MemLp G 2) :
    ∫ x, ‖halfSpaceTrace G x‖ ^ 2 = ∫ ξ, ‖G ξ‖ ^ 2 := by
  rw [halfSpaceTrace_of_memLp hG, ← L2_norm_sq_eq_integral (𝕜 := ℂ)]
  change ‖(Lp.fourierTransformₗᵢ 𝔼 F).symm (hG.toLp G)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, L2_norm_sq_eq_integral (𝕜 := ℂ)]
  refine integral_congr_ae ?_
  filter_upwards [hG.coeFn_toLp] with ξ hξ
  rw [hξ]

/-- **The slices of the extension have norm at most `‖G‖`.** -/
theorem integral_norm_sq_halfSpaceExt_le {G : 𝔼 → F} (hG : MemLp G 2) {z : ℝ} (hz : 0 < z) :
    ∫ x, ‖halfSpaceExt G (x, z)‖ ^ 2 ≤ ∫ ξ, ‖G ξ‖ ^ 2 := by
  rw [integral_norm_sq_halfSpaceExt hG hz]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ξ => by positivity)
    (hG.integrable_norm_pow two_ne_zero) (Eventually.of_forall fun ξ => ?_)
  refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 ?_)
  have := norm_nonneg ξ
  have := Real.pi_pos
  rw [neg_nonpos]
  positivity

omit [CompleteSpace F] in
/-- The extension depends on `G` only almost everywhere. -/
theorem halfSpaceExt_congr_ae {G G' : 𝔼 → F} (h : G =ᵐ[volume] G') :
    halfSpaceExt G = halfSpaceExt G' := by
  funext q
  simp only [halfSpaceExt, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [h] with ξ hξ
  rw [hξ]

/-- **Parseval** for a Schwartz function against a square-integrable one. -/
theorem integral_inner_eq_integral_inner_fourier (g : 𝓢(𝔼, F)) {w : 𝔼 → F} (hw : MemLp w 2) :
    ∫ x, ⟪g x, w x⟫_ℂ = ∫ ξ, ⟪𝓕 g ξ, ((𝓕 (hw.toLp w) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) ξ⟫_ℂ := by
  have h1 : ∫ ξ, ⟪𝓕 g ξ, ((𝓕 (hw.toLp w) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) ξ⟫_ℂ =
      ⟪(𝓕 g).toLp 2, 𝓕 (hw.toLp w)⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕 g).coeFn_toLp 2] with ξ hξ
    rw [hξ]
  rw [h1, ← SchwartzMap.toLp_fourier_eq, Lp.inner_fourier_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp 2, hw.coeFn_toLp] with x h1 h2
  rw [h1, h2]

variable {A : Fin n → F →L[ℂ] F} {u : 𝔼 × ℝ → F}

/-- **The derivative of the slice pairing on the Fourier side**: with `v_t = 𝓕 u(·, t)`,
`d/dt ∫ ⟪G, v_t⟫ = ∫ ⟪G, 2πi A(ξ) v_t⟫`, `A(ξ) = ∑ⱼ ξⱼAⱼ`, for every Schwartz `G`. -/
theorem hasDerivAt_integral_inner_fourier_slice
    (hu : ContDiffOn ℝ 1 u {q | 0 < q.2})
    (hsys : ∀ q : 𝔼 × ℝ, 0 < q.2 →
      fderiv ℝ u q (0, 1) = ∑ j, A j (fderiv ℝ u q (EuclideanSpace.single j 1, 0)))
    (hL2 : ∀ z, 0 < z → MemLp (fun x => u (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖u (x, z)‖ ^ 2 ≤ M)
    (G : 𝓢(𝔼, F)) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => ∫ ξ, ⟪G ξ, ((𝓕 (halfSpaceSlice u t) : Lp F 2 (volume : Measure 𝔼)) :
        𝔼 → F) ξ⟫_ℂ)
      (∫ ξ, ⟪G ξ, (2 * Real.pi * Complex.I) • ∑ j, ((ξ j : ℝ) : ℂ) •
        A j (((𝓕 (halfSpaceSlice u z) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) ξ)⟫_ℂ) z := by
  set g : 𝓢(𝔼, F) := 𝓕⁻ G
  have hgG : 𝓕 g = G := fourier_fourierInv_eq G
  have hd := hasDerivAt_integral_inner_slice hu hsys hL2 hM g hz
  -- the pairing on the Fourier side is the pairing of the slices
  have hev : (fun t => ∫ x, ⟪g x, u (x, t)⟫_ℂ) =ᶠ[𝓝 z] fun t => ∫ ξ, ⟪G ξ,
      ((𝓕 (halfSpaceSlice u t) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) ξ⟫_ℂ := by
    filter_upwards [lt_mem_nhds hz] with t ht
    rw [integral_inner_eq_integral_inner_fourier g (hL2 t ht), hgG, halfSpaceSlice_of_memLp]
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  -- the derivative
  set k : 𝓢(𝔼, F) := ∑ j, postcompCLM (ContinuousLinearMap.adjoint (A j))
    (∂_{EuclideanSpace.single j (1 : ℝ)} g : 𝓢(𝔼, F))
  have hk : ∀ x, k x = ∑ j, ContinuousLinearMap.adjoint (A j)
      (fderiv ℝ (g : 𝔼 → F) x (EuclideanSpace.single j 1)) := fun x => by
    simp [k, postcompCLM_apply, lineDerivOp_apply_eq_fderiv]
  have hkF : ∀ ξ, 𝓕 k ξ = ∑ j, ContinuousLinearMap.adjoint (A j)
      ((2 * Real.pi * Complex.I) • ((ξ j : ℝ) : ℂ) • G ξ) := fun ξ => by
    have ht : ∀ j : Fin n,
        (fun x : 𝔼 => inner ℝ x (EuclideanSpace.single j (1 : ℝ))).HasTemperateGrowth :=
      fun j => by fun_prop
    rw [FourierTransform.fourier_sum]
    simp only [sum_apply, fourier_postcompCLM, fourier_lineDerivOp_eq, smul_apply,
      smulLeftCLM_apply (ht _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [EuclideanSpace.inner_single_right, hgG]
  have h1 : ∫ x, ⟪∑ j, ContinuousLinearMap.adjoint (A j)
      (fderiv ℝ (g : 𝔼 → F) x (EuclideanSpace.single j 1)), u (x, z)⟫_ℂ =
      ∫ ξ, ⟪𝓕 k ξ, ((𝓕 (halfSpaceSlice u z) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) ξ⟫_ℂ := by
    simp_rw [← hk]
    rw [integral_inner_eq_integral_inner_fourier k (hL2 z hz), halfSpaceSlice_of_memLp]
  rw [h1, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [hkF, sum_inner, inner_sum, ContinuousLinearMap.adjoint_inner_left, inner_smul_left,
    inner_smul_right, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.conj_ofReal, map_ofNat]

/-! ## The symbol and the spectral projections -/

variable (A) in
/-- **The symbol `A(ξ) = ∑ⱼ ξⱼAⱼ`** of the system `∂_z u = ∑ⱼ Aⱼ∂ⱼu`. -/
def diracSymbol (ξ : 𝔼) : F →L[ℂ] F := ∑ j, ((ξ j : ℝ) : ℂ) • A j

omit [CompleteSpace F] in
theorem diracSymbol_apply (ξ : 𝔼) (w : F) :
    diracSymbol A ξ w = ∑ j, ((ξ j : ℝ) : ℂ) • A j w := by
  simp [diracSymbol]

omit [CompleteSpace F] in
theorem diracSymbol_smul (r : ℝ) (ξ : 𝔼) : diracSymbol A (r • ξ) = (r : ℂ) • diracSymbol A ξ := by
  simp only [diracSymbol, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.smul_sum,
    smul_smul]

variable (A) in
/-- `Q_c(ξ)w = w + ciA(ω)w`, `ω = ξ/|ξ|`: for `c = ±1` and `A(ω)² = −1`, `Q_c(ξ)` is twice the
projection onto the eigenspace of `2πiA(ξ)` for the eigenvalue `2πc|ξ|`. -/
def halfSpaceProj (c : ℝ) (ξ : 𝔼) (w : F) : F :=
  w + ((c : ℂ) * Complex.I) • diracSymbol A (‖ξ‖⁻¹ • ξ) w

variable (A) in
/-- The adjoint of `Q_c(ξ)`, `e ↦ e − ci∑ⱼ ωⱼAⱼ*e`. -/
def halfSpaceProjAdj (c : ℝ) (ξ : 𝔼) (e : F) : F :=
  e - ((c : ℂ) * Complex.I) • ∑ j, ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ) • ContinuousLinearMap.adjoint (A j) e

theorem inner_halfSpaceProjAdj (c : ℝ) (ξ : 𝔼) (e w : F) :
    ⟪halfSpaceProjAdj A c ξ e, w⟫_ℂ = ⟪e, halfSpaceProj A c ξ w⟫_ℂ := by
  simp only [halfSpaceProjAdj, halfSpaceProj, diracSymbol_apply, inner_sub_left, inner_add_right,
    inner_smul_left, inner_smul_right, sum_inner, inner_sum, ContinuousLinearMap.adjoint_inner_left,
    PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [CompleteSpace F] in
/-- **`Q_c(ξ)` intertwines `2πiA(ξ)` with `2πc|ξ|`** for `c² = 1`, `A(ξ)² = −|ξ|²`, `ξ ≠ 0`. -/
theorem halfSpaceProj_diracSymbol
    (hA : ∀ (ξ : 𝔼) (w : F), diracSymbol A ξ (diracSymbol A ξ w) = -((‖ξ‖ ^ 2 : ℝ) : ℂ) • w)
    {c : ℝ} (hc : c ^ 2 = 1) {ξ : 𝔼} (hξ : ξ ≠ 0) (w : F) :
    halfSpaceProj A c ξ ((2 * Real.pi * Complex.I) • diracSymbol A ξ w) =
      ((2 * Real.pi * c * ‖ξ‖ : ℝ) : ℂ) • halfSpaceProj A c ξ w := by
  set o : 𝔼 := ‖ξ‖⁻¹ • ξ
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have ho : ‖o‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hξo : ξ = ‖ξ‖ • o := by
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hBB := hA o w
  rw [ho] at hBB
  simp only [halfSpaceProj]
  have hD : diracSymbol A ξ = (‖ξ‖ : ℂ) • diracSymbol A o := by
    conv_lhs => rw [hξo]
    rw [diracSymbol_smul]
  have hDw : ∀ w', diracSymbol A ξ w' = (‖ξ‖ : ℂ) • diracSymbol A o w' := fun w' => by
    rw [hD]; rfl
  have hBB' : diracSymbol A o (diracSymbol A o w) = -w := by
    rw [hBB]; simp
  have hoeq : ‖ξ‖⁻¹ • ξ = o := rfl
  simp only [hoeq, hDw, map_smul, hBB', smul_add, smul_smul, smul_neg]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hc' : (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
  match_scalars
  · linear_combination (-(2 * Real.pi * Complex.I * ‖ξ‖) : ℂ) * hc'
  · linear_combination (-(2 * Real.pi * c * ‖ξ‖) : ℂ) * hI

/-! ## Smooth test functions supported off the origin -/

theorem contDiffOn_inv_norm : ContDiffOn ℝ ∞ (fun ξ : 𝔼 => ‖ξ‖⁻¹) {ξ | ξ ≠ 0} := fun _ hξ =>
  ((contDiffAt_norm ℝ hξ).inv (norm_ne_zero_iff.2 hξ)).contDiffWithinAt

theorem contDiffOn_halfSpaceProjAdj (c : ℝ) (e : F) :
    ContDiffOn ℝ ∞ (fun ξ => halfSpaceProjAdj A c ξ e) {ξ | ξ ≠ 0} := by
  refine contDiffOn_const.sub (ContDiffOn.const_smul _ (ContDiffOn.sum fun j _ => ?_))
  refine ContDiffOn.smul ?_ contDiffOn_const
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_inv_norm.mul (((ContinuousLinearMap.proj j).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contDiff.contDiffOn))

theorem contDiffOn_exp_smul_halfSpaceProjAdj (c t : ℝ) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (e : F) :
    ContDiffOn ℝ ∞ (fun ξ : 𝔼 => (b ‖ξ‖ * Real.exp (-(2 * Real.pi * c * ‖ξ‖ * t))) •
      halfSpaceProjAdj A c ξ e) {ξ | ξ ≠ 0} := by
  have hn : ContDiffOn ℝ ∞ (fun ξ : 𝔼 => ‖ξ‖) {ξ | ξ ≠ 0} := fun _ hξ =>
    (contDiffAt_norm ℝ hξ).contDiffWithinAt
  refine ContDiffOn.smul (𝕜' := ℝ) ((hb.comp_contDiffOn hn).mul ?_) (contDiffOn_halfSpaceProjAdj c e)
  exact Real.contDiff_exp.comp_contDiffOn
    ((contDiffOn_const.mul hn).mul contDiffOn_const).neg

/-- The norm of `Q_c(ξ)*e` is bounded uniformly in `ξ`. -/
theorem norm_halfSpaceProjAdj_le {c : ℝ} (hc : c ^ 2 = 1) (ξ : 𝔼) (e : F) :
    ‖halfSpaceProjAdj A c ξ e‖ ≤ ‖e‖ + ∑ j, ‖ContinuousLinearMap.adjoint (A j)‖ * ‖e‖ := by
  have hc1 : |c| = 1 := by
    have := sq_abs c; rw [hc] at this; nlinarith [abs_nonneg c, sq_nonneg (|c| - 1)]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hc1,
    one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hj : |‖ξ‖⁻¹ * ξ j| ≤ 1 := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    rw [abs_mul, abs_inv, abs_norm, inv_mul_le_one₀ (norm_pos_iff.2 hξ)]
    exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le ξ j)
  calc |‖ξ‖⁻¹ * ξ j| * ‖ContinuousLinearMap.adjoint (A j) e‖
      ≤ 1 * (‖ContinuousLinearMap.adjoint (A j)‖ * ‖e‖) :=
        mul_le_mul hj ((ContinuousLinearMap.adjoint (A j)).le_opNorm e) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **Plancherel for a slice**: `∫ |𝓕u(·, t)|² = ∫ |u(·, t)|²`. -/
theorem integral_norm_sq_fourier_halfSpaceSlice {t : ℝ} (h : MemLp (fun x => u (x, t)) 2) :
    ∫ ξ, ‖((𝓕 (halfSpaceSlice u t) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) ξ‖ ^ 2 =
      ∫ x, ‖u (x, t)‖ ^ 2 := by
  rw [← L2_norm_sq_eq_integral (𝕜 := ℂ), Lp.norm_fourier_eq, L2_norm_sq_eq_integral (𝕜 := ℂ),
    halfSpaceSlice_of_memLp h]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx]

/-- The second-order Taylor bound of `t ↦ e^{−at}` at `s ≥ 0`, for `|a| ≤ A₀` and `|t − s|A₀ ≤ 1`. -/
theorem abs_exp_sub_exp_sub_le {a A₀ t s : ℝ} (ha : |a| ≤ A₀) (hts : |t - s| * A₀ ≤ 1)
    (hs : 0 ≤ s) :
    |Real.exp (-(a * t)) - Real.exp (-(a * s)) - (t - s) * (-a * Real.exp (-(a * s)))| ≤
      Real.exp (A₀ * s) * A₀ ^ 2 * (t - s) ^ 2 := by
  set x := -(a * (t - s))
  have hA₀ : 0 ≤ A₀ := (abs_nonneg a).trans ha
  have hx : |x| ≤ 1 := by
    rw [abs_neg, abs_mul]
    calc |a| * |t - s| ≤ A₀ * |t - s| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ 1 := by linarith
  have key : Real.exp (-(a * t)) - Real.exp (-(a * s)) - (t - s) * (-a * Real.exp (-(a * s))) =
      Real.exp (-(a * s)) * (Real.exp x - 1 - x) := by
    rw [show -(a * t) = -(a * s) + x by ring, Real.exp_add]
    ring
  rw [key, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h2 : Real.exp (-(a * s)) ≤ Real.exp (A₀ * s) :=
    Real.exp_le_exp.2 (by nlinarith [neg_abs_le a])
  have h3 : x ^ 2 ≤ A₀ ^ 2 * (t - s) ^ 2 := by
    have : a ^ 2 ≤ A₀ ^ 2 := sq_le_sq' (by linarith [neg_abs_le a]) ((le_abs_self a).trans ha)
    simp only [x, neg_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  calc Real.exp (-(a * s)) * |Real.exp x - 1 - x| ≤ Real.exp (A₀ * s) * x ^ 2 :=
        mul_le_mul h2 (Real.abs_exp_sub_one_sub_id_le hx) (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (A₀ * s) * (A₀ ^ 2 * (t - s) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = _ := by ring

/-- **The pairings with the spectral projections evolve by `e^{2πc|ξ|z}`**: for `c = ±1`,
`∫ φ(ξ) e^{−2πc|ξ|z} ⟪e, Q_c(ξ) v_z(ξ)⟫ dξ` does not depend on `z > 0`, for every smooth `φ` with
compact support off the origin and every `e ∈ F`: `Q_c v_z` evolves by `e^{2πc|ξ|z}`. -/
theorem integral_halfSpaceProj_eq
    (hu : ContDiffOn ℝ 1 u {q | 0 < q.2})
    (hsys : ∀ q : 𝔼 × ℝ, 0 < q.2 →
      fderiv ℝ u q (0, 1) = ∑ j, A j (fderiv ℝ u q (EuclideanSpace.single j 1, 0)))
    (hL2 : ∀ z, 0 < z → MemLp (fun x => u (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖u (x, z)‖ ^ 2 ≤ M)
    (hA : ∀ (ξ : 𝔼) (w : F), diracSymbol A ξ (diracSymbol A ξ w) = -((‖ξ‖ ^ 2 : ℝ) : ℂ) • w)
    {c : ℝ} (hc : c ^ 2 = 1) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφ0 : tsupport φ ⊆ {ξ | ξ ≠ 0}) (e : F) {z₀ z : ℝ} (hz₀ : 0 < z₀) (hz : 0 < z) :
    ∫ ξ, ((φ ξ * Real.exp (-(2 * Real.pi * c * ‖ξ‖ * z)) : ℝ) : ℂ) *
        ⟪e, halfSpaceProj A c ξ
          (((𝓕 (halfSpaceSlice u z) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) ξ)⟫_ℂ =
      ∫ ξ, ((φ ξ * Real.exp (-(2 * Real.pi * c * ‖ξ‖ * z₀)) : ℝ) : ℂ) *
        ⟪e, halfSpaceProj A c ξ
          (((𝓕 (halfSpaceSlice u z₀) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) ξ)⟫_ℂ := by
  have hφ2 : Integrable (fun ξ => φ ξ ^ 2) (volume : Measure 𝔼) := by
    have h1 : Continuous fun ξ => φ ξ ^ 2 := hφ.continuous.pow 2
    have h2 : HasCompactSupport fun ξ => φ ξ ^ 2 := by
      convert hφc.mul_right (f' := φ) using 1
      funext ξ
      simp [sq]
    exact h1.integrable_of_hasCompactSupport h2
  set v : ℝ → 𝔼 → F := fun t => ((𝓕 (halfSpaceSlice u t) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F)
  have hU : IsOpen {ξ : 𝔼 | ξ ≠ 0} := isOpen_ne
  -- the test functions
  have hsm : ∀ (t : ℝ) (b : ℝ → ℝ), ContDiff ℝ ∞ b → ContDiff ℝ ∞ fun ξ : 𝔼 => φ ξ •
      ((b ‖ξ‖ * Real.exp (-(2 * Real.pi * c * ‖ξ‖ * t))) • halfSpaceProjAdj A c ξ e) :=
    fun t b hb => contDiff_smul_of_tsupport_subset hU hφ hφ0
      (contDiffOn_exp_smul_halfSpaceProjAdj c t hb e)
  let T : ∀ (t : ℝ) (b : ℝ → ℝ), ContDiff ℝ ∞ b → 𝓢(𝔼, F) := fun t b hb =>
    (hφc.smul_right).toSchwartzMap (hsm t b hb)
  have hT : ∀ t b hb ξ, T t b hb ξ = φ ξ •
      ((b ‖ξ‖ * Real.exp (-(2 * Real.pi * c * ‖ξ‖ * t))) • halfSpaceProjAdj A c ξ e) :=
    fun _ _ _ _ => rfl
  have hpair : ∀ t b hb ξ (w : F), ⟪T t b hb ξ, w⟫_ℂ =
      ((φ ξ * (b ‖ξ‖ * Real.exp (-(2 * Real.pi * c * ‖ξ‖ * t))) : ℝ) : ℂ) *
        ⟪e, halfSpaceProj A c ξ w⟫_ℂ := fun t b hb ξ w => by
    rw [hT t b hb, smul_smul, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
      inner_halfSpaceProjAdj]
  let k : ℝ → ℂ := fun t => ∫ ξ, ⟪T t (fun _ => 1) contDiff_const ξ, v t ξ⟫_ℂ
  have hk : ∀ t, k t = ∫ ξ, ((φ ξ * Real.exp (-(2 * Real.pi * c * ‖ξ‖ * t)) : ℝ) : ℂ) *
      ⟪e, halfSpaceProj A c ξ (v t ξ)⟫_ℂ := fun t => by
    simp only [k, hpair, one_mul]
  rw [← hk, ← hk]
  -- `k` has derivative `0` on `(0, ∞)`
  have hderiv : ∀ s, 0 < s → HasDerivAt k 0 s := by
    intro s hs
    -- the norm of the Fourier slices
    have hv2 : ∀ t, 0 < t → ∫ ξ, ‖v t ξ‖ ^ 2 ≤ M := fun t ht =>
      (integral_norm_sq_fourier_halfSpaceSlice (hL2 t ht)).trans_le (hM t ht)
    have hvm : ∀ t, MemLp (v t) 2 := fun t => Lp.memLp _
    set b₂ : ℝ → ℝ := fun r => -(2 * Real.pi * c * r)
    have hb₂ : ContDiff ℝ ∞ b₂ := by fun_prop
    set Γ := T s (fun _ => 1) contDiff_const
    set D := T s b₂ hb₂
    have hP := hasDerivAt_integral_inner_fourier_slice hu hsys hL2 hM Γ hs
    have hPD := hasDerivAt_integral_inner_fourier_slice hu hsys hL2 hM D hs
    set P : ℝ → ℂ := fun t => ∫ ξ, ⟪Γ ξ, v t ξ⟫_ℂ
    set PD : ℝ → ℂ := fun t => ∫ ξ, ⟪D ξ, v t ξ⟫_ℂ
    set R : ℝ → ℂ := fun t => k t - P t - ((t - s : ℝ) : ℂ) * PD t
    -- the bound of the remainder
    have hφ00 : ∀ ξ, φ ξ ≠ 0 → ξ ≠ 0 := fun ξ h => hφ0 (subset_tsupport φ h)
    obtain ⟨R₀, hR₀, hR₀'⟩ := (hφc.isCompact.isBounded).exists_pos_norm_le
    set a₀ : ℝ := 2 * Real.pi * R₀
    have ha₀ : 0 ≤ a₀ := by positivity
    set Kq : ℝ := ‖e‖ + ∑ j, ‖ContinuousLinearMap.adjoint (A j)‖ * ‖e‖
    set K : ℝ := Real.exp (a₀ * s) * a₀ ^ 2 * Kq
    have hK : 0 ≤ K := by
      have : 0 ≤ Kq := add_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      positivity
    have hc1 : |c| = 1 := by
      have := sq_abs c; rw [hc] at this; nlinarith [abs_nonneg c, sq_nonneg (|c| - 1)]
    have hRbound : ∀ t, 0 < t → |t - s| * a₀ ≤ 1 →
        ‖R t‖ ≤ K * (t - s) ^ 2 * Real.sqrt (∫ ξ, φ ξ ^ 2) * Real.sqrt M := by
      intro t ht hts
      set H : 𝓢(𝔼, F) := T t (fun _ => 1) contDiff_const - Γ - ((t - s : ℝ) : ℂ) • D
      have hRH : R t = ∫ ξ, ⟪H ξ, v t ξ⟫_ℂ := by
        have hi := fun (g : 𝓢(𝔼, F)) => integrable_inner_of_memLp (g.memLp 2) (hvm t)
        simp only [R, k, P, PD, H, sub_apply, smul_apply, inner_sub_left, inner_smul_left,
          Complex.conj_ofReal]
        symm
        rw [integral_sub, integral_sub, integral_const_mul]
        · exact hi _
        · exact hi _
        · exact (hi _).sub (hi _)
        · exact (hi _).const_mul _
      have hHle : ∀ ξ, ‖H ξ‖ ≤ K * (t - s) ^ 2 * |φ ξ| := fun ξ => by
        by_cases hφξ : φ ξ = 0
        · simp only [H, Γ, D, sub_apply, smul_apply, hT, hφξ, zero_smul, smul_zero, sub_zero,
            norm_zero, abs_zero, mul_zero, le_refl]
        have hξR : ‖ξ‖ ≤ R₀ := hR₀' ξ (subset_tsupport φ hφξ)
        have hH : H ξ = φ ξ • ((Real.exp (-(2 * Real.pi * c * ‖ξ‖ * t)) -
            Real.exp (-(2 * Real.pi * c * ‖ξ‖ * s)) - (t - s) * (-(2 * Real.pi * c * ‖ξ‖) *
              Real.exp (-(2 * Real.pi * c * ‖ξ‖ * s)))) • halfSpaceProjAdj A c ξ e) := by
          simp only [H, Γ, D, sub_apply, smul_apply, hT, b₂, one_mul, ← Complex.coe_smul]
          push_cast
          module
        have hσ := abs_exp_sub_exp_sub_le (a := 2 * Real.pi * c * ‖ξ‖) (A₀ := a₀) (t := t) (s := s)
          (by rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), hc1,
            mul_one, abs_norm]; exact mul_le_mul_of_nonneg_left hξR (by positivity)) hts hs.le
        rw [hH, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |φ ξ| * (|_| * ‖halfSpaceProjAdj A c ξ e‖)
            ≤ |φ ξ| * ((Real.exp (a₀ * s) * a₀ ^ 2 * (t - s) ^ 2) * Kq) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul hσ (norm_halfSpaceProjAdj_le hc ξ e)
                (norm_nonneg _) (by positivity)) (abs_nonneg _)
          _ = K * (t - s) ^ 2 * |φ ξ| := by ring
      have hH2 : ∫ ξ, ‖H ξ‖ ^ 2 ≤ (K * (t - s) ^ 2) ^ 2 * ∫ ξ, φ ξ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono ((H.memLp 2).integrable_norm_pow two_ne_zero)
          (hφ2.const_mul _) fun ξ => ?_
        calc ‖H ξ‖ ^ 2 ≤ (K * (t - s) ^ 2 * |φ ξ|) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hHle ξ) 2
          _ = (K * (t - s) ^ 2) ^ 2 * φ ξ ^ 2 := by rw [mul_pow, sq_abs]
      rw [hRH]
      refine (norm_integral_inner_le (H.memLp 2) (hvm t)).trans ?_
      gcongr
      · calc Real.sqrt (∫ ξ, ‖H ξ‖ ^ 2) ≤ Real.sqrt ((K * (t - s) ^ 2) ^ 2 * ∫ ξ, φ ξ ^ 2) :=
              Real.sqrt_le_sqrt hH2
          _ = K * (t - s) ^ 2 * Real.sqrt (∫ ξ, φ ξ ^ 2) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      · exact hv2 t ht
    have hRs : R s = 0 := by simp [R, k, P, Γ]
    have hR : HasDerivAt R 0 s := by
      rw [hasDerivAt_iff_isLittleO]
      simp only [hRs, sub_zero, smul_zero]
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun t => ‖t - s‖ ^ 2) ?_
        (Asymptotics.isLittleO_pow_sub_sub s one_lt_two)
      refine Asymptotics.IsBigO.of_bound (K * Real.sqrt (∫ ξ, φ ξ ^ 2) * Real.sqrt M) ?_
      have hδ : (0 : ℝ) < 1 / (a₀ + 1) := by positivity
      filter_upwards [lt_mem_nhds hs, Metric.ball_mem_nhds s hδ] with t ht htb
      have hts : |t - s| * a₀ ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ (by positivity)] at htb
        nlinarith [abs_nonneg (t - s)]
      refine (hRbound t ht hts).trans (le_of_eq ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs]
      ring
    have hlin : HasDerivAt (fun t => ((t - s : ℝ) : ℂ) * PD t) (PD s) s := by
      have h1 : HasDerivAt (fun t : ℝ => ((t - s : ℝ) : ℂ)) 1 s := by
        simpa using ((hasDerivAt_id s).sub_const s).ofReal_comp
      convert h1.mul hPD using 1
      simp
    have hsum := (hP.add hlin).add hR
    have hk' : k = fun t => P t + ((t - s : ℝ) : ℂ) * PD t + R t := by
      funext t; simp only [R]; ring
    rw [hk']
    convert hsum using 1
    -- the derivative vanishes
    have hL : ∫ ξ, ⟪Γ ξ, (2 * Real.pi * Complex.I) • ∑ j, ((ξ j : ℝ) : ℂ) • A j (v s ξ)⟫_ℂ =
        -PD s := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Γ, D, hpair, ← diracSymbol_apply]
      by_cases hφξ : φ ξ = 0
      · simp [hφξ]
      rw [halfSpaceProj_diracSymbol hA hc (hφ00 ξ hφξ), inner_smul_right]
      simp only [b₂]
      push_cast
      ring
    rw [hL]
    ring
  exact (isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hderiv t ht).deriv) hz hz₀)

omit [CompleteSpace F] in
theorem norm_halfSpaceProj_le {c : ℝ} (hc : c ^ 2 = 1) (ξ : 𝔼) (w : F) :
    ‖halfSpaceProj A c ξ w‖ ≤ (1 + ∑ j, ‖A j‖) * ‖w‖ := by
  have hc1 : |c| = 1 := by
    have := sq_abs c; rw [hc] at this; nlinarith [abs_nonneg c, sq_nonneg (|c| - 1)]
  simp only [halfSpaceProj, diracSymbol_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hc1,
    one_mul, add_mul, one_mul, Finset.sum_mul]
  refine add_le_add_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, PiLp.smul_apply, smul_eq_mul]
  have hj : |‖ξ‖⁻¹ * ξ j| ≤ 1 := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    rw [abs_mul, abs_inv, abs_norm, inv_mul_le_one₀ (norm_pos_iff.2 hξ)]
    exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le ξ j)
  calc |‖ξ‖⁻¹ * ξ j| * ‖A j w‖ ≤ 1 * (‖A j‖ * ‖w‖) :=
        mul_le_mul hj ((A j).le_opNorm w) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

omit [CompleteSpace F] in
theorem memLp_halfSpaceProj {c : ℝ} (hc : c ^ 2 = 1) {w : 𝔼 → F} (hw : MemLp w 2) :
    MemLp (fun ξ => halfSpaceProj A c ξ (w ξ)) 2 := by
  have hm : AEStronglyMeasurable (fun ξ => halfSpaceProj A c ξ (w ξ)) volume := by
    simp only [halfSpaceProj, diracSymbol_apply]
    refine hw.aestronglyMeasurable.add (AEStronglyMeasurable.const_smul
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_) _)
    have hs : Measurable fun ξ : 𝔼 => (((‖ξ‖⁻¹ • ξ) j : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp
        ((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_norm.inv.smul measurable_id)))
    exact hs.aestronglyMeasurable.smul ((A j).continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
  exact hw.of_le_mul hm (Eventually.of_forall fun ξ => norm_halfSpaceProj_le hc ξ (w ξ))

omit [CompleteSpace F] in
/-- A function locally integrable on `U` times a continuous function with compact support in `U` is
integrable. -/
theorem integrable_smul_of_tsupport_subset {U : Set 𝔼} {φ : 𝔼 → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) {f : 𝔼 → F}
    (hf : LocallyIntegrableOn f U) : Integrable fun ξ => φ ξ • f ξ := by
  have hK : IsCompact (tsupport φ) := hφc
  have h1 : IntegrableOn (fun ξ => φ ξ • f ξ) (tsupport φ) :=
    (hf.integrableOn_compact_subset hφU hK).continuousOn_smul hφ.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset fun ξ hξ => ?_).1 h1
  exact subset_tsupport φ fun h => hξ (by simp [h])

/-- **`e^{−2πc|ξ|z}Q_c v_z` does not depend on `z`**, almost everywhere. -/
theorem ae_halfSpaceProj_eq
    (hu : ContDiffOn ℝ 1 u {q | 0 < q.2})
    (hsys : ∀ q : 𝔼 × ℝ, 0 < q.2 →
      fderiv ℝ u q (0, 1) = ∑ j, A j (fderiv ℝ u q (EuclideanSpace.single j 1, 0)))
    (hL2 : ∀ z, 0 < z → MemLp (fun x => u (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖u (x, z)‖ ^ 2 ≤ M)
    (hA : ∀ (ξ : 𝔼) (w : F), diracSymbol A ξ (diracSymbol A ξ w) = -((‖ξ‖ ^ 2 : ℝ) : ℂ) • w)
    {c : ℝ} (hc : c ^ 2 = 1) {z₀ z : ℝ} (hz₀ : 0 < z₀) (hz : 0 < z) :
    ∀ᵐ ξ : 𝔼, ξ ≠ 0 →
      Real.exp (-(2 * Real.pi * c * ‖ξ‖ * z)) • halfSpaceProj A c ξ
          (((𝓕 (halfSpaceSlice u z) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) ξ) =
        Real.exp (-(2 * Real.pi * c * ‖ξ‖ * z₀)) • halfSpaceProj A c ξ
          (((𝓕 (halfSpaceSlice u z₀) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) ξ) := by
  set v : ℝ → 𝔼 → F := fun t => ((𝓕 (halfSpaceSlice u t) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F)
  set U : Set 𝔼 := {ξ | ξ ≠ 0}
  have hU : IsOpen U := isOpen_ne
  set E : ℝ → 𝔼 → F := fun t ξ =>
    Real.exp (-(2 * Real.pi * c * ‖ξ‖ * t)) • halfSpaceProj A c ξ (v t ξ)
  have hE : ∀ t, LocallyIntegrableOn (E t) U := fun t =>
    ((memLp_halfSpaceProj hc (Lp.memLp _)).locallyIntegrable one_le_two).locallyIntegrableOn U
      |>.continuousOn_smul hU.isLocallyClosed (by fun_prop)
  have h := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun ξ => E z ξ - E z₀ ξ)
    ((hE z).sub (hE z₀)) fun φ hφ hφc hφU => ?_
  · filter_upwards [h] with ξ hξ hξ0
    exact sub_eq_zero.1 (hξ hξ0)
  have hi : ∀ t, Integrable fun ξ => φ ξ • E t ξ := fun t =>
    integrable_smul_of_tsupport_subset hφ.continuous hφc hφU (hE t)
  have hI : ∫ ξ, φ ξ • (E z ξ - E z₀ ξ) = 0 := by
    simp only [smul_sub]
    rw [integral_sub (hi z) (hi z₀)]
    refine sub_eq_zero.2 (ext_inner_left ℂ fun e => ?_)
    rw [← integral_inner (hi z), ← integral_inner (hi z₀)]
    have hk := integral_halfSpaceProj_eq hu hsys hL2 hM hA hc hφ hφc hφU e hz₀ hz
    convert hk using 2 <;>
    · funext ξ
      simp only [E, smul_smul, ← Complex.coe_smul, inner_smul_right]
      push_cast
      ring
  exact hI

omit [CompleteSpace F] in
theorem halfSpaceProj_smul (c r : ℝ) (ξ : 𝔼) (w : F) :
    halfSpaceProj A c ξ (r • w) = r • halfSpaceProj A c ξ w := by
  simp only [halfSpaceProj, smul_add, ← Complex.coe_smul, map_smul, smul_comm (r : ℂ)]

omit [CompleteSpace F] in
theorem halfSpaceProj_add_neg (ξ : 𝔼) (w : F) :
    halfSpaceProj A 1 ξ w + halfSpaceProj A (-1) ξ w = (2 : ℝ) • w := by
  simp only [halfSpaceProj, Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, neg_smul]
  module

/-- **The `L²` Paley–Wiener theorem of the upper half space**: a solution `u` of class `C¹` of
`∂_z u = ∑ⱼ Aⱼ∂ⱼu`, `A(ξ)² = −|ξ|²`, with `∫ |u(·, z)|² ≤ M` for every `z > 0`, is the extension
`𝓕⁻(e^{−2π|ξ|z}G)` of a square-integrable `G` in the decaying eigenspace of `2πiA(ξ)`,
`G + iA(ξ/|ξ|)G = 0`, with `∫ |G|² ≤ M'` for every bound `M'` of the `∫ |u(·, z)|²`. -/
theorem exists_eq_halfSpaceExt (hn : 0 < n)
    (hu : ContDiffOn ℝ 1 u {q | 0 < q.2})
    (hsys : ∀ q : 𝔼 × ℝ, 0 < q.2 →
      fderiv ℝ u q (0, 1) = ∑ j, A j (fderiv ℝ u q (EuclideanSpace.single j 1, 0)))
    (hL2 : ∀ z, 0 < z → MemLp (fun x => u (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖u (x, z)‖ ^ 2 ≤ M)
    (hA : ∀ (ξ : 𝔼) (w : F), diracSymbol A ξ (diracSymbol A ξ w) = -((‖ξ‖ ^ 2 : ℝ) : ℂ) • w) :
    ∃ G : 𝔼 → F, MemLp G 2 ∧ (∀ᵐ ξ, halfSpaceProj A 1 ξ (G ξ) = 0) ∧
      (∀ q : 𝔼 × ℝ, 0 < q.2 → u q = halfSpaceExt G q) ∧
      ∀ M', (∀ z, 0 < z → ∫ x, ‖u (x, z)‖ ^ 2 ≤ M') → ∫ ξ, ‖G ξ‖ ^ 2 ≤ M' := by
  set v : ℝ → 𝔼 → F := fun t => ((𝓕 (halfSpaceSlice u t) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F)
  have hvm : ∀ t, MemLp (v t) 2 := fun t => Lp.memLp _
  have hv2 : ∀ t, 0 < t → ∫ ξ, ‖v t ξ‖ ^ 2 ≤ M := fun t ht =>
    (integral_norm_sq_fourier_halfSpaceSlice (hL2 t ht)).trans_le (hM t ht)
  have hM0 : 0 ≤ M := (integral_nonneg fun x => by positivity).trans (hM 1 one_pos)
  have hne : ∀ᵐ ξ : 𝔼, ξ ≠ 0 := by
    have : Nontrivial 𝔼 :=
      ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h => by
        simpa using congrArg (fun x : 𝔼 => x ⟨0, hn⟩) h⟩⟩
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  set Kq : ℝ := 1 + ∑ j, ‖A j‖
  -- the decaying projection vanishes
  have hdec : ∀ z₀, 0 < z₀ → ∀ᵐ ξ, halfSpaceProj A 1 ξ (v z₀ ξ) = 0 := by
    intro z₀ hz₀
    set g : 𝔼 → ℝ := fun ξ => ‖halfSpaceProj A 1 ξ (v z₀ ξ)‖ ^ 2
    have hrel : ∀ z, 0 < z → ∀ᵐ ξ, ‖halfSpaceProj A 1 ξ (v z ξ)‖ ^ 2 =
        Real.exp (4 * Real.pi * ‖ξ‖ * (z - z₀)) * g ξ := fun z hz => by
      filter_upwards [ae_halfSpaceProj_eq hu hsys hL2 hM hA (c := 1) (by norm_num) hz₀ hz, hne]
        with ξ hξ hξ0
      have h := congrArg (fun w => Real.exp (2 * Real.pi * 1 * ‖ξ‖ * z) • w) (hξ hξ0)
      simp only [smul_smul, ← Real.exp_add] at h
      rw [show 2 * Real.pi * 1 * ‖ξ‖ * z + -(2 * Real.pi * 1 * ‖ξ‖ * z) = 0 by ring,
        Real.exp_zero, one_smul] at h
      rw [h, norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hgi : ∀ z, 0 < z → Integrable fun ξ => ‖halfSpaceProj A 1 ξ (v z ξ)‖ ^ 2 := fun z _ =>
      (memLp_halfSpaceProj (c := 1) (by norm_num) (hvm z)).integrable_norm_pow two_ne_zero
    have hgle : ∀ z, 0 < z → ∫ ξ, ‖halfSpaceProj A 1 ξ (v z ξ)‖ ^ 2 ≤ Kq ^ 2 * M := fun z hz => by
      calc ∫ ξ, ‖halfSpaceProj A 1 ξ (v z ξ)‖ ^ 2 ≤ ∫ ξ, Kq ^ 2 * ‖v z ξ‖ ^ 2 :=
            integral_mono (hgi z hz) ((hvm z).integrable_norm_pow two_ne_zero |>.const_mul _)
              fun ξ => by
                simp only
                rw [← mul_pow]
                exact pow_le_pow_left₀ (norm_nonneg _) (norm_halfSpaceProj_le (by norm_num) ξ _) 2
        _ = Kq ^ 2 * ∫ ξ, ‖v z ξ‖ ^ 2 := integral_const_mul _ _
        _ ≤ Kq ^ 2 * M := mul_le_mul_of_nonneg_left (hv2 z hz) (sq_nonneg _)
    -- `|ξ| g` has integral at most `Kq² M/(4πk)` for every `k ≥ 1`
    set h : 𝔼 → ℝ := fun ξ => ‖ξ‖ * g ξ
    have hg0 : ∀ ξ, 0 ≤ g ξ := fun ξ => sq_nonneg _
    have hhi : Integrable h := by
      refine ((hgi (z₀ + 1) (by linarith)).const_mul (1 / (4 * Real.pi))).mono'
        (continuous_norm.aestronglyMeasurable.mul (hgi z₀ hz₀).aestronglyMeasurable) ?_
      filter_upwards [hrel (z₀ + 1) (by linarith)] with ξ hξ
      rw [hξ, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hg0 ξ))]
      have h1 := Real.add_one_le_exp (4 * Real.pi * ‖ξ‖ * (z₀ + 1 - z₀))
      have hπ := Real.pi_pos
      rw [show 1 / (4 * Real.pi) * (Real.exp (4 * Real.pi * ‖ξ‖ * (z₀ + 1 - z₀)) * g ξ) =
        Real.exp (4 * Real.pi * ‖ξ‖ * (z₀ + 1 - z₀)) * g ξ / (4 * Real.pi) by ring,
        le_div_iff₀ (by positivity)]
      nlinarith [hg0 ξ, norm_nonneg ξ]
    have hhle : ∀ k : ℕ, ∫ ξ, h ξ ≤ Kq ^ 2 * M / (4 * Real.pi * (k + 1)) := fun k => by
      have hz : 0 < z₀ + (k + 1) := by positivity
      rw [le_div_iff₀ (by positivity), ← integral_mul_const]
      refine (integral_mono_ae (hhi.mul_const _) (hgi _ hz) ?_).trans (hgle _ hz)
      filter_upwards [hrel _ hz] with ξ hξ
      rw [hξ]
      have h1 := Real.add_one_le_exp (4 * Real.pi * ‖ξ‖ * (z₀ + (k + 1) - z₀))
      have hπ := Real.pi_pos
      simp only [h]
      nlinarith [hg0 ξ, norm_nonneg ξ, mul_nonneg (norm_nonneg ξ) (hg0 ξ)]
    have hh0 : ∫ ξ, h ξ ≤ 0 := by
      have : Tendsto (fun k : ℕ => (4 * Real.pi * ((k : ℝ) + 1))) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ge_of_tendsto' (tendsto_const_nhds.div_atTop this) hhle
    have hhz : h =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ξ => mul_nonneg (norm_nonneg _) (hg0 ξ)) hhi).1
        (le_antisymm hh0 (integral_nonneg fun ξ => mul_nonneg (norm_nonneg _) (hg0 ξ)))
    filter_upwards [hhz, hne] with ξ hξ hξ0
    have : g ξ = 0 := by
      simpa [h, norm_ne_zero_iff.2 hξ0] using hξ
    simpa [g] using this
  -- the evolution of the growing projection
  set G : 𝔼 → F := fun ξ => Real.exp (2 * Real.pi * ‖ξ‖) • v 1 ξ
  have hvG : ∀ z, 0 < z → v z =ᵐ[volume] fun ξ => Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) • G ξ := by
    intro z hz
    filter_upwards [ae_halfSpaceProj_eq hu hsys hL2 hM hA (c := -1) (by norm_num) one_pos hz,
      hdec z hz, hdec 1 one_pos, hne] with ξ h1 h2 h3 h0
    have e1 := halfSpaceProj_add_neg (A := A) ξ (v z ξ)
    have e2 := halfSpaceProj_add_neg (A := A) ξ (v 1 ξ)
    rw [h2, zero_add] at e1
    rw [h3, zero_add] at e2
    have h := h1 h0
    rw [e1, e2] at h
    have h' := congrArg (fun w => (Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) / 2) • w) h
    simp only [G, smul_smul, ← Real.exp_add] at h' ⊢
    convert h' using 2
    · rw [← one_smul ℝ (v z ξ)]
      congr 1
      rw [mul_comm _ (2 : ℝ), ← mul_assoc]
      field_simp
      rw [← Real.exp_add]
      ring_nf
      all_goals simp
    · field_simp
      rw [← Real.exp_add]
      ring_nf
  -- `G` is square integrable with `∫ |G|² ≤ M`
  have hGm : AEStronglyMeasurable G volume :=
    (by fun_prop : Continuous fun ξ : 𝔼 => Real.exp (2 * Real.pi * ‖ξ‖)).aestronglyMeasurable.smul
      (hvm 1).aestronglyMeasurable
  have hlin : ∀ M', (∀ z, 0 < z → ∫ x, ‖u (x, z)‖ ^ 2 ≤ M') →
      ∫⁻ ξ, ENNReal.ofReal (‖G ξ‖ ^ 2) ≤ ENNReal.ofReal M' := by
    intro M hM
    set z : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hz : ∀ k, 0 < z k := fun k => by positivity
    have hk : ∀ k, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-(4 * Real.pi * ‖ξ‖ * z k)) * ‖G ξ‖ ^ 2) ≤
        ENNReal.ofReal M := fun k => by
      have hae : (fun ξ => ‖v (z k) ξ‖ ^ 2) =ᵐ[volume]
          fun ξ => Real.exp (-(4 * Real.pi * ‖ξ‖ * z k)) * ‖G ξ‖ ^ 2 := by
        filter_upwards [hvG (z k) (hz k)] with ξ hξ
        rw [hξ, norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      rw [← lintegral_congr_ae (hae.mono fun ξ h => congrArg ENNReal.ofReal h),
        ← ofReal_integral_eq_lintegral_ofReal
        ((hvm _).integrable_norm_pow two_ne_zero) (Eventually.of_forall fun ξ => by positivity)]
      exact ENNReal.ofReal_le_ofReal ((integral_norm_sq_fourier_halfSpaceSlice
        (hL2 _ (hz k))).trans_le (hM _ (hz k)))
    calc ∫⁻ ξ, ENNReal.ofReal (‖G ξ‖ ^ 2)
        = ∫⁻ ξ, liminf (fun k => ENNReal.ofReal
            (Real.exp (-(4 * Real.pi * ‖ξ‖ * z k)) * ‖G ξ‖ ^ 2)) atTop := by
          refine lintegral_congr fun ξ => (Tendsto.liminf_eq ?_).symm
          refine ENNReal.tendsto_ofReal ?_
          have h0 : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          have : Tendsto (fun k => Real.exp (-(4 * Real.pi * ‖ξ‖ * z k))) atTop (𝓝 1) := by
            simpa using ((h0.const_mul (4 * Real.pi * ‖ξ‖)).neg).rexp
          simpa using this.mul_const (‖G ξ‖ ^ 2)
      _ ≤ liminf (fun k => ∫⁻ ξ, ENNReal.ofReal
            (Real.exp (-(4 * Real.pi * ‖ξ‖ * z k)) * ‖G ξ‖ ^ 2)) atTop :=
          lintegral_liminf_le' fun k => (((by fun_prop : Continuous fun ξ : 𝔼 =>
            Real.exp (-(4 * Real.pi * ‖ξ‖ * z k))).aemeasurable.mul
              (hGm.norm.aemeasurable.pow_const 2)).ennreal_ofReal)
      _ ≤ ENNReal.ofReal M := liminf_le_of_le (by isBoundedDefault) fun b hb => by
          obtain ⟨k, hk'⟩ := hb.exists
          exact hk'.trans (hk k)
  have hGi : Integrable fun ξ => ‖G ξ‖ ^ 2 :=
    ⟨hGm.norm.pow 2, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ξ => by
      positivity)).2 ((hlin M hM).trans_lt ENNReal.ofReal_lt_top)⟩
  have hG : MemLp G 2 := (memLp_two_iff_integrable_sq_norm hGm).2 hGi
  refine ⟨G, hG, ?_, fun q hq => ?_, ?_⟩
  · filter_upwards [hdec 1 one_pos] with ξ hξ
    rw [halfSpaceProj_smul, hξ, smul_zero]
  · -- the slices agree in `L²`, and both are continuous
    set z := q.2
    have hsl : (hL2 z hq).toLp _ = (memLp_halfSpaceExt hG hq).toLp _ := by
      rw [toLp_halfSpaceExt hG hq, ← halfSpaceSlice_of_memLp (hL2 z hq)]
      have h𝓕 : 𝓕 (halfSpaceSlice u z) = (memLp_exp_smul hG hq.le).toLp _ := by
        refine Lp.ext ?_
        filter_upwards [hvG z hq, (memLp_exp_smul hG hq.le).coeFn_toLp] with ξ h1 h2
        rw [h2]
        exact h1
      rw [← h𝓕, fourierInv_fourier_eq]
    have hae := (MemLp.toLp_eq_toLp_iff _ _).1 hsl
    have hc1 : Continuous fun x => u (x, z) :=
      hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => hq
    have hc2 : Continuous fun x => halfSpaceExt G (x, z) :=
      (contDiffOn_halfSpaceExt hG).continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun _ => hq
    have := congrFun ((Continuous.ae_eq_iff_eq volume hc1 hc2).1 hae) q.1
    simpa using this
  · intro M' hM'
    have h := ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall fun ξ => by positivity)
    have h' := hlin M' hM'
    rw [← h] at h'
    exact (ENNReal.ofReal_le_ofReal_iff
      ((integral_nonneg fun x => by positivity).trans (hM' 1 one_pos))).1 h'

/-! ## The extension solves the system -/

omit [CompleteSpace F] in
theorem integrable_fderiv_halfSpaceExt_integrand {G : 𝔼 → F} (hG : MemLp G 2) {z : ℝ} (hz : 0 < z)
    (v : 𝔼) (t : ℝ) :
    Integrable fun ξ => ((2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ) -
      (2 * Real.pi * ‖ξ‖ * t : ℝ)) * (Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) : ℂ)) • G ξ := by
  refine ((integrable_one_add_norm_mul_exp_mul_norm hG hz).const_mul
    (2 * Real.pi * (‖v‖ + |t|))).mono' ((by fun_prop : Continuous fun ξ : 𝔼 =>
      ((2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ) - (2 * Real.pi * ‖ξ‖ * t : ℝ)) *
        (Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) : ℂ))).aestronglyMeasurable.smul
          hG.aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
  have hπ := Real.pi_pos
  have h1 : ‖(2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ) - (2 * Real.pi * ‖ξ‖ * t : ℝ))‖ ≤
      2 * Real.pi * (‖v‖ + |t|) * (1 + ‖ξ‖) := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_norm, mul_one, abs_of_pos hπ, abs_two]
    have := abs_real_inner_le_norm ξ v
    nlinarith [norm_nonneg ξ, norm_nonneg v, abs_nonneg t, mul_nonneg (norm_nonneg ξ) (abs_nonneg t)]
  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖_‖ * Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) * ‖G ξ‖
      ≤ 2 * Real.pi * (‖v‖ + |t|) * (1 + ‖ξ‖) * Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) * ‖G ξ‖ := by
        gcongr
    _ = _ := by ring

/-- A continuous linear map commutes with the inverse Fourier transform of an integrable function. -/
theorem continuousLinearMap_apply_fourierInv (L : F →L[ℂ] F) {f : 𝔼 → F} (hf : Integrable f) (x : 𝔼) :
    L (𝓕⁻ f x) = 𝓕⁻ (fun ξ => L (f ξ)) x := by
  have hi : Integrable fun v : 𝔼 => 𝐞 (inner ℝ v x) • f v := by
    simpa [inner_neg_right] using (Real.fourierIntegral_convergent_iff (-x)).2 hf
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← L.integral_comp_comm hi]
  congr 1
  funext v
  simp [Circle.smul_def]

/-- **The extension of a `G` in the decaying eigenspace solves the system**: if
`G + iA(ξ/|ξ|)G = 0` almost everywhere, then `∂_z U = ∑ⱼ Aⱼ∂ⱼU` for `U = 𝓕⁻(e^{−2π|ξ|z}G)`. -/
theorem fderiv_halfSpaceExt_system {G : 𝔼 → F} (hG : MemLp G 2)
    (hdec : ∀ᵐ ξ, halfSpaceProj A 1 ξ (G ξ) = 0) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (halfSpaceExt G) q (0, 1) =
      ∑ j, A j (fderiv ℝ (halfSpaceExt G) q (EuclideanSpace.single j 1, 0)) := by
  simp only [fderiv_halfSpaceExt hG hq]
  rw [Finset.sum_congr rfl fun j _ =>
    continuousLinearMap_apply_fourierInv (A j) (integrable_fderiv_halfSpaceExt_integrand hG hq _ _) q.1]
  rw [Real.fourierInv_eq]
  simp only [Real.fourierInv_eq]
  rw [← integral_finsetSum _ fun j _ => ?_]
  · refine integral_congr_ae ?_
    filter_upwards [hdec] with ξ hξ
    rw [← Finset.smul_sum]
    congr 1
    simp only [map_smul, inner_zero_right, Complex.ofReal_zero, mul_zero, mul_one, zero_sub,
      mul_zero, sub_zero]
    have hB : diracSymbol A ξ (G ξ) = (‖ξ‖ : ℂ) • diracSymbol A (‖ξ‖⁻¹ • ξ) (G ξ) := by
      rcases eq_or_ne ξ 0 with rfl | h0
      · simp [diracSymbol_apply]
      have hξs : diracSymbol A ξ = (‖ξ‖ : ℂ) • diracSymbol A (‖ξ‖⁻¹ • ξ) := by
        conv_lhs => rw [show ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ) by
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]]
        rw [diracSymbol_smul]
      rw [hξs]
      rfl
    have hI : Complex.I • diracSymbol A (‖ξ‖⁻¹ • ξ) (G ξ) = -G ξ := by
      simp only [halfSpaceProj, Complex.ofReal_one, one_mul] at hξ
      exact eq_neg_of_add_eq_zero_right hξ
    have hsum : (∑ j, (2 * (Real.pi : ℂ) * Complex.I *
        ((inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) *
          (Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℂ)) • A j (G ξ)) =
        (2 * (Real.pi : ℂ) * Complex.I * (Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℂ)) •
          diracSymbol A ξ (G ξ) := by
      rw [diracSymbol_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      congr 1
      simp [EuclideanSpace.inner_single_right]
      ring
    rw [hsum, hB, smul_smul, show 2 * (Real.pi : ℂ) * Complex.I *
        (Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℂ) * (‖ξ‖ : ℂ) =
      (2 * Real.pi * Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) * ‖ξ‖ : ℝ) * Complex.I by
        push_cast; ring, mul_smul _ Complex.I, hI, smul_neg, ← neg_smul]
    congr 1
    push_cast
    ring
  · have hi := (A j).integrable_comp (integrable_fderiv_halfSpaceExt_integrand hG hq
      (EuclideanSpace.single j 1) 0)
    simpa [inner_neg_right] using (Real.fourierIntegral_convergent_iff (-q.1)).2 hi

omit [CompleteSpace F] in
/-- The inverse Fourier transform is additive on integrable functions. -/
theorem fourierInv_add_of_integrable {f g : 𝔼 → F} (hf : Integrable f) (hg : Integrable g)
    (x : 𝔼) : 𝓕⁻ (fun ξ => f ξ + g ξ) x = 𝓕⁻ f x + 𝓕⁻ g x := by
  simp only [Real.fourierInv_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff (-x)).2 hf |>.congr
    (ae_of_all _ fun v => by simp [inner_neg_right]))
    ((Real.fourierIntegral_convergent_iff (-x)).2 hg |>.congr
      (ae_of_all _ fun v => by simp [inner_neg_right]))

omit [CompleteSpace F] in
/-- The inverse Fourier transform commutes with finite sums of integrable functions. -/
theorem fourierInv_sum_of_integrable {κ : Type*} (s : Finset κ) {f : κ → 𝔼 → F}
    (hf : ∀ i ∈ s, Integrable (f i)) (x : 𝔼) :
    𝓕⁻ (fun ξ => ∑ i ∈ s, f i ξ) x = ∑ i ∈ s, 𝓕⁻ (f i) x := by
  simp only [Real.fourierInv_eq, Finset.smul_sum]
  exact integral_finsetSum _ fun i hi => ((Real.fourierIntegral_convergent_iff (-x)).2 (hf i hi)).congr
    (ae_of_all _ fun v => by simp [inner_neg_right])

end ClassicalAnalysis
