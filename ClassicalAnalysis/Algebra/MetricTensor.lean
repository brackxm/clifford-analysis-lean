/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A metric tensor on `ℝⁿ` and on `ℝ × ℝᵐ`

A symmetric positive definite `G̃ ∈ ℝ^{n×n}` (`Matrix.PosDef`) gives the quadratic form
`|x|²_g = xᵀG̃x` (`metricSq`), the setting of [BDKD07b, §2]. Here:

* `exists_transpose_mul_self_eq`, `metricFactor` — **a factor** `L` with `LᵀL = G̃`
  ([BDKD07b, §4]'s `G = BᵀB`), through the square root of the continuous functional calculus;
  `metricSq_eq_dotProduct` — `|x|²_g = (Lx)·(Lx)`; `abs_det_metricFactor` — `|det L| = √det G̃`;
* `integral_comp_mulVec` — **the linear change of variables** `∫ f(Ax) dx = |det A|⁻¹ ∫ f`, and
  `hasCompactSupport_comp_mulVec`, compact support preserved;
* `exists_mul_le_metricSq`, `exists_metricSq_le_mul` — `λ‖x‖² ≤ |x|²_g ≤ Λ‖x‖²` (sup norm);
* on `ℝ^{m+1} = ℝ × ℝᵐ`, `G̃ = (g₀₀, uᵀ; u, G)` with `G = spatialBlock G̃`, `u = mixedRow G̃`,
  `w = G⁻¹u` (`metricShift`) and `c = g₀₀ − uᵀG⁻¹u` (`schurComplement`):
  `metricSq_cons` — **completing the square**, `|(t, y)|²_g = |y + tw|²_G + ct²`;
  `inv_zero_zero_eq` — `g⁰⁰ = det G/det G̃`; `schurComplement_mul_inv_zero_zero` — `c g⁰⁰ = 1`;
  `det_eq_det_mul_schurComplement` — **`det G̃ = det G (g₀₀ − uᵀG⁻¹u)`** [BDKD07b, §5];
  `inv_zero_succ` — `g^{0k} = −g⁰⁰ wₖ`;
* `blockMetric` — `(g₀₀, uᵀ; u, G)` from its blocks, positive definite when `G` is and
  `g₀₀ − uᵀG⁻¹u > 0` (`posDef_blockMetric`);
* [BDKD07b, conference version]: `inv_submatrix_succ_eq_iff` — **Lemma 2.1**, the spatial block of
  `G̃⁻¹` is `G⁻¹` exactly when `g₀₀g⁰⁰ = 1` and `u = 0` (`inv_submatrix_succ_eq_iff_mixedRow`), with
  (2.7) `mul_inv_zero_succ_eq_zero`; `blockMetric_transpose_mul_self` — the factorization
  `G̃ = (1, 0; 0, Bᵀ)(g₀₀, vᵀ; v, 𝟏)(1, 0; 0, B)` of the proof of Lemma 3.1, with
  `det_blockMetric_one_zero` and `dotProduct_inv_transpose_mulVec`; `metricSq_cons_one_scaled` —
  `|(1, y)|²_g = c(|z|² + 1)` in the proof of Lemma 3.2.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped MatrixOrder

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## The quadratic form and a factor -/

/-- **The metric square** `|x|²_g = xᵀMx = ∑ₖₗ Mₖₗ xᵏ xˡ`. -/
def metricSq (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

theorem metricSq_smul (M : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (x : Fin n → ℝ) :
    metricSq M (a • x) = a ^ 2 * metricSq M x := by
  simp only [metricSq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem metricSq_neg (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    metricSq M (-x) = metricSq M x := by
  simp [metricSq, mulVec_neg]

theorem continuous_metricSq (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (metricSq M) := by
  unfold metricSq
  fun_prop

/-- A positive definite real matrix is `LᵀL`, here with `L = Lᵀ` its square root. -/
theorem exists_transpose_mul_self_eq {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, Lᵀ * L = M := by
  obtain ⟨X, hX, -, h⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hM.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hM.posSemidef.nonneg)
  refine ⟨X, ?_⟩
  have hT : Xᵀ = X := by simpa [IsSelfAdjoint, star_eq_conjTranspose] using hX.star_eq
  rw [hT, h]

open Classical in
/-- **A factor of the metric**: a matrix `L` with `LᵀL = M` when one exists (for `M` positive
definite, `exists_transpose_mul_self_eq`), and `1` otherwise. -/
def metricFactor (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if h : ∃ L : Matrix (Fin n) (Fin n) ℝ, Lᵀ * L = M then h.choose else 1

theorem metricFactor_transpose_mul_self {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (metricFactor M)ᵀ * metricFactor M = M := by
  have h := exists_transpose_mul_self_eq hM
  rw [metricFactor, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- `(Lx)·(Ly) = xᵀ(LᵀL)y`. -/
theorem dotProduct_mulVec_mulVec (L : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    (L *ᵥ x) ⬝ᵥ (L *ᵥ y) = x ⬝ᵥ ((Lᵀ * L) *ᵥ y) := by
  rw [dotProduct_mulVec, dotProduct_mulVec, ← vecMul_vecMul, vecMul_transpose]

/-- `|x|²_g = (Lx)·(Lx)` for the factor `L`. -/
theorem metricSq_eq_dotProduct {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (x : Fin n → ℝ) :
    metricSq M x = (metricFactor M *ᵥ x) ⬝ᵥ (metricFactor M *ᵥ x) := by
  rw [dotProduct_mulVec_mulVec, metricFactor_transpose_mul_self hM, metricSq]

theorem det_metricFactor_sq {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (metricFactor M).det ^ 2 = M.det := by
  conv_rhs => rw [← metricFactor_transpose_mul_self hM]
  rw [det_mul, det_transpose, sq]

/-- `|det L| = √det M`. -/
theorem abs_det_metricFactor {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    |(metricFactor M).det| = √M.det := by
  rw [← det_metricFactor_sq hM, Real.sqrt_sq_eq_abs]

theorem det_metricFactor_ne_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (metricFactor M).det ≠ 0 := by
  intro h
  have := det_metricFactor_sq hM
  rw [h] at this
  exact (hM.det_pos).ne' (by simpa using this.symm)

theorem metricSq_pos {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {x : Fin n → ℝ}
    (hx : x ≠ 0) : 0 < metricSq M x := by
  simpa [metricSq] using hM.dotProduct_mulVec_pos hx

theorem metricSq_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (x : Fin n → ℝ) :
    0 ≤ metricSq M x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [metricSq]
  · exact (metricSq_pos hM hx).le

/-- **The metric is comparable with the sup norm from below**: `λ‖x‖² ≤ |x|²_g`, `λ > 0`. -/
theorem exists_mul_le_metricSq {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ l : ℝ, 0 < l ∧ ∀ x : Fin n → ℝ, l * ‖x‖ ^ 2 ≤ metricSq M x := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0, metricSq]⟩
  have hS : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
    obtain ⟨i⟩ := hn
    refine ⟨Pi.single i 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne (continuous_metricSq M).continuousOn
  have hx₀0 : x₀ ≠ 0 := by
    intro h
    rw [h, Metric.mem_sphere, dist_self] at hx₀
    exact zero_ne_one hx₀
  refine ⟨metricSq M x₀, metricSq_pos hM hx₀0, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [metricSq]
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hxn.ne']
  have h := hmin hmem
  simp only [Set.mem_ofPred_eq, metricSq_smul] at h
  have h2 : (‖x‖⁻¹) ^ 2 * ‖x‖ ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hxn.ne', one_pow]
  have hp : 0 < ‖x‖ ^ 2 := by positivity
  calc metricSq M x₀ * ‖x‖ ^ 2 ≤ (‖x‖⁻¹) ^ 2 * metricSq M x * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h hp.le
    _ = metricSq M x := by rw [mul_comm _ (metricSq M x), mul_assoc, h2, mul_one]

/-- **The metric is comparable with the sup norm from above**: `|x|²_g ≤ Λ‖x‖²`. -/
theorem exists_metricSq_le_mul (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x : Fin n → ℝ, |metricSq M x| ≤ Λ * ‖x‖ ^ 2 := by
  refine ⟨∑ i, ∑ j, |M i j|, by positivity, fun x => ?_⟩
  have hx : ∀ i, |x i| ≤ ‖x‖ := fun i => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  simp only [metricSq, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  calc |x i| * (|M i j| * |x j|) ≤ ‖x‖ * (|M i j| * ‖x‖) := by
        gcongr
        · exact hx i
        · exact hx j
    _ = |M i j| * ‖x‖ ^ 2 := by ring

/-! ## The linear change of variables -/

/-- **The linear change of variables**: `∫ f(Ax) dx = |det A|⁻¹ ∫ f(y) dy` for `det A ≠ 0`. -/
theorem integral_comp_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (f : (Fin n → ℝ) → E) :
    ∫ x, f (A *ᵥ x) = |A.det|⁻¹ • ∫ y, f y := by
  set T : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ := Matrix.toLin' A
  have hT : LinearMap.det T ≠ 0 := by rwa [LinearMap.det_toLin']
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hT
  have hemb : MeasurableEmbedding T := by
    exact (LinearMap.equivOfDetNeZero T hT).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h := hemb.integral_map (μ := volume) f
  rw [hmap, integral_smul_measure, LinearMap.det_toLin'] at h
  rw [show (fun x => f (A *ᵥ x)) = fun x => f (T x) from rfl, ← h,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

/-- Integrability is preserved by an invertible linear change of variables. -/
theorem integrable_comp_mulVec_iff {E : Type*} [NormedAddCommGroup E]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {f : (Fin n → ℝ) → E} :
    Integrable (fun x => f (A *ᵥ x)) ↔ Integrable f := by
  set T : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ := Matrix.toLin' A
  have hT : LinearMap.det T ≠ 0 := by rwa [LinearMap.det_toLin']
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hT
  have hemb : MeasurableEmbedding T :=
    (LinearMap.equivOfDetNeZero T hT).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [show (fun x => f (A *ᵥ x)) = f ∘ T from rfl, ← hemb.integrable_map_iff, hmap,
    integrable_smul_measure (by simpa using hT) (by simp)]

/-- Local integrability is preserved by an invertible linear change of variables. -/
theorem locallyIntegrable_comp_mulVec {E : Type*} [NormedAddCommGroup E]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {f : (Fin n → ℝ) → E}
    (hf : LocallyIntegrable f) : LocallyIntegrable (fun x => f (A *ᵥ x)) := by
  rw [locallyIntegrable_iff] at hf ⊢
  intro K hK
  set T : (Fin n → ℝ) →L[ℝ] Fin n → ℝ := (Matrix.mulVecLin A).toContinuousLinearMap
  have hinj : Function.Injective (fun x => A *ᵥ x) :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hA))
  have hKc : IsCompact ((fun x => A *ᵥ x) '' K) := hK.image T.continuous
  have hi := (hf _ hKc).integrable_indicator hKc.isClosed.measurableSet
  have hind : K.indicator (fun x => f (A *ᵥ x)) =
      fun x => ((fun x => A *ᵥ x) '' K).indicator f (A *ᵥ x) := by
    funext x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_image_of_mem _ hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
      rintro ⟨y, hy, hxy⟩
      exact hx (hinj hxy ▸ hy)
  rw [← integrable_indicator_iff hK.isClosed.measurableSet, hind]
  exact (integrable_comp_mulVec_iff hA).2 hi

/-- Compact support is preserved by an invertible linear change of variables. -/
theorem hasCompactSupport_comp_mulVec {E : Type*} [Zero E] {f : (Fin n → ℝ) → E}
    (hf : HasCompactSupport f) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    HasCompactSupport fun x => f (A *ᵥ x) :=
  hf.comp_homeomorph (LinearMap.equivOfDetNeZero (Matrix.toLin' A)
    (by rwa [LinearMap.det_toLin'])).toContinuousLinearEquiv.toHomeomorph

/-! ## The metric on `ℝ^{m+1} = ℝ × ℝᵐ` in blocks -/

variable {m : ℕ}

/-- **The induced metric** `G = (g_{kl})_{k,l=1,…,m}`, the restriction of `G̃` to `x⁰ = 0`. -/
def spatialBlock (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Gt.submatrix Fin.succ Fin.succ

/-- **The mixed row** `uᵀ = (g₀₁, …, g₀ₘ)`. -/
def mixedRow (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ := fun k => Gt 0 k.succ

/-- **The shift** `w = G⁻¹u`. -/
def metricShift (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ :=
  (spatialBlock Gt)⁻¹ *ᵥ mixedRow Gt

/-- **The Schur complement** `c = g₀₀ − uᵀG⁻¹u`. -/
def schurComplement (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  Gt 0 0 - mixedRow Gt ⬝ᵥ metricShift Gt

theorem posDef_spatialBlock {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    (spatialBlock Gt).PosDef :=
  hG.submatrix (Fin.succ_injective m)

/-- `G w = u`. -/
theorem spatialBlock_mulVec_metricShift {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : (spatialBlock Gt).PosDef) : spatialBlock Gt *ᵥ metricShift Gt = mixedRow Gt := by
  rw [metricShift, mulVec_mulVec, mul_nonsing_inv _ (hG.isUnit.map Matrix.detMonoidHom),
    one_mulVec]

/-- `(G̃x)` at `x = (t, y)`, the first coordinate. -/
theorem mulVec_cons_zero (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ) (y : Fin m → ℝ) :
    (Gt *ᵥ Fin.cons t y) 0 = Gt 0 0 * t + mixedRow Gt ⬝ᵥ y := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, mixedRow]

/-- `(G̃x)` at `x = (t, y)`, the coordinates `k ≥ 1`. -/
theorem mulVec_cons_succ (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ) (y : Fin m → ℝ)
    (k : Fin m) :
    (Gt *ᵥ Fin.cons t y) k.succ = Gt k.succ 0 * t + (spatialBlock Gt *ᵥ y) k := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, spatialBlock]

/-- **Completing the square**: `|(t, y)|²_g = |y + tw|²_G + c t²`. -/
theorem metricSq_cons {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : Gt.IsHermitian)
    (hG : (spatialBlock Gt).PosDef) (t : ℝ) (y : Fin m → ℝ) :
    metricSq Gt (Fin.cons t y) =
      metricSq (spatialBlock Gt) (y + t • metricShift Gt) + schurComplement Gt * t ^ 2 := by
  have hGw := spatialBlock_mulVec_metricShift hG
  have hGT : (spatialBlock Gt)ᵀ = spatialBlock Gt := hG.isHermitian.isSymm.eq
  have hcol : ∀ k : Fin m, Gt k.succ 0 = mixedRow Gt k := fun k =>
    hS.isSymm.apply 0 k.succ
  have h1 : metricSq Gt (Fin.cons t y) =
      t * (Gt 0 0 * t + mixedRow Gt ⬝ᵥ y) +
        y ⬝ᵥ (t • mixedRow Gt + spatialBlock Gt *ᵥ y) := by
    rw [metricSq, dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mulVec_cons_zero, mulVec_cons_succ, hcol]
    congr 1
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hA : y ⬝ᵥ (spatialBlock Gt *ᵥ metricShift Gt) = mixedRow Gt ⬝ᵥ y := by
    rw [hGw, dotProduct_comm]
  have hB : metricShift Gt ⬝ᵥ (spatialBlock Gt *ᵥ y) = mixedRow Gt ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hGT, hGw]
  rw [h1, metricSq, schurComplement]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [hA, hB, hGw, dotProduct_comm y (mixedRow Gt),
    dotProduct_comm (metricShift Gt) (mixedRow Gt)]
  ring

/-- **`g⁰⁰ = det G/det G̃`**, by Cramer's rule. -/
theorem inv_zero_zero_eq (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Gt⁻¹ 0 0 = (spatialBlock Gt).det / Gt.det := by
  rw [inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero,
    Ring.inverse_eq_inv']
  simp [spatialBlock, div_eq_inv_mul]

/-- The column `0` of `G̃⁻¹` below the diagonal: `g^{k0} = −g⁰⁰ wₖ`. -/
theorem inv_succ_zero {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) (k : Fin m) :
    Gt⁻¹ k.succ 0 = -(Gt⁻¹ 0 0 * metricShift Gt k) := by
  have hGs := posDef_spatialBlock hG
  have hU : IsUnit Gt.det := hG.isUnit.map Matrix.detMonoidHom
  have hcol : ∀ k : Fin m, Gt k.succ 0 = mixedRow Gt k := fun k =>
    hG.isHermitian.isSymm.apply 0 k.succ
  set v : Fin m → ℝ := fun k => Gt⁻¹ k.succ 0
  have hrow : ∀ k : Fin m, mixedRow Gt k * Gt⁻¹ 0 0 + (spatialBlock Gt *ᵥ v) k = 0 := by
    intro k
    have h := congrFun (congrFun (mul_nonsing_inv Gt hU) k.succ) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_succ] at h
    rw [← hcol k]
    simpa [mulVec, dotProduct, spatialBlock, v] using h
  have hv : spatialBlock Gt *ᵥ v = spatialBlock Gt *ᵥ (-(Gt⁻¹ 0 0) • metricShift Gt) := by
    funext k
    rw [mulVec_smul, spatialBlock_mulVec_metricShift hGs]
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [hrow k]
  have hinj := (mulVec_injective_iff_isUnit.2 hGs.isUnit) hv
  have := congrFun hinj k
  simp only [v, Pi.smul_apply, smul_eq_mul] at this
  rw [this]
  ring

/-- The row `0` of `G̃⁻¹`: `g^{0k} = −g⁰⁰ wₖ`. -/
theorem inv_zero_succ {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) (k : Fin m) :
    Gt⁻¹ 0 k.succ = -(Gt⁻¹ 0 0 * metricShift Gt k) := by
  rw [← inv_succ_zero hG k]
  exact hG.inv.isHermitian.isSymm.apply k.succ 0

/-- **`c g⁰⁰ = 1`**: `(g₀₀ − uᵀG⁻¹u) g⁰⁰ = 1`. -/
theorem schurComplement_mul_inv_zero_zero {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) : schurComplement Gt * Gt⁻¹ 0 0 = 1 := by
  have hU : IsUnit Gt.det := hG.isUnit.map Matrix.detMonoidHom
  have h := congrFun (congrFun (mul_nonsing_inv Gt hU) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, one_apply_eq] at h
  simp only [inv_succ_zero hG] at h
  rw [schurComplement, ← h]
  simp only [dotProduct, mixedRow, Finset.sum_mul, sub_mul, mul_neg, Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **`det G̃ = det G (g₀₀ − uᵀG⁻¹u)`** [BDKD07b, §5]. -/
theorem det_eq_det_mul_schurComplement {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) : Gt.det = (spatialBlock Gt).det * schurComplement Gt := by
  have h := schurComplement_mul_inv_zero_zero hG
  rw [inv_zero_zero_eq] at h
  have hd : Gt.det ≠ 0 := hG.det_pos.ne'
  field_simp at h
  linarith

theorem schurComplement_pos {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    0 < schurComplement Gt := by
  have h := det_eq_det_mul_schurComplement hG
  have h1 := hG.det_pos
  have h2 := (posDef_spatialBlock hG).det_pos
  rw [h] at h1
  exact pos_of_mul_pos_right h1 h2.le

/-! ## A metric from its blocks -/

/-- **The metric** `G̃ = (g₀₀, uᵀ; u, G)` from its blocks. -/
def blockMetric (g₀₀ : ℝ) (u : Fin m → ℝ) (G : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => Fin.cases (Fin.cases g₀₀ u j) (fun k => Fin.cases (u k) (G k) j) i

@[simp]
theorem spatialBlock_blockMetric (g₀₀ : ℝ) (u : Fin m → ℝ) (G : Matrix (Fin m) (Fin m) ℝ) :
    spatialBlock (blockMetric g₀₀ u G) = G := by
  ext i j
  simp [spatialBlock, blockMetric]

@[simp]
theorem mixedRow_blockMetric (g₀₀ : ℝ) (u : Fin m → ℝ) (G : Matrix (Fin m) (Fin m) ℝ) :
    mixedRow (blockMetric g₀₀ u G) = u := by
  ext k
  simp [mixedRow, blockMetric]

@[simp]
theorem blockMetric_zero_zero (g₀₀ : ℝ) (u : Fin m → ℝ) (G : Matrix (Fin m) (Fin m) ℝ) :
    blockMetric g₀₀ u G 0 0 = g₀₀ := by
  simp [blockMetric]

theorem isHermitian_blockMetric {g₀₀ : ℝ} {u : Fin m → ℝ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) : (blockMetric g₀₀ u G).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;>
    simp [blockMetric, hG.isSymm.apply]

/-- **`(g₀₀, uᵀ; u, G)` is positive definite** for `G` positive definite and
`g₀₀ − uᵀG⁻¹u > 0`. -/
theorem posDef_blockMetric {g₀₀ : ℝ} {u : Fin m → ℝ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (hc : 0 < g₀₀ - u ⬝ᵥ (G⁻¹ *ᵥ u)) : (blockMetric g₀₀ u G).PosDef := by
  have hS := isHermitian_blockMetric (g₀₀ := g₀₀) (u := u) hG.isHermitian
  have hG' : (spatialBlock (blockMetric g₀₀ u G)).PosDef := by simpa using hG
  refine PosDef.of_dotProduct_mulVec_pos hS fun x hx => ?_
  have hx' : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
  have h := metricSq_cons hS hG' (x 0) (Fin.tail x)
  rw [← hx'] at h
  have hsc : schurComplement (blockMetric g₀₀ u G) = g₀₀ - u ⬝ᵥ (G⁻¹ *ᵥ u) := by
    simp [schurComplement, metricShift]
  rw [hsc] at h
  change 0 < metricSq _ x
  rw [h]
  rcases eq_or_ne (x 0) 0 with h0 | h0
  · have hy : Fin.tail x ≠ 0 := by
      intro hy
      apply hx
      rw [hx', h0, hy]
      ext i
      refine Fin.cases ?_ (fun k => ?_) i <;> simp
    rw [h0, zero_smul, add_zero]
    have := metricSq_pos hG hy
    simp only [spatialBlock_blockMetric] at this ⊢
    nlinarith
  · have := metricSq_nonneg hG (Fin.tail x + x 0 • metricShift (blockMetric g₀₀ u G))
    simp only [spatialBlock_blockMetric] at this ⊢
    have : 0 < x 0 ^ 2 := by positivity
    nlinarith

@[simp]
theorem schurComplement_blockMetric (g₀₀ : ℝ) (u : Fin m → ℝ) (G : Matrix (Fin m) (Fin m) ℝ) :
    schurComplement (blockMetric g₀₀ u G) = g₀₀ - u ⬝ᵥ (G⁻¹ *ᵥ u) := by
  simp [schurComplement, metricShift]

/-- **The metric from `G` and `g₀₀ − uᵀG⁻¹u = d/det G`** [BDKD07b, §5]: positive definite, with
`det G̃ = d`, for `d > 0`. -/
theorem posDef_blockMetric_det {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {g₀₀ d : ℝ}
    {u : Fin m → ℝ} (hd : 0 < d) (h : g₀₀ - u ⬝ᵥ (G⁻¹ *ᵥ u) = d / G.det) :
    (blockMetric g₀₀ u G).PosDef ∧ (blockMetric g₀₀ u G).det = d := by
  have hdet := hG.det_pos
  have hP := posDef_blockMetric hG (by rw [h]; positivity)
  refine ⟨hP, ?_⟩
  rw [det_eq_det_mul_schurComplement hP, spatialBlock_blockMetric, schurComplement_blockMetric,
    h]
  field_simp

/-- **Two metrics with the same `G` and `det G̃`** [BDKD07b, §5]: `(d/det G, 0)` and
`(d/det G + (G⁻¹)₁₁, e₁)` both solve `g₀₀ − uᵀG⁻¹u = d/det G`. -/
theorem schurComplement_two_solutions (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (d : ℝ) :
    schurComplement (blockMetric (d / G.det) 0 G) = d / G.det ∧
      schurComplement (blockMetric (d / G.det + G⁻¹ 0 0) (Pi.single 0 1) G) = d / G.det ∧
      blockMetric (d / G.det) 0 G ≠ blockMetric (d / G.det + G⁻¹ 0 0) (Pi.single 0 1) G := by
  refine ⟨by simp, by simp [mulVec, dotProduct, Pi.single_apply], fun h => ?_⟩
  have := congrFun (congrFun h 0) (Fin.succ 0)
  simp only [blockMetric, of_apply, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
    Pi.single_eq_same] at this
  exact zero_ne_one this

/-! ## The spatial block of `G̃⁻¹` and the factorization of `G̃` -/

/-- **`G X = 𝟏 − u (g^{0,l})ₗ`**, `X = (gᵏˡ)_{k,l ≥ 1}` the spatial block of `G̃⁻¹`: the entries
`k, l ≥ 1` of `G̃G̃⁻¹ = 𝟏`. -/
private theorem spatialBlock_mul_inv_submatrix {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (k l : Fin m) :
    (spatialBlock Gt * (Gt⁻¹).submatrix Fin.succ Fin.succ) k l =
      (if k = l then 1 else 0) - mixedRow Gt k * Gt⁻¹ 0 l.succ := by
  have hU : IsUnit Gt.det := hG.isUnit.map Matrix.detMonoidHom
  have h := congrFun (congrFun (mul_nonsing_inv Gt hU) k.succ) l.succ
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Fin.succ_inj] at h
  have hcol : Gt k.succ 0 = mixedRow Gt k := hG.isHermitian.isSymm.apply 0 k.succ
  rw [hcol] at h
  simp only [Matrix.mul_apply, spatialBlock, submatrix_apply]
  linarith

/-- **The spatial block of `G̃⁻¹` is `G⁻¹` exactly when `u = 0`**. -/
theorem inv_submatrix_succ_eq_iff_mixedRow {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    (Gt⁻¹).submatrix Fin.succ Fin.succ = (spatialBlock Gt)⁻¹ ↔ mixedRow Gt = 0 := by
  have hGs := posDef_spatialBlock hG
  have hUs : IsUnit (spatialBlock Gt).det := hGs.isUnit.map Matrix.detMonoidHom
  have h00 : 0 < Gt⁻¹ 0 0 := hG.inv.diag_pos
  constructor
  · intro h
    have hkl : ∀ k l : Fin m, mixedRow Gt k * metricShift Gt l = 0 := fun k l => by
      have h1 := spatialBlock_mul_inv_submatrix hG k l
      rw [h, mul_nonsing_inv _ hUs, Matrix.one_apply, inv_zero_succ hG] at h1
      have h2 : Gt⁻¹ 0 0 * (mixedRow Gt k * metricShift Gt l) = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left h00.ne'
    by_contra hu
    have hpos := metricSq_pos hGs.inv hu
    have hz : metricSq (spatialBlock Gt)⁻¹ (mixedRow Gt) = 0 := by
      rw [metricSq, ← metricShift]
      exact Finset.sum_eq_zero fun k _ => hkl k k
    exact hpos.ne' hz
  · intro hu
    refine (inv_eq_right_inv ?_).symm
    ext k l
    rw [spatialBlock_mul_inv_submatrix hG, hu, Pi.zero_apply, zero_mul, sub_zero, Matrix.one_apply]

/-- **The spatial block of `G̃⁻¹` is `G⁻¹`** [BDKD07b, conference version, Lemma 2.1] exactly when
`g₀₀g⁰⁰ = 1` and `g₀₁ = ⋯ = g₀ₘ = 0`. -/
theorem inv_submatrix_succ_eq_iff {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    (Gt⁻¹).submatrix Fin.succ Fin.succ = (spatialBlock Gt)⁻¹ ↔
      Gt 0 0 * Gt⁻¹ 0 0 = 1 ∧ mixedRow Gt = 0 := by
  rw [inv_submatrix_succ_eq_iff_mixedRow hG]
  refine ⟨fun hu => ⟨?_, hu⟩, fun h => h.2⟩
  have h := schurComplement_mul_inv_zero_zero hG
  rwa [schurComplement, metricShift, hu, mulVec_zero, dotProduct_zero, sub_zero] at h

/-- **`g_{k0} g^{0l} = 0`** for `k, l ≥ 1` when the spatial block of `G̃⁻¹` is `G⁻¹`
[BDKD07b, conference version, (2.7)]. -/
theorem mul_inv_zero_succ_eq_zero {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (h : (Gt⁻¹).submatrix Fin.succ Fin.succ = (spatialBlock Gt)⁻¹) (k l : Fin m) :
    Gt k.succ 0 * Gt⁻¹ 0 l.succ = 0 := by
  have hUs : IsUnit (spatialBlock Gt).det :=
    (posDef_spatialBlock hG).isUnit.map Matrix.detMonoidHom
  have h1 := spatialBlock_mul_inv_submatrix hG k l
  rw [h, mul_nonsing_inv _ hUs, Matrix.one_apply] at h1
  rw [hG.isHermitian.isSymm.apply 0 k.succ]
  change mixedRow Gt k * _ = 0
  linarith

/-- **The factorization** [BDKD07b, conference version, proof of Lemma 3.1]:
`(g₀₀, uᵀ; u, BᵀB) = (1, 0; 0, Bᵀ)(g₀₀, vᵀ; v, 𝟏)(1, 0; 0, B)` with `v = (Bᵀ)⁻¹u`. -/
theorem blockMetric_transpose_mul_self {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.det ≠ 0)
    (g₀₀ : ℝ) (u : Fin m → ℝ) :
    blockMetric g₀₀ u (Bᵀ * B) =
      blockMetric 1 0 Bᵀ * blockMetric g₀₀ (Bᵀ⁻¹ *ᵥ u) 1 * blockMetric 1 0 B := by
  have hBT : IsUnit Bᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.2 hB
  have hv : Bᵀ *ᵥ (Bᵀ⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, mul_nonsing_inv _ hBT, one_mulVec]
  have hv' : ∀ l, ∑ j, (Bᵀ⁻¹ *ᵥ u) j * B j l = u l := fun l => by
    rw [← congrFun hv l]
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hv'' : ∀ k, ∑ j, B j k * (Bᵀ⁻¹ *ᵥ u) j = u k := fun k => by
    rw [← congrFun hv k]
    simp [mulVec, dotProduct, transpose_apply]
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;>
    simp [blockMetric, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hv', hv'']

/-- `vᵀv = uᵀG⁻¹u` for `G = BᵀB`, `v = (Bᵀ)⁻¹u` [BDKD07b, conference version, proof of
Lemma 3.1]. -/
theorem dotProduct_inv_transpose_mulVec (B : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) : (Bᵀ⁻¹ *ᵥ u) ⬝ᵥ (Bᵀ⁻¹ *ᵥ u) = u ⬝ᵥ ((Bᵀ * B)⁻¹ *ᵥ u) := by
  have h : vecMul u B⁻¹ = Bᵀ⁻¹ *ᵥ u := by rw [← transpose_nonsing_inv, mulVec_transpose]
  rw [Matrix.mul_inv_rev, ← mulVec_mulVec, dotProduct_mulVec u B⁻¹, h]

/-- `det (1, 0; 0, B) = det B`. -/
theorem det_blockMetric_one_zero (B : Matrix (Fin m) (Fin m) ℝ) :
    (blockMetric 1 0 B).det = B.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp [blockMetric]
  congr 1

/-- **`|(1, y)|²_g = c(|z|² + 1)`** for `y = √c B⁻¹z − w`, `G = BᵀB`, `c = det G̃/det G`
[BDKD07b, conference version, proof of Lemma 3.2]. -/
theorem metricSq_cons_one_scaled {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (z : Fin m → ℝ) :
    metricSq Gt (Fin.cons 1 (√(Gt.det / (spatialBlock Gt).det) •
        ((metricFactor (spatialBlock Gt))⁻¹ *ᵥ z) - metricShift Gt)) =
      Gt.det / (spatialBlock Gt).det * (z ⬝ᵥ z + 1) := by
  have hGs := posDef_spatialBlock hG
  have hB := det_metricFactor_ne_zero hGs
  have hU : IsUnit (metricFactor (spatialBlock Gt)).det := isUnit_iff_ne_zero.2 hB
  have hc : Gt.det / (spatialBlock Gt).det = schurComplement Gt := by
    rw [det_eq_det_mul_schurComplement hG]
    field_simp [hGs.det_pos.ne']
  have hcp : 0 ≤ schurComplement Gt := (schurComplement_pos hG).le
  rw [metricSq_cons hG.isHermitian hGs, one_smul, sub_add_cancel, metricSq_eq_dotProduct hGs,
    mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc, Real.mul_self_sqrt hcp]
  ring

end ClassicalAnalysis
