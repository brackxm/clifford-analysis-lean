/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.MetricTensor
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Group.Order

/-!
# The metric Poisson kernels of the half space and their limits

[BDKD07b, §3]: for a symmetric positive definite `G̃` on `ℝ^{m+1} = ℝ × ℝᵐ` and `|x|²_g = xᵀG̃x`
(`metricSq`), the scalar kernels

`p(x⁰, y) = x⁰ |(x⁰, y)|_g^{−(m+1)}`,  `qₖ(x⁰, y) = yₖ |(x⁰, y)|_g^{−(m+1)}`

(`metricPoissonScalar`, `metricConjPoissonScalar`) are, up to `2/a_{m+1}`, the components of the
metric Poisson kernel `P_g` and of the conjugate Poisson kernel `Q_g`. With `G`, `u`, `w = G⁻¹u` and
`c = g₀₀ − uᵀG⁻¹u` of `ClassicalAnalysis/Algebra/MetricTensor.lean` and `J = ∫ (1 + |z|²)^{−(m+1)/2} dz`
(`poissonMass`, `= a_{m+1}/2`):

* `integral_metricSq_cons_one_rpow` — **the mass** `∫ |(1, y)|_g^{−(m+1)} dy = J/√det G̃`, by
  completing the square, the factor `G = BᵀB` and a dilation;
* `tendsto_integral_metricPoissonScalar_mul` — **`p(x⁰, ·) → (J/√det G̃) δ`** as `x⁰ → 0+` (and
  `→ −(J/√det G̃) δ` as `x⁰ → 0−`), on continuous functions of compact support, by the homogeneity
  `p(t, ty) = t^{−m} p(1, y)` and dominated convergence;
* `tendsto_setIntegral_metricConjPoissonScalar_zero` — **the principal value**
  `lim_{ε→0+} ∫_{|y|_G>ε} yₖ |y|_G^{−(m+1)} φ(y) dy` exists and is `Lₖ(φ)`
  (`metricConjPoissonLimit`), over the ellipsoids of `G`;
* `tendsto_integral_metricConjPoissonScalar_mul` —
  **`qₖ(x⁰, ·) → Pv yₖ/|y|_G^{m+1} − (J/√det G̃) wₖ δ`**
  as `x⁰ → 0+` (and `+ (J/√det G̃) wₖ δ` as `x⁰ → 0−`), on `C¹` functions of compact support: the
  kernel is centred at `y = −x⁰w`, `qₖ(x⁰, v − x⁰w) = (vₖ − x⁰wₖ)(|v|²_G + c x⁰²)^{−(m+1)/2}`, and
  the term `−x⁰wₖ(…)` is a Poisson kernel carrying mass to the origin. For `u ≠ 0` (the direction
  `e₀` not `G̃`-orthogonal to `ℝᵐ`) the limit is not the principal value alone.

`tendsto_integral_dilate_mul` is the approximate identity `(x⁰)^{−m}h(x̲/x⁰) → δ` for `∫ h = 1`,
(3.2) of [BDKD07b]'s conference version.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Matrix

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## The kernels and the mass -/

/-- **The metric Poisson kernel** without its constant: `p(t, y) = t |(t, y)|_g^{−(m+1)}`. -/
def metricPoissonScalar (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ) (y : Fin m → ℝ) : ℝ :=
  t * metricSq Gt (Fin.cons t y) ^ (-((m : ℝ) + 1) / 2)

/-- **The metric conjugate Poisson kernel** without its constant, in the coordinate `k`:
`qₖ(t, y) = yₖ |(t, y)|_g^{−(m+1)}`. -/
def metricConjPoissonScalar (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin m) (t : ℝ)
    (y : Fin m → ℝ) : ℝ :=
  y k * metricSq Gt (Fin.cons t y) ^ (-((m : ℝ) + 1) / 2)

variable (m) in
/-- **The mass of the Poisson kernel** `J = ∫ (1 + |z|²)^{−(m+1)/2} dz` (`= a_{m+1}/2`). -/
def poissonMass : ℝ := ∫ z : Fin m → ℝ, (1 + z ⬝ᵥ z) ^ (-((m : ℝ) + 1) / 2)

theorem dotProduct_self_nonneg' (z : Fin m → ℝ) : 0 ≤ z ⬝ᵥ z :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)

theorem sq_norm_le_dotProduct_self (z : Fin m → ℝ) : ‖z‖ ^ 2 ≤ z ⬝ᵥ z := by
  have h0 : 0 ≤ z ⬝ᵥ z := dotProduct_self_nonneg' z
  have h : ‖z‖ ≤ √(z ⬝ᵥ z) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => z j * z j) (fun j _ => mul_self_nonneg (z j))
      (Finset.mem_univ i)
  calc ‖z‖ ^ 2 ≤ √(z ⬝ᵥ z) ^ 2 := by gcongr
    _ = z ⬝ᵥ z := Real.sq_sqrt h0

theorem integrable_one_add_dotProduct_rpow :
    Integrable fun z : Fin m → ℝ => (1 + z ⬝ᵥ z) ^ (-((m : ℝ) + 1) / 2) := by
  have hi := integrable_rpow_neg_one_add_norm_sq (E := Fin m → ℝ) (μ := volume)
    (r := (m : ℝ) + 1) (by rw [Module.finrank_fin_fun]; linarith)
  refine hi.mono ?_ (Eventually.of_forall fun z => ?_)
  · have hc : Continuous fun z : Fin m → ℝ => 1 + z ⬝ᵥ z := by fun_prop
    exact (hc.rpow_const fun z => Or.inl (by linarith [dotProduct_self_nonneg' z]))
      |>.aestronglyMeasurable
  · have h0 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), neg_div]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [sq_norm_le_dotProduct_self z]) (by
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        linarith)

theorem poissonMass_pos : 0 < poissonMass m := by
  refine integral_pos_iff_support_of_nonneg (fun z => ?_) integrable_one_add_dotProduct_rpow
    |>.2 ?_
  · exact Real.rpow_nonneg (by linarith [dotProduct_self_nonneg' z]) _
  · have hsupp : Function.support (fun z : Fin m → ℝ => (1 + z ⬝ᵥ z) ^ (-((m : ℝ) + 1) / 2))
        = univ := by
      ext z
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (Real.rpow_pos_of_pos (by linarith [dotProduct_self_nonneg' z]) _).ne'
    rw [hsupp, Measure.measure_univ_pos]
    exact NeZero.ne volume

/-- `(t² a)^{−(m+1)/2} = |t|^{−(m+1)} a^{−(m+1)/2}`, for `a ≥ 0`. -/
theorem sq_mul_rpow_neg {t a : ℝ} (ht : t ≠ 0) (ha : 0 ≤ a) :
    (t ^ 2 * a) ^ (-((m : ℝ) + 1) / 2) = (|t| ^ (m + 1))⁻¹ * a ^ (-((m : ℝ) + 1) / 2) := by
  have ht' : 0 < |t| := abs_pos.2 ht
  rw [Real.mul_rpow (sq_nonneg t) ha, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul ht'.le]
  congr 1
  rw [show ((2 : ℕ) : ℝ) * (-((m : ℝ) + 1) / 2) = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg ht'.le, Real.rpow_natCast]

/-- **The mass of the centred kernel**: `∫ (|v|²_G + c)^{−(m+1)/2} dv = J/√(c det G)`. -/
theorem integral_metricSq_add_rpow {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {c : ℝ}
    (hc : 0 < c) :
    ∫ v, (metricSq G v + c) ^ (-((m : ℝ) + 1) / 2) = poissonMass m / √(G.det * c) := by
  have hB := det_metricFactor_ne_zero hG
  have h1' := integral_comp_mulVec hB (fun z : Fin m → ℝ => (z ⬝ᵥ z + c) ^ (-((m : ℝ) + 1) / 2))
  rw [show (∫ v, (metricSq G v + c) ^ (-((m : ℝ) + 1) / 2)) = ∫ v,
      ((metricFactor G *ᵥ v) ⬝ᵥ (metricFactor G *ᵥ v) + c) ^ (-((m : ℝ) + 1) / 2) by
    simp only [metricSq_eq_dotProduct hG], h1', abs_det_metricFactor hG, smul_eq_mul]
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  have h2 := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Fin m → ℝ))
    (fun z : Fin m → ℝ => (z ⬝ᵥ z + c) ^ (-((m : ℝ) + 1) / 2)) (√c)
  rw [Module.finrank_fin_fun] at h2
  have h3 : ∀ y : Fin m → ℝ, ((√c • y) ⬝ᵥ (√c • y) + c) ^ (-((m : ℝ) + 1) / 2) =
      (√c ^ (m + 1))⁻¹ * (1 + y ⬝ᵥ y) ^ (-((m : ℝ) + 1) / 2) := fun y => by
    have h0 : 0 ≤ y ⬝ᵥ y := dotProduct_self_nonneg' y
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      Real.sq_sqrt hc.le, show c * (y ⬝ᵥ y) + c = (√c) ^ 2 * (1 + y ⬝ᵥ y) by
        rw [Real.sq_sqrt hc.le]; ring, sq_mul_rpow_neg hsc.ne' (by positivity), abs_of_pos hsc]
  simp only [h3, integral_const_mul] at h2
  rw [← poissonMass] at h2
  have h4 : ∫ z : Fin m → ℝ, (z ⬝ᵥ z + c) ^ (-((m : ℝ) + 1) / 2) = √c ^ m * ((√c ^ (m + 1))⁻¹ *
      poissonMass m) := by
    rw [h2, abs_inv, abs_pow, abs_of_pos hsc, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [h4, Real.sqrt_mul (hG.det_pos).le, pow_succ]
  field_simp

theorem integrable_metricSq_add_rpow {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {c : ℝ}
    (hc : 0 < c) :
    Integrable fun v : Fin m → ℝ => (metricSq G v + c) ^ (-((m : ℝ) + 1) / 2) := by
  by_contra hni
  have h0 := integral_undef hni
  rw [integral_metricSq_add_rpow hG hc] at h0
  have hd : 0 < √(G.det * c) := Real.sqrt_pos.2 (mul_pos hG.det_pos hc)
  exact (div_pos poissonMass_pos hd).ne' h0

/-- **The mass of the metric Poisson kernel**: `∫ |(1, y)|_g^{−(m+1)} dy = J/√det G̃`. -/
theorem integral_metricSq_cons_one_rpow {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    ∫ y, metricSq Gt (Fin.cons 1 y) ^ (-((m : ℝ) + 1) / 2) = poissonMass m / √Gt.det := by
  have hGs := posDef_spatialBlock hG
  simp only [metricSq_cons hG.isHermitian hGs, one_smul, one_pow, mul_one]
  rw [integral_add_right_eq_self (fun v => (metricSq (spatialBlock Gt) v +
      schurComplement Gt) ^ (-((m : ℝ) + 1) / 2)) (metricShift Gt),
    integral_metricSq_add_rpow hGs (schurComplement_pos hG),
    ← det_eq_det_mul_schurComplement hG]

/-! ## Bounds -/

/-- `(|v|²_G + c)^{−(m+1)/2} ≤ λ^{−(m+1)/2}‖v‖^{−(m+1)}` for `v ≠ 0`, `c ≥ 0`, `λ‖v‖² ≤ |v|²_G`. -/
theorem metricSq_add_rpow_le {G : Matrix (Fin m) (Fin m) ℝ} {l : ℝ} (hl : 0 < l)
    (hlG : ∀ x, l * ‖x‖ ^ 2 ≤ metricSq G x) {c : ℝ} (hc : 0 ≤ c) {v : Fin m → ℝ} (hv : v ≠ 0) :
    (metricSq G v + c) ^ (-((m : ℝ) + 1) / 2) ≤
      l ^ (-((m : ℝ) + 1) / 2) * (‖v‖ ^ (m + 1))⁻¹ := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hneg : -((m : ℝ) + 1) / 2 ≤ 0 := by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  calc (metricSq G v + c) ^ (-((m : ℝ) + 1) / 2) ≤ (‖v‖ ^ 2 * l) ^ (-((m : ℝ) + 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hlG v]) hneg
    _ = _ := by
        rw [sq_mul_rpow_neg hv'.ne' hl.le, abs_of_pos hv', mul_comm]

/-! ## Dilations and dominated convergence -/

/-- **Dominated convergence under a dilation**: for `h` integrable and `φ` continuous and bounded,
`∫ h(v) φ(t(v − w)) dv → φ(0) ∫ h` as `t → 0`. -/
theorem tendsto_integral_mul_comp_smul_sub {h : (Fin m → ℝ) → ℝ} (hh : Integrable h)
    {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) (w : Fin m → ℝ)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ 𝓝 0) :
    Tendsto (fun t : ℝ => ∫ v, h v * φ (t • (v - w))) l (𝓝 ((∫ v, h v) * φ 0)) := by
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun v => |h v| * M) ?_ ?_
    (hh.abs.mul_const M) ?_
  · exact Eventually.of_forall fun t => hh.aestronglyMeasurable.mul
      (hφ.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  · refine Eventually.of_forall fun v => ((tendsto_const_nhds (x := h v)).mul ?_)
    have hc : Continuous fun t : ℝ => φ (t • (v - w)) := hφ.comp (by fun_prop)
    have := hc.tendsto 0
    simp only [zero_smul] at this
    exact this.mono_left hl

/-- A continuous function of compact support is bounded. -/
theorem exists_abs_le_of_hasCompactSupport {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : ∃ M, ∀ x, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport hc.norm
  exact ⟨M, fun x => hM ⟨x, rfl⟩⟩

/-- **The approximate identity** [BDKD07b, conference version, (3.2)]: for `h` integrable with
`∫ h = 1` and `φ` continuous with compact support, `∫ t^{−m} h(y/t) φ(y) dy → φ(0)` as `t → 0+`. -/
theorem tendsto_integral_dilate_mul {h : (Fin m → ℝ) → ℝ} (hh : Integrable h) (h1 : ∫ v, h v = 1)
    {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t : ℝ => ∫ y, (t ^ m)⁻¹ * h (t⁻¹ • y) * φ y) (𝓝[>] 0) (𝓝 (φ 0)) := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_hasCompactSupport hφ hc
  have hl := tendsto_integral_mul_comp_smul_sub hh hφ hM 0 (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h1, one_mul] at hl
  simp only [sub_zero] at hl
  refine hl.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
  have e := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Fin m → ℝ))
    (fun y => (t ^ m)⁻¹ * h (t⁻¹ • y) * φ y) t
  rw [Module.finrank_fin_fun] at e
  simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, abs_inv, abs_pow, abs_of_pos ht] at e
  have e2 : ∫ v, (t ^ m)⁻¹ * h v * φ (t • v) = (t ^ m)⁻¹ * ∫ v, h v * φ (t • v) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only; ring)
  rw [e2, smul_eq_mul] at e
  exact mul_left_cancel₀ (by positivity) e

/-- **The homogeneity of the metric Poisson kernel**:
`∫ p(t, y) φ(y) dy = ∫ |(1, v)|_g^{−(m+1)} φ(tv) dv` for `t > 0`. -/
theorem integral_metricPoissonScalar_mul_eq {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {t : ℝ} (ht : 0 < t) (φ : (Fin m → ℝ) → ℝ) :
    ∫ y, metricPoissonScalar Gt t y * φ y =
      ∫ v, metricSq Gt (Fin.cons 1 v) ^ (-((m : ℝ) + 1) / 2) * φ (t • v) := by
  have h := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Fin m → ℝ))
    (fun y => metricPoissonScalar Gt t y * φ y) t
  rw [Module.finrank_fin_fun] at h
  have hpt : ∀ v : Fin m → ℝ, metricPoissonScalar Gt t (t • v) * φ (t • v) =
      (t ^ m)⁻¹ * (metricSq Gt (Fin.cons 1 v) ^ (-((m : ℝ) + 1) / 2) * φ (t • v)) := fun v => by
    have hc : (Fin.cons t (t • v) : Fin (m + 1) → ℝ) = t • Fin.cons 1 v := by
      ext i
      refine Fin.cases ?_ (fun k => ?_) i <;> simp
    rw [metricPoissonScalar, hc, metricSq_smul, sq_mul_rpow_neg ht.ne'
      (metricSq_nonneg hG _), abs_of_pos ht, pow_succ]
    field_simp
  simp only [hpt, integral_const_mul] at h
  rw [abs_inv, abs_pow, abs_of_pos ht] at h
  have htm : (t ^ m) ≠ 0 := by positivity
  have := congrArg (fun x => t ^ m * x) h
  simp only [smul_eq_mul] at this
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ htm, one_mul, one_mul] at this
  exact this.symm

theorem integrable_metricSq_cons_one_rpow {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    Integrable fun y : Fin m → ℝ => metricSq Gt (Fin.cons 1 y) ^ (-((m : ℝ) + 1) / 2) := by
  have hGs := posDef_spatialBlock hG
  have hc := schurComplement_pos hG
  have hi := integrable_metricSq_add_rpow hGs hc
  have h := hi.comp_add_right (metricShift Gt)
  simpa only [metricSq_cons hG.isHermitian hGs, one_smul, one_pow, mul_one] using h

/-- **`p(t, ·) → (J/√det G̃) δ` as `t → 0+`** [BDKD07b, §3]: for `φ` continuous with compact
support, `∫ p(t, y) φ(y) dy → (J/√det G̃) φ(0)`. -/
theorem tendsto_integral_metricPoissonScalar_mul {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, metricPoissonScalar Gt t y * φ y) (𝓝[>] 0)
      (𝓝 (poissonMass m / √Gt.det * φ 0)) := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_hasCompactSupport hφ hc
  have h := tendsto_integral_mul_comp_smul_sub (integrable_metricSq_cons_one_rpow hG) hφ hM 0
    (nhdsWithin_le_nhds (s := Ioi 0))
  rw [integral_metricSq_cons_one_rpow hG] at h
  simp only [sub_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  exact (integral_metricPoissonScalar_mul_eq hG ht φ).symm

/-- The reflection `p(−t, y) = −p(t, −y)`. -/
theorem metricPoissonScalar_neg (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ)
    (y : Fin m → ℝ) : metricPoissonScalar Gt (-t) y = -metricPoissonScalar Gt t (-y) := by
  have hc : (Fin.cons (-t) y : Fin (m + 1) → ℝ) = -Fin.cons t (-y) := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  rw [metricPoissonScalar, metricPoissonScalar, hc, metricSq_neg]
  ring

/-- **`p(t, ·) → −(J/√det G̃) δ` as `t → 0−`**. -/
theorem tendsto_integral_metricPoissonScalar_mul_neg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, metricPoissonScalar Gt t y * φ y) (𝓝[<] 0)
      (𝓝 (-(poissonMass m / √Gt.det * φ 0))) := by
  have h := (tendsto_integral_metricPoissonScalar_mul hG (φ := fun y => φ (-y))
    (hφ.comp continuous_neg) (hc.comp_homeomorph (Homeomorph.neg _))).neg
  simp only [neg_zero] at h
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa only [neg_zero] using tendsto_neg_nhdsLT (a := (0 : ℝ))
  have h2 := h.comp hn
  refine h2.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  rw [← integral_neg, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [metricPoissonScalar_neg Gt t (-y), neg_neg]
  ring

/-! ## The conjugate Poisson kernel -/

/-- The ellipsoid `{|v|_G < 1}`. -/
def metricUnitBall (G : Matrix (Fin m) (Fin m) ℝ) : Set (Fin m → ℝ) := {v | metricSq G v < 1}

theorem measurableSet_metricUnitBall (G : Matrix (Fin m) (Fin m) ℝ) :
    MeasurableSet (metricUnitBall G) :=
  measurableSet_lt (continuous_metricSq G).measurable measurable_const

theorem neg_mem_metricUnitBall {G : Matrix (Fin m) (Fin m) ℝ} (v : Fin m → ℝ) :
    -v ∈ metricUnitBall G ↔ v ∈ metricUnitBall G := by
  simp [metricUnitBall, metricSq_neg]

/-- The integrand of the conjugate Poisson integral, centred and with the value at the centre
subtracted on the ellipsoid: `vₖ(|v|²_G + ct²)^{−(m+1)/2}(φ(v − tw) − 1_{|v|_G<1} φ(−tw))`. -/
def metricConjIntegrand (G : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (w : Fin m → ℝ) (k : Fin m)
    (φ : (Fin m → ℝ) → ℝ) (t : ℝ) (v : Fin m → ℝ) : ℝ :=
  v k * (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) *
    (φ (v - t • w) - (metricUnitBall G).indicator (fun _ => φ (-(t • w))) v)

/-- **The principal value** `Lₖ(φ) = ∫ vₖ|v|_G^{−(m+1)} (φ(v) − 1_{|v|_G<1} φ(0)) dv`. -/
def metricConjPoissonLimit (G : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) (φ : (Fin m → ℝ) → ℝ) :
    ℝ :=
  ∫ v, v k * metricSq G v ^ (-((m : ℝ) + 1) / 2) *
    (φ v - (metricUnitBall G).indicator (fun _ => φ 0) v)

theorem metricConjIntegrand_zero (G : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (w : Fin m → ℝ)
    (k : Fin m) (φ : (Fin m → ℝ) → ℝ) (v : Fin m → ℝ) :
    metricConjIntegrand G c w k φ 0 v = v k * metricSq G v ^ (-((m : ℝ) + 1) / 2) *
      (φ v - (metricUnitBall G).indicator (fun _ => φ 0) v) := by
  simp [metricConjIntegrand]

/-- An odd function integrates to `0`. -/
theorem integral_eq_zero_of_odd_pi {f : (Fin m → ℝ) → ℝ} (hf : ∀ v, f (-v) = -f v) :
    ∫ v, f v = 0 := by
  have h := integral_neg_eq_self f (volume : Measure (Fin m → ℝ))
  simp only [hf, integral_neg] at h
  linarith

/-- The ellipsoid lies in a sup-norm ball. -/
theorem norm_le_of_mem_metricUnitBall {G : Matrix (Fin m) (Fin m) ℝ} {l : ℝ} (hl : 0 < l)
    (hlG : ∀ x, l * ‖x‖ ^ 2 ≤ metricSq G x) {v : Fin m → ℝ} (hv : v ∈ metricUnitBall G) :
    ‖v‖ ≤ (√l)⁻¹ := by
  have h1 : l * ‖v‖ ^ 2 < 1 := (hlG v).trans_lt hv
  have hs : 0 < √l := Real.sqrt_pos.2 hl
  have h2 : ‖v‖ ^ 2 < ((√l)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hl.le, ← one_div]
    exact (lt_div_iff₀' hl).2 h1
  exact ((pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2).le

/-- **The dominating function**: for `φ` `K`-Lipschitz, bounded by `M`, vanishing off `‖x‖ ≤ R`,
and `|t| ≤ 1`, `|integrand| ≤ 1_{‖v‖ ≤ R'} (A ‖v‖^{1−m} + A')`. -/
theorem abs_metricConjIntegrand_le {G : Matrix (Fin m) (Fin m) ℝ} {l : ℝ} (hl : 0 < l)
    (hlG : ∀ x, l * ‖x‖ ^ 2 ≤ metricSq G x) {c : ℝ} (hc : 0 ≤ c) (w : Fin m → ℝ) (k : Fin m)
    {φ : (Fin m → ℝ) → ℝ} {K : NNReal} (hK : LipschitzWith K φ) {M R : ℝ} (hM : ∀ x, |φ x| ≤ M)
    (hR0 : 0 ≤ R) (hR : ∀ x, R < ‖x‖ → φ x = 0) {t : ℝ} (ht : |t| ≤ 1) (v : Fin m → ℝ) :
    |metricConjIntegrand G c w k φ t v| ≤
      (Metric.closedBall (0 : Fin m → ℝ) (max (R + ‖w‖) (√l)⁻¹)).indicator
        (fun v => l ^ (-((m : ℝ) + 1) / 2) * K * ‖v‖ ^ (1 - (m : ℝ)) + (R + ‖w‖) * M) v := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hD0 : 0 ≤ (Metric.closedBall (0 : Fin m → ℝ) (max (R + ‖w‖) (√l)⁻¹)).indicator
      (fun v => l ^ (-((m : ℝ) + 1) / 2) * K * ‖v‖ ^ (1 - (m : ℝ)) + (R + ‖w‖) * M) v :=
    indicator_nonneg (fun v _ => by positivity) v
  rcases eq_or_ne v 0 with rfl | hv
  · simpa [metricConjIntegrand] using hD0
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hvk : |v k| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v k
  have hneg : -((m : ℝ) + 1) / 2 ≤ 0 := by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hS : 0 ≤ metricSq G v := by nlinarith [hlG v, sq_nonneg ‖v‖]
  have hct : 0 ≤ c * t ^ 2 := by positivity
  have hpow0 : 0 ≤ (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) :=
    Real.rpow_nonneg (by linarith) _
  by_cases hE : v ∈ metricUnitBall G
  · have hvR : ‖v‖ ≤ max (R + ‖w‖) (√l)⁻¹ :=
      (norm_le_of_mem_metricUnitBall hl hlG hE).trans (le_max_right _ _)
    rw [indicator_of_mem (Metric.mem_closedBall.2 (by rwa [dist_zero_right])),
      metricConjIntegrand, indicator_of_mem hE]
    have hL : |φ (v - t • w) - φ (-(t • w))| ≤ K * ‖v‖ := by
      have := hK.dist_le_mul (v - t • w) (-(t • w))
      rwa [Real.dist_eq, dist_eq_norm, sub_neg_eq_add, sub_add_cancel] at this
    have hP := metricSq_add_rpow_le hl hlG hct hv
    rw [abs_mul, abs_mul, abs_of_nonneg hpow0]
    have hpw : ‖v‖ * (‖v‖ ^ (m + 1))⁻¹ * ‖v‖ = ‖v‖ ^ (1 - (m : ℝ)) := by
      rw [show ‖v‖ * (‖v‖ ^ (m + 1))⁻¹ * ‖v‖ = ‖v‖ ^ 2 * (‖v‖ ^ (m + 1))⁻¹ by ring,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hv'.le, ← Real.rpow_add hv']
      congr 1
      push_cast
      ring
    calc |v k| * (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) *
          |φ (v - t • w) - φ (-(t • w))|
        ≤ ‖v‖ * (l ^ (-((m : ℝ) + 1) / 2) * (‖v‖ ^ (m + 1))⁻¹) * (K * ‖v‖) := by
          gcongr
      _ = l ^ (-((m : ℝ) + 1) / 2) * K * (‖v‖ * (‖v‖ ^ (m + 1))⁻¹ * ‖v‖) := by ring
      _ = l ^ (-((m : ℝ) + 1) / 2) * K * ‖v‖ ^ (1 - (m : ℝ)) := by rw [hpw]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · rw [metricConjIntegrand, indicator_of_notMem hE, sub_zero]
    have hS1 : 1 ≤ metricSq G v := not_lt.1 hE
    have hP : (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hneg
    by_cases hvR : ‖v‖ ≤ R + ‖w‖
    · rw [indicator_of_mem (Metric.mem_closedBall.2 (by
        rw [dist_zero_right]; exact hvR.trans (le_max_left _ _)))]
      rw [abs_mul, abs_mul, abs_of_nonneg hpow0]
      calc |v k| * (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) * |φ (v - t • w)|
          ≤ (R + ‖w‖) * 1 * M := by
            gcongr
            · exact hvk.trans hvR
            · exact hM _
        _ = (R + ‖w‖) * M := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · have h0 : φ (v - t • w) = 0 := by
        refine hR _ ?_
        have h1 := norm_sub_norm_le v (t • w)
        have h2 : ‖t • w‖ ≤ ‖w‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) ht
        linarith [not_le.1 hvR]
      rw [h0, mul_zero, abs_zero]
      exact hD0

theorem integrable_metricConjBound (hm : 1 ≤ m) (A A' R' : ℝ) :
    Integrable ((Metric.closedBall (0 : Fin m → ℝ) R').indicator
      (fun v => A * ‖v‖ ^ (1 - (m : ℝ)) + A')) := by
  have hloc : LocallyIntegrable (fun v : Fin m → ℝ => ‖v‖ ^ (1 - (m : ℝ))) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := m - 1)
      (by rw [Module.finrank_fin_fun]; exact hm)
      (by rw [Module.finrank_fin_fun]; linarith) (Eventually.of_forall fun y => ?_)
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), one_mul, neg_sub]
  have hon : IntegrableOn (fun v : Fin m → ℝ => A * ‖v‖ ^ (1 - (m : ℝ)) + A')
      (Metric.closedBall 0 R') :=
    ((hloc.integrableOn_isCompact (isCompact_closedBall 0 R')).const_mul A).add
      (continuous_const.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 R'))
  exact (integrable_indicator_iff measurableSet_closedBall).2 hon

/-- Lipschitz, bounded and of bounded support: the data of a `C¹` function of compact support. -/
theorem exists_lipschitz_bound_radius {φ : (Fin m → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    ∃ (K : NNReal) (M R : ℝ), LipschitzWith K φ ∧ (∀ x, |φ x| ≤ M) ∧ 0 ≤ R ∧
      ∀ x, R < ‖x‖ → φ x = 0 := by
  obtain ⟨K, hK⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨M, hM⟩ := exists_abs_le_of_hasCompactSupport hφ.continuous hc
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨K, M, max R 0, hK, hM, le_max_right _ _, fun x hx => ?_⟩
  by_contra h
  have hx' := hR (subset_tsupport φ h)
  rw [Metric.mem_closedBall, dist_zero_right] at hx'
  linarith [le_max_left R 0]

theorem aestronglyMeasurable_metricConjIntegrand (G : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (w : Fin m → ℝ) (k : Fin m) {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ) (t : ℝ) :
    AEStronglyMeasurable (metricConjIntegrand G c w k φ t) := by
  refine (Measurable.mul (Measurable.mul (measurable_pi_apply k) ?_) ?_).aestronglyMeasurable
  · exact ((continuous_metricSq G).measurable.add_const _).pow_const _
  · exact (hφ.comp (by fun_prop)).measurable.sub
      (measurable_const.indicator (measurableSet_metricUnitBall G))

theorem continuous_metricConjIntegrand_left {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (w : Fin m → ℝ) (k : Fin m) {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ)
    (v : Fin m → ℝ) : Continuous fun t => metricConjIntegrand G c w k φ t v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [metricConjIntegrand, Pi.zero_apply, zero_mul]
    exact continuous_const
  have hS := metricSq_pos hG hv
  have h1 : Continuous fun t : ℝ => (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) :=
    (by fun_prop : Continuous fun t : ℝ => metricSq G v + c * t ^ 2).rpow_const fun t =>
      Or.inl (by nlinarith [sq_nonneg t, mul_nonneg hc (sq_nonneg t)])
  have h2 : Continuous fun t : ℝ =>
      (metricUnitBall G).indicator (fun _ => φ (-(t • w))) v := by
    by_cases hE : v ∈ metricUnitBall G
    · simp only [indicator_of_mem hE]
      exact hφ.comp (by fun_prop)
    · simp only [indicator_of_notMem hE]
      exact continuous_const
  exact (continuous_const.mul h1).mul ((hφ.comp (by fun_prop)).sub h2)

/-- The subtracted term integrates to `0`: `vₖ(|v|²_G + c)^{−(m+1)/2}` is odd. -/
theorem integral_coord_mul_indicator_eq_zero (G : Matrix (Fin m) (Fin m) ℝ) (c a : ℝ)
    (k : Fin m) (s : Set (Fin m → ℝ)) (hs : ∀ v, -v ∈ s ↔ v ∈ s) :
    ∫ v, v k * (metricSq G v + c) ^ (-((m : ℝ) + 1) / 2) * s.indicator (fun _ => a) v = 0 := by
  refine integral_eq_zero_of_odd_pi fun v => ?_
  by_cases hv : v ∈ s
  · have hv' : -v ∈ s := (hs v).2 hv
    simp [indicator_of_mem hv, indicator_of_mem hv', metricSq_neg]
  · have hv' : -v ∉ s := fun h => hv ((hs v).1 h)
    simp [indicator_of_notMem hv, indicator_of_notMem hv']

theorem integrable_metricConjIntegrand {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {c : ℝ}
    (hc : 0 ≤ c) (w : Fin m → ℝ) (k : Fin m) {φ : (Fin m → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) {t : ℝ} (ht : |t| ≤ 1) :
    Integrable (metricConjIntegrand G c w k φ t) := by
  have hm : 1 ≤ m := Fin.pos k
  obtain ⟨l, hl, hlG⟩ := exists_mul_le_metricSq hG
  obtain ⟨K, M, R, hK, hM, hR0, hR⟩ := exists_lipschitz_bound_radius hφ hcs
  exact (integrable_metricConjBound hm _ _ _).mono'
    (aestronglyMeasurable_metricConjIntegrand G c w k hφ.continuous t)
    (Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs]
      exact abs_metricConjIntegrand_le hl hlG hc w k hK hM hR0 hR ht v)

/-- **The integrand converges**: `∫ integrand(t) → ∫ integrand(0) = Lₖ(φ)` as `t → 0`. -/
theorem tendsto_integral_metricConjIntegrand {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (w : Fin m → ℝ) (k : Fin m) {φ : (Fin m → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) :
    Tendsto (fun t => ∫ v, metricConjIntegrand G c w k φ t v) (𝓝 0)
      (𝓝 (metricConjPoissonLimit G k φ)) := by
  have hm : 1 ≤ m := Fin.pos k
  obtain ⟨l, hl, hlG⟩ := exists_mul_le_metricSq hG
  obtain ⟨K, M, R, hK, hM, hR0, hR⟩ := exists_lipschitz_bound_radius hφ hcs
  have hL : metricConjPoissonLimit G k φ = ∫ v, metricConjIntegrand G c w k φ 0 v := by
    simp only [metricConjIntegrand_zero, metricConjPoissonLimit]
  rw [hL]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
    have := (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1))
    exact this.mono fun t ht => ht.le
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun t =>
      aestronglyMeasurable_metricConjIntegrand G c w k hφ.continuous t)
    (hev.mono fun t ht => Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs]
      exact abs_metricConjIntegrand_le hl hlG hc w k hK hM hR0 hR ht v)
    (integrable_metricConjBound hm _ _ _)
    (Eventually.of_forall fun v =>
      (continuous_metricConjIntegrand_left hG hc w k hφ.continuous v).tendsto 0)

/-- The principal-value integrand is integrable off each ellipsoid `|v|_G ≤ ε`. -/
theorem integrableOn_metricConj_of_pos (G : Matrix (Fin m) (Fin m) ℝ) (k : Fin m)
    {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ) (hcs : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun v => v k * metricSq G v ^ (-((m : ℝ) + 1) / 2) * φ v)
      {v | ε < √(metricSq G v)} := by
  have hmeas : MeasurableSet {v : Fin m → ℝ | ε < √(metricSq G v)} :=
    measurableSet_lt measurable_const (continuous_metricSq G).measurable.sqrt
  obtain ⟨M, hM⟩ := exists_abs_le_of_hasCompactSupport hφ hcs
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  have hS : ∀ v ∈ {v : Fin m → ℝ | ε < √(metricSq G v)}, ε ^ 2 < metricSq G v := fun v hv =>
    Real.lt_sqrt hε.le |>.1 hv
  have hcont : ContinuousOn (fun v => v k * metricSq G v ^ (-((m : ℝ) + 1) / 2) * φ v)
      {v | ε < √(metricSq G v)} := by
    refine ContinuousOn.mul (ContinuousOn.mul (continuous_apply k).continuousOn ?_)
      hφ.continuousOn
    refine ((continuous_metricSq G).continuousOn).rpow_const fun v hv => Or.inl ?_
    have := hS v hv
    nlinarith
  refine Integrable.mono' (g := (Metric.closedBall (0 : Fin m → ℝ) R).indicator
    fun _ => R * (ε ^ 2) ^ (-((m : ℝ) + 1) / 2) * M) ?_ (hcont.aestronglyMeasurable hmeas) ?_
  · exact ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall 0 R).measure_lt_top.ne)).integrableOn
  · refine (ae_restrict_iff' hmeas).2 (Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_eq_abs]
    have hS0 : 0 ≤ metricSq G v := by nlinarith [hS v hv]
    by_cases hvR : v ∈ Metric.closedBall (0 : Fin m → ℝ) R
    · rw [indicator_of_mem hvR, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hS0 _)]
      have hvn : ‖v‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hvR
      have hvk : |v k| ≤ R := (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v k :
        |v k| ≤ ‖v‖).trans hvn
      have hpow : metricSq G v ^ (-((m : ℝ) + 1) / 2) ≤ (ε ^ 2) ^ (-((m : ℝ) + 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hS v hv).le (by
          have : (0 : ℝ) ≤ m := m.cast_nonneg
          linarith)
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      calc |v k| * metricSq G v ^ (-((m : ℝ) + 1) / 2) * |φ v|
          ≤ R * (ε ^ 2) ^ (-((m : ℝ) + 1) / 2) * M :=
            mul_le_mul (mul_le_mul hvk hpow (Real.rpow_nonneg hS0 _) ((abs_nonneg _).trans hvk))
              (hM v) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hvk) (by positivity))
        _ = _ := rfl
    · have : φ v = 0 := by
        by_contra h
        exact hvR (hR (subset_tsupport φ h))
      simp only [this, mul_zero, abs_zero]
      exact indicator_nonneg (fun x hx => mul_nonneg (mul_nonneg
        (dist_nonneg.trans (Metric.mem_closedBall.1 hx)) (by positivity))
        ((abs_nonneg _).trans (hM 0))) _

/-- **The principal value exists** [BDKD07b, §3]: for `φ` `C¹` with compact support,
`∫_{|v|_G>ε} vₖ |v|_G^{−(m+1)} φ(v) dv → Lₖ(φ)` as `ε → 0+`. -/
theorem tendsto_setIntegral_metricConjPoissonScalar_zero {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (k : Fin m) {φ : (Fin m → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ v in {v | ε < √(metricSq G v)},
        v k * metricSq G v ^ (-((m : ℝ) + 1) / 2) * φ v) (𝓝[>] 0)
      (𝓝 (metricConjPoissonLimit G k φ)) := by
  obtain ⟨l, hl, hlG⟩ := exists_mul_le_metricSq hG
  obtain ⟨K, M, R, hK, hM, hR0, hR⟩ := exists_lipschitz_bound_radius hφ hcs
  set g := metricConjIntegrand G 0 0 k φ 0 with hg
  have hgi : Integrable g := integrable_metricConjIntegrand hG le_rfl 0 k hφ hcs (by simp)
  have hgL : metricConjPoissonLimit G k φ = ∫ v, g v := by
    simp only [hg, metricConjIntegrand_zero, metricConjPoissonLimit]
  have hmeas : ∀ ε : ℝ, MeasurableSet {v : Fin m → ℝ | ε < √(metricSq G v)} := fun ε =>
    measurableSet_lt measurable_const (continuous_metricSq G).measurable.sqrt
  have heq : ∀ ε : ℝ, 0 < ε → (∫ v in {v | ε < √(metricSq G v)},
      v k * metricSq G v ^ (-((m : ℝ) + 1) / 2) * φ v) =
      ∫ v, {v : Fin m → ℝ | ε < √(metricSq G v)}.indicator g v := by
    intro ε hε
    set A := {v : Fin m → ℝ | ε < √(metricSq G v)}
    set f := fun v : Fin m → ℝ => v k * metricSq G v ^ (-((m : ℝ) + 1) / 2) * φ v
    set h := fun v : Fin m → ℝ => v k * (metricSq G v + 0) ^ (-((m : ℝ) + 1) / 2) *
      (A ∩ metricUnitBall G).indicator (fun _ => φ 0) v
    have hpt : A.indicator g = fun v => A.indicator f v - h v := by
      funext v
      by_cases hA : v ∈ A
      · by_cases hE : v ∈ metricUnitBall G
        · simp [g, f, h, hA, hE, indicator_of_mem, metricConjIntegrand_zero, mul_sub]
        · simp [g, f, h, hA, hE, indicator_of_notMem, metricConjIntegrand_zero]
      · simp [g, f, h, hA, indicator_of_notMem]
    have hsym : ∀ v : Fin m → ℝ, -v ∈ A ∩ metricUnitBall G ↔ v ∈ A ∩ metricUnitBall G :=
      fun v => by simp [A, metricUnitBall, metricSq_neg]
    have h0 : ∫ v, h v = 0 := integral_coord_mul_indicator_eq_zero G 0 (φ 0) k _ hsym
    -- integrability: on `A`, `|v|_G > ε`, the kernel is bounded
    have hbdA : ∀ v ∈ A, |v k * metricSq G v ^ (-((m : ℝ) + 1) / 2)| ≤
        ‖v‖ * (ε ^ 2) ^ (-((m : ℝ) + 1) / 2) := fun v hv => by
      have hv' : ε < √(metricSq G v) := hv
      have hS : ε ^ 2 < metricSq G v := by
        have := Real.lt_sqrt hε.le |>.1 hv'
        exact this
      have hS0 : 0 ≤ metricSq G v := by nlinarith
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hS0 _)]
      refine mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v k)
        (Real.rpow_le_rpow_of_nonpos (by positivity) hS.le (by
          have : (0 : ℝ) ≤ m := m.cast_nonneg
          linarith)) (Real.rpow_nonneg hS0 _) (norm_nonneg _)
    have hfA : Integrable (A.indicator f) := (integrable_indicator_iff (hmeas ε)).2
      (integrableOn_metricConj_of_pos G k hφ.continuous hcs hε)
    have hh' : h = (A ∩ metricUnitBall G).indicator
        (fun v => v k * (metricSq G v + 0) ^ (-((m : ℝ) + 1) / 2) * φ 0) := by
      funext v
      by_cases hv : v ∈ A ∩ metricUnitBall G
      · simp only [h, indicator_of_mem hv]
      · simp only [h, indicator_of_notMem hv, mul_zero]
    have hhi : Integrable h := by
      rw [hh']
      refine (integrable_indicator_iff (MeasurableSet.inter (hmeas ε)
        (measurableSet_metricUnitBall G))).2 ?_
      · refine Integrable.mono' (g := fun _ => (√l)⁻¹ * (ε ^ 2) ^ (-((m : ℝ) + 1) / 2) *
          |φ 0|) ?_ ?_ ?_
        · exact integrableOn_const
            ((measure_mono (fun v hv => Metric.mem_closedBall.2 (by
              rw [dist_zero_right]; exact norm_le_of_mem_metricUnitBall hl hlG hv.2))).trans_lt
              (isCompact_closedBall (0 : Fin m → ℝ) (√l)⁻¹).measure_lt_top).ne
        · refine ContinuousOn.aestronglyMeasurable ?_ ((hmeas ε).inter
            (measurableSet_metricUnitBall G))
          refine ContinuousOn.mul (ContinuousOn.mul (continuous_apply k).continuousOn ?_)
            continuousOn_const
          refine ((continuous_metricSq G).continuousOn.add continuousOn_const).rpow_const
            fun v hv => Or.inl ?_
          have hv' : ε < √(metricSq G v) := hv.1
          have := Real.lt_sqrt hε.le |>.1 hv'
          simp only [Pi.add_apply, add_zero]
          nlinarith
        · refine (ae_restrict_iff' ((hmeas ε).inter (measurableSet_metricUnitBall G))).2
            (Eventually.of_forall fun v hv => ?_)
          rw [Real.norm_eq_abs, abs_mul, add_zero]
          have := hbdA v hv.1
          gcongr
          exact this.trans (by
            gcongr
            exact norm_le_of_mem_metricUnitBall hl hlG hv.2)
    rw [hpt, integral_sub hfA hhi, h0, sub_zero, integral_indicator (hmeas ε)]
  rw [hgL]
  refine (tendsto_integral_filter_of_dominated_convergence (fun v => ‖g v‖)
    (Eventually.of_forall fun ε => (hgi.aestronglyMeasurable.indicator (hmeas ε)))
    (Eventually.of_forall fun ε => Eventually.of_forall fun v => by
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_le_self' (fun _ _ => norm_nonneg _) v)
    hgi.norm (Eventually.of_forall fun v => ?_)).congr'
    (eventually_nhdsWithin_of_forall fun ε hε => (heq ε hε).symm)
  rcases eq_or_ne v 0 with rfl | hv
  · have : g 0 = 0 := by simp [g, metricConjIntegrand]
    have h2 : ∀ ε : ℝ, {v : Fin m → ℝ | ε < √(metricSq G v)}.indicator g 0 = 0 := fun ε => by
      by_cases h : (0 : Fin m → ℝ) ∈ {v : Fin m → ℝ | ε < √(metricSq G v)}
      · rw [indicator_of_mem h, this]
      · rw [indicator_of_notMem h]
    simp only [h2, this]
    exact tendsto_const_nhds
  · have hS : 0 < √(metricSq G v) := Real.sqrt_pos.2 (metricSq_pos hG hv)
    refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < √(metricSq G v) :=
      nhdsWithin_le_nhds (gt_mem_nhds hS)
    exact this.mono fun ε hε =>
      (indicator_of_mem (show v ∈ {v | ε < √(metricSq G v)} from hε) g).symm

/-- **The homogeneity of the centred Poisson kernel**: for `t > 0`,
`∫ t(|v|²_G + ct²)^{−(m+1)/2} φ(v − tw) dv = ∫ (|u|²_G + c)^{−(m+1)/2} φ(t(u − w)) du`. -/
theorem integral_centred_poisson_eq {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {c : ℝ}
    (hc : 0 ≤ c) (w : Fin m → ℝ) {t : ℝ} (ht : 0 < t) (φ : (Fin m → ℝ) → ℝ) :
    ∫ v, t * (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) * φ (v - t • w) =
      ∫ u, (metricSq G u + c) ^ (-((m : ℝ) + 1) / 2) * φ (t • (u - w)) := by
  have h := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Fin m → ℝ))
    (fun v => t * (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) * φ (v - t • w)) t
  rw [Module.finrank_fin_fun] at h
  have hpt : ∀ u : Fin m → ℝ, t * (metricSq G (t • u) + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) *
      φ (t • u - t • w) =
      (t ^ m)⁻¹ * ((metricSq G u + c) ^ (-((m : ℝ) + 1) / 2) * φ (t • (u - w))) := fun u => by
    rw [metricSq_smul, show t ^ 2 * metricSq G u + c * t ^ 2 = t ^ 2 * (metricSq G u + c) by ring,
      sq_mul_rpow_neg ht.ne' (by linarith [metricSq_nonneg hG u]), abs_of_pos ht, pow_succ,
      smul_sub]
    field_simp
  simp only [hpt, integral_const_mul] at h
  rw [abs_inv, abs_pow, abs_of_pos ht] at h
  have htm : (t ^ m) ≠ 0 := by positivity
  have := congrArg (fun x => t ^ m * x) h
  simp only [smul_eq_mul] at this
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ htm, one_mul, one_mul] at this
  exact this.symm

/-- **The conjugate Poisson kernel tends to the principal value plus a Dirac mass** [BDKD07b, §3],
`t → 0+`: for `φ` `C¹` with compact support,
`∫ qₖ(t, y) φ(y) dy → Lₖ(φ) − (J/√det G̃) wₖ φ(0)`, `w = G⁻¹u`. -/
theorem tendsto_integral_metricConjPoissonScalar_mul {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (k : Fin m) {φ : (Fin m → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, metricConjPoissonScalar Gt k t y * φ y) (𝓝[>] 0)
      (𝓝 (metricConjPoissonLimit (spatialBlock Gt) k φ -
        poissonMass m / √Gt.det * metricShift Gt k * φ 0)) := by
  set G := spatialBlock Gt with hGdef
  set c := schurComplement Gt with hcdef
  set w := metricShift Gt with hwdef
  have hGs : G.PosDef := posDef_spatialBlock hG
  have hc : 0 < c := schurComplement_pos hG
  obtain ⟨M, hM⟩ := exists_abs_le_of_hasCompactSupport hφ.continuous hcs
  have hφw : ∀ t : ℝ, HasCompactSupport fun v : Fin m → ℝ => φ (v - t • w) := fun t =>
    hcs.comp_homeomorph (Homeomorph.subRight (t • w))
  have hcontS : ∀ t : ℝ, 0 < t → Continuous fun v : Fin m → ℝ =>
      (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) := fun t ht =>
    (show Continuous fun v : Fin m → ℝ => metricSq G v + c * t ^ 2 from
      (continuous_metricSq G).add continuous_const).rpow_const fun v =>
      Or.inl (by nlinarith [metricSq_nonneg hGs v, mul_pos hc (pow_pos ht 2)])
  have hdecomp : ∀ t ∈ Ioo (0 : ℝ) 1, ∫ y, metricConjPoissonScalar Gt k t y * φ y =
      (∫ v, metricConjIntegrand G c w k φ t v) -
        w k * ∫ v, t * (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) * φ (v - t • w) := by
    rintro t ⟨ht0, ht1⟩
    set a : (Fin m → ℝ) → ℝ := fun v =>
      v k * (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) * φ (v - t • w)
    set b : (Fin m → ℝ) → ℝ := fun v =>
      t * (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) * φ (v - t • w)
    have hφc : Continuous fun v : Fin m → ℝ => φ (v - t • w) := hφ.continuous.comp (by fun_prop)
    have ha : Integrable a :=
      (((continuous_apply k).mul (hcontS t ht0)).mul hφc).integrable_of_hasCompactSupport
        (hφw t).mul_left
    have hb : Integrable b :=
      ((continuous_const.mul (hcontS t ht0)).mul hφc).integrable_of_hasCompactSupport
        (hφw t).mul_left
    have hshift : ∫ y, metricConjPoissonScalar Gt k t y * φ y = ∫ v, (a v - w k * b v) := by
      rw [← integral_sub_right_eq_self (fun y => metricConjPoissonScalar Gt k t y * φ y) (t • w)]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [a, b, metricConjPoissonScalar]
      rw [metricSq_cons hG.isHermitian hGs, sub_add_cancel]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hcj := integrable_metricConjIntegrand hGs hc.le w k hφ hcs
      (show |t| ≤ 1 by rw [abs_of_pos ht0]; exact ht1.le)
    have hind : ∫ v, (a v - metricConjIntegrand G c w k φ t v) = 0 := by
      have h0 := integral_coord_mul_indicator_eq_zero G (c * t ^ 2) (φ (-(t • w))) k
        (metricUnitBall G) neg_mem_metricUnitBall
      rw [← h0]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [a, metricConjIntegrand]
      ring
    rw [hshift, integral_sub ha (hb.const_mul _), integral_const_mul]
    congr 1
    rw [integral_sub ha hcj] at hind
    linarith
  have hA := (tendsto_integral_metricConjIntegrand hGs hc.le w k hφ hcs).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hB := tendsto_integral_mul_comp_smul_sub (integrable_metricSq_add_rpow hGs hc)
    hφ.continuous hM w (nhdsWithin_le_nhds (s := Ioi 0))
  rw [integral_metricSq_add_rpow hGs hc, ← det_eq_det_mul_schurComplement hG] at hB
  have hB' : Tendsto (fun t => ∫ v, t * (metricSq G v + c * t ^ 2) ^ (-((m : ℝ) + 1) / 2) *
      φ (v - t • w)) (𝓝[>] 0) (𝓝 (poissonMass m / √Gt.det * φ 0)) :=
    hB.congr' (eventually_nhdsWithin_of_forall fun t ht =>
      (integral_centred_poisson_eq hGs hc.le w ht φ).symm)
  have hlim := hA.sub (hB'.const_mul (w k))
  have hval : metricConjPoissonLimit G k φ - w k * (poissonMass m / √Gt.det * φ 0) =
      metricConjPoissonLimit G k φ - poissonMass m / √Gt.det * w k * φ 0 := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact (hdecomp t ht).symm

/-- The reflection `qₖ(−t, y) = −qₖ(t, −y)`. -/
theorem metricConjPoissonScalar_neg (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin m)
    (t : ℝ) (y : Fin m → ℝ) :
    metricConjPoissonScalar Gt k (-t) y = -metricConjPoissonScalar Gt k t (-y) := by
  have hc : (Fin.cons (-t) y : Fin (m + 1) → ℝ) = -Fin.cons t (-y) := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  rw [metricConjPoissonScalar, metricConjPoissonScalar, hc, metricSq_neg]
  simp

/-- `Lₖ(φ ∘ (−·)) = −Lₖ(φ)`. -/
theorem metricConjPoissonLimit_comp_neg (G : Matrix (Fin m) (Fin m) ℝ) (k : Fin m)
    (φ : (Fin m → ℝ) → ℝ) :
    metricConjPoissonLimit G k (fun v => φ (-v)) = -metricConjPoissonLimit G k φ := by
  rw [metricConjPoissonLimit, metricConjPoissonLimit, ← integral_neg_eq_self, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [neg_neg, Pi.neg_apply, metricSq_neg, neg_zero]
  by_cases hv : v ∈ metricUnitBall G
  · have hv' : -v ∈ metricUnitBall G := (neg_mem_metricUnitBall v).2 hv
    rw [indicator_of_mem hv, indicator_of_mem hv']
    ring
  · have hv' : -v ∉ metricUnitBall G := fun h => hv ((neg_mem_metricUnitBall v).1 h)
    rw [indicator_of_notMem hv, indicator_of_notMem hv']
    ring

/-- **The conjugate Poisson kernel as `t → 0−`**:
`∫ qₖ(t, y) φ(y) dy → Lₖ(φ) + (J/√det G̃) wₖ φ(0)`. -/
theorem tendsto_integral_metricConjPoissonScalar_mul_neg
    {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) (k : Fin m)
    {φ : (Fin m → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, metricConjPoissonScalar Gt k t y * φ y) (𝓝[<] 0)
      (𝓝 (metricConjPoissonLimit (spatialBlock Gt) k φ +
        poissonMass m / √Gt.det * metricShift Gt k * φ 0)) := by
  have h := (tendsto_integral_metricConjPoissonScalar_mul hG k (φ := fun y => φ (-y))
    (hφ.comp contDiff_id.neg) (hcs.comp_homeomorph (Homeomorph.neg _))).neg
  rw [metricConjPoissonLimit_comp_neg, neg_zero] at h
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa only [neg_zero] using tendsto_neg_nhdsLT (a := (0 : ℝ))
  have h2 := h.comp hn
  have hval : -(-metricConjPoissonLimit (spatialBlock Gt) k φ -
      poissonMass m / √Gt.det * metricShift Gt k * φ 0) =
      metricConjPoissonLimit (spatialBlock Gt) k φ +
        poissonMass m / √Gt.det * metricShift Gt k * φ 0 := by ring
  rw [hval] at h2
  refine h2.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  rw [← integral_neg, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [metricConjPoissonScalar_neg Gt k t (-y), neg_neg]
  ring

end ClassicalAnalysis
