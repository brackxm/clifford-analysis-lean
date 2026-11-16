/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HilbertDiracBoundary

/-!
# Translation and dilation invariance of the Hilbert transform

[BDKD05b, P(1)–P(2)], p. 912; [BDKD05bb, P(1)–P(2)], p. 11. For Clifford-valued test functions
`f` the Hilbert transform `H[f](x) = (2/a_{m+1}) Pv ∫ ū/|u|^{m+1} f(x − u) dV(u)`
(`hilbertTransform`, the principal value by `tendsto_hilbertTransform`) satisfies:

* `hilbertTransform_comp_sub` — **P(1)**, `H[f(· − t)](x) = H[f](x − t)`;
* `hilbertKernel_smul` — the kernel `𝓗 = (2/a_{m+1}) x̄/|x|^{m+1}` is homogeneous of degree `−m`,
  `𝓗(ax) = a^{−m}𝓗(x)` for `a > 0`;
* `hilbertTransform_comp_smul` — **P(2)**, `H[f(a·)](x) = H[f](ax)` for `a > 0`, by the change of
  variables `v = au` in the truncated integrals (`setIntegral_hilbertKernel_comp_smul`);
* `hilbertTransform_comp_neg` — the kernel being odd, `H[f(−·)](x) = −H[f](−x)`;
* `exists_hilbertTransform_ne_zero` — at `m = 1`, a bump `φ ≥ 0` about `2` gives
  `H[φ](0) = (2/a₂) ∫ φ(−u)(−1/u) du ≠ 0`, an ordinary integral;
* `not_forall_hilbertTransform_comp_smul_printed` — the abstract's `P(2)` "for all `a ∈ ℝ`" fails
  at `a = −1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔈₁" => euclideanCliffordCoordinateEquiv 1

/-- `𝓗(x) = (2/a_{m+1}) (|x|²)^{−(m+1)/2} (−x)`. -/
theorem hilbertKernel_eq (x : EuclideanPoint n) :
    hilbertKernel n x = (2 / (sphereMeasure (n + 1)).real univ *
      ckSqNorm (((0 : ℝ), x) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2)) •
        -CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
  rw [hilbertKernel, ckCauchyKernel_eq_smul_conj, smul_smul]
  simp [ckParavectorConj]

/-- **The Hilbert kernel is homogeneous of degree `−m`**: `𝓗(ax) = a^{−m}𝓗(x)`, `a > 0`. -/
theorem hilbertKernel_smul {a : ℝ} (ha : 0 < a) (x : EuclideanPoint n) :
    hilbertKernel n (a • x) = (a ^ n)⁻¹ • hilbertKernel n x := by
  have h := ckCauchyKernel_smul (n := n) ha ((0 : ℝ), x)
  rw [Prod.smul_mk, smul_zero] at h
  rw [hilbertKernel, hilbertKernel, h, smul_comm, Real.rpow_neg ha.le, Real.rpow_natCast]

/-- **P(1): the Hilbert transform is translation invariant**, `H[f(· − t)](x) = H[f](x − t)`. -/
theorem hilbertTransform_comp_sub (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (t x : EuclideanPoint n) :
    hilbertTransform n (fun y => f (y - t)) x = hilbertTransform n f (x - t) := by
  simp only [hilbertTransform, cliffordCauchySingular, cauchySingularIntegrand, cliffordCoordinates,
    sub_right_comm]

/-- The truncated integrals under the dilation `v = au`, `a > 0`:
`∫_{|u|>ε} 𝓗(u) f(a(x − u)) dV(u) = ∫_{|v|>aε} 𝓗(v) f(ax − v) dV(v)`. -/
theorem setIntegral_hilbertKernel_comp_smul {a : ℝ} (ha : 0 < a)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) (ε : ℝ) :
    ∫ u in {u : EuclideanPoint n | ε < euclideanNorm u}, 𝔈 (hilbertKernel n u * f (a • (x - u))) =
      ∫ v in {v : EuclideanPoint n | a * ε < euclideanNorm v},
        𝔈 (hilbertKernel n v * f (a • x - v)) := by
  have hmeas : ∀ c : ℝ, MeasurableSet {v : EuclideanPoint n | c < euclideanNorm v} := fun c =>
    measurableSet_lt measurable_const measurable_euclideanNorm
  set h : EuclideanPoint n → EuclideanCliffordCoordinates n :=
    {v | a * ε < euclideanNorm v}.indicator fun v => 𝔈 (hilbertKernel n v * f (a • x - v))
  have hcomp : (fun u => h (a • u)) = fun u => (a ^ n)⁻¹ •
      {u : EuclideanPoint n | ε < euclideanNorm u}.indicator
        (fun u => 𝔈 (hilbertKernel n u * f (a • (x - u)))) u := by
    funext u
    have hiff : a * ε < euclideanNorm (a • u) ↔ ε < euclideanNorm u := by
      rw [euclideanNorm_smul, abs_of_pos ha]; exact mul_lt_mul_iff_right₀ ha
    by_cases hu : ε < euclideanNorm u
    · simp only [h, indicator_of_mem (show a • u ∈ {v : EuclideanPoint n | a * ε < euclideanNorm v}
        from hiff.2 hu), indicator_of_mem (show u ∈ {u : EuclideanPoint n | ε < euclideanNorm u}
        from hu), hilbertKernel_smul ha, smul_mul_assoc, map_smul, smul_sub]
    · simp only [h, indicator_of_notMem (show a • u ∉ {v : EuclideanPoint n |
        a * ε < euclideanNorm v}
        from fun h' => hu (hiff.1 h')), indicator_of_notMem (show u ∉ {u : EuclideanPoint n |
          ε < euclideanNorm u} from hu), smul_zero]
  have hint := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure (EuclideanPoint n)))
    h a
  rw [hcomp, integral_smul, Module.finrank_fin_fun, abs_of_pos (by positivity)] at hint
  rw [← integral_indicator (hmeas _), ← integral_indicator (hmeas _)]
  have hne : (a ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ha.ne')
  exact smul_right_injective _ hne hint

/-- `ε ↦ aε` maps `𝓝[>] 0` to itself for `a > 0`. -/
theorem tendsto_const_mul_nhdsGT {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => a * ε) (𝓝[>] 0) (𝓝[>] 0)  := by
  simpa only [comap_mulLeft_nhdsGT_zero ha] using
    (tendsto_comap : Tendsto (fun ε : ℝ => a * ε) (comap (a * ·) (𝓝[>] 0)) (𝓝[>] 0))

/-- **P(2): the Hilbert transform is dilation invariant**, `H[f(a·)](x) = H[f](ax)` for `a > 0`,
`n ≥ 1`, `f` a Clifford-valued test function. -/
theorem hilbertTransform_comp_smul (hn : 1 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) {a : ℝ} (ha : 0 < a)
    (x : EuclideanPoint n) :
    hilbertTransform n (fun y => f (a • y)) x = hilbertTransform n f (a • x) := by
  have hf' : CliffordSmooth fun y => f (a • y) := hf.comp (contDiff_id.const_smul a)
  have hfc' : HasCompactSupport (cliffordCoordinates fun y => f (a • y)) :=
    hfc.comp_homeomorph (Homeomorph.smulOfNeZero a ha.ne')
  apply (𝔈).injective
  have h1 := tendsto_hilbertTransform hn hf' hfc' x
  have h2 := (tendsto_hilbertTransform hn hf hfc (a • x)).comp (tendsto_const_mul_nhdsGT ha)
  exact tendsto_nhds_unique h1 (h2.congr fun ε =>
    (setIntegral_hilbertKernel_comp_smul ha f x ε).symm)

/-- The kernel is odd: `𝓗(−x) = −𝓗(x)`. -/
theorem hilbertKernel_neg (x : EuclideanPoint n) : hilbertKernel n (-x) = -hilbertKernel n x := by
  rw [hilbertKernel_eq, hilbertKernel_eq, ckSqNorm_zero_neg, map_neg, neg_neg, smul_neg,
    neg_neg]

/-- **The reflection**: `H[f(−·)](x) = −H[f](−x)`, `n ≥ 1`, `f` a Clifford-valued test function. -/
theorem hilbertTransform_comp_neg (hn : 1 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f))
    (x : EuclideanPoint n) :
    hilbertTransform n (fun y => f (-y)) x = -hilbertTransform n f (-x) := by
  have hf' : CliffordSmooth fun y => f (-y) := hf.comp contDiff_neg
  have hfc' : HasCompactSupport (cliffordCoordinates fun y => f (-y)) :=
    hfc.comp_homeomorph (Homeomorph.neg _)
  apply (𝔈).injective
  have hmeas : ∀ c : ℝ, MeasurableSet {v : EuclideanPoint n | c < euclideanNorm v} := fun c =>
    measurableSet_lt measurable_const measurable_euclideanNorm
  have h1 := tendsto_hilbertTransform hn hf' hfc' x
  have h2 := (tendsto_hilbertTransform hn hf hfc (-x)).neg
  rw [map_neg]
  refine tendsto_nhds_unique h1 (h2.congr fun ε => ?_)
  rw [← integral_neg, ← integral_indicator (hmeas _), ← integral_indicator (hmeas _),
    ← integral_neg_eq_self]
  congr 1
  funext u
  have hnorm : euclideanNorm (-u) = euclideanNorm u := by
    simpa using euclideanNorm_smul (-1) u
  by_cases hu : ε < euclideanNorm u
  · rw [indicator_of_mem (show -u ∈ {v : EuclideanPoint n | ε < euclideanNorm v} by
      simpa [hnorm] using hu), indicator_of_mem (show u ∈ {v : EuclideanPoint n | ε <
        euclideanNorm v} from hu), hilbertKernel_neg, neg_mul, map_neg, neg_neg]
    congr 3
    abel
  · rw [indicator_of_notMem (show -u ∉ {v : EuclideanPoint n | ε < euclideanNorm v} by
      simpa [hnorm] using hu), indicator_of_notMem (show u ∉ {v : EuclideanPoint n | ε <
        euclideanNorm v} from hu)]

/-- **A test function whose Hilbert transform does not vanish**: at `m = 1`, for a bump `φ ≥ 0`
about `2` with support in `(1, 3)`, `H[φ](0) = (2/a₂) ∫ φ(−u)(−1/u) du · e₁ ≠ 0`. -/
theorem exists_hilbertTransform_ne_zero :
    ∃ f : EuclideanPoint 1 → EuclideanCliffordAlgebra 1, CliffordSmooth f ∧
      HasCompactSupport (cliffordCoordinates f) ∧ hilbertTransform 1 f 0 ≠ 0 := by
  obtain ⟨c, hcdef⟩ : ∃ c : EuclideanPoint 1, c = fun _ => 2 := ⟨_, rfl⟩
  obtain ⟨φ, hφout⟩ : ∃ φ : ContDiffBump c, φ.rOut = 1 :=
    ⟨⟨1 / 2, 1, by norm_num, by norm_num⟩, rfl⟩
  have hf : CliffordSmooth fun y => φ y • (1 : EuclideanCliffordAlgebra 1) :=
    cliffordSmooth_smul_one φ.contDiff
  have hfc : HasCompactSupport
      (cliffordCoordinates fun y => φ y • (1 : EuclideanCliffordAlgebra 1)) :=
    hasCompactSupport_smul_one φ.hasCompactSupport
  refine ⟨_, hf, hfc, ?_⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (sphereMeasure (1 + 1)).real univ := ⟨_, rfl⟩
  have hA : 0 < A := hAdef ▸ sphereMeasure_real_univ_pos (by norm_num)
  -- the support of `φ` lies in `1 < y₀ < 3`
  have hsupp : ∀ y, φ y ≠ 0 → 1 < y 0 ∧ y 0 < 3 := fun y hy => by
    have hy' : y ∈ ball c 1 := by
      have : y ∈ Function.support (φ : EuclideanPoint 1 → ℝ) := hy
      rwa [φ.support_eq, hφout] at this
    have hd : dist (y 0) (c 0) < 1 := lt_of_le_of_lt (dist_le_pi_dist y c 0) hy'
    rw [Real.dist_eq, hcdef] at hd
    constructor <;> linarith [abs_lt.1 hd]
  have hnorm : ∀ u : EuclideanPoint 1, euclideanNorm u = |u 0| := fun u => by
    simp [euclideanNorm, euclideanNormSq, Real.sqrt_sq_eq_abs]
  -- the principal value is the ordinary integral
  obtain ⟨e, hedef⟩ : ∃ e : EuclideanPoint 1, e = Pi.single 0 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 𝔈₁ (CliffordAlgebra.ι (euclideanQuadraticForm 1) e) := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : EuclideanPoint 1 → ℝ,
      s = fun u => φ (-u) * ((2 / A) * -(u 0)⁻¹) := ⟨_, rfl⟩
  have hint : ∀ u : EuclideanPoint 1, 𝔈₁ (hilbertKernel 1 u * (φ (-u) • 1)) = s u • w := fun u => by
    have hu : u = u 0 • e := by
      funext i; fin_cases i; simp [hedef]
    have hι : CliffordAlgebra.ι (euclideanQuadraticForm 1) u =
        u 0 • CliffordAlgebra.ι (euclideanQuadraticForm 1) e := by
      rw [← map_smul, ← hu]
    have hck : ckSqNorm (((0 : ℝ), u) : ℝ × EuclideanPoint 1) ^ (-(((1 : ℕ) : ℝ) + 1) / 2) =
        (u 0 ^ 2)⁻¹ := by
      rw [show (-(((1 : ℕ) : ℝ) + 1) / 2) = -1 by norm_num, Real.rpow_neg_one]
      simp [ckSqNorm, euclideanNormSq]
    rw [mul_smul_comm, mul_one, hilbertKernel_eq, hck, hι, ← hAdef]
    simp only [map_smul, map_neg, smul_neg, smul_smul, hw, hsdef]
    rw [← neg_smul]
    congr 1
    by_cases h0 : u 0 = 0
    · simp [h0]
    · field_simp
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ u in {u : EuclideanPoint 1 | ε < euclideanNorm u},
      𝔈₁ (hilbertKernel 1 u * (φ (0 - u) • 1))) = ∫ u, 𝔈₁ (hilbertKernel 1 u * (φ (-u) • 1)) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    simp only [zero_sub]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    have hg : φ (-u) = 0 := by
      by_contra hg
      have h1 := (hsupp (-u) hg).1
      simp only [Pi.neg_apply] at h1
      apply hu
      show ε < euclideanNorm u
      rw [hnorm, abs_of_neg (by linarith)]
      linarith [hε.2]
    rw [hg, zero_smul, mul_zero, map_zero]
  have hval : 𝔈₁ (hilbertTransform 1 (fun y => φ y • (1 : EuclideanCliffordAlgebra 1)) 0) =
      ∫ u, 𝔈₁ (hilbertKernel 1 u * (φ (-u) • 1)) :=
    tendsto_nhds_unique (tendsto_hilbertTransform le_rfl hf hfc 0)
      (tendsto_const_nhds.congr' (hev.mono fun ε h => h.symm))
  simp_rw [hint] at hval
  rw [integral_smul_const] at hval
  -- `w ≠ 0`
  have hnt : Nontrivial (EuclideanCliffordAlgebra 1) :=
    nontrivial_of_ne _ 0 ((euclideanCliffordBasis 1).ne_zero ∅)
  have hw0 : w ≠ 0 := by
    intro h0
    rw [hw] at h0
    have hι0 : CliffordAlgebra.ι (euclideanQuadraticForm 1) e = 0 :=
      (map_eq_zero_iff _ (𝔈₁).injective).1 h0
    have := CliffordAlgebra.ι_sq_scalar (euclideanQuadraticForm 1) e
    rw [hι0, mul_zero, eq_comm, map_eq_zero_iff _ (algebraMap ℝ _).injective] at this
    simp [euclideanQuadraticForm, hedef] at this
  -- `∫ s > 0`
  have hcont : Continuous s := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu0 : u 0 = 0
    · have hO : IsOpen {v : EuclideanPoint 1 | |v 0| < 1} :=
        isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const
      have hev0 : ∀ᶠ v in 𝓝 u, (fun _ => (0 : ℝ)) v = s v := by
        filter_upwards [hO.mem_nhds (show |u 0| < 1 by simp [hu0])] with v hv
        have hg : φ (-v) = 0 := by
          by_contra hg
          have h1 := (hsupp (-v) hg).1
          simp only [Pi.neg_apply] at h1
          have hv' : |v 0| < 1 := hv
          linarith [neg_abs_le (v 0), hv']
        simp [hsdef, hg]
      exact continuousAt_const.congr hev0
    · rw [hsdef]
      exact ((φ.continuous.comp continuous_neg).continuousAt).mul
        (continuousAt_const.mul ((continuousAt_apply 0 u).inv₀ hu0).neg)
  have hcs : HasCompactSupport s := hsdef ▸
    (φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)).mul_right
  have hnn : 0 ≤ s := fun u => by
    rw [hsdef]
    by_cases hg : φ (-u) = 0
    · simp [hg]
    · have h1 := (hsupp (-u) hg).1
      simp only [Pi.neg_apply] at h1
      exact mul_nonneg φ.nonneg (mul_nonneg (by positivity)
        (neg_nonneg.2 (inv_nonpos.2 (by linarith))))
  have hc1 : φ c = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
  have hsc : s (-c) ≠ 0 := by
    have : (-c) 0 = -2 := by simp [hcdef]
    simp only [hsdef, neg_neg, hc1, one_mul, this]
    exact mul_ne_zero (div_ne_zero two_ne_zero hA.ne') (by norm_num)
  have hpos := hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hcs hnn hsc
  intro h0
  rw [h0, map_zero] at hval
  rcases smul_eq_zero.1 hval.symm with h | h
  · exact hpos.ne' h
  · exact hw0 h

/-- **The abstract's P(2) "for all `a ∈ ℝ`" fails** [BDKD05b, P(2)], p. 912: the kernel being odd,
`H[f(−·)](x) = −H[f](−x)` (`hilbertTransform_comp_neg`), so at `a = −1` the printed form would make
`H[f] = 0` for every test function, against `exists_hilbertTransform_ne_zero`; the journal
[BDKD05bb, P(2)], p. 11, restricts to `a > 0` (`hilbertTransform_comp_smul`). -/
theorem not_forall_hilbertTransform_comp_smul_printed :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n, CliffordSmooth f →
      HasCompactSupport (cliffordCoordinates f) → ∀ a : ℝ, a ≠ 0 → ∀ x : EuclideanPoint n,
        hilbertTransform n (fun y => f (a • y)) x = hilbertTransform n f (a • x) := by
  intro h
  obtain ⟨f, hf, hfc, hne⟩ := exists_hilbertTransform_ne_zero
  have h1 := h 1 le_rfl f hf hfc (-1) (by norm_num) 0
  simp only [neg_one_smul, neg_zero] at h1
  rw [hilbertTransform_comp_neg le_rfl hf hfc, neg_zero] at h1
  have h2 : (2 : ℝ) • hilbertTransform 1 f 0 = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
  exact hne ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

end CliffordAnalysis
