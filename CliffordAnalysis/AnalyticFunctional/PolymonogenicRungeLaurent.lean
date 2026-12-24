/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicRungeTaylor
public import CliffordAnalysis.FunctionTheory.CK.CKMonogenicDomains

/-!
# The Laurent development in an annulus

[DB80b, Remark 3, p. 205], in the CK model, `n = m ≥ 1`, the paper's `k` written `k + 1`: a
function `(k)`-monogenic near the closed annulus `r ≤ |x| ≤ R` is, in the open annulus,
`f(x) = ∑_p ∑_{s ≤ min(p, k−1)} ∑_{(l)} (x₀ˢ/s!) V_{l₁…l_{p−s}}(x) λ^{(s)}_{l₁…l_{p−s}}
− ∑_p ∑_{s ≤ min(p, k−1)} ∑_{(l)} (x₀ˢ/s!) X_{l₁…l_{p−s}}(x) μ^{(s)}_{l₁…l_{p−s}}`,
both series converging (`exists_hasSum_ckLaurent`).

## The argument

`f = ∑_{s ≤ k} (x₀ˢ/s!) f_s` with `f_s` monogenic (`exists_ckAlmansi`), so it suffices to expand a
monogenic `f`. Cauchy's formula on the annulus (`ckCoords_eq_ckBallFlux_sub_annulus`) writes
`f = F₂ − F₁`, the fluxes of `E(y − x) dσ_y f(y)` over the two spheres. On the outer sphere,
`x ↦ E(y − x)` is monogenic in `|x| < |y|`, and its Taylor series at `0`, in the form with `V`
(`coords_sum_ckFueterV_mul`), converges with Cauchy's estimate uniform in `y`
(`hasSum_and_norm_le_ckTaylor`: the coordinates are harmonic, bounded by `ω⁻¹2^{n/2}(R − R')^{−n}`
on a sphere `|x| = R'`); integrated term by term (dominated convergence) it gives the first series.
On the inner sphere, `u ↦ E(x − u) = −E(u − x)` is expanded in `u` the same way, the coefficients
`∂_c E(x − ·)(0) = −ω⁻¹X_c(x)`; the reversion, which fixes `E` and the `X_c`, puts them on the
left of `V_c(u)`, and term-by-term integration gives the second series.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-! ## The Cauchy kernel -/

private theorem sub_euclideanNorm_le_euclideanNorm_sub (a w : EuclideanPoint (n + 1)) :
    euclideanNorm a - euclideanNorm w ≤ euclideanNorm (a - w) := by
  rw [← norm_euclideanSpaceEquiv_symm, ← norm_euclideanSpaceEquiv_symm,
    ← norm_euclideanSpaceEquiv_symm, map_sub]
  exact norm_sub_norm_le _ _

/-- `x ↦ E(a − x)` is smooth and monogenic off `a`. -/
private theorem ckFundamentalSolution_sub_left_smooth (a : EuclideanPoint (n + 1)) :
    ContDiffOn ℝ ∞ (fun v => 𝔈 n (ckFundamentalSolution n (a - v))) {a}ᶜ ∧
      EqOn (ckPointDirac fun v => ckFundamentalSolution n (a - v)) 0 {a}ᶜ := by
  have hfun : (fun v => ckFundamentalSolution n (a - v)) =
      fun v => -ckPolyFundamentalSolution n 0 (v - a) := funext fun v => by
    rw [← neg_sub, ← ckPolyFundamentalSolution_zero, ckPolyFundamentalSolution_neg]
    simp
  have hs : ContDiffOn ℝ ∞ (fun v => 𝔈 n (ckPolyFundamentalSolution n 0 (v - a))) {a}ᶜ :=
    (contDiffOn_ckPolyFundamentalSolution 0).comp (contDiffOn_id.sub contDiffOn_const)
      fun v hv => sub_ne_zero.2 hv
  refine ⟨hs.neg.congr fun v _ => by simp only [congrFun hfun v, map_neg], fun v hv => ?_⟩
  rw [hfun]
  have h := (ckPolyFundamentalSolution_sub_mem_ckPolymonogenicSet (n := n) 0 a).2 hv
  simp only [zero_add, Function.iterate_one] at h
  simp only [ckPointDirac, ckPartial_neg, Pi.zero_apply, mul_neg, Finset.sum_neg_distrib,
    ← neg_add] at h ⊢
  rw [h, neg_zero]

/-- **The Cauchy kernel expanded in `V`, with a bound uniform in the pole**: for `|a| ≥ R > R' > |w|`,
`E(a − w) = ∑_q ∑_{c ↗} V_c(w) ∂_c E(a − ·)(0)`, the `q`-th group bounded by
`(|w|/R')^q dim H_q ω⁻¹2^{n/2}(R − R')^{−n}`, `n ≥ 1`. -/
private theorem ckKernel_hasSum_and_le (hn : 1 ≤ n) {R R' : ℝ} (hR' : 0 < R') (hR'R : R' < R)
    {a : EuclideanPoint (n + 1)} (ha : R ≤ euclideanNorm a) {w : EuclideanPoint (n + 1)}
    (hw : euclideanNorm w < R') :
    HasSum (fun q => 𝔈 n (∑ c ∈ Finset.univ.filter (fun c : Fin q → Fin n => Monotone c),
        ckFueterV c w * ckPartialWord (Fin.succ ∘ c) (fun v => ckFundamentalSolution n (a - v)) 0))
      (𝔈 n (ckFundamentalSolution n (a - w))) ∧
    ∀ q, ‖𝔈 n (∑ c ∈ Finset.univ.filter (fun c : Fin q → Fin n => Monotone c),
        ckFueterV c w * ckPartialWord (Fin.succ ∘ c) (fun v => ckFundamentalSolution n (a - v)) 0)‖ ≤
      (euclideanNorm w / R') ^ q * (Module.finrank ℝ (sphericalHarmonicLp (n + 1) q) *
        (((sphereMeasure (n + 1)).real univ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) / 2) * ((R - R') ^ n)⁻¹)) := by
  obtain ⟨hs, hD⟩ := ckFundamentalSolution_sub_left_smooth a
  have hB : ∀ v, euclideanNorm v ≤ R' → v ∈ ({a}ᶜ : Set (EuclideanPoint (n + 1))) :=
    fun v hv hva => by
      rw [mem_singleton_iff.1 hva] at hv
      linarith
  have hM : ∀ v, euclideanNorm v = R' → ‖𝔈 n (ckFundamentalSolution n (a - v))‖ ≤
      ((sphereMeasure (n + 1)).real univ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) / 2) * ((R - R') ^ n)⁻¹ := by
    intro v hv
    have hd : R - R' ≤ euclideanNorm (a - v) := by
      have := sub_euclideanNorm_le_euclideanNorm_sub a v; linarith
    have hne : a - v ≠ 0 := fun h => by
      rw [h, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
        simp [euclideanNorm, euclideanNormSq]] at hd
      linarith
    refine (norm_coords_le_norm_ofCl _).trans ?_
    rw [norm_ofCl_ckFundamentalSolution hne]
    have hσ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
    gcongr
  obtain ⟨hS, hle⟩ := hasSum_and_norm_le_ckTaylor hn isOpen_compl_singleton hs hD hR' hB hM hw
  have hc := fun q => coords_sum_ckFueterV_mul hn isOpen_compl_singleton (hB 0 (by
    rw [show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
      simp [euclideanNorm, euclideanNormSq]]; exact hR'.le)) hs hD q w
  exact ⟨hS.congr_fun fun q => hc q, fun q => by rw [hc q]; exact hle q⟩

/-! ## Term-by-term integration on a sphere -/

/-- The weight `ω̃ f(Rω)` of the flux is continuous on the unit sphere. -/
private theorem continuous_ckFluxWeight {R : ℝ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : Continuous fun u : unitSphere (n + 1) => 𝔈 n (f (0 + R • 𝔢 u))) :
    Continuous fun u : unitSphere (n + 1) => 𝔈 n (ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u)) := by
  have hpar : Continuous fun u : unitSphere (n + 1) => 𝔈 n (ckParavectorPoint (𝔢 u)) := by
    have hlin : IsLinearMap ℝ fun v : EuclideanPoint (n + 1) => 𝔈 n (ckParavectorPoint v) :=
      ⟨fun v w => by
        simp only [ckParavectorPoint, Pi.add_apply, map_add]
        rw [show Fin.tail (v + w) = Fin.tail v + Fin.tail w from rfl, map_add, map_add]
        abel,
       fun c v => by
        rw [← map_smul]
        congr 1
        show algebraMap ℝ _ ((c • v) 0) + CliffordAlgebra.ι _ (Fin.tail (c • v)) =
          c • (algebraMap ℝ _ (v 0) + CliffordAlgebra.ι _ (Fin.tail v))
        rw [show Fin.tail (c • v) = c • Fin.tail v from rfl, map_smul, smul_add, Pi.smul_apply,
          smul_eq_mul, map_mul]
        simp only [Algebra.smul_def]⟩
    exact (LinearMap.continuous_of_finiteDimensional (hlin.mk' _)).comp
      ((𝔢).continuous.comp continuous_subtype_val)
  have : (fun u : unitSphere (n + 1) => 𝔈 n (ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u))) =
      fun u : unitSphere (n + 1) =>
        cliffordMulCoord n (𝔈 n (ckParavectorPoint (𝔢 u))) (𝔈 n (f (0 + R • 𝔢 u))) :=
    funext fun u => (cliffordMulCoord_apply _ _).symm
  rw [this]
  exact ((cliffordMulCoord n).continuous.comp hpar).clm_apply hf

/-- The integrand of a flux is integrable on the unit sphere when the kernel is continuous. -/
private theorem integrable_ckFluxIntegrand {R : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : Continuous fun u : unitSphere (n + 1) => 𝔈 n (f (0 + R • 𝔢 u)))
    {G : unitSphere (n + 1) → EuclideanCliffordAlgebra n} (hG : Continuous fun u => 𝔈 n (G u)) :
    Continuous (fun u => R ^ n • 𝔈 n (G u * ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u))) ∧
      Integrable (fun u => R ^ n • 𝔈 n (G u * ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u)))
        (sphereMeasure (n + 1)) := by
  have heq : (fun u => R ^ n • 𝔈 n (G u * ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u))) =
      fun u => R ^ n • cliffordMulCoord n (𝔈 n (G u))
        (𝔈 n (ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u))) := funext fun u => by
    rw [cliffordMulCoord_apply, mul_assoc]
  have hc : Continuous (fun u => R ^ n • 𝔈 n (G u * ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u))) := by
    rw [heq]
    exact (continuous_const (y := R ^ n)).smul
      (((cliffordMulCoord n).continuous.comp hG).clm_apply (continuous_ckFluxWeight hf))
  exact ⟨hc, integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ)⟩

/-- **Integrating an expansion of the kernel term by term over a sphere**: if `G(y) = ∑_q T_q(y)` on
`|y| = R`, the terms continuous and bounded by a summable sequence, then the flux of `G dσ f` is the
sum of the fluxes of the `T_q dσ f`. -/
private theorem hasSum_ckBallFlux_of_hasSum {R : ℝ}
    {f G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : Continuous fun u : unitSphere (n + 1) => 𝔈 n (f (0 + R • 𝔢 u)))
    {T : ℕ → unitSphere (n + 1) → EuclideanCliffordAlgebra n}
    (hT : ∀ q, Continuous fun u => 𝔈 n (T q u)) {C : ℕ → ℝ} (hC : Summable C)
    (hb : ∀ q u, ‖𝔈 n (T q u)‖ ≤ C q)
    (hS : ∀ u : unitSphere (n + 1), HasSum (fun q => 𝔈 n (T q u)) (𝔈 n (G (0 + R • 𝔢 u)))) :
    HasSum (fun q => ∫ u, R ^ n • 𝔈 n (T q u * ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u))
      ∂sphereMeasure (n + 1)) (ckBallFlux 0 R G f) := by
  set b : unitSphere (n + 1) → EuclideanCliffordCoordinates n :=
    fun u => 𝔈 n (ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u))
  have hbc : Continuous b := continuous_ckFluxWeight hf
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hbc.continuousOn
  have hB0 : ∀ u, ‖b u‖ ≤ |B| := fun u => (hB u (mem_univ u)).trans (le_abs_self B)
  have heq : ∀ (y : EuclideanCliffordAlgebra n) (u : unitSphere (n + 1)),
      R ^ n • 𝔈 n (y * ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u)) =
        (R ^ n • (cliffordMulCoord n).flip (b u)) (𝔈 n y) := fun y u => by
    simp only [b, smul_apply, ContinuousLinearMap.flip_apply,
      cliffordMulCoord_apply, mul_assoc]
  rw [ckBallFlux]
  refine hasSum_integral_of_dominated_convergence
    (fun q _ => |R| ^ n * (‖cliffordMulCoord n‖ * |B|) * C q) (fun q => ?_) (fun q => ?_)
    (.of_forall fun _ => hC.mul_left _) (integrable_const _) (.of_forall fun u => ?_)
  · exact (integrable_ckFluxIntegrand hf (hT q)).2.aestronglyMeasurable
  · refine .of_forall fun u => ?_
    rw [heq]
    calc ‖(R ^ n • (cliffordMulCoord n).flip (b u)) (𝔈 n (T q u))‖
        = |R| ^ n * ‖cliffordMulCoord n (𝔈 n (T q u)) (b u)‖ := by
          rw [smul_apply, norm_smul, norm_pow, Real.norm_eq_abs, ContinuousLinearMap.flip_apply]
      _ ≤ |R| ^ n * (‖cliffordMulCoord n‖ * ‖𝔈 n (T q u)‖ * ‖b u‖) :=
          mul_le_mul_of_nonneg_left ((cliffordMulCoord n).le_opNorm₂ _ _) (by positivity)
      _ ≤ |R| ^ n * (‖cliffordMulCoord n‖ * C q * |B|) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hb q u)
            (norm_nonneg (cliffordMulCoord n))) (hB0 u) (norm_nonneg _) ?_) (by positivity)
          exact mul_nonneg (norm_nonneg (cliffordMulCoord n)) ((norm_nonneg _).trans (hb q u))
      _ = |R| ^ n * (‖cliffordMulCoord n‖ * |B|) * C q := by ring
  · have h := (hS u).mapL (R ^ n • (cliffordMulCoord n).flip (b u))
    rw [← heq] at h
    exact h.congr_fun fun q => heq _ u

/-! ## The two series -/

private theorem continuous_coords_ckPartialWord_ckFundamentalSolution {q : ℕ} (c : Fin q → Fin n)
    {R : ℝ} (hR : 0 < R) :
    Continuous fun u : unitSphere (n + 1) =>
      𝔈 n (ckPartialWord (Fin.succ ∘ c) (ckFundamentalSolution n) (0 + R • 𝔢 u)) := by
  have hs0 : ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckFundamentalSolution n y)) {0}ᶜ := by
    have h := contDiffOn_ckPolyFundamentalSolution (n := n) 0
    rw [ckPolyFundamentalSolution_zero] at h
    exact h
  have hs := contDiffOn_ckPartialWord isOpen_compl_singleton (Fin.succ ∘ c) hs0
  have hmaps : ∀ u : unitSphere (n + 1), 0 + R • 𝔢 u ∈ ({0}ᶜ : Set (EuclideanPoint (n + 1))) :=
    fun u h => by
      have h' : R • (u : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
        apply (𝔢).injective
        rw [map_smul, map_zero]
        simpa using h
      rcases smul_eq_zero.1 h' with h1 | h1
      · exact hR.ne' h1
      · have := norm_eq_of_mem_sphere u
        rw [h1, norm_zero] at this
        exact zero_ne_one this
  refine continuousOn_univ.1 (hs.continuousOn.comp (Continuous.continuousOn ?_) fun u _ => hmaps u)
  exact continuous_const.add (((𝔢).continuous.comp continuous_subtype_val).const_smul R)

/-- **The inner series**: for `|x| < R`, the flux of `E(y − x) dσ_y f(y)` over `|y| = R` is
`∑_q ∑_{c ↗} V_c(x) λ_c`, `n ≥ 1`. -/
private theorem hasSum_ckBallFlux_inner (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : Continuous fun u : unitSphere (n + 1) => 𝔈 n (f (0 + R • 𝔢 u)))
    {x : EuclideanPoint (n + 1)} (hx : euclideanNorm x < R) :
    HasSum (fun q => 𝔈 n (∑ c ∈ Finset.univ.filter (fun c : Fin q → Fin n => Monotone c),
        ckFueterV c x * (𝔈 n).symm (ckBallFlux 0 R
          (fun y => ckPartialWord (Fin.succ ∘ c) (fun v => ckFundamentalSolution n (y - v)) 0) f)))
      (ckBallFlux 0 R (fun y => ckFundamentalSolution n (y - x)) f) := by
  set R' := (euclideanNorm x + R) / 2
  have hR' : 0 < R' := by have := euclideanNorm_nonneg x; simp only [R']; linarith
  have hxR' : euclideanNorm x < R' := by simp only [R']; linarith
  have hR'R : R' < R := by simp only [R']; linarith
  have hnormu : ∀ u : unitSphere (n + 1), euclideanNorm (0 + R • 𝔢 u) = R := fun u => by
    rw [zero_add, ← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
      norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hR.le]
  set K := ((sphereMeasure (n + 1)).real univ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) / 2) * ((R - R') ^ n)⁻¹
  -- the expansion of the kernel at the points of the sphere
  set T : ℕ → unitSphere (n + 1) → EuclideanCliffordAlgebra n := fun q u =>
    ∑ c ∈ Finset.univ.filter (fun c : Fin q → Fin n => Monotone c),
      ckFueterV c x * ckPartialWord (Fin.succ ∘ c)
        (fun v => ckFundamentalSolution n ((0 + R • 𝔢 u) - v)) 0
  have hβ : ∀ {q : ℕ} (c : Fin q → Fin n) (y : EuclideanPoint (n + 1)),
      ckPartialWord (Fin.succ ∘ c) (fun v => ckFundamentalSolution n (y - v)) 0 =
        (-1 : ℝ) ^ q • ckPartialWord (Fin.succ ∘ c) (ckFundamentalSolution n) y := by
    intro q c y
    have h1 : (fun v => ckFundamentalSolution n (y - v)) =
        fun z => ckFundamentalSolution n (-z - -y) := funext fun v => by
      simp only [sub_neg_eq_add, neg_add_eq_sub]
    have h2 := ckPartialWord_comp_neg (Fin.succ ∘ c) (fun z' => ckFundamentalSolution n (z' - -y)) 0
    rw [h1, h2, neg_zero, ckPartialWord_comp_sub]
    simp only [zero_sub, neg_neg]
  have hTc : ∀ q, Continuous fun u => 𝔈 n (T q u) := fun q => by
    simp only [T, map_sum, hβ]
    refine continuous_finsetSum _ fun c _ => ?_
    simp only [← cliffordCoordMulLeft_apply, map_smul]
    exact (continuous_const (y := ((-1 : ℝ) ^ q))).smul ((cliffordCoordMulLeft (ckFueterV c x)).continuous.comp
      (continuous_coords_ckPartialWord_ckFundamentalSolution c hR))
  have hexp := fun u : unitSphere (n + 1) =>
    ckKernel_hasSum_and_le hn hR' hR'R (le_of_eq (hnormu u).symm) hxR'
  have hsum := hasSum_ckBallFlux_of_hasSum (G := fun y => ckFundamentalSolution n (y - x))
    (C := fun q => (euclideanNorm x / R') ^ q *
      ((Module.finrank ℝ (sphericalHarmonicLp (n + 1) q) : ℝ) * K)) hf hTc
    (((summable_pow_mul_finrank (N := n + 1) (by omega) (div_nonneg (euclideanNorm_nonneg x) hR'.le)
      ((div_lt_one hR').2 hxR')).mul_right K).congr fun q => by ring)
    (fun q u => (hexp u).2 q) (fun u => (hexp u).1)
  refine hsum.congr_fun fun q => ?_
  -- the `q`-th integral
  have hβc : ∀ c : Fin q → Fin n, Continuous fun u : unitSphere (n + 1) => 𝔈 n
      (ckPartialWord (Fin.succ ∘ c) (fun v => ckFundamentalSolution n ((0 + R • 𝔢 u) - v)) 0) :=
    fun c => by
      simp only [hβ, map_smul]
      exact (continuous_const (y := ((-1 : ℝ) ^ q))).smul
        (continuous_coords_ckPartialWord_ckFundamentalSolution c hR)
  have hpt : ∀ u : unitSphere (n + 1),
      R ^ n • 𝔈 n (T q u * ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u)) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin q → Fin n => Monotone c),
          cliffordCoordMulLeft (ckFueterV c x) (R ^ n • 𝔈 n (ckPartialWord (Fin.succ ∘ c)
            (fun v => ckFundamentalSolution n ((0 + R • 𝔢 u) - v)) 0 *
              ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u))) := fun u => by
    simp only [T, Finset.sum_mul, map_sum, Finset.smul_sum, map_smul, cliffordCoordMulLeft_apply,
      mul_assoc]
  rw [integral_congr_ae (.of_forall hpt), integral_finsetSum _ fun c _ =>
    (cliffordCoordMulLeft (ckFueterV c x)).integrable_comp (integrable_ckFluxIntegrand hf (hβc c)).2,
    map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← cliffordCoordMulLeft_apply, LinearEquiv.apply_symm_apply,
    (cliffordCoordMulLeft (ckFueterV c x)).integral_comp_comm (integrable_ckFluxIntegrand hf (hβc c)).2]
  rfl

/-- Real factors pass through the partial derivatives, for any `F`. -/
private theorem ckPartialWord_smul_fun {r : ℕ} (w : Fin r → Fin (n + 1)) (c : ℝ) :
    ∀ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ckPartialWord w (fun y => c • F y) = fun y => c • ckPartialWord w F y := by
  induction r with
  | zero => exact fun F => rfl
  | succ r ih =>
    intro F
    have hp : ckPartial (w 0) (fun y => c • F y) = fun y => c • ckPartial (w 0) F y := by
      funext y
      by_cases hc : c = 0
      · subst hc
        simp [ckPartial]
      · have := invertibleOfNonzero hc
        have he : (fun z => 𝔈 n (c • F z)) = c • fun z => 𝔈 n (F z) :=
          funext fun z => map_smul _ _ _
        rw [ckPartial, he, fderiv_const_smul_of_invertible, smul_apply, map_smul]
        rfl
    change ckPartialWord (Fin.tail w) (ckPartial (w 0) fun y => c • F y) = _
    rw [hp, ih (Fin.tail w)]
    rfl

/-- **`∂_c E(x − ·)(0) = −ω⁻¹ X_c(x)`**, and it is fixed by the reversion. -/
private theorem ckPartialWord_ckFundamentalSolution_sub_left {q : ℕ} (c : Fin q → Fin n)
    (x : EuclideanPoint (n + 1)) :
    ckPartialWord (Fin.succ ∘ c) (fun v => ckFundamentalSolution n (x - v)) 0 =
        -(((sphereMeasure (n + 1)).real univ)⁻¹ • ckRungeX c x) ∧
      rev (ckPartialWord (Fin.succ ∘ c) (fun v => ckFundamentalSolution n (x - v)) 0) =
        ckPartialWord (Fin.succ ∘ c) (fun v => ckFundamentalSolution n (x - v)) 0 := by
  constructor
  · have hfun : (fun v => ckFundamentalSolution n (x - v)) =
        fun v => -(((sphereMeasure (n + 1)).real univ)⁻¹ • ckCauchyKernelPoint n (v - x)) :=
      funext fun v => by
        rw [← neg_sub, ← ckPolyFundamentalSolution_zero, ckPolyFundamentalSolution_neg,
          ckPolyFundamentalSolution_zero, ckFundamentalSolution]
        simp
    rw [hfun, ckPartialWord_neg, ckPartialWord_smul_fun]
    rfl
  · have h := congrFun (ckPartialWord_reverse (Fin.succ ∘ c)
      (fun v => ckFundamentalSolution n (x - v))) 0
    rw [← h]
    congr 1
    funext v
    rw [← ckPolyFundamentalSolution_zero, reverse_ckPolyFundamentalSolution]

/-- **The outer series**: for `|x| > R`, the flux of `E(y − x) dσ_y f(y)` over `|y| = R` is
`∑_q ∑_{c ↗} X_c(x) μ_c`, `n ≥ 1`. -/
private theorem hasSum_ckBallFlux_outer (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : Continuous fun u : unitSphere (n + 1) => 𝔈 n (f (0 + R • 𝔢 u)))
    {x : EuclideanPoint (n + 1)} (hx : R < euclideanNorm x) :
    HasSum (fun q => 𝔈 n (∑ c ∈ Finset.univ.filter (fun c : Fin q → Fin n => Monotone c),
        ckRungeX c x * (((sphereMeasure (n + 1)).real univ)⁻¹ •
          (𝔈 n).symm (ckBallFlux 0 R (fun y => rev (ckFueterV c y)) f))))
      (ckBallFlux 0 R (fun y => ckFundamentalSolution n (y - x)) f) := by
  set R' := (R + euclideanNorm x) / 2
  have hR' : 0 < R' := by simp only [R']; linarith
  have hRR' : R < R' := by simp only [R']; linarith
  have hR'x : R' < euclideanNorm x := by simp only [R']; linarith
  have hnormu : ∀ u : unitSphere (n + 1), euclideanNorm (0 + R • 𝔢 u) = R := fun u => by
    rw [zero_add, ← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
      norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hR.le]
  set K := ((sphereMeasure (n + 1)).real univ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) / 2) *
    ((euclideanNorm x - R') ^ n)⁻¹
  set revL := cliffordCoordinateMap (n := n) (CliffordAlgebra.reverse (Q := euclideanQuadraticForm n))
  have hrevL : ∀ a, revL (𝔈 n a) = 𝔈 n (rev a) := fun a => cliffordCoordinateMap_apply _ a
  set γ : ∀ {q : ℕ}, (Fin q → Fin n) → EuclideanCliffordAlgebra n := fun c =>
    ckPartialWord (Fin.succ ∘ c) (fun v => ckFundamentalSolution n (x - v)) 0
  set T : ℕ → unitSphere (n + 1) → EuclideanCliffordAlgebra n := fun q u =>
    -∑ c ∈ Finset.univ.filter (fun c : Fin q → Fin n => Monotone c),
      γ c * rev (ckFueterV c (0 + R • 𝔢 u))
  have hexp := fun u : unitSphere (n + 1) =>
    ckKernel_hasSum_and_le hn (a := x) hR' hR'x le_rfl (by rw [hnormu u]; exact hRR')
  have hT : ∀ q u, 𝔈 n (T q u) = -revL (𝔈 n (∑ c ∈ Finset.univ.filter
      (fun c : Fin q → Fin n => Monotone c), ckFueterV c (0 + R • 𝔢 u) * γ c)) := fun q u => by
    rw [hrevL, map_sum]
    simp only [T, γ, map_neg, map_sum, CliffordAlgebra.reverse.map_mul,
      (ckPartialWord_ckFundamentalSolution_sub_left _ x).2]
  have hTc : ∀ q, Continuous fun u => 𝔈 n (T q u) := fun q => by
    simp only [T, map_neg, map_sum]
    refine (continuous_finsetSum _ fun c _ => ?_).neg
    simp only [← cliffordCoordMulLeft_apply, ← hrevL]
    refine (cliffordCoordMulLeft (γ c)).continuous.comp (revL.continuous.comp ?_)
    exact (contDiff_coords_ckFueterV c).continuous.comp (continuous_const.add
      (((𝔢).continuous.comp continuous_subtype_val).const_smul R))
  have hsum := hasSum_ckBallFlux_of_hasSum (G := fun y => ckFundamentalSolution n (y - x))
    (C := fun q => ‖revL‖ * ((R / R') ^ q *
      ((Module.finrank ℝ (sphericalHarmonicLp (n + 1) q) : ℝ) * K))) hf hTc
    ((((summable_pow_mul_finrank (N := n + 1) (by omega) (div_nonneg hR.le hR'.le)
      ((div_lt_one hR').2 hRR')).mul_right K).mul_left ‖revL‖).congr fun q => by ring)
    (fun q u => by
      rw [hT, norm_neg]
      refine (revL.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have := (hexp u).2 q
      rwa [hnormu u] at this)
    (fun u => by
      have h := ((hexp u).1.mapL revL).neg
      have hv : -revL (𝔈 n (ckFundamentalSolution n (x - (0 + R • 𝔢 u)))) =
          𝔈 n (ckFundamentalSolution n ((0 + R • 𝔢 u) - x)) := by
        rw [hrevL, ← ckPolyFundamentalSolution_zero, reverse_ckPolyFundamentalSolution, ← map_neg,
          ← neg_sub, ckPolyFundamentalSolution_neg]
        simp
      rw [hv] at h
      exact h.congr_fun fun q => hT q u)
  refine hsum.congr_fun fun q => ?_
  have hVc : ∀ c : Fin q → Fin n, Continuous fun u : unitSphere (n + 1) =>
      𝔈 n (rev (ckFueterV c (0 + R • 𝔢 u))) := fun c => by
    simp only [← hrevL]
    exact revL.continuous.comp ((contDiff_coords_ckFueterV c).continuous.comp (continuous_const.add
      (((𝔢).continuous.comp continuous_subtype_val).const_smul R)))
  have hpt : ∀ u : unitSphere (n + 1),
      R ^ n • 𝔈 n (T q u * ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u)) =
        -∑ c ∈ Finset.univ.filter (fun c : Fin q → Fin n => Monotone c),
          cliffordCoordMulLeft (γ c) (R ^ n • 𝔈 n (rev (ckFueterV c (0 + R • 𝔢 u)) *
            ckParavectorPoint (𝔢 u) * f (0 + R • 𝔢 u))) := fun u => by
    simp only [T, neg_mul, Finset.sum_mul, map_neg, map_sum, Finset.smul_sum, smul_neg, map_smul,
      cliffordCoordMulLeft_apply, mul_assoc]
  have hL : ∀ (a : EuclideanCliffordAlgebra n) (t : ℝ) (v : EuclideanCliffordCoordinates n),
      cliffordCoordMulLeft (-(t • a)) v = cliffordCoordMulLeft a (-(t • v)) := fun a t v => by
    obtain ⟨z, rfl⟩ := (𝔈 n).surjective v
    rw [cliffordCoordMulLeft_apply, ← map_smul, ← map_neg, cliffordCoordMulLeft_apply, mul_neg,
      neg_mul, smul_mul_assoc, mul_smul_comm]
  rw [integral_congr_ae (.of_forall hpt), integral_neg, integral_finsetSum _ fun c _ =>
    (cliffordCoordMulLeft (γ c)).integrable_comp (integrable_ckFluxIntegrand hf (hVc c)).2,
    map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [(cliffordCoordMulLeft (γ c)).integral_comp_comm (integrable_ckFluxIntegrand hf (hVc c)).2,
    show γ c = -(((sphereMeasure (n + 1)).real univ)⁻¹ • ckRungeX c x) from
      (ckPartialWord_ckFundamentalSolution_sub_left c x).1, hL, map_neg, neg_neg,
    ← cliffordCoordMulLeft_apply, map_smul, LinearEquiv.apply_symm_apply]
  rfl

/-! ## [DB80b, Remark 3] -/

/-- A flux datum `f` continuous near the sphere `|y| = R` is continuous on the unit sphere. -/
private theorem continuous_coords_comp_sphere {U : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun y => 𝔈 n (f y)) U) {R : ℝ} (hR : 0 ≤ R)
    (hU : ∀ y, euclideanNorm y = R → y ∈ U) :
    Continuous fun u : unitSphere (n + 1) => 𝔈 n (f (0 + R • 𝔢 u)) := by
  refine hf.comp_continuous (continuous_const.add
    (((𝔢).continuous.comp continuous_subtype_val).const_smul R)) fun u => hU _ ?_
  rw [zero_add, ← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
    norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hR]

/-- Cauchy's formula on the annulus for a monogenic `f`: `f = F₂ − F₁`, the fluxes over the two
spheres. -/
private theorem coords_eq_ckBallFlux_sub {r R : ℝ} (hr : 0 < r) {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus 0 r R ⊆ U)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U) (hD : EqOn (ckPointDirac f) 0 U)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ euclideanAnnulus 0 r R) :
    𝔈 n (f x) = ckBallFlux 0 R (fun y => ckFundamentalSolution n (y - x)) f -
      ckBallFlux 0 r (fun y => ckFundamentalSolution n (y - x)) f := by
  rw [ckCoords_eq_ckBallFlux_sub_annulus hr hx hU hsub (hf.of_le (by simp)),
    setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_, sub_zero]
  rw [hD (hsub ⟨hy.1.le, hy.2.le⟩), Pi.zero_apply, mul_zero, map_zero]

/-- **[DB80b, Remark 3], p. 205, the Laurent development**: let `f` be `(k)`-monogenic near the
closed annulus `r ≤ |x| ≤ R`, `0 < r`, `n ≥ 1` (the paper's `k` being `k + 1`). Then in
`r < |x| < R`, `f = F₂ − F₁` with
`F₂(x) = ∑_p ∑_{s ≤ min(p, k−1)} ∑_{l₁ ≤ ⋯ ≤ l_{p−s}} (x₀ˢ/s!) V_{l₁…l_{p−s}}(x) λ^{(s)}_{l₁…l_{p−s}}` and
`F₁(x) = ∑_p ∑_{s ≤ min(p, k−1)} ∑_{l₁ ≤ ⋯ ≤ l_{p−s}} (x₀ˢ/s!) X_{l₁…l_{p−s}}(x) μ^{(s)}_{l₁…l_{p−s}}`,
both series converging in coordinates. -/
theorem exists_hasSum_ckLaurent (hn : 1 ≤ n) (k : ℕ) {r R : ℝ} (hr : 0 < r)
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedAnnulus 0 r R ⊆ U)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k U) :
    ∃ (lam mu : ℕ → (q : ℕ) → (Fin q → Fin n) → EuclideanCliffordAlgebra n)
      (F₂ F₁ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
      ∀ x ∈ euclideanAnnulus 0 r R, f x = F₂ x - F₁ x ∧
        HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
          ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
            ckAxisMonomial s x • (ckFueterV c x * lam s (p - s) c))) (𝔈 n (F₂ x)) ∧
        HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
          ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
            ckAxisMonomial s x • (ckRungeX c x * mu s (p - s) c))) (𝔈 n (F₁ x)) := by
  obtain ⟨F, hF, hfF⟩ := exists_ckAlmansi hn hU k hf
  -- the regrouping by total degree
  have hgroup : ∀ (x : EuclideanPoint (n + 1)) (a : ℕ → (q : ℕ) → (Fin q → Fin n) → EuclideanCliffordAlgebra n)
      (A : ℕ → EuclideanCliffordCoordinates n), (∀ s, HasSum (fun q => 𝔈 n (∑ c ∈ Finset.univ.filter
        (fun c : Fin q → Fin n => Monotone c), a s q c)) (A s)) →
      HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
        ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
          ckAxisMonomial s x • a s (p - s) c))
        (∑ s ∈ Finset.range (k + 1), ckAxisMonomial s x • A s) := by
    intro x a A hA
    refine (hasSum_sum fun s _ => hasSum_shift ((hA s).const_smul (ckAxisMonomial s x)) s).congr_fun
      fun p => ?_
    rw [← Finset.sum_filter, map_sum]
    refine Finset.sum_congr (by ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun s _ => ?_
    rw [← Finset.smul_sum, map_smul]
  refine ⟨fun s q c => (𝔈 n).symm (ckBallFlux 0 R
      (fun y => ckPartialWord (Fin.succ ∘ c) (fun v => ckFundamentalSolution n (y - v)) 0) (F s)),
    fun s q c => ((sphereMeasure (n + 1)).real univ)⁻¹ •
      (𝔈 n).symm (ckBallFlux 0 r (fun y => rev (ckFueterV c y)) (F s)),
    fun x => ∑ s ∈ Finset.range (k + 1), ckAxisMonomial s x •
      (𝔈 n).symm (ckBallFlux 0 R (fun y => ckFundamentalSolution n (y - x)) (F s)),
    fun x => ∑ s ∈ Finset.range (k + 1), ckAxisMonomial s x •
      (𝔈 n).symm (ckBallFlux 0 r (fun y => ckFundamentalSolution n (y - x)) (F s)),
    fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have hxU : x ∈ U := hsub ⟨hx.1.le, hx.2.le⟩
    rw [hfF hxU, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← smul_sub, ← map_sub, ← coords_eq_ckBallFlux_sub hr hU hsub (hF s).1 (hF s).2 hx,
      LinearEquiv.symm_apply_apply]
  · have hxr : r < euclideanNorm x := by simpa using hx.1
    have hxR : euclideanNorm x < R := by simpa using hx.2
    have hR : 0 < R := hr.trans (hxr.trans hxR)
    have hsph : ∀ y, euclideanNorm y = R → y ∈ U := fun y hy => hsub ⟨by
      rw [sub_zero, hy]; exact (hxr.trans hxR).le, by rw [sub_zero, hy]⟩
    have h := hgroup x (fun s q c => ckFueterV c x * (𝔈 n).symm (ckBallFlux 0 R
        (fun y => ckPartialWord (Fin.succ ∘ c) (fun v => ckFundamentalSolution n (y - v)) 0)
          (F s))) _ fun s => hasSum_ckBallFlux_inner hn hR
          (continuous_coords_comp_sphere (hF s).1.continuousOn hR.le hsph) hxR
    simpa only [mul_smul_comm, map_sum, map_smul, LinearEquiv.apply_symm_apply] using h
  · have hxr : r < euclideanNorm x := by simpa using hx.1
    have hxR : euclideanNorm x < R := by simpa using hx.2
    have hsph : ∀ y, euclideanNorm y = r → y ∈ U := fun y hy => hsub ⟨by
      rw [sub_zero, hy], by rw [sub_zero, hy]; exact (hxr.trans hxR).le⟩
    have h := hgroup x (fun s q c => ckRungeX c x * (((sphereMeasure (n + 1)).real univ)⁻¹ •
        (𝔈 n).symm (ckBallFlux 0 r (fun y => rev (ckFueterV c y)) (F s)))) _ fun s =>
          hasSum_ckBallFlux_outer hn hr
            (continuous_coords_comp_sphere (hF s).1.continuousOn hr.le hsph) hxr
    simpa only [map_sum, map_smul, LinearEquiv.apply_symm_apply] using h

end CliffordAnalysis
