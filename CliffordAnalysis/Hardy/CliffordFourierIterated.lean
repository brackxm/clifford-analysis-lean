/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.CliffordFourierDecay
import CliffordAnalysis.Hardy.CliffordFourierInversion

/-!
# The hypercomplex Fourier transform as iterated one-variable transforms

[BDS82, 30.2–30.3, p. 246]. With `Fⱼφ(x) = ∫ exp(s xⱼ eⱼ) φ(x₁, …, s, …, xₙ) ds` the one-variable
transform in the slot `j` (`slotFourier`), the hypercomplex Fourier transform of `φ` continuous with
compact support is the composite

`Fφ = F₁ ∘ F₂ ∘ ⋯ ∘ Fₙ φ`   (`boundaryFourier_eq_tailFourier`),

the source's definition of `F`. Each `Fⱼ` is inverted in its own slot,
`Fⱼ⁻¹ ψ(t) = (2π)⁻¹ ∫ exp(−tⱼ y eⱼ) ψ(t₁, …, y, …, tₙ) dy` (`slotInverse`,
`slotInverse_slotFourier`),
from the one-variable inversion of `Hardy/CliffordFourierInversion.lean`.

## The argument

By Fubini, one slot at a time: the transform in the first `k + 1` slots (`headFourier`) is the
transform in the first `k` slots of `Fₖ₊₁ φ` (`headFourier_succ`), the kernel splitting as
`exp(s₁x₁e₁) ⋯ exp(sₖ₊₁xₖ₊₁eₖ₊₁) = [exp(s₁x₁e₁) ⋯ exp(sₖxₖeₖ)] exp(sₖ₊₁xₖ₊₁eₖ₊₁)` and
`(Fin (k + 1) → ℝ) ≃ ℝ × (Fin k → ℝ)` preserving volume. The tail composites `Fₖ ∘ ⋯ ∘ Fₙ φ` stay
continuous and bounded and vanish when an untransformed coordinate is large (`tailFourier_props`),
which is what each Fubini step needs.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordCoordMulCLM n
local notation "𝔢 " k:max => ι (euclideanQuadraticForm n) (standardBasisVector k)

/-- `exp(a eⱼ) = cos a + eⱼ sin a`. -/
def expFactor (a : ℝ) (j : Fin n) : EuclideanCliffordAlgebra n :=
  Real.cos a • (1 : EuclideanCliffordAlgebra n) + Real.sin a • 𝔢 j

theorem cliffordExpFactor_eq_expFactor (t x : EuclideanPoint n) (j : Fin n) :
    cliffordExpFactor t j x = expFactor (t j * x j) j := rfl

theorem norm_expFactor_le (a : ℝ) (j : Fin n) : ‖𝔈 (expFactor a j)‖ ≤ cliffordExpFactorBound n := by
  have h := norm_cliffordExpFactor_le (n := n) (fun _ => a) j (fun _ => 1)
  simpa [cliffordExpFactor, expFactor] using h

theorem continuous_expFactor (j : Fin n) : Continuous fun a : ℝ => 𝔈 (expFactor a j) := by
  have h : (fun a : ℝ => 𝔈 (expFactor a j)) =
      fun a => Real.cos a • 𝔈 1 + Real.sin a • 𝔈 (𝔢 j) := by
    funext a; simp [expFactor, map_add, map_smul]
  rw [h]; fun_prop

/-- **The one-variable transform in the slot `j`** [BDS82, 30.2, p. 246]:
`Fⱼφ(x) = ∫ exp(s xⱼ eⱼ) φ(x₁, …, s, …, xₙ) ds`, the variable `s` in the slot `j`. -/
def slotFourier (j : Fin n) (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (x : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  ∫ r : ℝ, 𝕄 (𝔈 (expFactor (r * x j) j)) (u (Function.update x j r))

/-- The point with its first `k` coordinates replaced by `s`. -/
def headMerge (k : ℕ) (s : Fin k → ℝ) (x : EuclideanPoint n) : EuclideanPoint n :=
  fun j => if h : (j : ℕ) < k then s ⟨j, h⟩ else x j

/-- The kernel `exp(s₁x₁e₁) ⋯ exp(sₖxₖeₖ)` of the first `k` slots. -/
def headKernel (k : ℕ) (hk : k ≤ n) (s : Fin k → ℝ) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (List.ofFn fun i : Fin k => expFactor (s i * x ⟨i, by omega⟩) ⟨i, by omega⟩).prod

/-- **The transform in the first `k` slots**:
`∫ exp(s₁x₁e₁) ⋯ exp(sₖxₖeₖ) φ(s₁, …, sₖ, xₖ₊₁, …, xₙ) ds`. -/
def headFourier (k : ℕ) (hk : k ≤ n) (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (x : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  ∫ s : Fin k → ℝ, 𝕄 (𝔈 (headKernel k hk s x)) (u (headMerge k s x))

theorem headFourier_zero (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (x : EuclideanPoint n) : headFourier 0 (Nat.zero_le n) u x = u x := by
  have hm : ∀ s : Fin 0 → ℝ, headMerge 0 s x = x := fun s => by
    funext j; simp [headMerge]
  simp only [headFourier, headKernel, List.ofFn_zero, List.prod_nil, hm,
    cliffordCoordMulCLM_apply, LinearEquiv.symm_apply_apply, one_mul,
    LinearEquiv.apply_symm_apply]
  have hv : (volume : Measure (Fin 0 → ℝ)).real univ = 1 := by
    rw [volume_pi, Measure.pi_of_empty]; simp
  simp [hv]

theorem headFourier_full (u : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    headFourier n le_rfl u = boundaryFourier u := by
  funext x
  have hm : ∀ s : Fin n → ℝ, headMerge n s x = s := fun s => by
    funext j; simp [headMerge, j.isLt]
  have hk : ∀ s : Fin n → ℝ, headKernel n le_rfl s x = cliffordExpBoundary s x := fun s => by
    simp only [headKernel, cliffordExpBoundary, cliffordExpProduct, List.ofFn_eq_map]
    rfl
  simp only [headFourier, hm, hk, boundaryFourier]

/-- `exp(s₁x₁e₁) ⋯ exp(sₖ₊₁xₖ₊₁eₖ₊₁) = [exp(s₁x₁e₁) ⋯ exp(sₖxₖeₖ)] exp(sₖ₊₁xₖ₊₁eₖ₊₁)`. -/
theorem headKernel_succ {k : ℕ} (hk : k + 1 ≤ n) (s : Fin (k + 1) → ℝ) (x : EuclideanPoint n) :
    headKernel (k + 1) hk s x = headKernel k (by omega) (Fin.init s) x *
      expFactor (s (Fin.last k) * x ⟨k, by omega⟩) ⟨k, by omega⟩ := by
  simp only [headKernel, List.ofFn_succ', List.prod_concat, Fin.init]
  rfl

theorem continuous_headKernel (x : EuclideanPoint n) :
    ∀ (k : ℕ) (hk : k ≤ n), Continuous fun s : Fin k → ℝ => 𝔈 (headKernel k hk s x)
  | 0, hk => by simp only [headKernel, List.ofFn_zero, List.prod_nil]; exact continuous_const
  | k + 1, hk => by
    have h1 := continuous_headKernel x k (by omega)
    have h2 : Continuous fun s : Fin (k + 1) → ℝ =>
        𝔈 (expFactor (s (Fin.last k) * x ⟨k, by omega⟩) ⟨k, by omega⟩) :=
      (continuous_expFactor _).comp ((continuous_apply _).mul continuous_const)
    have h3 : Continuous fun s : Fin (k + 1) → ℝ => 𝔈 (headKernel k (by omega) (Fin.init s) x) :=
      h1.comp (continuous_pi fun i => continuous_apply _)
    have h := ((𝕄).continuous.comp h3).clm_apply h2
    refine h.congr fun s => ?_
    simp only [Function.comp_apply, headKernel_succ, euclideanCliffordCoordinateEquiv_mul]

theorem continuous_headMerge (k : ℕ) (x : EuclideanPoint n) :
    Continuous fun s : Fin k → ℝ => headMerge k s x := by
  refine continuous_pi fun j => ?_
  by_cases h : (j : ℕ) < k
  · simp only [headMerge, h, dite_true]; exact continuous_apply _
  · simp only [headMerge, h, dite_false]; exact continuous_const

/-- Replacing the slot `k` of the merged point is merging one more coordinate. -/
theorem update_headMerge {k : ℕ} (hk : k < n) (s : Fin k → ℝ) (x : EuclideanPoint n) (r : ℝ) :
    Function.update (headMerge k s x) ⟨k, hk⟩ r = headMerge (k + 1) (Fin.snoc s r) x := by
  funext j
  simp only [Function.update_apply, headMerge]
  by_cases hj : j = ⟨k, hk⟩
  · subst hj; simp [Fin.snoc]
  · have hj' : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    simp only [hj, ↓reduceIte]
    by_cases hlt : (j : ℕ) < k
    · have hlt' : (j : ℕ) < k + 1 := by omega
      simp only [hlt, hlt', dite_true, Fin.snoc]
      simp
    · have hlt' : ¬ (j : ℕ) < k + 1 := by omega
      simp [hlt, hlt']

theorem headMerge_apply_self {k : ℕ} (hk : k < n) (s : Fin k → ℝ) (x : EuclideanPoint n) :
    headMerge k s x ⟨k, hk⟩ = x ⟨k, hk⟩ := by
  simp [headMerge]

/-- The merged points of the support of `u` have bounded new coordinates. -/
theorem hasCompactSupport_comp_headMerge {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hs : HasCompactSupport u) {k : ℕ} (hk : k ≤ n) (x : EuclideanPoint n) :
    HasCompactSupport fun s : Fin k → ℝ => u (headMerge k s x) := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin k → ℝ) R) fun s hs' => ?_
  by_contra hne
  apply hs'
  have hmem : headMerge k s x ∈ tsupport u := subset_tsupport _ hne
  have hb := mem_closedBall_zero_iff.1 (hR hmem)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hb)]
  intro i
  have h := norm_le_pi_norm (headMerge k s x) ⟨i, by omega⟩
  simp only [headMerge, i.isLt, dite_true] at h
  exact h.trans hb

/-- Continuous functions of compact support times a continuous kernel are integrable. -/
theorem integrable_cliffordCoordMul_of_hasCompactSupport {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f v : X → EuclideanCliffordCoordinates n} (hf : Continuous f) (hv : Continuous v)
    (hs : HasCompactSupport v) : Integrable (fun t => 𝕄 (f t) (v t)) μ := by
  refine ((𝕄).continuous₂.comp₂ hf hv).integrable_of_hasCompactSupport ?_
  exact hs.mono fun t ht h0 => ht (by simp [h0])

/-- **The transform in `k + 1` slots is the transform in `k` slots of the one in slot `k + 1`**
[BDS82, 30.2, p. 246], for `φ` continuous with compact support: Fubini. -/
theorem headFourier_succ {k : ℕ} (hk : k < n)
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u)
    (hs : ∀ x, HasCompactSupport fun s : Fin (k + 1) → ℝ => u (headMerge (k + 1) s x))
    (x : EuclideanPoint n) :
    headFourier (k + 1) hk u x = headFourier k hk.le (slotFourier ⟨k, hk⟩ u) x := by
  set j : Fin n := ⟨k, hk⟩
  set F : (Fin (k + 1) → ℝ) → EuclideanCliffordCoordinates n := fun s' =>
    𝕄 (𝔈 (headKernel (k + 1) hk s' x)) (u (headMerge (k + 1) s' x))
  have hF : Integrable F :=
    integrable_cliffordCoordMul_of_hasCompactSupport (continuous_headKernel x (k + 1) hk)
      (hu.comp (continuous_headMerge (k + 1) x)) (hs x)
  -- Fubini along `(Fin (k + 1) → ℝ) ≃ ℝ × (Fin k → ℝ)`, the last coordinate split off
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have hFe : Integrable (F ∘ e.symm) (volume.prod volume) :=
    (hmp.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 hF
  have hesymm : ∀ (r : ℝ) (s : Fin k → ℝ), e.symm (r, s) = Fin.snoc s r := fun r s => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  have h1 : headFourier (k + 1) hk u x = ∫ s : Fin k → ℝ, ∫ r : ℝ, F (Fin.snoc s r) := by
    have h2 := integral_prod_symm (F ∘ e.symm) hFe
    have h3 := (hmp.symm e).integral_comp e.symm.measurableEmbedding F
    calc headFourier (k + 1) hk u x = ∫ s', F s' := rfl
      _ = ∫ z, (F ∘ e.symm) z ∂(volume.prod volume) := h3.symm
      _ = _ := h2
      _ = _ := by simp only [Function.comp_apply, hesymm]
  rw [h1, headFourier]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  beta_reduce
  unfold slotFourier
  -- the inner integral
  set y := headMerge k s x
  have hyj : y j = x j := headMerge_apply_self hk s x
  have hint : Integrable fun r : ℝ =>
      𝕄 (𝔈 (expFactor (r * y j) j)) (u (Function.update y j r)) := by
    refine integrable_cliffordCoordMul_of_hasCompactSupport
      ((continuous_expFactor j).comp (continuous_id.mul continuous_const))
      (hu.comp (continuous_const.update j continuous_id)) ?_
    have hfun : (fun r => u (Function.update y j r)) =
        (fun s' => u (headMerge (k + 1) s' x)) ∘ fun r => (Fin.snoc s r : Fin (k + 1) → ℝ) := by
      funext r; simp only [Function.comp_apply, y, j, update_headMerge hk]
    rw [hfun]
    refine (hs x).comp_isClosedEmbedding ?_
    have he : Function.LeftInverse (fun s' : Fin (k + 1) → ℝ => s' (Fin.last k))
        fun r => (Fin.snoc s r : Fin (k + 1) → ℝ) := fun r => by simp
    exact he.isClosedEmbedding (continuous_apply _)
      (continuous_pi fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]; exact continuous_id
        · simp only [Fin.snoc_castSucc]; exact continuous_const)
  rw [← (𝕄 (𝔈 (headKernel k hk.le s x))).integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [F, headKernel_succ, Fin.init_snoc, Fin.snoc_last, hyj, ← update_headMerge hk,
    cliffordCoordMulCLM_apply, LinearEquiv.symm_apply_apply, mul_assoc, y, j]

/-- The transforms in the last `d` slots, `F_{n−d+1} ∘ ⋯ ∘ F_n`. -/
def tailFourier : (d : ℕ) → d ≤ n → (EuclideanPoint n → EuclideanCliffordCoordinates n) →
    EuclideanPoint n → EuclideanCliffordCoordinates n
  | 0, _, u => u
  | d + 1, hd, u => slotFourier ⟨n - (d + 1), by omega⟩ (tailFourier d (by omega) u)

/-- `‖Fⱼ v(y)‖ ≤ ∫ ‖𝕄‖ c ‖v(y with r in slot j)‖ dr`. -/
theorem norm_slotFourier_integrand_le (j : Fin n)
    (v : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (y : EuclideanPoint n) (r : ℝ) :
    ‖𝕄 (𝔈 (expFactor (r * y j) j)) (v (Function.update y j r))‖ ≤
      ‖𝕄‖ * cliffordExpFactorBound n * ‖v (Function.update y j r)‖ := by
  refine ((𝕄).le_opNorm₂ _ _).trans ?_
  have hM := norm_nonneg (𝕄)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_expFactor_le _ _) hM)
    (norm_nonneg _)

/-- **The tail transforms of a test function**: continuous, bounded, and vanishing when one of the
untransformed coordinates is large. -/
theorem tailFourier_props {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) {R : ℝ} (hR : ∀ y, R < ‖y‖ → u y = 0) :
    ∀ (d : ℕ) (hd : d ≤ n), Continuous (tailFourier d hd u) ∧
      (∃ M, ∀ y, ‖tailFourier d hd u y‖ ≤ M) ∧
      ∀ y : EuclideanPoint n, ∀ i : Fin n, (i : ℕ) < n - d → R < |y i| →
        tailFourier d hd u y = 0
  | 0, hd => by
    refine ⟨hu, ?_, fun y i _ hi => hR y (hi.trans_le (by
      have := norm_le_pi_norm y i; rwa [Real.norm_eq_abs] at this))⟩
    by_cases hR0 : R < 0
    · exact ⟨0, fun y => by rw [show tailFourier 0 hd u y = u y from rfl,
        hR y (hR0.trans_le (norm_nonneg y))]; simp⟩
    · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanPoint n) R).exists_bound_of_continuousOn
        hu.continuousOn
      refine ⟨max M 0, fun y => ?_⟩
      by_cases hy : ‖y‖ ≤ R
      · exact (hM y (mem_closedBall_zero_iff.2 hy)).trans (le_max_left _ _)
      · show ‖u y‖ ≤ _
        rw [hR y (lt_of_not_ge hy), norm_zero]; exact le_max_right _ _
  | d + 1, hd => by
    obtain ⟨hc, ⟨M, hM⟩, hv⟩ := tailFourier_props hu hR d (by omega)
    set v := tailFourier d (by omega) u
    set j : Fin n := ⟨n - (d + 1), by omega⟩
    have hvj : ∀ y : EuclideanPoint n, ∀ r : ℝ, R < |r| → v (Function.update y j r) = 0 :=
      fun y r hr => hv _ j (by simp only [j]; omega) (by simpa using hr)
    set g : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) fun _ => ‖𝕄‖ * cliffordExpFactorBound n * M
    have hg : Integrable g :=
      (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
    have hbound : ∀ y r, ‖𝕄 (𝔈 (expFactor (r * y j) j)) (v (Function.update y j r))‖ ≤ g r :=
      fun y r => by
        by_cases hr : r ∈ Set.Icc (-R) R
        · rw [show g r = _ from Set.indicator_of_mem hr _]
          refine (norm_slotFourier_integrand_le j v y r).trans ?_
          exact mul_le_mul_of_nonneg_left (hM _)
            (mul_nonneg (𝕄).opNorm_nonneg cliffordExpFactorBound_nonneg)
        · rw [show g r = 0 from Set.indicator_of_notMem hr _, hvj y r (by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
            rcases hr with hr | hr
            · exact lt_of_lt_of_le (by linarith) (neg_le_abs r)
            · exact hr.trans_le (le_abs_self r)), map_zero, norm_zero]
    refine ⟨?_, ⟨∫ r, g r, fun y => ?_⟩, fun y i hi hy => ?_⟩
    · refine continuous_of_dominated (bound := g) (fun y => ?_) (fun y => Eventually.of_forall
        (hbound y)) hg (Eventually.of_forall fun r => ?_)
      · exact (((𝕄).continuous.comp ((continuous_expFactor j).comp
          (continuous_id.mul continuous_const))).clm_apply
          (hc.comp (continuous_const.update j continuous_id))).aestronglyMeasurable
      · exact ((𝕄).continuous.comp ((continuous_expFactor j).comp (continuous_const.mul
          (continuous_apply j)))).clm_apply (hc.comp (continuous_id.update j continuous_const))
    · exact (norm_integral_le_of_norm_le hg (Eventually.of_forall (hbound y)))
    · show slotFourier j v y = 0
      unfold slotFourier
      have hij : i ≠ j := fun h => by subst h; simp only [j] at hi; omega
      refine integral_eq_zero_of_ae (Eventually.of_forall fun r => ?_)
      beta_reduce
      rw [hv _ i (by omega) (by rwa [Function.update_of_ne hij]), map_zero]
      rfl

theorem headFourier_tailFourier {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (hs : HasCompactSupport u) :
    ∀ (d : ℕ) (hd : d ≤ n) (k : ℕ) (hk : k ≤ n), k + d = n →
      headFourier k hk (tailFourier d hd u) = boundaryFourier u := by
  obtain ⟨R, hR'⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have hR : ∀ y, R < ‖y‖ → u y = 0 := fun y hy => by
    by_contra h
    exact absurd (mem_closedBall_zero_iff.1 (hR' (subset_tsupport _ h))) (not_le.2 hy)
  intro d
  induction d with
  | zero =>
    intro hd k hk hkd
    obtain rfl : k = n := by omega
    exact headFourier_full u
  | succ d ih =>
    intro hd k hk hkd
    have hkn : k < n := by omega
    obtain ⟨hc, -, hv⟩ := tailFourier_props hu hR d (by omega)
    have hsupp : ∀ x, HasCompactSupport fun s : Fin (k + 1) → ℝ =>
        tailFourier d (by omega) u (headMerge (k + 1) s x) := fun x => by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin (k + 1) → ℝ) R) fun s hs' => ?_
      have hs'' : R < ‖s‖ := by simpa using hs'
      obtain ⟨i, hi⟩ : ∃ i, R < |s i| := by
        by_cases hR0 : 0 ≤ R
        · by_contra h
          have h' : ∀ i, |s i| ≤ R := fun i => not_lt.1 fun hi => h ⟨i, hi⟩
          have := (pi_norm_le_iff_of_nonneg (x := s) hR0).2 fun i => by
            rw [Real.norm_eq_abs]; exact h' i
          linarith
        · exact ⟨0, lt_of_lt_of_le (not_le.1 hR0) (abs_nonneg _)⟩
      refine hv _ ⟨i, by omega⟩ (by simp; omega) ?_
      simpa [headMerge, i.isLt] using hi
    funext x
    have hj : (⟨n - (d + 1), by omega⟩ : Fin n) = ⟨k, hkn⟩ := Fin.ext (by simp; omega)
    have h1 : tailFourier (d + 1) hd u = slotFourier ⟨k, hkn⟩ (tailFourier d (by omega) u) := by
      show slotFourier _ _ = _
      rw [hj]
    rw [h1, ← headFourier_succ hkn hc hsupp x]
    exact congrFun (ih (by omega) (k + 1) (by omega) (by omega)) x

/-- **`F = F₁ ∘ ⋯ ∘ Fₙ`** [BDS82, 30.2, p. 246]: for `φ` continuous with compact support the
hypercomplex Fourier transform is the composite of the one-variable transforms in the slots,
`Fφ(x) = F₁(F₂(⋯ Fₙ φ))(x)`, the slot `1` outermost (`tailFourier n`). -/
theorem boundaryFourier_eq_tailFourier {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (hs : HasCompactSupport u) :
    boundaryFourier u = tailFourier n le_rfl u := by
  funext x
  rw [← headFourier_tailFourier hu hs n le_rfl 0 (Nat.zero_le n) (by omega), headFourier_zero]

/-- The one-variable inverse transform in the slot `j`:
`(2π)⁻¹ ∫ exp(−tⱼ y eⱼ) ψ(t₁, …, y, …, tₙ) dy`. -/
def slotInverse (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  (2 * Real.pi)⁻¹ • ∫ y : ℝ, 𝕄 (𝔈 (expFactor (-(y * t j)) j)) (w (Function.update t j y))

/-- `Fⱼ φ` along the slot `j` is the one-variable transform `F_{eⱼ}` of the line through the
point. -/
theorem slotFourier_update (j : Fin n) (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) (y : ℝ) :
    slotFourier j u (Function.update t j y) =
      lineFourier (𝔢 j) (fun r => u (Function.update t j r)) y := by
  simp only [slotFourier, lineFourier, Function.update_self, Function.update_idem,
    cliffordCoordMulCLM_apply, LinearEquiv.symm_apply_apply, expFactor]

/-- **Fourier inversion in the slot `j`** [BDS82, 30.3, p. 246]: `Fⱼ⁻¹ Fⱼ φ = φ` at `t` when the
line `s ↦ φ(t₁, …, s, …, tₙ)` is continuous and integrable with integrable cosine and sine
transforms. -/
theorem slotInverse_slotFourier (j : Fin n)
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    {t : EuclideanPoint n} (hc : Continuous fun r => u (Function.update t j r))
    (hu : Integrable fun r => u (Function.update t j r))
    (hC : Integrable (cosTransform fun r => u (Function.update t j r)))
    (hS : Integrable (sinTransform fun r => u (Function.update t j r))) :
    slotInverse j (slotFourier j u) t = u t := by
  have h := lineFourier_inversion_standardBasisVector j hc hu hC hS (t j)
  rw [Function.update_eq_self] at h
  rw [← h, slotInverse]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [slotFourier_update, cliffordCoordMulCLM_apply, LinearEquiv.symm_apply_apply,
    expFactor, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]

end CliffordAnalysis
