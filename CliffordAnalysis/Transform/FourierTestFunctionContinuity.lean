/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.SmoothFunctionSeminorms

/-!
# Continuity of `F` and `F⁻¹` on the test functions

[BDS82, 30.2–30.3, p. 246; 30.4, p. 247; 6.3, p. 34]. The inversion `F(F⁻¹ψ) = ψ` on test
functions is stated with `F⁻¹` continuous. On `D_K(ℝⁿ; A)`, the test functions with support in a
fixed ball `|x| ≤ R`, `F` and `F⁻¹` are continuous into `S_(r)(ℝⁿ; A)`: the inclusion `D_K ⊂ S` is
continuous (`rapidlyDecreasingSeminorm_le_of_tsupport_subset`) and `F`, `F⁻¹` are continuous on `S`
(`exists_rapidlyDecreasingSeminorm_boundaryFourier_le`,
`exists_rapidlyDecreasingSeminorm_boundaryFourierInv_le`).

* `exists_rapidlyDecreasingSeminorm_boundaryFourier_le_of_tsupport`,
  `exists_rapidlyDecreasingSeminorm_boundaryFourierInv_le_of_tsupport` — **the bounds**: for every
  `k` there are `k'` and `C` with `p_k(Fψ) ≤ C (1 + nR²)^{k'} M` and
  `p_k(F⁻¹ψ) ≤ C (1 + nR²)^{k'} M`
  for every test function `ψ` with support in `|x| ≤ R` and `|∂^α ψ| ≤ M` there for `|α| ≤ k'`.
* `tendsto_rapidlyDecreasingSeminorm_boundaryFourier_sub_of_tsupport`,
  `tendsto_rapidlyDecreasingSeminorm_boundaryFourierInv_sub_of_tsupport` — **the continuity**: if
  `ψ_m − ψ` has support in a fixed ball `|x| ≤ R` and every derivative of `ψ_m − ψ` tends to `0`
  uniformly there, then `p_k(Fψ_m − Fψ) → 0` and `p_k(F⁻¹ψ_m − F⁻¹ψ) → 0` for every `k`.

## Conventions and deviations

As in `Transform/FourierSchwartzContinuity.lean` and `Transform/SmoothFunctionSeminorms.lean`: no
`TopologicalSpace` structure on `D` or `S`; continuity is stated through the seminorms, the
convergence in `D` as convergence in one `D_K`, `K` a ball, along any filter.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔽" => EuclideanPoint n → EuclideanCliffordCoordinates n

/-- A seminorm bound on `S` restricts to a bound on the test functions with support in a ball. -/
theorem exists_rapidlyDecreasingSeminorm_le_of_tsupport {T : 𝔽 → 𝔽} {k : ℕ}
    (hT : ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : 𝔽, IsRapidlyDecreasing w →
      rapidlyDecreasingSeminorm k (T w) ≤ C * rapidlyDecreasingSeminorm k' w) :
    ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : 𝔽, ContDiff ℝ ∞ w → ∀ {R M : ℝ},
      tsupport w ⊆ closedBall 0 R → 0 ≤ M →
      (∀ A ∈ listsUpTo n k', ∀ x ∈ closedBall (0 : EuclideanPoint n) R,
        ‖coordPartialWord A w x‖ ≤ M) →
      rapidlyDecreasingSeminorm k (T w) ≤ C * ((1 + n * R ^ 2) ^ k' * M) := by
  obtain ⟨k', C, hC, hTC⟩ := hT
  refine ⟨k', C, hC, fun w hw R M hR hM hbound => ?_⟩
  have hs : HasCompactSupport w :=
    (isCompact_closedBall (0 : EuclideanPoint n) R).of_isClosed_subset (isClosed_tsupport w) hR
  exact (hTC w (isRapidlyDecreasing_of_hasCompactSupport hw hs)).trans
    (mul_le_mul_of_nonneg_left
      (rapidlyDecreasingSeminorm_le_of_tsupport_subset hw hR hM hbound) hC)

/-- **`F : D_K → S` is continuous** [BDS82, 30.4, p. 247; 6.3, p. 34]: for every `k` there are `k'`
and `C` with `p_k(Fψ) ≤ C (1 + nR²)^{k'} M` for every test function `ψ` with support in `|x| ≤ R`
and `|∂^α ψ| ≤ M` there for `|α| ≤ k'`. -/
theorem exists_rapidlyDecreasingSeminorm_boundaryFourier_le_of_tsupport (k : ℕ) :
    ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : 𝔽, ContDiff ℝ ∞ w → ∀ {R M : ℝ},
      tsupport w ⊆ closedBall 0 R → 0 ≤ M →
      (∀ A ∈ listsUpTo n k', ∀ x ∈ closedBall (0 : EuclideanPoint n) R,
        ‖coordPartialWord A w x‖ ≤ M) →
      rapidlyDecreasingSeminorm k (boundaryFourier w) ≤ C * ((1 + n * R ^ 2) ^ k' * M) :=
  exists_rapidlyDecreasingSeminorm_le_of_tsupport
    (exists_rapidlyDecreasingSeminorm_boundaryFourier_le k)

/-- **`F⁻¹ : D_K → S` is continuous** [BDS82, 30.3, p. 246; 30.4, p. 247; 6.3, p. 34]: for every
`k` there are `k'` and `C` with `p_k(F⁻¹ψ) ≤ C (1 + nR²)^{k'} M` for every test function `ψ` with
support in `|x| ≤ R` and `|∂^α ψ| ≤ M` there for `|α| ≤ k'`. -/
theorem exists_rapidlyDecreasingSeminorm_boundaryFourierInv_le_of_tsupport (k : ℕ) :
    ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : 𝔽, ContDiff ℝ ∞ w → ∀ {R M : ℝ},
      tsupport w ⊆ closedBall 0 R → 0 ≤ M →
      (∀ A ∈ listsUpTo n k', ∀ x ∈ closedBall (0 : EuclideanPoint n) R,
        ‖coordPartialWord A w x‖ ≤ M) →
      rapidlyDecreasingSeminorm k (boundaryFourierInv w) ≤ C * ((1 + n * R ^ 2) ^ k' * M) :=
  exists_rapidlyDecreasingSeminorm_le_of_tsupport
    (exists_rapidlyDecreasingSeminorm_boundaryFourierInv_le k)

/-- A seminorm-bounded operator, additive on test functions, is continuous from `D_K` to `S`. -/
theorem tendsto_rapidlyDecreasingSeminorm_sub_of_tsupport {T : 𝔽 → 𝔽}
    (hT : ∀ k, ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : 𝔽, IsRapidlyDecreasing w →
      rapidlyDecreasingSeminorm k (T w) ≤ C * rapidlyDecreasingSeminorm k' w)
    (hlin : ∀ u v : 𝔽, ContDiff ℝ ∞ u → HasCompactSupport u → ContDiff ℝ ∞ v →
      HasCompactSupport v → T (u - v) = T u - T v)
    {ι : Type*} {l : Filter ι} {w : ι → 𝔽} {w₀ : 𝔽} (hw : ∀ m, ContDiff ℝ ∞ (w m))
    (hws : ∀ m, HasCompactSupport (w m)) (hw₀ : ContDiff ℝ ∞ w₀) (hw₀s : HasCompactSupport w₀)
    {R : ℝ} (hR : ∀ m, tsupport (w m - w₀) ⊆ closedBall 0 R)
    (h : ∀ k, ∀ ε > 0, ∀ᶠ m in l, ∀ A ∈ listsUpTo n k, ∀ x ∈ closedBall (0 : EuclideanPoint n) R,
      ‖coordPartialWord A (w m - w₀) x‖ ≤ ε) (k : ℕ) :
    Tendsto (fun m => rapidlyDecreasingSeminorm k (T (w m) - T w₀)) l (𝓝 0) := by
  obtain ⟨k', C, hC, hTC⟩ := exists_rapidlyDecreasingSeminorm_le_of_tsupport (hT k)
  set B := C * (1 + n * R ^ 2) ^ k' with hB
  have hB0 : 0 ≤ B := mul_nonneg hC (pow_nonneg (by positivity) _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (2 * (B + 1)) := by positivity
  filter_upwards [h k' _ hδ] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rapidlyDecreasingSeminorm_nonneg _ _),
    ← hlin _ _ (hw m) (hws m) hw₀ hw₀s]
  have hle := hTC (w m - w₀) ((hw m).sub hw₀) (hR m) hδ.le hm
  have h2 : B * (ε / (2 * (B + 1))) < ε := by
    rw [mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  calc rapidlyDecreasingSeminorm k (T (w m - w₀))
      ≤ C * ((1 + n * R ^ 2) ^ k' * (ε / (2 * (B + 1)))) := hle
    _ = B * (ε / (2 * (B + 1))) := by rw [hB, mul_assoc]
    _ < ε := h2

/-- **The continuity of `F` on `D_K`** [BDS82, 30.4, p. 247; 6.3, p. 34]: if `ψ_m − ψ` has
support in a fixed ball `|x| ≤ R` and every derivative of `ψ_m − ψ` tends to `0` uniformly there,
then `p_k(Fψ_m − Fψ) → 0` for every `k`. -/
theorem tendsto_rapidlyDecreasingSeminorm_boundaryFourier_sub_of_tsupport {ι : Type*}
    {l : Filter ι} {w : ι → 𝔽} {w₀ : 𝔽} (hw : ∀ m, ContDiff ℝ ∞ (w m))
    (hws : ∀ m, HasCompactSupport (w m)) (hw₀ : ContDiff ℝ ∞ w₀) (hw₀s : HasCompactSupport w₀)
    {R : ℝ} (hR : ∀ m, tsupport (w m - w₀) ⊆ closedBall 0 R)
    (h : ∀ k, ∀ ε > 0, ∀ᶠ m in l, ∀ A ∈ listsUpTo n k, ∀ x ∈ closedBall (0 : EuclideanPoint n) R,
      ‖coordPartialWord A (w m - w₀) x‖ ≤ ε) (k : ℕ) :
    Tendsto (fun m => rapidlyDecreasingSeminorm k (boundaryFourier (w m) - boundaryFourier w₀))
      l (𝓝 0) :=
  tendsto_rapidlyDecreasingSeminorm_sub_of_tsupport
    exists_rapidlyDecreasingSeminorm_boundaryFourier_le
    (fun _ _ hu hus hv hvs => boundaryFourier_sub
      (hu.continuous.integrable_of_hasCompactSupport hus)
      (hv.continuous.integrable_of_hasCompactSupport hvs)) hw hws hw₀ hw₀s hR h k

/-- **The continuity of `F⁻¹` on `D_K`** [BDS82, 30.3, p. 246; 30.4, p. 247; 6.3, p. 34]: if
`ψ_m − ψ` has support in a fixed ball `|x| ≤ R` and every derivative of `ψ_m − ψ` tends to `0`
uniformly there, then `p_k(F⁻¹ψ_m − F⁻¹ψ) → 0` for every `k`. -/
theorem tendsto_rapidlyDecreasingSeminorm_boundaryFourierInv_sub_of_tsupport {ι : Type*}
    {l : Filter ι} {w : ι → 𝔽} {w₀ : 𝔽} (hw : ∀ m, ContDiff ℝ ∞ (w m))
    (hws : ∀ m, HasCompactSupport (w m)) (hw₀ : ContDiff ℝ ∞ w₀) (hw₀s : HasCompactSupport w₀)
    {R : ℝ} (hR : ∀ m, tsupport (w m - w₀) ⊆ closedBall 0 R)
    (h : ∀ k, ∀ ε > 0, ∀ᶠ m in l, ∀ A ∈ listsUpTo n k, ∀ x ∈ closedBall (0 : EuclideanPoint n) R,
      ‖coordPartialWord A (w m - w₀) x‖ ≤ ε) (k : ℕ) :
    Tendsto (fun m => rapidlyDecreasingSeminorm k
      (boundaryFourierInv (w m) - boundaryFourierInv w₀)) l (𝓝 0) :=
  tendsto_rapidlyDecreasingSeminorm_sub_of_tsupport
    exists_rapidlyDecreasingSeminorm_boundaryFourierInv_le
    (fun _ _ hu hus hv hvs => boundaryFourierInv_sub
      (hu.continuous.integrable_of_hasCompactSupport hus)
      (hv.continuous.integrable_of_hasCompactSupport hvs)) hw hws hw₀ hw₀s hR h k

end CliffordAnalysis
