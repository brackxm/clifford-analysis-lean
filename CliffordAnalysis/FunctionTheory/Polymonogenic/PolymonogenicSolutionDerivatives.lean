/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicDistributionalSolution
public import ClassicalAnalysis.DistributionTheory.SingularWeakDerivative

/-!
# The derivatives of the solutions of `D^{k+1}u = f`

[BP82, 3.5, Theorems 3.6 and 3.8]: the derivatives `∂^βu`, `|β| ≤ k`, of a distributional or weak
solution of `D^{k+1}u = f`, `f ∈ L₁^{loc}(Ω; A)`, are functions, given in `Ω_ε` by
`∂^βu(y) = ⟨U_x, ∂^β_y H(y − x)⟩ + ∂^β(α_εE_k) ∗ f(y)`, `H = ((1 − α_ε)E_k)D^{k+1}`, and
`|∂^βu|^q ∈ L₁^{loc}(Ω)` for `q(n − (k − |β|)) < n + 1`.

* `integral_iteratedFDeriv_smul_ckCutoffKernel` — **3.5**: the distributional derivatives of
  `G = α_εE_k` of order `≤ k` are the pointwise ones, `G` smooth off `0` with
  `|DʲG(z)| ≤ B|z|^{k−n−j}` (`exists_norm_iteratedFDeriv_ckCutoffKernel_le`), and
  `|DⁱG|^q ∈ L¹` (`integrable_norm_rpow_iteratedFDeriv_ckCutoffKernel`);
* `ckDistRepresentationDeriv`, `ckDistRepresentationDeriv_spec` — on `Ω_ε`,
  `∫ ∂^wφ u_ε = (−1)^{|w|} ∫ φ (⟨U_x, ∂^wH(y − x)⟩ + ∂^wG ∗ f)`, by the exchange lemma for the
  first term (`ckKernelDerivTest`) and the weak derivatives of a convolution for the second;
* `ckDistSolutionDeriv`, `ckDistSolutionDeriv_spec`, `ckDistSolutionDeriv_ae_eq`,
  `locallyIntegrableOn_norm_rpow_ckDistSolutionDeriv` — glued over `ε = 1/(N + 1)`, the
  distributional derivative of the function `u` of Theorem 3.6, with `|∂^wu|^q ∈ L₁^{loc}`;
  `exists_ckDistSolution_deriv`, `exists_ckDistSolution_deriv_formula`;
* `isCKDistributionalSolution_of_isCKWeakSolution` — a weak solution is a distributional one;
  `isCKWeakSolution_representation` — **Theorem 3.8**: the representation formulae of a weak
  solution and of its derivatives (`ckCutoffDiracDeriv`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped ContDiff Distributions Pointwise

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanCliffordBasis

/-! ## The kernel `α_εE_k` and its derivatives -/

section Kernel

variable {ε : ℝ}

theorem coords_ckCutoffKernel_eq_sub (k : ℕ) (hε : 0 < ε) :
    (fun z => 𝔈 n (ckCutoffKernel k hε z)) =
      (fun z => 𝔈 n (ckPolyFundamentalSolution n k z)) -
        fun z => 𝔈 n (ckCutoffComplement k hε z) := by
  funext z
  simp only [Pi.sub_apply, ← map_sub, ckCutoffKernel, ckCutoffComplement, sub_smul, one_smul,
    sub_sub_cancel]

theorem contDiffOn_ckCutoffKernel (k : ℕ) (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (fun z => 𝔈 n (ckCutoffKernel k hε z)) {0}ᶜ := by
  rw [coords_ckCutoffKernel_eq_sub]
  exact ((contDiffOn_ckPolyFundamentalSolution k).mono fun _ hz => hz).sub
    (contDiff_ckCutoffComplement k hε).contDiffOn

/-- `DⁱG = DⁱE_k − Dⁱ((1 − α_ε)E_k)` off `0`. -/
theorem iteratedFDeriv_ckCutoffKernel_of_ne (k : ℕ) (hε : 0 < ε) (i : ℕ)
    {z : EuclideanPoint (n + 1)} (hz : z ≠ 0) :
    iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z)) z =
      iteratedFDeriv ℝ i (fun z => 𝔈 n (ckPolyFundamentalSolution n k z)) z -
        iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffComplement k hε z)) z := by
  rw [coords_ckCutoffKernel_eq_sub]
  exact iteratedFDeriv_sub_apply
    (((contDiffOn_ckPolyFundamentalSolution (n := n) k).contDiffAt
      (isOpen_ne.mem_nhds hz)).of_le (by exact_mod_cast le_top))
    ((contDiff_ckCutoffComplement k hε).contDiffAt.of_le (by exact_mod_cast le_top))

/-- `DⁱG = DⁱE_k` on `|z| < ε/2`. -/
theorem iteratedFDeriv_ckCutoffKernel_of_lt (k : ℕ) (hε : 0 < ε) (i : ℕ)
    {z : EuclideanPoint (n + 1)} (hz : ‖z‖ < ε / 2) :
    iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z)) z =
      iteratedFDeriv ℝ i (fun z => 𝔈 n (ckPolyFundamentalSolution n k z)) z := by
  have hev : (fun z => 𝔈 n (ckCutoffKernel k hε z)) =ᶠ[𝓝 z]
      fun z => 𝔈 n (ckPolyFundamentalSolution n k z) := by
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : EuclideanPoint (n + 1)) (ε / 2) by
      rwa [mem_ball, dist_zero_right])] with y hy
    have := congrFun (coords_ckCutoffKernel_eq_sub (n := n) k hε) y
    simp only [Pi.sub_apply, ckCutoffComplement_eq_zero k hε hy, map_zero, sub_zero] at this
    exact this
  exact (hev.iteratedFDeriv ℝ i).eq_of_nhds

/-- `DⁱG = 0` on `|z| > ε`. -/
theorem iteratedFDeriv_ckCutoffKernel_eq_zero (k : ℕ) (hε : 0 < ε) (i : ℕ)
    {z : EuclideanPoint (n + 1)} (hz : ε < ‖z‖) :
    iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z)) z = 0 := by
  have hev : (fun z => 𝔈 n (ckCutoffKernel k hε z)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
    rw [ckCutoffKernel_eq_zero k hε hy.le, map_zero]
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
  simp

theorem tsupport_iteratedFDeriv_ckCutoffKernel_subset (k : ℕ) (hε : 0 < ε) (i : ℕ) :
    tsupport (iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z))) ⊆ closedBall 0 ε :=
  closure_minimal (fun z hz => by
    by_contra h
    exact hz (iteratedFDeriv_ckCutoffKernel_eq_zero k hε i
      (by simpa [mem_closedBall, dist_zero_right] using h))) isClosed_closedBall

theorem aestronglyMeasurable_iteratedFDeriv_ckCutoffKernel (k : ℕ) (hε : 0 < ε) (i : ℕ) :
    AEStronglyMeasurable (iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z))) volume := by
  have hc : ContinuousOn (iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z))) {0}ᶜ := by
    have h := (contDiffOn_ckCutoffKernel (n := n) k hε).continuousOn_iteratedFDerivWithin
      (m := i) (by exact_mod_cast le_top) isOpen_compl_singleton.uniqueDiffOn
    exact h.congr fun z hz => (iteratedFDerivWithin_of_isOpen i isOpen_compl_singleton hz).symm
  have hne : ∀ᵐ z ∂(volume : Measure (EuclideanPoint (n + 1))), z ∈ ({0}ᶜ : Set _) := by
    rw [ae_iff]; simp
  have := hc.aestronglyMeasurable (μ := volume) isOpen_compl_singleton.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hne] at this

/-- `|DⁱG(z)| ≤ B |z|^{k−n−i}` on `0 < |z| < ε/2`. -/
theorem exists_norm_iteratedFDeriv_ckCutoffKernel_le (k : ℕ) (hε : 0 < ε) (i : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ z : EuclideanPoint (n + 1), z ≠ 0 → ‖z‖ < ε / 2 →
      ‖iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z)) z‖ ≤
        B * euclideanNorm z ^ ((k : ℝ) - n - i) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le (n := n) k i
  exact ⟨B, hB0, fun z hz hzε => by
    rw [iteratedFDeriv_ckCutoffKernel_of_lt k hε i hzε]; exact hB z hz⟩

/-- `|DⁱG|^q ∈ L¹` for `q (n − (k − i)) < n + 1`, `i ≤ k`. -/
theorem integrable_norm_rpow_iteratedFDeriv_ckCutoffKernel (k : ℕ) (hε : 0 < ε) {i : ℕ}
    (hi : i ≤ k) {q : ℝ} (hq : 0 < q) (hqk : q * (n - (k - i : ℕ)) < n + 1) :
    Integrable (fun z => ‖iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z)) z‖ ^ q) := by
  set DG := iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel (n := n) k hε z))
  set DE := iteratedFDeriv ℝ i (fun z => 𝔈 n (ckPolyFundamentalSolution n k z))
  set DC := iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffComplement (n := n) k hε z))
  have hK := isCompact_closedBall (0 : EuclideanPoint (n + 1)) ε
  have hE := (locallyIntegrable_norm_iteratedFDeriv_ckPolyFundamentalSolution_rpow_of_mul_lt
    (n := n) hi hq.le hqk).integrableOn_isCompact hK
  have hC : IntegrableOn (fun z => ‖DC z‖ ^ q) (closedBall 0 ε) :=
    ((((contDiff_ckCutoffComplement k hε).continuous_iteratedFDeriv
      (m := i) (by exact_mod_cast le_top)).norm.rpow_const fun _ => Or.inr hq.le)).continuousOn.integrableOn_compact hK
  have hne : ∀ᵐ z ∂(volume : Measure (EuclideanPoint (n + 1))), z ≠ 0 := by
    rw [ae_iff]; simp
  have hDGm := aestronglyMeasurable_iteratedFDeriv_ckCutoffKernel (n := n) k hε i
  have hon : IntegrableOn (fun z => ‖DG z‖ ^ q) (closedBall 0 ε) := by
    refine Integrable.mono' ((hE.add hC).const_mul (2 ^ q))
      ((Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable hDGm.norm).restrict ?_
    filter_upwards [ae_restrict_of_ae hne] with z hz
    rw [Real.norm_of_nonneg (by positivity), show DG z = DE z - DC z from
      iteratedFDeriv_ckCutoffKernel_of_ne k hε i hz]
    calc ‖DE z - DC z‖ ^ q ≤ (‖DE z‖ + ‖DC z‖) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq.le
      _ ≤ 2 ^ q * (‖DE z‖ ^ q + ‖DC z‖ ^ q) :=
          add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq.le
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 hon
  by_contra h
  apply hz
  have : ε < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using h
  simp [DG, iteratedFDeriv_ckCutoffKernel_eq_zero k hε i this, Real.zero_rpow hq.ne']

theorem integrable_iteratedFDeriv_ckCutoffKernel (k : ℕ) (hε : 0 < ε) {i : ℕ} (hi : i ≤ k) :
    Integrable (iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z))) := by
  have h := integrable_norm_rpow_iteratedFDeriv_ckCutoffKernel (n := n) k hε hi one_pos
    (by have : ((k - i : ℕ) : ℝ) = k - i := Nat.cast_sub hi
        rw [this]; have : (i : ℝ) ≤ k := by exact_mod_cast hi
        linarith)
  simp only [Real.rpow_one] at h
  exact (integrable_norm_iff (aestronglyMeasurable_iteratedFDeriv_ckCutoffKernel k hε i)).1 h

/-- **[BP82, 3.5]**: `∫ Dⁱφ(w) G = (−1)ⁱ ∫ φ DⁱG(w)` for `i ≤ k`: the distributional derivatives
of `α_εE_k` of order `≤ k` are the pointwise ones. -/
theorem integral_iteratedFDeriv_smul_ckCutoffKernel (k : ℕ) (hε : 0 < ε) {i : ℕ} (hi : i ≤ k)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (w : Fin i → EuclideanPoint (n + 1)) :
    ∫ x, iteratedFDeriv ℝ i φ x w • 𝔈 n (ckCutoffKernel k hε x) =
      (-1 : ℝ) ^ i • ∫ x, φ x • iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z)) x w := by
  refine integral_iteratedFDeriv_smul_eq_of_singular (contDiffOn_ckCutoffKernel k hε) i
    (fun j hj => (integrable_iteratedFDeriv_ckCutoffKernel k hε (hj.trans hi)).locallyIntegrable)
    (fun j hj => ?_) hφ hφc w
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_ckCutoffKernel_le (n := n) k hε j
  refine tendsto_inv_mul_setIntegral_closedBall_of_le_rpow (Nat.succ_pos n)
    (aestronglyMeasurable_iteratedFDeriv_ckCutoffKernel k hε j) hB0 (half_pos hε) ?_ hB
  have : (j : ℝ) < k := by exact_mod_cast hj.trans_le hi
  push_cast; linarith

end Kernel


/-! ## The representation of the derivatives on `Ω_ε` -/

section Derivatives

variable {ε : ℝ} {i : ℕ}

/-- The coordinate `DⁱH_C(z)(w)` of `DⁱH`, `H = ((1 − α_ε)E_k)D^{k+1}`. -/
def ckCutoffDiracDerivCoord (k : ℕ) (hε : 0 < ε) (w : Fin i → EuclideanPoint (n + 1))
    (C : Finset (Fin n)) (z : EuclideanPoint (n + 1)) : ℝ :=
  iteratedFDeriv ℝ i (ckCutoffDiracCoord k hε C) z w

theorem contDiff_ckCutoffDiracDerivCoord (k : ℕ) (hε : 0 < ε) (w : Fin i → EuclideanPoint (n + 1))
    (C : Finset (Fin n)) : ContDiff ℝ ∞ (ckCutoffDiracDerivCoord (n := n) k hε w C) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => EuclideanPoint (n + 1)) ℝ w).contDiff.comp
    (ContDiff.iteratedFDeriv_right (m := ∞) (i := i) (contDiff_ckCutoffDiracCoord k hε C)
      (by simp))

theorem tsupport_ckCutoffDiracDerivCoord_subset (k : ℕ) (hε : 0 < ε)
    (w : Fin i → EuclideanPoint (n + 1)) (C : Finset (Fin n)) :
    tsupport (ckCutoffDiracDerivCoord (n := n) k hε w C) ⊆ closedBall 0 ε :=
  (tsupport_iteratedFDeriv_apply_subset i w).trans (tsupport_ckCutoffDiracCoord_subset k hε C)

theorem hasCompactSupport_ckCutoffDiracDerivCoord (k : ℕ) (hε : 0 < ε)
    (w : Fin i → EuclideanPoint (n + 1)) (C : Finset (Fin n)) :
    HasCompactSupport (ckCutoffDiracDerivCoord (n := n) k hε w C) :=
  (isCompact_closedBall 0 ε).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_ckCutoffDiracDerivCoord_subset k hε w C)

variable (Ω : Opens (EuclideanPoint (n + 1)))

/-- **`x ↦ ∂^w_y H_C(y − x)`**, a test function on `Ω` for `y ∈ Ω_ε` [BP82, 3.4, p. 227]. -/
def ckKernelDerivTest (k : ℕ) (hε : 0 < ε) (w : Fin i → EuclideanPoint (n + 1))
    (C : Finset (Fin n)) (y : EuclideanPoint (n + 1)) : 𝓓(Ω, ℝ) :=
  reflectTest Ω (contDiff_ckCutoffDiracDerivCoord k hε w C)
    (hasCompactSupport_ckCutoffDiracDerivCoord k hε w C) y

theorem ckKernelDerivTest_apply (k : ℕ) (hε : 0 < ε) (w : Fin i → EuclideanPoint (n + 1))
    (C : Finset (Fin n)) {y : EuclideanPoint (n + 1)} (hy : y ∈ shrinkOpens Ω ε)
    (x : EuclideanPoint (n + 1)) :
    ckKernelDerivTest Ω k hε w C y x = ckCutoffDiracDerivCoord k hε w C (y - x) := by
  refine reflectTest_apply Ω _ _ (fun x hx => ?_) x
  have := sub_mem_of_mem_shrinkOpens hy
    (by simpa using tsupport_ckCutoffDiracDerivCoord_subset k hε w C hx)
  simpa using this

/-- `∂^w(α_εE_k)(z)`, read in `A`. -/
def ckCutoffKernelDeriv (k : ℕ) (hε : 0 < ε) (w : Fin i → EuclideanPoint (n + 1))
    (z : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z)) z w)

/-- **[BP82, Theorem 3.6], the derivatives on `Ω_ε`**:
`∂^w u(y) = ⟨U_x, ∂^w_y H(y − x)⟩ + (∂^w(α_εE_k) ∗ f)(y)`. -/
def ckDistRepresentationDeriv (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (k : ℕ) (hε : 0 < ε)
    (w : Fin i → EuclideanPoint (n + 1)) (y : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  ckLeftForm U (CliffordFamily.mk fun C => ckKernelDerivTest Ω k hε w C y) +
    (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffKernelDeriv k hε w (y - x) * f x))

theorem coords_ckDistRepresentationDeriv (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (k : ℕ) (hε : 0 < ε)
    (w : Fin i → EuclideanPoint (n + 1)) (y : EuclideanPoint (n + 1)) :
    𝔈 n (ckDistRepresentationDeriv Ω U f k hε w y) =
      ∑ C, cliffordCoordMulLeft (𝔢 n C) (U (ckKernelDerivTest Ω k hε w C y)) +
        ∫ x, 𝔈 n (ckCutoffKernelDeriv k hε w (y - x) * f x) := by
  rw [ckDistRepresentationDeriv, map_add, coords_ckLeftForm, LinearEquiv.apply_symm_apply]

variable {Ω}

/-- **[BP82, Theorem 3.6, proof], the derivatives**: on `Ω_ε`,
`∫ ∂^wφ u_ε = (−1)^{|w|} ∫ φ ∂^w u_ε`, the derivative given by the representation, `|w| ≤ k`:
differentiation under the distribution sign by the exchange lemma, and the distributional
derivatives of `α_εE_k` of order `≤ k` the pointwise ones (3.5). -/
theorem ckDistRepresentationDeriv_spec (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ) (hε : 0 < ε) (hi : i ≤ k)
    (w : Fin i → EuclideanPoint (n + 1)) (φ : 𝓓(Ω, ℝ)) (hφ : tsupport φ ⊆ shrinkOpens Ω ε) :
    Integrable (fun y => φ y • 𝔈 n (ckDistRepresentationDeriv Ω U f k hε w y)) ∧
      ∫ y, iteratedFDeriv ℝ i φ y w • 𝔈 n (ckDistRepresentation Ω U f k hε y) =
        (-1 : ℝ) ^ i • ∫ y, φ y • 𝔈 n (ckDistRepresentationDeriv Ω U f k hε w y) := by
  set M := cliffordMulCoord n
  set F : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n := fun x => 𝔈 n (f x)
  set 𝔊 : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun z => 𝔈 n (ckCutoffKernel k hε z)
  set 𝔊w : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun z => iteratedFDeriv ℝ i 𝔊 z w
  set L : Finset (Fin n) → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    fun C => cliffordCoordMulLeft (𝔢 n C)
  set a : EuclideanPoint (n + 1) → ℝ := fun y => iteratedFDeriv ℝ i φ y w
  have ha : Continuous a :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => EuclideanPoint (n + 1)) ℝ w).continuous.comp
      (φ.contDiff.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top))
  have hats : tsupport a ⊆ tsupport φ := tsupport_iteratedFDeriv_apply_subset i w
  have hac : HasCompactSupport a := φ.hasCompactSupport.mono' ((subset_tsupport _).trans hats)
  -- the compact set `K = supp φ − B̄(0, ε) ⊆ Ω`
  set K := tsupport φ - closedBall (0 : EuclideanPoint (n + 1)) ε with hKdef
  have hKc : IsCompact K := isCompact_sub φ.hasCompactSupport (isCompact_closedBall 0 ε)
  have hKΩ : K ⊆ Ω := by
    rintro _ ⟨y, hy, z, hz, rfl⟩
    exact sub_mem_of_mem_shrinkOpens (hφ hy) (by simpa using hz)
  have hnotK : ∀ y ∈ tsupport φ, ∀ x, x ∉ K → ε < ‖y - x‖ := fun y hy x hx => by
    by_contra h
    exact hx ⟨y, hy, y - x, by simpa using not_lt.1 h, sub_sub_cancel y x⟩
  set FK := K.indicator F
  have hFK : Integrable FK :=
    (integrable_indicator_iff hKc.measurableSet).2 (hf.integrableOn_compact_subset hKΩ hKc)
  have h𝔊 : Integrable 𝔊 := integrable_ckCutoffKernel k hε
  have h𝔊w : Integrable 𝔊w :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => EuclideanPoint (n + 1))
      (EuclideanCliffordCoordinates n) w).integrable_comp
      (integrable_iteratedFDeriv_ckCutoffKernel k hε hi)
  -- the convolution parts, with `f` cut off to `K`
  have hV : ∀ (b : EuclideanPoint (n + 1) → ℝ), tsupport b ⊆ tsupport φ →
      ∀ (g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n)
        (g' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
      (∀ z, ε < ‖z‖ → g z = 0) → (∀ z, 𝔈 n (g' z) = g z) →
      (fun y => b y • ∫ x, 𝔈 n (g' (y - x) * f x)) =
        fun y => b y • ∫ x, M (g (y - x)) (FK x) := by
    intro b hb g g' hg0 hgg'
    funext y
    by_cases hy : y ∈ tsupport φ
    · congr 1
      refine integral_congr_ae (.of_forall fun x => ?_)
      show 𝔈 n (g' (y - x) * f x) = M (g (y - x)) (FK x)
      rw [← cliffordMulCoord_apply, hgg']
      by_cases hx : x ∈ K
      · simp only [FK, Set.indicator_of_mem hx, F]; rfl
      · simp [FK, Set.indicator_of_notMem hx, hg0 _ (hnotK y hy x hx)]
    · have : b y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hb h)
      simp [this]
  have hg0 : ∀ z : EuclideanPoint (n + 1), ε < ‖z‖ → 𝔊 z = 0 := fun z hz => by
    simp [𝔊, ckCutoffKernel_eq_zero k hε hz.le]
  have hgw0 : ∀ z : EuclideanPoint (n + 1), ε < ‖z‖ → 𝔊w z = 0 := fun z hz => by
    simp [𝔊w, 𝔊, iteratedFDeriv_ckCutoffKernel_eq_zero k hε i hz]
  have eV1 := hV a hats 𝔊 (ckCutoffKernel k hε) hg0 fun _ => rfl
  have eV2 := hV φ subset_rfl 𝔊w (ckCutoffKernelDeriv k hε w) hgw0 fun z => by
    simp [ckCutoffKernelDeriv, 𝔊w, 𝔊]
  have hconv : ∀ g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n, Integrable g →
      ∀ b : EuclideanPoint (n + 1) → ℝ, Continuous b → HasCompactSupport b →
      Integrable (fun y => b y • ∫ x, M (g (y - x)) (FK x)) := by
    intro g hg b hb hbc
    obtain ⟨Cb, hCb⟩ := hb.bounded_above_of_compact_support hbc
    have h1 : Integrable (fun y => ∫ x, M.flip (FK x) (g (y - x))) :=
      (hFK.convolution_integrand M.flip hg).integral_prod_left
    exact h1.bdd_smul Cb hb.aestronglyMeasurable (.of_forall hCb)
  have hVa : Integrable (fun y => a y • ∫ x, 𝔈 n (ckCutoffKernel k hε (y - x) * f x)) := by
    rw [eV1]; exact hconv 𝔊 h𝔊 a ha hac
  have hVφ : Integrable (fun y => φ y • ∫ x, 𝔈 n (ckCutoffKernelDeriv k hε w (y - x) * f x)) := by
    rw [eV2]; exact hconv 𝔊w h𝔊w φ φ.continuous φ.hasCompactSupport
  have eV : ∫ y, a y • ∫ x, 𝔈 n (ckCutoffKernel k hε (y - x) * f x) =
      (-1 : ℝ) ^ i • ∫ y, φ y • ∫ x, 𝔈 n (ckCutoffKernelDeriv k hε w (y - x) * f x) := by
    have hweak : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, iteratedFDeriv ℝ i ψ x w • 𝔊 x = (-1 : ℝ) ^ i • ∫ x, ψ x • 𝔊w x :=
      fun ψ hψ hψc => integral_iteratedFDeriv_smul_ckCutoffKernel k hε hi hψ hψc w
    -- `M` opaque: otherwise checking `h` below unfolds `cliffordMulCoord` past `maxRecDepth`
    clear_value M
    have h := integral_iteratedFDeriv_smul_integral_eq (μ := volume) M h𝔊 h𝔊w i w hweak hFK
      φ.contDiff φ.hasCompactSupport
    calc ∫ y, a y • ∫ x, 𝔈 n (ckCutoffKernel k hε (y - x) * f x)
        = ∫ y, a y • ∫ x, M (𝔊 (y - x)) (FK x) := congrArg (fun G => ∫ y, G y) eV1
      _ = (-1 : ℝ) ^ i • ∫ y, φ y • ∫ x, M (𝔊w (y - x)) (FK x) := h
      _ = _ := by rw [← eV2]
  -- the distribution parts, by the exchange lemma
  have hmk : ∀ g : EuclideanPoint (n + 1) → ℝ, Continuous g → tsupport g ⊆ closedBall 0 ε →
      ∀ ψ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport ψ ⊆ tsupport φ →
      ∃ Θ : 𝓓(Ω, ℝ), ∀ x, Θ x = ∫ y, ψ y * g (y - x) := by
    intro g hg hgs ψ hψ
    set S : 𝓓'(euclideanOpens (n + 1), ℝ) :=
      Distribution.ofFun (euclideanOpens (n + 1)) g volume ⊤
    have hS : Distribution.dsupport S ⊆ closedBall 0 ε := (dsupport_ofFun_subset volume g).trans hgs
    refine ⟨translateTestOn S ((isCompact_closedBall 0 ε).of_isClosed_subset
      Distribution.isClosed_dsupport hS) ψ ((Set.sub_subset_sub hψ hS).trans hKΩ), fun x => ?_⟩
    rw [translateTestOn_apply, Distribution.ofFun_apply (hg.locallyIntegrable.locallyIntegrableOn _),
      ← integral_add_right_eq_self (fun y => ψ y * g (y - x)) x]
    simp [smul_eq_mul]
  set φ0 : 𝓓(euclideanOpens (n + 1), ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, by simp⟩
  have hφ0 : (φ0 : EuclideanPoint (n + 1) → ℝ) = φ := rfl
  have hW : ∀ C, Integrable (fun y => a y • U (ckKernelTest Ω k hε C y)) ∧
      Integrable (fun y => φ y • U (ckKernelDerivTest Ω k hε w C y)) ∧
      ∫ y, a y • U (ckKernelTest Ω k hε C y) =
        (-1 : ℝ) ^ i • ∫ y, φ y • U (ckKernelDerivTest Ω k hε w C y) := by
    intro C
    set h1 := ckCutoffDiracCoord (n := n) k hε C
    set h2 := ckCutoffDiracDerivCoord (n := n) k hε w C
    have hh1 : ContDiff ℝ ∞ h1 := contDiff_ckCutoffDiracCoord k hε C
    have hh2 : ContDiff ℝ ∞ h2 := contDiff_ckCutoffDiracDerivCoord k hε w C
    obtain ⟨Θ1, hΘ1⟩ := hmk h1 hh1.continuous (tsupport_ckCutoffDiracCoord_subset k hε C)
      (testIteratedDeriv φ0 i w) (tsupport_iteratedFDeriv_apply_subset i w)
    obtain ⟨Θ2, hΘ2⟩ := hmk h2 hh2.continuous (tsupport_ckCutoffDiracDerivCoord_subset k hε w C)
      φ0 subset_rfl
    have hneg : ∀ {g : EuclideanPoint (n + 1) → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
        ContDiff ℝ ∞ (fun v => g (-v)) ∧ HasCompactSupport (fun v => g (-v)) := fun hg hgc =>
      ⟨hg.comp contDiff_neg, hgc.comp_homeomorph (Homeomorph.neg _)⟩
    have e1 := apply_eq_integral_smul_apply_pi (μ := volume) U ha hac
      (hneg hh1 (hasCompactSupport_ckCutoffDiracCoord k hε C)).1
      (hneg hh1 (hasCompactSupport_ckCutoffDiracCoord k hε C)).2 (ckKernelTest Ω k hε C)
      (fun y hy x => by rw [ckKernelTest_apply Ω k hε C (hφ (hats hy)), neg_sub]) Θ1
      (fun x => by rw [hΘ1]; simp only [testIteratedDeriv_apply, hφ0, neg_sub]; rfl)
    have e2 := apply_eq_integral_smul_apply_pi (μ := volume) U φ.continuous φ.hasCompactSupport
      (hneg hh2 (hasCompactSupport_ckCutoffDiracDerivCoord k hε w C)).1
      (hneg hh2 (hasCompactSupport_ckCutoffDiracDerivCoord k hε w C)).2
      (ckKernelDerivTest Ω k hε w C)
      (fun y hy x => by rw [ckKernelDerivTest_apply Ω k hε w C (hφ hy), neg_sub]) Θ2
      (fun x => by rw [hΘ2]; simp only [hφ0, neg_sub])
    have hΘ : Θ1 = (-1 : ℝ) ^ i • Θ2 := by
      ext x
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hΘ1, hΘ2]
      have t1 : ∫ y, testIteratedDeriv φ0 i w y * h1 (y - x) =
          ∫ z, iteratedFDeriv ℝ i (fun z => φ (z + x)) z w • h1 z := by
        rw [← integral_add_right_eq_self _ x]
        simp only [testIteratedDeriv_apply, hφ0, add_sub_cancel_right,
          iteratedFDeriv_comp_add_right, smul_eq_mul]
      have t2 : ∫ y, φ0 y * h2 (y - x) = ∫ z, φ (z + x) • iteratedFDeriv ℝ i h1 z w := by
        rw [← integral_add_right_eq_self _ x]
        simp only [hφ0, add_sub_cancel_right, h2, ckCutoffDiracDerivCoord, h1, smul_eq_mul]
      rw [t1, t2, integral_iteratedFDeriv_smul_eq (φ := fun z => φ (z + x))
        (φ.contDiff.comp (contDiff_id.add contDiff_const))
        (φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight x)) hh1 i w, smul_eq_mul]
    refine ⟨e1.1, e2.1, ?_⟩
    rw [← e1.2, ← e2.2, hΘ, map_smul]
  have hL : ∀ C (c : ℝ) v, c • L C v = L C (c • v) := fun C c v => ((L C).map_smul c v).symm
  have hWa : Integrable (fun y => a y • ∑ C, L C (U (ckKernelTest Ω k hε C y))) := by
    simp_rw [Finset.smul_sum, hL]
    exact integrable_finsetSum _ fun C _ => (L C).integrable_comp (hW C).1
  have hWφ : Integrable (fun y => φ y • ∑ C, L C (U (ckKernelDerivTest Ω k hε w C y))) := by
    simp_rw [Finset.smul_sum, hL]
    exact integrable_finsetSum _ fun C _ => (L C).integrable_comp (hW C).2.1
  have eW : ∫ y, a y • ∑ C, L C (U (ckKernelTest Ω k hε C y)) =
      (-1 : ℝ) ^ i • ∫ y, φ y • ∑ C, L C (U (ckKernelDerivTest Ω k hε w C y)) := by
    simp_rw [Finset.smul_sum, hL]
    rw [integral_finsetSum _ fun C _ => (L C).integrable_comp (hW C).1,
      integral_finsetSum _ fun C _ => (L C).integrable_comp (hW C).2.1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [(L C).integral_comp_comm (hW C).1, (L C).integral_comp_comm (hW C).2.1, (hW C).2.2,
      map_smul]
  -- assembly
  have hrep : ∀ y, a y • 𝔈 n (ckDistRepresentation Ω U f k hε y) =
      a y • ∑ C, L C (U (ckKernelTest Ω k hε C y)) +
        a y • ∫ x, 𝔈 n (ckCutoffKernel k hε (y - x) * f x) := fun y => by
    rw [coords_ckDistRepresentation, smul_add]
  have hrepD : ∀ y, φ y • 𝔈 n (ckDistRepresentationDeriv Ω U f k hε w y) =
      φ y • ∑ C, L C (U (ckKernelDerivTest Ω k hε w C y)) +
        φ y • ∫ x, 𝔈 n (ckCutoffKernelDeriv k hε w (y - x) * f x) := fun y => by
    rw [coords_ckDistRepresentationDeriv, smul_add]
  refine ⟨by simp_rw [hrepD]; exact hWφ.add hVφ, ?_⟩
  change ∫ y, a y • 𝔈 n (ckDistRepresentation Ω U f k hε y) = _
  simp_rw [hrep, hrepD]
  rw [integral_add hWa hVa, integral_add hWφ hVφ, eW, eV, smul_add]

end Derivatives

/-! ## The derivatives of `u` on `Ω` -/

section Glue

variable {Ω : Opens (EuclideanPoint (n + 1))} {ε : ℝ} {i : ℕ}

theorem locallyIntegrableOn_ckDistRepresentationDeriv (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ) (hε : 0 < ε) (hi : i ≤ k)
    (w : Fin i → EuclideanPoint (n + 1)) :
    LocallyIntegrableOn (fun y => 𝔈 n (ckDistRepresentationDeriv Ω U f k hε w y))
      (shrinkOpens Ω ε) := by
  rw [locallyIntegrableOn_iff (shrinkOpens Ω ε).isOpen.isLocallyClosed]
  intro L hL hLc
  obtain ⟨χ, hχ, ⟨V, -, hLV, hχ1⟩, -⟩ := exists_testCutoff (Ω := Ω) hLc (shrinkOpens Ω ε).isOpen hL
    (shrinkOpens_subset hε.le)
  refine ((ckDistRepresentationDeriv_spec U hf k hε hi w χ hχ).1.integrableOn).congr_fun
    (fun y hy => ?_) hLc.measurableSet
  simp [hχ1 y (hLV hy)]

/-- **`∫ ∂^wφ u = (−1)^{|w|} ∫ φ ∂^w u_ε`** for `φ` supported in `Ω_ε`, `u` the function of
Theorem 3.6. -/
theorem integral_iteratedFDeriv_smul_ckDistSolution (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ)
    (hU : (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f) (hε : 0 < ε) (hi : i ≤ k)
    (w : Fin i → EuclideanPoint (n + 1)) (φ : 𝓓(Ω, ℝ)) (hφ : tsupport φ ⊆ shrinkOpens Ω ε) :
    ∫ y, iteratedFDeriv ℝ i φ y w • 𝔈 n (ckDistSolution Ω U f k y) =
      (-1 : ℝ) ^ i • ∫ y, φ y • 𝔈 n (ckDistRepresentationDeriv Ω U f k hε w y) := by
  rw [← (ckDistRepresentationDeriv_spec U hf k hε hi w φ hφ).2]
  have := ckDistSolution_ae_eq U hf k hε hU
  rw [Filter.EventuallyEq, ae_restrict_iff' (shrinkOpens Ω _).isOpen.measurableSet] at this
  refine integral_congr_ae ?_
  filter_upwards [this] with y hy
  by_cases hyφ : y ∈ tsupport φ
  · rw [hy (hφ hyφ)]
  · have : iteratedFDeriv ℝ i φ y = 0 := by
      by_contra h
      exact hyφ (tsupport_iteratedFDeriv_subset i (subset_tsupport _ h))
    simp [this]

/-- **Two representations of `∂^w u` agree a.e. where both are defined.** -/
theorem ckDistRepresentationDeriv_ae_eq (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ)
    (hU : (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f) {ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hi : i ≤ k) (w : Fin i → EuclideanPoint (n + 1)) :
    ∀ᵐ y, y ∈ (shrinkOpens Ω ε ⊓ shrinkOpens Ω ε' : Opens (EuclideanPoint (n + 1))) →
      ckDistRepresentationDeriv Ω U f k hε w y = ckDistRepresentationDeriv Ω U f k hε' w y := by
  set V : Opens (EuclideanPoint (n + 1)) := shrinkOpens Ω ε ⊓ shrinkOpens Ω ε'
  have hV : (V : Set (EuclideanPoint (n + 1))) ⊆ Ω :=
    inter_subset_left.trans (shrinkOpens_subset hε.le)
  have h1 := (locallyIntegrableOn_ckDistRepresentationDeriv U hf k hε hi w).mono_set
    (inter_subset_left : (V : Set (EuclideanPoint (n + 1))) ⊆ _)
  have h2 := (locallyIntegrableOn_ckDistRepresentationDeriv U hf k hε' hi w).mono_set
    (inter_subset_right : (V : Set (EuclideanPoint (n + 1))) ⊆ _)
  have hs : (-1 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  have heq : Distribution.ofFun V (fun y => 𝔈 n (ckDistRepresentationDeriv Ω U f k hε w y))
      volume ⊤ =
      Distribution.ofFun V (fun y => 𝔈 n (ckDistRepresentationDeriv Ω U f k hε' w y)) volume ⊤ := by
    ext1 ψ
    rw [Distribution.ofFun_apply h1, Distribution.ofFun_apply h2]
    have hψ : tsupport ψ ⊆ Ω := ψ.tsupport_subset.trans hV
    refine smul_right_injective _ hs ?_
    exact (integral_iteratedFDeriv_smul_ckDistSolution U hf k hU hε hi w (testRestrict ψ hψ)
        (ψ.tsupport_subset.trans inter_subset_left)).symm.trans
      (integral_iteratedFDeriv_smul_ckDistSolution U hf k hU hε' hi w (testRestrict ψ hψ)
        (ψ.tsupport_subset.trans inter_subset_right))
  have := Distribution.ofFun_injective h1 h2 heq
  rw [Filter.EventuallyEq, ae_restrict_iff' V.isOpen.measurableSet] at this
  filter_upwards [this] with y hy hyV
  exact (𝔈 n).injective (hy hyV)

variable (Ω) in
/-- **[BP82, Theorem 3.6]: the derivative `∂^w u`**, glued from the representations on
`Ω_{1/(N+1)}`. -/
def ckDistSolutionDeriv (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (k : ℕ)
    (w : Fin i → EuclideanPoint (n + 1)) (y : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckDistRepresentationDeriv Ω U f k (Nat.one_div_pos_of_nat (n := shrinkIndex Ω y)) w y

/-- **`∂^w u = ∂^w u_ε` a.e. on `Ω_ε`.** -/
theorem ckDistSolutionDeriv_ae_eq (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ)
    (hU : (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f) (hε : 0 < ε) (hi : i ≤ k)
    (w : Fin i → EuclideanPoint (n + 1)) :
    ckDistSolutionDeriv Ω U f k w =ᵐ[volume.restrict (shrinkOpens Ω ε)]
      ckDistRepresentationDeriv Ω U f k hε w := by
  have hpos : ∀ N : ℕ, (0 : ℝ) < 1 / (N + 1) := fun N => Nat.one_div_pos_of_nat
  have hallε : ∀ᵐ y, ∀ M : ℕ,
      y ∈ (shrinkOpens Ω ε ⊓ shrinkOpens Ω (1 / (M + 1)) : Opens (EuclideanPoint (n + 1))) →
      ckDistRepresentationDeriv Ω U f k hε w y =
        ckDistRepresentationDeriv Ω U f k (hpos M) w y := by
    simp only [ae_all_iff]
    exact fun M => ckDistRepresentationDeriv_ae_eq U hf k hU hε (hpos M) hi w
  rw [Filter.EventuallyEq, ae_restrict_iff' (shrinkOpens Ω ε).isOpen.measurableSet]
  filter_upwards [hallε] with y hyε hyΩε
  have hN := mem_shrinkOpens_shrinkIndex (shrinkOpens_subset hε.le hyΩε)
  exact (hyε _ ⟨hyΩε, hN⟩).symm

/-- **[BP82, Theorem 3.6]**: `∂^w u` is locally integrable in `Ω` and is the distributional
derivative of `u`: `∫ ∂^wφ u = (−1)^{|w|} ∫ φ ∂^w u`. -/
theorem ckDistSolutionDeriv_spec (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ)
    (hU : (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f) (hi : i ≤ k)
    (w : Fin i → EuclideanPoint (n + 1)) :
    LocallyIntegrableOn (fun y => 𝔈 n (ckDistSolutionDeriv Ω U f k w y)) Ω ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ y, iteratedFDeriv ℝ i φ y w • 𝔈 n (ckDistSolution Ω U f k y) =
        (-1 : ℝ) ^ i • ∫ y, φ y • 𝔈 n (ckDistSolutionDeriv Ω U f k w y) := by
  have hpos : ∀ N : ℕ, (0 : ℝ) < 1 / (N + 1) := fun N => Nat.one_div_pos_of_nat
  have hloc : LocallyIntegrableOn (fun y => 𝔈 n (ckDistSolutionDeriv Ω U f k w y)) Ω := by
    rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
    intro L hL hLc
    obtain ⟨M, hM⟩ := exists_subset_shrinkOpens hLc hL
    refine (((locallyIntegrableOn_ckDistRepresentationDeriv U hf k (hpos M) hi w).integrableOn_compact_subset
      hM hLc).congr ?_)
    have := ae_restrict_of_ae_restrict_of_subset hM
      (ckDistSolutionDeriv_ae_eq U hf k hU (hpos M) hi w)
    filter_upwards [this] with y hy
    rw [hy]
  refine ⟨hloc, fun φ => ?_⟩
  obtain ⟨M, hM⟩ := exists_subset_shrinkOpens φ.hasCompactSupport φ.tsupport_subset
  rw [integral_iteratedFDeriv_smul_ckDistSolution U hf k hU (hpos M) hi w φ hM]
  refine congrArg (fun X => (-1 : ℝ) ^ i • X) ?_
  have := ckDistSolutionDeriv_ae_eq U hf k hU (hpos M) hi w
  rw [Filter.EventuallyEq, ae_restrict_iff' (shrinkOpens Ω _).isOpen.measurableSet] at this
  refine integral_congr_ae ?_
  filter_upwards [this] with y hy
  by_cases hyφ : y ∈ tsupport φ
  · rw [hy (hM hyφ)]
  · simp [image_eq_zero_of_notMem_tsupport hyφ]

end Glue
/-! ## `|∂^w u|^q ∈ L₁^{loc}` -/

section Integrability

variable {Ω : Opens (EuclideanPoint (n + 1))} {i : ℕ}

/-- **[BP82, Theorem 3.6]**: `|∂^w u|^q ∈ L₁^{loc}(Ω)` for `q ≥ 1`, `q(n − (k − |w|)) < n + 1`: in
`Ω_ε` the first term of the representation is continuous, the second is `∂^w(α_εE_k) ∗ f` with
`|∂^w(α_εE_k)|^q` integrable (Young's inequality). -/
theorem locallyIntegrableOn_norm_rpow_ckDistSolutionDeriv (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ)
    (hU : (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f) (hi : i ≤ k)
    (w : Fin i → EuclideanPoint (n + 1)) {q : ℝ} (hq : 1 ≤ q)
    (hqk : q * (n - (k - i : ℕ)) < n + 1) :
    LocallyIntegrableOn (fun y => ‖𝔈 n (ckDistSolutionDeriv Ω U f k w y)‖ ^ q) Ω := by
  have hq0 : 0 < q := by linarith
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro L hL hLc
  obtain ⟨N, hN⟩ := exists_subset_shrinkOpens hLc hL
  set ε : ℝ := 1 / (N + 1)
  have hε : 0 < ε := Nat.one_div_pos_of_nat
  suffices h : IntegrableOn (fun y => ‖𝔈 n (ckDistRepresentationDeriv Ω U f k hε w y)‖ ^ q) L by
    refine h.congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hN
      (ckDistSolutionDeriv_ae_eq U hf k hU hε hi w)] with y hy
    rw [hy]
  set M := cliffordMulCoord n
  set F : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n := fun x => 𝔈 n (f x)
  set 𝔊w : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun z => iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffKernel k hε z)) z w
  set ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => EuclideanPoint (n + 1))
    (EuclideanCliffordCoordinates n) w
  set K := L - closedBall (0 : EuclideanPoint (n + 1)) ε
  have hKc : IsCompact K := isCompact_sub hLc (isCompact_closedBall 0 ε)
  have hKΩ : K ⊆ Ω := by
    rintro _ ⟨y, hy, z, hz, rfl⟩
    exact sub_mem_of_mem_shrinkOpens (hN hy) (by simpa using hz)
  set FK := K.indicator F
  have hFK : Integrable FK :=
    (integrable_indicator_iff hKc.measurableSet).2 (hf.integrableOn_compact_subset hKΩ hKc)
  have h𝔊m : AEStronglyMeasurable 𝔊w volume :=
    ev.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_iteratedFDeriv_ckCutoffKernel k hε i)
  have h𝔊q : Integrable (fun z => ‖𝔊w z‖ ^ q) := by
    refine ((integrable_norm_rpow_iteratedFDeriv_ckCutoffKernel (n := n) k hε hi hq0 hqk).const_mul
      ((∏ j, ‖w j‖) ^ q)).mono' ((Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable
        h𝔊m.norm) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← Real.mul_rpow (by positivity) (norm_nonneg _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq0.le
    rw [mul_comm]
    exact ContinuousMultilinearMap.le_opNorm _ _
  have h𝔊w : Integrable 𝔊w :=
    ev.integrable_comp (integrable_iteratedFDeriv_ckCutoffKernel k hε hi)
  -- the two terms
  set W : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n := fun y =>
    ∑ C, cliffordCoordMulLeft (𝔢 n C) (U (ckKernelDerivTest Ω k hε w C y))
  set V : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n := fun y =>
    ∫ x, M (𝔊w (y - x)) (FK x)
  have hWc : ContinuousOn W L := by
    refine continuousOn_finsetSum _ fun C _ => (cliffordCoordMulLeft (𝔢 n C)).continuous.comp_continuousOn ?_
    exact continuousOn_apply_translate_pi U (h := fun z => ckCutoffDiracDerivCoord k hε w C (-z))
      ((contDiff_ckCutoffDiracDerivCoord k hε w C).comp contDiff_neg)
      ((hasCompactSupport_ckCutoffDiracDerivCoord k hε w C).comp_homeomorph (Homeomorph.neg _)) hLc
      (ckKernelDerivTest Ω k hε w C) fun y hy x => by
        show _ = ckCutoffDiracDerivCoord k hε w C (-(x - y))
        rw [ckKernelDerivTest_apply Ω k hε w C (hN hy), neg_sub]
  have hVi : Integrable V := (hFK.convolution_integrand M.flip h𝔊w).integral_prod_left
  have hVq : Integrable (fun y => ‖V y‖ ^ q) :=
    integrable_norm_rpow_integral_bilin M h𝔊m hq h𝔊q hFK
  have heq : ∀ y ∈ L, 𝔈 n (ckDistRepresentationDeriv Ω U f k hε w y) = W y + V y := by
    intro y hy
    rw [coords_ckDistRepresentationDeriv]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    show 𝔈 n (ckCutoffKernelDeriv k hε w (y - x) * f x) = M (𝔊w (y - x)) (FK x)
    rw [← cliffordMulCoord_apply]
    by_cases hx : x ∈ K
    · simp only [FK, Set.indicator_of_mem hx, F, ckCutoffKernelDeriv, LinearEquiv.apply_symm_apply]
      rfl
    · have hyx : ε < ‖y - x‖ := by
        by_contra h
        exact hx ⟨y, hy, y - x, by simpa using not_lt.1 h, sub_sub_cancel y x⟩
      simp [FK, Set.indicator_of_notMem hx, ckCutoffKernelDeriv,
        iteratedFDeriv_ckCutoffKernel_eq_zero k hε i hyx]
  have hWq : IntegrableOn (fun y => ‖W y‖ ^ q) L :=
    (hWc.norm.rpow_const fun _ _ => Or.inr hq0.le).integrableOn_compact hLc
  have hsum : IntegrableOn (fun y => ‖W y + V y‖ ^ q) L := by
    refine Integrable.mono' ((hWq.add hVq.integrableOn).const_mul (2 ^ q))
      ((Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable
        ((hWc.aestronglyMeasurable hLc.measurableSet).add hVi.aestronglyMeasurable.restrict).norm)
      (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖W y + V y‖ ^ q ≤ (‖W y‖ + ‖V y‖) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0.le
      _ ≤ 2 ^ q * (‖W y‖ ^ q + ‖V y‖ ^ q) :=
          add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq0.le
  exact hsum.congr_fun (fun y hy => by rw [heq y hy]) hLc.measurableSet

end Integrability

/-! ## Weak solutions -/

section Weak

variable {Ω : Opens (EuclideanPoint (n + 1))} {i : ℕ}

/-- **A weak solution is a distributional solution**: `D^{k+1}u = f` in `𝓓'(Ω; A)` for a locally
integrable weak solution `u`, the smooth test families being tests of class `C^{k+1}`. -/
theorem isCKDistributionalSolution_of_isCKWeakSolution (k : ℕ)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f) :
    IsCKDistributionalSolution k Ω (ckOfFunOn Ω u) f := by
  rw [isCKDistributionalSolution_iff k _ hf]
  intro φ
  rw [ckLeftForm_ckDiracOn_iterate, ckLeftForm_ckOfFunOn_eq_integral hu]
  set ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun x =>
    (𝔈 n).symm (fun A => φ A x)
  have hψc' : (fun y => 𝔈 n (ψ y)) = fun y A => φ A y := by
    funext y; simp [ψ]
  have hψ : ContDiff ℝ ∞ (fun y => 𝔈 n (ψ y)) := by
    rw [hψc']; exact contDiff_pi.2 fun A => (φ A).contDiff
  have hsupp : Function.support ψ ⊆ ⋃ A, tsupport (φ A) := fun x hx => by
    by_contra h
    simp only [mem_iUnion, not_exists] at h
    apply hx
    show (𝔈 n).symm (fun A => φ A x) = 0
    rw [show (fun A => φ A x) = 0 from funext fun A => image_eq_zero_of_notMem_tsupport (h A),
      map_zero]
  have hcl : IsCompact (⋃ A, tsupport (φ A)) := isCompact_iUnion fun A => (φ A).hasCompactSupport
  have hψc : HasCompactSupport ψ := hcl.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hsupp hcl.isClosed)
  have hψΩ : tsupport ψ ⊆ Ω :=
    (closure_minimal hsupp hcl.isClosed).trans (iUnion_subset fun A => (φ A).tsupport_subset)
  have hχ : ∀ A x, φ A x = 𝔈 n (ψ x) A := fun A x => by simp [ψ]
  have hR : ∀ x, ∑ A, (ckRightDiracFamily Ω)^[k + 1] φ A x • 𝔢 n A =
      (ckPointRightDirac^[k + 1] ψ) x := fun x => by
    rw [← euclideanCliffordCoordinateEquiv_symm_apply_eq_sum]
    apply (𝔈 n).injective
    rw [LinearEquiv.apply_symm_apply]
    funext A
    exact ckRightDiracFamily_iterate_apply_of_coords (k + 1) hψ φ hχ A x
  have hφs : ∀ x, ∑ A, φ A x • 𝔢 n A = ψ x := fun x =>
    (euclideanCliffordCoordinateEquiv_symm_apply_eq_sum _).symm
  simp_rw [hR, hφs]
  rw [hw ψ (hψ.of_le (by exact_mod_cast le_top)) hψc hψΩ, map_smul, smul_smul, ← mul_pow]
  norm_num

/-- `⟨u_x, F(y − x)⟩ = ∫ F(y − x) u(x) dx` for the family of the coordinates of `F(y − ·)`. -/
theorem ckLeftForm_ckOfFunOn_reflect {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω) (ψ : Finset (Fin n) → 𝓓(Ω, ℝ))
    (Fk : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (y : EuclideanPoint (n + 1))
    (hψ : ∀ C x, ψ C x = 𝔈 n (Fk (y - x)) C) :
    ckLeftForm (ckOfFunOn Ω u) (CliffordFamily.mk ψ) =
      (𝔈 n).symm (∫ x, 𝔈 n (Fk (y - x) * u x)) := by
  rw [ckLeftForm_ckOfFunOn_eq_integral hu]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [hψ]
  rw [← euclideanCliffordCoordinateEquiv_symm_apply_eq_sum, LinearEquiv.symm_apply_apply]

/-- `DⁱH(z)(w)`, read in `A`. -/
def ckCutoffDiracDeriv (k : ℕ) {ε : ℝ} (hε : 0 < ε) (w : Fin i → EuclideanPoint (n + 1))
    (z : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (iteratedFDeriv ℝ i (fun z => 𝔈 n (ckCutoffDirac k hε z)) z w)

theorem coords_ckCutoffDiracDeriv (k : ℕ) {ε : ℝ} (hε : 0 < ε) (w : Fin i → EuclideanPoint (n + 1))
    (C : Finset (Fin n)) (z : EuclideanPoint (n + 1)) :
    𝔈 n (ckCutoffDiracDeriv k hε w z) C = ckCutoffDiracDerivCoord k hε w C z := by
  rw [ckCutoffDiracDeriv, LinearEquiv.apply_symm_apply, ckCutoffDiracDerivCoord]
  change _ = iteratedFDeriv ℝ i ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Finset (Fin n) => ℝ) C) ∘ fun z => 𝔈 n (ckCutoffDirac k hε z)) z w
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) C).iteratedFDeriv_comp_left
    ((contDiff_ckCutoffDirac (n := n) k hε).contDiffAt (x := z)) (i := i) (by exact_mod_cast le_top)
  exact (congrArg (fun T => T w) h).symm

end Weak

/-! ## [BP82, Theorems 3.6 and 3.8]: the derivatives and the representation formulae -/

section Theorems

variable {Ω : Opens (EuclideanPoint (n + 1))}

/-- **[BP82, Theorem 3.6]**, the derivatives: for a distributional solution `U` of `D^{k+1}u = f`,
`u` and `∂^w u`, `|w| ≤ k`, are locally integrable, `|∂^w u|^q ∈ L₁^{loc}(Ω)` for
`q(n − (k − |w|)) < n + 1`, `∂^w u` is the distributional derivative of `u`, and in each `Ω_ε`
`∂^w u(y) = ⟨U_x, ∂^w_y H(y − x)⟩ + ∂^w(α_εE_k) ∗ f(y)` a.e. -/
theorem exists_ckDistSolution_deriv (k : ℕ) (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hU : IsCKDistributionalSolution k Ω U f) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω ∧ U = ckOfFunOn Ω u ∧
      ∀ i ≤ k, ∀ w : Fin i → EuclideanPoint (n + 1),
        ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
          LocallyIntegrableOn (fun x => 𝔈 n (v x)) Ω ∧
          (∀ q : ℝ, 1 ≤ q → q * (n - (k - i : ℕ)) < n + 1 →
            LocallyIntegrableOn (fun x => ‖𝔈 n (v x)‖ ^ q) Ω) ∧
          (∀ φ : 𝓓(Ω, ℝ), ∫ x, iteratedFDeriv ℝ i φ x w • 𝔈 n (u x) =
            (-1 : ℝ) ^ i • ∫ x, φ x • 𝔈 n (v x)) ∧
          ∀ (ε : ℝ) (hε : 0 < ε),
            v =ᵐ[volume.restrict (shrinkOpens Ω ε)] ckDistRepresentationDeriv Ω U f k hε w := by
  obtain ⟨hloc, hUu⟩ := ckDistSolution_spec U hf k hU
  refine ⟨ckDistSolution Ω U f k, hloc, hUu, fun i hi w => ⟨ckDistSolutionDeriv Ω U f k w,
    (ckDistSolutionDeriv_spec U hf k hU hi w).1,
    fun q hq hqk => locallyIntegrableOn_norm_rpow_ckDistSolutionDeriv U hf k hU hi w hq hqk,
    (ckDistSolutionDeriv_spec U hf k hU hi w).2,
    fun ε hε => ckDistSolutionDeriv_ae_eq U hf k hU hε hi w⟩⟩

/-- **[BP82, Theorem 3.6]**, the derivatives, with `⟨U, φ⟩ = ∫ φu` and the formula pointwise a.e. -/
theorem exists_ckDistSolution_deriv_formula (k : ℕ) (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hU : IsCKDistributionalSolution k Ω U f) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω ∧
      (∀ φ : Finset (Fin n) → 𝓓(Ω, ℝ), ckLeftForm U (CliffordFamily.mk φ) =
        (𝔈 n).symm (∫ x, 𝔈 n ((∑ A, φ A x • euclideanCliffordBasis n A) * u x))) ∧
      ∀ i ≤ k, ∀ β : Fin i → EuclideanPoint (n + 1),
        ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
          (∀ q : ℝ, 1 ≤ q → q * (n - (k - i : ℕ)) < n + 1 →
            LocallyIntegrableOn (fun x => ‖𝔈 n (v x)‖ ^ q) Ω) ∧
          (∀ φ : 𝓓(Ω, ℝ), ∫ x, iteratedFDeriv ℝ i φ x β • 𝔈 n (u x) =
            (-1 : ℝ) ^ i • ∫ x, φ x • 𝔈 n (v x)) ∧
          ∀ (ε : ℝ) (hε : 0 < ε), ∀ᵐ y ∂volume.restrict (shrinkOpens Ω ε),
            v y = ckLeftForm U (CliffordFamily.mk fun C => ckKernelDerivTest Ω k hε β C y) +
              (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffKernelDeriv k hε β (y - x) * f x)) := by
  obtain ⟨u, hloc, hUu, hD⟩ := exists_ckDistSolution_deriv k U hf hU
  refine ⟨u, hloc, fun φ => by rw [hUu, ckLeftForm_ckOfFunOn_eq_integral hloc], fun i hi β => ?_⟩
  obtain ⟨v, -, hv2, hv3, hv4⟩ := hD i hi β
  exact ⟨v, hv2, hv3, fun ε hε => (hv4 ε hε).mono fun y hy => hy⟩

/-- **[BP82, Theorem 3.8]**, the representation formulae: a locally integrable weak solution `u` of
`D^{k+1}u = f` is given a.e. in each `Ω_ε` by
`u(y) = ∫ H(y − x) u(x) dx + α_εE_k ∗ f(y)`, `H = ((1 − α_ε)E_k)D^{k+1}`, and its derivatives
`∂^w u`, `|w| ≤ k`, are functions with `|∂^w u|^q ∈ L₁^{loc}(Ω)` for
`q(n − (k − |w|)) < n + 1`, given a.e. in `Ω_ε` by
`∂^w u(y) = ∫ ∂^w H(y − x) u(x) dx + ∂^w(α_εE_k) ∗ f(y)`. -/
theorem isCKWeakSolution_representation (k : ℕ)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f) :
    (∀ (ε : ℝ) (hε : 0 < ε), ∀ᵐ y ∂volume.restrict (shrinkOpens Ω ε),
      u y = (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffDirac k hε (y - x) * u x)) +
        (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffKernel k hε (y - x) * f x))) ∧
    ∀ i ≤ k, ∀ w : Fin i → EuclideanPoint (n + 1),
      ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        LocallyIntegrableOn (fun x => 𝔈 n (v x)) Ω ∧
        (∀ q : ℝ, 1 ≤ q → q * (n - (k - i : ℕ)) < n + 1 →
          LocallyIntegrableOn (fun x => ‖𝔈 n (v x)‖ ^ q) Ω) ∧
        (∀ φ : 𝓓(Ω, ℝ), ∫ x, iteratedFDeriv ℝ i φ x w • 𝔈 n (u x) =
          (-1 : ℝ) ^ i • ∫ x, φ x • 𝔈 n (v x)) ∧
        ∀ (ε : ℝ) (hε : 0 < ε), ∀ᵐ y ∂volume.restrict (shrinkOpens Ω ε),
          v y = (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffDiracDeriv k hε w (y - x) * u x)) +
            (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffKernelDeriv k hε w (y - x) * f x)) := by
  set U := ckOfFunOn Ω u
  have hU : IsCKDistributionalSolution k Ω U f := isCKDistributionalSolution_of_isCKWeakSolution k hu hf hw
  obtain ⟨u', hloc', hUu', hD⟩ := exists_ckDistSolution_deriv k U hf hU
  have hae : u =ᵐ[volume.restrict Ω] u' :=
    (ckLeftForm_ofFun_eq_iff hu hloc').1 (congrArg ckLeftForm hUu')
  refine ⟨fun ε hε => ?_, fun i hi w => ?_⟩
  · have h1 := ckDistSolution_ae_eq U hf k hε hU
    obtain ⟨hloc, hUu⟩ := ckDistSolution_spec U hf k hU
    have hae2 : u =ᵐ[volume.restrict Ω] ckDistSolution Ω U f k :=
      (ckLeftForm_ofFun_eq_iff hu hloc).1 (congrArg ckLeftForm hUu)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (shrinkOpens_subset hε.le) hae2, h1,
      ae_restrict_mem (shrinkOpens Ω ε).isOpen.measurableSet] with y hy hy1 hyΩ
    rw [hy, hy1, ckDistRepresentation, ckLeftForm_ckOfFunOn_reflect hu _ (ckCutoffDirac k hε) y
      fun C x => ckKernelTest_apply Ω k hε C hyΩ x]
  · obtain ⟨v, hv1, hv2, hv3, hv4⟩ := hD i hi w
    refine ⟨v, hv1, hv2, fun φ => ?_, fun ε hε => ?_⟩
    · rw [← hv3 φ]
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hae] with x hx
      by_cases hxΩ : x ∈ (Ω : Set (EuclideanPoint (n + 1)))
      · rw [hx hxΩ]
      · have : iteratedFDeriv ℝ i φ x = 0 := by
          by_contra h
          exact hxΩ (φ.tsupport_subset (tsupport_iteratedFDeriv_subset i (subset_tsupport _ h)))
        simp [this]
    · filter_upwards [hv4 ε hε, ae_restrict_mem (shrinkOpens Ω ε).isOpen.measurableSet]
        with y hy hyΩ
      rw [hy, ckDistRepresentationDeriv, ckLeftForm_ckOfFunOn_reflect hu _
        (ckCutoffDiracDeriv k hε w) y fun C x => by
          rw [ckKernelDerivTest_apply Ω k hε w C hyΩ x, coords_ckCutoffDiracDeriv]]

end Theorems

end CliffordAnalysis
