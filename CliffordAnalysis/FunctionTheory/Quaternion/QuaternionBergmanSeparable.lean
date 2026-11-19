/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionBergmanKernel
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The spaces `A_k(Ω, ℍ)` are separable

`f ↦ (Dʲf)_{j<k}` is an isometry of `A_k(Ω, ℍ)` into `L²(Ω; ℍ)ᵏ`, which is second countable, so
`A_k(Ω, ℍ)` has a sequence dense for `‖·‖_k`; enumerating the pairs `(k, n)` gives one sequence of
`A(Ω, ℍ) = ⋃_k A_k(Ω, ℍ)` dense for the norm of any `A_N` containing the function
[Bra74, Corollary 3.1].

## Main results

* `QuaternionBergmanSpace.norm_derivativesL2`: `‖(Dʲf)_{j<k}‖ = ‖f‖_k`;
* `QuaternionBergmanSpace.instSecondCountableTopology`: `A_k(Ω, ℍ)` is second countable, `k ≥ 1`;
* `exists_seq_quaternionBergmanNorm_sub_lt`: a sequence of `A_k(Ω, ℍ)` dense for `‖·‖_k`;
* `exists_seq_dense_quaternionBergman`: a sequence of `A(Ω, ℍ)` dense in every `A_k(Ω, ℍ)` for the
  norm of `A_{max(k, kᵢ)}` [Bra74, Corollary 3.1].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace Quaternion
open ClassicalAnalysis

namespace CliffordAnalysis

variable {k : ℕ} {Ω : Set (EuclideanPoint 4)}

/-- The derivatives `Dʲf`, `j < k`, of `f ∈ A_k(Ω, ℍ)` are square-integrable on `Ω`. -/
theorem IsQuaternionBergman.memLp_two (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) {j : ℕ} (hj : j < k) :
    MemLp (quaternionDirac^[j] f) 2 (volume.restrict Ω) :=
  (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable hΩ j)).2 (hf.2.2 j hj)

/-- `‖F‖² = ∫ |F|²` in `L²(μ; ℍ)`. -/
theorem sq_norm_toLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℍ}
    (hg : MemLp g 2 μ) : ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae ((hg.coeFn_toLp).mono fun x hx => by
    dsimp only
    rw [hx, real_inner_self_eq_norm_sq])

namespace QuaternionBergmanSpace

variable {hΩ : IsOpen Ω}

/-- The derivatives `(Dʲf)_{j<k}` of `f ∈ A_k(Ω, ℍ)` in `L²(Ω; ℍ)ᵏ`. -/
def derivativesL2 (f : QuaternionBergmanSpace k hΩ) :
    PiLp 2 (fun _ : Fin k => Lp ℍ 2 (volume.restrict Ω)) :=
  WithLp.toLp 2 fun j => (f.val_mem.memLp_two hΩ j.2).toLp _

theorem derivativesL2_sub (f g : QuaternionBergmanSpace k hΩ) :
    derivativesL2 (f - g) = derivativesL2 f - derivativesL2 g := by
  ext1 j
  simp only [derivativesL2, PiLp.sub_apply]
  rw [← MemLp.toLp_sub]
  refine MemLp.toLp_congr _ _ ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => ?_)
  rw [FunctionSubspace.val_sub, quaternionDirac_iterate_sub_eqOn_of_contDiffOn hΩ
    ((f.val_mem.contDiffOn hΩ).of_le (by exact_mod_cast le_top))
    ((g.val_mem.contDiffOn hΩ).of_le (by exact_mod_cast le_top)) hx, Pi.sub_apply]

/-- **`‖(Dʲf)_{j<k}‖ = ‖f‖_k`**: the derivatives embed `A_k(Ω, ℍ)` isometrically in `L²(Ω; ℍ)ᵏ`. -/
theorem norm_derivativesL2 (f : QuaternionBergmanSpace k hΩ) :
    ‖derivativesL2 f‖ = quaternionBergmanNorm k Ω f.val := by
  refine (pow_left_inj₀ (norm_nonneg _) (quaternionBergmanNorm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, quaternionBergmanNorm_sq, integral_finsetSum _ fun j hj =>
    f.val_mem.2.2 j (Finset.mem_range.1 hj), ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => sq_norm_toLp_two (f.val_mem.memLp_two hΩ j.2)

variable [Fact (0 < k)]

theorem isometry_derivativesL2 : Isometry (derivativesL2 : QuaternionBergmanSpace k hΩ → _) :=
  Isometry.of_dist_eq fun f g => by
    rw [dist_eq_norm, dist_eq_norm, ← derivativesL2_sub, norm_derivativesL2, norm_eq]

/-- **`A_k(Ω, ℍ)` is second countable**, hence separable: a subspace, by `f ↦ (Dʲf)_{j<k}`, of
`L²(Ω; ℍ)ᵏ`. -/
instance instSecondCountableTopology : SecondCountableTopology (QuaternionBergmanSpace k hΩ) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact isometry_derivativesL2.isEmbedding.isInducing.secondCountableTopology

end QuaternionBergmanSpace

/-- **A sequence of `A_k(Ω, ℍ)` dense for `‖·‖_k`**, `k ≥ 1`. -/
theorem exists_seq_quaternionBergmanNorm_sub_lt (hk : 0 < k) (hΩ : IsOpen Ω) :
    ∃ S : ℕ → EuclideanPoint 4 → ℍ, (∀ n, IsQuaternionBergman k Ω (S n)) ∧
      ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f → ∀ ε > 0, ∃ n,
        quaternionBergmanNorm k Ω (fun x => f x - S n x) < ε := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (QuaternionBergmanSpace k hΩ)
  refine ⟨fun n => (u n).val, fun n => (u n).val_mem, fun f hf ε hε => ?_⟩
  set F : QuaternionBergmanSpace k hΩ := QuaternionBergmanSpace.mk (Ω.indicator f)
    (hf.indicator hΩ) fun x hx => indicator_of_notMem hx f
  obtain ⟨n, hn⟩ := (Metric.denseRange_iff.1 hu) F ε hε
  rw [dist_eq_norm, QuaternionBergmanSpace.norm_eq, FunctionSubspace.val_sub] at hn
  refine ⟨n, lt_of_eq_of_lt (quaternionBergmanNorm_congr hΩ fun x hx => ?_) hn⟩
  change f x - (u n).val x = Ω.indicator f x - (u n).val x
  rw [indicator_of_mem hx]

/-- **[Bra74, Corollary 3.1]**: `A(Ω, ℍ) = ⋃_k A_k(Ω, ℍ)` is separable: there are `Sᵢ ∈ A_{kᵢ}(Ω, ℍ)`
such that every `f ∈ A_k(Ω, ℍ)` is within any `ε` of some `Sᵢ` in the norm of `A_{max(k, kᵢ)}`. -/
theorem exists_seq_dense_quaternionBergman (hΩ : IsOpen Ω) :
    ∃ (kk : ℕ → ℕ) (S : ℕ → EuclideanPoint 4 → ℍ), (∀ i, IsQuaternionBergman (kk i) Ω (S i)) ∧
      ∀ (k : ℕ) (f : EuclideanPoint 4 → ℍ), IsQuaternionBergman k Ω f → ∀ ε > 0, ∃ i,
        quaternionBergmanNorm (max k (kk i)) Ω (fun x => f x - S i x) < ε := by
  choose T hT hdense using fun k : ℕ => exists_seq_quaternionBergmanNorm_sub_lt (Nat.succ_pos k) hΩ
  refine ⟨fun i => (Nat.unpair i).1 + 1, fun i => T (Nat.unpair i).1 (Nat.unpair i).2,
    fun i => hT _ _, fun k f hf ε hε => ?_⟩
  obtain ⟨n, hn⟩ := hdense k f (hf.mono hΩ (Nat.le_succ k)) ε hε
  refine ⟨Nat.pair k n, ?_⟩
  simpa [Nat.unpair_pair, max_eq_right (Nat.le_succ k)] using hn

end CliffordAnalysis
