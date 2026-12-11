/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.SmoothConstants
public import ClassicalAnalysis.DiracWeyl.HermitianUnitaryInvariance

/-!
# The infinitesimal unitary action on smooth `ℂ_{2n}`-valued functions

[BDeSS08b, §3.2] on the smooth functions on `ℝ^{2n}` (`smoothDiracWeylC (n + n)`), for `b ∈ s̃u(n)`
acting by left multiplication (`smoothCliffordOpCC b`):

* `b` lies in the complex span of the `𝔣ⱼ𝔣ₖ†` and `1` (`smoothCliffordOpCC_mem_of_mem_specialUnitaryLie`),
  so Lemmas 13–14 and the commutation of `dL(b)` of (3.5) with `∂_z`, `∂_z†` apply
  (`DiracWeylSystem.lemma13_14`, `DiracWeylSystem.hDirac_comm_dL`);
* **[BDeSS08b, Lemma 14] as printed fails** for `n ≥ 2`: for `b = 𝔣ᵢ𝔣ⱼ† − 𝔣ⱼ𝔣ᵢ† ∈ s̃u(n)`,
  `[∂_z†, {[b, z†], ∂̇_z†}] = [∂_z†, b] = −𝔣ᵢ∂_{z̄ⱼ} + 𝔣ⱼ∂_{z̄ᵢ}`, which sends `z̄ⱼ 𝔣ᵢ† I` to `−I ≠ 0`
  (`smoothDiracWeylC_not_forall_lemma14_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)

private theorem smoothCliffordOpCC_mem_wittBilinSpan {b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)}
    (hb : b ∈ (complexEucGens (n + n)).wittBilinSpan) :
    smoothCliffordOpCC b ∈ (smoothDiracWeylC (n + n)).gens.wittBilinSpan := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨p, q⟩, rfl⟩ | rfl
    · refine Submodule.subset_span (Or.inl ⟨(p, q), ?_⟩)
      simp only [map_mul, smoothCliffordOpCC_witt, smoothCliffordOpCC_wittDagger]
      rfl
    · rw [map_one]; exact Submodule.subset_span (Or.inr rfl)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem smoothCliffordOpCC_mem_of_mem_specialUnitaryLie
    {b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (hb : b ∈ (complexEucGens (n + n)).specialUnitaryLie) :
    smoothCliffordOpCC b ∈ (smoothDiracWeylC (n + n)).gens.wittBilinSpan :=
  smoothCliffordOpCC_mem_wittBilinSpan
    ((complexEucGens (n + n)).mem_wittBilinSpan_of_mem_specialUnitaryLie hermIdem_ne_zero hb)

/-- `𝔣ᵢ𝔣ⱼ† − 𝔣ⱼ𝔣ᵢ† ∈ s̃u(n)`. -/
private theorem uGenSkew_mem_specialUnitaryLie {i j : Fin n} (hij : i ≠ j) :
    (complexEucGens (n + n)).uGenSkew i j ∈ (complexEucGens (n + n)).specialUnitaryLie := by
  rw [(complexEucGens (n + n)).specialUnitaryLie_eq_span hermIdem_ne_zero i]
  exact Submodule.subset_span (Or.inl (Or.inr ⟨i, j, hij, rfl⟩))

/-- **[BDeSS08b, Lemma 14] as printed fails** for `n ≥ 2`: `[∂_z†, {[b, z†], ∂̇_z†}] ≠ 0` for
`b = 𝔣ᵢ𝔣ⱼ† − 𝔣ⱼ𝔣ᵢ† ∈ s̃u(n)`. -/
theorem smoothDiracWeylC_not_forall_lemma14_printed {i j : Fin n} (hij : i ≠ j) :
    ¬ ∀ b ∈ (complexEucGens (n + n)).specialUnitaryLie,
      (smoothDiracWeylC (n + n)).hDiracDagger *
          (smoothDiracWeylC (n + n)).anticommDotDagger (smoothCliffordOpCC b *
            (smoothDiracWeylC (n + n)).hzDagger - (smoothDiracWeylC (n + n)).hzDagger * smoothCliffordOpCC b) -
        (smoothDiracWeylC (n + n)).anticommDotDagger (smoothCliffordOpCC b *
            (smoothDiracWeylC (n + n)).hzDagger - (smoothDiracWeylC (n + n)).hzDagger * smoothCliffordOpCC b) *
          (smoothDiracWeylC (n + n)).hDiracDagger = 0 := by
  intro h
  have hb := uGenSkew_mem_specialUnitaryLie hij
  have h4 := ((𝒮).lemma13_14 (smoothCliffordOpCC_mem_of_mem_specialUnitaryLie hb)).2.2.2
  rw [h _ hb] at h4
  have hB : smoothCliffordOpCC ((complexEucGens (n + n)).uGenSkew i j) =
      (𝒮).wittBilin i j - (𝒮).wittBilin j i := by
    simp only [CliffordGens.uGenSkew, map_sub, map_mul, smoothCliffordOpCC_witt,
      smoothCliffordOpCC_wittDagger]
    rfl
  rw [hB] at h4
  replace h4 := h4.trans (comm_sub_right (R := Module.End ℂ (cliffordSmoothFun (n + n))) _ _ _)
  rw [(𝒮).hDiracDagger_comm_wittBilin, (𝒮).hDiracDagger_comm_wittBilin] at h4
  -- apply to `z̄ⱼ c`, `c = 𝔣ᵢ† I` constant
  set c := smoothConst (coordOf ((complexEucGens (n + n)).wittDagger i * (complexEucGens (n + n)).hermIdem))
  have hz1 : (𝒮).dzc j ((𝒮).zcCoord j c) = c := by
    rw [apply_apply_of_mul_eq ((𝒮).dzc_mul_zcCoord j j), ite_eq_left rfl, LinearMap.add_apply,
      mul_apply_eq_comp, dzc_smoothConst, map_zero, zero_add, one_apply_eq_self]
  have hz2 : (𝒮).dzc i ((𝒮).zcCoord j c) = 0 := by
    rw [apply_apply_of_mul_eq ((𝒮).dzc_mul_zcCoord i j), ite_eq_right hij, LinearMap.add_apply,
      mul_apply_eq_comp, dzc_smoothConst, map_zero, zero_add, LinearMap.zero_apply]
  have happ := congrArg (fun T : Module.End ℂ (cliffordSmoothFun (n + n)) => T ((𝒮).zcCoord j c)) h4
  simp only [LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp,
    hz1, hz2, map_zero] at happ
  rw [← smoothCliffordOpCC_witt, smoothCliffordOpCC_smoothConst,
    (complexEucGens (n + n)).witt_mul_wittDagger_mul_hermIdem i i, ite_eq_left rfl, neg_zero, sub_zero,
    eq_comm, neg_eq_zero] at happ
  have h0 := congrArg (fun g : cliffordSmoothFun (n + n) => g 0) happ
  simp only [smoothConst_apply] at h0
  exact coordOf_ne_zero hermIdem_ne_zero (by simpa using h0)

end CliffordAnalysis
