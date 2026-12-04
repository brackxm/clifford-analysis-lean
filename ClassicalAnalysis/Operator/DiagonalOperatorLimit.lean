/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Operator.DiagonalOperator
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limits under a diagonal operator

For the diagonal operator `T x = ∑ₖ μₖ Pₖ x` of `ClassicalAnalysis/Operator/DiagonalOperator.lean`
along an internal Hilbert sum `E = ⨁̂ₖ Vₖ`, the weighted `ℓ²` of the coefficients controls limits:

* `hasSum_norm_sq_diagonalOperator` — `‖T x‖² = ∑ₖ ‖μₖ Pₖ x‖²` on the domain.
* `diagonalApply` — `x ↦ T x` on the domain, `0` off it, a total function to take limits of.
* `mem_diagonalDomain_of_tendsto` — **lower semicontinuity**: if `xₐ → x` with `xₐ` in the domain
  and `‖T xₐ‖ ≤ L` eventually, then `x` is in the domain and `‖T x‖ ≤ L`.
* `tendsto_diagonalApply_of_dominated` — **dominated convergence over the summands**: if `xₐ → x`
  and eventually `‖μₖ Pₖ xₐ‖² ≤ bₖ` with `∑ₖ bₖ < ∞`, then `x` and eventually `xₐ` are in the
  domain and `T xₐ → T x`.

Free of Clifford analysis; the Sobolev–Hardy modules of [BVAbv, §3] use it for `((m − 1)/2 − Γ)ⁿ`
on the traces of eigenfunctions of the Dirac operator (`Hardy/DiracEigenSobolevHardy.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace ClassicalAnalysis

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : ι → Submodule ℝ E}
  [∀ k, (V k).HasOrthogonalProjection] [CompleteSpace E]
  (hH : IsHilbertSum ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ) (μ : ι → ℝ)

/-- **`‖T x‖² = ∑ₖ ‖μₖ Pₖ x‖²`** on the domain, by Parseval. -/
theorem hasSum_norm_sq_diagonalOperator (x : (diagonalOperator hH.OrthogonalFamily μ).domain) :
    HasSum (fun k => ‖μ k • (V k).starProjection (x : E)‖ ^ 2)
      (‖diagonalOperator hH.OrthogonalFamily μ x‖ ^ 2) := by
  have h := hasSum_norm_sq_starProjection_of_isHilbertSum hH (diagonalOperator hH.OrthogonalFamily μ x)
  simp_rw [starProjection_diagonalOperator] at h
  exact h

/-- `T x` on the domain, `0` off it. -/
def diagonalApply (x : E) : E := by
  classical
  exact if h : x ∈ diagonalDomain V μ then diagonalOperator hH.OrthogonalFamily μ ⟨x, h⟩ else 0

theorem diagonalApply_of_mem {x : E} (h : x ∈ diagonalDomain V μ) :
    diagonalApply hH μ x = diagonalOperator hH.OrthogonalFamily μ ⟨x, h⟩ := by
  simp only [diagonalApply, h, ↓reduceDIte]

theorem diagonalApply_sub {x y : E} (hx : x ∈ diagonalDomain V μ) (hy : y ∈ diagonalDomain V μ) :
    diagonalApply hH μ x - diagonalApply hH μ y = diagonalApply hH μ (x - y) := by
  rw [diagonalApply_of_mem hH μ hx, diagonalApply_of_mem hH μ hy,
    diagonalApply_of_mem hH μ (sub_mem hx hy), ← LinearPMap.map_sub]
  rfl

/-- **Lower semicontinuity of `‖T ·‖`**: if `xₐ → x`, with `xₐ` eventually in the domain and
`‖T xₐ‖ ≤ L`, then `x` lies in the domain and `‖T x‖ ≤ L`: each finite part of
`∑ₖ ‖μₖ Pₖ x‖²` is the limit of the same part for `xₐ`, at most `‖T xₐ‖² ≤ L²`. -/
theorem mem_diagonalDomain_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {x : α → E} {x₀ : E}
    (hx : Tendsto x l (𝓝 x₀)) (hdom : ∀ᶠ a in l, x a ∈ diagonalDomain V μ) {L : ℝ}
    (hL : ∀ᶠ a in l, ‖diagonalApply hH μ (x a)‖ ≤ L) :
    ∃ h : x₀ ∈ diagonalDomain V μ, ‖diagonalOperator hH.OrthogonalFamily μ ⟨x₀, h⟩‖ ≤ L := by
  have hL0 : 0 ≤ L := by
    obtain ⟨a, ha⟩ := hL.exists
    exact (norm_nonneg _).trans ha
  have hpart : ∀ s : Finset ι, ∑ k ∈ s, ‖μ k • (V k).starProjection x₀‖ ^ 2 ≤ L ^ 2 := by
    intro s
    have hlim : Tendsto (fun a => ∑ k ∈ s, ‖μ k • (V k).starProjection (x a)‖ ^ 2) l
        (𝓝 (∑ k ∈ s, ‖μ k • (V k).starProjection x₀‖ ^ 2)) :=
      tendsto_finsetSum _ fun k _ =>
        ((((V k).starProjection.continuous.tendsto x₀).comp hx).const_smul (μ k)).norm.pow 2
    refine le_of_tendsto hlim ?_
    filter_upwards [hdom, hL] with a ha haL
    have h := hasSum_norm_sq_diagonalOperator hH μ ⟨x a, ha⟩
    rw [diagonalApply_of_mem hH μ ha] at haL
    exact (sum_le_hasSum s (fun k _ => sq_nonneg _) h).trans
      (pow_le_pow_left₀ (norm_nonneg _) haL 2)
  have hs : Summable fun k => ‖μ k • (V k).starProjection x₀‖ ^ 2 :=
    summable_of_sum_le (fun _ => sq_nonneg _) hpart
  refine ⟨hs, ?_⟩
  have h := hasSum_norm_sq_diagonalOperator hH μ ⟨x₀, hs⟩
  have h2 : ‖diagonalOperator hH.OrthogonalFamily μ ⟨x₀, hs⟩‖ ^ 2 ≤ L ^ 2 :=
    hasSum_le_of_sum_le h hpart
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hL0 two_ne_zero).1 h2

/-- **Dominated convergence over the summands**: if `xₐ → x` and, eventually,
`‖μₖ Pₖ xₐ‖² ≤ bₖ` for every `k` with `∑ₖ bₖ < ∞`, then `x` and eventually `xₐ` lie in the domain,
and `T xₐ → T x`. -/
theorem tendsto_diagonalApply_of_dominated {α : Type*} {l : Filter α} [l.NeBot] {x : α → E}
    {x₀ : E} (hx : Tendsto x l (𝓝 x₀)) {b : ι → ℝ} (hb : Summable b)
    (hle : ∀ᶠ a in l, ∀ k, ‖μ k • (V k).starProjection (x a)‖ ^ 2 ≤ b k) :
    x₀ ∈ diagonalDomain V μ ∧ (∀ᶠ a in l, x a ∈ diagonalDomain V μ) ∧
      Tendsto (fun a => diagonalApply hH μ (x a)) l (𝓝 (diagonalApply hH μ x₀)) := by
  have hlim : ∀ k, Tendsto (fun a => μ k • (V k).starProjection (x a)) l
      (𝓝 (μ k • (V k).starProjection x₀)) := fun k =>
    (((V k).starProjection.continuous.tendsto x₀).comp hx).const_smul (μ k)
  have hb0 : ∀ k, ‖μ k • (V k).starProjection x₀‖ ^ 2 ≤ b k := fun k =>
    le_of_tendsto ((hlim k).norm.pow 2) (hle.mono fun a ha => ha k)
  have hx₀ : x₀ ∈ diagonalDomain V μ :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb0 hb
  have hdom : ∀ᶠ a in l, x a ∈ diagonalDomain V μ :=
    hle.mono fun a ha => Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ha hb
  refine ⟨hx₀, hdom, ?_⟩
  set d : α → E := fun a => x a - x₀ with hd
  have hbound : ∀ᶠ a in l, ∀ k, ‖‖μ k • (V k).starProjection (d a)‖ ^ 2‖ ≤ 4 * b k := by
    filter_upwards [hle] with a ha k
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [hd, map_sub, smul_sub]
    have h1 := ha k
    have h2 := hb0 k
    set u := μ k • (V k).starProjection (x a)
    set v := μ k • (V k).starProjection x₀
    calc ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
      _ ≤ 4 * b k := by linarith
  have hterm : ∀ k, Tendsto (fun a => ‖μ k • (V k).starProjection (d a)‖ ^ 2) l (𝓝 0) := by
    intro k
    have h := ((hlim k).sub (tendsto_const_nhds (x := μ k • (V k).starProjection x₀))).norm.pow 2
    simpa [hd, map_sub, smul_sub] using h
  have hT := tendsto_tsum_of_dominated_convergence (hb.mul_left 4) hterm hbound
  simp only [tsum_zero] at hT
  have hnorm : Tendsto (fun a => ‖diagonalApply hH μ (x a) - diagonalApply hH μ x₀‖ ^ 2) l
      (𝓝 0) := by
    refine hT.congr' ?_
    filter_upwards [hdom] with a ha
    have hda : d a ∈ diagonalDomain V μ := sub_mem ha hx₀
    rw [diagonalApply_sub hH μ ha hx₀, diagonalApply_of_mem hH μ hda]
    exact (hasSum_norm_sq_diagonalOperator hH μ ⟨d a, hda⟩).tsum_eq
  have h2 : Tendsto (fun a => ‖diagonalApply hH μ (x a) - diagonalApply hH μ x₀‖) l (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hnorm
    rw [Real.sqrt_zero] at h
    refine h.congr fun a => ?_
    simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.2 h2

end ClassicalAnalysis
