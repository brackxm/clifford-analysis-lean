/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionTaylorNormal
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionRightFueter

/-!
# The Cauchy kernel expanded in Fueter's polynomials

For `|u| < |x|`, `g₁(u − x) = ∑ₙ (1/n!) ∑_{s ∈ {1,2,3}ⁿ} Q_s(x) z_{s₁}(u) ⋯ z_{sₙ}(u)`, with the outer
functions `Q_s(x) = (−1)^{n+1} ∂ⁿg₁(x)/∂x_{s₁}⋯∂x_{sₙ}` (`quaternionOuterFunction`) [Bra76b, proof of
Theorem 2.2]; the series converges normally on `|u| ≤ ρ < |x|`
(`exists_hasSum_quaternionKernel_one_sub`).

## The argument

`u ↦ g₁(u − x)` is left and right monogenic on `|u| < |x|`: its Taylor series at `0` converges
there normally (`exists_summable_norm_taylor_le`, `hasSum_taylor_of_euclideanBall_subset`), each
term is right monogenic and so Fueter's formula on the right applies
(`factorial_smul_eq_sum_mul_fueterProduct`); its coefficients are `∂_s g₁(−x)`, and
`g₁(−y) = −g₁(y)` turns them into `Q_s(x)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-! ## Translations and reflections -/

theorem quaternionPartialWord_comp_sub (a : EuclideanPoint 4) :
    ∀ {d : ℕ} (s : Fin d → Fin 4) (F : EuclideanPoint 4 → ℍ) (y : EuclideanPoint 4),
      quaternionPartialWord s (fun u => F (u - a)) y = quaternionPartialWord s F (y - a)
  | 0, s, F, y => rfl
  | d + 1, s, F, y => by
    change quaternionPartialWord (Fin.tail s) (quaternionPartial (s 0) fun u => F (u - a)) y = _
    have h : quaternionPartial (s 0) (fun u => F (u - a)) =
        fun u => quaternionPartial (s 0) F (u - a) := funext fun u => by
      simp only [quaternionPartial]; rw [fderiv_comp_sub]
    rw [h, quaternionPartialWord_comp_sub a (Fin.tail s)]
    rfl

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_comp_sub := quaternionPartialWord_comp_sub

theorem quaternionPartialWord_neg :
    ∀ {d : ℕ} (s : Fin d → Fin 4) (F : EuclideanPoint 4 → ℍ) (y : EuclideanPoint 4),
      quaternionPartialWord s (fun u => -F u) y = -quaternionPartialWord s F y
  | 0, s, F, y => rfl
  | d + 1, s, F, y => by
    change quaternionPartialWord (Fin.tail s) (quaternionPartial (s 0) fun u => -F u) y = _
    have h : quaternionPartial (s 0) (fun u => -F u) = fun u => -quaternionPartial (s 0) F u :=
      funext fun u => by
        simp only [quaternionPartial]
        rw [show (fun u => -F u) = -F from rfl, fderiv_neg]; rfl
    rw [h, quaternionPartialWord_neg (Fin.tail s)]
    rfl

@[deprecated (since := "2026-11-18")] alias quaternionIterPartial_neg := quaternionPartialWord_neg

theorem quaternionPartialWord_comp_neg :
    ∀ {d : ℕ} (s : Fin d → Fin 4) (F : EuclideanPoint 4 → ℍ) (y : EuclideanPoint 4),
      quaternionPartialWord s (fun u => F (-u)) y = (-1 : ℝ) ^ d • quaternionPartialWord s F (-y)
  | 0, s, F, y => by simp [quaternionPartialWord]
  | d + 1, s, F, y => by
    change quaternionPartialWord (Fin.tail s) (quaternionPartial (s 0) fun u => F (-u)) y = _
    set G : EuclideanPoint 4 → ℍ := fun v => -quaternionPartial (s 0) F v with hG
    have h : quaternionPartial (s 0) (fun u => F (-u)) = fun u => G (-u) := funext fun u => by
      simp only [quaternionPartial]
      have := (ContinuousLinearEquiv.neg ℝ (M := EuclideanPoint 4)).comp_right_fderiv (f := F) (x := u)
      rw [show (fun u => F (-u)) = F ∘ (ContinuousLinearEquiv.neg ℝ (M := EuclideanPoint 4)) from rfl,
        this]
      simp [hG, quaternionPartial]
    rw [h, quaternionPartialWord_comp_neg (Fin.tail s) G, hG, quaternionPartialWord_neg, pow_succ]
    change _ = ((-1 : ℝ) ^ d * -1) • quaternionPartialWord (Fin.tail s) (quaternionPartial (s 0) F) (-y)
    rw [mul_neg_one, neg_smul, smul_neg]

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_comp_neg := quaternionPartialWord_comp_neg

/-! ## The kernel -/

theorem quaternionKernel_one_neg (y : EuclideanPoint 4) :
    quaternionKernel 1 (-y) = -quaternionKernel 1 y := by
  have hp : quaternionPoint (-y) = -quaternionPoint y := by
    ext <;> simp [quaternionPoint]
  have hn : euclideanNormSq (-y) = euclideanNormSq y := by simp [euclideanNormSq]
  simp [quaternionKernel, hp, hn]

/-- **`g₁ D = 0` off the origin**. -/
theorem quaternionRightDirac_quaternionKernel_one {x : EuclideanPoint 4} (hx : x ≠ 0) :
    quaternionRightDirac (quaternionKernel 1) x = 0 := by
  rw [quaternionKernel_succ_eq 0, quaternionRightDirac_quaternionCornerHom
    (differentiableAt_ckPolyFundamentalSolution 0 hx), ckPolyFundamentalSolution_zero,
    ckPointRightDirac_ckFundamentalSolution hx, map_zero]

/-- **The outer functions** `Q_s(x) = (−1)^{n+1} ∂ⁿg₁(x)/∂x_{s₁}⋯∂x_{sₙ}`, `s ∈ {1,2,3}ⁿ`. -/
def quaternionOuterFunction {n : ℕ} (s : Fin n → Fin 3) (x : EuclideanPoint 4) : ℍ :=
  (-1 : ℝ) ^ (n + 1) • quaternionPartialWord (Fin.succ ∘ s) (quaternionKernel 1) x

/-- The coefficients of `u ↦ g₁(u − x)` at `0`: `∂_s g₁(−x) = Q_s(x)`. -/
theorem quaternionPartialWord_quaternionKernel_one_sub {n : ℕ} (s : Fin n → Fin 3)
    (x : EuclideanPoint 4) :
    quaternionPartialWord (Fin.succ ∘ s) (fun u => quaternionKernel 1 (u - x)) 0 =
      quaternionOuterFunction s x := by
  rw [quaternionPartialWord_comp_sub, zero_sub]
  have h1 : quaternionKernel 1 = fun y => -quaternionKernel 1 (-y) :=
    funext fun y => by rw [quaternionKernel_one_neg, neg_neg]
  have h2 := congrArg (fun F => quaternionPartialWord (Fin.succ ∘ s) F x) h1
  rw [quaternionPartialWord_neg, quaternionPartialWord_comp_neg] at h2
  rw [quaternionOuterFunction, h2, smul_neg, smul_smul, ← pow_add,
    show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul]
  simp

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_quaternionKernel_one_sub :=
  quaternionPartialWord_quaternionKernel_one_sub

theorem analyticOnNhd_quaternionKernel_one_sub (x : EuclideanPoint 4) :
    AnalyticOnNhd ℝ (fun u => quaternionKernel 1 (u - x)) {u | u ≠ x} := fun u hu => by
  have h1 : AnalyticAt ℝ (fun v : EuclideanPoint 4 => v - x) u :=
    analyticAt_id.sub analyticAt_const
  exact AnalyticAt.comp (f := fun v => v - x) (x := u)
    (analyticOnNhd_quaternionKernel 1 (u - x) (sub_ne_zero.2 (show u ≠ x from hu))) h1

theorem quaternionDirac_quaternionKernel_one_sub (x : EuclideanPoint 4) :
    EqOn (quaternionDirac fun u => quaternionKernel 1 (u - x)) 0 {u | u ≠ x} := fun u hu => by
  have : quaternionDirac (fun u => quaternionKernel 1 (u - x)) u =
      quaternionDirac (quaternionKernel 1) (u - x) := by
    simp only [quaternionDirac, quaternionPartial]; rw [fderiv_comp_sub]
  rw [this, quaternionDirac_quaternionKernel_one (sub_ne_zero.2 hu)]; rfl

theorem quaternionRightDirac_quaternionKernel_one_sub (x : EuclideanPoint 4) :
    EqOn (quaternionRightDirac fun u => quaternionKernel 1 (u - x)) 0 {u | u ≠ x} := fun u hu => by
  have : quaternionRightDirac (fun u => quaternionKernel 1 (u - x)) u =
      quaternionRightDirac (quaternionKernel 1) (u - x) := by
    simp only [quaternionRightDirac, quaternionPartial]; rw [fderiv_comp_sub]
  rw [this, quaternionRightDirac_quaternionKernel_one (sub_ne_zero.2 hu)]; rfl

/-- **The Taylor terms of `u ↦ g₁(u − x)` at `0`**, `x ≠ 0`:
`Dⁿ_u g₁(· − x)(0)(u, …, u) = ∑_{s ∈ {1,2,3}ⁿ} Q_s(x) z_{s₁}(u) ⋯ z_{sₙ}(u)`. -/
theorem quaternionTaylorTerm_quaternionKernel_one_sub {x : EuclideanPoint 4} (hx : x ≠ 0) (n : ℕ)
    (u : EuclideanPoint 4) :
    quaternionTaylorTerm (fun u => quaternionKernel 1 (u - x)) 0 n u =
      ∑ s : Fin n → Fin 3, quaternionOuterFunction s x * fueterProduct s u := by
  set h : EuclideanPoint 4 → ℍ := fun u => quaternionKernel 1 (u - x)
  have hA := analyticOnNhd_quaternionKernel_one_sub x
  have h0 : (0 : EuclideanPoint 4) ∈ {u : EuclideanPoint 4 | u ≠ x} := fun h => hx h.symm
  have hF := factorial_smul_eq_sum_mul_fueterProduct n (contDiff_quaternionTaylorTerm h 0 n)
    (quaternionHomogeneous_quaternionTaylorTerm h 0 n)
    (quaternionRightDirac_quaternionTaylorTerm_eq_zero isOpen_ne hA
      (quaternionRightDirac_quaternionKernel_one_sub x) h0 n) u
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have := congrArg (fun q => (n.factorial : ℝ)⁻¹ • q) hF
  simp only [smul_smul, inv_mul_cancel₀ hfac, one_smul] at this
  rw [this, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [quaternionPartialWord_quaternionTaylorTerm hA h0, smul_mul_assoc, smul_smul,
    inv_mul_cancel₀ hfac, one_smul, quaternionPartialWord_quaternionKernel_one_sub]

/-- **The Cauchy kernel in Fueter's polynomials** [Bra76b, proof of Theorem 2.2 (ii)]: for
`0 < ρ < |x|`, on `|u| ≤ ρ`,
`g₁(u − x) = ∑ₙ (1/n!) ∑_{s ∈ {1,2,3}ⁿ} Q_s(x) z_{s₁}(u) ⋯ z_{sₙ}(u)`, the terms bounded by a summable
sequence. -/
theorem exists_hasSum_quaternionKernel_one_sub {x : EuclideanPoint 4} {ρ : ℝ} (hρ : 0 < ρ)
    (hρx : ρ < euclideanNorm x) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ u : EuclideanPoint 4, euclideanNorm u ≤ ρ →
      HasSum (fun n => (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3,
        quaternionOuterFunction s x * fueterProduct s u) (quaternionKernel 1 (u - x)) ∧
      ∀ n, ‖(n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3,
        quaternionOuterFunction s x * fueterProduct s u‖ ≤ C n := by
  set h : EuclideanPoint 4 → ℍ := fun u => quaternionKernel 1 (u - x)
  set U : Set (EuclideanPoint 4) := {u | u ≠ x}
  have hU : IsOpen U := isOpen_ne
  have hA : AnalyticOnNhd ℝ h U := analyticOnNhd_quaternionKernel_one_sub x
  have hDl : EqOn (quaternionDirac h) 0 U := quaternionDirac_quaternionKernel_one_sub x
  have hB : euclideanBall 0 (euclideanNorm x) ⊆ U := fun u hu hux => by
    have : euclideanNorm (u - 0) < euclideanNorm x := hu
    rw [sub_zero, hux] at this
    exact lt_irrefl _ this
  have hx0 : x ≠ 0 := fun h => by
    rw [h, show (0 : EuclideanPoint 4) = euclideanSpaceEquiv 4 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero] at hρx
    linarith
  have hc1 : ContDiffOn ℝ (1 : ℕ) h U := hA.contDiffOn_of_completeSpace
  obtain ⟨C, hC, hCb⟩ := exists_summable_norm_taylor_le hU hc1 hDl hρ hρx hB
  have hterm : ∀ n u, (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n h 0 (fun _ => u) =
      (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3, quaternionOuterFunction s x * fueterProduct s u :=
    fun n u => by rw [← quaternionTaylorTerm_quaternionKernel_one_sub hx0 n u]; rfl
  refine ⟨C, hC, fun u hu => ⟨?_, fun n => (hterm n u) ▸ hCb n u hu⟩⟩
  have hmem : u ∈ euclideanBall 0 (euclideanNorm x) := by
    change euclideanNorm (u - 0) < euclideanNorm x
    rw [sub_zero]; exact lt_of_le_of_lt hu hρx
  have := hasSum_taylor_of_euclideanBall_subset (k := 1) hU (by exact_mod_cast hc1) hDl hB hmem
  simp only [sub_zero] at this
  exact this.congr_fun fun n => (hterm n u).symm

end CliffordAnalysis
