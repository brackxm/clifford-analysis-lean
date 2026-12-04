/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionFueterBasis

/-!
# Fueter's formula for right monogenic functions

The mirror of [Bra76a, §6] for `fD = ∂₀f + (∂₁f)i + (∂₂f)j + (∂₃f)k` (`quaternionRightDirac`): for `Q`
smooth, homogeneous of degree `n` and right monogenic,
`n! Q(x) = ∑_{s ∈ {1,2,3}ⁿ} ∂_s Q(x) z_{s₁}(x) ⋯ z_{sₙ}(x)` (`factorial_smul_eq_sum_mul_fueterProduct`),
the derivatives now on the left of Fueter's products; and the Taylor terms of a right monogenic
analytic function are right monogenic (`quaternionRightDirac_quaternionTaylorTerm_eq_zero`).

## The argument

Euler's identity with `∂₀Q = −∑ (∂_l Q) e_l` gives `n Q = ∑_l ∂_l Q z_l`
(`smul_eq_sum_mul_quaternionZ`); `D` on the right commutes with `∂_l`, and induction puts the
factors `z_l` on the right in reverse order (`fueterProductRev`); the symmetry of the derivatives
restores the order.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-! ## `D` on the right through the derivative -/

/-- `D` on the right as a linear map of the derivative: `Λ T = T e₀ + (T e₁)i + (T e₂)j + (T e₃)k`. -/
def quaternionRightDiracCLM : (EuclideanPoint 4 →L[ℝ] ℍ) →L[ℝ] ℍ :=
  ContinuousLinearMap.apply ℝ ℍ (standardBasisVector 0) +
    ((ContinuousLinearMap.mul ℝ ℍ).flip ⟨0, 1, 0, 0⟩).comp
      (ContinuousLinearMap.apply ℝ ℍ (standardBasisVector 1)) +
    ((ContinuousLinearMap.mul ℝ ℍ).flip ⟨0, 0, 1, 0⟩).comp
      (ContinuousLinearMap.apply ℝ ℍ (standardBasisVector 2)) +
    ((ContinuousLinearMap.mul ℝ ℍ).flip ⟨0, 0, 0, 1⟩).comp
      (ContinuousLinearMap.apply ℝ ℍ (standardBasisVector 3))

theorem quaternionRightDirac_eq_quaternionRightDiracCLM (g : EuclideanPoint 4 → ℍ)
    (y : EuclideanPoint 4) : quaternionRightDirac g y = quaternionRightDiracCLM (fderiv ℝ g y) := rfl

/-- **`T_{d+1}[g] D = (d + 1) T_d[gD]`**, `g` analytic at `a`. -/
theorem quaternionRightDirac_quaternionTaylorTerm_succ {g : EuclideanPoint 4 → ℍ}
    {a : EuclideanPoint 4} (hg : ContDiffAt ℝ ω g a) (d : ℕ) (h : EuclideanPoint 4) :
    quaternionRightDirac (quaternionTaylorTerm g a (d + 1)) h =
      ((d + 1 : ℕ) : ℝ) • quaternionTaylorTerm (quaternionRightDirac g) a d h := by
  have hF : fderiv ℝ (quaternionTaylorTerm g a (d + 1)) h =
      (d + 1) • iteratedFDeriv ℝ d (fderiv ℝ g) a (fun _ => h) :=
    ContinuousLinearMap.ext fun v => by
      rw [fderiv_quaternionTaylorTerm_succ hg d h v]; rfl
  have hD : quaternionRightDirac g = quaternionRightDiracCLM ∘ fderiv ℝ g :=
    funext fun y => quaternionRightDirac_eq_quaternionRightDiracCLM g y
  have h2 := congrArg (fun L => L (fun _ => h))
    (quaternionRightDiracCLM.iteratedFDeriv_comp_left (hg.fderiv_right (m := ω) (by simp)) (i := d)
      (by simp))
  rw [quaternionRightDirac_eq_quaternionRightDiracCLM, hF, map_nsmul, Nat.cast_smul_eq_nsmul,
    quaternionTaylorTerm, hD]
  exact congrArg _ h2.symm

/-- **The Taylor terms of a right monogenic analytic function are right monogenic.** -/
theorem quaternionRightDirac_quaternionTaylorTerm_eq_zero {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hg : AnalyticOnNhd ℝ g U)
    (hD : EqOn (quaternionRightDirac g) 0 U) {a : EuclideanPoint 4} (ha : a ∈ U) (n : ℕ)
    (h : EuclideanPoint 4) : quaternionRightDirac (quaternionTaylorTerm g a n) h = 0 := by
  rcases n with _ | d
  · have hc : quaternionTaylorTerm g a 0 = fun _ => g a :=
      funext fun h => quaternionTaylorTerm_zero g a h
    rw [hc]
    simp [quaternionRightDirac, quaternionPartial]
  · rw [quaternionRightDirac_quaternionTaylorTerm_succ (hg a ha).contDiffAt d h]
    have hz : quaternionRightDirac g =ᶠ[𝓝 a] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds ha) hD
    have := (hz.iteratedFDeriv ℝ d).eq_of_nhds
    simp only [quaternionTaylorTerm, this, iteratedFDeriv_fun_zero]
    simp

/-! ## Fueter's formula on the right -/

/-- `∂ₐ(f c + g) = (∂ₐf) c + ∂ₐg`, for differentiable `f`, `g`. -/
theorem quaternionPartial_mul_const_add {f g : EuclideanPoint 4 → ℍ} {x : EuclideanPoint 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (c : ℍ) (a : Fin 4) :
    quaternionPartial a (fun y => f y * c + g y) x =
      quaternionPartial a f x * c + quaternionPartial a g x := by
  have h : HasFDerivAt (fun y => f y * c + g y)
      (((ContinuousLinearMap.mul ℝ ℍ).flip c).comp (fderiv ℝ f x) + fderiv ℝ g x) x :=
    (((ContinuousLinearMap.mul ℝ ℍ).flip c).hasFDerivAt.comp x hf.hasFDerivAt).add hg.hasFDerivAt
  simp only [quaternionPartial]
  rw [h.fderiv]
  rfl

/-- **`D` on the right commutes with `∂_α`** on smooth functions. -/
theorem quaternionRightDirac_quaternionPartial {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q)
    (α : Fin 4) (x : EuclideanPoint 4) :
    quaternionRightDirac (quaternionPartial α Q) x =
      quaternionPartial α (quaternionRightDirac Q) x := by
  have hd : ∀ b y, DifferentiableAt ℝ (quaternionPartial b Q) y := fun b y =>
    ((contDiff_quaternionPartial hQ b).differentiable (by simp)) y
  have h0 : DifferentiableAt ℝ (fun _ : EuclideanPoint 4 => (0 : ℍ)) x := differentiableAt_const _
  have hD : quaternionRightDirac Q = fun y => quaternionPartial 0 Q y * 1 +
      (quaternionPartial 1 Q y * ⟨0, 1, 0, 0⟩ + (quaternionPartial 2 Q y * ⟨0, 0, 1, 0⟩ +
        (quaternionPartial 3 Q y * ⟨0, 0, 0, 1⟩ + 0))) := by
    funext y; simp only [quaternionRightDirac]; noncomm_ring
  have h3 : DifferentiableAt ℝ (fun y => quaternionPartial 3 Q y * (⟨0, 0, 0, 1⟩ : ℍ) + 0) x :=
    ((hd 3 x).mul_const _).add h0
  have h2 : DifferentiableAt ℝ (fun y => quaternionPartial 2 Q y * (⟨0, 0, 1, 0⟩ : ℍ) +
      (quaternionPartial 3 Q y * ⟨0, 0, 0, 1⟩ + 0)) x := ((hd 2 x).mul_const _).add h3
  have h1 : DifferentiableAt ℝ (fun y => quaternionPartial 1 Q y * (⟨0, 1, 0, 0⟩ : ℍ) +
      (quaternionPartial 2 Q y * ⟨0, 0, 1, 0⟩ +
        (quaternionPartial 3 Q y * ⟨0, 0, 0, 1⟩ + 0))) x := ((hd 1 x).mul_const _).add h2
  rw [hD, quaternionPartial_mul_const_add (hd 0 x) h1, quaternionPartial_mul_const_add (hd 1 x) h2,
    quaternionPartial_mul_const_add (hd 2 x) h3, quaternionPartial_mul_const_add (hd 3 x) h0]
  have hs := (hQ.contDiffAt (x := x)).isSymmSndFDerivAt (n := ∞) (by simp)
  simp only [quaternionRightDirac, quaternionPartial_quaternionPartial hQ, hs (standardBasisVector α),
    mul_one]
  rw [show quaternionPartial α (fun _ => (0 : ℍ)) x = 0 by
    simp [CliffordAnalysis.quaternionPartial]]
  simp only [add_zero, add_assoc]

/-- **`n Q = ∑_l ∂_l Q z_l`** for `Q` smooth, homogeneous of degree `n` and right monogenic. -/
theorem smul_eq_sum_mul_quaternionZ {n : ℕ} {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q)
    (hh : QuaternionHomogeneous n Q) (hD : ∀ x, quaternionRightDirac Q x = 0) (x : EuclideanPoint 4) :
    (n : ℝ) • Q x = ∑ l : Fin 3, quaternionPartial l.succ Q x * quaternionZ l x := by
  rw [← sum_smul_quaternionPartial_eq (hQ.differentiable (by simp)) hh x]
  have h0 : quaternionPartial 0 Q x = -(quaternionPartial 1 Q x * ⟨0, 1, 0, 0⟩ +
      quaternionPartial 2 Q x * ⟨0, 0, 1, 0⟩ + quaternionPartial 3 Q x * ⟨0, 0, 0, 1⟩) := by
    have := hD x
    simp only [quaternionRightDirac] at this
    rw [eq_neg_iff_add_eq_zero, ← this]
    abel
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, quaternionZ, quaternionImagUnit, mul_sub,
    Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, mul_smul_comm, h0]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [show (Fin.succ 2 : Fin 4) = 3 from rfl]
  module

/-- Fueter's product in reverse order, `z_{sₙ}(x) ⋯ z_{s₁}(x)`. -/
def fueterProductRev {n : ℕ} (s : Fin n → Fin 3) (x : EuclideanPoint 4) : ℍ :=
  (List.ofFn fun i => quaternionZ (s i) x).reverse.prod

theorem fueterProductRev_cons {n : ℕ} (i : Fin 3) (s : Fin n → Fin 3) (x : EuclideanPoint 4) :
    fueterProductRev (Fin.cons i s : Fin (n + 1) → Fin 3) x = fueterProductRev s x * quaternionZ i x := by
  simp [fueterProductRev, List.ofFn_succ]

theorem list_ofFn_reverse {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_reverse, List.getElem_ofFn, Function.comp_apply, List.length_ofFn]
  congr 1
  ext
  simp only [List.length_ofFn] at h2
  simp [Fin.rev]
  omega

theorem fueterProductRev_eq {n : ℕ} (s : Fin n → Fin 3) (x : EuclideanPoint 4) :
    fueterProductRev s x = fueterProduct (s ∘ Fin.rev) x := by
  simp only [fueterProductRev, fueterProduct, list_ofFn_reverse]
  rfl

/-- **Fueter's formula on the right**, reversed: for `Q` smooth, homogeneous of degree `n` and right
monogenic, `n! Q(x) = ∑_s ∂_{sₙ} ⋯ ∂_{s₁} Q(x) z_{sₙ}(x) ⋯ z_{s₁}(x)`. -/
theorem factorial_smul_eq_sum_mul_fueterProductRev (n : ℕ) {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q) (hD : ∀ x, quaternionRightDirac Q x = 0)
    (x : EuclideanPoint 4) :
    (n.factorial : ℝ) • Q x =
      ∑ s : Fin n → Fin 3, quaternionPartialWord (Fin.succ ∘ s) Q x * fueterProductRev s x := by
  induction n generalizing Q with
  | zero => simp [fueterProductRev, quaternionPartialWord]
  | succ n ih =>
    have hPs : ∀ l : Fin 3, ContDiff ℝ ∞ (quaternionPartial l.succ Q) := fun l =>
      contDiff_quaternionPartial hQ _
    have hPh : ∀ l : Fin 3, QuaternionHomogeneous n (quaternionPartial l.succ Q) := fun l => by
      simpa using quaternionHomogeneous_quaternionPartial hQ hh l.succ
    have hPD : ∀ l : Fin 3, ∀ y, quaternionRightDirac (quaternionPartial l.succ Q) y = 0 :=
      fun l y => by
        rw [quaternionRightDirac_quaternionPartial hQ]
        have : quaternionRightDirac Q = fun _ => 0 := funext hD
        rw [this]
        simp [CliffordAnalysis.quaternionPartial]
    calc ((n + 1).factorial : ℝ) • Q x
        = (n.factorial : ℝ) • (((n + 1 : ℕ) : ℝ) • Q x) := by
          rw [smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm]
      _ = ∑ l : Fin 3, ((n.factorial : ℝ) • quaternionPartial l.succ Q x) * quaternionZ l x := by
          rw [smul_eq_sum_mul_quaternionZ hQ hh hD x, Finset.smul_sum]
          simp only [smul_mul_assoc]
      _ = ∑ l : Fin 3, ∑ s : Fin n → Fin 3,
            quaternionPartialWord (Fin.succ ∘ (Fin.cons l s : Fin (n + 1) → Fin 3)) Q x *
              fueterProductRev (Fin.cons l s : Fin (n + 1) → Fin 3) x := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [ih (hPs l) (hPh l) (hPD l), Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [fueterProductRev_cons, mul_assoc]
          rfl
      _ = ∑ s : Fin (n + 1) → Fin 3,
            quaternionPartialWord (Fin.succ ∘ s) Q x * fueterProductRev s x := by
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ fun p => rfl

/-- **Fueter's formula on the right** [Bra76a, §6, mirrored]: for `Q` smooth, homogeneous of degree
`n` and right monogenic, `n! Q(x) = ∑_{s ∈ {1,2,3}ⁿ} ∂_s Q(x) z_{s₁}(x) ⋯ z_{sₙ}(x)`. -/
theorem factorial_smul_eq_sum_mul_fueterProduct (n : ℕ) {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q) (hD : ∀ x, quaternionRightDirac Q x = 0)
    (x : EuclideanPoint 4) :
    (n.factorial : ℝ) • Q x =
      ∑ s : Fin n → Fin 3, quaternionPartialWord (Fin.succ ∘ s) Q x * fueterProduct s x := by
  rw [factorial_smul_eq_sum_mul_fueterProductRev n hQ hh hD x]
  refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)) _ _ fun s => ?_
  have he : (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 3))) s = s ∘ Fin.rev := by
    funext i; simp [Equiv.arrowCongr_apply, Fin.revPerm]
  rw [he, fueterProductRev_eq]
  congr 1
  rw [show Fin.succ ∘ (s ∘ Fin.rev) = (Fin.succ ∘ s) ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin n)) from rfl,
    quaternionPartialWord_comp_perm hQ]

end CliffordAnalysis
