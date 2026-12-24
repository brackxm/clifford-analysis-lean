/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Exponential

/-!
# Leibniz rules for the Dirac and Cauchy–Riemann operators

[PS11, (1)–(4)], at a point where the factors are differentiable:

* for a real function `φ`, `∂(φg) = (∂φ)g + φ ∂g` and `(φg)∂ = g(φ∂) + φ(g∂)`, for the Dirac
  operators of `ℝᵐ` (`smoothDirac_smul_apply`, `smoothRightDirac_smul_apply`) and for the
  Cauchy–Riemann operators `∂₀ + ∂ₓ` of `ℝ^{m+1}` (`smoothCKDirac_smul_apply`,
  `smoothCKRightDirac_smul_apply`), `∂φ` read as the operator on `φ 1`;
* `∂₀ + ∂ₓ` is additive at points of differentiability (`smoothCKDirac_add_apply`), and
  `∂₀ + D_r` only sees the germ (`smoothCKRightDirac_congr_of_eventuallyEq`);
* for a vector field `f = ∑ⱼ fⱼeⱼ`, `∂(fg) = (∂f)g − f(∂g) − 2∑ⱼ fⱼ∂ⱼg` and
  `(gf)∂ = g(f∂) − (g∂)f − 2∑ⱼ fⱼ∂ⱼg` (`smoothDirac_vector_mul_apply`,
  `smoothRightDirac_mul_vector_apply`), from `eⱼf = −feⱼ − 2fⱼ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

private theorem differentiableAt_smul_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → ℝ} {x : E} (hc : DifferentiableAt ℝ c x) :
    DifferentiableAt ℝ (fun y => 𝔈 m (c y • (1 : EuclideanCliffordAlgebra m))) x := by
  simp only [map_smul]
  exact hc.smul_const _

/-! ## On `ℝᵐ` -/

section Euclidean

variable {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}

/-- **The product rule for a real factor**: `∂(c g) = (∂c) g + c ∂g` at a point where `c` and `g`
are differentiable, `∂c` being the Dirac operator of `c 1`. -/
theorem smoothDirac_smul_apply {c : EuclideanPoint m → ℝ} (hc : DifferentiableAt ℝ c x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothDirac (fun y => c y • g y) x =
      smoothDirac (fun y => c y • (1 : EuclideanCliffordAlgebra m)) x * g x +
        c x • smoothDirac g x := by
  have e : (fun y => c y • g y) = fun y => (c y • (1 : EuclideanCliffordAlgebra m)) * g y := by
    funext y; rw [smul_one_mul]
  rw [e]
  unfold smoothDirac
  rw [Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_mul_apply i (differentiableAt_smul_one hc) hg, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_add, smul_one_mul, mul_assoc, mul_smul_comm]

/-- **The right product rule for a real factor**: `(c g)∂ = g (c∂) + c (g∂)`. -/
theorem smoothRightDirac_smul_apply {c : EuclideanPoint m → ℝ} (hc : DifferentiableAt ℝ c x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothRightDirac (fun y => c y • g y) x =
      g x * smoothRightDirac (fun y => c y • (1 : EuclideanCliffordAlgebra m)) x +
        c x • smoothRightDirac g x := by
  have e : (fun y => c y • g y) = fun y => g y * (c y • (1 : EuclideanCliffordAlgebra m)) := by
    funext y; rw [mul_smul_one]
  rw [e]
  unfold smoothRightDirac
  rw [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_mul_apply i hg (differentiableAt_smul_one hc), add_mul, mul_smul_one,
    smul_mul_assoc, mul_assoc, add_comm]

private theorem ι_mul_ι_left (w : EuclideanPoint m) (i : Fin m) :
    ιₘ (standardBasisVector i) * ιₘ w =
      (-2 * w i) • (1 : EuclideanCliffordAlgebra m) - ιₘ w * ιₘ (standardBasisVector i) := by
  rw [eq_sub_iff_add_eq, ι_standardBasisVector_mul_ι_add, Algebra.algebraMap_eq_smul_one]

private theorem ι_mul_ι_right (w : EuclideanPoint m) (i : Fin m) :
    ιₘ w * ιₘ (standardBasisVector i) =
      (-2 * w i) • (1 : EuclideanCliffordAlgebra m) - ιₘ (standardBasisVector i) * ιₘ w := by
  rw [eq_sub_iff_add_eq, add_comm, ι_standardBasisVector_mul_ι_add,
    Algebra.algebraMap_eq_smul_one]

/-- **[PS11, (3)]**: for a vector field `f = ∑ⱼ fⱼ eⱼ`,
`∂(f g) = (∂f) g − f (∂g) − 2 ∑ⱼ fⱼ ∂ⱼ g`. -/
theorem smoothDirac_vector_mul_apply {f : EuclideanPoint m → EuclideanPoint m}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothDirac (fun y => ιₘ (f y) * g y) x =
      smoothDirac (fun y => ιₘ (f y)) x * g x - ιₘ (f x) * smoothDirac g x -
        (2 : ℝ) • ∑ j, f x j • smoothPartial j g x := by
  have hu : DifferentiableAt ℝ (cliffordCoordinates fun y => ιₘ (f y)) x :=
    (ckVectorCoordCLM m).differentiableAt.comp x hf
  simp only [smoothDirac, smoothPartial_mul_apply _ hu hg, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, ← mul_assoc (ιₘ _) (ιₘ (f x)), ι_mul_ι_left]
  simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc]
  module

/-- **[PS11, (4)]**: for a vector field `f = ∑ⱼ fⱼ eⱼ`,
`(g f)∂ = g (f∂) − (g∂) f − 2 ∑ⱼ fⱼ ∂ⱼ g`. -/
theorem smoothRightDirac_mul_vector_apply {f : EuclideanPoint m → EuclideanPoint m}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothRightDirac (fun y => g y * ιₘ (f y)) x =
      g x * smoothRightDirac (fun y => ιₘ (f y)) x - smoothRightDirac g x * ιₘ (f x) -
        (2 : ℝ) • ∑ j, f x j • smoothPartial j g x := by
  have hu : DifferentiableAt ℝ (cliffordCoordinates fun y => ιₘ (f y)) x :=
    (ckVectorCoordCLM m).differentiableAt.comp x hf
  simp only [smoothRightDirac, smoothPartial_mul_apply _ hg hu, Finset.sum_mul,
    Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_mul, mul_assoc (smoothPartial i g x), ι_mul_ι_right]
  simp only [mul_sub, mul_smul_comm, mul_one, ← mul_assoc]
  module

end Euclidean

/-! ## On `ℝ^{m+1}` -/

section Paravector

variable {φ : ℝ × EuclideanPoint m → ℝ} {G : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
  {p : ℝ × EuclideanPoint m}

/-- `∂₀ + D_r` only sees the germ of its argument. -/
theorem smoothCKRightDirac_congr_of_eventuallyEq
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (h : F =ᶠ[nhds p] G) :
    smoothCKRightDirac F p = smoothCKRightDirac G p := by
  obtain ⟨t, x⟩ := p
  have hx : (fun y => F (t, y)) =ᶠ[nhds x] fun y => G (t, y) :=
    ((continuous_const.prodMk continuous_id).tendsto x).eventually h
  simp only [smoothCKRightDirac, smoothRightDirac]
  rw [smoothCKTimeDerivative_congr_of_eventuallyEq h]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by
    rw [smoothPartial_congr_of_eventuallyEq i hx])

/-- `∂₀ + ∂ₓ` is additive at a point where both functions are differentiable. -/
theorem smoothCKDirac_add_apply {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : DifferentiableAt ℝ (ckCoordinates F) p) (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKDirac (fun q => F q + G q) p = smoothCKDirac F p + smoothCKDirac G p := by
  have hc : ckCoordinates (fun q => F q + G q) = ckCoordinates F + ckCoordinates G := by
    funext q; simp [ckCoordinates]
  apply (𝔈 m).injective
  rw [map_add, euclideanCliffordCoordinateEquiv_smoothCKDirac (by rw [hc]; exact hF.add hG),
    euclideanCliffordCoordinateEquiv_smoothCKDirac hF,
    euclideanCliffordCoordinateEquiv_smoothCKDirac hG, hc, fderiv_add hF hG]
  simp only [add_apply, map_add, Finset.sum_add_distrib]
  abel

private theorem smoothCKTimeDerivative_smul_apply (hφ : DifferentiableAt ℝ φ p)
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKTimeDerivative (fun q => φ q • G q) p =
      fderiv ℝ φ p (1, 0) • G p + φ p • smoothCKTimeDerivative G p := by
  have hl : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : EuclideanPoint m)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h1 : HasDerivAt (fun t => φ (t, p.2)) (fderiv ℝ φ p (1, 0)) p.1 :=
    hφ.hasFDerivAt.comp_hasDerivAt p.1 hl
  have h2 : HasDerivAt (ckCoordinates G ∘ fun t : ℝ => (t, p.2))
      (fderiv ℝ (ckCoordinates G) p (1, 0)) p.1 := hG.hasFDerivAt.comp_hasDerivAt p.1 hl
  apply (𝔈 m).injective
  simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply, map_add, map_smul]
  funext s
  have e : (fun t => (φ (t, p.2) • 𝔈 m (G (t, p.2))) s) =
      fun t => φ (t, p.2) * ckCoordinates G (t, p.2) s := rfl
  have h3 := hasDerivAt_pi.1 h2 s
  simp only [Function.comp_def] at h3
  have h4 : HasDerivAt (fun t => φ (t, p.2) * ckCoordinates G (t, p.2) s) _ p.1 := h1.mul h3
  rw [e, h4.deriv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ckCoordinates] at h3 ⊢
  rw [h3.deriv]

private theorem smoothCKTimeDerivative_smul_one (hφ : DifferentiableAt ℝ φ p) :
    smoothCKTimeDerivative (fun q => φ q • (1 : EuclideanCliffordAlgebra m)) p =
      fderiv ℝ φ p (1, 0) • (1 : EuclideanCliffordAlgebra m) := by
  rw [smoothCKTimeDerivative_smul_apply hφ (differentiableAt_const _),
    show smoothCKTimeDerivative (fun _ => (1 : EuclideanCliffordAlgebra m)) p = 0 by
      simp only [smoothCKTimeDerivative, deriv_const]; exact (𝔈 m).symm.map_zero,
    smul_zero, add_zero]

private theorem differentiableAt_slice :
    DifferentiableAt ℝ (fun x : EuclideanPoint m => (p.1, x)) p.2 :=
  (differentiableAt_const _).prodMk differentiableAt_id

/-- **[PS11, (1)]**: for a real function `φ`, `∂ₓ(φ g) = (∂ₓφ) g + φ (∂ₓ g)`, `∂ₓ = ∂ₓ₀ + ∂_x⃗`. -/
theorem smoothCKDirac_smul_apply (hφ : DifferentiableAt ℝ φ p)
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKDirac (fun q => φ q • G q) p =
      smoothCKDirac (fun q => φ q • (1 : EuclideanCliffordAlgebra m)) p * G p +
        φ p • smoothCKDirac G p := by
  simp only [smoothCKDirac, smoothCKSpatialDirac]
  rw [smoothCKTimeDerivative_smul_apply hφ hG, smoothCKTimeDerivative_smul_one hφ,
    smoothDirac_smul_apply (c := fun x => φ (p.1, x)) (g := fun x => G (p.1, x))
      (DifferentiableAt.comp (g := φ) p.2 hφ differentiableAt_slice)
      (DifferentiableAt.comp (g := ckCoordinates G) p.2 hG differentiableAt_slice)]
  simp only [add_mul, smul_one_mul, smul_add]
  abel

/-- **[PS11, (2)]**: for a real function `φ`, `(φ g)∂_y = g (φ∂_y) + φ (g∂_y)`,
`∂_y = ∂_{y₀} + ∂_y⃗` acting on the right. -/
theorem smoothCKRightDirac_smul_apply (hφ : DifferentiableAt ℝ φ p)
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKRightDirac (fun q => φ q • G q) p =
      G p * smoothCKRightDirac (fun q => φ q • (1 : EuclideanCliffordAlgebra m)) p +
        φ p • smoothCKRightDirac G p := by
  simp only [smoothCKRightDirac]
  rw [smoothCKTimeDerivative_smul_apply hφ hG, smoothCKTimeDerivative_smul_one hφ,
    smoothRightDirac_smul_apply (c := fun x => φ (p.1, x)) (g := fun x => G (p.1, x))
      (DifferentiableAt.comp (g := φ) p.2 hφ differentiableAt_slice)
      (DifferentiableAt.comp (g := ckCoordinates G) p.2 hG differentiableAt_slice)]
  simp only [mul_add, mul_smul_one, smul_add]
  abel

end Paravector

end CliffordAnalysis
