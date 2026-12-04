/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordWaveletNormalization

/-!
# Clifford wavelets rotated by `Spin(m)` through the adjoint

The continuous family of [BS01b, §2.4] is built from the adjoint of the mother wavelet: for
`ψ : ℝᵐ → ℂ_m`, `a > 0`, `b ∈ ℝᵐ` and `s ∈ Spin(m)`,

`ψ^{a,b,s}(x) = a^{−m/2} ψ̄(s̄ (x − b) s / a) s̄`

(`cliffordSpinAdjointFamily`), so that the transform `T_ψ f(a, b, s) = ⟨ψ^{a,b,s}, f⟩
= a^{−m/2} ∫ s ψ(s̄ (x − b) s / a) f(x) dx` (`cliffordSpinAdjointTransform`) carries the rotation on
the left only.  It is the transform of `Transform/CliffordWaveletRotation.lean` for the mother wavelet
`ψ†` and the signal `s f` (`cliffordSpinAdjointTransform_eq`), and since `s̄ s = 1` the Parseval
formula of `Transform/CliffordWaveletRotationParseval.lean` carries over, with the admissibility
conditions

(i) `ψ̂(u)† ψ̂(u)` real valued, and (ii) `∫ |ψ̂(u)|²/|u|ᵐ du < ∞`

(`CliffordSpinAdjointAdmissible`): they are the conditions of [BS01, §4] for `ψ†`, since
`(ψ†)^(u) = ψ̂(−u)†` (`cliffordHat_cliffordDagger`).

## Main results

* `cliffordHat_cliffordSpinAdjointFamily` — `ψ̂^{a,b,s}(u) = e^{−i⟨u, b⟩} ψ̂^{a,0,s}(u)`,
  `ψ̂^{a,0,s}(u) = ψ̂^{a,0,1}(s̄us) s̄ = a^{m/2} (ψ̄)^(a s̄us) s̄`;
* `cliffordSpinAdjointTransform_eq_cliffordHat` — the transform in terms of the Fourier transform;
* `integral_integral_cliffordSpinAdjointTransform_pairing`, `cliffordSpinWaveletBracket_cliffordSpinAdjointTransform`
  — the Parseval formula `[F_ψ, G_ψ] = ⟨f, g⟩`, `m ≥ 2`;
* `lintegral_norm_sq_cliffordSpinAdjointTransform` — the isometry;
* `cliffordSpinAdjointTransform_reconstruction` — the reconstruction formula, weakly;
* `exists_not_ae_eq_cliffordSpinAdjointTransform` — the transform is not onto;
* `integral_cliffordHat_adjoint_chain` — the Clifford-valued admissibility constant
  `∫ (ψ̄)^(u) (ψ̄)^(u)†/|u|ᵐ du = ∫ ψ̂(u)† ψ̂(u)/|u|ᵐ du`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform Set
open scoped RealInnerProductSpace ENNReal

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)
local notation "Cl" => EuclideanCliffordAlgebra m

/-! ## The adjoint of a wavelet and its Fourier transform -/

/-- **`ψ†`** as a Schwartz function. -/
def cliffordDaggerSchwartz (ψ : 𝓢(E, V)) : 𝓢(E, V) :=
  postcompCLM (𝕜 := ℝ) (cliffordDaggerCLE m : V →L[ℝ] V) ψ

theorem cliffordDaggerSchwartz_apply (ψ : 𝓢(E, V)) (x : E) :
    cliffordDaggerSchwartz ψ x = cliffordDagger m (ψ x) := rfl

/-- **`(ψ†)^(u) = ψ̂(−u)†`**, in the source's Fourier transform. -/
theorem cliffordHat_cliffordDagger (ψ : E → V) (u : E) :
    cliffordHat (fun x => cliffordDagger m (ψ x)) u = cliffordDagger m (cliffordHat ψ (-u)) := by
  rw [cliffordHat, cliffordHat, cliffordDagger_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cliffordDagger_smul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
    inner_neg_right, Complex.ofReal_neg]
  congr 2
  ring

/-- `𝓕(ψ†)(ξ) = (𝓕ψ(−ξ))†`. -/
theorem fourier_cliffordDaggerSchwartz (ψ : 𝓢(E, V)) (ξ : E) :
    𝓕 (cliffordDaggerSchwartz ψ) ξ = cliffordDagger m (𝓕 ψ (-ξ)) := by
  rw [fourier_eq_cliffordHat, fourier_eq_cliffordHat, smul_neg]
  exact cliffordHat_cliffordDagger ψ _

/-- `λ† λ = r` forces `r = |λ|²`: a real `λ† λ` is automatically positive. -/
theorem eq_norm_sq_of_cliffordDagger_mul_self {v : V} {r : ℝ}
    (h : cliffordCoordMul (cliffordDagger m v) v = (r : ℂ) • cliffordC m 1) : r = ‖v‖ ^ 2 := by
  have h1 := congrArg (fun w : V => w ∅) h
  have h2 := cliffordPairingC_self_empty v
  rw [cliffordPairingC_apply] at h2
  simp only [PiLp.smul_apply, smul_eq_mul, cliffordC_one_empty, mul_one] at h1
  exact_mod_cast h1.symm.trans h2

/-- **The admissibility conditions** of [BS01b, §2.4], in mathlib's Fourier transform: (i)
`𝓕ψ(u)† 𝓕ψ(u)` is real valued; (ii) `|𝓕ψ(u)|²/|u|ᵐ` is integrable. -/
structure CliffordSpinAdjointAdmissible (ψ : 𝓢(E, V)) : Prop where
  real : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordDagger m (𝓕 ψ u)) (𝓕 ψ u) = (r : ℂ) • cliffordC m 1
  integrable : Integrable fun u : E => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ m

/-- The conditions for `ψ` are those of [BS01, §4] for `ψ†`. -/
theorem CliffordSpinAdjointAdmissible.dagger {ψ : 𝓢(E, V)} (hψ : CliffordSpinAdjointAdmissible ψ) :
    CliffordSpinAdmissible (cliffordDaggerSchwartz ψ) where
  real u := by
    obtain ⟨r, hr⟩ := hψ.real (-u)
    exact ⟨r, by rw [fourier_cliffordDaggerSchwartz, cliffordDagger_cliffordDagger, hr]⟩
  integrable := hψ.integrable.comp_neg.congr (Filter.Eventually.of_forall fun u => by
    simp only [fourier_cliffordDaggerSchwartz, norm_cliffordDagger, norm_neg])

/-- `C_{ψ†} = C_ψ`. -/
theorem cliffordSpinAdmissibility_cliffordDaggerSchwartz (ψ : 𝓢(E, V)) :
    cliffordSpinAdmissibility m (cliffordDaggerSchwartz ψ) = cliffordSpinAdmissibility m ψ := by
  rw [cliffordSpinAdmissibility, cliffordSpinAdmissibility, ← integral_neg_eq_self]
  simp only [fourier_cliffordDaggerSchwartz, norm_cliffordDagger, norm_neg, neg_neg]

/-- **(i) and (ii) in the source's Fourier transform** give the admissibility. -/
theorem cliffordSpinAdjointAdmissible_of_cliffordHat (ψ : 𝓢(E, V))
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) =
      (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) : CliffordSpinAdjointAdmissible ψ := by
  refine ⟨fun u => by rw [fourier_eq_cliffordHat]; exact hi _, ?_⟩
  have h := (hii.comp_smul (show (2 * π : ℝ) ≠ 0 by positivity)).const_mul ((2 * π) ^ m)
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [fourier_eq_cliffordHat, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), mul_pow]
  have h2 : (0 : ℝ) < (2 * π) ^ m := by positivity
  by_cases hu : ‖u‖ = 0
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [hu, zero_pow hm.ne']
  · field_simp
    ring

/-! ## Left multiplication by `s` -/

/-- `f ↦ s f`, `s ∈ Spin(m)`, an isometry of `ℂ_m`. -/
def cliffordSpinMulEquiv (s : Spin) : V ≃L[ℂ] V :=
  ContinuousLinearEquiv.equivOfInverse (cliffordMulC (s : Cl)) (cliffordMulC (star (s : Cl)))
    (fun v => by
      rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul, spinGroup.star_mul_self_of_mem s.2, cliffordMulC_one,
        ContinuousLinearMap.id_apply])
    (fun v => by
      rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul, spinGroup.mul_star_self_of_mem s.2, cliffordMulC_one,
        ContinuousLinearMap.id_apply])

theorem cliffordSpinMulEquiv_apply (s : Spin) (v : V) : cliffordSpinMulEquiv s v = cliffordMulC (s : Cl) v := rfl

/-- `s̄ (s v) = v`. -/
theorem cliffordMulC_star_cliffordMulC (s : Spin) (v : V) :
    cliffordMulC (star (s : Cl)) (cliffordMulC (s : Cl) v) = v :=
  (cliffordSpinMulEquiv s).symm_apply_apply v

theorem norm_cliffordMulC_spin (s : Spin) (v : V) : ‖cliffordMulC (s : Cl) v‖ = ‖v‖ :=
  norm_cliffordMulC_of_conj_mul (by rw [cliffordConj_eq_star]; exact spinGroup.star_mul_self_of_mem s.2) v

/-- `(s f)^ = s f̂`. -/
theorem cliffordHat_cliffordMulC (s : Spin) (F : E → V) (u : E) :
    cliffordHat (fun x => cliffordMulC (s : Cl) (F x)) u = cliffordMulC (s : Cl) (cliffordHat F u) := by
  rw [cliffordHat, cliffordHat, ← cliffordSpinMulEquiv_apply, ← (cliffordSpinMulEquiv s).integral_comp_comm]
  simp only [cliffordSpinMulEquiv_apply, map_smul]

/-- `s̄ (s v s̄) = v s̄`. -/
theorem cliffordMulC_star_cliffordSpinConj (s : Spin) (v : V) :
    cliffordMulC (star (s : Cl)) (cliffordSpinConj s v) = cliffordCoordMul v (cliffordC m (star (s : Cl))) := by
  rw [cliffordSpinConj_eq_cliffordCoordMul, ← cliffordCoordMul_cliffordC_left, ← cliffordCoordMul_assoc,
    ← cliffordCoordMul_assoc, cliffordCoordMul_cliffordC, spinGroup.star_mul_self_of_mem s.2,
    cliffordCoordMul_cliffordC_one_left]

/-- `⟨b λ, μ⟩ = ⟨λ, b̄ μ⟩`. -/
theorem cliffordPairingC_cliffordMulC (b : Cl) (x y : V) :
    cliffordPairingC m (cliffordMulC b x) y = cliffordPairingC m x (cliffordMulC (cliffordConj b) y) := by
  rw [cliffordPairingC_apply, cliffordPairingC_apply, ← cliffordCoordMul_cliffordC_left, cliffordDagger_mul,
    cliffordDagger_cliffordC, cliffordCoordMul_assoc, cliffordCoordMul_cliffordC_left]

/-- `⟨s λ, s μ⟩ = ⟨λ, μ⟩`. -/
theorem cliffordPairingC_cliffordMulC_spin (s : Spin) (x y : V) :
    cliffordPairingC m (cliffordMulC (s : Cl) x) (cliffordMulC (s : Cl) y) = cliffordPairingC m x y := by
  rw [cliffordPairingC_cliffordMulC, cliffordConj_eq_star, cliffordMulC_star_cliffordMulC]

/-- The signal `s f` as a Schwartz function. -/
def cliffordSpinMulSchwartz (s : Spin) (f : 𝓢(E, V)) : 𝓢(E, V) :=
  postcompCLM (𝕜 := ℂ) (cliffordMulC (s : Cl)) f

theorem cliffordSpinMulSchwartz_apply (s : Spin) (f : 𝓢(E, V)) (x : E) :
    cliffordSpinMulSchwartz s f x = cliffordMulC (s : Cl) (f x) := rfl

theorem fourier_cliffordSpinMulSchwartz (s : Spin) (f : 𝓢(E, V)) (ξ : E) :
    𝓕 (cliffordSpinMulSchwartz s f) ξ = cliffordMulC (s : Cl) (𝓕 f ξ) := by
  rw [fourier_eq_cliffordHat, fourier_eq_cliffordHat]
  exact cliffordHat_cliffordMulC s f _

/-! ## The family and the transform -/

/-- **The continuous family of wavelets** `ψ^{a,b,s}(x) = a^{−m/2} ψ̄(s̄ (x − b) s / a) s̄`. -/
def cliffordSpinAdjointFamily (ψ : E → V) (a : ℝ) (b : E) (s : Spin) (x : E) : V :=
  (a ^ (-(m : ℝ) / 2)) • cliffordCoordMul (cliffordDagger m (ψ (a⁻¹ • (spinSandwich s).symm (x - b))))
    (cliffordC m (star (s : Cl)))

/-- `ψ^{a,b,s} = s̄ (ψ†)^{a,b,s}`, the family of [BS01, §4] for `ψ†`. -/
theorem cliffordSpinAdjointFamily_eq (ψ : E → V) (a : ℝ) (b : E) (s : Spin) (x : E) :
    cliffordSpinAdjointFamily ψ a b s x =
      cliffordMulC (star (s : Cl)) (cliffordSpinWaveletFamily (fun y => cliffordDagger m (ψ y)) a b s x) := by
  rw [cliffordSpinAdjointFamily, cliffordSpinWaveletFamily_apply, ContinuousLinearMap.map_smul_of_tower,
    cliffordMulC_star_cliffordSpinConj]

/-- **The transform** `T_ψ f(a, b, s) = ⟨ψ^{a,b,s}, f⟩ = ∫ (ψ^{a,b,s}(x))† f(x) dx`. -/
def cliffordSpinAdjointTransform (ψ f : E → V) (a : ℝ) (b : E) (s : Spin) : V :=
  ∫ x, cliffordPairingC m (cliffordSpinAdjointFamily ψ a b s x) (f x)

/-- `T_ψ f(a, b, s) = a^{−m/2} ∫ s ψ(s̄ (x − b) s / a) f(x) dx`. -/
theorem cliffordSpinAdjointTransform_eq_integral (ψ f : E → V) (a : ℝ) (b : E) (s : Spin) :
    cliffordSpinAdjointTransform ψ f a b s = (a ^ (-(m : ℝ) / 2)) •
      ∫ x, cliffordCoordMul (cliffordMulC (s : Cl) (ψ (a⁻¹ • (spinSandwich s).symm (x - b)))) (f x) := by
  rw [cliffordSpinAdjointTransform, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cliffordSpinAdjointFamily, cliffordPairingC_apply, ← Complex.coe_smul, cliffordDagger_smul,
    Complex.conj_ofReal, cliffordCoordMul_smul_left, cliffordDagger_mul, cliffordDagger_cliffordDagger,
    cliffordDagger_cliffordC, cliffordConj_eq_star, star_star, cliffordCoordMul_cliffordC_left]

/-- **`T_ψ f(a, b, s)` is the transform of [BS01, §4] for the mother wavelet `ψ†` and the signal `s f`.** -/
theorem cliffordSpinAdjointTransform_eq_cliffordSpinWaveletTransform (ψ f : E → V) (a : ℝ) (b : E) (s : Spin) :
    cliffordSpinAdjointTransform ψ f a b s = cliffordSpinWaveletTransform (fun y => cliffordDagger m (ψ y))
      (fun x => cliffordMulC (s : Cl) (f x)) a b s := by
  rw [cliffordSpinAdjointTransform, cliffordSpinWaveletTransform_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [cliffordSpinAdjointFamily_eq, cliffordPairingC_cliffordMulC, cliffordConj_eq_star, star_star]

theorem cliffordSpinAdjointTransform_eq (ψ f : 𝓢(E, V)) (a : ℝ) (b : E) (s : Spin) :
    cliffordSpinAdjointTransform ψ f a b s =
      cliffordSpinWaveletTransform (cliffordDaggerSchwartz ψ) (cliffordSpinMulSchwartz s f) a b s :=
  cliffordSpinAdjointTransform_eq_cliffordSpinWaveletTransform ψ f a b s

/-! ## Fourier transforms -/

/-- `ψ̂^{a,b,s} = s̄ ((ψ†)^{a,b,s})^`. -/
theorem cliffordHat_cliffordSpinAdjointFamily_eq (ψ : E → V) (a : ℝ) (b : E) (s : Spin) (u : E) :
    cliffordHat (cliffordSpinAdjointFamily ψ a b s) u =
      cliffordMulC (star (s : Cl)) (cliffordHat (cliffordSpinWaveletFamily (fun y => cliffordDagger m (ψ y)) a b s) u) := by
  rw [show cliffordSpinAdjointFamily ψ a b s = fun x => cliffordMulC (star (s : Cl))
    (cliffordSpinWaveletFamily (fun y => cliffordDagger m (ψ y)) a b s x) from
      funext fun x => cliffordSpinAdjointFamily_eq ψ a b s x]
  have h := cliffordHat_cliffordMulC (star s) (cliffordSpinWaveletFamily (fun y => cliffordDagger m (ψ y)) a b s) u
  simpa only [spinGroup.coe_star] using h

/-- **The Fourier transform of the family**, for `a > 0`: `ψ̂^{a,b,s}(u) = e^{−i⟨u, b⟩} ψ̂^{a,0,s}(u)`,
`ψ̂^{a,0,s}(u) = ψ̂^{a,0,1}(s̄us) s̄`, `ψ̂^{a,0,1}(s̄us) s̄ = a^{m/2} (ψ̄)^(a s̄us) s̄`, and so
`ψ̂^{a,b,s}(u) = e^{−i⟨u, b⟩} a^{m/2} (ψ̄)^(a s̄us) s̄`. -/
theorem cliffordHat_cliffordSpinAdjointFamily (ψ : E → V) {a : ℝ} (ha : 0 < a) (b : E) (s : Spin) (u : E) :
    cliffordHat (cliffordSpinAdjointFamily ψ a b s) u =
        Complex.exp (-(Complex.I * ⟪u, b⟫)) • cliffordHat (cliffordSpinAdjointFamily ψ a 0 s) u ∧
      cliffordHat (cliffordSpinAdjointFamily ψ a 0 s) u =
        cliffordCoordMul (cliffordHat (cliffordSpinAdjointFamily ψ a 0 1) ((spinSandwich s).symm u))
          (cliffordC m (star (s : Cl))) ∧
      cliffordCoordMul (cliffordHat (cliffordSpinAdjointFamily ψ a 0 1) ((spinSandwich s).symm u))
          (cliffordC m (star (s : Cl))) =
        (a ^ ((m : ℝ) / 2)) • cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y))
          (a • (spinSandwich s).symm u)) (cliffordC m (star (s : Cl))) ∧
      cliffordHat (cliffordSpinAdjointFamily ψ a b s) u =
        Complex.exp (-(Complex.I * ⟪u, b⟫)) • ((a ^ ((m : ℝ) / 2)) • cliffordCoordMul
          (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u)) (cliffordC m (star (s : Cl)))) := by
  have hf : ∀ (t : Spin) (c v : E), cliffordHat (cliffordSpinAdjointFamily ψ a c t) v =
      cliffordMulC (star (t : Cl)) (cliffordHat (cliffordSpinWaveletFamily (fun y => cliffordDagger m (ψ y)) a c t) v) :=
    fun t c v => cliffordHat_cliffordSpinAdjointFamily_eq ψ a c t v
  have hB := cliffordHat_cliffordSpinWaveletFamily (fun y => cliffordDagger m (ψ y)) ha b s u
  have h1 : cliffordHat (cliffordSpinAdjointFamily ψ a 0 1) ((spinSandwich s).symm u) =
      cliffordHat (cliffordSpinWaveletFamily (fun y => cliffordDagger m (ψ y)) a 0 1) ((spinSandwich s).symm u) := by
    rw [hf, OneMemClass.coe_one, star_one, cliffordMulC_one, ContinuousLinearMap.id_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf, hf, hB.1, ContinuousLinearMap.map_smul]
  · rw [hf, hB.2.1, cliffordMulC_star_cliffordSpinConj, h1]
  · rw [h1, hB.2.2.1, cliffordCoordMul_real_smul_left]
  · rw [hf, hB.2.2.2, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul_of_tower,
      cliffordMulC_star_cliffordSpinConj]

/-- **The transform in terms of the Fourier transform**, for Schwartz `ψ`, `f` and `a > 0`:
`F_ψ(a, b, s) = (2π)^{−m} ⟨ψ̂^{a,b,s}, f̂⟩ = (2π)^{−m} ⟨a^{m/2} e^{−i⟨b, u⟩} (ψ̄)^(a s̄us) s̄, f̂⟩
= a^{m/2}/(2π)ᵐ s ((ψ̄)^(a s̄ · s)† f̂)^(−b)`. -/
theorem cliffordSpinAdjointTransform_eq_cliffordHat (ψ f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) (s : Spin) :
    cliffordSpinAdjointTransform ψ f a b s =
        (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m (cliffordHat (cliffordSpinAdjointFamily ψ a b s) u)
          (cliffordHat f u) ∧
      cliffordSpinAdjointTransform ψ f a b s =
        (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m ((a ^ ((m : ℝ) / 2)) • (Complex.exp (-(Complex.I * ⟪b, u⟫)) •
          cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u))
            (cliffordC m (star (s : Cl))))) (cliffordHat f u) ∧
      cliffordSpinAdjointTransform ψ f a b s =
        ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • cliffordMulC (s : Cl) (cliffordHat (fun u =>
          cliffordCoordMul (cliffordDagger m (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u)))
            (cliffordHat f u)) (-b)) := by
  have hB := cliffordSpinWaveletTransform_eq_cliffordHat (cliffordDaggerSchwartz ψ) (cliffordSpinMulSchwartz s f) ha b s
  have hd : (cliffordDaggerSchwartz ψ : E → V) = fun y => cliffordDagger m (ψ y) := rfl
  have hs : (cliffordSpinMulSchwartz s f : E → V) = fun x => cliffordMulC (s : Cl) (f x) := rfl
  rw [hd, hs, ← cliffordSpinAdjointTransform_eq_cliffordSpinWaveletTransform] at hB
  have hP : ∀ u, cliffordPairingC m (cliffordHat (cliffordSpinWaveletFamily (fun y => cliffordDagger m (ψ y)) a b s) u)
      (cliffordHat (fun x => cliffordMulC (s : Cl) (f x)) u) =
        cliffordPairingC m (cliffordHat (cliffordSpinAdjointFamily ψ a b s) u) (cliffordHat f u) := fun u => by
    rw [cliffordHat_cliffordMulC, cliffordHat_cliffordSpinAdjointFamily_eq, cliffordPairingC_cliffordMulC,
      cliffordConj_eq_star, star_star]
  have h1 : cliffordSpinAdjointTransform ψ f a b s =
      (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m (cliffordHat (cliffordSpinAdjointFamily ψ a b s) u)
        (cliffordHat f u) := by
    rw [hB.1]; simp_rw [hP]
  refine ⟨h1, h1.trans ?_, hB.2.2.trans ?_⟩
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [(cliffordHat_cliffordSpinAdjointFamily ψ ha b s u).2.2.2, real_inner_comm, smul_comm]
  · congr 1
    rw [← cliffordHat_cliffordMulC]
    congr 1
    funext u
    rw [cliffordHat_cliffordMulC, cliffordSpinConj_eq_cliffordCoordMul, ← cliffordCoordMul_cliffordC_left (s : Cl) (cliffordHat f u),
      cliffordCoordMul_assoc, ← cliffordCoordMul_assoc (cliffordC m (star (s : Cl))), cliffordCoordMul_cliffordC,
      spinGroup.star_mul_self_of_mem s.2, cliffordCoordMul_cliffordC_one_left, cliffordCoordMul_assoc,
      cliffordCoordMul_cliffordC_left]

/-! ## The Parseval formula -/

/-- **Plancherel in `b`**: for `a > 0` and `s ∈ Spin(m)`,
`a^{−(m+1)} ∫ (T_ψ f(a, b, s))† T_ψ g(a, b, s) db = ∫ k(s, a, ξ) (𝓕f(ξ))† 𝓕g(ξ) dξ`, with the kernel
`k(R, a, ξ) = a⁻¹ |𝓕ψ†(a R⁻¹ ξ)|²`. -/
theorem smul_integral_cliffordPairingC_cliffordSpinAdjointTransform {ψ : 𝓢(E, V)}
    (hψ : CliffordSpinAdjointAdmissible ψ) (f g : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (s : Spin) :
    ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC m (cliffordSpinAdjointTransform ψ f a b s)
        (cliffordSpinAdjointTransform ψ g a b s) =
      ∫ ξ, cliffordSpinKernel (cliffordDaggerSchwartz ψ) (spinRotation s) a ξ • cliffordPairingC m (𝓕 f ξ) (𝓕 g ξ) := by
  simp_rw [cliffordSpinAdjointTransform_eq]
  rw [smul_integral_cliffordPairingC_cliffordSpinWaveletTransform hψ.dagger _ _ ha s]
  simp_rw [fourier_cliffordSpinMulSchwartz, cliffordPairingC_cliffordMulC_spin]

/-- **The Parseval formula**, `a` outside `b`: for `m ≥ 2` and Schwartz `f`, `g`,
`∫_{Spin(m)} ∫₀^∞ (∫ (T_ψ f)† T_ψ g db) da/a^{m+1} ds = C_ψ ∫ f† g`. -/
theorem integral_cliffordSpinAdjointTransform_pairing (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hψ : CliffordSpinAdjointAdmissible ψ) (f g : 𝓢(E, V)) :
    ∫ s, (∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC m (cliffordSpinAdjointTransform ψ f a b s)
        (cliffordSpinAdjointTransform ψ g a b s)) ∂spinHaar m =
      cliffordSpinAdmissibility m ψ • ∫ x, cliffordPairingC m (f x) (g x) := by
  have h1 : ∀ s : Spin, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC m
      (cliffordSpinAdjointTransform ψ f a b s) (cliffordSpinAdjointTransform ψ g a b s) =
        ∫ a in Ioi (0 : ℝ), ∫ ξ, cliffordSpinKernel (cliffordDaggerSchwartz ψ) (spinRotation s) a ξ •
          cliffordPairingC m (𝓕 f ξ) (𝓕 g ξ) :=
    fun s => setIntegral_congr_fun measurableSet_Ioi fun a ha =>
      smul_integral_cliffordPairingC_cliffordSpinAdjointTransform hψ f g ha s
  simp_rw [h1]
  have hG : AEStronglyMeasurable (fun R : SpecialOrthogonal m =>
      ∫ a in Ioi (0 : ℝ), ∫ ξ, cliffordSpinKernel (cliffordDaggerSchwartz ψ) R a ξ •
        cliffordPairingC m (𝓕 f ξ) (𝓕 g ξ)) (rotationHaar m) :=
    (integrable_cliffordSpinKernel_smul hm hψ.dagger f g).integral_prod_left.aestronglyMeasurable.integral_prod_right'
  rw [integral_spinHaar_comp hG, integral_cliffordSpinKernel_smul hm hψ.dagger f g,
    cliffordSpinAdmissibility_cliffordDaggerSchwartz]

/-- **The `(a, b)`-norm of the transform for one rotation**:
`∫₀^∞ ∫ a^{−(m+1)} |T_ψ f(a, b, s)|² db da = ∫₀^∞ ∫ k(s, a, ξ) |𝓕f(ξ)|² dξ da`. -/
theorem lintegral_lintegral_norm_sq_cliffordSpinAdjointTransform {ψ : 𝓢(E, V)}
    (hψ : CliffordSpinAdjointAdmissible ψ) (f : 𝓢(E, V)) (s : Spin) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b, ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinAdjointTransform ψ f a b s‖ ^ 2) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordSpinKernel (cliffordDaggerSchwartz ψ) (spinRotation s) a ξ) *
        ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2) := by
  simp_rw [cliffordSpinAdjointTransform_eq]
  rw [lintegral_lintegral_norm_sq_cliffordSpinWaveletTransform hψ.dagger]
  simp_rw [fourier_cliffordSpinMulSchwartz, norm_cliffordMulC_spin]

/-- For almost every rotation the `(a, b)`-norm of the transform is finite. -/
theorem ae_lintegral_norm_sq_cliffordSpinAdjointTransform_lt_top (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hψ : CliffordSpinAdjointAdmissible ψ) (f : 𝓢(E, V)) :
    ∀ᵐ s ∂spinHaar m, ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b,
      ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinAdjointTransform ψ f a b s‖ ^ 2) < ∞ := by
  filter_upwards [ae_lintegral_norm_sq_cliffordSpinWaveletTransform_lt_top hm hψ.dagger f] with s hs
  rwa [lintegral_lintegral_norm_sq_cliffordSpinAdjointTransform hψ,
    ← lintegral_lintegral_norm_sq_cliffordSpinWaveletTransform hψ.dagger]

/-- **The Parseval formula in the source's order** [BS01b, §2.4]: for `m ≥ 2` and Schwartz `f`, `g`,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ (T_ψ f(a, b, s))† T_ψ g(a, b, s) da/a^{m+1} db ds = C_ψ ∫ f† g`. -/
theorem integral_integral_cliffordSpinAdjointTransform_pairing (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hψ : CliffordSpinAdjointAdmissible ψ) (f g : 𝓢(E, V)) :
    ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (cliffordSpinAdjointTransform ψ f a b s)
        (cliffordSpinAdjointTransform ψ g a b s)) ∂spinHaar m =
      cliffordSpinAdmissibility m ψ • ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [← integral_cliffordSpinAdjointTransform_pairing hm hψ f g]
  refine integral_congr_ae ?_
  filter_upwards [ae_lintegral_norm_sq_cliffordSpinAdjointTransform_lt_top hm hψ f,
    ae_lintegral_norm_sq_cliffordSpinAdjointTransform_lt_top hm hψ g] with s hsf hsg
  simp_rw [cliffordSpinAdjointTransform_eq] at hsf hsg ⊢
  have hF := integrable_smul_cliffordPairingC_of_integrable_norm_sq
    (integrable_inv_mul_norm_sq_cliffordSpinWaveletTransform hsf)
    (integrable_inv_mul_norm_sq_cliffordSpinWaveletTransform hsg)
  have h := integral_integral_swap (f := fun (a : ℝ) (b : E) => ((a ^ (m + 1))⁻¹ : ℝ) •
    cliffordPairingC m (cliffordWaveletTransform (cliffordSpinRotateSchwartz s (cliffordDaggerSchwartz ψ))
      (cliffordSpinMulSchwartz s f) a b)
      (cliffordWaveletTransform (cliffordSpinRotateSchwartz s (cliffordDaggerSchwartz ψ))
        (cliffordSpinMulSchwartz s g) a b)) hF
  simp only [cliffordSpinWaveletTransform]
  rw [show (cliffordSpinRotateSchwartz s (cliffordDaggerSchwartz ψ) : E → V) =
    cliffordSpinRotate s (cliffordDaggerSchwartz ψ) from rfl] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  rw [integral_smul]

/-- **The Parseval formula** `[F_ψ, G_ψ] = ⟨f, g⟩`, `m ≥ 2`, `C_ψ ≠ 0`. -/
theorem cliffordSpinWaveletBracket_cliffordSpinAdjointTransform (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hψ : CliffordSpinAdjointAdmissible ψ) (hC : cliffordSpinAdmissibility m ψ ≠ 0) (f g : 𝓢(E, V)) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinAdjointTransform ψ f)
      (cliffordSpinAdjointTransform ψ g) = ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [cliffordSpinWaveletBracket, integral_integral_cliffordSpinAdjointTransform_pairing hm hψ f g, smul_smul,
    inv_mul_cancel₀ hC, one_smul]

/-- **The isometry**: for `m ≥ 2` and a Schwartz signal,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ |T_ψ f(a, b, s)|² da/a^{m+1} db ds = C_ψ ∫ |f|²`. -/
theorem lintegral_norm_sq_cliffordSpinAdjointTransform (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hψ : CliffordSpinAdjointAdmissible ψ) (f : 𝓢(E, V)) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinAdjointTransform ψ f a b s‖ ^ 2)) ∂spinHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m ψ * ∫ x, ‖f x‖ ^ 2) := by
  have h1 : ∀ s : Spin, ∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
      ‖cliffordSpinAdjointTransform ψ f a b s‖ ^ 2) = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b, ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinAdjointTransform ψ f a b s‖ ^ 2) := fun s => by
    simp_rw [cliffordSpinAdjointTransform_eq]
    have hT := stronglyMeasurable_cliffordWaveletTransform (cliffordSpinRotateSchwartz s (cliffordDaggerSchwartz ψ))
      (cliffordSpinMulSchwartz s f).continuous.measurable
    have hM : Measurable fun p : E × ℝ => ENNReal.ofReal ((p.2 ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform (cliffordDaggerSchwartz ψ) (cliffordSpinMulSchwartz s f) p.2 p.1 s‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp (((measurable_snd.pow_const _).inv).mul
        ((hT.measurable.comp measurable_swap).norm.pow_const 2))
    exact lintegral_lintegral_swap hM.aemeasurable
  simp_rw [h1, lintegral_lintegral_norm_sq_cliffordSpinAdjointTransform hψ f]
  rw [lintegral_spinHaar_comp (measurable_lintegral_cliffordSpinKernel_mul _ f),
    lintegral_cliffordSpinKernel_mul hm hψ.dagger (w := fun ξ => ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2))
      (ENNReal.measurable_ofReal.comp ((𝓕 f).continuous.norm.pow 2).measurable),
    ← ofReal_integral_eq_lintegral_ofReal (((𝓕 f).memLp 2).integrable_norm_pow two_ne_zero)
      (Filter.Eventually.of_forall fun ξ => by positivity), integral_norm_sq_fourier,
    ← ENNReal.ofReal_mul (cliffordSpinAdmissibility_nonneg _), cliffordSpinAdmissibility_cliffordDaggerSchwartz]

/-- `(T_ψ g)† = ∫ g† ψ^{a,b,s}`. -/
theorem cliffordDagger_cliffordSpinAdjointTransform (ψ g : E → V) (a : ℝ) (b : E) (s : Spin) :
    cliffordDagger m (cliffordSpinAdjointTransform ψ g a b s) =
      ∫ x, cliffordCoordMul (cliffordDagger m (g x)) (cliffordSpinAdjointFamily ψ a b s x) := by
  rw [cliffordSpinAdjointTransform, cliffordDagger_integral]
  simp only [cliffordPairingC_apply, cliffordDagger_mul, cliffordDagger_cliffordDagger]

/-- **The reconstruction formula, weakly**: for Schwartz `f`, `g`, `m ≥ 2`, `C_ψ ≠ 0`,
`C_ψ^{−1} ∫∫∫ (∫ g† ψ^{a,b,s}) F_ψ(a, b, s) da/a^{m+1} db ds = ∫ g† f`, the pairing with `g` of
`f = C_ψ^{−1} ∫∫∫ ψ^{a,b,s} F_ψ(a, b, s) da/a^{m+1} db ds`. -/
theorem cliffordSpinAdjointTransform_reconstruction (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hψ : CliffordSpinAdjointAdmissible ψ) (hC : cliffordSpinAdmissibility m ψ ≠ 0) (f g : 𝓢(E, V)) :
    (cliffordSpinAdmissibility m ψ)⁻¹ • ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x)) (cliffordSpinAdjointFamily ψ a b s x))
          (cliffordSpinAdjointTransform ψ f a b s)) ∂spinHaar m =
      ∫ x, cliffordPairingC m (g x) (f x) := by
  simp_rw [← cliffordDagger_cliffordSpinAdjointTransform]
  exact cliffordSpinWaveletBracket_cliffordSpinAdjointTransform hm hψ hC g f

/-- **The transform is not onto** `L²(ℝ₊ × ℝᵐ × Spin(m), C^{−1} a^{−(m+1)} da db ds)`, `C > 0`, `m ≥ 1`:
the indicator of `[1, 2] × B̄(0, 1) × Spin(m)` is not, almost everywhere, the transform of any signal of
`L²(ℝᵐ; ℂ_m)`. -/
theorem exists_not_ae_eq_cliffordSpinAdjointTransform (hm : 0 < m) (ψ : 𝓢(E, V)) {C : ℝ} (hC : 0 < C) :
    ∃ G : Lp V 2 ((cliffordWaveletMeasure m C).prod (spinHaar m)), ∀ f : Lp V 2 (volume : Measure E),
      ¬ (fun p : (ℝ × E) × Spin => cliffordSpinAdjointTransform ψ f p.1.1 p.1.2 p.2) =ᵐ[(cliffordWaveletMeasure m C).prod
        (spinHaar m)] G := by
  set S : Set (ℝ × E) := Icc (1 : ℝ) 2 ×ˢ Metric.closedBall 0 1
  have hSm : MeasurableSet (S ×ˢ (univ : Set Spin)) :=
    (measurableSet_Icc.prod measurableSet_closedBall).prod MeasurableSet.univ
  have hfin : (cliffordWaveletMeasure m C).prod (spinHaar m) (S ×ˢ (univ : Set Spin)) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (cliffordWaveletMeasure_Icc_prod_closedBall_lt_top C).ne (measure_ne_top _ _)
  refine ⟨indicatorConstLp 2 hSm hfin (cliffordUnit ∅), fun f hf => ?_⟩
  have h1 : (fun p : (ℝ × E) × Spin => cliffordSpinAdjointTransform ψ f p.1.1 p.1.2 p.2) =ᵐ[(cliffordWaveletMeasure m C).prod
      (spinHaar m)] (S ×ˢ (univ : Set Spin)).indicator fun _ => cliffordUnit ∅ :=
    hf.trans (indicatorConstLp_coeFn (p := 2) (hs := hSm) (hμs := hfin) (c := cliffordUnit ∅))
  have h2 := QuasiMeasurePreserving.ae (Measure.measurePreserving_swap (μ := spinHaar m)
    (ν := cliffordWaveletMeasure m C)).quasiMeasurePreserving h1
  have h3 := Measure.ae_ae_of_ae_prod h2
  have : (ae (spinHaar m)).NeBot := ae_neBot.2 (spinHaar_ne_zero hm)
  obtain ⟨s, hs⟩ := h3.exists
  set F : Lp V 2 (volume : Measure E) := (cliffordMulC (s : Cl)).compLp f
  have hF : ∀ a b, cliffordSpinAdjointTransform ψ f a b s =
      cliffordWaveletTransform (cliffordSpinRotateSchwartz s (cliffordDaggerSchwartz ψ)) F a b := fun a b => by
    rw [cliffordSpinAdjointTransform_eq_cliffordSpinWaveletTransform]
    refine integral_congr_ae ?_
    filter_upwards [(cliffordMulC (s : Cl)).coeFn_compLp f] with x hx
    rw [hx]
    rfl
  refine not_ae_eq_indicator_cliffordWaveletTransform (cliffordSpinRotateSchwartz s (cliffordDaggerSchwartz ψ)) hC F ?_
  filter_upwards [hs] with p hp
  simp only [Prod.swap_prod_mk] at hp
  rw [← hF, hp]
  by_cases hpS : p ∈ S
  · rw [indicator_of_mem (mk_mem_prod hpS (mem_univ s)), indicator_of_mem hpS]
  · rw [indicator_of_notMem (fun h => hpS (mem_prod.1 h).1), indicator_of_notMem hpS]

/-! ## The admissibility constant -/

/-- **The admissibility constant, Clifford valued** [BS01b, §2.4], p. 8, the last four lines of the
chain: `∫ (ψ̄)^(u) (ψ̄)^(u)†/|u|ᵐ du = ∫ (ψ̄)^(u) ψ̂(−u)/|u|ᵐ du = ∫ ψ̂(−u)† ψ̂(−u)/|u|ᵐ du
= ∫ ψ̂(u)† ψ̂(u)/|u|ᵐ du`. -/
theorem integral_cliffordHat_adjoint_chain (ψ : E → V) :
    ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y)) u)
        (cliffordDagger m (cliffordHat (fun y => cliffordDagger m (ψ y)) u)) =
        ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y)) u) (cliffordHat ψ (-u)) ∧
      ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y)) u) (cliffordHat ψ (-u)) =
        ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordDagger m (cliffordHat ψ (-u))) (cliffordHat ψ (-u)) ∧
      ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordDagger m (cliffordHat ψ (-u))) (cliffordHat ψ (-u)) =
        ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) := by
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [cliffordHat_cliffordDagger, cliffordDagger_cliffordDagger]
  · simp_rw [cliffordHat_cliffordDagger]
  · rw [← integral_neg_eq_self]
    simp only [norm_neg, neg_neg]

/-- **A real admissibility constant**: under (i), `∫ ψ̂(u)† ψ̂(u)/|u|ᵐ du = ∫ |ψ̂(u)|²/|u|ᵐ du`. -/
theorem integral_cliffordDagger_cliffordHat_mul_eq (ψ : E → V)
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) =
      (r : ℂ) • cliffordC m 1) :
    ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) =
      ((∫ u, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m : ℝ) : ℂ) • cliffordC m 1 := by
  have h : ∀ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) =
      (‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) • cliffordC m 1 := fun u => by
    obtain ⟨r, hr⟩ := hi u
    rw [hr, eq_norm_sq_of_cliffordDagger_mul_self hr, Complex.coe_smul, smul_smul, div_eq_inv_mul]
  simp_rw [h]
  rw [integral_smul_const, Complex.coe_smul]

/-- Under (i) for `ψ`, `(ψ̄)^(v) (ψ̄)^(v)† = |(ψ̄)^(v)|²`, real: the integrand of `C_ψ` over `Spin(m)`. -/
theorem cliffordHat_cliffordDagger_mul_cliffordDagger (ψ : E → V)
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) =
      (r : ℂ) • cliffordC m 1) (v : E) :
    cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y)) v)
        (cliffordDagger m (cliffordHat (fun y => cliffordDagger m (ψ y)) v)) =
      ((‖cliffordHat (fun y => cliffordDagger m (ψ y)) v‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 := by
  obtain ⟨r, hr⟩ := hi (-v)
  rw [cliffordHat_cliffordDagger, cliffordDagger_cliffordDagger, hr, norm_cliffordDagger,
    eq_norm_sq_of_cliffordDagger_mul_self hr]

/-- **The Parseval chain, second line** [BS01b, §2.4], p. 7, under (i) and (ii), `m ≥ 2`, `C_ψ ≠ 0`:
`[F_ψ, G_ψ] = C_ψ^{−1} (2π)^{−m} ∫_{Spin(m)} ∫ ∫₀^∞ f̂(u)† (ψ̄)^(a s̄us) s̄ s (ψ̄)^(a s̄us)† ĝ(u) da/a du ds`. -/
theorem cliffordSpinWaveletBracket_cliffordSpinAdjointTransform_eq_integral (hm : 2 ≤ m) {ψ : 𝓢(E, V)}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) =
      (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (hC : cliffordSpinAdmissibility m ψ ≠ 0)
    (f g : 𝓢(E, V)) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinAdjointTransform ψ f)
        (cliffordSpinAdjointTransform ψ g) =
      ((cliffordSpinAdmissibility m ψ * (2 * π) ^ m)⁻¹ : ℝ) • ∫ s, (∫ u, ∫ a in Ioi (0 : ℝ), a⁻¹ •
        cliffordPairingC m (cliffordHat f u) (cliffordCoordMul (cliffordCoordMul (cliffordCoordMul (cliffordCoordMul
          (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u)) (cliffordC m (star (s : Cl))))
            (cliffordC m (s : Cl))) (cliffordDagger m (cliffordHat (fun y => cliffordDagger m (ψ y))
              (a • (spinSandwich s).symm u)))) (cliffordHat g u))) ∂spinHaar m := by
  have hψ := cliffordSpinAdjointAdmissible_of_cliffordHat ψ hi hii
  have hi' : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat (cliffordDaggerSchwartz ψ) u)
      (cliffordDagger m (cliffordHat (cliffordDaggerSchwartz ψ) u)) = (r : ℂ) • cliffordC m 1 :=
    fun u => ⟨_, cliffordHat_cliffordDagger_mul_cliffordDagger ψ hi u⟩
  have hii' : Integrable fun u : E => ‖cliffordHat (cliffordDaggerSchwartz ψ) u‖ ^ 2 / ‖u‖ ^ m :=
    hii.comp_neg.congr (Filter.Eventually.of_forall fun u => by
      dsimp only
      rw [show (cliffordDaggerSchwartz ψ : E → V) = fun y => cliffordDagger m (ψ y) from rfl,
        cliffordHat_cliffordDagger, norm_cliffordDagger, norm_neg])
  have hpt : ∀ (s : Spin) (v : E), cliffordCoordMul (cliffordCoordMul (cliffordCoordMul
      (cliffordHat (fun y => cliffordDagger m (ψ y)) v) (cliffordC m (star (s : Cl)))) (cliffordC m (s : Cl)))
        (cliffordDagger m (cliffordHat (fun y => cliffordDagger m (ψ y)) v)) =
      cliffordSpinConj s (cliffordCoordMul (cliffordHat (cliffordDaggerSchwartz ψ) v)
        (cliffordDagger m (cliffordHat (cliffordDaggerSchwartz ψ) v))) := fun s v => by
    rw [cliffordCoordMul_assoc (cliffordHat (fun y => cliffordDagger m (ψ y)) v) (cliffordC m (star (s : Cl))),
      cliffordCoordMul_cliffordC, spinGroup.star_mul_self_of_mem s.2, cliffordCoordMul_cliffordC_one_right]
    change _ = cliffordSpinConj s (cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y)) v)
      (cliffordDagger m (cliffordHat (fun y => cliffordDagger m (ψ y)) v)))
    rw [cliffordHat_cliffordDagger_mul_cliffordDagger ψ hi, map_smul, cliffordSpinConj_one]
  simp_rw [hpt]
  rw [integral_cliffordSpinConj_cliffordHat_pairing hm hi' hii' f g, cliffordSpinAdmissibility_cliffordDaggerSchwartz,
    cliffordSpinWaveletBracket_cliffordSpinAdjointTransform hm hψ hC f g, smul_smul, ← integral_cliffordPairingC_cliffordHat]
  congr 1
  field_simp

/-- **The Parseval chain, first line** [BS01b, §2.4], p. 7: with `X_f(a, s)(u) = (ψ̄)^(a s̄us)† f̂(u)`,
`[F_ψ, G_ψ] = C^{−1}(2π)^{−2m} ∫_{Spin(m)} ∫ ∫₀^∞ (s X̂_f(−b))† s X̂_g(−b) da/a db ds`. -/
theorem cliffordSpinWaveletBracket_cliffordSpinAdjointTransform_eq_cliffordHat (ψ f g : 𝓢(E, V)) (C : ℝ) :
    cliffordSpinWaveletBracket m C (cliffordSpinAdjointTransform ψ f) (cliffordSpinAdjointTransform ψ g) =
      C⁻¹ • ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), (((2 * π) ^ (2 * m))⁻¹ * a⁻¹ : ℝ) •
        cliffordPairingC m
          (cliffordMulC (s : Cl) (cliffordHat (fun u => cliffordCoordMul (cliffordDagger m
            (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u))) (cliffordHat f u)) (-b)))
          (cliffordMulC (s : Cl) (cliffordHat (fun u => cliffordCoordMul (cliffordDagger m
            (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u))) (cliffordHat g u)) (-b))))
        ∂spinHaar m := by
  rw [cliffordSpinWaveletBracket]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  have ha' : (0 : ℝ) < a := ha
  rw [(cliffordSpinAdjointTransform_eq_cliffordHat ψ f ha' b s).2.2,
    (cliffordSpinAdjointTransform_eq_cliffordHat ψ g ha' b s).2.2, cliffordPairingC_real_smul, smul_smul]
  congr 1
  have h1 : a ^ ((m : ℝ) / 2) * a ^ ((m : ℝ) / 2) = a ^ m := by
    rw [← Real.rpow_add ha', ← Real.rpow_natCast]; ring_nf
  have h2 : (2 * π) ^ (2 * m) = (2 * π) ^ m * (2 * π) ^ m := by ring
  rw [h2, pow_succ]
  field_simp
  rw [← h1]
  ring

/-- `C^{−1} ∫∫∫ ψ^{a,b,s}(x) F(a, b, s) da/a^{m+1} db ds = [ψ̄^{a,b,s}(x), F]`. -/
theorem cliffordSpinWaveletBracket_cliffordDagger_eq (C : ℝ) (Φ F : ℝ → E → Spin → V) :
    cliffordSpinWaveletBracket m C (fun a b s => cliffordDagger m (Φ a b s)) F =
      C⁻¹ • ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • cliffordCoordMul (Φ a b s) (F a b s)) ∂spinHaar m := by
  simp only [cliffordSpinWaveletBracket, cliffordPairingC_apply, cliffordDagger_cliffordDagger]

end CliffordAnalysis
