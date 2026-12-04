/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteHeat
public import CliffordAnalysis.Smooth.ZonalMonogenic
public import ClassicalAnalysis.Fourier.RadialTypeFourier

/-!
# The Clifford–Hermite transform of vector signals, and the Gaussian window

[BS00, §§2.5–3.1]:

* `cliffordWaveletTransform_cliffordHermiteWaveletC_eq` — the second form of the transform,
  `F_n(a, b) = a^{−m/2} ∫ e^{−|x − b|²/(2a²)} H̄_n((x − b)/a) f(x) dx`;
* `integrable_cliffordHermiteWaveletC`, `memLp_two_cliffordHermiteWaveletC` — `ψ_n ∈ L¹ ∩ L²`;
* `cliffordConj_ι_mul_ι` — `\overline{y} f = ⟨y, f⟩ − y ∧ f` for vectors, and the splitting of the
  transform of odd order of a vector signal into a scalar and a bivector part
  (`cliffordIntegral_odd_vector_split`);
* `cliffordHat_vector` — the Fourier transform of a vector signal is a vector;
* `cliffordHat_radialType` — the Fourier transform of a function of radial type
  `A(|x|) + x B(|x|)` is of radial type (from `exists_radialType_hat`);
* `not_integrable_gaussian_admissibility` — the Gaussian `h` is not admissible:
  `|ĥ(u)|²/|u|ᵐ = e^{−|u|²}/|u|ᵐ` is not integrable.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- `ψ_n ∈ L¹`, in the coordinates of `ℂ_m`. -/
theorem integrable_cliffordHermiteWaveletC (n : ℕ) : Integrable (cliffordHermiteWaveletC m n) :=
  (cliffordHermiteWaveletC m n).integrable

/-- `ψ_n ∈ L²`, in the coordinates of `ℂ_m`. -/
theorem memLp_two_cliffordHermiteWaveletC (n : ℕ) : MemLp (cliffordHermiteWaveletC m n) 2 :=
  (cliffordHermiteWaveletC m n).memLp 2

/-- **The second form of the Clifford–Hermite transform** [BS00, §2.5]:
`F_n(a, b) = a^{−m/2} ∫ e^{−|x − b|²/(2a²)} H̄_n((x − b)/a) f(x) dx`, `H̄_n` the conjugate. -/
theorem cliffordWaveletTransform_cliffordHermiteWaveletC_eq (n : ℕ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (a : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b =
      (a ^ (-(m : ℝ) / 2)) • ∫ x, Real.exp (-‖x - b‖ ^ 2 / (2 * a ^ 2)) •
        cliffordCoordMul (cliffordC m (cliffordConj (cliffordHermiteRadial m 0 n (WithLp.ofLp (a⁻¹ • (x - b))))))
          (f x) := by
  rw [cliffordWaveletTransform, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  simp only [cliffordWaveletFamily, cliffordHermiteWaveletC_apply, cliffordHermiteWavelet, cliffordPairingC_apply,
    map_smul, cliffordDagger_cliffordC, cliffordCoordMul_real_smul_left, smul_smul]
  congr 1
  rw [← norm_sq_eq_euclideanNormSq_ofLp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
  ring_nf

/-- `ȳ f = ⟨y, f⟩ − y ∧ f` for vectors `y`, `f`. -/
theorem cliffordConj_ι_mul_ι (y f : EuclideanPoint m) :
    cliffordConj (ιₘ y) * ιₘ f = (y ⬝ᵥ f) • (1 : EuclideanCliffordAlgebra m) - wedgeBivector y f := by
  rw [cliffordConj_ι, neg_mul, ι_mul_ι_eq_wedgeBivector, Algebra.algebraMap_eq_smul_one]
  abel

/-- **The splitting of the Clifford–Hermite transform of odd order of a vector signal** [BS00, §2.6]:
with `ψ_{2N+1}^{a,b}(x) = ψ̃(x) (x − b)/a`, `ψ̃` real,
`∫ \overline{ψ_{2N+1}^{a,b}}(x) f(x) dx = ∫ ψ̃(x) \overline{(x − b)/a} f(x) dx
 = ∫ ψ̃(x) ⟨(x − b)/a, f(x)⟩ dx − ∫ ψ̃(x) (x − b)/a ∧ f(x) dx`, the first term scalar and the second a
bivector, whenever both are integrable. -/
theorem cliffordIntegral_odd_vector_split (ψt : EuclideanPoint m → ℝ) (y f : EuclideanPoint m → EuclideanPoint m)
    (h0 : Integrable fun x => euclideanCliffordCoordinateEquiv m ((ψt x * (y x ⬝ᵥ f x)) • (1 : EuclideanCliffordAlgebra m)))
    (h2 : Integrable fun x => euclideanCliffordCoordinateEquiv m (ψt x • wedgeBivector (y x) (f x))) :
    cliffordIntegral (fun x => cliffordConj (ψt x • ιₘ (y x)) * ιₘ (f x)) =
        cliffordIntegral (fun x => ψt x • (cliffordConj (ιₘ (y x)) * ιₘ (f x))) ∧
      cliffordIntegral (fun x => cliffordConj (ψt x • ιₘ (y x)) * ιₘ (f x)) =
        (∫ x, ψt x * (y x ⬝ᵥ f x)) • (1 : EuclideanCliffordAlgebra m) -
          cliffordIntegral (fun x => ψt x • wedgeBivector (y x) (f x)) := by
  have hpt : ∀ x, cliffordConj (ψt x • ιₘ (y x)) * ιₘ (f x) = ψt x • (cliffordConj (ιₘ (y x)) * ιₘ (f x)) :=
    fun x => by rw [map_smul, smul_mul_assoc]
  refine ⟨by simp only [hpt], ?_⟩
  simp only [hpt, cliffordConj_ι_mul_ι, smul_sub, smul_smul]
  have hA : cliffordIntegral (fun x => (ψt x * (y x ⬝ᵥ f x)) • (1 : EuclideanCliffordAlgebra m)) =
      (∫ x, ψt x * (y x ⬝ᵥ f x)) • 1 := cliffordIntegral_smul_const _ 1
  rw [← hA, cliffordIntegral, cliffordIntegral, cliffordIntegral, ← map_sub, ← integral_sub h0 h2]
  simp only [map_sub]

/-- **The Gaussian window is not admissible** [BS00, §3.1]: `ψ₀ = e^{−|x|²/2}` has
`|ψ̂₀(u)|²/|u|ᵐ = (2π)ᵐ e^{−|u|²}/|u|ᵐ`, not integrable near `u = 0`; so neither is
`h = (2π)^{−m/2} ψ₀`. -/
theorem not_integrable_gaussian_admissibility (hm : 0 < m) :
    ¬ Integrable fun u : EuclideanSpace ℝ (Fin m) => ‖cliffordHermiteWaveletFourier m 0 u‖ ^ 2 / ‖u‖ ^ m := by
  intro h
  rw [admissibility_integrand_eq hm] at h
  have h' := (measurePreserving_euclideanSpaceEquiv.integrable_comp_emb
    (euclideanSpaceEquiv m).toHomeomorph.measurableEmbedding
    (g := fun x : EuclideanPoint m => admissibilityProfile m 0 (euclideanNorm x))).1 h
  rw [integrable_radial_iff hm] at h'
  have hI : IntegrableOn (fun r : ℝ => r⁻¹) (Set.Ioc 0 1) := by
    refine ((h'.mono_set Set.Ioc_subset_Ioi_self).const_mul (Real.exp 1 * ((2 * π) ^ m)⁻¹)).mono'
      measurable_inv.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
    have hr0 : 0 < r := hr.1
    have hr1 : r ≤ 1 := hr.2
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0), admissibilityProfile, smul_eq_mul]
    have he : Real.exp (-1) ≤ Real.exp (-r ^ 2) := by
      rw [Real.exp_le_exp]; nlinarith
    have h2 : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    have hval : r ^ (m - 1) * (((2 * π) ^ ((m : ℝ) / 2) * Real.exp (-r ^ 2 / 2) * r ^ 0) ^ 2 / r ^ m) =
        (2 * π) ^ m * Real.exp (-r ^ 2) * r⁻¹ := by
      rw [pow_zero, mul_one, mul_pow, h2, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-r ^ 2 / 2) = -r ^ 2 by
        push_cast; ring]
      rw [show r ^ m = r ^ (m - 1) * r by rw [← pow_succ, Nat.sub_add_cancel hm]]
      field_simp
    rw [hval]
    have he1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    calc r⁻¹ = Real.exp 1 * ((2 * π) ^ m)⁻¹ * ((2 * π) ^ m * Real.exp (-1) * r⁻¹) := by
          field_simp
          exact he1.symm
      _ ≤ _ := by gcongr
  have hii : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hI
  rcases intervalIntegrable_inv_iff.1 hii with h0 | h0
  · exact zero_ne_one h0
  · exact h0 (Set.left_mem_uIcc)

/-- **The Fourier transform of a vector signal is a vector** [BS00, §2.6]: for
`f = ∑ⱼ eⱼ fⱼ` with integrable scalar `fⱼ`, `f̂ = ∑ⱼ eⱼ f̂ⱼ`. -/
theorem cliffordHat_vector (f : Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (hf : ∀ j, Integrable (f j))
    (u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (fun x => ∑ j, ((f j x : ℝ) : ℂ) • cliffordC m (euclideanCliffordGenerator j)) u =
      ∑ j, (∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) * f j x) • cliffordC m (euclideanCliffordGenerator j) := by
  have hint : ∀ j, Integrable fun x : EuclideanSpace ℝ (Fin m) => Complex.exp (-(Complex.I * ⟪x, u⟫)) * f j x :=
    fun j => (hf j).norm.mono' (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m) =>
      Complex.exp (-(Complex.I * ⟪x, u⟫)))).aestronglyMeasurable.mul (hf j).ofReal.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, show -(Complex.I * ⟪x, u⟫) = ((-⟪x, u⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  rw [cliffordHat]
  simp only [Finset.smul_sum, smul_smul]
  rw [integral_finsetSum _ fun j _ => (hint j).smul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_const]

/-- **The Fourier transform of a function of radial type is of radial type** [BS00, §2.2]:
for `ψ(x) = A(|x|) + x B(|x|)` with `A(|·|)` and `x B(|x|)` integrable,
`ψ̂(u) = A'(|u|) + u B'(|u|)`. -/
theorem cliffordHat_radialType (hm : 0 < m) (A B : ℝ → ℂ)
    (hA : Integrable fun x : EuclideanSpace ℝ (Fin m) => A ‖x‖)
    (hB : ∀ w : EuclideanSpace ℝ (Fin m), Integrable fun x : EuclideanSpace ℝ (Fin m) => B ‖x‖ * (⟪x, w⟫ : ℂ)) :
    ∃ A' B' : ℝ → ℂ, ∀ u : EuclideanSpace ℝ (Fin m),
      cliffordHat (fun x => A ‖x‖ • cliffordC m 1 +
          ∑ j, (B ‖x‖ * x j) • cliffordC m (euclideanCliffordGenerator j)) u =
        A' ‖u‖ • cliffordC m 1 + ∑ j, (B' ‖u‖ * u j) • cliffordC m (euclideanCliffordGenerator j) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨A', B', h⟩ := exists_radialType_hat A B hB
  refine ⟨A', B', fun u => ?_⟩
  have hx : ∀ (x : EuclideanSpace ℝ (Fin m)) (j : Fin m),
      (x j : ℂ) = ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫ : ℝ) : ℂ) := fun x j => by
    simp [EuclideanSpace.inner_single_right]
  have hint : ∀ j, Integrable fun x : EuclideanSpace ℝ (Fin m) =>
      Complex.exp (-(Complex.I * ⟪x, u⟫)) * (B ‖x‖ * ⟪x, EuclideanSpace.single j (1 : ℝ)⟫) :=
    fun j => integrable_radialVectorPairing (hB _) u
  have hAint : Integrable fun x : EuclideanSpace ℝ (Fin m) => Complex.exp (-(Complex.I * ⟪x, u⟫)) * A ‖x‖ :=
    hA.norm.mono' (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m) =>
      Complex.exp (-(Complex.I * ⟪x, u⟫)))).aestronglyMeasurable.mul hA.1)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, show -(Complex.I * ⟪x, u⟫) = ((-⟪x, u⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [cliffordHat]
  simp only [smul_add, Finset.smul_sum, smul_smul, hx]
  rw [integral_add (hAint.smul_const _) (integrable_finsetSum _ fun j _ => (hint j).smul_const _),
    integral_finsetSum _ fun j _ => (hint j).smul_const _, integral_smul_const]
  congr 1
  · rw [← radialScalarHat, (h u).1]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_const, ← radialVectorPairing, (h u).2]

end CliffordAnalysis
