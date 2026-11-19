/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.SolidHarmonicPolynomial
public import CliffordAnalysis.Spherical.SphericalMonogenicConvolution
public import CliffordAnalysis.Hardy.HilbertDiracBoundary

/-!
# The boundary values of the generalized Cauchy kernels

[BDKD05bb, §5.2, Proposition 5.3, pp. 15–16]; [BDKD05b, Proposition 3.2, p. 913]. In the CK model
of [BDeS05] (`Hardy/HilbertDiracBoundary.lean`: the Cauchy kernel of `∂_{x₀} + ∂` on `ℝ × ℝ^m`,
the paravector `x₀ − x` standing for the papers' `x̄e₀`), the generalized Cauchy kernel is
`C_p(x₀, x) = (1/a_{m+1,p}) (x₀ − x)P_p(x)/(x₀² + |x|²)^{(m+1)/2+p}`, `P_p = ∑ₖPₖbₖ` homogeneous
monogenic of degree `p`. Read through every `ℓ` and on every Schwartz function, its boundary values
are `C_p(0±, ·) = ±½P_p(∂)δ + ½H_p`, with `P_p(∂)δ` (`polyDerivLeft`, `deltaFamily`) and
`H_p = −(2/a_{m+1,p})U*_{−m−2p,p}` (`hilbertPFamily`) of
`Spherical/SphericalMonogenicConvolution.lean`:

* `isFunctionDist_fourier_polyDerivLeft_delta` — `F[P_p(∂)δ] = (2πi)ᵖℓ(P_p(ξ))` as a function,
  with `F[H_p]` (5.31) as a function from `Spherical/SphericalMonogenicConvolution.lean` and
  `apply_eq_integral_fourierInv` (`ClassicalAnalysis/DistributionTheory/TemperedProduct.lean`);
* `ckGeneralizedCauchyKernel`, `ckGeneralizedCauchyKernel_zero` — `C_p`, and `C₀ = E` is the Cauchy
  kernel of [BDeS05] (`cauchyConst_zero_eq_sphereMeasure`: `a_{m+1,0} = a_{m+1}`);
* `tendsto_poissonPart` — **(5.27)**, `(1/a_{m+1,p}) x₀P_p(x)/|x₀ + x|^{m+1+2p} → ±½P_p(∂)δ`;
* `tendsto_conjPoissonPart` — **(5.28)**, `−(1/a_{m+1,p}) xP_p(x)/|x₀ + x|^{m+1+2p} → ½H_p`;
* `tendsto_ckGeneralizedCauchyKernel` — **Proposition 5.3**, `C_p(0±, ·) = ±½P_p(∂)δ + ½H_p`.

The proofs are on the Fourier side: `ℓ(P_p(x))` and `ℓ(xP_p(x))` are solid harmonics of degrees `p`
and `p + 1`, and the limits are those of `Smooth/SolidHarmonicPolynomial.lean`, by Gaussian
subordination and the Hecke identity; the constants are `(1/a_{m+1,p})(−i)ᵖπ^{(m+1)/2+p}/
Γ((m+1)/2+p) = ½(2πi)ᵖ` (`inv_cauchyConst_mul_pi_rpow_div_Gamma`). The papers' route through
Lemma 5.2 is not taken: the lemma is false as printed
(`not_forall_exists_tendsto_poissonPower_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Module Real
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- `F[P_p(∂)δ] = (2πi)ᵖ ℓ(P_p(ξ))` as a function. -/
theorem isFunctionDist_fourier_polyDerivLeft_delta
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (polyDerivLeft m P b p (deltaFamily m) ℓ))
      (fun ξ => (2 * π * Complex.I) ^ p * (ℓ (polyAt m P b ξ) : ℂ)) := by
  simp only [polyDerivLeft, deltaFamily, FourierTransform.fourier_sum, fourier_polyDerivOp,
    FourierTransform.fourier_smul, map_smul]
  have hk : ∀ k, IsFunctionDist (((2 * π * Complex.I) ^ p) •
      ((ℓ ∘ₗ LinearMap.mulLeft ℝ (b k)) 1 : ℂ) •
        solidMul (EuclideanSpace ℝ (Fin m)) (P k ∘ euclideanSpaceEquiv m)
          (𝓕 (TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin m)))))
      (fun ξ => (2 * π * Complex.I) ^ p * (((ℓ ∘ₗ LinearMap.mulLeft ℝ (b k)) 1 : ℂ) *
        (((P k ∘ euclideanSpaceEquiv m) ξ : ℝ) * 1))) := fun k =>
    ((isFunctionDist_fourier_delta.smulLeftCLM
      (hP.isSolidHarmonic_coord hb k).hasTemperateGrowth_ofReal).smul _).smul _
  refine (IsFunctionDist.sum Finset.univ fun k _ => hk k).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, mul_one, polyAt,
    map_sum, map_smul, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end IsCliffordMonogenicHomogeneous

variable (m) in
/-- **The generalized Cauchy kernel** of [BDKD05bb, (5.6)] in the CK model of [BDeS05],
`C_p(x₀, x) = (1/a_{m+1,p}) (x₀ − x)P_p(x)/(x₀² + |x|²)^{(m+1)/2+p}`, the paravector `x₀ − x`
standing for `x̄e₀`. -/
def ckGeneralizedCauchyKernel {ι : Type*} [Fintype ι] (p : ℕ) (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (z : ℝ × EuclideanSpace ℝ (Fin m)) :
    EuclideanCliffordAlgebra m :=
  ((cauchyConst (m + 1) p)⁻¹ * (z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p))) •
    ((z.1 • (1 : EuclideanCliffordAlgebra m) - vecAt m z.2) * polyAt m P b z.2)

/-- `a_{m+1,0} = a_{m+1}`, the area of `S^m`. -/
theorem cauchyConst_zero_eq_sphereMeasure :
    cauchyConst (m + 1) 0 = (sphereMeasure (m + 1)).real univ := by
  have h := two_div_sphereMeasure_succ m
  have hS : 0 < (sphereMeasure (m + 1)).real univ := sphereMeasure_real_univ_pos m.succ_pos
  have hG : 0 < Real.Gamma (((m : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hπ : 0 < π ^ (((m : ℝ) + 1) / 2) := Real.rpow_pos_of_pos pi_pos _
  rw [cauchyConst_zero]
  push_cast
  field_simp at h ⊢
  linarith

/-- **`C₀` is the Cauchy kernel** `E(x₀, x) = (1/a_{m+1})(x₀ − x)/|x₀ + x|^{m+1}` of [BDeS05]. -/
theorem ckGeneralizedCauchyKernel_zero (z : ℝ × EuclideanSpace ℝ (Fin m)) :
    ckGeneralizedCauchyKernel m 0 onePoly oneCoeff z =
      cauchyKernelE m (z.1, euclideanSpaceEquiv m z.2) := by
  rw [cauchyKernelE, ckCauchyKernel_eq_smul_conj, ckParavectorConj, ckNormSq,
    ckGeneralizedCauchyKernel, polyAt_one, mul_one, smul_smul, ← cauchyConst_zero_eq_sphereMeasure,
    ← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv, Algebra.algebraMap_eq_smul_one]
  congr 2
  push_cast; ring_nf

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- **[BDKD05bb, (5.27)]**: `lim_{x₀→0±} (1/a_{m+1,p}) x₀P_p(x)/|x₀ + x|^{m+1+2p} = ±½P_p(∂)δ`,
read through `ℓ`, on every Schwartz function. -/
theorem tendsto_poissonPart (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (((cauchyConst (m + 1) p)⁻¹ *
        (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p)) * x₀) • polyAt m P b x) : ℂ) * φ x)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ)) ∧
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (((cauchyConst (m + 1) p)⁻¹ *
        (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p)) * x₀) • polyAt m P b x) : ℂ) * φ x)
      (𝓝[<] 0) (𝓝 (-((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ))) := by
  set ψ := 𝓕⁻ φ with hψ
  have hφψ : (⇑φ : EuclideanSpace ℝ (Fin m) → ℂ) = 𝓕 (⇑ψ) := by
    rw [hψ, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have hQ := hP.isSolidHarmonic_weightT hb ℓ
  have hA := tendsto_integral_mul_rpow_add_solidHarmonic_smul_fourier hm hQ ψ
  have hA' := tendsto_integral_mul_rpow_add_solidHarmonic_smul_fourier_neg hm hQ ψ
  have hR : polyDerivLeft m P b p (deltaFamily m) ℓ φ =
      (2 * π * Complex.I) ^ p * ∫ ξ, (weightT P b ℓ ∘ euclideanSpaceEquiv m) ξ • ψ ξ := by
    rw [apply_eq_integral_fourierInv (hP.isFunctionDist_fourier_polyDerivLeft_delta hb ℓ),
      ← integral_const_mul]
    congr 1; funext ξ
    simp only [Complex.real_smul, ← hψ]
    rw [mul_assoc]; rfl
  have e : ∀ x₀ : ℝ, (fun x => (ℓ (((cauchyConst (m + 1) p)⁻¹ *
      (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p)) * x₀) • polyAt m P b x) : ℂ) * φ x) =
      fun x => ((cauchyConst (m + 1) p)⁻¹ : ℂ) • ((x₀ * ((x₀ ^ 2 + ‖x‖ ^ 2) ^
        (-(((m : ℝ) + 1) / 2 + p)) * (weightT P b ℓ ∘ euclideanSpaceEquiv m) x)) • 𝓕 (⇑ψ) x) := by
    intro x₀; funext x
    rw [← hφψ, map_smul, smul_eq_mul]
    simp only [Complex.real_smul, smul_eq_mul]
    push_cast
    rw [show (weightT P b ℓ ∘ euclideanSpaceEquiv m) x = ℓ (polyAt m P b x) from rfl]
    ring
  have hc := inv_cauchyConst_mul_pi_rpow_div_Gamma (m := m) p
  constructor
  · simp_rw [e, integral_smul]
    refine (hA.const_smul ((cauchyConst (m + 1) p)⁻¹ : ℂ)).trans (le_of_eq ?_)
    rw [hR, smul_smul, hc]
    ring_nf
  · simp_rw [e, integral_smul]
    refine (hA'.const_smul ((cauchyConst (m + 1) p)⁻¹ : ℂ)).trans (le_of_eq ?_)
    rw [hR, smul_neg, smul_smul, hc]
    ring_nf


/-- **[BDKD05bb, (5.28)]**: `lim_{x₀→0±} −(1/a_{m+1,p}) xP_p(x)/|x₀ + x|^{m+1+2p} = ½H_p`,
`H_p = (2/a_{m+1,p}) Fp x̄P_p(x)/|x|^{m+1+2p} = −(2/a_{m+1,p})U*_{−m−2p,p}`, read through `ℓ`,
on every Schwartz function. -/
theorem tendsto_conjPoissonPart (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (((cauchyConst (m + 1) p)⁻¹ *
        (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p))) • -(vecAt m x * polyAt m P b x)) : ℂ) *
          φ x)
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℂ) * hilbertPFamily m p P b ℓ φ)) := by
  set ψ := 𝓕⁻ φ with hψ
  have hφψ : (⇑φ : EuclideanSpace ℝ (Fin m) → ℂ) = 𝓕 (⇑ψ) := by
    rw [hψ, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have hQ := hP.isSolidHarmonic_weightU hb ℓ
  have hB := tendsto_integral_rpow_add_solidHarmonic_smul_fourier hm (Nat.le_add_left 1 p) hQ ψ
  have hβ : ((m : ℝ) - 1) / 2 + ((p + 1 : ℕ) : ℝ) = ((m : ℝ) + 1) / 2 + p := by push_cast; ring
  rw [hβ] at hB
  have hU : ∀ x, (weightU P b ℓ ∘ euclideanSpaceEquiv m) x = ℓ (vecAt m x * polyAt m P b x) :=
    fun x => by simp only [Function.comp_apply, weightU_eq_dual, vecAt, polyAt]
  have hR : hilbertPFamily m p P b ℓ φ =
      -(2 / (cauchyConst (m + 1) p : ℂ)) * ((-Complex.I) ^ (p + 1) *
        radialNormalizer (EuclideanSpace ℝ (Fin m)) (2 * p + 1)) *
          ∫ ξ, (‖ξ‖ ^ (-1 : ℝ) * (weightU P b ℓ ∘ euclideanSpaceEquiv m) ξ) • ψ ξ := by
    rw [apply_eq_integral_fourierInv (hP.isFunctionDist_fourier_hilbertPFamily hb hm ℓ),
      ← integral_const_mul]
    congr 1; funext ξ
    simp only [Complex.real_smul, ← hψ, hU]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (norm_nonneg ξ)]
    push_cast
    ring
  have e : ∀ x₀ : ℝ, (fun x => (ℓ (((cauchyConst (m + 1) p)⁻¹ *
      (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p))) • -(vecAt m x * polyAt m P b x)) : ℂ) *
        φ x) =
      fun x => (-((cauchyConst (m + 1) p)⁻¹ : ℂ)) • (((x₀ ^ 2 + ‖x‖ ^ 2) ^
        (-(((m : ℝ) + 1) / 2 + p)) * (weightU P b ℓ ∘ euclideanSpaceEquiv m) x) • 𝓕 (⇑ψ) x) := by
    intro x₀; funext x
    rw [← hφψ, map_smul, smul_eq_mul, map_neg, hU]
    simp only [Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  have hN := pi_rpow_div_Gamma_eq_radialNormalizer (m := m) p
  simp_rw [e, integral_smul]
  refine (hB.const_smul (-((cauchyConst (m + 1) p)⁻¹ : ℂ))).trans (le_of_eq ?_)
  rw [hR, smul_smul, hN]
  simp only [smul_eq_mul]
  ring_nf

/-- **[BDKD05b, Proposition 3.2]; [BDKD05bb, Proposition 5.3, (5.25)–(5.26)]**: the boundary
values of the generalized Cauchy kernel, `C_p(0±, x) = ±½P_p(∂)δ + ½H_p`, read through `ℓ`, on every
Schwartz function: `∫ ℓ(C_p(x₀, x))φ(x) dx → ±½⟨ℓ(P_p(∂)δ), φ⟩ + ½⟨ℓ(H_p), φ⟩` as `x₀ → 0±`. -/
theorem tendsto_ckGeneralizedCauchyKernel (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (ckGeneralizedCauchyKernel m p P b (x₀, x)) : ℂ) * φ x)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ +
        (1 / 2 : ℂ) * hilbertPFamily m p P b ℓ φ)) ∧
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (ckGeneralizedCauchyKernel m p P b (x₀, x)) : ℂ) * φ x)
      (𝓝[<] 0) (𝓝 (-((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ) +
        (1 / 2 : ℂ) * hilbertPFamily m p P b ℓ φ)) := by
  have hsplit : ∀ x₀ : ℝ, x₀ ≠ 0 →
      ∫ x, (ℓ (ckGeneralizedCauchyKernel m p P b (x₀, x)) : ℂ) * φ x =
        (∫ x, (ℓ (((cauchyConst (m + 1) p)⁻¹ * (x₀ ^ 2 + ‖x‖ ^ 2) ^
          (-(((m : ℝ) + 1) / 2 + p)) * x₀) • polyAt m P b x) : ℂ) * φ x) +
        ∫ x, (ℓ (((cauchyConst (m + 1) p)⁻¹ * (x₀ ^ 2 + ‖x‖ ^ 2) ^
          (-(((m : ℝ) + 1) / 2 + p))) • -(vecAt m x * polyAt m P b x)) : ℂ) * φ x := by
    intro x₀ hx₀
    have hβ : (0 : ℝ) ≤ ((m : ℝ) + 1) / 2 + p := by positivity
    have hT := hP.isSolidHarmonic_weightT hb ℓ
    have hU := hP.isSolidHarmonic_weightU hb ℓ
    have i1 := ((integrable_rpow_add_solidHarmonic_smul hT hx₀ hβ φ).const_mul
      (((cauchyConst (m + 1) p)⁻¹ * x₀ : ℝ) : ℂ))
    have i2 := ((integrable_rpow_add_solidHarmonic_smul hU hx₀ hβ φ).const_mul
      (-((cauchyConst (m + 1) p)⁻¹ : ℝ) : ℂ))
    rw [← integral_add]
    · congr 1; funext x
      simp only [ckGeneralizedCauchyKernel, sub_mul, one_mul, smul_mul_assoc, smul_sub, map_sub,
        map_smul, smul_eq_mul, map_neg]
      push_cast
      ring
    · refine i1.congr (Eventually.of_forall fun x => ?_)
      simp only [map_smul, smul_eq_mul, Complex.real_smul, Function.comp_apply]
      push_cast
      rw [show weightT P b ℓ (euclideanSpaceEquiv m x) = ℓ (polyAt m P b x) from rfl]
      ring
    · refine i2.congr (Eventually.of_forall fun x => ?_)
      simp only [map_smul, map_neg, smul_eq_mul, Complex.real_smul, Function.comp_apply,
        weightU_eq_dual]
      push_cast
      simp only [vecAt, polyAt]
      ring
  obtain ⟨h1, h1'⟩ := hP.tendsto_poissonPart hb hm ℓ φ
  have h2 := hP.tendsto_conjPoissonPart hb hm ℓ φ
  constructor
  · refine (h1.add (h2.mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) => hx.ne'))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
    exact (hsplit x₀ hx₀.ne').symm
  · refine (h1'.add (h2.mono_left (nhdsWithin_mono _ fun x (hx : x < 0) => hx.ne))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : x₀ < 0)
    exact (hsplit x₀ hx₀.ne).symm

end IsCliffordMonogenicHomogeneous

end CliffordAnalysis
