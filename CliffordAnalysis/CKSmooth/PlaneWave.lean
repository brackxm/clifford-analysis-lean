/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.ComplexPlane
public import CliffordAnalysis.Spherical.CauchyKernel

/-!
# Monogenic plane waves

[DSS92, III.4.1, (4.1)–(4.2), p. 337]: a holomorphic function of `⟨x, t⟩ + i x₀`, read in `Cl_{0,n}`
through `i ↦ −t`, is monogenic in `(x₀, x)`. For a unit vector `t`, `ψ_t : ℂ → Cl_{0,n}`,
`a + b i ↦ a − b t`, is a homomorphism of `ℝ`-algebras (`t² = −1`), and for `f = f₁ + i f₂`
holomorphic, `F(x₀, x) = ψ_t(f(⟨x, t⟩ + i x₀)) = f₁ − t f₂` satisfies `(∂₀ + D) F = 0`
(`smoothCKDirac_monogenicPlaneWave`) — the source's monogenic plane wave, `(f₁, f₂)` a solution of
the Cauchy–Riemann system.

## The argument

With `z = ⟨x, t⟩ + i x₀` and `f' = f'(z)`: `∂₀ F = ψ_t(i f') = −t ψ_t(f')` and `∂ⱼ F = tⱼ ψ_t(f')`, so
`D F = ∑ⱼ eⱼ tⱼ ψ_t(f') = t ψ_t(f')`, and the two cancel.

Integrating against a continuous weight on the sphere preserves monogenicity: for `f` entire,
`∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω)` is monogenic [DSS92, III.4.1, (4.5), p. 338]
(`smoothCKDirac_planeWaveIntegral`), the derivative passing under the integral over the compact
sphere (`hasFDerivAt_integral_of_continuousOn`).

## Main results

* `planeWaveHom`, `planeWaveCoord` — `ψ_t` and `z = ⟨x, t⟩ + i x₀`.
* `smoothCKDirac_monogenicPlaneWave`, `smoothCKDirac_monogenicPlaneWave_of_ne_zero` — **monogenic
  plane waves**, for unit `t` and for any `t ≠ 0` (`unitSphereNormalize`).
* `exists_eq_smul_euclideanSpaceEquiv` — the polar form `x = r η`, `r > 0`, `|η| = 1`, of `x ≠ 0`.
* `smoothCKDirac_cosPlaneWave` — the cosine plane wave `cosh(x₀) cos⟨x, t⟩ + sinh(x₀) sin⟨x, t⟩ t`, the
  CK extension of `cos⟨x, t⟩` [DSS92, III.4.2, (4.6)].
* `planeWaveIntegral`, `smoothCKDirac_planeWaveIntegral` — **monogenic plane-wave integrals**.
* `expPlaneWave` — **the monogenic exponential** [BDS82, 15.2]: monogenic, the CK extension of
  `e^{⟨x, t⟩}`, `exp(p + q) = exp(p) exp(q)`, `exp(0) = 1`, no zeros, period `2π/|t|` in `x₀`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **`ψ_t : ℂ → Cl_{0,n}`**, `i ↦ −t`, for a unit vector `t`: `(−t)² = t² = −1`. -/
def planeWaveHom (ω : unitSphere n) : ℂ →ₐ[ℝ] EuclideanCliffordAlgebra n :=
  Complex.liftAux (-CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω)) (by
    have hs : ∑ k, euclideanSpaceEquiv n (ω : 𝔼) k ^ 2 = 1 := sum_sq_of_mem_unitSphere ω.2
    rw [neg_mul_neg, ι_mul_ι_self_of_unit hs])

theorem planeWaveHom_apply (ω : unitSphere n) (z : ℂ) :
    planeWaveHom ω z = algebraMap ℝ _ z.re -
      z.im • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) := by
  rw [planeWaveHom, Complex.liftAux_apply, smul_neg, sub_eq_add_neg]

theorem planeWaveHom_I (ω : unitSphere n) :
    planeWaveHom ω I = -CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) :=
  Complex.liftAux_apply_I _ _

/-- The plane-wave variable `z = ⟨x, t⟩ + i x₀`, a real-linear map `ℝ × ℝⁿ → ℂ`. -/
def planeWaveCoord (ω : unitSphere n) : ℝ × EuclideanPoint n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap
    ((Fintype.linearCombination ℝ fun j => euclideanSpaceEquiv n (ω : 𝔼) j).comp
      (LinearMap.snd ℝ ℝ (EuclideanPoint n)))) +
    (Complex.ofRealCLM.smulRight I).comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n))

theorem planeWaveCoord_apply (ω : unitSphere n) (p : ℝ × EuclideanPoint n) :
    planeWaveCoord ω p = ((∑ j, p.2 j * euclideanSpaceEquiv n (ω : 𝔼) j : ℝ) : ℂ) + p.1 * I := by
  simp [planeWaveCoord, Fintype.linearCombination_apply, mul_comm]

/-- **Monogenic plane waves** [DSS92, III.4.1, (4.2), p. 337]: for a unit vector `t` and `f`
complex differentiable at `⟨x, t⟩ + i x₀`, the function `F(x₀, x) = ψ_t(f(⟨x, t⟩ + i x₀))`, that is
`f₁ − t f₂` for `f = f₁ + i f₂`, satisfies `(∂₀ + D) F = 0` at `(x₀, x)`. -/
theorem smoothCKDirac_monogenicPlaneWave (ω : unitSphere n) {f : ℂ → ℂ}
    {p : ℝ × EuclideanPoint n} (hf : DifferentiableAt ℂ f (planeWaveCoord ω p)) :
    smoothCKDirac (fun q => planeWaveHom ω (f (planeWaveCoord ω q))) p = 0 := by
  set ψ := planeWaveHom ω
  set E : ℂ →L[ℝ] EuclideanCliffordCoordinates n := LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ ψ.toLinearMap)
  set f' := deriv f (planeWaveCoord ω p)
  have hE : ∀ w, E w = euclideanCliffordCoordinateEquiv n (ψ w) := fun w => rfl
  have hfd : HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) f'))
      (planeWaveCoord ω p) := by
    have h := hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    convert h using 1
    exact ContinuousLinearMap.ext fun w => by simp [f']
  have hG : HasFDerivAt (ckCoordinates fun q => ψ (f (planeWaveCoord ω q)))
      (E.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) f').comp (planeWaveCoord ω))) p := by
    exact E.hasFDerivAt.comp p (hfd.comp p (planeWaveCoord ω).hasFDerivAt)
  have hD := euclideanCliffordCoordinateEquiv_smoothCKDirac hG.differentiableAt
  rw [hG.fderiv] at hD
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, planeWaveCoord_apply, hE] at hD
  apply (euclideanCliffordCoordinateEquiv n).injective
  refine hD.trans ?_
  rw [map_zero]
  -- the time derivative
  have h0 : ((∑ j, (0 : EuclideanPoint n) j * euclideanSpaceEquiv n (ω : 𝔼) j : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I = I := by simp
  have hj : ∀ j, ((∑ i, standardBasisVector j i * euclideanSpaceEquiv n (ω : 𝔼) i : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = (euclideanSpaceEquiv n (ω : 𝔼) j : ℂ) :=
    fun j => by simp [standardBasisVector, Pi.single_apply]
  simp only [h0, hj]
  simp only [smul_eq_mul, map_mul, planeWaveHom_I, ψ]
  have hM : ∀ j (a : EuclideanCliffordAlgebra n), cliffordCoordinateMulι j
      (euclideanCliffordCoordinateEquiv n a) = euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * a) := fun j a => by
    simp [cliffordCoordinateMulι]
  have hsum : ∑ j, cliffordCoordinateMulι j (euclideanCliffordCoordinateEquiv n
      (planeWaveHom ω (euclideanSpaceEquiv n (ω : 𝔼) j : ℂ) * planeWaveHom ω f')) =
        euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (ω : 𝔼)) * planeWaveHom ω f') := by
    have hc : ∀ x : ℝ, planeWaveHom ω (x : ℂ) = x • (1 : EuclideanCliffordAlgebra n) := fun x => by
      rw [planeWaveHom_apply, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero,
        Algebra.algebraMap_eq_smul_one]
    have hv : euclideanSpaceEquiv n (ω : 𝔼) =
        ∑ j, euclideanSpaceEquiv n (ω : 𝔼) j • standardBasisVector j := by
      funext i
      simp [standardBasisVector, Pi.single_apply, Finset.sum_apply]
    simp only [hM, hc]
    rw [← map_sum]
    congr 1
    conv_rhs => rw [hv]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm]
  rw [hsum, ← map_add, neg_mul, neg_add_cancel, map_zero]

/-- `t/|t|` on the sphere, for `t ≠ 0`. -/
def unitSphereNormalize {t : 𝔼} (ht : t ≠ 0) : unitSphere n :=
  ⟨‖t‖⁻¹ • t, by simp [unitSphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 ht)]⟩

/-- **Polar form**: every `x ≠ 0` is `r η` with `r > 0` and `η` on the unit sphere. -/
theorem exists_eq_smul_euclideanSpaceEquiv {x : EuclideanPoint n} (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ η : unitSphere n, x = r • euclideanSpaceEquiv n η := by
  set t : 𝔼 := (euclideanSpaceEquiv n).symm x
  have ht : t ≠ 0 := fun h => hx (by simpa [t] using congrArg (euclideanSpaceEquiv n) h)
  have hr : 0 < ‖t‖ := norm_pos_iff.2 ht
  refine ⟨‖t‖, hr, unitSphereNormalize ht, ?_⟩
  simp only [unitSphereNormalize, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, t,
    ContinuousLinearEquiv.apply_symm_apply]

/-- `|t| z_{t/|t|} = ⟨x, t⟩ + i x₀ |t|`. -/
theorem norm_mul_planeWaveCoord_unitSphereNormalize {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p =
      ((∑ j, p.2 j * euclideanSpaceEquiv n t j : ℝ) : ℂ) + ((p.1 * ‖t‖ : ℝ) : ℂ) * I := by
  have h0 : (‖t‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 ht
  have hs : ‖t‖ * ∑ j, p.2 j * euclideanSpaceEquiv n (‖t‖⁻¹ • t) j =
      ∑ j, p.2 j * euclideanSpaceEquiv n t j := by
    rw [map_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [planeWaveCoord_apply, mul_add, ← Complex.ofReal_mul]
  simp only [unitSphereNormalize]
  rw [hs]
  push_cast
  ring

/-- **Monogenic plane waves for any `t ≠ 0`** [DSS92, III.4.1, (4.2), p. 337]: for `u = t/|t|` and `f`
complex differentiable at `⟨x, t⟩ + i x₀ |t| = |t| z_u` (`norm_mul_planeWaveCoord_unitSphereNormalize`),
`F(x₀, x) = ψ_u(f(⟨x, t⟩ + i x₀ |t|))` satisfies `(∂₀ + D) F = 0` there — the unit case for
`w ↦ f(|t| w)`. -/
theorem smoothCKDirac_monogenicPlaneWave_of_ne_zero {t : 𝔼} (ht : t ≠ 0) {f : ℂ → ℂ}
    {p : ℝ × EuclideanPoint n}
    (hf : DifferentiableAt ℂ f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p)) :
    smoothCKDirac (fun q => planeWaveHom (unitSphereNormalize ht)
      (f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) q))) p = 0 :=
  smoothCKDirac_monogenicPlaneWave _ (f := fun w => f (((‖t‖ : ℝ) : ℂ) * w))
    (hf.comp _ ((differentiableAt_id).const_mul _))

/-- **The cosine plane wave** [DSS92, III.4.2, (4.6), p. 339, in real form]: for a unit vector `t`,
`F(x₀, x) = cosh(x₀) cos⟨x, t⟩ + sinh(x₀) sin⟨x, t⟩ t` is monogenic in `(x₀, x)`, and `F(0, x) = cos⟨x, t⟩`:
it is `ψ_t(cos(⟨x, t⟩ + i x₀))`, `cos(a + i b) = cos a cosh b − i sin a sinh b`. -/
theorem smoothCKDirac_cosPlaneWave (ω : unitSphere n) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (fun q : ℝ × EuclideanPoint n =>
      (Real.cosh q.1 * Real.cos (∑ j, q.2 j * euclideanSpaceEquiv n (ω : 𝔼) j)) •
          (1 : EuclideanCliffordAlgebra n) +
        (Real.sinh q.1 * Real.sin (∑ j, q.2 j * euclideanSpaceEquiv n (ω : 𝔼) j)) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (ω : 𝔼))) p = 0 := by
  have h := smoothCKDirac_monogenicPlaneWave ω (f := Complex.cos) (p := p)
    Complex.differentiable_cos.differentiableAt
  refine (congrArg (fun F => smoothCKDirac F p) (funext fun q => ?_)).trans h
  rw [planeWaveCoord_apply, Complex.cos_add_mul_I, planeWaveHom_apply,
    Algebra.algebraMap_eq_smul_one]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2 <;> ring

/-! ## Monogenic plane-wave integrals -/

/-- `ω ↦ ω`, in Clifford coordinates, is continuous. -/
theorem continuous_euclideanCliffordCoordinateEquiv_ι_unitSphere :
    Continuous fun ω : unitSphere n => euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω)) := by
  set L : 𝔼 →ₗ[ℝ] EuclideanCliffordCoordinates n :=
    (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
      (CliffordAlgebra.ι (euclideanQuadraticForm n)) ∘ₗ (euclideanSpaceEquiv n).toLinearMap
  exact (LinearMap.continuous_of_finiteDimensional L).comp continuous_subtype_val

/-- `(ω, z) ↦ ψ_ω(z)`, in coordinates, is continuous. -/
theorem continuous_planeWaveHom :
    Continuous fun q : unitSphere n × ℂ =>
      euclideanCliffordCoordinateEquiv n (planeWaveHom q.1 q.2) := by
  have h := continuous_euclideanCliffordCoordinateEquiv_ι_unitSphere (n := n)
  have he : (fun q : unitSphere n × ℂ => euclideanCliffordCoordinateEquiv n (planeWaveHom q.1 q.2)) =
      fun q => q.2.re • euclideanCliffordCoordinateEquiv n 1 - q.2.im •
        euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n q.1)) := by
    funext q
    rw [planeWaveHom_apply, map_sub, map_smul, Algebra.algebraMap_eq_smul_one, map_smul]
  rw [he]
  have h' := h.comp (continuous_fst (X := unitSphere n) (Y := ℂ))
  exact ((Complex.continuous_re.comp continuous_snd).smul continuous_const).sub
    ((Complex.continuous_im.comp continuous_snd).smul h')

/-- `(p, ω) ↦ ⟨x, ω⟩ + i x₀` is continuous. -/
theorem continuous_planeWaveCoord :
    Continuous fun q : (ℝ × EuclideanPoint n) × unitSphere n => planeWaveCoord q.2 q.1 := by
  have hω : ∀ j, Continuous fun ω : unitSphere n => euclideanSpaceEquiv n (ω : 𝔼) j := fun j =>
    (continuous_apply j).comp ((euclideanSpaceEquiv n).continuous.comp continuous_subtype_val)
  simp only [planeWaveCoord_apply]
  exact (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_snd.comp continuous_fst)).mul
      ((hω j).comp continuous_snd))).add
    ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).mul continuous_const)

/-- **The monogenic plane-wave integral** `∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω)` of `f : ℂ → ℂ` against
a continuous Clifford-valued weight `h` [DSS92, III.4.1, (4.5), p. 338]. -/
def planeWaveIntegral (n : ℕ) (f : ℂ → ℂ) (h : C(unitSphere n, EuclideanCliffordCoordinates n))
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  sphereIntegral fun ω => planeWaveHom ω (f (planeWaveCoord ω p)) *
    (euclideanCliffordCoordinateEquiv n).symm (h ω)

/-- **Monogenic plane-wave integrals are monogenic** [DSS92, III.4.1, (4.5), p. 338]: for `f`
entire and `h` continuous, `(∂₀ + D) ∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω) = 0` everywhere. The
derivative passes under the integral (`hasFDerivAt_integral_of_continuousOn`); in the direction
`v`, the integrand's is `⟨v, ω⟩ A − v₀ B` with `A = ψ_ω(f') h(ω)`, `B = ω A`, continuous in
`(x₀, x, ω)`, and `(∂₀ + D)` of each term is `−B + ∑ⱼ ωⱼ eⱼ A = 0`. -/
theorem smoothCKDirac_planeWaveIntegral {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n)) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (planeWaveIntegral n f h) p = 0 := by
  have hf' : Continuous (deriv f) := (hf.contDiff (n := 1)).continuous_deriv le_rfl
  have hc : ∀ (ω : unitSphere n) (x : ℝ),
      planeWaveHom ω (x : ℂ) = x • (1 : EuclideanCliffordAlgebra n) := fun ω x => by
    rw [planeWaveHom_apply, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero,
      Algebra.algebraMap_eq_smul_one]
  have hH : ∀ ω, h ω = euclideanCliffordCoordinateEquiv n ((euclideanCliffordCoordinateEquiv n).symm (h ω)) := fun ω => ((euclideanCliffordCoordinateEquiv n).apply_symm_apply _).symm
  -- the pieces of the derivative, as opaque functions
  obtain ⟨A, hA⟩ : ∃ A : (ℝ × EuclideanPoint n) → unitSphere n → EuclideanCliffordCoordinates n,
      A = fun q ω => euclideanCliffordCoordinateEquiv n (planeWaveHom ω (deriv f (planeWaveCoord ω q)) * (euclideanCliffordCoordinateEquiv n).symm (h ω)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (ℝ × EuclideanPoint n) → unitSphere n → EuclideanCliffordCoordinates n,
      B = fun q (ω : unitSphere n) => cliffordMulCoord n (euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (ω : 𝔼)))) (A q ω) :=
    ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : unitSphere n → (ℝ × EuclideanPoint n) →L[ℝ] ℝ, ℓ = fun ω : unitSphere n =>
      ∑ j, euclideanSpaceEquiv n (ω : 𝔼) j •
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))) :=
    ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : (ℝ × EuclideanPoint n) → unitSphere n →
      (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n, K' = fun q ω =>
        (ℓ ω).smulRight (A q ω) -
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n)).smulRight (B q ω) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : (ℝ × EuclideanPoint n) → unitSphere n → EuclideanCliffordCoordinates n,
      K = fun q ω => euclideanCliffordCoordinateEquiv n (planeWaveHom ω (f (planeWaveCoord ω q)) * (euclideanCliffordCoordinateEquiv n).symm (h ω)) := ⟨_, rfl⟩
  -- continuity
  have hψ := continuous_planeWaveHom (n := n)
  have hL := continuous_planeWaveCoord (n := n)
  have hι := continuous_euclideanCliffordCoordinateEquiv_ι_unitSphere (n := n)
  have hAc : Continuous fun q : (ℝ × EuclideanPoint n) × unitSphere n => A q.1 q.2 := by
    have h1 : Continuous fun q : (ℝ × EuclideanPoint n) × unitSphere n =>
        euclideanCliffordCoordinateEquiv n (planeWaveHom q.2 (deriv f (planeWaveCoord q.2 q.1))) :=
      have h1a : Continuous fun q : (ℝ × EuclideanPoint n) × unitSphere n =>
          (q.2, deriv f (planeWaveCoord q.2 q.1)) :=
        Continuous.prodMk continuous_snd (hf'.comp hL)
      (hψ.comp h1a).congr fun q => by simp only [Function.comp_apply]
    have h2 : (fun q : (ℝ × EuclideanPoint n) × unitSphere n => A q.1 q.2) = fun q =>
        cliffordMulCoord n (euclideanCliffordCoordinateEquiv n (planeWaveHom q.2 (deriv f (planeWaveCoord q.2 q.1)))) (h q.2) := by
      funext q
      simp only [hA]
      conv_rhs => rw [hH q.2]
      rw [cliffordMulCoord_apply]
    rw [h2]
    exact ((cliffordMulCoord n).continuous.comp h1).clm_apply (h.continuous.comp continuous_snd)
  have hBc : Continuous fun q : (ℝ × EuclideanPoint n) × unitSphere n => B q.1 q.2 := by
    rw [hB]
    exact ((cliffordMulCoord n).continuous.comp (hι.comp continuous_snd)).clm_apply hAc
  have hℓc : Continuous ℓ := by
    have hω : ∀ j, Continuous fun ω : unitSphere n => euclideanSpaceEquiv n (ω : 𝔼) j := fun j =>
      (continuous_apply j).comp ((euclideanSpaceEquiv n).continuous.comp continuous_subtype_val)
    rw [hℓ]
    exact continuous_finsetSum _ fun j _ => (hω j).smul continuous_const
  have hK'c : Continuous fun q : (ℝ × EuclideanPoint n) × unitSphere n => K' q.1 q.2 := by
    have hs : Continuous fun q : ((ℝ × EuclideanPoint n) →L[ℝ] ℝ) × EuclideanCliffordCoordinates n =>
        q.1.smulRight q.2 :=
      (ContinuousLinearMap.smulRightL ℝ (ℝ × EuclideanPoint n)
        (EuclideanCliffordCoordinates n)).continuous₂
    rw [hK']
    exact (hs.comp ((hℓc.comp continuous_snd).prodMk hAc)).sub
      (hs.comp (continuous_const.prodMk hBc))
  -- the derivative of each integrand
  have hKd : ∀ q ω, HasFDerivAt (fun q => K q ω) (K' q ω) q := fun q ω => by
    obtain ⟨Eψ, hEψ⟩ : ∃ Eψ : ℂ →L[ℝ] EuclideanCliffordCoordinates n, Eψ =
        LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
          (planeWaveHom ω).toLinearMap) := ⟨_, rfl⟩
    have hEψa : ∀ w, Eψ w = euclideanCliffordCoordinateEquiv n (planeWaveHom ω w) := fun w => by
      rw [hEψ]; rfl
    have hfd := ((hf (planeWaveCoord ω q)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp q
      (planeWaveCoord ω).hasFDerivAt
    have hd := ((cliffordMulCoord n).flip (h ω)).hasFDerivAt.comp q (Eψ.hasFDerivAt.comp q hfd)
    have hfun : (fun q => K q ω) =
        fun q => (cliffordMulCoord n).flip (h ω) (Eψ (f (planeWaveCoord ω q))) := by
      funext q'
      simp only [hK, ContinuousLinearMap.flip_apply, hEψa]
      conv_rhs => rw [hH ω]
      rw [cliffordMulCoord_apply]
    rw [hfun]
    convert hd using 1
    all_goals try rfl
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hK', hℓ, hA, hB]
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, hEψa, ContinuousLinearMap.coe_fst', FunLike.coe_sum,
      Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_snd']
    conv_rhs => rw [hH ω]
    rw [hA]
    simp only
    rw [cliffordMulCoord_apply, cliffordMulCoord_apply, ← map_smul, ← map_smul, ← map_sub,
      planeWaveCoord_apply ω v]
    congr 1
    rw [map_mul, map_add, map_mul, hc, planeWaveHom_I, hc]
    have hsum : ∑ j, euclideanSpaceEquiv n (ω : 𝔼) j * v.2 j =
        ∑ j, v.2 j * euclideanSpaceEquiv n (ω : 𝔼) j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum]
    simp only [add_mul, smul_mul_assoc, one_mul, neg_mul, mul_assoc, smul_neg]
    abel
  -- the integral and its derivative
  have hKc : ∀ q, Continuous (K q) := fun q => by
    have h0 : Continuous fun ω : unitSphere n => planeWaveCoord ω q :=
      (hL.comp (Continuous.prodMk (continuous_const : Continuous fun _ : unitSphere n => q)
        continuous_id)).congr fun ω => by
        simp only [Function.comp_apply, id_eq]
    have h1 : Continuous fun ω : unitSphere n => (ω, f (planeWaveCoord ω q)) :=
      Continuous.prodMk continuous_id (hf.continuous.comp h0)
    have h2 : Continuous fun ω : unitSphere n =>
        euclideanCliffordCoordinateEquiv n (planeWaveHom ω (f (planeWaveCoord ω q))) :=
      (hψ.comp h1).congr fun ω => by simp only [Function.comp_apply]
    have h3 : K q = fun ω => cliffordMulCoord n
        (euclideanCliffordCoordinateEquiv n (planeWaveHom ω (f (planeWaveCoord ω q)))) (h ω) := by
      funext ω
      rw [hK]
      conv_rhs => rw [hH ω]
      rw [cliffordMulCoord_apply]
    rw [h3]
    exact ((cliffordMulCoord n).continuous.comp h2).clm_apply h.continuous
  have hPWI : ckCoordinates (planeWaveIntegral n f h) = fun q => ∫ ω, K q ω ∂sphereMeasure n := by
    funext q
    rw [hK]
    exact euclideanCliffordCoordinateEquiv_sphereIntegral _
  have hG : HasFDerivAt (ckCoordinates (planeWaveIntegral n f h))
      (∫ ω, K' p ω ∂sphereMeasure n) p := by
    rw [hPWI]
    exact hasFDerivAt_integral_of_continuousOn isOpen_univ (fun x _ => hKc x) hK'c.continuousOn
      (fun x _ ω => hKd x ω) (Set.mem_univ p)
  have hD := euclideanCliffordCoordinateEquiv_smoothCKDirac hG.differentiableAt
  rw [hG.fderiv] at hD
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [hD, map_zero]
  have hK'p : Continuous fun ω => K' p ω :=
    hK'c.comp (Continuous.prodMk continuous_const continuous_id)
  have hI := integrable_sphereMeasure_of_continuous hK'p
  have hIv : ∀ v, MeasureTheory.Integrable (fun ω => K' p ω v) (sphereMeasure n) := fun v =>
    integrable_sphereMeasure_of_continuous (hK'p.clm_apply continuous_const)
  -- the CK operator of each integrand's derivative vanishes
  have hsum0 : ∀ ω, K' p ω ((1 : ℝ), (0 : EuclideanPoint n)) +
      ∑ j, cliffordCoordinateMulι j (K' p ω ((0 : ℝ), standardBasisVector j)) = 0 := fun ω => by
    obtain ⟨X, hX⟩ : ∃ X, A p ω = euclideanCliffordCoordinateEquiv n X :=
      ⟨_, ((euclideanCliffordCoordinateEquiv n).apply_symm_apply _).symm⟩
    have hℓ1 : ℓ ω ((1 : ℝ), (0 : EuclideanPoint n)) = 0 := by
      rw [hℓ]
      simp
    have hℓj : ∀ j, ℓ ω ((0 : ℝ), standardBasisVector j) = euclideanSpaceEquiv n (ω : 𝔼) j :=
      fun j => by
        rw [hℓ]
        simp [standardBasisVector, Pi.single_apply]
    have hM : ∀ j (a : EuclideanCliffordAlgebra n), cliffordCoordinateMulι j
        (euclideanCliffordCoordinateEquiv n a) = euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * a) := fun j a => by
      simp [cliffordCoordinateMulι]
    have hv : euclideanSpaceEquiv n (ω : 𝔼) =
        ∑ j, euclideanSpaceEquiv n (ω : 𝔼) j • standardBasisVector j := by
      funext i
      simp [standardBasisVector, Pi.single_apply, Finset.sum_apply]
    rw [hK']
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', hℓ1, hℓj, zero_smul, one_smul, zero_sub, sub_zero, map_smul]
    rw [hB]
    simp only
    rw [hX, cliffordMulCoord_apply]
    simp only [hM]
    have hs : ∑ j, euclideanSpaceEquiv n (ω : 𝔼) j • euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * X) =
        euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (ω : 𝔼)) * X) := by
      conv_rhs => rw [hv]
      simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
    rw [hs, neg_add_cancel]
  simp only [ContinuousLinearMap.integral_apply hI]
  simp_rw [← (cliffordCoordinateMulι _).integral_comp_comm (hIv _)]
  rw [← MeasureTheory.integral_finsetSum _ fun j _ => (cliffordCoordinateMulι j).integrable_comp (hIv _),
    ← MeasureTheory.integral_add (hIv _) (MeasureTheory.integrable_finsetSum _ fun j _ =>
      (cliffordCoordinateMulι j).integrable_comp (hIv _))]
  simp_rw [hsum0]
  exact MeasureTheory.integral_zero _ _

/-! ## The exponential -/

/-- **The monogenic exponential in the direction `t ≠ 0`** [BDS82, 15.2, pp. 116–117], the CK extension of
`e^{⟨x, t⟩}`: `ψ_u(exp(⟨x, t⟩ + i x₀ |t|))`, `u = t/|t|`. For `t = (1, …, 1)` it is the source's
`exp(x)`, the CK extension of `e^{x₁ + ⋯ + xₘ}`. -/
def expPlaneWave {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  planeWaveHom (unitSphereNormalize ht)
    (Complex.exp (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p))

/-- **The exponential is monogenic** in `(x₀, x)` (`smoothCKDirac_monogenicPlaneWave_of_ne_zero`). -/
theorem smoothCKDirac_expPlaneWave {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (expPlaneWave ht) p = 0 :=
  smoothCKDirac_monogenicPlaneWave_of_ne_zero ht (Complex.differentiable_exp _)

/-- **On `x₀ = 0` the exponential is `e^{⟨x, t⟩}`**: it is the CK extension of that function. -/
theorem expPlaneWave_zero_fst {t : 𝔼} (ht : t ≠ 0) (x : EuclideanPoint n) :
    expPlaneWave ht (0, x) =
      algebraMap ℝ (EuclideanCliffordAlgebra n) (Real.exp (∑ j, x j * euclideanSpaceEquiv n t j)) := by
  rw [expPlaneWave, norm_mul_planeWaveCoord_unitSphereNormalize]
  simp only [zero_mul, Complex.ofReal_zero, add_zero, ← Complex.ofReal_exp]
  exact (planeWaveHom (unitSphereNormalize ht)).commutes _

/-- **`exp(p + q) = exp(p) exp(q)`** [BDS82, 15.2, pp. 116–117]: `ψ_u` is a ring homomorphism and the
plane-wave variable is linear. -/
theorem expPlaneWave_add {t : 𝔼} (ht : t ≠ 0) (p q : ℝ × EuclideanPoint n) :
    expPlaneWave ht (p + q) = expPlaneWave ht p * expPlaneWave ht q := by
  simp only [expPlaneWave, map_add, mul_add, Complex.exp_add, map_mul]

/-- `exp(0) = 1` [BDS82, 15.2, pp. 116–117]. -/
theorem expPlaneWave_zero {t : 𝔼} (ht : t ≠ 0) : expPlaneWave ht 0 = 1 := by
  simp [expPlaneWave]

/-- The values of the exponential commute: `exp(p) exp(q) = exp(q) exp(p)` [BDS82, 15.2, pp. 116–117]. -/
theorem expPlaneWave_mul_comm {t : 𝔼} (ht : t ≠ 0) (p q : ℝ × EuclideanPoint n) :
    expPlaneWave ht p * expPlaneWave ht q = expPlaneWave ht q * expPlaneWave ht p := by
  rw [← expPlaneWave_add, ← expPlaneWave_add, add_comm]

/-- **The exponential has no zeros** [BDS82, 15.2, pp. 116–117]: `exp(p) exp(−p) = 1`, so `exp(p)` is a unit. -/
theorem isUnit_expPlaneWave {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    IsUnit (expPlaneWave ht p) :=
  ⟨⟨expPlaneWave ht p, expPlaneWave ht (-p),
    by rw [← expPlaneWave_add, add_neg_cancel, expPlaneWave_zero],
    by rw [← expPlaneWave_add, neg_add_cancel, expPlaneWave_zero]⟩, rfl⟩

/-- **The exponential is periodic in `x₀` with period `2π/|t|`** [BDS82, 15.2, pp. 116–117], the
source's real period `2π/√m` for `t = (1, …, 1)`: the increment adds `2π i` to the exponent. -/
theorem expPlaneWave_add_period {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    expPlaneWave ht (p + (2 * Real.pi / ‖t‖, 0)) = expPlaneWave ht p := by
  rw [expPlaneWave_add]
  have h0 : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  have hper : expPlaneWave ht (2 * Real.pi / ‖t‖, 0) = 1 := by
    rw [expPlaneWave, norm_mul_planeWaveCoord_unitSphereNormalize]
    have : ((2 * Real.pi / ‖t‖ * ‖t‖ : ℝ) : ℂ) * I = 2 * Real.pi * I := by
      rw [div_mul_cancel₀ _ h0]; push_cast; ring
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero, zero_add, this,
      Complex.exp_two_pi_mul_I, map_one]
  rw [hper, mul_one]

end CliffordAnalysis
