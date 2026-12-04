/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HilbertDiracBoundary

/-!
# The Poisson transform of the half space and its conjugate

[BDKDE05b, §3] in the CK model (`Cl_{0,m}`-valued functions of `(x₀, x)`, `e₀` read as the
identity, the Cauchy–Riemann operator `∂₀ + ∂`): for a Clifford-valued test function `f` on `ℝ^m`
and the Cauchy kernel `E(x₀, x) = (1/a_{m+1})(x₀ − x)/|x₀ + x|^{m+1}` (`cauchyKernelE`), the
Poisson and conjugate Poisson kernels are
`P(x₀, u) = E(x₀, u) − E(−x₀, u) = (1/a_{m+1}) 2x₀/|x₀ + u|^{m+1}` and
`Q(x₀, u) = E(x₀, u) + E(−x₀, u) = −(1/a_{m+1}) 2u/|x₀ + u|^{m+1}` (`cauchyKernelE_sub_neg`,
`cauchyKernelE_add_neg`), and

* `halfSpace_conjugateSystem` — `U = P(x₀, ·) ∗ f` and `V = Q(x₀, ·) ∗ f` solve the conjugate system
  `∂₀V + ∂U = 0`, `∂V + ∂₀U = 0` in `x₀ > 0`, their sum is twice the Cauchy integral, a monogenic
  function, and as `x₀ → 0+`, `U → f` and `V → H[f]`, the principal value Hilbert transform: the
  Hilbert transform is the boundary value of the conjugate harmonic of the Poisson transform.

The system is proved from the monogenicity of `C` on both sides of `x₀ = 0`: with
`C̃(x₀, x) = C(−x₀, x)`, `(∂₀ − ∂)C̃ = 0`, and `U = C − C̃`, `V = C + C̃`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Linearity and reflection of the CK operators -/

/-- **The conjugate system from two-sided monogenicity**: if `F` is monogenic at `p` and at its
reflection `(−x₀, x)`, then `U = F − F̃`, `V = F + F̃`, `F̃(x₀, x) = F(−x₀, x)`, solve
`∂₀V + ∂U = 0` and `∂V + ∂₀U = 0` at `p`. -/
theorem conjugateSystem_sub_add_reflect {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : SmoothCKMonogenicAt F p)
    (hFr : SmoothCKMonogenicAt F (-p.1, p.2)) :
    smoothCKTimeDerivative (fun q => F q + F (-q.1, q.2)) p +
        smoothCKSpatialDirac (fun q => F q - F (-q.1, q.2)) p = 0 ∧
      smoothCKSpatialDirac (fun q => F q + F (-q.1, q.2)) p +
        smoothCKTimeDerivative (fun q => F q - F (-q.1, q.2)) p = 0 := by
  have hd : DifferentiableAt ℝ (ckCoordinates F) p := hF.1.differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ (ckCoordinates fun q => F (-q.1, q.2)) p :=
    differentiableAt_reflect (hFr.1.differentiableAt (by simp))
  have h1 := hF.2
  have h2 := hFr.2
  simp only [smoothCKDirac] at h1 h2
  rw [smoothCKTimeDerivative_add_apply hd hdr, smoothCKSpatialDirac_sub_apply hd hdr,
    smoothCKSpatialDirac_add_apply hd hdr, smoothCKTimeDerivative_sub_apply hd hdr,
    smoothCKTimeDerivative_comp_neg]
  have hs : smoothCKSpatialDirac (fun q => F (-q.1, q.2)) p =
      smoothCKSpatialDirac F (-p.1, p.2) := rfl
  rw [hs]
  constructor
  · linear_combination (norm := abel) h1 - h2
  · linear_combination (norm := abel) h1 + h2

/-! ## The conjugate system in the upper half space -/

/-- **[BDKDE05b, §3], pp. 5–6**, in the CK model, `n ≥ 1`: for a Clifford-valued test function
`f`, the Poisson transform `U = P(x₀, ·) ∗ f` and the conjugate Poisson transform
`V = Q(x₀, ·) ∗ f` solve the conjugate system `∂₀V + ∂U = 0`, `∂V + ∂₀U = 0` in `x₀ > 0`, add up to
twice the Cauchy integral `C[f] = E(x₀, ·) ∗ f`, which is monogenic there, and as `x₀ → 0+`,
`U → f` and `V → H[f]`, the principal value Hilbert transform. -/
theorem halfSpace_conjugateSystem (hn : 1 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f))
    {U V C : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hU : U = fun p => (𝔈).symm (∫ y, 𝔈 ((cauchyKernelE n (p.1, p.2 - y) -
      cauchyKernelE n (-p.1, p.2 - y)) * f y)))
    (hV : V = fun p => (𝔈).symm (∫ y, 𝔈 ((cauchyKernelE n (p.1, p.2 - y) +
      cauchyKernelE n (-p.1, p.2 - y)) * f y)))
    (hC : C = fun p => (𝔈).symm (∫ y, 𝔈 (cauchyKernelE n (p.1, p.2 - y) * f y))) :
    (∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0) ∧
      (∀ p, 0 < p.1 → U p + V p = (2 : ℝ) • C p) ∧
      SmoothCKMonogenicOnNhd C {p | 0 < p.1} ∧
      ∀ x : EuclideanPoint n,
        Tendsto (fun x₀ : ℝ => 𝔈 (U (x₀, x))) (𝓝[>] 0) (𝓝 (𝔈 (f x))) ∧
        Tendsto (fun x₀ : ℝ => 𝔈 (V (x₀, x))) (𝓝[>] 0)
          (𝓝 (𝔈 (hilbertTransform n f x))) := by
  set σ := (sphereMeasure (n + 1)).real univ
  set G := cliffordCauchyTransform (cliffordCoordinates f)
  have hCG : C = fun p => σ⁻¹ • G p := by
    rw [hC]; funext p
    rw [cauchyTransform_eq_ckCoordinates, map_smul]
    simp [ckCoordinates, G, σ]
  -- `C` is monogenic off `x₀ = 0`
  have hGm := smoothCKMonogenicOnNhd_cliffordCauchyTransform
    (CliffordSmooth.continuous_cliffordCoordinates hf) hfc
  have hCm : ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 → SmoothCKMonogenicAt C p := fun p hp => by
    have hGp : SmoothCKMonogenicAt G p := hGm p (fun ⟨t, _, ht⟩ => hp (by rw [← ht]))
    refine (hGp.mul_const (algebraMap ℝ _ σ⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
    show G q * _ = C q
    rw [hCG, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  -- `U = C − C̃`, `V = C + C̃` off `x₀ = 0`
  have hsplit : ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 →
      U p = C p - C (-p.1, p.2) ∧ V p = C p + C (-p.1, p.2) := fun p hp => by
    have i1 := integrable_cauchyKernelE_sub_mul hf hfc hp p.2
    have i2 := integrable_cauchyKernelE_sub_mul hf hfc (neg_ne_zero.2 hp) p.2
    rw [hU, hV, hC]
    simp only [sub_mul, add_mul, map_sub, map_add]
    rw [integral_sub i1 i2, integral_add i1 i2, map_sub, map_add]
    exact ⟨rfl, rfl⟩
  have hUe : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      U =ᶠ[𝓝 p] fun q => C q - C (-q.1, q.2) := fun p hp => by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    exact (hsplit q (ne_of_gt hq)).1
  have hVe : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      V =ᶠ[𝓝 p] fun q => C q + C (-q.1, q.2) := fun p hp => by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    exact (hsplit q (ne_of_gt hq)).2
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => hCm p (ne_of_gt hp), fun x => ?_⟩
  · obtain ⟨h1, h2⟩ := conjugateSystem_sub_add_reflect (hCm p (ne_of_gt hp))
      (hCm (-p.1, p.2) (by simp only; linarith))
    rw [smoothCKTimeDerivative_congr_of_eventuallyEq (hVe p hp),
      smoothCKSpatialDirac_congr_of_eventuallyEq (hUe p hp),
      smoothCKSpatialDirac_congr_of_eventuallyEq (hVe p hp),
      smoothCKTimeDerivative_congr_of_eventuallyEq (hUe p hp)]
    exact ⟨h1, h2⟩
  · obtain ⟨e1, e2⟩ := hsplit p (ne_of_gt hp)
    rw [e1, e2, two_smul]
    abel
  · obtain ⟨h, hpv, hplus, hminus⟩ := tendsto_cauchyTransform_plemelj hn hf hfc x
    have hneg : Tendsto (fun x₀ : ℝ => ∫ y, 𝔈 (cauchyKernelE n (-x₀, x - y) * f y)) (𝓝[>] 0)
        (𝓝 (-(1 / 2 : ℝ) • 𝔈 (f x) + (1 / 2 : ℝ) • h)) := by
      have hm : Tendsto (fun x₀ : ℝ => -x₀) (𝓝[>] 0) (𝓝[<] 0) := by
        have := tendsto_neg_nhdsGT (a := (0 : ℝ))
        simpa using this
      exact hminus.comp hm
    have hHT : 𝔈 (hilbertTransform n f x) = h := by
      have := tendsto_hilbertTransform hn hf hfc x
      exact tendsto_nhds_unique this hpv
    have hev : ∀ᶠ x₀ in 𝓝[>] (0 : ℝ), 𝔈 (U (x₀, x)) =
        (∫ y, 𝔈 (cauchyKernelE n (x₀, x - y) * f y)) -
          ∫ y, 𝔈 (cauchyKernelE n (-x₀, x - y) * f y) := by
      filter_upwards [self_mem_nhdsWithin] with x₀ hx₀
      rw [(hsplit (x₀, x) (ne_of_gt hx₀)).1, hC]
      simp
    have hev' : ∀ᶠ x₀ in 𝓝[>] (0 : ℝ), 𝔈 (V (x₀, x)) =
        (∫ y, 𝔈 (cauchyKernelE n (x₀, x - y) * f y)) +
          ∫ y, 𝔈 (cauchyKernelE n (-x₀, x - y) * f y) := by
      filter_upwards [self_mem_nhdsWithin] with x₀ hx₀
      rw [(hsplit (x₀, x) (ne_of_gt hx₀)).2, hC]
      simp
    refine ⟨((hplus.sub hneg).congr' (hev.mono fun _ h => h.symm)).trans ?_,
      ((hplus.add hneg).congr' (hev'.mono fun _ h => h.symm)).trans ?_⟩
    · exact le_of_eq (congrArg 𝓝 (by module))
    · rw [hHT]; exact le_of_eq (congrArg 𝓝 (by module))

end CliffordAnalysis
