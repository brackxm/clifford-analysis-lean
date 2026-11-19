/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.EvenCliffordFourierOperators
public import CliffordAnalysis.Hardy.DiracEigenBessel
public import ClassicalAnalysis.Calculus.TwoVariableDerivatives

/-!
# Closed forms of the even-dimensional Clifford–Fourier kernel

[BDeSS10, §6, pp. 726–727].  With `w = x ∧ ξ`, `|w|² = |x|²|ξ|² − ⟨x, ξ⟩²` (`wedgeNormSq`) and
`t = ⟨x, ξ⟩`, the operator `Γ_ξ` (`kernelGamma`) maps a kernel `F(|w|², t) + G(|w|², t) (x ∧ ξ)`
(`scalarBivectorKernel F G`) to a kernel of the same shape: from `Γ_ξ[t] = x ∧ ξ`,
`Γ_ξ[|w|²] = −2t (x ∧ ξ)`, `Γ_ξ[x ∧ ξ] = (m − 1)t + (m − 2)(x ∧ ξ)` and `(x ∧ ξ)² = −|w|²`,

`Γ_ξ[F + G (x ∧ ξ)] = −|w|²(∂_t G − 2t ∂_q G) + (m − 1)t G + (∂_t F − 2t ∂_q F + (m − 2) G)(x ∧ ξ)`.

Iterating this calculus through `Q(−Γ_ξ + c)` (`kernelOddShift`) on the even and odd parts
`Φ_ν(|w|²)` and `Φ_{ν+1}(|w|²)/(m − 1) (x ∧ ξ)` of the Fourier–Bessel kernel `J(x ∧ ξ)`
(`Φ_μ = besselProfile μ`, `ν = (m − 3)/2`) gives the kernel `evenCliffordFourierKernel m σ` in
closed form, first in the entire `Φ`-form, valid everywhere, and then, where `|w| > 0`, in the
Bessel functions `J_μ(|w|)` (`besselJ`, with its closed forms in
`ClassicalAnalysis/SpecialFunctions/BesselFunction.lean`) of the paper.

## Main results

* `kernelGamma_scalarBivectorKernel` — **the `(F, G)` calculus**; `kernelOddShift_succ_of_eq`, one
  factor `−Γ_ξ + c` of `Q(−Γ_ξ + c)` in it.
* `kernelGamma_euclideanVec`, `kernelGamma_inner`, `kernelGamma_euclideanWedge_swap`,
  `kernelGamma_euclideanWedge_swap_four` (**(11)**), `kernelGamma_wedgeNormSq`,
  `kernelGamma_sqrt_wedgeNormSq`
  (**(12)**), `kernelGamma_wedgeNormSq_eq_sqrt` — the actions of `Γ_ξ` displayed on p. 727.
* `kernelEvenPart_fourierBesselKernel_besselJ`, `kernelOddPart_fourierBesselKernel_besselJ` — the
  even and odd parts of `J(x ∧ ξ)` in Theorem 1; `fourierBesselKernel_besselJ` — `J(x ∧ ξ)` itself.
* `evenCliffordFourierKernel_two` — **§6.1**, `m = 2`: `K_σ = exp(−σ (x ∧ ξ))`, [BDeSS06]'s
  kernel; `fourierBesselKernel_two` — there `J(x ∧ ξ) = exp(x ∧ ξ)`.
* `evenCliffordFourierKernel_four` — **§6.2**, `m = 4`:
  `K_σ = √(π/2) |w|^{−1/2} ((1 + σ⟨x, ξ⟩) J_{1/2}(|w|) + (ξ ∧ x)/|w| J_{3/2}(|w|) ⟨x, ξ⟩)`.
* `evenCliffordFourierKernel_six` — **§6.3**, `m = 6`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The `(F, G)` calculus -/

/-- `−∑_{i<j} eᵢeⱼ (ξᵢ Aⱼ − ξⱼ Aᵢ) = −ξ ∑ⱼ eⱼ Aⱼ − ∑ⱼ ξⱼ Aⱼ`: `Γ = −ξ∂_ξ − E_ξ`. -/
theorem sum_sum_Ioi_generator_mul (ξ : E) (A : Fin m → EuclideanCliffordAlgebra m) :
    -∑ i, ∑ j ∈ Finset.Ioi i, euclideanCliffordGenerator i * euclideanCliffordGenerator j *
        (ξ i • A j - ξ j • A i) =
      -(euclideanVec ξ * ∑ j, euclideanCliffordGenerator j * A j) - ∑ j, ξ j • A j := by
  set f : Fin m → Fin m → EuclideanCliffordAlgebra m := fun i j =>
    ξ i • (euclideanCliffordGenerator i * euclideanCliffordGenerator j * A j)
  have hfull : euclideanVec ξ * ∑ j, euclideanCliffordGenerator j * A j = ∑ i, ∑ j, f i j := by
    rw [← sum_smul_euclideanVec_single ξ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [euclideanVec_single, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, smul_mul_assoc, mul_assoc]
  have hsplit : ∀ i, ∑ j, f i j =
      ∑ j ∈ Finset.Iio i, f i j + f i i + ∑ j ∈ Finset.Ioi i, f i j := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j < i)]
    have h1 : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
    have h2 : Finset.univ.filter (fun j => ¬ j < i) = insert i (Finset.Ioi i) := by
      ext j; simp [le_iff_eq_or_lt]
    rw [h1, h2, Finset.sum_insert (by simp), add_assoc]
  have hswap : ∑ i, ∑ j ∈ Finset.Iio i, f i j = ∑ i, ∑ j ∈ Finset.Ioi i, f j i := by
    refine Finset.sum_comm' fun i j => ?_
    simp
  have hdiag : ∀ i, f i i = -(ξ i • A i) := fun i => by
    simp [f, euclideanCliffordGenerator_sq]
  have hS : ∑ i, ∑ j ∈ Finset.Ioi i, f j i + ∑ i, ∑ j ∈ Finset.Ioi i, f i j =
      ∑ i, ∑ j ∈ Finset.Ioi i, euclideanCliffordGenerator i * euclideanCliffordGenerator j *
        (ξ i • A j - ξ j • A i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
    have hji : euclideanCliffordGenerator j * euclideanCliffordGenerator i =
        -(euclideanCliffordGenerator i * euclideanCliffordGenerator j) :=
      eq_neg_of_add_eq_zero_right (euclideanCliffordGenerator_anticommute hij)
    simp only [f, hji, mul_sub, mul_smul_comm, neg_mul, smul_neg]
    abel
  rw [hfull]
  simp_rw [hsplit, Finset.sum_add_distrib, hswap, hdiag]
  rw [← hS, Finset.sum_neg_distrib]
  abel

/-- `Γ_ξ k = −ξ ∑ⱼ eⱼ ∂_{ξⱼ}k − ∑ⱼ ξⱼ ∂_{ξⱼ}k` for a kernel with real Clifford derivatives
`∂_{ξⱼ}k = Dⱼ`. -/
theorem kernelGamma_eq_of_fderiv {k : E × E → CliffordCoordVec m} {p : E × E}
    {D : Fin m → EuclideanCliffordAlgebra m}
    (hD : ∀ j, fderiv ℝ k p (0, EuclideanSpace.single j 1) = cliffordC m (D j)) :
    kernelGamma k p =
      cliffordC m (-(euclideanVec p.2 * ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) * D j) -
        ∑ j, p.2 j • D j) := by
  simp_rw [euclideanVec_single]
  rw [← sum_sum_Ioi_generator_mul, kernelGamma]
  simp only [unitVec, hD, Complex.coe_smul, ← map_smul, ← map_sub, cliffordMulC_cliffordC,
    ← map_sum, ← map_neg]

/-- The kernel `F(|x ∧ ξ|², ⟨x, ξ⟩) + G(|x ∧ ξ|², ⟨x, ξ⟩) (x ∧ ξ)`. -/
def scalarBivectorKernel (F G : ℝ × ℝ → ℝ) (p : E × E) : CliffordCoordVec m :=
  cliffordC m (F (wedgeNormSq p.1 p.2, ⟪p.1, p.2⟫) • 1 +
    G (wedgeNormSq p.1 p.2, ⟪p.1, p.2⟫) • euclideanWedge p.1 p.2)

/-- The kernel through `cliffordC m 1` and `euclideanWedgeCL`. -/
theorem scalarBivectorKernel_eq (F G : ℝ × ℝ → ℝ) (p : E × E) :
    scalarBivectorKernel F G p = F (wedgeNormSq p.1 p.2, ⟪p.1, p.2⟫) • cliffordC m 1 +
      G (wedgeNormSq p.1 p.2, ⟪p.1, p.2⟫) • euclideanWedgeCL m p.1 p.2 := by
  rw [scalarBivectorKernel, map_add, map_smul, map_smul, euclideanWedgeCL_apply]

/-- The derivative of the kernel along `s ↦ (x, ξ + s b)`. -/
theorem hasDerivAt_scalarBivectorKernel_line {F G : ℝ × ℝ → ℝ} {Fq Ft Gq Gt : ℝ} (x ξ b : E)
    (hF : HasFDerivAt F (Fq • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x ξ, ⟪x, ξ⟫))
    (hG : HasFDerivAt G (Gq • ContinuousLinearMap.fst ℝ ℝ ℝ + Gt • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x ξ, ⟪x, ξ⟫)) :
    HasDerivAt (fun s : ℝ => scalarBivectorKernel F G (x, ξ + s • b))
      (cliffordC m ((Fq * wedgeNormSqDeriv x ξ 0 b + Ft * ⟪x, b⟫) • 1 +
        (Gq * wedgeNormSqDeriv x ξ 0 b + Gt * ⟪x, b⟫) • euclideanWedge x ξ +
          G (wedgeNormSq x ξ, ⟪x, ξ⟫) • euclideanWedge x b)) 0 := by
  have hq := hasDerivAt_wedgeNormSq_line x ξ 0 b
  simp only [smul_zero, add_zero] at hq
  have hξ : HasDerivAt (fun s : ℝ => ξ + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add ξ
  have ht : HasDerivAt (fun s : ℝ => ⟪x, ξ + s • b⟫) ⟪x, b⟫ 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).inner ℝ hξ
  have hz : HasDerivAt (fun s : ℝ => (wedgeNormSq x (ξ + s • b), ⟪x, ξ + s • b⟫))
      (wedgeNormSqDeriv x ξ 0 b, ⟪x, b⟫) 0 := hq.prodMk ht
  have hz0 : (wedgeNormSq x (ξ + (0 : ℝ) • b), ⟪x, ξ + (0 : ℝ) • b⟫) =
      (wedgeNormSq x ξ, ⟪x, ξ⟫) := by
    simp
  have h0 := (hF.comp_hasDerivAt_of_eq (0 : ℝ) hz hz0.symm).smul_const (cliffordC m 1)
  have h1 := hG.comp_hasDerivAt_of_eq (0 : ℝ) hz hz0.symm
  have hW : HasDerivAt (fun s : ℝ => euclideanWedgeCL m x (ξ + s • b))
      (euclideanWedgeCL m x b) 0 := by
    exact (euclideanWedgeCL m x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hξ
  have h := h0.add (h1.smul hW)
  simp only [scalarBivectorKernel_eq]
  refine h.congr_deriv ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply,
    zero_smul, add_zero, map_add, map_smul, euclideanWedgeCL_apply]
  abel

/-- The kernel is differentiable where `F` and `G` are. -/
theorem differentiableAt_scalarBivectorKernel {F G : ℝ × ℝ → ℝ} {p : E × E}
    (hF : DifferentiableAt ℝ F (wedgeNormSq p.1 p.2, ⟪p.1, p.2⟫))
    (hG : DifferentiableAt ℝ G (wedgeNormSq p.1 p.2, ⟪p.1, p.2⟫)) :
    DifferentiableAt ℝ (scalarBivectorKernel F G) p := by
  have hq : DifferentiableAt ℝ (fun p : E × E => wedgeNormSq p.1 p.2) p :=
    (hasTemperateGrowth_wedgeNormSq.1.differentiable (by simp)) p
  have ht : DifferentiableAt ℝ (fun p : E × E => ⟪p.1, p.2⟫) p :=
    (hasTemperateGrowth_inner_prod.1.differentiable (by simp)) p
  have hz := hq.prodMk ht
  have hW : DifferentiableAt ℝ (fun p : E × E => euclideanWedgeCL m p.1 p.2) p :=
    ((hasTemperateGrowth_bilinear_prod (euclideanWedgeCL m)).1.differentiable (by simp)) p
  have h := ((hF.comp p hz).smul_const (cliffordC m 1)).add ((hG.comp p hz).smul hW)
  have he : scalarBivectorKernel F G = fun p : E × E =>
      F (wedgeNormSq p.1 p.2, ⟪p.1, p.2⟫) • cliffordC m 1 +
        G (wedgeNormSq p.1 p.2, ⟪p.1, p.2⟫) • euclideanWedgeCL m p.1 p.2 := by
    funext p; exact scalarBivectorKernel_eq F G p
  rw [he]
  exact h

/-- The derivative of the kernel in the direction `(0, b)`. -/
theorem fderiv_scalarBivectorKernel {F G : ℝ × ℝ → ℝ} {Fq Ft Gq Gt : ℝ} (x ξ b : E)
    (hF : HasFDerivAt F (Fq • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x ξ, ⟪x, ξ⟫))
    (hG : HasFDerivAt G (Gq • ContinuousLinearMap.fst ℝ ℝ ℝ + Gt • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x ξ, ⟪x, ξ⟫)) :
    fderiv ℝ (scalarBivectorKernel F G) (x, ξ) (0, b) =
      cliffordC m ((Fq * wedgeNormSqDeriv x ξ 0 b + Ft * ⟪x, b⟫) • 1 +
        (Gq * wedgeNormSqDeriv x ξ 0 b + Gt * ⟪x, b⟫) • euclideanWedge x ξ +
          G (wedgeNormSq x ξ, ⟪x, ξ⟫) • euclideanWedge x b) := by
  have hK := differentiableAt_scalarBivectorKernel (p := (x, ξ)) hF.differentiableAt
    hG.differentiableAt
  have hℓ : HasDerivAt (fun s : ℝ => (x, ξ) + s • ((0 : E), b)) ((0 : E), b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : E), b)).const_add (x, ξ)
  have h1 := (show DifferentiableAt ℝ (scalarBivectorKernel F G)
    ((x, ξ) + (0 : ℝ) • ((0 : E), b)) by simpa using hK).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hℓ
  have h2 := hasDerivAt_scalarBivectorKernel_line x ξ b hF hG
  simp only [zero_smul, add_zero] at h1
  refine h1.unique ?_
  convert h2 using 1
  funext s
  simp

/-- **The `(F, G)` calculus**: `Γ_ξ[F + G (x ∧ ξ)] = A + B (x ∧ ξ)` with
`A = −|w|²(∂_t G − 2t ∂_q G) + (m − 1)t G`, `B = ∂_t F − 2t ∂_q F + (m − 2) G`, the partial
derivatives `∂_q F = Fq`, `∂_t F = Ft`, `∂_q G = Gq`, `∂_t G = Gt` taken at `(|w|², t)`. -/
theorem kernelGamma_scalarBivectorKernel {F G : ℝ × ℝ → ℝ} {Fq Ft Gq Gt : ℝ} (x ξ : E)
    (hF : HasFDerivAt F (Fq • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x ξ, ⟪x, ξ⟫))
    (hG : HasFDerivAt G (Gq • ContinuousLinearMap.fst ℝ ℝ ℝ + Gt • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x ξ, ⟪x, ξ⟫)) :
    kernelGamma (scalarBivectorKernel F G) (x, ξ) =
      cliffordC m ((-(wedgeNormSq x ξ) * (Gt - 2 * ⟪x, ξ⟫ * Gq) +
          ((m : ℝ) - 1) * ⟪x, ξ⟫ * G (wedgeNormSq x ξ, ⟪x, ξ⟫)) • 1 +
        (Ft - 2 * ⟪x, ξ⟫ * Fq + ((m : ℝ) - 2) * G (wedgeNormSq x ξ, ⟪x, ξ⟫)) •
            euclideanWedge x ξ) := by
  rw [kernelGamma_eq_of_fderiv (fun j => fderiv_scalarBivectorKernel x ξ _ hF hG)]
  congr 1
  set g := G (wedgeNormSq x ξ, ⟪x, ξ⟫)
  set t := ⟪x, ξ⟫
  set w := euclideanWedge x ξ with hw
  have hd : ∀ j, wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j (1 : ℝ)) =
      (2 * ‖x‖ ^ 2) * ξ j - (2 * t) * x j := fun j => by
    simp [wedgeNormSqDeriv, EuclideanSpace.inner_single_right, t]
  have hx : ∀ j, ⟪x, EuclideanSpace.single j (1 : ℝ)⟫ = x j := fun j => by
    simp [EuclideanSpace.inner_single_right]
  have hξξ' : ∑ j, ξ j * ξ j = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [sq]
  have hξx' : ∑ j, ξ j * x j = t := by simp [t, PiLp.inner_apply, mul_comm]
  have hξw : ∑ j, ξ j • euclideanWedge x (EuclideanSpace.single j (1 : ℝ)) = w := by
    have : ∀ j, ξ j • euclideanWedge x (EuclideanSpace.single j (1 : ℝ)) =
        euclideanVec x * (ξ j • euclideanVec (EuclideanSpace.single j (1 : ℝ))) + (ξ j * x j) •
            1 := fun j => by
      rw [euclideanWedge_eq, hx, Algebra.algebraMap_eq_smul_one, smul_add, mul_smul_comm, smul_smul]
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_smul,
      sum_smul_euclideanVec_single, hξx', hw, euclideanWedge_eq, Algebra.algebraMap_eq_smul_one]
    rfl
  have h1 : ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
      ((Fq * wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j 1) +
          Ft * ⟪x, EuclideanSpace.single j (1 : ℝ)⟫) • 1 +
        (Gq * wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j 1) +
          Gt * ⟪x, EuclideanSpace.single j (1 : ℝ)⟫) • w +
        g • euclideanWedge x (EuclideanSpace.single j 1)) =
      (2 * ‖x‖ ^ 2 * Fq) • euclideanVec ξ + (Ft - 2 * t * Fq) • euclideanVec x +
        ((2 * ‖x‖ ^ 2 * Gq) • euclideanVec ξ + (Gt - 2 * t * Gq) • euclideanVec x) * w +
          g • (((m : ℝ) - 1) • euclideanVec x) := by
    have : ∀ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        ((Fq * wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j 1) +
            Ft * ⟪x, EuclideanSpace.single j (1 : ℝ)⟫) • 1 +
          (Gq * wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j 1) +
            Gt * ⟪x, EuclideanSpace.single j (1 : ℝ)⟫) • w +
          g • euclideanWedge x (EuclideanSpace.single j 1)) =
        (2 * ‖x‖ ^ 2 * Fq) • (ξ j • euclideanVec (EuclideanSpace.single j (1 : ℝ))) +
          (Ft - 2 * t * Fq) • (x j • euclideanVec (EuclideanSpace.single j (1 : ℝ))) +
          ((2 * ‖x‖ ^ 2 * Gq) • (ξ j • euclideanVec (EuclideanSpace.single j (1 : ℝ))) +
            (Gt - 2 * t * Gq) • (x j • euclideanVec (EuclideanSpace.single j (1 : ℝ)))) * w +
          g • (euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
              euclideanWedge x (EuclideanSpace.single j 1)) := by
      intro j
      rw [hd, hx]
      simp only [mul_add, mul_smul_comm, mul_one, add_mul, smul_mul_assoc]
      module
    rw [Finset.sum_congr rfl fun j _ => this j]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.smul_sum,
      sum_smul_euclideanVec_single, sum_euclideanVec_single_mul_euclideanWedge_single]
  have h2 : ∑ j, ξ j •
      ((Fq * wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j 1) +
          Ft * ⟪x, EuclideanSpace.single j (1 : ℝ)⟫) • 1 +
        (Gq * wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j 1) +
          Gt * ⟪x, EuclideanSpace.single j (1 : ℝ)⟫) • w +
        g • euclideanWedge x (EuclideanSpace.single j 1)) =
      (2 * ‖x‖ ^ 2 * Fq * ‖ξ‖ ^ 2 + (Ft - 2 * t * Fq) * t) • 1 +
        (2 * ‖x‖ ^ 2 * Gq * ‖ξ‖ ^ 2 + (Gt - 2 * t * Gq) * t) • w + g • w := by
    have : ∀ j, ξ j •
        ((Fq * wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j 1) +
            Ft * ⟪x, EuclideanSpace.single j (1 : ℝ)⟫) • 1 +
          (Gq * wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j 1) +
            Gt * ⟪x, EuclideanSpace.single j (1 : ℝ)⟫) • w +
          g • euclideanWedge x (EuclideanSpace.single j 1)) =
        ((2 * ‖x‖ ^ 2 * Fq) * (ξ j * ξ j) + (Ft - 2 * t * Fq) * (ξ j * x j)) •
            (1 : EuclideanCliffordAlgebra m) +
          ((2 * ‖x‖ ^ 2 * Gq) * (ξ j * ξ j) + (Gt - 2 * t * Gq) * (ξ j * x j)) • w +
          g • (ξ j • euclideanWedge x (EuclideanSpace.single j 1)) := by
      intro j
      rw [hd, hx]
      module
    rw [Finset.sum_congr rfl fun j _ => this j]
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, ← Finset.mul_sum,
      hξξ', hξx', hξw]
  rw [h1, h2]
  have hξξ : euclideanVec ξ * euclideanVec ξ = (-‖ξ‖ ^ 2) • (1 : EuclideanCliffordAlgebra m) := by
    rw [euclideanVec_mul_self, Algebra.algebraMap_eq_smul_one]
  have hξx : euclideanVec ξ * euclideanVec x = -w - t • (1 : EuclideanCliffordAlgebra m) := by
    have h := euclideanWedge_eq ξ x
    rw [euclideanWedge_swap, real_inner_comm, Algebra.algebraMap_eq_smul_one] at h
    rw [hw, h]
    abel
  have hww : w * w = (-wedgeNormSq x ξ) • (1 : EuclideanCliffordAlgebra m) := by
    rw [hw, euclideanWedge_mul_self, Algebra.algebraMap_eq_smul_one]
  simp only [mul_add, add_mul, mul_smul_comm, ← mul_assoc, hξξ, hξx, smul_mul_assoc, one_mul,
    sub_mul, neg_mul, hww]
  module

/-- The `(F, G)` calculus as an identity of kernels, for `F`, `G` differentiable everywhere. -/
theorem kernelGamma_scalarBivectorKernel_eq {F G Fq Ft Gq Gt : ℝ × ℝ → ℝ}
    (hF : ∀ z, HasFDerivAt F
      (Fq z • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft z • ContinuousLinearMap.snd ℝ ℝ ℝ) z)
    (hG : ∀ z, HasFDerivAt G
      (Gq z • ContinuousLinearMap.fst ℝ ℝ ℝ + Gt z • ContinuousLinearMap.snd ℝ ℝ ℝ) z) :
    kernelGamma (scalarBivectorKernel (m := m) F G) =
      scalarBivectorKernel (fun z => -z.1 * (Gt z - 2 * z.2 * Gq z) + ((m : ℝ) - 1) * z.2 * G z)
        (fun z => Ft z - 2 * z.2 * Fq z + ((m : ℝ) - 2) * G z) := by
  funext p
  exact kernelGamma_scalarBivectorKernel p.1 p.2 (hF _) (hG _)

/-- One factor `−Γ_ξ + c` of `Q(−Γ_ξ + c)` in the `(F, G)` calculus. -/
theorem kernelOddShift_succ_of_eq {n : ℕ} {c : ℝ} {k : E × E → CliffordCoordVec m}
    {F G Fq Ft Gq Gt F' G' : ℝ × ℝ → ℝ} (hk : kernelOddShift n c k = scalarBivectorKernel F G)
    (hF : ∀ z, HasFDerivAt F
      (Fq z • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft z • ContinuousLinearMap.snd ℝ ℝ ℝ) z)
    (hG : ∀ z, HasFDerivAt G
      (Gq z • ContinuousLinearMap.fst ℝ ℝ ℝ + Gt z • ContinuousLinearMap.snd ℝ ℝ ℝ) z)
    (hF' : ∀ z, F' z = z.1 * (Gt z - 2 * z.2 * Gq z) - ((m : ℝ) - 1) * z.2 * G z +
      (c + 2 * n + 1) * F z)
    (hG' : ∀ z, G' z = -(Ft z - 2 * z.2 * Fq z) - ((m : ℝ) - 2) * G z + (c + 2 * n + 1) * G z) :
    kernelOddShift (n + 1) c k = scalarBivectorKernel F' G' := by
  funext p
  rw [kernelOddShift, hk, kernelGamma_scalarBivectorKernel_eq hF hG]
  simp only [scalarBivectorKernel, hF', hG']
  rw [← map_smul, ← map_neg, ← map_add]
  congr 1
  module

/-! ## The displayed actions of `Γ_ξ` -/

/-- **`Γ_ξ[ξ] = (m − 1) ξ`** [BDeSS10, p. 727]. -/
theorem kernelGamma_euclideanVec (x ξ : E) :
    kernelGamma (fun p : E × E => cliffordC m (euclideanVec p.2)) (x, ξ) =
      cliffordC m (((m : ℝ) - 1) • euclideanVec ξ) := by
  let L : E →ₗ[ℝ] CliffordCoordVec m :=
    { toFun := fun η => cliffordC m (euclideanVec η)
      map_add' := fun a b => by rw [euclideanVec_add, map_add]
      map_smul' := fun c a => by rw [euclideanVec_smul, map_smul]; rfl }
  have hL : HasFDerivAt (fun p : E × E => cliffordC m (euclideanVec p.2))
      ((LinearMap.toContinuousLinearMap L).comp (ContinuousLinearMap.snd ℝ E E)) (x, ξ) :=
    ((LinearMap.toContinuousLinearMap L).comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt
  rw [kernelGamma_eq_of_fderiv (D := fun j => euclideanVec (EuclideanSpace.single j (1 : ℝ)))
    (fun j => by rw [hL.fderiv]; rfl)]
  have hsq : ∀ j : Fin m, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
      euclideanVec (EuclideanSpace.single j (1 : ℝ)) = -1 := fun j => by
    rw [euclideanVec_single, euclideanCliffordGenerator_sq]
  simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      sum_smul_euclideanVec_single]
  rw [← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm, mul_neg, mul_one]
  congr 1
  module

/-- **`Γ_ξ[⟨ξ, x⟩] = x ∧ ξ`** [BDeSS10, p. 727]. -/
theorem kernelGamma_inner (x ξ : E) :
    kernelGamma (fun p : E × E => cliffordC m (⟪p.2, p.1⟫ • 1)) (x, ξ) =
      cliffordC m (euclideanWedge x ξ) := by
  have he : (fun p : E × E => cliffordC m (⟪p.2, p.1⟫ • 1)) =
      scalarBivectorKernel (fun z => z.2) 0 := by
    funext p; simp [scalarBivectorKernel, real_inner_comm]
  rw [he, kernelGamma_scalarBivectorKernel x ξ
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := id) (φ := fun _ => 1) (fun z => by simp)
      (fun u => hasDerivAt_const u 1) (fun u => hasDerivAt_id u) _)
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 0) (φ := fun _ => 0) (fun z => by simp)
      (fun u => hasDerivAt_const u 0) (fun u => hasDerivAt_const u 0) _)]
  congr 1
  simp

/-- **`Γ_ξ[ξ ∧ x] = −(m − 1)⟨ξ, x⟩ + (m − 2)(ξ ∧ x)`**. -/
theorem kernelGamma_euclideanWedge_swap (x ξ : E) :
    kernelGamma (fun p : E × E => cliffordC m (euclideanWedge p.2 p.1)) (x, ξ) =
      cliffordC m ((-((m : ℝ) - 1) * ⟪ξ, x⟫) • 1 + ((m : ℝ) - 2) • euclideanWedge ξ x) := by
  have he : (fun p : E × E => cliffordC m (euclideanWedge p.2 p.1)) =
      scalarBivectorKernel 0 (fun _ => -1) := by
    funext p; simp [scalarBivectorKernel, euclideanWedge_swap p.1 p.2]
  rw [he, kernelGamma_scalarBivectorKernel x ξ
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 0) (φ := fun _ => 0) (fun z => by simp)
      (fun u => hasDerivAt_const u 0) (fun u => hasDerivAt_const u 0) _)
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => -1) (φ := fun _ => 1) (fun z => by simp)
      (fun u => hasDerivAt_const u 1) (fun u => hasDerivAt_const u (-1)) _),
    euclideanWedge_swap ξ x, real_inner_comm]
  congr 1
  module

/-- **(11)** [BDeSS10, p. 727], `m = 4`:
`Γ_ξ[ξ ∧ x] = Γ_ξ[ξx + ⟨ξ, x⟩] = 3ξx + x ∧ ξ = −3⟨ξ, x⟩ + 2(ξ ∧ x)`. -/
theorem kernelGamma_euclideanWedge_swap_four (x ξ : EuclideanSpace ℝ (Fin 4)) :
    kernelGamma (fun p => cliffordC 4 (euclideanVec p.2 * euclideanVec p.1 + ⟪p.2,
        p.1⟫ • 1)) (x, ξ) =
        cliffordC 4 ((3 : ℝ) • (euclideanVec ξ * euclideanVec x) + euclideanWedge x ξ) ∧
      kernelGamma (fun p => cliffordC 4 (euclideanVec p.2 * euclideanVec p.1 + ⟪p.2,
          p.1⟫ • 1)) (x, ξ) =
        cliffordC 4 ((-3 * ⟪ξ, x⟫) • 1 + (2 : ℝ) • euclideanWedge ξ x) := by
  have he : (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) =>
      cliffordC 4 (euclideanVec p.2 * euclideanVec p.1 + ⟪p.2, p.1⟫ • 1)) =
        fun p => cliffordC 4 (euclideanWedge p.2 p.1) := by
    funext p; rw [euclideanWedge_eq, Algebra.algebraMap_eq_smul_one]
  have h2 : kernelGamma (fun p => cliffordC 4
      (euclideanVec p.2 * euclideanVec p.1 + ⟪p.2, p.1⟫ • 1)) (x, ξ) =
      cliffordC 4 ((-3 * ⟪ξ, x⟫) • 1 + (2 : ℝ) • euclideanWedge ξ x) := by
    rw [he, kernelGamma_euclideanWedge_swap, show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num,
      show ((4 : ℕ) : ℝ) - 2 = 2 by norm_num]
  refine ⟨?_, h2⟩
  rw [h2, euclideanWedge_swap ξ x, euclideanWedge_eq ξ x, Algebra.algebraMap_eq_smul_one]
  congr 1
  module

/-- **`Γ_ξ[|x ∧ ξ|²] = Γ_ξ[|x|²|ξ|² − ⟨x, ξ⟩²] = −2⟨x, ξ⟩ Γ_ξ[⟨x, ξ⟩] = −2⟨x, ξ⟩(x ∧ ξ)`**
[BDeSS10, p. 727]. -/
theorem kernelGamma_wedgeNormSq (x ξ : E) :
    kernelGamma (fun p : E × E => cliffordC m ((‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - ⟪p.1, p.2⟫ ^ 2) • 1))
          (x, ξ) =
        (-2 * ⟪x, ξ⟫) • kernelGamma (fun p : E × E => cliffordC m (⟪p.1, p.2⟫ • 1)) (x, ξ) ∧
      kernelGamma (fun p : E × E => cliffordC m ((‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - ⟪p.1, p.2⟫ ^ 2) • 1))
          (x, ξ) =
        cliffordC m ((-2 * ⟪x, ξ⟫) • euclideanWedge x ξ) := by
  have he : (fun p : E × E => cliffordC m ((‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - ⟪p.1, p.2⟫ ^ 2) • 1)) =
      scalarBivectorKernel (fun z => z.1) 0 := by
    funext p; simp [scalarBivectorKernel, wedgeNormSq]
  have h2 : kernelGamma
      (fun p : E × E => cliffordC m ((‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - ⟪p.1, p.2⟫ ^ 2) • 1)) (x, ξ) =
        cliffordC m ((-2 * ⟪x, ξ⟫) • euclideanWedge x ξ) := by
    rw [he, kernelGamma_scalarBivectorKernel x ξ
      (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 1) (φ := id) (fun z => by simp)
        (fun u => hasDerivAt_id u) (fun u => hasDerivAt_const u 1) _)
      (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 0) (φ := fun _ => 0) (fun z => by simp)
        (fun u => hasDerivAt_const u 0) (fun u => hasDerivAt_const u 0) _)]
    congr 1
    simp
  refine ⟨?_, h2⟩
  have hi : (fun p : E × E => cliffordC m (⟪p.1, p.2⟫ • 1)) =
      fun p : E × E => cliffordC m (⟪p.2, p.1⟫ • 1) := by
    funext p; rw [real_inner_comm]
  rw [h2, hi, kernelGamma_inner, ← map_smul]

/-- **(12)** [BDeSS10, p. 727]: `Γ_ξ[|x ∧ ξ|] = ⟨x, ξ⟩ (ξ ∧ x)/|x ∧ ξ|` where `|x ∧ ξ| > 0`. -/
theorem kernelGamma_sqrt_wedgeNormSq {x ξ : E} (hw : 0 < wedgeNormSq x ξ) :
    kernelGamma (fun p : E × E => cliffordC m (√(wedgeNormSq p.1 p.2) • 1)) (x, ξ) =
      cliffordC m ((⟪x, ξ⟫ / √(wedgeNormSq x ξ)) • euclideanWedge ξ x) := by
  have he : (fun p : E × E => cliffordC m (√(wedgeNormSq p.1 p.2) • 1)) =
      scalarBivectorKernel (fun z => √z.1) 0 := by
    funext p; simp [scalarBivectorKernel]
  have hs : HasDerivAt (fun u => √u) (1 / (2 * √(wedgeNormSq x ξ))) (wedgeNormSq x ξ) :=
    Real.hasDerivAt_sqrt hw.ne'
  have hF : HasFDerivAt (fun z : ℝ × ℝ => √z.1)
      ((1 / (2 * √(wedgeNormSq x ξ))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (wedgeNormSq x ξ, ⟪x, ξ⟫) := by
    exact (hs.comp_hasFDerivAt (wedgeNormSq x ξ, ⟪x, ξ⟫) (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv
      (by ext <;> simp)
  rw [he, kernelGamma_scalarBivectorKernel x ξ hF
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 0) (φ := fun _ => 0) (fun z => by simp)
      (fun u => hasDerivAt_const u 0) (fun u => hasDerivAt_const u 0) _), euclideanWedge_swap ξ x]
  have hp : √(wedgeNormSq x ξ) ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  congr 1
  simp only [Pi.zero_apply]
  field_simp
  module

/-- **`Γ_ξ[|x ∧ ξ|²] = 2|x ∧ ξ| Γ_ξ[|x ∧ ξ|]`** where `|x ∧ ξ| > 0` [BDeSS10, p. 727]. -/
theorem kernelGamma_wedgeNormSq_eq_sqrt {x ξ : E} (hw : 0 < wedgeNormSq x ξ) :
    kernelGamma (fun p : E × E => cliffordC m (wedgeNormSq p.1 p.2 • 1)) (x, ξ) =
      (2 * √(wedgeNormSq x ξ)) • kernelGamma (fun p : E × E => cliffordC m
          (√(wedgeNormSq p.1 p.2) • 1))
        (x, ξ) := by
  rw [kernelGamma_sqrt_wedgeNormSq hw, ← map_smul,
    show (fun p : E × E => cliffordC m (wedgeNormSq p.1 p.2 • 1)) =
      fun p : E × E => cliffordC m ((‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - ⟪p.1, p.2⟫ ^ 2) • 1) from rfl,
    (kernelGamma_wedgeNormSq x ξ).2, euclideanWedge_swap ξ x]
  have hp : √(wedgeNormSq x ξ) ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  have hc : 2 * √(wedgeNormSq x ξ) * (⟪x, ξ⟫ / √(wedgeNormSq x ξ)) = 2 * ⟪x, ξ⟫ := by field_simp
  rw [smul_smul, hc]
  congr 1
  module

/-! ## The even and odd parts of the kernel -/

/-- `(I + S)/2 [J] = Φ_ν(|x ∧ ξ|²)`, as a kernel of the calculus. -/
theorem kernelEvenPart_fourierBesselKernel :
    kernelEvenPart (fourierBesselKernel m) =
      scalarBivectorKernel (fun z => besselProfile (fourierBesselIndex m) z.1) 0 := by
  funext p
  change (1 / 2 : ℝ) • (cliffordC m (fourierBesselKernelR p.1 p.2) +
    cliffordC m (fourierBesselKernelR p.1 (-p.2))) = _
  rw [fourierBesselKernelR_neg_right, fourierBesselKernelR, ← map_add, ← map_smul,
    scalarBivectorKernel]
  congr 1
  simp only [Pi.zero_apply, zero_smul, add_zero]
  module

/-- `(I − S)/2 [J] = Φ_{ν+1}(|x ∧ ξ|²)/(m − 1) (x ∧ ξ)`, as a kernel of the calculus. -/
theorem kernelOddPart_fourierBesselKernel :
    kernelOddPart (fourierBesselKernel m) =
      scalarBivectorKernel 0 (fun z => besselProfile (fourierBesselIndex m + 1) z.1 /
          ((m : ℝ) - 1)) := by
  funext p
  change (1 / 2 : ℝ) • (cliffordC m (fourierBesselKernelR p.1 p.2) -
    cliffordC m (fourierBesselKernelR p.1 (-p.2))) = _
  rw [fourierBesselKernelR_neg_right, fourierBesselKernelR, ← map_sub, ← map_smul,
    scalarBivectorKernel]
  congr 1
  simp only [Pi.zero_apply, zero_smul, zero_add]
  module

/-- `(I + S)/2 [J](x, ξ) = Φ_ν(|x ∧ ξ|²)`, scalar-valued. -/
theorem kernelEvenPart_fourierBesselKernel_apply (x ξ : E) :
    kernelEvenPart (fourierBesselKernel m) (x, ξ) =
      cliffordC m (besselProfile (fourierBesselIndex m) (wedgeNormSq x ξ) • 1) := by
  rw [kernelEvenPart_fourierBesselKernel, scalarBivectorKernel]
  simp

/-- `(I − S)/2 [J](x, ξ) = Φ_{ν+1}(|x ∧ ξ|²)/(m − 1) (x ∧ ξ)`, bivector-valued. -/
theorem kernelOddPart_fourierBesselKernel_apply (x ξ : E) :
    kernelOddPart (fourierBesselKernel m) (x, ξ) =
      cliffordC m ((besselProfile (fourierBesselIndex m + 1) (wedgeNormSq x ξ) / ((m : ℝ) - 1)) •
          euclideanWedge x ξ) := by
  rw [kernelOddPart_fourierBesselKernel, scalarBivectorKernel]
  simp

/-- **Theorem 1, the even part** [BDeSS10, p. 726], `|x ∧ ξ| > 0`:
`(I + S)/2 [J] = 2^{(m−3)/2} Γ((m−1)/2) |w|^{(3−m)/2} J_{(m−3)/2}(|w|)`. -/
theorem kernelEvenPart_fourierBesselKernel_besselJ {x ξ : E} (hw : 0 < wedgeNormSq x ξ) :
    kernelEvenPart (fourierBesselKernel m) (x, ξ) =
      cliffordC m ((2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        √(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ)) •
          1) := by
  rw [kernelEvenPart_fourierBesselKernel_apply, besselProfile_eq_besselJ_sqrt _ hw,
    fourierBesselIndex, show ((m : ℝ) - 3) / 2 + 1 = ((m : ℝ) - 1) / 2 by ring,
    show -(((m : ℝ) - 3) / 2) = (3 - (m : ℝ)) / 2 by ring]
  congr 2
  ring

/-- **Theorem 1, the odd part** [BDeSS10, p. 726], `m ≥ 2`, `|x ∧ ξ| > 0`:
`(I − S)/2 [J] = 2^{(m−3)/2} Γ((m−1)/2) |w|^{(1−m)/2} J_{(m−1)/2}(|w|) (x ∧ ξ)`. -/
theorem kernelOddPart_fourierBesselKernel_besselJ (hm : 2 ≤ m) {x ξ : E}
    (hw : 0 < wedgeNormSq x ξ) :
    kernelOddPart (fourierBesselKernel m) (x, ξ) =
      cliffordC m ((2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        √(wedgeNormSq x ξ) ^ ((1 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ)) •
          euclideanWedge x ξ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : ((m : ℝ) - 1) / 2 ≠ 0 := by intro h; linarith
  rw [kernelOddPart_fourierBesselKernel_apply, besselProfile_eq_besselJ_sqrt _ hw,
    fourierBesselIndex, show ((m : ℝ) - 3) / 2 + 1 + 1 = ((m : ℝ) - 1) / 2 + 1 by ring,
    show ((m : ℝ) - 3) / 2 + 1 = ((m : ℝ) - 1) / 2 by ring,
    show -(((m : ℝ) - 1) / 2) = (1 - (m : ℝ)) / 2 by ring, Real.Gamma_add_one hm1,
    show ((m : ℝ) - 1) / 2 = ((m : ℝ) - 3) / 2 + 1 by ring,
    Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2
  have : (m : ℝ) - 1 ≠ 0 := by intro h; linarith
  field_simp
  ring_nf

/-- **The Fourier–Bessel kernel in Bessel functions** [BDeSS10, p. 721], `m ≥ 2`, `|x ∧ ξ| > 0`:
`J(x ∧ ξ) = 2^{(m−3)/2} Γ((m−1)/2) |w|^{(3−m)/2}
(J_{(m−3)/2}(|w|) + (x ∧ ξ)/|w| J_{(m−1)/2}(|w|))`. -/
theorem fourierBesselKernel_besselJ (hm : 2 ≤ m) {x ξ : E} (hw : 0 < wedgeNormSq x ξ) :
    fourierBesselKernel m (x, ξ) =
      cliffordC m ((2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        √(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2)) •
          (besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ) • 1 +
            (besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) •
                euclideanWedge x ξ)) := by
  have hsplit : fourierBesselKernel m (x, ξ) =
      kernelEvenPart (fourierBesselKernel m) (x, ξ) +
        kernelOddPart (fourierBesselKernel m) (x, ξ) := by
    rw [kernelEvenPart, kernelOddPart]; module
  rw [hsplit, kernelEvenPart_fourierBesselKernel_besselJ hw,
    kernelOddPart_fourierBesselKernel_besselJ hm hw, ← map_add,
    show (1 - (m : ℝ)) / 2 = (3 - (m : ℝ)) / 2 - 1 by ring,
    Real.rpow_sub_one (Real.sqrt_pos.2 hw).ne']
  congr 1
  module

/-! ## `m = 4` -/

/-- `ν = 1/2` for `m = 4`. -/
theorem fourierBesselIndex_four : fourierBesselIndex 4 = 1 / 2 := by norm_num [fourierBesselIndex]

/-- `(−Γ_ξ + I)[Φ_{1/2}] = Φ_{1/2} + ⟨x, ξ⟩ Φ_{3/2}/3 (ξ ∧ x)`. -/
theorem kernelOddShift_one_kernelEvenPart_four :
    kernelOddShift 1 0 (kernelEvenPart (fourierBesselKernel 4)) =
      scalarBivectorKernel (fun z => besselProfile (1 / 2) z.1)
        (fun z => -(z.2 * besselProfile (3 / 2) z.1) / 3) := by
  rw [kernelEvenPart_fourierBesselKernel, fourierBesselIndex_four]
  refine kernelOddShift_succ_of_eq (n := 0) rfl
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 1) (φ := besselProfile (1 / 2)) (fun z => by simp)
      (fun u => hasDerivAt_besselProfile (by norm_num) u) (fun u => hasDerivAt_const u 1))
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 0) (φ := fun _ => 0) (fun z => by simp)
      (fun u => hasDerivAt_const u 0) (fun u => hasDerivAt_const u 0)) (fun z => ?_) (fun z => ?_)
  · simp
  · norm_num
    ring

/-- `(−Γ_ξ + 2I)[Φ_{3/2}/3 (x ∧ ξ)] = −⟨x, ξ⟩ Φ_{1/2}`. -/
theorem kernelOddShift_one_kernelOddPart_four :
    kernelOddShift 1 1 (kernelOddPart (fourierBesselKernel 4)) =
      scalarBivectorKernel (fun z => -(z.2 * besselProfile (1 / 2) z.1)) 0 := by
  rw [kernelOddPart_fourierBesselKernel, fourierBesselIndex_four]
  refine kernelOddShift_succ_of_eq (n := 0) rfl
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 0) (φ := fun _ => 0) (fun z => by simp)
      (fun u => hasDerivAt_const u 0) (fun u => hasDerivAt_const u 0))
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 1) (φ := fun u => besselProfile (1 / 2 + 1) u / 3)
      (fun z => by norm_num)
      (fun u => (hasDerivAt_besselProfile (by norm_num) u).div_const 3)
      (fun u => hasDerivAt_const u 1)) (fun z => ?_) (fun z => ?_)
  · have h := besselProfile_recurrence (μ := 1 / 2) (by norm_num) z.1
    norm_num at h ⊢
    linear_combination z.2 * h
  · norm_num

/-- **The kernel for `m = 4`**, entire form:
`K_σ = (1 + σ⟨x, ξ⟩) Φ_{1/2}(|x ∧ ξ|²) + ⟨x, ξ⟩ Φ_{3/2}(|x ∧ ξ|²)/3 (ξ ∧ x)`. -/
theorem evenCliffordFourierKernel_four_eq (σ : ℝ) (x ξ : EuclideanSpace ℝ (Fin 4)) :
    evenCliffordFourierKernel 4 σ (x, ξ) =
      cliffordC 4 (((1 + σ * ⟪x, ξ⟫) * besselProfile (1 / 2) (wedgeNormSq x ξ)) • 1 +
        (⟪x, ξ⟫ * besselProfile (3 / 2) (wedgeNormSq x ξ) / 3) • euclideanWedge ξ x) := by
  rw [evenCliffordFourierKernel, evenDimConstant_four, show (4 : ℕ) / 2 - 1 = 1 from rfl,
    kernelOddShift_one_kernelEvenPart_four, kernelOddShift_one_kernelOddPart_four, one_smul]
  simp only [scalarBivectorKernel]
  rw [← map_smul, ← map_sub, euclideanWedge_swap]
  congr 1
  simp only [Pi.zero_apply, zero_smul, add_zero]
  module

/-- `m = 4`: `(I + S)/2 [J] = √(π/2) |w|^{−1/2} J_{1/2}(|w|)`. -/
theorem kernelEvenPart_fourierBesselKernel_four {x ξ : EuclideanSpace ℝ (Fin 4)}
    (hw : 0 < wedgeNormSq x ξ) :
    kernelEvenPart (fourierBesselKernel 4) (x, ξ) =
      cliffordC 4
        ((√(π / 2) * √(wedgeNormSq x ξ) ^ (-1 / 2 : ℝ) *
            besselJ (1 / 2) √(wedgeNormSq x ξ)) • 1) := by
  rw [kernelEvenPart_fourierBesselKernel, fourierBesselIndex_four, scalarBivectorKernel,
    besselProfile_half_eq_besselJ hw]
  simp

/-- **`m = 4`, the even half**: `Q(−Γ_ξ) (I+S)/2 [J] = (−Γ_ξ + I)[√(π/2) |w|^{−1/2} J_{1/2}(|w|)]
= √(π/2) |w|^{−1/2} (J_{1/2}(|w|) + (ξ ∧ x)/|w| J_{3/2}(|w|) ⟨x, ξ⟩)`. -/
theorem kernelOddShift_kernelEvenPart_four {x ξ : EuclideanSpace ℝ (Fin 4)}
    (hw : 0 < wedgeNormSq x ξ) :
    kernelOddShift 1 0 (kernelEvenPart (fourierBesselKernel 4)) (x, ξ) =
      cliffordC 4 ((√(π / 2) * √(wedgeNormSq x ξ) ^ (-1 / 2 : ℝ)) •
        (besselJ (1 / 2) √(wedgeNormSq x ξ) • 1 +
          (besselJ (3 / 2) √(wedgeNormSq x ξ) * ⟪x, ξ⟫ / √(wedgeNormSq x ξ)) •
              euclideanWedge ξ x)) := by
  rw [kernelOddShift_one_kernelEvenPart_four, scalarBivectorKernel,
    besselProfile_half_eq_besselJ hw, besselProfile_three_halves_eq_besselJ hw,
    sqrt_rpow_neg_three_halves hw, euclideanWedge_swap]
  congr 1
  simp only
  module

/-- `m = 4`: `(I − S)/2 [J] = √(π/2) |w|^{−3/2} J_{3/2}(|w|) (x ∧ ξ)`. -/
theorem kernelOddPart_fourierBesselKernel_four {x ξ : EuclideanSpace ℝ (Fin 4)}
    (hw : 0 < wedgeNormSq x ξ) :
    kernelOddPart (fourierBesselKernel 4) (x, ξ) =
      cliffordC 4
        ((√(π / 2) * √(wedgeNormSq x ξ) ^ (-3 / 2 : ℝ) * besselJ (3 / 2) √(wedgeNormSq x ξ)) •
          euclideanWedge x ξ) := by
  rw [kernelOddPart_fourierBesselKernel, fourierBesselIndex_four, scalarBivectorKernel]
  simp only [Pi.zero_apply, zero_smul, zero_add]
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num,
    besselProfile_three_halves_eq_besselJ hw]
  congr 1
  module

/-- **`m = 4`, the odd half**: `Q(−Γ_ξ + I) (I−S)/2 [J]
= (−Γ_ξ + 2I)[√(π/2) |w|^{−3/2} J_{3/2}(|w|) (x ∧ ξ)]
= −√(π/2) |w|^{−1/2} J_{1/2}(|w|) ⟨x, ξ⟩`. -/
theorem kernelOddShift_kernelOddPart_four {x ξ : EuclideanSpace ℝ (Fin 4)}
    (hw : 0 < wedgeNormSq x ξ) :
    kernelOddShift 1 1 (kernelOddPart (fourierBesselKernel 4)) (x, ξ) =
      cliffordC 4 ((-(√(π / 2) * √(wedgeNormSq x ξ) ^ (-1 / 2 : ℝ) *
        besselJ (1 / 2) √(wedgeNormSq x ξ) * ⟪x, ξ⟫)) • 1) := by
  rw [kernelOddShift_one_kernelOddPart_four, scalarBivectorKernel,
    besselProfile_half_eq_besselJ hw]
  congr 1
  simp only [Pi.zero_apply, zero_smul, add_zero]
  module

/-- **The kernel for `m = 4`** [BDeSS10, §6.2, p. 727], `|x ∧ ξ| > 0`:
`K_σ = √(π/2) |w|^{−1/2} ((1 + σ⟨x, ξ⟩) J_{1/2}(|w|) + (ξ ∧ x)/|w| J_{3/2}(|w|) ⟨x, ξ⟩)`. -/
theorem evenCliffordFourierKernel_four (σ : ℝ) {x ξ : EuclideanSpace ℝ (Fin 4)}
    (hw : 0 < wedgeNormSq x ξ) :
    evenCliffordFourierKernel 4 σ (x, ξ) =
      cliffordC 4 ((√(π / 2) * √(wedgeNormSq x ξ) ^ (-1 / 2 : ℝ)) •
        (((1 + σ * ⟪x, ξ⟫) * besselJ (1 / 2) √(wedgeNormSq x ξ)) • 1 +
          (besselJ (3 / 2) √(wedgeNormSq x ξ) * ⟪x, ξ⟫ / √(wedgeNormSq x ξ)) •
              euclideanWedge ξ x)) := by
  rw [evenCliffordFourierKernel_four_eq, besselProfile_half_eq_besselJ hw,
    besselProfile_three_halves_eq_besselJ hw, sqrt_rpow_neg_three_halves hw]
  congr 1
  module

/-! ## `m = 6` -/

/-- `ν = 3/2` for `m = 6`. -/
theorem fourierBesselIndex_six : fourierBesselIndex 6 = 3 / 2 := by norm_num [fourierBesselIndex]

/-- `m = 6`: `(−Γ_ξ + I)[Φ_{3/2}] = Φ_{3/2} + ⟨x, ξ⟩ Φ_{5/2}/5 (ξ ∧ x)`. -/
theorem kernelOddShift_one_kernelEvenPart_six :
    kernelOddShift 1 0 (kernelEvenPart (fourierBesselKernel 6)) =
      scalarBivectorKernel (fun z => besselProfile (3 / 2) z.1)
        (fun z => -(z.2 * besselProfile (5 / 2) z.1) / 5) := by
  rw [kernelEvenPart_fourierBesselKernel, fourierBesselIndex_six]
  refine kernelOddShift_succ_of_eq (n := 0) rfl
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 1) (φ := besselProfile (3 / 2)) (fun z => by simp)
      (fun u => hasDerivAt_besselProfile (by norm_num) u) (fun u => hasDerivAt_const u 1))
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 0) (φ := fun _ => 0) (fun z => by simp)
      (fun u => hasDerivAt_const u 0) (fun u => hasDerivAt_const u 0)) (fun z => ?_) (fun z => ?_)
  · simp
  · norm_num
    ring

/-- **`m = 6`, the even half** in the entire form:
`Q(−Γ_ξ) (I+S)/2 [J] = (−Γ_ξ + I)(−Γ_ξ + 3I)[Φ_{3/2}] = 3 Φ_{1/2} + ⟨x, ξ⟩² Φ_{3/2}`. -/
theorem kernelOddShift_two_kernelEvenPart_six :
    kernelOddShift 2 0 (kernelEvenPart (fourierBesselKernel 6)) =
      scalarBivectorKernel
        (fun z => 3 * besselProfile (1 / 2) z.1 + z.2 ^ 2 * besselProfile (3 / 2) z.1) 0 := by
  refine kernelOddShift_succ_of_eq (n := 1) kernelOddShift_one_kernelEvenPart_six
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 1) (φ := besselProfile (3 / 2)) (fun z => by simp)
      (fun u => hasDerivAt_besselProfile (by norm_num) u) (fun u => hasDerivAt_const u 1))
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun t => -t / 5) (φ := besselProfile (5 / 2))
      (fun z => by ring)
      (fun u => hasDerivAt_besselProfile (by norm_num) u)
      (fun u => (hasDerivAt_id u).neg.div_const 5)) (fun z => ?_) (fun z => ?_)
  · have h1 := besselProfile_recurrence (μ := 1 / 2) (by norm_num) z.1
    have h2 := besselProfile_recurrence (μ := 3 / 2) (by norm_num) z.1
    norm_num at h1 h2 ⊢
    linear_combination -3 * h1 - z.2 ^ 2 * h2
  · norm_num
    ring

/-- `m = 6`: `(−Γ_ξ + 2I)[Φ_{5/2}/5 (x ∧ ξ)] = −⟨x, ξ⟩ Φ_{3/2} − 2Φ_{5/2}/5 (x ∧ ξ)`. -/
theorem kernelOddShift_one_kernelOddPart_six :
    kernelOddShift 1 1 (kernelOddPart (fourierBesselKernel 6)) =
      scalarBivectorKernel (fun z => -(z.2 * besselProfile (3 / 2) z.1))
        (fun z => -(2 * besselProfile (5 / 2) z.1) / 5) := by
  rw [kernelOddPart_fourierBesselKernel, fourierBesselIndex_six]
  refine kernelOddShift_succ_of_eq (n := 0) rfl
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 0) (φ := fun _ => 0) (fun z => by simp)
      (fun u => hasDerivAt_const u 0) (fun u => hasDerivAt_const u 0))
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 1) (φ := fun u => besselProfile (3 / 2 + 1) u / 5)
      (fun z => by norm_num)
      (fun u => (hasDerivAt_besselProfile (by norm_num) u).div_const 5)
      (fun u => hasDerivAt_const u 1)) (fun z => ?_) (fun z => ?_)
  · have h := besselProfile_recurrence (μ := 3 / 2) (by norm_num) z.1
    norm_num at h ⊢
    linear_combination z.2 * h
  · norm_num
    ring

/-- **`m = 6`, the odd half** in the entire form:
`Q(−Γ_ξ + I) (I−S)/2 [J] = (−Γ_ξ + 2I)(−Γ_ξ + 4I)[Φ_{5/2}/5 (x ∧ ξ)]
= −2⟨x, ξ⟩ Φ_{3/2} + (Φ_{3/2} + ⟨x, ξ⟩² Φ_{5/2}/5)(x ∧ ξ)`. -/
theorem kernelOddShift_two_kernelOddPart_six :
    kernelOddShift 2 1 (kernelOddPart (fourierBesselKernel 6)) =
      scalarBivectorKernel (fun z => -(2 * z.2 * besselProfile (3 / 2) z.1))
        (fun z => besselProfile (3 / 2) z.1 + z.2 ^ 2 * besselProfile (5 / 2) z.1 / 5) := by
  refine kernelOddShift_succ_of_eq (n := 1) kernelOddShift_one_kernelOddPart_six
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun t => -t) (φ := besselProfile (3 / 2))
      (fun z => by ring)
      (fun u => hasDerivAt_besselProfile (by norm_num) u) (fun u => (hasDerivAt_id u).neg))
    (hasFDerivAt_of_eq_snd_mul_fst (ψ := fun _ => 1)
      (φ := fun u => -(2 * besselProfile (5 / 2) u) / 5)
      (fun z => by simp)
      (fun u => ((hasDerivAt_besselProfile (by norm_num) u).const_mul 2).neg.div_const 5)
      (fun u => hasDerivAt_const u 1)) (fun z => ?_) (fun z => ?_)
  · have h := besselProfile_recurrence (μ := 3 / 2) (by norm_num) z.1
    norm_num at h ⊢
    linear_combination -2 * z.2 * h
  · norm_num
    ring

/-- **The kernel for `m = 6`**, entire form: `K_σ = Φ_{1/2} + ⟨x, ξ⟩² Φ_{3/2}/3
+ σ (2⟨x, ξ⟩ Φ_{3/2}/3 + (Φ_{3/2}/3 + ⟨x, ξ⟩² Φ_{5/2}/15)(ξ ∧ x))`, at `|x ∧ ξ|²`. -/
theorem evenCliffordFourierKernel_six_eq (σ : ℝ) (x ξ : EuclideanSpace ℝ (Fin 6)) :
    evenCliffordFourierKernel 6 σ (x, ξ) =
      cliffordC 6 ((besselProfile (1 / 2) (wedgeNormSq x ξ) +
            ⟪x, ξ⟫ ^ 2 * besselProfile (3 / 2) (wedgeNormSq x ξ) / 3 +
            σ * (2 * ⟪x, ξ⟫ * besselProfile (3 / 2) (wedgeNormSq x ξ) / 3)) • 1 +
        (σ * (besselProfile (3 / 2) (wedgeNormSq x ξ) / 3 +
          ⟪x, ξ⟫ ^ 2 * besselProfile (5 / 2) (wedgeNormSq x ξ) / 15)) • euclideanWedge ξ x) := by
  rw [evenCliffordFourierKernel, evenDimConstant_six, show (6 : ℕ) / 2 - 1 = 2 from rfl,
    kernelOddShift_two_kernelEvenPart_six, kernelOddShift_two_kernelOddPart_six]
  simp only [scalarBivectorKernel]
  rw [← map_smul, ← map_sub, ← map_smul, euclideanWedge_swap]
  congr 1
  simp only [Pi.zero_apply, zero_smul, add_zero]
  module

/-- **The kernel for `m = 6`** [BDeSS10, §6.3, p. 727], `|x ∧ ξ| > 0`:
`K_σ = √(π/2) {|w|^{−1/2} (J_{1/2} + ⟨x, ξ⟩²/|w| J_{3/2}) + σ |w|^{−3/2} (2⟨x, ξ⟩ J_{3/2}
+ (ξ ∧ x) J_{3/2} + ⟨x, ξ⟩²/|w| (ξ ∧ x) J_{5/2})}`, the Bessel functions at `|w|`. -/
theorem evenCliffordFourierKernel_six (σ : ℝ) {x ξ : EuclideanSpace ℝ (Fin 6)}
    (hw : 0 < wedgeNormSq x ξ) :
    evenCliffordFourierKernel 6 σ (x, ξ) =
      cliffordC 6 (√(π / 2) •
        ((√(wedgeNormSq x ξ) ^ (-1 / 2 : ℝ) * (besselJ (1 / 2) √(wedgeNormSq x ξ) +
              ⟪x, ξ⟫ ^ 2 / √(wedgeNormSq x ξ) * besselJ (3 / 2) √(wedgeNormSq x ξ)) +
            σ * (√(wedgeNormSq x ξ) ^ (-3 / 2 : ℝ) *
              (2 * ⟪x, ξ⟫ * besselJ (3 / 2) √(wedgeNormSq x ξ)))) • 1 +
          (σ * (√(wedgeNormSq x ξ) ^ (-3 / 2 : ℝ) * (besselJ (3 / 2) √(wedgeNormSq x ξ) +
            ⟪x, ξ⟫ ^ 2 / √(wedgeNormSq x ξ) * besselJ (5 / 2) √(wedgeNormSq x ξ)))) •
                euclideanWedge ξ x)) := by
  rw [evenCliffordFourierKernel_six_eq, besselProfile_half_eq_besselJ hw,
    besselProfile_three_halves_eq_besselJ hw, besselProfile_five_halves_eq_besselJ hw,
    sqrt_rpow_neg_five_halves hw, sqrt_rpow_neg_three_halves hw]
  congr 1
  module

/-! ## `m = 2` -/

/-- `Q = 1` in degree `0`: `kernelOddShift 0 c = id`. -/
theorem kernelOddShift_zero (c : ℝ) (k : E × E → CliffordCoordVec m) :
    kernelOddShift 0 c k = k :=
  rfl

/-- `ν = −1/2` for `m = 2`. -/
theorem fourierBesselIndex_two : fourierBesselIndex 2 = -1 / 2 := by norm_num [fourierBesselIndex]

/-- In the plane `|x ∧ ξ|² = (ξ₁x₂ − ξ₂x₁)²`. -/
theorem wedgeNormSq_two (x ξ : EuclideanSpace ℝ (Fin 2)) : wedgeNormSq x ξ = wedge12 ξ x ^ 2 := by
  rw [wedgeNormSq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, wedge12_apply]
  ring

/-- In the plane `x ∧ ξ = −(ξ₁x₂ − ξ₂x₁) e₁₂`. -/
theorem euclideanWedge_two (x ξ : EuclideanSpace ℝ (Fin 2)) :
    euclideanWedge x ξ = (-wedge12 ξ x) • bivector12 := by
  rw [euclideanWedge_swap ξ x, euclideanWedge, wedge_eq_wedge12_smul, neg_smul]

/-- **The kernel for `m = 2`**, entire form:
`K_σ = Φ_{−1/2}(|x ∧ ξ|²) − σ Φ_{1/2}(|x ∧ ξ|²)(x ∧ ξ)` (`c₂ = 1`, `Q = 1`). -/
theorem evenCliffordFourierKernel_two_eq (σ : ℝ) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    evenCliffordFourierKernel 2 σ (x, ξ) =
      cliffordC 2 (besselProfile (-1 / 2) (wedgeNormSq x ξ) • 1 -
        (σ * besselProfile (1 / 2) (wedgeNormSq x ξ)) • euclideanWedge x ξ) := by
  rw [evenCliffordFourierKernel, evenDimConstant_two, show (2 : ℕ) / 2 - 1 = 0 from rfl,
    kernelOddShift_zero, kernelOddShift_zero, kernelEvenPart_fourierBesselKernel,
    kernelOddPart_fourierBesselKernel, fourierBesselIndex_two, one_smul]
  simp only [scalarBivectorKernel]
  rw [← map_smul, ← map_sub]
  congr 1
  simp only [Pi.zero_apply, zero_smul, add_zero, zero_add]
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, div_one]
  module

/-- **The kernel for `m = 2`** [BDeSS10, §6.1, p. 726], `|x ∧ ξ| > 0`:
`√(π/2) |w|^{1/2} J_{−1/2}(|w|) − σ √(π/2) (x ∧ ξ)/|w|^{1/2} J_{1/2}(|w|)`. -/
theorem evenCliffordFourierKernel_two_besselJ (σ : ℝ) {x ξ : EuclideanSpace ℝ (Fin 2)}
    (hw : 0 < wedgeNormSq x ξ) :
    evenCliffordFourierKernel 2 σ (x, ξ) =
      cliffordC 2
        ((√(π / 2) * √(wedgeNormSq x ξ) ^ (1 / 2 : ℝ) * besselJ (-1 / 2) √(wedgeNormSq x ξ)) • 1 -
        (σ * (√(π / 2) / √(wedgeNormSq x ξ) ^ (1 / 2 : ℝ) * besselJ (1 / 2) √(wedgeNormSq x ξ))) •
          euclideanWedge x ξ) := by
  rw [evenCliffordFourierKernel_two_eq, besselProfile_neg_half_eq_besselJ hw,
    besselProfile_half_eq_besselJ hw, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
    Real.rpow_neg (Real.sqrt_nonneg _)]
  simp only [div_eq_mul_inv]

/-- **The kernel for `m = 2`**, `|x ∧ ξ| > 0`: `K_σ = cos|w| − σ (x ∧ ξ)/|w| sin|w|`. -/
theorem evenCliffordFourierKernel_two_cos_sin (σ : ℝ) {x ξ : EuclideanSpace ℝ (Fin 2)}
    (hw : 0 < wedgeNormSq x ξ) :
    evenCliffordFourierKernel 2 σ (x, ξ) =
      cliffordC 2 (Real.cos √(wedgeNormSq x ξ) • 1 -
        (σ * (Real.sin √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ))) • euclideanWedge x ξ) := by
  have hc := besselProfile_neg_half_sq √(wedgeNormSq x ξ)
  have hs := mul_besselProfile_half_sq √(wedgeNormSq x ξ)
  rw [Real.sq_sqrt hw.le] at hc hs
  have hp : √(wedgeNormSq x ξ) ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  rw [evenCliffordFourierKernel_two_eq, hc, ← hs, mul_div_cancel_left₀ _ hp]

/-- **The kernel for `m = 2`** is [BDeSS06]'s `exp(−σ (x ∧ ξ)) = exp(σ (ξ ∧ x))` for `σ = ±1`. -/
theorem evenCliffordFourierKernel_two {σ : ℝ} (hσ : σ ^ 2 = 1)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    evenCliffordFourierKernel 2 σ (x, ξ) = cliffordC 2 (planeExp (σ * wedge12 ξ x)) := by
  have hq : wedgeNormSq x ξ = (σ * wedge12 ξ x) ^ 2 := by
    rw [wedgeNormSq_two, mul_pow, hσ, one_mul]
  have hs := mul_besselProfile_half_sq (σ * wedge12 ξ x)
  rw [evenCliffordFourierKernel_two_eq, hq, besselProfile_neg_half_sq, euclideanWedge_two,
      planeExp, ← hs]
  congr 1
  rw [smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- **The kernel for `m = 2` as an exponential series**, `σ = ±1`:
`K_σ = ∑ₖ (1/k!)(−σ (x ∧ ξ))ᵏ = exp(−σ (x ∧ ξ))`. -/
theorem hasSum_evenCliffordFourierKernel_two {σ : ℝ} (hσ : σ ^ 2 = 1)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    HasSum (fun k : ℕ => cliffordC 2 ((k.factorial : ℝ)⁻¹ • ((-σ) • euclideanWedge x ξ) ^ k))
      (evenCliffordFourierKernel 2 σ (x, ξ)) := by
  rw [evenCliffordFourierKernel_two hσ]
  have h : (-σ) • euclideanWedge x ξ = (σ * wedge12 ξ x) • bivector12 := by
    rw [euclideanWedge_two, smul_smul]; ring_nf
  rw [h]
  exact hasSum_planeExp _

/-- **The Fourier–Bessel kernel for `m = 2`** is `J(x ∧ ξ) = exp(x ∧ ξ)`. -/
theorem fourierBesselKernel_two (x ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierBesselKernel 2 (x, ξ) = cliffordC 2 (planeExp (wedge12 x ξ)) := by
  have hq : wedgeNormSq x ξ = wedge12 x ξ ^ 2 := by rw [wedgeNormSq_two, wedge12_swap]; ring
  have hs := mul_besselProfile_half_sq (wedge12 x ξ)
  have hw : euclideanWedge x ξ = wedge12 x ξ • bivector12 := by
    rw [euclideanWedge_two, wedge12_swap, neg_neg]
  rw [fourierBesselKernel, fourierBesselKernelR, fourierBesselIndex_two, hq,
    besselProfile_neg_half_sq, hw, planeExp, ← hs, smul_smul]
  norm_num
  ring_nf

/-- **In the plane the Fourier–Bessel transform is `𝓕_{𝓗^−}`** [BDeSS10, §4, p. 721]:
`𝓕_bes[f](ξ) = 𝓕_{𝓗^−}[f](ξ) = 𝓕_{𝓗^+}[f](−ξ)`, with the integral transforms
`planeCliffordFourier (∓1)` of [BDeSS06] (kernel `exp(∓(ξ ∧ x))`). -/
theorem fourierBessel_two (f : EuclideanSpace ℝ (Fin 2) → CliffordCoordVec 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierBessel 2 f ξ = planeCliffordFourier (-1) f ξ ∧
      fourierBessel 2 f ξ = planeCliffordFourier 1 f (-ξ) := by
  have hc : fourierBesselConst 2 = (2 * π)⁻¹ := by
    rw [fourierBesselConst, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_neg_one]
  have hK : ∀ x, cliffordCoordMul (fourierBesselKernel 2 (x, ξ)) (f x) =
      cliffordMulC (planeExp (wedge12 x ξ)) (f x) := fun x => by
    rw [fourierBesselKernel_two, cliffordCoordMul_cliffordC_left]
  refine ⟨?_, ?_⟩
  · rw [fourierBessel, planeCliffordFourier, hc]
    simp_rw [hK, wedge12_swap ξ, neg_one_mul]
  · rw [fourierBessel, planeCliffordFourier, hc]
    simp_rw [hK, wedge12_neg_left, wedge12_swap ξ, one_mul]
/-- **The two-dimensional kernel** [BDeSS10, §3, p. 721]: `𝓕_{𝓗^±}[f](ξ) =
(1/2π) ∫ exp(±(ξ ∧ x)) f(x) dx` on `𝓢(ℝ²; ℂ₂)`, from [BDeSS06]. -/
theorem evenCliffordFourierL2_two_toLp_eq_integral {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (f : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : EuclideanSpace ℝ (Fin 2) → _) = planeCliffordFourier σ f ∧
      evenCliffordFourierL2 two_pos σ (f.toLp 2) = ψ.toLp 2 := by
  rw [evenCliffordFourierL2_two]
  exact planeCliffordFourierL2_toLp_eq_integral hσ f
end CliffordAnalysis
