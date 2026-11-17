/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBesselKernel
public import CliffordAnalysis.Transform.PlaneCliffordFourier

/-!
# The cylindrical Fourier kernel

[BDeSS10b, §4.1, pp. 5–6].  On `ℝᵐ` (`E = EuclideanSpace ℝ (Fin m)`), with the bivector `x ∧ ξ`
(`euclideanWedge`) and `|x ∧ ξ|² = |x|²|ξ|² − ⟨x, ξ⟩²` (`wedgeNormSq`,
`Transform/FourierBesselKernel.lean`), the kernel of the cylindrical Fourier transform is the
exponential of the bivector,

`e^{x ∧ ξ} = ∑_r (x ∧ ξ)^r/r! = cos|x ∧ ξ| + (x ∧ ξ) sinc|x ∧ ξ|`,

defined here through the Bessel profiles `Φ_{−1/2}(z²) = cos z`, `Φ_{1/2}(z²) = sinc z`
(`ClassicalAnalysis/BesselProfile.lean`), so that it is visibly smooth in `(x, ξ)`:

`cylKernelR x ξ = Φ_{−1/2}(|x ∧ ξ|²) + Φ_{1/2}(|x ∧ ξ|²) (x ∧ ξ)`.

## Main results

* `cylKernelR_eq_cos_sinc` — **Proposition 1** `e^{x ∧ ξ} = cos|x ∧ ξ| + (x ∧ ξ) sinc|x ∧ ξ|`;
  `hasSum_cylKernelR` — **Definition 1**, the exponential series `∑_r (x ∧ ξ)^r/r!` sums to it;
  `hasSum_sinc` — the odd part of the series, `∑ (−1)^ℓ z^{2ℓ}/(2ℓ + 1)! = sinc z`.
* `wedgeNorm_eq_norm_mul_sin_angle`, `wedgeNorm_eq_norm_mul_norm_sub` — `|x ∧ ξ| = |x||ξ| sin(x, ξ)`
  `= |ξ| dist(x, ℝξ)`: for fixed `ξ` the phase is constant on the cylinders with axis `ℝξ`.
* `cliffordConj_cylKernelR_mul_self`, `norm_cliffordMulC_cylKernelR` — the kernel is a unit,
  `\overline{e^{x ∧ ξ}} e^{x ∧ ξ} = 1`, and its left multiplication is an isometry of `ℂ_m`;
  `norm_cliffordC_cylKernelR_le` — the bound `|e^{x ∧ ξ}| ≤ |cos| + |sin| ≤ 2` of the proof of
  Theorem 2.
* `cylKernelR_eq_besselWedgeKernelR` — `e^{x ∧ ξ}` is the Bessel–wedge kernel `K_{−1/2}` of
  `Transform/FourierBesselKernel.lean`, whose smoothness, derivative and Dirac operators give:
* `hasTemperateGrowth_cylKernel`, `fderiv_cylKernel` — the kernel is smooth on `E × E`, with
  polynomially bounded derivatives, and its derivative `cylKernelDerivR`.
* `sum_cylKernelDerivR_mul_euclideanVec` — **the right Dirac operator in `x`**:
  `∑ⱼ ∂_{xⱼ}e^{x ∧ ξ} eⱼ = ξ e^{x ∧ (−ξ)} + (m − 2) sinc|x ∧ ξ| ξ`;
  `sum_euclideanVec_mul_cylKernelDerivR` — **the left Dirac operator in `ξ`**:
  `∑ⱼ eⱼ ∂_{ξⱼ}e^{x ∧ ξ} = e^{x ∧ (−ξ)} x + (m − 2) sinc|x ∧ ξ| x`.  The extra terms vanish only
  for `m = 2`, which is the source of the extra terms of Proposition 2.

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

/-! ## The kernel -/

/-- `Φ_{1/2}(z²) = sinc z`. -/
theorem besselProfile_half_sq_eq_sinc (z : ℝ) : besselProfile (1 / 2) (z ^ 2) = Real.sinc z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Real.sinc_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, besselProfile_zero (by norm_num)]
  · rw [Real.sinc_of_ne_zero hz, ← mul_besselProfile_half_sq z]
    field_simp

/-- `|x ∧ ξ| = √(|x|²|ξ|² − ⟨x, ξ⟩²)`. -/
def wedgeNorm (x ξ : E) : ℝ := √(wedgeNormSq x ξ)

theorem wedgeNorm_nonneg (x ξ : E) : 0 ≤ wedgeNorm x ξ := Real.sqrt_nonneg _

theorem wedgeNorm_sq (x ξ : E) : wedgeNorm x ξ ^ 2 = wedgeNormSq x ξ :=
  Real.sq_sqrt (wedgeNormSq_nonneg x ξ)

/-- **The cylindrical Fourier kernel** `e^{x ∧ ξ} = Φ_{−1/2}(|x ∧ ξ|²) + Φ_{1/2}(|x ∧ ξ|²) (x ∧ ξ)`,
in `ℝ_{0,m}`. -/
def cylKernelR (x ξ : E) : EuclideanCliffordAlgebra m :=
  besselProfile (-1 / 2) (wedgeNormSq x ξ) • (1 : EuclideanCliffordAlgebra m) +
    besselProfile (1 / 2) (wedgeNormSq x ξ) • euclideanWedge x ξ

/-- **Proposition 1**: `e^{x ∧ ξ} = cos|x ∧ ξ| + (x ∧ ξ) sinc|x ∧ ξ|`. -/
theorem cylKernelR_eq_cos_sinc (x ξ : E) :
    cylKernelR x ξ = Real.cos (wedgeNorm x ξ) • (1 : EuclideanCliffordAlgebra m) +
      Real.sinc (wedgeNorm x ξ) • euclideanWedge x ξ := by
  rw [cylKernelR, ← wedgeNorm_sq, besselProfile_neg_half_sq, besselProfile_half_sq_eq_sinc]

/-- `sinc z · z = sin z`. -/
theorem sinc_mul_self (z : ℝ) : Real.sinc z * z = Real.sin z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [Real.sinc_of_ne_zero hz]; field_simp

/-- **The odd part of the exponential series**: `∑_ℓ (−1)^ℓ z^{2ℓ}/(2ℓ + 1)! = sinc z`. -/
theorem hasSum_sinc (z : ℝ) :
    HasSum (fun ℓ : ℕ => (-1) ^ ℓ * z ^ (2 * ℓ) / (2 * ℓ + 1).factorial) (Real.sinc z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Real.sinc_zero]
    have : (fun ℓ : ℕ => (-1 : ℝ) ^ ℓ * (0 : ℝ) ^ (2 * ℓ) / (2 * ℓ + 1).factorial) =
        fun ℓ => if ℓ = 0 then 1 else 0 := by
      funext ℓ
      rcases ℓ with _ | ℓ
      · simp
      · simp [Nat.mul_succ, pow_succ]
    rw [this]; exact hasSum_ite_eq 0 1
  · have h := (Real.hasSum_sin z).div_const z
    rw [Real.sinc_of_ne_zero hz]
    refine h.congr_fun fun ℓ => ?_
    rw [pow_succ]; field_simp

/-- **The proof of Proposition 1**: the even and odd parts of the series, with
`(x ∧ ξ)² = −|x ∧ ξ|²`, are `∑ (−1)^ℓ |x ∧ ξ|^{2ℓ}/(2ℓ)! = cos|x ∧ ξ|` and
`∑ (−1)^ℓ |x ∧ ξ|^{2ℓ}/(2ℓ + 1)! = sinc|x ∧ ξ|`. -/
theorem cylKernelR_even_odd (x ξ : E) :
    euclideanWedge x ξ * euclideanWedge x ξ = algebraMap ℝ _ (-(wedgeNorm x ξ ^ 2)) ∧
      HasSum (fun ℓ : ℕ => (-1) ^ ℓ * wedgeNorm x ξ ^ (2 * ℓ) / (2 * ℓ).factorial)
        (Real.cos (wedgeNorm x ξ)) ∧
      HasSum (fun ℓ : ℕ => (-1) ^ ℓ * wedgeNorm x ξ ^ (2 * ℓ) / (2 * ℓ + 1).factorial)
        (Real.sinc (wedgeNorm x ξ)) :=
  ⟨by rw [wedgeNorm_sq, euclideanWedge_mul_self], Real.hasSum_cos _, hasSum_sinc _⟩

/-- **Definition 1**: `e^{x ∧ ξ} = ∑_r (x ∧ ξ)^r/r!`, the exponential series of the bivector. -/
theorem hasSum_cylKernelR (x ξ : E) :
    HasSum (fun r : ℕ => cliffordC m ((r.factorial : ℝ)⁻¹ • euclideanWedge x ξ ^ r))
      (cliffordC m (cylKernelR x ξ)) := by
  set N := wedgeNorm x ξ with hN
  have hw2 : euclideanWedge x ξ * euclideanWedge x ξ = algebraMap ℝ _ (-(N ^ 2)) := by
    rw [hN, wedgeNorm_sq, euclideanWedge_mul_self]
  rw [cylKernelR_eq_cos_sinc]
  rcases (wedgeNorm_nonneg x ξ).eq_or_lt with h0 | hpos
  · -- `x ∧ ξ` squares to `0`
    have hN0 : N = 0 := by rw [hN, ← h0]
    have hsq : euclideanWedge x ξ * euclideanWedge x ξ = 0 := by
      rw [hw2, hN0]; simp
    have hpow : ∀ r, 2 ≤ r → euclideanWedge x ξ ^ r = 0 := fun r hr => by
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
      rw [pow_add, sq, hsq, mul_zero]
    have hs : HasSum (fun r : ℕ => cliffordC m ((r.factorial : ℝ)⁻¹ • euclideanWedge x ξ ^ r))
        (∑ r ∈ Finset.range 2, cliffordC m ((r.factorial : ℝ)⁻¹ • euclideanWedge x ξ ^ r)) :=
      hasSum_sum_of_ne_finset_zero (fun r hr => by
        rw [Finset.mem_range, not_lt] at hr
        simp [hpow r hr])
    convert hs using 1
    simp [Finset.sum_range_succ, ← h0]
  · have hN0 : N ≠ 0 := hpos.ne'
    set u := N⁻¹ • euclideanWedge x ξ with hu
    have huu : u * u = -1 := by
      rw [hu, smul_mul_smul_comm, hw2, Algebra.algebraMap_eq_smul_one, smul_smul]
      rw [show N⁻¹ * N⁻¹ * -(N ^ 2) = -1 by field_simp, neg_one_smul]
    have h := hasSum_cliffordC_exp_of_mul_self u huu N
    have hNu : N • u = euclideanWedge x ξ := by
      rw [hu, smul_smul, mul_inv_cancel₀ hN0, one_smul]
    rw [hNu] at h
    convert h using 2
    rw [hu, smul_smul, Real.sinc_of_ne_zero hN0, div_eq_mul_inv]

/-! ## The geometry of the phase -/

/-- `|x ∧ ξ| = |x||ξ| sin(x, ξ)`: the phase. -/
theorem wedgeNorm_eq_norm_mul_sin_angle (x ξ : E) :
    wedgeNorm x ξ = ‖x‖ * ‖ξ‖ * Real.sin (InnerProductGeometry.angle x ξ) := by
  rw [mul_comm, InnerProductGeometry.sin_angle_mul_norm_mul_norm, wedgeNorm, wedgeNormSq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring_nf

/-- **The cylinders**: `|x ∧ ξ| = |ξ| |x − (⟨x, ξ⟩/|ξ|²) ξ|`, `|ξ|` times the distance of `x` to the
axis `ℝξ`. -/
theorem wedgeNorm_eq_norm_mul_norm_sub (x ξ : E) :
    wedgeNorm x ξ = ‖ξ‖ * ‖x - (⟪x, ξ⟫ / ‖ξ‖ ^ 2) • ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [wedgeNorm, wedgeNormSq]
  have hξ' : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  rw [wedgeNorm, ← Real.sqrt_sq (by positivity : 0 ≤ ‖ξ‖ * ‖x - (⟪x, ξ⟫ / ‖ξ‖ ^ 2) • ξ‖)]
  congr 1
  rw [mul_pow, @norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, wedgeNormSq]
  field_simp
  ring

/-! ## The kernel is a unit -/

/-- `\overline{x ∧ ξ} = −x ∧ ξ`. -/
theorem cliffordConj_euclideanWedge_eq_neg (x ξ : E) :
    cliffordConj (euclideanWedge x ξ) = -euclideanWedge x ξ := by
  rw [← euclideanWedge_swap, euclideanWedge_eq x ξ, euclideanWedge_eq ξ x, real_inner_comm ξ x,
    map_add, cliffordConj_mul, Algebra.algebraMap_eq_smul_one, map_smul, cliffordConj_one,
    euclideanVec, euclideanVec, cliffordConj_ι, cliffordConj_ι, neg_mul_neg]

/-- **`\overline{e^{x ∧ ξ}} e^{x ∧ ξ} = 1`**: `cos² + sinc² |x ∧ ξ|² = 1`. -/
theorem cliffordConj_cylKernelR_mul_self (x ξ : E) :
    cliffordConj (cylKernelR x ξ) * cylKernelR x ξ = 1 := by
  rw [cylKernelR_eq_cos_sinc, map_add, map_smul, map_smul, cliffordConj_one,
    cliffordConj_euclideanWedge_eq_neg]
  have hw := euclideanWedge_mul_self x ξ
  rw [← wedgeNorm_sq, Algebra.algebraMap_eq_smul_one] at hw
  have hs := sinc_mul_self (wedgeNorm x ξ)
  have hcs := Real.cos_sq_add_sin_sq (wedgeNorm x ξ)
  set c := Real.cos (wedgeNorm x ξ)
  set s := Real.sinc (wedgeNorm x ξ)
  set w := euclideanWedge x ξ
  have : (c • (1 : EuclideanCliffordAlgebra m) + s • -w) * (c • 1 + s • w) =
      (c ^ 2) • 1 - (s * s) • (w * w) := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, neg_mul, smul_neg]
    module
  rw [this, hw, smul_smul, ← sub_smul]
  rw [show c ^ 2 - s * s * -wedgeNorm x ξ ^ 2 = c ^ 2 + (s * wedgeNorm x ξ) ^ 2 by ring, hs,
    hcs, one_smul]

/-- **The left multiplication by the kernel is an isometry of `ℂ_m`**. -/
theorem norm_cliffordMulC_cylKernelR (x ξ : E) (v : CliffordCoordVec m) :
    ‖cliffordMulC (cylKernelR x ξ) v‖ = ‖v‖ :=
  norm_cliffordMulC_of_conj_mul (cliffordConj_cylKernelR_mul_self x ξ) v

theorem norm_cliffordC_one : ‖cliffordC m (1 : EuclideanCliffordAlgebra m)‖ = 1 := by
  have h := norm_sq_eq_cliffordDagger_mul_self (cliffordC m (1 : EuclideanCliffordAlgebra m))
  rw [cliffordDagger_cliffordC, cliffordConj_one, cliffordCoordMul_cliffordC, one_mul,
    cliffordC_apply, ← euclideanCliffordBasis_empty, euclideanCliffordCoordinateEquiv_basis_apply]
    at h
  simp only [ite_true] at h
  rw [euclideanCliffordBasis_empty] at h
  have h' : ‖cliffordC m (1 : EuclideanCliffordAlgebra m)‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (cliffordC m (1 : EuclideanCliffordAlgebra m))]

/-- `|e^{x ∧ ξ}| = 1`. -/
theorem norm_cliffordC_cylKernelR (x ξ : E) : ‖cliffordC m (cylKernelR x ξ)‖ = 1 := by
  rw [← mul_one (cylKernelR x ξ), ← cliffordMulC_cliffordC, norm_cliffordMulC_cylKernelR,
    norm_cliffordC_one]

/-- **The bound of the proof of Theorem 2**: `|e^{x ∧ ξ}| ≤ |cos|x ∧ ξ|| + |sin|x ∧ ξ|| ≤ 2`. -/
theorem norm_cliffordC_cylKernelR_le (x ξ : E) :
    ‖cliffordC m (cylKernelR x ξ)‖ ≤ |Real.cos (wedgeNorm x ξ)| + |Real.sin (wedgeNorm x ξ)| ∧
      |Real.cos (wedgeNorm x ξ)| + |Real.sin (wedgeNorm x ξ)| ≤ 2 := by
  have hcs := Real.cos_sq_add_sin_sq (wedgeNorm x ξ)
  have hc := Real.abs_cos_le_one (wedgeNorm x ξ)
  have hs := Real.abs_sin_le_one (wedgeNorm x ξ)
  refine ⟨?_, by linarith⟩
  rw [norm_cliffordC_cylKernelR]
  have h1 : Real.cos (wedgeNorm x ξ) ^ 2 ≤ |Real.cos (wedgeNorm x ξ)| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos (wedgeNorm x ξ))]
  have h2 : Real.sin (wedgeNorm x ξ) ^ 2 ≤ |Real.sin (wedgeNorm x ξ)| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (wedgeNorm x ξ))]
  linarith

/-- `e^{x ∧ (−ξ)} = e^{ξ ∧ x}`. -/
theorem cylKernelR_neg_right (x ξ : E) :
    cylKernelR x (-ξ) = cylKernelR ξ x := by
  rw [cylKernelR, cylKernelR, wedgeNormSq_neg_right, wedgeNormSq_comm, euclideanWedge_neg_right,
    euclideanWedge_swap, neg_neg]

/-- `e^{(−x) ∧ ξ} = e^{x ∧ (−ξ)}`. -/
theorem cylKernelR_neg_left (x ξ : E) : cylKernelR (-x) ξ = cylKernelR x (-ξ) := by
  rw [cylKernelR, cylKernelR, wedgeNormSq_neg_left, wedgeNormSq_neg_right,
    euclideanWedge_neg_left, euclideanWedge_neg_right]

/-- `e^{x ∧ (−ξ)} = Φ_{−1/2} − Φ_{1/2} (x ∧ ξ)`. -/
theorem cylKernelR_neg_right_eq (x ξ : E) :
    cylKernelR x (-ξ) =
      besselProfile (-1 / 2) (wedgeNormSq x ξ) • (1 : EuclideanCliffordAlgebra m) -
        besselProfile (1 / 2) (wedgeNormSq x ξ) • euclideanWedge x ξ := by
  rw [cylKernelR, wedgeNormSq_neg_right, euclideanWedge_neg_right, smul_neg, ← sub_eq_add_neg]

/-! ## Smoothness and the derivative -/

/-- `e^{x ∧ ξ} = K_{−1/2}(x ∧ ξ)`, the Bessel–wedge kernel of order `−1/2`
(`Transform/FourierBesselKernel.lean`). -/
theorem cylKernelR_eq_besselWedgeKernelR (x ξ : E) :
    cylKernelR x ξ = besselWedgeKernelR (-1 / 2) x ξ := by
  rw [cylKernelR, besselWedgeKernelR]
  norm_num

variable (m) in
/-- **The cylindrical kernel in `ℂ_m`**, `p = (x, ξ) ↦ e^{x ∧ ξ}`. -/
def cylKernel (p : E × E) : CliffordCoordVec m :=
  cliffordC m (cylKernelR p.1 p.2)

theorem cylKernel_eq_besselWedgeKernelR :
    cylKernel m = fun p : E × E => cliffordC m (besselWedgeKernelR (-1 / 2) p.1 p.2) :=
  funext fun p => by rw [cylKernel, cylKernelR_eq_besselWedgeKernelR]

theorem cylKernel_eq (p : E × E) :
    cylKernel m p =
      besselProfile (-1 / 2) (wedgeNormSq p.1 p.2) • cliffordC m 1 +
        besselProfile (1 / 2) (wedgeNormSq p.1 p.2) • euclideanWedgeCL m p.1 p.2 := by
  rw [cylKernel, cylKernelR, map_add, map_smul, map_smul, euclideanWedgeCL_apply]

/-- **The kernel has temperate growth** on `E × E`. -/
theorem hasTemperateGrowth_cylKernel : (cylKernel m).HasTemperateGrowth := by
  rw [cylKernel_eq_besselWedgeKernelR]
  exact hasTemperateGrowth_besselWedgeKernel le_rfl

/-- **The derivative of the kernel** at `(x, ξ)` in the direction `(a, b)`, in `ℝ_{0,m}`:
`−Φ_{1/2}D/2 − (Φ_{3/2}D/6)(x ∧ ξ) + Φ_{1/2}(a ∧ ξ + x ∧ b)`, `D` the derivative of `|x ∧ ξ|²`. -/
def cylKernelDerivR (x ξ a b : E) : EuclideanCliffordAlgebra m :=
  (-(besselProfile (1 / 2) (wedgeNormSq x ξ)) / 2 * wedgeNormSqDeriv x ξ a b) •
      (1 : EuclideanCliffordAlgebra m) +
    (-(besselProfile (3 / 2) (wedgeNormSq x ξ)) / 6 * wedgeNormSqDeriv x ξ a b) •
      euclideanWedge x ξ +
    besselProfile (1 / 2) (wedgeNormSq x ξ) • (euclideanWedge a ξ + euclideanWedge x b)

theorem cylKernelDerivR_eq_besselWedgeKernelDerivR (x ξ a b : E) :
    cylKernelDerivR x ξ a b = besselWedgeKernelDerivR (-1 / 2) x ξ a b := by
  rw [cylKernelDerivR, besselWedgeKernelDerivR]
  norm_num

theorem hasDerivAt_cylKernel_line (x ξ a b : E) :
    HasDerivAt (fun t : ℝ => cylKernel m (x + t • a, ξ + t • b))
      (cliffordC m (cylKernelDerivR x ξ a b)) 0 := by
  rw [cylKernel_eq_besselWedgeKernelR, cylKernelDerivR_eq_besselWedgeKernelDerivR]
  exact hasDerivAt_besselWedgeKernel_line (by norm_num) x ξ a b

/-- **The derivative of the kernel**: `De^{x ∧ ξ}(a, b)` is `cylKernelDerivR`. -/
theorem fderiv_cylKernel (p v : E × E) :
    fderiv ℝ (cylKernel m) p v = cliffordC m (cylKernelDerivR p.1 p.2 v.1 v.2) := by
  rw [cylKernel_eq_besselWedgeKernelR, cylKernelDerivR_eq_besselWedgeKernelDerivR]
  exact fderiv_besselWedgeKernel le_rfl p v

/-- `(m − 1)/(2(−1/2 + 1)) − 1 = m − 2`: the extra term of the Dirac operators of `K_{−1/2}`. -/
theorem cast_sub_one_div_neg_half_sub_one (q : ℝ) :
    (((m : ℝ) - 1) / (2 * (-1 / 2 + 1)) - 1) * besselProfile (-1 / 2 + 1) q =
      ((m : ℝ) - 2) * besselProfile (1 / 2) q := by
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  ring

/-- **The right Dirac operator of the kernel in `x`**:
`∑ⱼ ∂_{xⱼ}e^{x ∧ ξ} eⱼ = ξ e^{x ∧ (−ξ)} + (m − 2) sinc|x ∧ ξ| ξ`. -/
theorem sum_cylKernelDerivR_mul_euclideanVec (x ξ : E) :
    ∑ j, cylKernelDerivR x ξ (EuclideanSpace.single j (1 : ℝ)) 0 *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      euclideanVec ξ * cylKernelR x (-ξ) +
        (((m : ℝ) - 2) * besselProfile (1 / 2) (wedgeNormSq x ξ)) • euclideanVec ξ := by
  simp only [cylKernelDerivR_eq_besselWedgeKernelDerivR, cylKernelR_eq_besselWedgeKernelR]
  rw [sum_besselWedgeKernelDerivR_mul_euclideanVec (by norm_num),
    cast_sub_one_div_neg_half_sub_one]

/-- **The left Dirac operator of the kernel in `ξ`**:
`∑ⱼ eⱼ ∂_{ξⱼ}e^{x ∧ η} = e^{x ∧ (−η)} x + (m − 2) sinc|x ∧ η| x`. -/
theorem sum_euclideanVec_mul_cylKernelDerivR (x η : E) :
    ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        cylKernelDerivR x η 0 (EuclideanSpace.single j (1 : ℝ)) =
      cylKernelR x (-η) * euclideanVec x +
        (((m : ℝ) - 2) * besselProfile (1 / 2) (wedgeNormSq x η)) • euclideanVec x := by
  simp only [cylKernelDerivR_eq_besselWedgeKernelDerivR, cylKernelR_eq_besselWedgeKernelR]
  rw [sum_euclideanVec_mul_besselWedgeKernelDerivR (by norm_num),
    cast_sub_one_div_neg_half_sub_one]

end CliffordAnalysis
