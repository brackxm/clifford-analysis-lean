/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.DiracSpherical
public import CliffordAnalysis.Spherical.SphericalTransform
public import CliffordAnalysis.Harmonic.WeightedAlmansi

/-!
# The adjoint spherical Cauchy–Riemann operator `Γ̃`, and outer spherical monogenics

[BDS82, 8.7, pp. 49–50] introduces, next to the spherical Cauchy–Riemann operator `Γ`, its
adjoint `Γ̃`, through the two spherical forms of the Dirac operator,

`D = ω (∂_r + Γ/r) = (∂_r + Γ̃/r) ω`,

and finds `Γ + Γ̃ = m 1` on `ℝ^{m+1}` [BDS82, 8.7, p. 50]. [BDS82, 12.1.7, pp. 89–90] then
describes a left outer spherical monogenic `Q_k` of order `k` in three ways: `Q_k = D̄ g` with `g`
harmonic and homogeneous of degree `−(m + k − 1)`, `Q_k = H_{k+1}/|x|^{m+2k+1}` with `H_{k+1}` a
homogeneous harmonic polynomial of degree `k + 1` satisfying
`D H_{k+1} = (m + 2k + 1) x H_{k+1}/|x|²`, and as an eigenfunction, `Γ Q_k = (k + m) Q_k` and
`Γ̃ Q_k = −k Q_k`.

Here, in `ℝⁿ` with `Cl_{0,n}` and `n = m + 1`, `Γ f = −x D f − E f` (`smoothAngular`,
`Smooth/Euler.lean`) and `D = ω (∂_r + Γ/r)` is `smoothDirac_eq_ω_mul`.

## Main results

* `smoothAngularAdjoint` — `Γ̃ f = −D(x f) − f − E f`.
* `smoothDirac_eq_smoothAngularAdjoint` — **`D = (∂_r + Γ̃/r) ω`** off the origin
  [BDS82, 8.7, p. 49], as `D f = |x|⁻¹ (E + Γ̃)(ω f)`, `E = r ∂_r`; since `ω` is invertible this
  determines `Γ̃`, so the definition is the source's operator.
* `smoothAngular_add_smoothAngularAdjoint` — **`Γ + Γ̃ = (n − 1) 1`** [BDS82, 8.7, p. 50],
  from `D X + X D = −2E − n`.
* `smoothAngularAdjoint_of_isOuterSphericalMonogenic` — **`Γ̃ Q_k = −k Q_k`** off the origin
  [BDS82, 12.1.7, p. 90]; `smoothAngularAdjoint_realize_of_mem_homogeneousMonogenic` —
  `Γ̃ P_k = (k + n − 1) P_k` for inner spherical monogenics.
* `exists_eq_rpow_smul_homogeneousHarmonic_of_isOuterSphericalMonogenic` —
  **`Q_k = H_{k+1}/|x|^{n+2k}`** off the origin with `H_{k+1} = x P_k` homogeneous harmonic of
  degree `k + 1` and `|x|² D H_{k+1} = (n + 2k) x H_{k+1}` [BDS82, 12.1.7, pp. 89–90], `n ≥ 2`.
* `exists_eq_smoothDirac_of_isOuterSphericalMonogenic` — **`Q_k = D g`** off the origin with
  `g = H_k/|x|^{n+2k−2}`, `H_k = −P_k/(n + 2k − 2)` homogeneous harmonic of degree `k`, so `g`
  harmonic off the origin and homogeneous of degree `−(k + n − 2)` [BDS82, 12.1.7, p. 89],
  `n ≥ 2`, `n + 2k > 2`.

## Deviations from the source

The source defines `Γ̃ = ∂̄_ω ω` in spherical angles; here `Γ̃` is defined in Cartesian form and
the source's spherical form `D = (∂_r + Γ̃/r) ω` is proved, which pins it down. In `ℝ^{m+1}` with
`D = ∂₀ + ∑ eᵢ ∂ᵢ` the source writes `Q_k = D̄ g`; in `ℝⁿ` with `D = ∑ eᵢ ∂ᵢ` conjugation turns
`D` into `−D`, so `Q_k = D̄ (−g) = D g` with the `g` above. The source's `Γ Q_k = (k + m) Q_k` is
`smoothAngular_of_isOuterSphericalMonogenic` (`Spherical/OuterMonogenic.lean`), and the
restriction to the unit sphere of the second form is
`exists_homogeneousHarmonic_eq_of_isOuterSphericalMonogenic` [BDS82, 12.1.8].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The adjoint spherical Cauchy–Riemann operator** `Γ̃ f = −D(x f) − f − E f` of
[BDS82, 8.7, p. 49], in Cartesian form: it is the operator of the spherical form
`D = (∂_r + Γ̃/r) ω` (`smoothDirac_eq_smoothAngularAdjoint`). -/
def smoothAngularAdjoint (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => -smoothDirac (smoothPosition f) x - f x - smoothEuler f x

/-- **`Γ + Γ̃ = m 1`** [BDS82, 8.7, p. 50], with `m = n − 1`: `Γ f + Γ̃ f = (n − 1) f` wherever `f`
is differentiable, from `D(x f) + x D f = −2 E f − n f`. -/
theorem smoothAngular_add_smoothAngularAdjoint
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothAngular f x + smoothAngularAdjoint f x = ((n : ℝ) - 1) • f x := by
  have h := smoothDirac_smoothPosition_add hf
  have hX : smoothDirac (smoothPosition f) x = -((2 : ℝ) • smoothEuler f x) - (n : ℝ) • f x -
      CliffordAlgebra.ι (euclideanQuadraticForm n) x * smoothDirac f x := by
    rw [← h]; abel
  simp only [smoothAngular, smoothAngularAdjoint]
  rw [hX]
  module

/-- `y · (y/|y|) = −|y|`, written with `|y| = (|y|²)^{1/2}`. -/
theorem smoothPosition_ω_mul (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothPosition (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n)
        ((euclideanNorm y)⁻¹ • y) * f y) =
      fun y => (-1 : ℝ) • (euclideanNormSq y ^ (1 / 2 : ℝ) • f y) := by
  funext y
  simp only [smoothPosition]
  rw [map_smul, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
    ι_mul_ι_self_eq_neg_sq_euclideanNorm, smul_mul_assoc, one_mul, smul_smul, smul_smul]
  congr 1
  rw [euclideanNorm, Real.sqrt_eq_rpow]
  rcases eq_or_ne (euclideanNormSq y ^ (1 / 2 : ℝ)) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- **The second spherical form of the Dirac operator** [BDS82, 8.7, p. 49]:
`D = (∂_r + Γ̃/r) ω` off the origin, `ω = x/|x|`, as `D f = |x|⁻¹ (E (ω f) + Γ̃ (ω f))`,
`E = r ∂_r`. -/
theorem smoothDirac_eq_smoothAngularAdjoint (x : EuclideanPoint n) (hx : x ≠ 0)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = (euclideanNorm x)⁻¹ •
      (smoothEuler (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n)
          ((euclideanNorm y)⁻¹ • y) * f y) x +
        smoothAngularAdjoint (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n)
          ((euclideanNorm y)⁻¹ • y) * f y) x) := by
  have hρ : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (euclideanNormSq_ne_zero hx).symm
  have hr : euclideanNorm x = euclideanNormSq x ^ (1 / 2 : ℝ) := by
    rw [euclideanNorm, Real.sqrt_eq_rpow]
  have hr0 : euclideanNorm x ≠ 0 := by
    rw [hr]; exact (Real.rpow_pos_of_pos hρ _).ne'
  have hd : DifferentiableAt ℝ
      (cliffordCoordinates (fun y => euclideanNormSq y ^ (1 / 2 : ℝ) • f y)) x := by
    rw [show cliffordCoordinates (fun y => euclideanNormSq y ^ (1 / 2 : ℝ) • f y) =
        fun y => euclideanNormSq y ^ (1 / 2 : ℝ) • cliffordCoordinates f y from
      funext fun y => by simp [cliffordCoordinates_apply, map_smul]]
    exact (((contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).contDiffAt.differentiableAt (by simp)).rpow_const
      (Or.inl (euclideanNormSq_ne_zero hx))).smul hf
  have hDX : smoothDirac (smoothPosition (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n)
      ((euclideanNorm y)⁻¹ • y) * f y)) x =
      -((euclideanNorm x)⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) x * f x) +
        euclideanNorm x • smoothDirac f x) := by
    rw [smoothPosition_ω_mul, smoothDirac_const_smul_apply hd, smoothDirac_rpow_smul_apply hx hf,
      neg_one_smul, hr]
    congr 3
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hρ.le]
    ring
  simp only [smoothAngularAdjoint]
  rw [hDX, map_smul, smul_mul_assoc,
    show ∀ a b c : EuclideanCliffordAlgebra n, a + (-(-(b + c)) - b - a) = c by
      intro a b c; abel,
    smul_smul, inv_mul_cancel₀ hr0, one_smul]

/-- **`Γ̃` on inner spherical monogenics**: `Γ̃ P_k = (k + n − 1) P_k` everywhere, the companion of
`Γ P_k = −k P_k`, by `Γ + Γ̃ = (n − 1) 1`. -/
theorem smoothAngularAdjoint_realize_of_mem_homogeneousMonogenic {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k)
    (x : EuclideanPoint n) :
    smoothAngularAdjoint (cliffordPolynomialRealize n P) x =
      ((k : ℝ) + n - 1) • cliffordPolynomialRealize n P x := by
  have hm := (polynomialMonogenic_realize_smoothMonogenic
    ((mem_homogeneousMonogenicSubmodule P).1 hP).2).smoothMonogenicAt x
  have hd : DifferentiableAt ℝ (cliffordCoordinates (cliffordPolynomialRealize n P)) x :=
    hm.1.differentiableAt (by simp)
  have h := smoothAngular_add_smoothAngularAdjoint hd
  rw [smoothAngular_realize_of_mem_homogeneousMonogenic hP] at h
  rw [← sub_eq_of_eq_add' h.symm]
  module

/-- **The outer spherical monogenics of order `k` are `Γ̃`-eigenfunctions with eigenvalue `−k`**
[BDS82, 12.1.7, p. 90]: `Γ̃ Q_k = −k Q_k` off the origin, from `Γ Q_k = (k + n − 1) Q_k` and
`Γ + Γ̃ = (n − 1) 1`. -/
theorem smoothAngularAdjoint_of_isOuterSphericalMonogenic {k : ℕ}
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : IsOuterSphericalMonogenic k F)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothAngularAdjoint F x = (-(k : ℝ)) • F x := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates F) x :=
    (hF.1 x hx).1.differentiableAt (by simp)
  have h := smoothAngular_add_smoothAngularAdjoint hd
  rw [smoothAngular_of_isOuterSphericalMonogenic hF hx] at h
  rw [← sub_eq_of_eq_add' h.symm]
  module

/-- An outer spherical monogenic of order `k` is `I* P_k` for an inner one, and then
`Q_k(y) = |y|^{−(n+2k)} y P_k(y)` off the origin, `n ≥ 2`. -/
theorem exists_eq_rpow_smul_ι_mul_of_isOuterSphericalMonogenic (hn : 2 ≤ n) {k : ℕ}
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : IsOuterSphericalMonogenic k Q) :
    ∃ P ∈ homogeneousMonogenicSubmodule n k, ∀ y : EuclideanPoint n, y ≠ 0 →
      Q y = euclideanNormSq y ^ (-((n : ℝ) + 2 * k) / 2) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) y * cliffordPolynomialRealize n P y) := by
  obtain ⟨P, hP⟩ := (smoothInversionLinearEquiv n k hn).surjective ⟨Q, hQ⟩
  have hQeq : Q = smoothInversion (cliffordPolynomialRealize n P) := by
    have := congrArg Subtype.val hP
    rw [smoothInversionLinearEquiv_apply] at this
    exact this.symm
  refine ⟨P, P.2, fun y hy => ?_⟩
  have hρ : 0 < euclideanNormSq y :=
    lt_of_le_of_ne (euclideanNormSq_nonneg y) (euclideanNormSq_ne_zero hy).symm
  have hhom : ∀ t : ℝ, 0 < t → cliffordPolynomialRealize n P (t • y) =
      t ^ (k : ℝ) • cliffordPolynomialRealize n P y := fun t _ => by
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule _).1 P.2).1, Real.rpow_natCast]
  rw [hQeq, smoothInversion_eq_ι_mul_kelvinTransform hy, kelvinTransform_of_homogeneous hy hhom,
    inversionMap_eq_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Real.rpow_neg_one, ← Real.rpow_add hρ]
  congr 2
  ring

/-- **Outer spherical monogenics as quotients of harmonic polynomials** [BDS82, 12.1.7,
pp. 89–90], `n ≥ 2`: an outer spherical monogenic `Q_k` of order `k` is
`Q_k = H_{k+1}/|x|^{n+2k}` off the origin, `H_{k+1}` a homogeneous harmonic polynomial of degree
`k + 1` (namely `x P_k` for `Q_k = I* P_k`) satisfying `|x|² D H_{k+1} = (n + 2k) x H_{k+1}`,
the source's `D H_{k+1} = (m + 2k + 1) x H_{k+1}/|x|²` with `n = m + 1`. -/
theorem exists_eq_rpow_smul_homogeneousHarmonic_of_isOuterSphericalMonogenic (hn : 2 ≤ n)
    {k : ℕ} {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hQ : IsOuterSphericalMonogenic k Q) :
    ∃ H ∈ homogeneousHarmonicSubmodule n (k + 1),
      (∀ y : EuclideanPoint n, y ≠ 0 →
        Q y = euclideanNormSq y ^ (-((n : ℝ) + 2 * k) / 2) • cliffordPolynomialRealize n H y) ∧
      ∀ y : EuclideanPoint n, euclideanNormSq y • smoothDirac (cliffordPolynomialRealize n H) y =
        ((n : ℝ) + 2 * k) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) y * cliffordPolynomialRealize n H y) := by
  obtain ⟨P, hP, hQP⟩ := exists_eq_rpow_smul_ι_mul_of_isOuterSphericalMonogenic hn hQ
  have hPh := (mem_homogeneousMonogenicSubmodule P).1 hP
  refine ⟨polynomialPosition P, (mem_homogeneousHarmonicSubmodule _).2
    ⟨polynomialPosition_mem_homogeneous hPh.1,
      polynomialHarmonic_polynomialPosition hP⟩, fun y hy => ?_, fun y => ?_⟩
  · rw [hQP y hy, cliffordPolynomialRealize_polynomialPosition]
    rfl
  · have hhom : ∀ t : ℝ, 0 < t → cliffordPolynomialRealize n P (t • y) =
        t ^ (k : ℝ) • cliffordPolynomialRealize n P y := fun t _ => by
      rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hPh.1, Real.rpow_natCast]
    rw [cliffordPolynomialRealize_polynomialPosition,
      smoothDirac_smoothPosition_of_homogeneous hhom
        ((polynomialMonogenic_realize_smoothMonogenic hPh.2).smoothMonogenicAt y)]
    simp only [smoothPosition]
    rw [← mul_assoc, ι_mul_ι_self_eq_neg_sq_euclideanNorm, sq_euclideanNorm, smul_mul_assoc,
      one_mul]
    module

/-- **Outer spherical monogenics as Dirac derivatives of harmonic functions** [BDS82, 12.1.7,
p. 89], `n ≥ 2`, `n + 2k > 2`: an outer spherical monogenic `Q_k` of order `k` is `Q_k = D g` off
the origin, `g = H_k/|x|^{n+2k−2}` with `H_k = −P_k/(n + 2k − 2)` a homogeneous harmonic
polynomial of degree `k`, `Q_k = I* P_k`; `g` is harmonic off the origin and positively
homogeneous of degree `−(k + n − 2)`, the source's `−(m + k − 1)`, and `|x|^{n+2k−2}` is the
source's `|x|^{m+2k−1}`. The source's `Q_k = D̄ g` is this with its `g` the negative of the one
here, `D̄ = −D` in `ℝⁿ`. -/
theorem exists_eq_smoothDirac_of_isOuterSphericalMonogenic (hn : 2 ≤ n) {k : ℕ}
    (hnk : 2 < n + 2 * k) {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hQ : IsOuterSphericalMonogenic k Q) :
    ∃ H ∈ homogeneousHarmonicSubmodule n k, ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ y : EuclideanPoint n,
        g y = euclideanNormSq y ^ ((2 - (n : ℝ) - 2 * k) / 2) • cliffordPolynomialRealize n H y) ∧
      (∀ y : EuclideanPoint n, y ≠ 0 → Q y = smoothDirac g y) ∧
      (∀ y : EuclideanPoint n, y ≠ 0 → smoothLaplacian g y = 0) ∧
      ∀ t : ℝ, 0 < t → ∀ y : EuclideanPoint n, g (t • y) = t ^ (-((k : ℝ) + n - 2)) • g y := by
  obtain ⟨P, hP, hQP⟩ := exists_eq_rpow_smul_ι_mul_of_isOuterSphericalMonogenic hn hQ
  have hPh := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hc : ((n : ℝ) + 2 * k - 2) ≠ 0 := by
    have : (2 : ℝ) < n + 2 * k := by exact_mod_cast hnk
    linarith
  set c : ℝ := -((n : ℝ) + 2 * k - 2)⁻¹ with hcdef
  set b : ℝ := (2 - (n : ℝ) - 2 * k) / 2 with hbdef
  set P' : CliffordPolynomial n := c • P with hP'
  have hP'm : P' ∈ homogeneousMonogenicSubmodule n k := Submodule.smul_mem _ c hP
  have hP'h := (mem_homogeneousMonogenicSubmodule P').1 hP'm
  have hmono := polynomialMonogenic_realize_smoothMonogenic hP'h.2
  have hhom : ∀ y : EuclideanPoint n, ∀ t : ℝ, 0 < t → cliffordPolynomialRealize n P' (t • y) =
      t ^ (k : ℝ) • cliffordPolynomialRealize n P' y := fun y t _ => by
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP'h.1, Real.rpow_natCast]
  refine ⟨P', (mem_homogeneousHarmonicSubmodule _).2
      ⟨hP'h.1, PolynomialMonogenic.polynomialHarmonic P' hP'h.2⟩,
    fun y => euclideanNormSq y ^ b • cliffordPolynomialRealize n P' y,
    fun y => rfl, fun y hy => ?_, fun y hy => ?_, fun t ht y => ?_⟩
  · have hρ : 0 < euclideanNormSq y :=
      lt_of_le_of_ne (euclideanNormSq_nonneg y) (euclideanNormSq_ne_zero hy).symm
    rw [smoothDirac_rpow_smul_apply hy ((hmono.1.cliffordSmoothAt y).differentiableAt (by simp)),
      hmono.2, Pi.zero_apply, smul_zero, add_zero, hQP y hy, hP', map_smul, Pi.smul_apply,
      mul_smul_comm, smul_smul]
    congr 1
    rw [mul_comm _ c, ← mul_assoc, ← mul_assoc]
    have h1 : c * 2 * b = 1 := by
      rw [hcdef, hbdef]; field_simp; ring
    rw [h1, one_mul]
    congr 1
    rw [hbdef]; ring
  · have hK : (fun z => euclideanNormSq z ^ b • cliffordPolynomialRealize n P' z) =ᶠ[nhds y]
        kelvinTransform (cliffordPolynomialRealize n P') := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
      rw [kelvinTransform_of_homogeneous hz (hhom z), hbdef]
    rw [smoothLaplacian_congr_of_eventuallyEq hK,
      smoothLaplacian_kelvinTransform_apply hy (contDiffAt_two_cliffordPolynomialRealize _ _)]
    simp [kelvinTransform, hmono.smoothLaplacian_eq_zero]
  · beta_reduce
    rw [euclideanNormSq_smul, Real.mul_rpow (sq_nonneg t) (euclideanNormSq_nonneg y),
      cliffordPolynomialRealize_smul_of_mem_homogeneous hP'h.1, smul_smul, smul_smul,
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t k, mul_assoc,
      mul_comm (euclideanNormSq y ^ b), ← mul_assoc, ← Real.rpow_add ht]
    congr 2
    rw [hbdef]; push_cast; ring_nf

end CliffordAnalysis
