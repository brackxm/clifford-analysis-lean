/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicDistributionW
public import CliffordAnalysis.Spherical.Kelvin

/-!
# Principal values of spherical harmonics and the convolution operators of [BDS03, §6]

[BDS03, §§2, 6]. For a vector-valued homogeneous monogenic `P_p` (`IsVectorMonogenicHomogeneous`):

* `IsVectorMonogenicHomogeneous.smoothDirac_monogenicPart` and `.scalar_eq_monogenicPart_sub` —
  [BDS03, §2]: `R_{p+1} = −(1/(2p + 2))((m − 2)/(m + 2p) xP_p + P_px)` is left monogenic and
  homogeneous of degree `p + 1`, and `S_{p+1} = R_{p+1} − xP_p/(m + 2p)` for `P_p = ∂S_{p+1}`;
* `smoothInversion_vector_eq`, `IsVectorMonogenicHomogeneous.smoothDirac_outer_left`,
  `.smoothRightDirac_outer_right` — [BDS03, §2]: `Q^{(l)}_p = xP_p/r^{m+2p} = ωP_p(ω)/r^{m+p−1}` is
  left and `Q^{(r)}_p = P_px/r^{m+2p}` right monogenic off the origin, `Q^{(l)}_p` being the
  inversion `I*P_p` of `Smooth/Inversion.lean` (by `inversionMap_eq_smul`) and `Q^{(r)}_p` its
  reversion;
* `IsVectorMonogenicHomogeneous.sandwich_sub_eq_smul` and
  `.scalar_smul_eq_mul_monogenicPart_add` — [BDS03, §6]:
  `−2pωS_p(ω) = ωP_{p−1}(ω)ω − P_{p−1}(ω)` and `ωS_p(ω) = ωR_p(ω) + P_{p−1}(ω)/(m + 2p − 2)`;
* `sphericalHarmonicT`, `sphericalHarmonicU` — **the distributions `T^{(h)}_{λ,p} =
  −(1/2p)(U_{λ+1,p−1} + V_{λ+1,p−1})` and `U^{(h)}_{λ,p} = −(1/2p)(W_{λ+1,p−1} − T_{λ+1,p−1})`** of
  [BDS03, §6]; `sphericalHarmonicT_eq`, `sphericalHarmonicU_eq` — they are `Fp r^{λ+p}S_p(ω)` and
  `Fp r^{λ+p}ωS_p(ω)`, `⟨Fp r₊^{λ+p+m−1}, ∫ S_p(ω)φ(rω) dσ⟩` and its vector analogue;
  `tendsto_sphericalHarmonicT_principalValue`, `tendsto_sphericalHarmonicU_principalValue` — at
  `λ = −m − p` the principal values `Pv S_p(ω)/r^m` and `Pv ωS_p(ω)/r^m` (`p ≥ 2` for the
  second);
* `memLp_two_sphericalMonogenicKernels`, `sum_integral_sphere_sphericalMonogenicKernels` — the four
  kernels `P_p(ω)`, `ωP_p(ω)`, `P_p(ω)ω`, `ωP_p(ω)ω` are in `L²(S^{m−1})` with mean zero;
  `tendsto_convolution_sphericalMonogenic` — **the convolution operators**
  `K ∗ φ(y) = lim_{ε→0⁺} ∫_{|y−x|>ε} K(y − x) φ(x) dV(x)`, `K(x) = k(ω)/r^m`, are the four
  principal value distributions applied to `φ(y − ·)`, by the change of variables
  `tendsto_setIntegral_convolution_of_tendsto` of `ClassicalAnalysis/RadialDistribution/FinitePartRadialPseudofunction.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝐞" => euclideanCliffordGenerator
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## [BDS03, §2]: `R_{p+1}` and the outer spherical monogenics -/

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **`R_{p+1}` is left monogenic** [BDS03, §2]:
`∂(−(1/(2p + 2))((m − 2)/(m + 2p) xP_p + P_px)) = 0`, `m ≥ 1`. -/
theorem smoothDirac_monogenicPart (hm : 0 < m) (x : EuclideanPoint m) :
    smoothDirac (fun y => (-(1 / (2 * (p : ℝ) + 2))) •
      ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) • (ιₘ y * ∑ k, P k y • 𝐞 k) +
        (∑ k, P k y • 𝐞 k) * ιₘ y)) x = 0 := by
  have hmp : ((m : ℝ) + 2 * p) ≠ 0 := by positivity
  have hfun : (fun y => (-(1 / (2 * (p : ℝ) + 2))) •
      ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) • (ιₘ y * ∑ k, P k y • 𝐞 k) +
        (∑ k, P k y • 𝐞 k) * ιₘ y)) = fun y =>
      ((-(1 / (2 * (p : ℝ) + 2))) * (((m : ℝ) - 2) / ((m : ℝ) + 2 * p))) •
        (ιₘ y * ∑ k, P k y • 𝐞 k) + (-(1 / (2 * (p : ℝ) + 2))) • ((∑ k, P k y • 𝐞 k) * ιₘ y) := by
    funext y
    rw [smul_add, smul_smul]
  rw [hfun, smoothDirac_smul_add_smul_apply (hP.differentiableAt_position_mul x)
    (hP.differentiableAt_mul_position x), hP.smoothDirac_position_mul_vector x,
    hP.smoothDirac_mul_position sum_euclideanCliffordGenerator_sandwich x, smul_smul, smul_smul, ← add_smul]
  convert zero_smul ℝ (∑ k, P k x • 𝐞 k) using 2
  field_simp
  ring

/-- `R_{p+1}` is homogeneous of degree `p + 1`. -/
theorem monogenicPart_homogeneous (x : EuclideanPoint m) (t : ℝ) (ht : 0 < t) :
    (-(1 / (2 * (p : ℝ) + 2))) •
      ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) • (ιₘ (t • x) * ∑ k, P k (t • x) • 𝐞 k) +
        (∑ k, P k (t • x) • 𝐞 k) * ιₘ (t • x)) =
      t ^ ((p : ℝ) + 1) • ((-(1 / (2 * (p : ℝ) + 2))) •
      ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) • (ιₘ x * ∑ k, P k x • 𝐞 k) +
        (∑ k, P k x • 𝐞 k) * ιₘ x)) := by
  rw [hP.position_mul_homogeneous x t ht, hP.mul_position_homogeneous x t ht]
  module

omit hP in
/-- **`S_{p+1} = R_{p+1} − xP_p/(m + 2p)`** [BDS03, §2] for `P_p = ∂S_{p+1}`, `S_{p+1}`
homogeneous of degree `p + 1`, `m ≥ 1`. -/
theorem scalar_eq_monogenicPart_sub (hm : 0 < m) {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) (x : EuclideanPoint m) :
    S x • (1 : EuclideanCliffordAlgebra m) =
      (-(1 / (2 * (p : ℝ) + 2))) •
        ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) • (ιₘ x * ∑ k, P k x • 𝐞 k) +
          (∑ k, P k x • 𝐞 k) * ιₘ x) - (1 / ((m : ℝ) + 2 * p)) • (ιₘ x * ∑ k, P k x • 𝐞 k) := by
  have hmp : ((m : ℝ) + 2 * p) ≠ 0 := by positivity
  have hp2 : (2 * (p : ℝ) + 2) ≠ 0 := by positivity
  have h := position_mul_add_mul_position (P := P) hS hSs hSh x
  have hB : (∑ k, P k x • 𝐞 k) * ιₘ x =
      (-2 * ((p : ℝ) + 1) * S x) • (1 : EuclideanCliffordAlgebra m) -
        ιₘ x * ∑ k, P k x • 𝐞 k := by
    rw [← h]; abel
  rw [hB]
  match_scalars
  · have hia : (2 + (p : ℝ) * 2)⁻¹ * (2 + (p : ℝ) * 2) = 1 := inv_mul_cancel₀ (by positivity)
    linear_combination (-S x) * hia
  · field_simp
    ring

end IsVectorMonogenicHomogeneous

/-- **The inversion of a vector-valued homogeneous `P_p` is `Q^{(l)}_p`**: `I*P_p(y) =
(y/|y|^m)P_p(y/|y|²) = yP_p(y)/|y|^{m+2p}`. -/
theorem smoothInversion_vector_eq {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (y : EuclideanPoint m) :
    smoothInversion (fun z => ∑ k, P k z • b k) y =
      euclideanNorm y ^ (-((m : ℝ) + 2 * p)) • (ιₘ y * ∑ k, P k y • b k) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [smoothInversion, cauchyKernel_eq_smul_ι]
  have hρ : 0 < euclideanNormSq y :=
    lt_of_le_of_ne (euclideanNormSq_nonneg y) (Ne.symm (euclideanNormSq_ne_zero hy))
  have hsum : ∑ k, P k ((euclideanNormSq y)⁻¹ • y) • b k =
      ((euclideanNormSq y)⁻¹ ^ p) • ∑ k, P k y • b k := by
    simp only [hP.homogeneous, Finset.smul_sum, smul_smul]
  simp only [smoothInversion, cauchyKernel_eq_smul_ι, inversionMap_eq_smul]
  rw [hsum, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]
  congr 1
  ring

namespace IsCliffordMonogenicHomogeneous

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

/-- **`Q^{(l)}_p = xP_p/r^{m+2p}` is left monogenic** off the origin [BDS03, §2]: it is the
inversion of `P_p`, monogenic since `P_p` is. -/
theorem smoothDirac_outer_left {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothDirac (fun y => euclideanNorm y ^ (-((m : ℝ) + 2 * p)) • (ιₘ y * ∑ k, P k y • b k)) x =
      0 := by
  have hfun : (fun y => euclideanNorm y ^ (-((m : ℝ) + 2 * p)) • (ιₘ y * ∑ k, P k y • b k)) =
      smoothInversion (fun z => ∑ k, P k z • b k) :=
    funext fun y => (smoothInversion_vector_eq hP y).symm
  have h0 : smoothDirac (fun z => ∑ k, P k z • b k) (inversionMap x) = 0 := by
    simpa using congrFun hP.left (inversionMap x)
  rw [hfun, smoothDirac_smoothInversion_apply hx (hP.differentiableAt_vector _), h0, mul_zero,
    smul_zero]

/-- `Q^{(l)}_p` and `Q^{(r)}_p` have differentiable coordinates off the origin. -/
theorem differentiableAt_outer {x : EuclideanPoint m} (hx : x ≠ 0) (c : ℝ) :
    DifferentiableAt ℝ (cliffordCoordinates
        (fun y => euclideanNorm y ^ c • (ιₘ y * ∑ k, P k y • b k))) x ∧
      DifferentiableAt ℝ (cliffordCoordinates
        (fun y => euclideanNorm y ^ c • ((∑ k, P k y • b k) * ιₘ y))) x := by
  have hρ : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm (euclideanNormSq_ne_zero hx))
  have hn : DifferentiableAt ℝ (fun y => euclideanNorm y ^ c) x := by
    have hd : Differentiable ℝ (euclideanNormSq : EuclideanPoint m → ℝ) := by
      unfold euclideanNormSq; fun_prop
    have hs : DifferentiableAt ℝ (fun y => euclideanNorm y) x :=
      (hd x).sqrt hρ.ne'
    exact hs.rpow_const (Or.inl (Real.sqrt_pos.2 hρ).ne')
  have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
    fun i => rfl
  have h1 : (fun y => euclideanNorm y ^ c • (ιₘ y * ∑ k, P k y • b k)) =
      fun y => ∑ ik : Fin m × ι, (euclideanNorm y ^ c * (y ik.1 * P ik.2 y)) •
        (𝐞 ik.1 * b ik.2) := by
    funext y
    rw [ι_eq_sum_smul_generator]
    simp only [hgen, Fintype.sum_prod_type, Finset.sum_mul_sum, smul_mul_smul_comm,
      Finset.smul_sum, smul_smul]
  have h2 : (fun y => euclideanNorm y ^ c • ((∑ k, P k y • b k) * ιₘ y)) =
      fun y => ∑ ik : ι × Fin m, (euclideanNorm y ^ c * (P ik.1 y * y ik.2)) •
        (b ik.1 * 𝐞 ik.2) := by
    funext y
    rw [ι_eq_sum_smul_generator]
    simp only [hgen, Fintype.sum_prod_type, Finset.sum_mul_sum, smul_mul_smul_comm,
      Finset.smul_sum, smul_smul]
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact differentiableAt_cliffordCoordinates_sum_smul _ _ fun ik =>
      hn.mul ((differentiableAt_apply ik.1 x).mul (hP.differentiable ik.2 x))
  · rw [h2]
    exact differentiableAt_cliffordCoordinates_sum_smul _ _ fun ik =>
      hn.mul ((hP.differentiable ik.1 x).mul (differentiableAt_apply ik.2 x))

/-- **`Q^{(r)}_p = P_px/r^{m+2p}` is right monogenic** off the origin [BDS03, §2], [BDKD05, §3]:
its reversion is `εQ^{(l)}_p` when `bₖ^† = εbₖ` for every `k` (`ε = 1` for vectors,
`(−1)^{s(s−1)/2}` for `s`-vectors). -/
theorem smoothRightDirac_outer_right {ε : ℝ}
    (hrev : ∀ k, CliffordAlgebra.reverse (b k) = ε • b k) {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothRightDirac
        (fun y => euclideanNorm y ^ (-((m : ℝ) + 2 * p)) • ((∑ k, P k y • b k) * ιₘ y)) x = 0 := by
  have hrv : smoothReverse
      (fun y => euclideanNorm y ^ (-((m : ℝ) + 2 * p)) • ((∑ k, P k y • b k) * ιₘ y)) =
      fun y => ε • (euclideanNorm y ^ (-((m : ℝ) + 2 * p)) • (ιₘ y * ∑ k, P k y • b k)) +
        (0 : ℝ) • (euclideanNorm y ^ (-((m : ℝ) + 2 * p)) • (ιₘ y * ∑ k, P k y • b k)) := by
    funext y
    simp only [smoothReverse, map_smul, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι,
      map_sum, hrev, zero_smul, add_zero]
    have : ∑ k, P k y • ε • b k = ε • ∑ k, P k y • b k := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    rw [this, mul_smul_comm, smul_comm]
  have hd := (hP.differentiableAt_outer hx (-((m : ℝ) + 2 * p))).1
  rw [smoothRightDirac_apply_eq_reverse (hP.differentiableAt_outer hx _).2, hrv,
    smoothDirac_smul_add_smul_apply hd hd, hP.smoothDirac_outer_left hx]
  simp

/-- **`Q^{(l)}_p(x) = ωP_p(ω)/r^{m+p−1}` and `Q^{(r)}_p(x) = P_p(ω)ω/r^{m+p−1}`** for `x ≠ 0`,
`x = rω` [BDS03, §2]: homogeneous of degree `−(m + p − 1)`, with restrictions `ωP_p(ω)` and
`P_p(ω)ω` to the unit sphere. -/
theorem outer_eq_rpow_sphere {x : EuclideanPoint m} (hx : x ≠ 0) :
    euclideanNorm x ^ (-((m : ℝ) + 2 * p)) • (ιₘ x * ∑ k, P k x • b k) =
        euclideanNorm x ^ (-((m : ℝ) + p - 1)) •
          (ιₘ ((euclideanNorm x)⁻¹ • x) * ∑ k, P k ((euclideanNorm x)⁻¹ • x) • b k) ∧
      euclideanNorm x ^ (-((m : ℝ) + 2 * p)) • ((∑ k, P k x • b k) * ιₘ x) =
        euclideanNorm x ^ (-((m : ℝ) + p - 1)) •
          ((∑ k, P k ((euclideanNorm x)⁻¹ • x) • b k) * ιₘ ((euclideanNorm x)⁻¹ • x)) := by
  have hρ : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm (euclideanNormSq_ne_zero hx))
  have hr : 0 < euclideanNorm x := Real.sqrt_pos.2 hρ
  have hc : euclideanNorm x ^ (-((m : ℝ) + p - 1)) * ((euclideanNorm x)⁻¹ * (euclideanNorm x)⁻¹ ^ p)
      = euclideanNorm x ^ (-((m : ℝ) + 2 * p)) := by
    rw [← Real.rpow_natCast, Real.inv_rpow hr.le, ← Real.rpow_neg_one, ← Real.rpow_neg hr.le,
      ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  have hV : ∑ k, P k ((euclideanNorm x)⁻¹ • x) • b k =
      ((euclideanNorm x)⁻¹ ^ p) • ∑ k, P k x • b k := by
    simp only [hP.homogeneous, Finset.smul_sum, smul_smul]
  have hι : ιₘ ((euclideanNorm x)⁻¹ • x) = (euclideanNorm x)⁻¹ • ιₘ x := map_smul _ _ _
  refine ⟨?_, ?_⟩
  · rw [hι, hV, smul_mul_smul_comm, smul_smul, hc]
  · rw [hι, hV, smul_mul_smul_comm, smul_smul, mul_comm ((euclideanNorm x)⁻¹ ^ p), hc]

end IsCliffordMonogenicHomogeneous

/-! ## [BDS03, §6]: `ωS_p(ω)` -/

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}

/-- **`−2(p + 1)ωS_{p+1}(ω) = ωP_p(ω)ω − P_p(ω)`** on the unit sphere [BDS03, §6] (printed for
`S_p` and `P_{p−1}`), for `P_p = ∂S_{p+1}`. -/
theorem sandwich_sub_eq_smul {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ∞ S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    ιₘ x * (∑ k, P k x • 𝐞 k) * ιₘ x - ∑ k, P k x • 𝐞 k =
      (-2 * ((p : ℝ) + 1) * S x) • ιₘ x := by
  have h := position_mul_add_mul_position (P := P) hS hSs hSh x
  have hxx : ιₘ x * ιₘ x = -(1 : EuclideanCliffordAlgebra m) := by
    rw [ι_mul_ι_self_eq_neg_sq_euclideanNorm, hx]; simp
  have e : ιₘ x * (∑ k, P k x • 𝐞 k) * ιₘ x - ∑ k, P k x • 𝐞 k =
      ιₘ x * (ιₘ x * (∑ k, P k x • 𝐞 k) + (∑ k, P k x • 𝐞 k) * ιₘ x) -
        (ιₘ x * ιₘ x) * (∑ k, P k x • 𝐞 k) - ∑ k, P k x • 𝐞 k := by
    noncomm_ring
  rw [e, h, hxx, mul_smul_comm, mul_one, neg_one_mul, sub_neg_eq_add, add_sub_cancel_right]

/-- **`ωS_{p+1}(ω) = ωR_{p+1}(ω) + P_p(ω)/(m + 2p)`** on the unit sphere [BDS03, §6] (printed
for `S_p`, `R_p` and `P_{p−1}` with `m + 2p − 2`), `m ≥ 1`. -/
theorem scalar_smul_eq_mul_monogenicPart_add (hm : 0 < m) {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) {x : EuclideanPoint m}
    (hx : euclideanNorm x = 1) :
    S x • ιₘ x = ιₘ x * ((-(1 / (2 * (p : ℝ) + 2))) •
        ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) • (ιₘ x * ∑ k, P k x • 𝐞 k) +
          (∑ k, P k x • 𝐞 k) * ιₘ x)) + (1 / ((m : ℝ) + 2 * p)) • ∑ k, P k x • 𝐞 k := by
  have h := scalar_eq_monogenicPart_sub (P := P) hm hS hSs hSh x
  have hxx : ιₘ x * ιₘ x = -(1 : EuclideanCliffordAlgebra m) := by
    rw [ι_mul_ι_self_eq_neg_sq_euclideanNorm, hx]; simp
  have h2 := congrArg (ιₘ x * ·) h
  simp only [mul_smul_comm, mul_one, mul_sub] at h2
  rw [h2, ← mul_assoc (ιₘ x) (ιₘ x), hxx, neg_one_mul, smul_neg, sub_neg_eq_add, mul_smul_comm]

end IsVectorMonogenicHomogeneous

/-! ## The distributions `T^{(h)}_{λ,p}` and `U^{(h)}_{λ,p}` -/

variable (m) in
/-- **`T^{(h)}_{λ,p} = −(1/2p)(U_{λ+1,p−1} + V_{λ+1,p−1})`** [BDS03, §6], built on the
vector-valued monogenic `P_{p−1}`; it is scalar valued, `Fp r^{λ+p}S_p(ω)`
(`sphericalHarmonicT_eq`). -/
def sphericalHarmonicT (p : ℕ) (P : Fin m → EuclideanPoint m → ℝ) (s : ℝ)
    (φ : EuclideanPoint m → ℝ) : EuclideanCliffordAlgebra m :=
  (-(1 / (2 * (p : ℝ)))) •
    (sphericalMonogenicU m (p - 1) P (s + 1) φ + sphericalMonogenicV m (p - 1) P (s + 1) φ)

variable (m) in
/-- **`U^{(h)}_{λ,p} = −(1/2p)(W_{λ+1,p−1} − T_{λ+1,p−1})`** [BDS03, §6]; it is vector valued,
`Fp r^{λ+p}ωS_p(ω)` (`sphericalHarmonicU_eq`). -/
def sphericalHarmonicU (p : ℕ) (P : Fin m → EuclideanPoint m → ℝ) (s : ℝ)
    (φ : EuclideanPoint m → ℝ) : EuclideanCliffordAlgebra m :=
  (-(1 / (2 * (p : ℝ)))) •
    (sphericalMonogenicW m (p - 1) P (s + 1) φ - sphericalMonogenicT m (p - 1) P (s + 1) φ)

section Harmonic

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} {S : EuclideanPoint m → ℝ}
  {φ : EuclideanPoint m → ℝ}

/-- The exponent of `T^{(h)}_{λ,q+1}`: `λ + 1 + m − 1 + q_e + e = λ + (q + 1) + m − 1`. -/
theorem sphericalHarmonicT_exponent (s : ℝ) (q m : ℕ) :
    s + 1 + m - 1 + ((2 * (q / 2) : ℕ) : ℝ) + ((q % 2 : ℕ) : ℝ) = s + ((q + 1 : ℕ) : ℝ) + m - 1 := by
  have := natCast_two_mul_div_two_add_mod_two (R := ℝ) q
  push_cast at this ⊢
  linarith

/-- **`T^{(h)}_{λ,p} = Fp r^{λ+p}S_p(ω)`** [BDS03, §6], for `P_{p−1} = ∂S_p`: the scalar
`⟨Fp r₊^{λ+p+m−1}, ∫ S_p(ω)φ(rω) dσ⟩`. -/
theorem sphericalHarmonicT_eq (hp : 1 ≤ p) (hP : IsVectorMonogenicHomogeneous (p - 1) P)
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (s : ℝ) :
    sphericalHarmonicT m p P s φ =
      weightedFinitePart m 0 (s + p + m - 1) S φ • (1 : EuclideanCliffordAlgebra m) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [Nat.add_sub_cancel] at hP
  rw [sphericalHarmonicT, Nat.add_sub_cancel,
    hP.sphericalMonogenicU_add_V_neg hS hSs hSh hφ hcs (s + 1), smul_smul,
    weightedFinitePart_eq_zero_add hSs.continuous hφ hcs, sphericalHarmonicT_exponent]
  congr 1
  push_cast
  field_simp

/-- **`U^{(h)}_{λ,p} = Fp r^{λ+p}ωS_p(ω)`** [BDS03, §6], for `P_{p−1} = ∂S_p`:
`∑ⱼ ⟨Fp r₊^{λ+p+m−1}, ∫ ωⱼS_p(ω)φ(rω) dσ⟩ eⱼ`, by `ωP_{p−1}ω − P_{p−1} = −2pωS_p`. -/
theorem sphericalHarmonicU_eq (hp : 1 ≤ p) (hP : IsVectorMonogenicHomogeneous (p - 1) P)
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (s : ℝ) :
    sphericalHarmonicU m p P s φ =
      ∑ j, weightedFinitePart m 0 (s + p + m - 1) (fun x => x j * S x) φ • 𝐞 j := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [Nat.add_sub_cancel] at hP
  set ν := s + 1 + m - 1 + ((2 * (q / 2) : ℕ) : ℝ)
  have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
    fun i => rfl
  have h := sum_weightedFinitePart_smul_congr hφ hcs (q % 2) ν
    (fun a : (Fin m × Fin m × Fin m) ⊕ Fin m => match a with
      | Sum.inl ikj => fun x => x ikj.1 * P ikj.2.1 x * x ikj.2.2
      | Sum.inr k => P k)
    (fun a => match a with
      | Sum.inl ikj => 𝐞 ikj.1 * 𝐞 ikj.2.1 * 𝐞 ikj.2.2
      | Sum.inr k => -𝐞 k)
    (fun j x => x j * S x) (fun j => (-2 * ((q : ℝ) + 1)) • 𝐞 j)
    (fun a => by
      rcases a with ikj | k
      · exact (hP.contDiff_sandwich _ _ _).continuous
      · exact (hP.contDiff k).continuous)
    (fun j => (continuous_apply j).mul hSs.continuous)
    (fun u => by
      have hu : euclideanNorm (euclideanSpaceEquiv m u) = 1 := by
        rw [euclideanNorm_euclideanSpaceEquiv]; exact mem_unitSphere_iff.1 u.2
      have key := IsVectorMonogenicHomogeneous.sandwich_sub_eq_smul (P := P) hS hSs hSh hu
      rw [ι_eq_sum_smul_generator] at key
      simp only [hgen] at key
      rw [← sum_sum_sum_smul_generator_sandwich] at key
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, smul_neg, Finset.sum_neg_distrib,
        ← sub_eq_add_neg, key, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun j _ => by congr 1; ring)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, smul_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg] at h
  rw [sphericalHarmonicU, Nat.add_sub_cancel, sphericalMonogenicW, cliffordSphericalW, sphericalMonogenicT, cliffordSphericalT, h,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul, weightedFinitePart_eq_zero_add (w := fun x => x j * S x)
    ((continuous_apply j).mul hSs.continuous) hφ hcs, sphericalHarmonicT_exponent]
  congr 1
  push_cast
  field_simp

/-- **`T^{(h)}_{−m−p,p} = Pv S_p(ω)/r^m`** [BDS03, §6], `m ≥ 2`. -/
theorem tendsto_sphericalHarmonicT_principalValue (hm : 2 ≤ m) (hp : 1 ≤ p)
    (hP : IsVectorMonogenicHomogeneous (p - 1) P) (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ∞ S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) :
    ∃ c : ℝ, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 c) ∧
      sphericalHarmonicT m p P (-(m : ℝ) - p) φ = c • (1 : EuclideanCliffordAlgebra m) := by
  refine ⟨_, ?_, sphericalHarmonicT_eq hp hP hS hSs hSh hφ hcs _⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [Nat.add_sub_cancel] at hP
  have h := hP.tendsto_scalar_principalValue (by omega) (by omega) hS hSs hSh hφ hcs
  rw [weightedFinitePart_eq_zero_add hSs.continuous hφ hcs, principalValue_weightedExponent] at h
  convert h using 3
  push_cast
  ring

/-- `∫_{S^{m−1}} ωS_p(ω) dσ = 0` for `p ≥ 2`, `P_{p−1} = ∂S_p`: by `−2pωS_p = ωP_{p−1}ω − P_{p−1}`,
both of mean zero. -/
theorem integral_sphere_coord_mul_scalar_eq_zero (hp : 2 ≤ p)
    (hP : IsVectorMonogenicHomogeneous (p - 1) P) (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ∞ S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x) (j : Fin m) :
    ∫ u, (euclideanSpaceEquiv m u) j * S (euclideanSpaceEquiv m u) ∂sphereMeasure m = 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ p by omega)
  simp only [Nat.add_sub_cancel] at hP
  have hq : 1 ≤ q := by omega
  have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
    fun i => rfl
  have h := sum_mean_smul_congr (φ := fun _ => (1 : ℝ)) continuous_const 0 1
    (fun a : (Fin m × Fin m × Fin m) ⊕ Fin m => match a with
      | Sum.inl ikj => fun x => x ikj.1 * P ikj.2.1 x * x ikj.2.2
      | Sum.inr k => P k)
    (fun a => match a with
      | Sum.inl ikj => 𝐞 ikj.1 * 𝐞 ikj.2.1 * 𝐞 ikj.2.2
      | Sum.inr k => -𝐞 k)
    (fun j x => x j * S x) (fun j => (-2 * ((q : ℝ) + 1)) • 𝐞 j)
    (fun a => by
      rcases a with ikj | k
      · exact (hP.contDiff_sandwich _ _ _).continuous
      · exact (hP.contDiff k).continuous)
    (fun j => (continuous_apply j).mul hSs.continuous)
    (fun u => by
      have hu : euclideanNorm (euclideanSpaceEquiv m u) = 1 := by
        rw [euclideanNorm_euclideanSpaceEquiv]; exact mem_unitSphere_iff.1 u.2
      have key := IsVectorMonogenicHomogeneous.sandwich_sub_eq_smul (P := P) hS hSs hSh hu
      rw [ι_eq_sum_smul_generator] at key
      simp only [hgen] at key
      rw [← sum_sum_sum_smul_generator_sandwich] at key
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, smul_neg, Finset.sum_neg_distrib,
        ← sub_eq_add_neg, key, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun j _ => by congr 1; ring)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, smul_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg, sphereIntegralRadialWeight, pow_zero, one_mul, mul_one] at h
  rw [hP.sum_integral_sphere_sandwich_eq_zero hq] at h
  simp only [hP.integral_sphere_eq_zero linearIndependent_euclideanCliffordGenerator hq, zero_smul, Finset.sum_const_zero, sub_zero] at h
  have h2 : ∑ j, ((-2 * ((q : ℝ) + 1)) * ∫ u, (euclideanSpaceEquiv m u) j *
      S (euclideanSpaceEquiv m u) ∂sphereMeasure m) • 𝐞 j = 0 := by
    rw [h]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
  have h3 := congrFun (eq_zero_of_sum_smul_generator_eq_zero h2) j
  have hc : (-2 * ((q : ℝ) + 1)) ≠ 0 := by
    have : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    linarith
  exact (mul_eq_zero.1 h3).resolve_left hc


/-- **`U^{(h)}_{−m−p,p} = Pv ωS_p(ω)/r^m`** [BDS03, §6], `p ≥ 2`: each coordinate of
`⟨U^{(h)}_{−m−p,p}, φ⟩ = −(1/2p)⟨W_{−m−p+1,p−1} − T_{−m−p+1,p−1}, φ⟩` is
`lim_{ε→0⁺} ∫_{|x|>ε} ωⱼS_p(ω) φ(x)/|x|^m dV(x)`. -/
theorem tendsto_sphericalHarmonicU_principalValue (hm : 0 < m) (hp : 2 ≤ p)
    (hP : IsVectorMonogenicHomogeneous (p - 1) P) (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ∞ S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) :
    ∃ c : Fin m → ℝ, (∀ j, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (((euclideanNorm y)⁻¹ • y) j * S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 (c j))) ∧
      sphericalHarmonicU m p P (-(m : ℝ) - p) φ = ∑ j, c j • 𝐞 j := by
  refine ⟨_, fun j => ?_, sphericalHarmonicU_eq (by omega) hP hS hSs hSh hφ hcs _⟩
  have hw : Continuous (fun x : EuclideanPoint m => x j * S x) :=
    (continuous_apply j).mul hSs.continuous
  rw [show -(m : ℝ) - p + p + m - 1 = -1 by ring]
  refine tendsto_setIntegral_weight_div_rpow_neg hm hw hφ hcs ?_
  rw [sphereIntegralRadialWeight_zero, integral_sphere_coord_mul_scalar_eq_zero hp hP hS hSs hSh j,
    zero_mul]

/-- **[BDS03, §6]**: `⟨T^{(h)}_{λ,2k}, φ⟩ = −(a_m/4k)⟨Fp r₊^{λ+m+2k−2}, Σ¹_{2k−1}[φ] + Σ³_{2k−1}[φ]⟩`,
`k ≥ 1`, with `a_mΣ¹ = ∑ᵢₗ rM_{xᵢPₗ}[φ] eᵢeₗ`, `a_mΣ³ = ∑ᵢₗ rM_{xᵢPₗ}[φ] eₗeᵢ`. -/
theorem sphericalHarmonicT_two_mul {k : ℕ} (hk : 1 ≤ k) (s : ℝ) :
    sphericalHarmonicT m (2 * k) P s φ = (-(1 / (4 * (k : ℝ)))) •
      ∑ i, ∑ l, weightedFinitePart m 1 (s + m + 2 * k - 2) (fun x => x i * P l x) φ •
        (𝐞 i * 𝐞 l + 𝐞 l * 𝐞 i) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
  have h2 : (2 * k' + 1) % 2 = 1 := by omega
  have h3 : (2 * k' + 1) / 2 = k' := by omega
  have he : s + 1 + m - 1 + ((2 * k' : ℕ) : ℝ) = s + m + 2 * ((k' + 1 : ℕ) : ℝ) - 2 := by
    push_cast; ring
  simp only [sphericalHarmonicT, h1, sphericalMonogenicU, cliffordSphericalU, sphericalMonogenicV, cliffordSphericalV, h2, h3, he,
    ← Finset.sum_add_distrib, ← smul_add]
  congr 1
  push_cast
  ring

/-- **[BDS03, §6]**: `⟨T^{(h)}_{λ,2k+1}, φ⟩ =
−(a_m/(2(2k + 1)))⟨Fp r₊^{λ+m+2k}, Σ¹_{2k}[φ] + Σ³_{2k}[φ]⟩`. -/
theorem sphericalHarmonicT_two_mul_add_one (k : ℕ) (s : ℝ) :
    sphericalHarmonicT m (2 * k + 1) P s φ = (-(1 / (2 * (2 * (k : ℝ) + 1)))) •
      ∑ i, ∑ l, weightedFinitePart m 0 (s + m + 2 * k) (fun x => x i * P l x) φ •
        (𝐞 i * 𝐞 l + 𝐞 l * 𝐞 i) := by
  have h2 : 2 * k % 2 = 0 := by omega
  have h3 : 2 * k / 2 = k := by omega
  have he : s + 1 + m - 1 + ((2 * k : ℕ) : ℝ) = s + m + 2 * k := by push_cast; ring
  simp only [sphericalHarmonicT, Nat.add_sub_cancel, sphericalMonogenicU, cliffordSphericalU, sphericalMonogenicV, cliffordSphericalV, h2,
    h3, he, ← Finset.sum_add_distrib, ← smul_add]
  congr 1
  push_cast
  ring

/-- **[BDS03, §6]**: `⟨U^{(h)}_{λ,2k}, φ⟩ = −(a_m/4k)⟨Fp r₊^{λ+m+2k−2}, Σ²_{2k−1}[φ] − Σ⁰_{2k−1}[φ]⟩`,
`k ≥ 1`. -/
theorem sphericalHarmonicU_two_mul {k : ℕ} (hk : 1 ≤ k) (s : ℝ) :
    sphericalHarmonicU m (2 * k) P s φ = (-(1 / (4 * (k : ℝ)))) •
      (∑ i, ∑ l, ∑ j, weightedFinitePart m 1 (s + m + 2 * k - 2) (fun x => x i * P l x * x j) φ •
          (𝐞 i * 𝐞 l * 𝐞 j) -
        ∑ l, weightedFinitePart m 1 (s + m + 2 * k - 2) (P l) φ • 𝐞 l) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
  have h2 : (2 * k' + 1) % 2 = 1 := by omega
  have h3 : (2 * k' + 1) / 2 = k' := by omega
  have he : s + 1 + m - 1 + ((2 * k' : ℕ) : ℝ) = s + m + 2 * ((k' + 1 : ℕ) : ℝ) - 2 := by
    push_cast; ring
  simp only [sphericalHarmonicU, h1, sphericalMonogenicW, cliffordSphericalW, sphericalMonogenicT, cliffordSphericalT, h2, h3, he]
  congr 1
  push_cast
  ring

/-- **[BDS03, §6]**, corrected: `⟨U^{(h)}_{λ,2k+1}, φ⟩ =
−(a_m/(2(2k + 1)))⟨Fp r₊^{λ+m+2k}, Σ²_{2k}[φ] − Σ⁰_{2k}[φ]⟩` (printed with `+`,
`exists_sphericalHarmonicU_ne_printed`). -/
theorem sphericalHarmonicU_two_mul_add_one (k : ℕ) (s : ℝ) :
    sphericalHarmonicU m (2 * k + 1) P s φ = (-(1 / (2 * (2 * (k : ℝ) + 1)))) •
      (∑ i, ∑ l, ∑ j, weightedFinitePart m 0 (s + m + 2 * k) (fun x => x i * P l x * x j) φ •
          (𝐞 i * 𝐞 l * 𝐞 j) -
        ∑ l, weightedFinitePart m 0 (s + m + 2 * k) (P l) φ • 𝐞 l) := by
  have h2 : 2 * k % 2 = 0 := by omega
  have h3 : 2 * k / 2 = k := by omega
  have he : s + 1 + m - 1 + ((2 * k : ℕ) : ℝ) = s + m + 2 * k := by push_cast; ring
  simp only [sphericalHarmonicU, Nat.add_sub_cancel, sphericalMonogenicW, cliffordSphericalW, sphericalMonogenicT, cliffordSphericalT, h2,
    h3, he]
  congr 1
  push_cast
  ring

end Harmonic

/-! ## [BDS03, §6]: the kernels and the convolution operators -/

section Convolution

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} {φ : EuclideanPoint m → ℝ}

/-- **The kernels `k(ω)` of [BDS03, §6] are in `L²(S^{m−1})`**: `P_p(ω)`, `ωP_p(ω)`, `P_p(ω)ω` and
`ωP_p(ω)ω`, read through every linear functional `ℓ` of `R_{0,m}`. -/
theorem memLp_two_sphericalMonogenicKernels (hP : IsVectorMonogenicHomogeneous p P)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    MemLp (fun u : unitSphere m => ℓ (∑ k, P k (euclideanSpaceEquiv m u) • 𝐞 k)) 2
        (sphereMeasure m) ∧
      MemLp (fun u : unitSphere m => ℓ (ιₘ (euclideanSpaceEquiv m u) *
        ∑ k, P k (euclideanSpaceEquiv m u) • 𝐞 k)) 2 (sphereMeasure m) ∧
      MemLp (fun u : unitSphere m => ℓ ((∑ k, P k (euclideanSpaceEquiv m u) • 𝐞 k) *
        ιₘ (euclideanSpaceEquiv m u))) 2 (sphereMeasure m) ∧
      MemLp (fun u : unitSphere m => ℓ (ιₘ (euclideanSpaceEquiv m u) *
        (∑ k, P k (euclideanSpaceEquiv m u) • 𝐞 k) * ιₘ (euclideanSpaceEquiv m u))) 2
        (sphereMeasure m) := by
  have hu : Continuous (fun u : unitSphere m => euclideanSpaceEquiv m u) :=
    (euclideanSpaceEquiv m).continuous.comp continuous_subtype_val
  have hPk : ∀ k, Continuous (fun u : unitSphere m => P k (euclideanSpaceEquiv m u)) := fun k =>
    (hP.contDiff k).continuous.comp hu
  have hxi : ∀ i, Continuous (fun u : unitSphere m => (euclideanSpaceEquiv m u) i) := fun i =>
    (continuous_apply i).comp hu
  have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
    fun i => rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  refine Continuous.memLp_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _) <;>
  simp only [ι_eq_sum_smul_generator, hgen, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  · exact continuous_finsetSum _ fun k _ => (hPk k).mul continuous_const
  · exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((hxi _).mul (hPk _)).mul continuous_const
  · exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((hPk _).mul (hxi _)).mul continuous_const
  · exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun c _ => (((hxi _).mul (hPk _)).mul (hxi _)).mul continuous_const

/-- **The kernels `k(ω)` of [BDS03, §6] have mean zero on `S^{m−1}`**: `∫P_p(ω) dσ = 0` and
`∫ωP_p(ω)ω dσ = 0` for `p ≥ 1`, `∫ωP_p(ω) dσ = ∫P_p(ω)ω dσ = 0` for `p + m ≥ 2`, assembled. -/
theorem sum_integral_sphere_sphericalMonogenicKernels (hP : IsVectorMonogenicHomogeneous p P) :
    (1 ≤ p → ∑ k, (∫ u, P k (euclideanSpaceEquiv m u) ∂sphereMeasure m) • 𝐞 k = 0) ∧
      (1 < p + m → ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m) • (𝐞 i * 𝐞 k) = 0) ∧
      (1 < p + m → ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m) • (𝐞 k * 𝐞 i) = 0) ∧
      (1 ≤ p → ∑ i, ∑ k, ∑ j, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u) *
        (euclideanSpaceEquiv m u) j ∂sphereMeasure m) • (𝐞 i * 𝐞 k * 𝐞 j) = 0) :=
  ⟨fun hp => by simp [hP.integral_sphere_eq_zero linearIndependent_euclideanCliffordGenerator hp],
    fun hpm => (hP.sum_integral_sphere_coord_mul_smul_eq_zero hpm).1,
    fun hpm => (hP.sum_integral_sphere_coord_mul_smul_eq_zero hpm).2,
    fun hp => hP.sum_integral_sphere_sandwich_eq_zero hp⟩

/-- **The convolution operators of [BDS03, §6]**: for `K(x) = k(ω)/r^m` with `k` one of `P_p(ω)`
(`p ≥ 1`), `ωP_p(ω)`, `P_p(ω)ω` (`p + m ≥ 2`), `ωP_p(ω)ω` (`p ≥ 1`),
`K ∗ φ(y) = lim_{ε→0⁺} ∫_{|y−x|>ε} K(y − x) φ(x) dV(x)` exists and is the principal value
distribution `T_{−m−p,p}`, `U_{−m−p,p}`, `V_{−m−p,p}`, `W_{−m−p,p}` applied to `φ(y − ·)`, read
through every linear functional `ℓ`. -/
theorem tendsto_convolution_sphericalMonogenic (hp : 1 ≤ p) (hm : 0 < m)
    (hP : IsVectorMonogenicHomogeneous p P) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (y : EuclideanPoint m) :
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ (∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • 𝐞 k) * φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - p) fun z => φ (y - z)))) ∧
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ (ιₘ ((euclideanNorm (y - x))⁻¹ • (y - x)) *
            ∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • 𝐞 k) * φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicU m p P (-(m : ℝ) - p) fun z => φ (y - z)))) ∧
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ ((∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • 𝐞 k) *
            ιₘ ((euclideanNorm (y - x))⁻¹ • (y - x))) * φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicV m p P (-(m : ℝ) - p) fun z => φ (y - z)))) ∧
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ (ιₘ ((euclideanNorm (y - x))⁻¹ • (y - x)) *
            (∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • 𝐞 k) *
            ιₘ ((euclideanNorm (y - x))⁻¹ • (y - x))) * φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - p) fun z => φ (y - z)))) := by
  have hψ : ContDiff ℝ ∞ (fun z => φ (y - z)) := hφ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport (fun z => φ (y - z)) := hcs.comp_homeomorph (Homeomorph.subLeft y)
  have hpm : 1 < p + m := by omega
  exact ⟨tendsto_setIntegral_convolution_of_tendsto (g := fun z t => euclideanNorm z ^ (-(m : ℝ)) *
      (ℓ (∑ k, P k ((euclideanNorm z)⁻¹ • z) • 𝐞 k) * t)) y
      (hP.tendsto_dual_sphericalMonogenicT_principalValue hp hm hψ hψc ℓ),
    tendsto_setIntegral_convolution_of_tendsto (g := fun z t => euclideanNorm z ^ (-(m : ℝ)) *
      (ℓ (ιₘ ((euclideanNorm z)⁻¹ • z) * ∑ k, P k ((euclideanNorm z)⁻¹ • z) • 𝐞 k) * t)) y
      (hP.tendsto_dual_sphericalMonogenicU_principalValue hm hpm hψ hψc ℓ),
    tendsto_setIntegral_convolution_of_tendsto (g := fun z t => euclideanNorm z ^ (-(m : ℝ)) *
      (ℓ ((∑ k, P k ((euclideanNorm z)⁻¹ • z) • 𝐞 k) * ιₘ ((euclideanNorm z)⁻¹ • z)) * t)) y
      (hP.tendsto_dual_sphericalMonogenicV_principalValue hm hpm hψ hψc ℓ),
    tendsto_setIntegral_convolution_of_tendsto (g := fun z t => euclideanNorm z ^ (-(m : ℝ)) *
      (ℓ (ιₘ ((euclideanNorm z)⁻¹ • z) * (∑ k, P k ((euclideanNorm z)⁻¹ • z) • 𝐞 k) *
        ιₘ ((euclideanNorm z)⁻¹ • z)) * t)) y
      (tendsto_dual_sphericalMonogenicW_principalValue hp hm hP hψ hψc ℓ)⟩

end Convolution


/-! ## The printed forms of [BDS03, Proposition 3.2 (iii)] and [BDS03, §6] that fail -/

section Errata

/-- **The printed coefficient of [BDS03, Proposition 3.2 (iii)] fails for odd `p`**: the paper
recalls `∂U_{λ,p} = V_{λ,p}∂ = −(λ + m − 1 + 2p_e)T_{λ−1,p}` from [BDS04, Proposition 11.1], which
has `2p` (`−(λ + m + 1 + 4k)T_{λ−1,2k+1}`); at `m = 2`, `p = 1`, `P = (x₁, x₀)`, `λ = 1` and a bump
about `(3, 3)` the two sides are `−4T_{0,1}` and `−2T_{0,1}`, and the first coordinate of
`T_{0,1}` is `∫ x₁φ(x) dx > 0`. -/
theorem exists_leftDirac_sphericalMonogenicU_ne_printed :
    ∃ φ : EuclideanPoint 2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      leftDiracFunctional (sphericalMonogenicU 2 1 gradientProductPlane 1) φ ≠
        (-((1 : ℝ) + ((2 : ℕ) : ℝ) - 1 + 2 * ((2 * (1 / 2) : ℕ) : ℝ))) •
          sphericalMonogenicT 2 1 gradientProductPlane (1 - 1) φ := by
  have hP := isVectorMonogenicHomogeneous_gradientProductPlane
  set c : EuclideanPoint 2 := ![3, 3]
  let b : ContDiffBump c := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun h => ?_⟩
  have hU := leftDirac_cliffordSphericalU_eq (m := 2) two_pos hP b.contDiff b.hasCompactSupport
    (s := 1) (fun n _ hn => by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      push_cast at hn
      linarith)
  rw [hU] at h
  have e1 : (-((1 : ℝ) + ((2 : ℕ) : ℝ) - 1 + 2 * ((1 : ℕ) : ℝ))) = -4 := by norm_num
  have e2 : (-((1 : ℝ) + ((2 : ℕ) : ℝ) - 1 + 2 * ((2 * (1 / 2) : ℕ) : ℝ))) = -2 := by norm_num
  rw [e1, e2] at h
  have hT0 : sphericalMonogenicT 2 1 gradientProductPlane (1 - 1) b = 0 := by
    have h2 : (2 : ℝ) • sphericalMonogenicT 2 1 gradientProductPlane (1 - 1) b = 0 := by
      have h3 : (-4 : ℝ) • sphericalMonogenicT 2 1 gradientProductPlane (1 - 1) b -
          (-2 : ℝ) • sphericalMonogenicT 2 1 gradientProductPlane (1 - 1) b = 0 := by
        rw [h, sub_self]
      rw [← neg_eq_zero, ← h3]
      module
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [sphericalMonogenicT, cliffordSphericalT_eq_integral two_pos hP b.contDiff b.hasCompactSupport
    (by norm_num)] at hT0
  have hcoef := congrFun (eq_zero_of_sum_smul_generator_eq_zero hT0) 0
  have hexp : (1 : ℝ) - 1 + ((1 : ℕ) : ℝ) = 1 := by norm_num
  simp only [hexp, Pi.zero_apply] at hcoef
  have hball : ∀ y ∈ Metric.ball c 2, 1 < y 1 := by
    intro y hy
    have h1 := (norm_le_pi_norm (y - c) 1).trans_lt
      (by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hy)
    simp only [Pi.sub_apply, Real.norm_eq_abs, c] at h1
    norm_num at h1
    linarith [(abs_lt.1 h1).1]
  have hval : ∀ y : EuclideanPoint 2, euclideanNorm y ^ (1 : ℝ) *
      (gradientProductPlane 0 ((euclideanNorm y)⁻¹ • y) * b y) =
      euclideanNorm y ^ (1 : ℝ) * ((euclideanNorm y)⁻¹ * y 1) * b y := fun y => by
    simp only [gradientProductPlane, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hval] at hcoef
  have hnn : ∀ y : EuclideanPoint 2,
      0 ≤ euclideanNorm y ^ (1 : ℝ) * ((euclideanNorm y)⁻¹ * y 1) * b y := by
    intro y
    by_cases hy : y ∈ Metric.ball c 2
    · have := hball y hy
      have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
      have := b.nonneg (x := y)
      have : 0 ≤ y 1 := by linarith
      positivity
    · rw [← b.support_eq] at hy
      simp [Function.notMem_support.1 hy]
  have hint0 := integrable_euclideanNorm_rpow_mul (m := 2) two_pos b.contDiff b.hasCompactSupport
    (s := 1) (by norm_num)
  have hpos : 0 < ∫ y, euclideanNorm y ^ (1 : ℝ) * ((euclideanNorm y)⁻¹ * y 1) * b y := by
    rw [integral_pos_iff_support_of_nonneg hnn]
    · refine lt_of_lt_of_le (Metric.measure_ball_pos volume c two_pos)
        (measure_mono fun y (hy : y ∈ Metric.ball c 2) => ?_)
      have h1 := hball y hy
      have hb : 0 < b y := b.pos_of_mem_ball hy
      have hn : 0 < euclideanNorm y :=
        lt_of_lt_of_le (by linarith) ((le_abs_self _).trans (abs_apply_le_euclideanNorm y 1))
      exact (by positivity : 0 < euclideanNorm y ^ (1 : ℝ) * ((euclideanNorm y)⁻¹ * y 1) *
        b y).ne'
    · refine hint0.mono ?_ (Eventually.of_forall fun y => ?_)
      · refine (((continuous_euclideanNorm.measurable.pow_const _).mul
          ((continuous_euclideanNorm.measurable.inv).mul (measurable_pi_apply 1))).mul
          (b.contDiff (n := 0)).continuous.measurable).aestronglyMeasurable
      · have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
        have ha1 := abs_apply_le_euclideanNorm y 1
        rw [show euclideanNorm y ^ (1 : ℝ) * ((euclideanNorm y)⁻¹ * y 1) * b y =
          euclideanNorm y ^ (1 : ℝ) * b y * (y 1 / euclideanNorm y) by ring, norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg h0]
        exact div_le_one_of_le₀ ha1 h0
  linarith

/-- **The printed sign of `⟨U^{(h)}_{λ,2k+1}, φ⟩` in [BDS03, §6] fails**: the paper prints
`−(a_m/(2(2k + 1)))⟨Fp r₊^{λ+m+2k}, Σ²_{2k}[φ] + Σ⁰_{2k}[φ]⟩` for the definition
`U^{(h)}_{λ,2k+1} = −(1/(2(2k + 1)))(W_{λ+1,2k} − T_{λ+1,2k})`, with `−` (as for
`U^{(h)}_{λ,2k}`); the two differ by `T_{λ+1,2k}/(2k + 1)`, which at `m = 1`, `k = 0`,
`P_0 = e₀`, `λ = −1` and a bump `φ ≥ 0` is `∫ φ ≠ 0`. -/
theorem exists_sphericalHarmonicU_ne_printed :
    ∃ φ : EuclideanPoint 1 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      sphericalHarmonicU 1 (2 * 0 + 1)
          (fun k (_ : EuclideanPoint 1) => if k = 0 then (1 : ℝ) else 0) (-1) φ ≠
        (-(1 / (2 * (2 * ((0 : ℕ) : ℝ) + 1)))) •
          (∑ i, ∑ l, ∑ j, weightedFinitePart 1 0 (-1 + ((1 : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ))
              (fun x => x i * (if l = 0 then (1 : ℝ) else 0) * x j) φ • (𝐞 i * 𝐞 l * 𝐞 j) +
            ∑ l, weightedFinitePart 1 0 (-1 + ((1 : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ))
              (fun _ => if l = 0 then (1 : ℝ) else 0) φ • 𝐞 l) := by
  let b : ContDiffBump (0 : EuclideanPoint 1) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun h => ?_⟩
  rw [sphericalHarmonicU_two_mul_add_one 0 (-1)] at h
  have hc : (-(1 / (2 * (2 * ((0 : ℕ) : ℝ) + 1)))) ≠ 0 := by norm_num
  have h1 := smul_right_injective _ hc h
  set A := ∑ i, ∑ l, ∑ j, weightedFinitePart 1 0 (-1 + ((1 : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ))
    (fun x => x i * (if l = 0 then (1 : ℝ) else 0) * x j) b • (𝐞 i * 𝐞 l * 𝐞 j)
  set B := ∑ l : Fin 1, weightedFinitePart 1 0 (-1 + ((1 : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ))
    (fun _ => if l = 0 then (1 : ℝ) else 0) b • 𝐞 l with hB
  have hB0 : B = 0 := by
    have h2 : (2 : ℝ) • B = 0 := by
      have h3 : A + B - (A - B) = 0 := by rw [h1, sub_self]
      rw [← h3]
      module
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hB] at hB0
  have hcoef := congrFun (eq_zero_of_sum_smul_generator_eq_zero hB0) 0
  simp only [Pi.zero_apply, ite_true] at hcoef
  rw [weightedFinitePart_eq_integral one_pos continuous_const b.contDiff b.hasCompactSupport 0
    (by norm_num)] at hcoef
  have hexp : (-1 : ℝ) + ((1 : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1 =
      0 := by
    norm_num
  simp only [hexp, Real.rpow_zero, one_mul] at hcoef
  exact (b.integral_pos (μ := volume)).ne' hcoef

end Errata

end CliffordAnalysis
