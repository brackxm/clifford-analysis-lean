/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicCalculus
public import ClassicalAnalysis.RadialDistribution.FinitePartRadialPseudofunction

/-!
# Principal values and poles of `T_{λ,p}`, `U_{λ,p}`, `V_{λ,p}`

[BDS04, §§8–9]. For a vector-valued homogeneous monogenic `P_p` (`IsVectorMonogenicHomogeneous`):

* `sum_integral_sphere_coord_mul_smul_eq_zero` — **[BDS04, Remark 8.6]**,
  `∫_{S^{m−1}} ωP_p(ω) dS = ∫_{S^{m−1}} P_p(ω)ω dS = 0`, from the flux identity at `φ = 1`
  (`(p + m − 1)∫ωⱼPₖ = ∫∂ⱼPₖ`) and `∂P_p = P_p∂ = 0`; `sum_deriv_coordMean_zero_smul_eq_zero` —
  so `∂_rΣ¹_{2k+1}[φ](0) = ∂_rΣ³_{2k+1}[φ](0) = 0`;
* `dual_sum_weightedFinitePart_smul` — a linear functional of a Clifford-valued finite part is
  the finite part of the weight it reads;
* `tendsto_dual_sphericalMonogenicT_principalValue`, `…U…`, `…V…` — **[BDS04, Example 9.1]**,
  `T_{−m−p,p} = Pv P_p(ω)/r^m`, `U_{−m−p,p} = Pv ωP_p(ω)/r^m`, `V_{−m−p,p} = Pv P_p(ω)ω/r^m`: every
  linear functional `ℓ` of `⟨U_{−m−p,p}, φ⟩` is `lim_{ε→0⁺} ∫_{|x|>ε} ℓ(ωP_p(ω)) φ(x)/|x|^m dV(x)`,
  the Clifford-valued principal value read through the functionals of the finite-dimensional
  algebra (the coordinates of `U` alone have the logarithmic terms of the pseudofunction for odd
  `p`, which cancel in the sum);
* `sphericalMonogenicU_add_V_neg`, `tendsto_scalar_principalValue`,
  `exists_tendsto_scalar_principalValue_U_add_V` — **the decomposition of [BDS04, Example 9.1]**,
  `Pv ωP_p/r^m + Pv P_pω/r^m = −2(p + 1) Pv S_{p+1}(ω)/r^m` for `P_p = ∂S_{p+1}`;
* `meromorphic_mean`, `meromorphic_coordMean` — **`T_{λ,p}`, `U_{λ,p}`, `V_{λ,p}` in the complex
  `λ`**, in coordinates: the continuation `finitePartCont` of `⟨Fp r₊^μ, rᵉM_w[φ]⟩`,
  `μ = λ + m − 1 + p_e`, is holomorphic off `{−1, −2, …}`, is the finite part on the real strips,
  has at `μ = −n − 1` the residue `(rᵉM_w[φ])^{(n)}(0)/n!`, which vanishes for `T` at `μ = −2l − 2`
  and for `U`, `V` at `μ = −2l − 1`, and `x₊^μ/Γ(μ + 1)` applied to it is entire.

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

/-- A linear functional of a Clifford-valued finite part is the finite part of the weight it
reads: `ℓ(∑ₐ ⟨Fp, rᵉM_{wₐ}⟩ cₐ) = ⟨Fp, rᵉM_{ℓ(∑ₐ wₐcₐ)}⟩`. -/
theorem dual_sum_weightedFinitePart_smul {ι : Type*} [Fintype ι] {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (e : ℕ) (ν : ℝ)
    (w : ι → EuclideanPoint m → ℝ) (c : ι → EuclideanCliffordAlgebra m) (hw : ∀ a, Continuous (w a))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ℓ (∑ a, weightedFinitePart m e ν (w a) φ • c a) =
      weightedFinitePart m e ν (fun y => ℓ (∑ a, w a y • c a)) φ := by
  have h := functional_sum_mul (fun u => weightedFinitePart m e ν u φ)
    (fun _ _ hu hu' => weightedFinitePart_add hφ hcs e ν hu hu')
    (fun a _ hu => weightedFinitePart_smul hφ hcs e ν a hu) w (fun a => ℓ (c a)) hw
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [show (fun y => ∑ a, w a y * ℓ (c a)) = fun y => ∑ a, ℓ (c a) * w a y from
    funext fun y => Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The value at `0` of `M_w[φ]`: `φ(0)∫ w(ω) dσ`. -/
theorem sphereIntegralRadialWeight_zero (w φ : EuclideanPoint m → ℝ) :
    sphereIntegralRadialWeight m w φ 0 = (∫ u, w (euclideanSpaceEquiv m u) ∂sphereMeasure m) * φ 0 := by
  simp only [sphereIntegralRadialWeight, zero_smul]
  rw [integral_mul_const]

/-- The exponent at the principal value `λ = −m − p`: `−m − p + m − 1 + p_e + e = −1`. -/
theorem principalValue_weightedExponent (p : ℕ) :
    -(m : ℝ) - p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + ((p % 2 : ℕ) : ℝ) = -1 := by
  have := natCast_two_mul_div_two_add_mod_two (R := ℝ) p
  linarith

namespace IsCliffordMonogenicHomogeneous

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

/-- `(p + m − 1)∫ ωⱼPₖ(ω) dσ = ∫ ∂ⱼPₖ(ω) dσ`, the flux identity at `φ = 1`. -/
theorem integral_sphere_coordDeriv (hm : 0 < m) (j : Fin m) (k : ι) :
    ∫ u, coordDeriv j (P k) (euclideanSpaceEquiv m u) ∂sphereMeasure m =
      ((p : ℝ) + m - 1) * ∫ u, (euclideanSpaceEquiv m u) j * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m := by
  have h := sphereIntegralRadialWeight_coordDeriv hm (φ := fun _ => (1 : ℝ)) contDiff_const
    (hP.contDiff k) (hP.homogeneous_pos k) j one_pos
  have hc : ∀ w : EuclideanPoint m → ℝ, sphereIntegralRadialWeight m w (fun _ => 1) =
      fun _ => ∫ u, w (euclideanSpaceEquiv m u) ∂sphereMeasure m := fun w => by
    funext r; simp [sphereIntegralRadialWeight]
  have hd : coordDeriv j (fun _ : EuclideanPoint m => (1 : ℝ)) = fun _ => 0 := by
    funext y; simp [coordDeriv]
  have h0 : sphereIntegralRadialWeight m (P k) (fun _ => (0 : ℝ)) 1 = 0 := by
    simp [sphereIntegralRadialWeight]
  rw [hd, h0] at h
  simp only [hc, deriv_const, mul_zero, add_zero, zero_add] at h
  exact h

/-- **[BDS04, Remark 8.6]**: `∫_{S^{m−1}} ωP_p(ω) dS = 0` and `∫_{S^{m−1}} P_p(ω)ω dS = 0`,
`p + m ≥ 2`, assembled: `∑ⱼₖ ∫ωⱼPₖ eⱼeₖ = ∑ⱼₖ ∫ωⱼPₖ eₖeⱼ = 0`. -/
theorem sum_integral_sphere_coord_mul_smul_eq_zero (hpm : 1 < p + m) :
    ∑ j, ∑ k, (∫ u, (euclideanSpaceEquiv m u) j * P k (euclideanSpaceEquiv m u) ∂sphereMeasure m) •
        (𝐞 j * b k) = 0 ∧
      ∑ j, ∑ k, (∫ u, (euclideanSpaceEquiv m u) j * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m) • (b k * 𝐞 j) = 0 := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp
  have hc : ((p : ℝ) + m - 1) ≠ 0 := by
    have : (1 : ℝ) < p + m := by exact_mod_cast hpm
    linarith
  -- the sums of `∫ ∂ⱼPₖ` vanish by `∂P_p = P_p∂ = 0`
  have hz : ∀ (c : Fin m → ι → EuclideanCliffordAlgebra m),
      (∀ x, ∑ j, ∑ k, coordDeriv j (P k) x • c j k = 0) →
      ∑ j, ∑ k, (∫ u, coordDeriv j (P k) (euclideanSpaceEquiv m u) ∂sphereMeasure m) • c j k = 0 := by
    intro c hcx
    have := sum_mean_smul_congr (φ := fun _ => (1 : ℝ)) continuous_const 0 1
      (fun jk : Fin m × ι => coordDeriv jk.1 (P jk.2)) (fun jk => c jk.1 jk.2)
      (fun _ : Empty => 0) (fun _ => 0)
      (fun jk => (contDiff_coordDeriv (hP.contDiff jk.2) jk.1).continuous)
      (fun _ => continuous_const) (fun u => by
        simp only [Fintype.sum_prod_type, Finset.univ_eq_empty, Finset.sum_empty]
        exact hcx _)
    simpa [Fintype.sum_prod_type, sphereIntegralRadialWeight] using this
  have h1 := hz (fun j k => 𝐞 j * b k) hP.left_coord
  have h2 := hz (fun j k => b k * 𝐞 j) hP.right_coord
  simp only [hP.integral_sphere_coordDeriv hm, ← smul_smul, ← Finset.smul_sum] at h1 h2
  exact ⟨(smul_eq_zero.1 h1).resolve_left hc, (smul_eq_zero.1 h2).resolve_left hc⟩

/-- **[BDS04, Remark 8.6]**: `∂_rΣ¹_p[φ](0) = ∂_rΣ³_p[φ](0) = 0` for odd `p`, assembled. -/
theorem sum_deriv_coordMean_zero_smul_eq_zero (hp : Odd p) (φ : EuclideanPoint m → ℝ)
    (hφ : ContDiff ℝ ∞ φ) :
    ∑ j, ∑ k, deriv (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r)
        0 • (𝐞 j * b k) = 0 ∧
      ∑ j, ∑ k, deriv (fun r => r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 • (b k * 𝐞 j) = 0 := by
  have hpm : 1 < p + m ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inr h
    · left; have := hp.pos; omega
  have he : p % 2 = 1 := Nat.odd_iff.1 hp
  have hd : ∀ j k, deriv (fun r => r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 =
      (∫ u, (euclideanSpaceEquiv m u) j * P k (euclideanSpaceEquiv m u) ∂sphereMeasure m) *
        φ 0 := fun j k => by
    rw [he]
    have hM := (contDiff_sphereIntegralRadialWeight (hP.contDiff_coord_mul j k).continuous hφ
      ).differentiable (by simp) 0
    have := ((hasDerivAt_pow 1 (0 : ℝ)).mul hM.hasDerivAt).deriv
    rw [show deriv (fun r => r ^ 1 *
        sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 = _ from this,
      sphereIntegralRadialWeight_zero]
    simp [euclideanSpaceEquiv_apply_coord]
  simp only [hd, mul_comm _ (φ 0), ← smul_smul, ← Finset.smul_sum]
  rcases hpm with hpm | hm0
  · obtain ⟨h1, h2⟩ := hP.sum_integral_sphere_coord_mul_smul_eq_zero hpm
    exact ⟨by rw [h1, smul_zero], by rw [h2, smul_zero]⟩
  · subst hm0; simp

end IsCliffordMonogenicHomogeneous

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-! ## The principal values of [BDS04, Example 9.1] -/

/-- **`T_{−m−p,p} = Pv P_p(ω)/r^m`** [BDS04, Example 9.1], `p ≥ 1`, read through every linear
functional `ℓ`: `ℓ⟨T_{−m−p,p}, φ⟩ = lim_{ε→0⁺} ∫_{|x|>ε} ℓ(P_p(ω)) φ(x)/|x|^m dV(x)`. -/
theorem tendsto_dual_sphericalMonogenicT_principalValue (hp : 1 ≤ p) (hm : 0 < m)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (∑ k, P k ((euclideanNorm y)⁻¹ • y) • 𝐞 k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - p) φ))) := by
  have hw : Continuous (fun y => ℓ (∑ k, P k y • 𝐞 k)) := by
    simp only [map_sum, map_smul]
    exact continuous_finsetSum _ fun k _ => (hP.contDiff k).continuous.smul continuous_const
  rw [sphericalMonogenicT, cliffordSphericalT, dual_sum_weightedFinitePart_smul hφ hcs _ _ P 𝐞
      (fun k => (hP.contDiff k).continuous) ℓ,
    weightedFinitePart_eq_zero_add hw hφ hcs, principalValue_weightedExponent]
  refine tendsto_setIntegral_weight_div_rpow_neg hm hw hφ hcs ?_
  rw [sphereIntegralRadialWeight_zero]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [integral_finsetSum _ fun k _ => (integrable_sphereMeasure_of_continuous (by
    have := (hP.contDiff k).continuous; fun_prop)).mul_const _]
  simp only [integral_mul_const, hP.integral_sphere_eq_zero linearIndependent_euclideanCliffordGenerator hp, zero_mul, Finset.sum_const_zero]

/-- The value at `0` of `M_w[φ]` for `w = ℓ(xP_p)` or `ℓ(P_px)`: it vanishes by Remark 8.6. -/
theorem sphereIntegralRadialWeight_dual_zero (hpm : 1 < p + m) (φ : EuclideanPoint m → ℝ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    sphereIntegralRadialWeight m
        (fun y => ℓ (∑ i, ∑ k, (y i * P k y) • (𝐞 i * 𝐞 k))) φ 0 = 0 ∧
      sphereIntegralRadialWeight m
        (fun y => ℓ (∑ i, ∑ k, (y i * P k y) • (𝐞 k * 𝐞 i))) φ 0 = 0 := by
  obtain ⟨h1, h2⟩ := hP.sum_integral_sphere_coord_mul_smul_eq_zero hpm
  have hint : ∀ i k, Integrable (fun u : unitSphere m =>
      (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u)) (sphereMeasure m) :=
    fun i k => integrable_sphereMeasure_of_continuous (by
      have := (hP.contDiff k).continuous; fun_prop)
  constructor
  · rw [sphereIntegralRadialWeight_zero]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hint i k).mul_const _]
    simp only [integral_finsetSum _ fun k _ => (hint _ k).mul_const _, integral_mul_const]
    have := congrArg ℓ h1
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    rw [this, zero_mul]
  · rw [sphereIntegralRadialWeight_zero]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hint i k).mul_const _]
    simp only [integral_finsetSum _ fun k _ => (hint _ k).mul_const _, integral_mul_const]
    have := congrArg ℓ h2
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    rw [this, zero_mul]

/-- **`U_{−m−p,p} = Pv ωP_p(ω)/r^m`** [BDS04, Example 9.1; Remark 10.4 for `U_{−m−2k,2k}`], read
through every linear functional: `ℓ⟨U_{−m−p,p}, φ⟩ = lim ∫_{|x|>ε} ℓ(ωP_p(ω)) φ/|x|^m`. -/
theorem tendsto_dual_sphericalMonogenicU_principalValue (hm : 0 < m) (hpm : 1 < p + m)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (ιₘ ((euclideanNorm y)⁻¹ • y) * ∑ k, P k ((euclideanNorm y)⁻¹ • y) • 𝐞 k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicU m p P (-(m : ℝ) - p) φ))) := by
  have hpt : ∀ y : EuclideanPoint m, ιₘ y * ∑ k, P k y • 𝐞 k =
      ∑ ik : Fin m × Fin m, (y ik.1 * P ik.2 y) • (𝐞 ik.1 * 𝐞 ik.2) := fun y => by
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
      fun i => rfl
    rw [ι_eq_sum_smul_generator]
    simp only [hgen, Fintype.sum_prod_type, Finset.sum_mul_sum, smul_mul_smul_comm]
  have hw : Continuous (fun y => ℓ (∑ ik : Fin m × Fin m, (y ik.1 * P ik.2 y) •
      (𝐞 ik.1 * 𝐞 ik.2))) := by
    simp only [map_sum, map_smul]
    exact continuous_finsetSum _ fun ik _ =>
      ((continuous_apply _).mul (hP.contDiff _).continuous).smul continuous_const
  have hdual := dual_sum_weightedFinitePart_smul hφ hcs (p % 2)
    (-(m : ℝ) - p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun (ik : Fin m × Fin m) x => x ik.1 * P ik.2 x)
    (fun (ik : Fin m × Fin m) => 𝐞 ik.1 * 𝐞 ik.2) (fun ik => (hP.contDiff_coord_mul _ _).continuous) ℓ
  simp only [hpt]
  rw [sphericalMonogenicU, cliffordSphericalU, ← Fintype.sum_prod_type' (f := fun i k =>
      weightedFinitePart m (p % 2) (-(m : ℝ) - p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
        (fun x => x i * P k x) φ • (𝐞 i * 𝐞 k)),
    hdual, weightedFinitePart_eq_zero_add hw hφ hcs, principalValue_weightedExponent]
  refine tendsto_setIntegral_weight_div_rpow_neg hm hw hφ hcs ?_
  have := (hP.sphereIntegralRadialWeight_dual_zero hpm φ ℓ).1
  simpa only [Fintype.sum_prod_type] using this

/-- **`V_{−m−p,p} = Pv P_p(ω)ω/r^m`** [BDS04, Example 9.1], read through every linear functional. -/
theorem tendsto_dual_sphericalMonogenicV_principalValue (hm : 0 < m) (hpm : 1 < p + m)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ ((∑ k, P k ((euclideanNorm y)⁻¹ • y) • 𝐞 k) * ιₘ ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicV m p P (-(m : ℝ) - p) φ))) := by
  have hpt : ∀ y : EuclideanPoint m, (∑ k, P k y • 𝐞 k) * ιₘ y =
      ∑ ik : Fin m × Fin m, (y ik.1 * P ik.2 y) • (𝐞 ik.2 * 𝐞 ik.1) := fun y => by
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
      fun i => rfl
    rw [ι_eq_sum_smul_generator]
    simp only [hgen, Fintype.sum_prod_type, Finset.sum_mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm (P k y)]
  have hw : Continuous (fun y => ℓ (∑ ik : Fin m × Fin m, (y ik.1 * P ik.2 y) •
      (𝐞 ik.2 * 𝐞 ik.1))) := by
    simp only [map_sum, map_smul]
    exact continuous_finsetSum _ fun ik _ =>
      ((continuous_apply _).mul (hP.contDiff _).continuous).smul continuous_const
  have hdual := dual_sum_weightedFinitePart_smul hφ hcs (p % 2)
    (-(m : ℝ) - p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun (ik : Fin m × Fin m) x => x ik.1 * P ik.2 x)
    (fun (ik : Fin m × Fin m) => 𝐞 ik.2 * 𝐞 ik.1) (fun ik => (hP.contDiff_coord_mul _ _).continuous) ℓ
  simp only [hpt]
  rw [sphericalMonogenicV, cliffordSphericalV, ← Fintype.sum_prod_type' (f := fun i k =>
      weightedFinitePart m (p % 2) (-(m : ℝ) - p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
        (fun x => x i * P k x) φ • (𝐞 k * 𝐞 i)),
    hdual, weightedFinitePart_eq_zero_add hw hφ hcs, principalValue_weightedExponent]
  refine tendsto_setIntegral_weight_div_rpow_neg hm hw hφ hcs ?_
  have := (hP.sphereIntegralRadialWeight_dual_zero hpm φ ℓ).2
  simpa only [Fintype.sum_prod_type] using this

/-- **The decomposition of [BDS04, Example 9.1]**: for `P_p = ∂S_{p+1}`,
`⟨U_{−m−p,p}, φ⟩ + ⟨V_{−m−p,p}, φ⟩ = −2(p + 1)⟨Fp r₊^ν, rᵉM_{S_{p+1}}[φ]⟩`, the scalar
distribution `Pv S_{p+1}(ω)/r^m` of `tendsto_scalar_principalValue`. -/
theorem sphericalMonogenicU_add_V_neg {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) :
    sphericalMonogenicU m p P s φ + sphericalMonogenicV m p P s φ =
      (-2 * ((p : ℝ) + 1) * weightedFinitePart m (p % 2)
        (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) S φ) • (1 : EuclideanCliffordAlgebra m) := by
  have h := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun ik : Fin m × Fin m => fun x => x ik.1 * P ik.2 x)
    (fun ik => 𝐞 ik.1 * 𝐞 ik.2 + 𝐞 ik.2 * 𝐞 ik.1) (fun _ : Unit => fun x => -2 * ((p : ℝ) + 1) * S x)
    (fun _ => 1) (fun ik => (hP.contDiff_coord_mul _ _).continuous)
    (fun _ => continuous_const.mul hSs.continuous) (fun u => by
      set y := euclideanSpaceEquiv m u
      have h := IsVectorMonogenicHomogeneous.position_mul_add_mul_position (P := P) hS hSs hSh y
      have hx : ιₘ y = ∑ i, y i • 𝐞 i := ι_eq_sum_smul_generator _
      rw [hx, Finset.sum_mul_sum, Finset.sum_mul_sum] at h
      simp only [smul_mul_smul_comm] at h
      have e2 : ∑ k, ∑ i, (P k y * y i) • (𝐞 k * 𝐞 i) = ∑ i, ∑ k, (y i * P k y) • (𝐞 k * 𝐞 i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
      rw [e2] at h
      simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type, smul_add,
        Finset.sum_add_distrib]
      exact h)
  simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type, smul_add,
    Finset.sum_add_distrib] at h
  rw [sphericalMonogenicU, cliffordSphericalU, sphericalMonogenicV, cliffordSphericalV, h,
    show (fun x => -2 * ((p : ℝ) + 1) * S x) = (-2 * ((p : ℝ) + 1)) • S from rfl,
    weightedFinitePart_smul hφ hcs _ _ _ hSs.continuous]

/-- **`Pv S_{p+1}(ω)/r^m`** [BDS04, Example 9.1]: `⟨Fp r₊^ν, rᵉM_{S_{p+1}}[φ]⟩` at `λ = −m − p` is
`lim_{ε→0⁺} ∫_{|x|>ε} S_{p+1}(ω) φ(x)/|x|^m dV(x)`, `∫_{S^{m−1}} S_{p+1} = 0` by Remark 8.6. -/
theorem tendsto_scalar_principalValue (hm : 0 < m) (hpm : 1 < p + m) {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (S ((euclideanNorm y)⁻¹ • y) * φ y))
      (𝓝[>] 0) (𝓝 (weightedFinitePart m (p % 2)
        (-(m : ℝ) - p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) S φ)) := by
  rw [weightedFinitePart_eq_zero_add hSs.continuous hφ hcs, principalValue_weightedExponent]
  refine tendsto_setIntegral_weight_div_rpow_neg hm hSs.continuous hφ hcs ?_
  rw [sphereIntegralRadialWeight_zero]
  -- `∫ S = 0`: the scalar part of `∫(ωP + Pω) = −2(p + 1)∫S`
  obtain ⟨h1, h2⟩ := hP.sum_integral_sphere_coord_mul_smul_eq_zero hpm
  have hint : ∀ i k, Integrable (fun u : unitSphere m =>
      (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u)) (sphereMeasure m) :=
    fun i k => integrable_sphereMeasure_of_continuous (by
      have := (hP.contDiff k).continuous; fun_prop)
  have hscal : ∀ u : unitSphere m, ∑ i, (euclideanSpaceEquiv m u) i * P i (euclideanSpaceEquiv m u)
      = ((p : ℝ) + 1) * S (euclideanSpaceEquiv m u) := fun u => by
    have := congrArg (cliffordScalarCoord m)
      (IsVectorMonogenicHomogeneous.position_mul_add_mul_position (P := P) hS hSs hSh (euclideanSpaceEquiv m u))
    rw [ι_eq_sum_smul_generator, Finset.sum_mul_sum, Finset.sum_mul_sum] at this
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
      fun i => rfl
    simp only [hgen, map_add, map_sum, map_smul, smul_mul_smul_comm,
      cliffordScalarCoord_euclideanCliffordGenerator_mul, smul_eq_mul, cliffordScalarCoord_one,
      mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at this
    simp only [Finset.sum_neg_distrib] at this
    linarith [this, Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
      mul_comm (P i (euclideanSpaceEquiv m u)) ((euclideanSpaceEquiv m u) i)]
  have hS0 : ∫ u, S (euclideanSpaceEquiv m u) ∂sphereMeasure m = 0 := by
    have hsum := congrArg (cliffordScalarCoord m) h1
    simp only [map_sum, map_smul, cliffordScalarCoord_euclideanCliffordGenerator_mul,
      smul_eq_mul, mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, map_zero, Finset.sum_neg_distrib, neg_eq_zero] at hsum
    rw [← integral_finsetSum _ fun i _ => hint i i] at hsum
    simp only [hscal, integral_const_mul] at hsum
    have : ((p : ℝ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.1 hsum).resolve_left this
  rw [hS0, zero_mul]

/-- **`U_{−m−p,p} + V_{−m−p,p} = −2(p + 1) Pv S_{p+1}(ω)/r^m`** [BDS04, Example 9.1], for
`P_p = ∂S_{p+1}`: the principal value `c` exists and the sum is `−2(p + 1)c`. -/
theorem exists_tendsto_scalar_principalValue_U_add_V (hm : 0 < m) (hpm : 1 < p + m)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∃ c : ℝ, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 c) ∧
      sphericalMonogenicU m p P (-(m : ℝ) - p) φ + sphericalMonogenicV m p P (-(m : ℝ) - p) φ =
        (-2 * ((p : ℝ) + 1) * c) • (1 : EuclideanCliffordAlgebra m) :=
  ⟨_, hP.tendsto_scalar_principalValue hm hpm hS hSs hSh hφ hcs,
    hP.sphericalMonogenicU_add_V_neg hS hSs hSh hφ hcs _⟩

/-! ## The complex `λ` -/

/-- **`T_{λ,p}` in the complex `λ`**, in coordinates: with `G = rᵉM_{Pₖ}[φ]` and
`μ = λ + m − 1 + p_e`, `finitePartCont G μ` is holomorphic off `{−1, −2, …}`, is the finite part
on the real strips, its residue at `μ = −2l − 1` is `G^{(2l)}(0)/(2l)! =
a_mΔ^K(Pₖφ)(0)/((2K)! C(K))`, `K = l + ⌊p/2⌋`, and at `μ = −2l − 2` it is removable; the
`Γ`-normalized continuation is entire. -/
theorem meromorphic_mean (hm : 0 < m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (k : Fin m) :
    let G := fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r
    (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) →
      DifferentiableAt ℂ (finitePartCont fun x => (G x : ℂ)) μ) ∧
    (∀ (N : ℕ) (μ : ℝ), -(N : ℝ) - 1 < μ → (N = 0 ∨ μ < -(N : ℝ)) →
      finitePartCont (fun x => (G x : ℂ)) μ = finitePart N μ G) ∧
    (∀ l : ℕ, Tendsto (fun μ : ℂ => (μ + (2 * l : ℕ) + 1) * finitePartCont (fun x => (G x : ℂ)) μ)
      (𝓝[≠] (-((2 * l : ℕ) : ℂ) - 1))
      (𝓝 (((sphereMeasure m).real univ * (hessianTrace^[l + p / 2] (fun x => P k x * φ x)) 0 /
        (2 ^ (2 * (l + p / 2)) * (l + p / 2).factorial / (2 * (l + p / 2)).factorial *
          (Real.Gamma (m / 2 + (l + p / 2 : ℕ)) / Real.Gamma (m / 2))) /
        ((2 * (l + p / 2)).factorial : ℝ) : ℝ) : ℂ))) ∧
    (∀ l : ℕ, Tendsto (fun μ : ℂ =>
        (μ + (2 * l + 1 : ℕ) + 1) * finitePartCont (fun x => (G x : ℂ)) μ)
      (𝓝[≠] (-((2 * l + 1 : ℕ) : ℂ) - 1)) (𝓝 0)) ∧
    Differentiable ℂ (finitePartGammaCont fun x => (G x : ℂ)) := by
  intro G
  have hG : ContDiff ℝ ∞ G :=
    contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff k).continuous hφ _
  have hGc : HasCompactSupport G := hasCompactSupport_pow_mul_sphereIntegralRadialWeight _ hcs _
  obtain ⟨-, hd, -, hstrip, hres⟩ := finitePartCont_ofReal hG hGc
  have hval : ∀ n : ℕ, ((-1 : ℂ) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n G 0 : ℝ) : ℂ)))
      = ((iteratedDeriv n G 0 / (n.factorial : ℝ) : ℝ) : ℂ) := fun n => by
    have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [div_mul_eq_mul_div, ← mul_assoc, hsq, one_mul]
    push_cast
    ring
  refine ⟨hd, hstrip, fun l => ?_, fun l => ?_, (finitePartGammaCont_ofReal hG hGc).1⟩
  · have := hres (2 * l)
    rw [hval, hP.iteratedDeriv_mean_even hm hφ k l] at this
    exact this
  · have := hres (2 * l + 1)
    rw [hval, iteratedDeriv_zero_eq_zero_of_parity hG (hP.mean_neg k)
      (by simp), zero_div] at this
    simpa using this

/-- **`U_{λ,p}`, `V_{λ,p}` in the complex `λ`**, in coordinates: with `G = rᵉM_{xⱼPₖ}[φ]`, the
continuation is holomorphic off `{−1, −2, …}`, the finite part on the real strips, its residue at
`μ = −2l − 2` is `a_m∂ⱼΔ^K(Pₖφ)(0)/((2K + 1)! C(K + 1))`, `K = l + ⌊p/2⌋`, and at `μ = −2l − 1`
it is removable; the `Γ`-normalized continuation is entire. -/
theorem meromorphic_coordMean (hm : 0 < m) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j k : Fin m) :
    let G := fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r
    (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) →
      DifferentiableAt ℂ (finitePartCont fun x => (G x : ℂ)) μ) ∧
    (∀ (N : ℕ) (μ : ℝ), -(N : ℝ) - 1 < μ → (N = 0 ∨ μ < -(N : ℝ)) →
      finitePartCont (fun x => (G x : ℂ)) μ = finitePart N μ G) ∧
    (∀ l : ℕ, Tendsto (fun μ : ℂ =>
        (μ + (2 * l + 1 : ℕ) + 1) * finitePartCont (fun x => (G x : ℂ)) μ)
      (𝓝[≠] (-((2 * l + 1 : ℕ) : ℂ) - 1))
      (𝓝 (((sphereMeasure m).real univ *
          coordDeriv j (hessianTrace^[l + p / 2] (fun x => P k x * φ x)) 0 /
        (2 ^ (2 * (l + p / 2 + 1)) * (l + p / 2 + 1).factorial / (2 * (l + p / 2 + 1)).factorial *
          (Real.Gamma (m / 2 + (l + p / 2 + 1 : ℕ)) / Real.Gamma (m / 2))) /
        ((2 * (l + p / 2) + 1).factorial : ℝ) : ℝ) : ℂ))) ∧
    (∀ l : ℕ, Tendsto (fun μ : ℂ => (μ + (2 * l : ℕ) + 1) * finitePartCont (fun x => (G x : ℂ)) μ)
      (𝓝[≠] (-((2 * l : ℕ) : ℂ) - 1)) (𝓝 0)) ∧
    Differentiable ℂ (finitePartGammaCont fun x => (G x : ℂ)) := by
  intro G
  have hG : ContDiff ℝ ∞ G :=
    contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff_coord_mul j k).continuous hφ _
  have hGc : HasCompactSupport G := hasCompactSupport_pow_mul_sphereIntegralRadialWeight _ hcs _
  obtain ⟨-, hd, -, hstrip, hres⟩ := finitePartCont_ofReal hG hGc
  have hval : ∀ n : ℕ, ((-1 : ℂ) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n G 0 : ℝ) : ℂ)))
      = ((iteratedDeriv n G 0 / (n.factorial : ℝ) : ℝ) : ℂ) := fun n => by
    have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [div_mul_eq_mul_div, ← mul_assoc, hsq, one_mul]
    push_cast
    ring
  refine ⟨hd, hstrip, fun l => ?_, fun l => ?_, (finitePartGammaCont_ofReal hG hGc).1⟩
  · have := hres (2 * l + 1)
    rw [hval, hP.iteratedDeriv_coordMean_odd hm hφ j k l] at this
    exact this
  · have := hres (2 * l)
    rw [hval, iteratedDeriv_zero_eq_zero_of_parity hG (hP.coordMean_neg j k)
      (by simp), zero_div] at this
    simpa using this

end IsVectorMonogenicHomogeneous

end CliffordAnalysis
