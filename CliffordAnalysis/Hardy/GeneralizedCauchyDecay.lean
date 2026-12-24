/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.GeneralizedCauchyBoundary
public import ClassicalAnalysis.Fourier.MultiplierReflection

/-!
# The generalized Cauchy kernel at infinity and the homogeneity of `𝓚_p`

[BDKD10, §3.2] (from [BDKD05b]), in the CK model of `ℝ^{m+1} = ℝ × ℝᵐ`, read through every
functional `ℓ`, `P_p = ∑ₖPₖbₖ` homogeneous monogenic of degree `p`, `m ≥ 1`:

* `IsCliffordMonogenicHomogeneous.ckGeneralizedCauchyKernel_smul` — `E_p(tx) = t^{−m−p}E_p(x)`,
  `t > 0`;
* `IsCliffordMonogenicHomogeneous.tendsto_ckGeneralizedCauchyKernel_cocompact` — **Proposition 3
  (i), the limit**: `lim_{|x|→∞} E_p(x) = 0`, every `p` (the library had `m = 2`,
  `tendsto_spaceGeneralizedCauchyKernel_cocompact`): `ℓ(E_p)` is homogeneous of degree `−m − p` and
  continuous off the origin;
* `IsCliffordMonogenicHomogeneous.hilbertPFamily_schwartzDilation` — **`𝓚_p` is homogeneous of
  degree `−m − p`**: `⟨𝓚_p, φ(a ·)⟩ = a^p⟨𝓚_p, φ⟩`, `a > 0`, since `𝓕[𝓚_p] = c U*_{0,p}` is the
  function `c'|ξ|^{−1}ℓ(ξP_p(ξ))`, homogeneous of degree `p`
  (`apply_schwartzDilation_of_isFunctionDist_fourier`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology ClassicalAnalysis
open scoped FourierTransform SchwartzMap

namespace CliffordAnalysis

variable {m : ℕ}

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

/-- **`E_p(tx) = t^{−m−p}E_p(x)`**, `t > 0`. -/
private theorem ckGeneralizedCauchyKernel_smul {t : ℝ} (ht : 0 < t) (z : ℝ × EuclideanSpace ℝ (Fin m)) :
    ckGeneralizedCauchyKernel m p P b (t • z) = (t ^ (m + p))⁻¹ • ckGeneralizedCauchyKernel m p P b z := by
  have hX : (t • z).1 ^ 2 + ‖(t • z).2‖ ^ 2 = t ^ 2 * (z.1 ^ 2 + ‖z.2‖ ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le]
    ring
  have hpow : (t ^ 2 : ℝ) ^ (-(((m : ℝ) + 1) / 2 + p)) * t * t ^ p = (t ^ (m + p))⁻¹ := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t p,
      ← Real.rpow_one t, Real.rpow_one, mul_assoc, ← Real.rpow_one_add' ht.le (by positivity),
      ← Real.rpow_add ht, ← Real.rpow_natCast t (m + p), ← Real.rpow_neg ht.le]
    congr 1
    push_cast
    ring
  have hv : ((t * z.1) • (1 : EuclideanCliffordAlgebra m) - t • vecAt m z.2) * (t ^ p • polyAt m P b z.2) =
      (t * t ^ p) • ((z.1 • 1 - vecAt m z.2) * polyAt m P b z.2) := by
    simp only [sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    congr 2
    all_goals ring
  unfold ckGeneralizedCauchyKernel
  rw [hX, Real.mul_rpow (by positivity) (by positivity), Prod.smul_snd, Prod.smul_fst, vecAt_smul,
    hP.polyAt_smul, smul_eq_mul, hv, smul_smul, smul_smul, ← hpow]
  congr 1
  ring

/-- **[BDKD10, Proposition 3 (i)]**, the limit: `lim_{|x|→∞} E_p(x) = 0`, read through `ℓ`, every
`p`, `m ≥ 1`. -/
theorem tendsto_ckGeneralizedCauchyKernel_cocompact (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin m) => ℓ (ckGeneralizedCauchyKernel m p P b z))
      (cocompact _) (𝓝 0) := by
  set g : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun z => ℓ (ckGeneralizedCauchyKernel m p P b z)
  have hg : ∀ t : ℝ, 0 < t → ∀ z, g (t • z) = (t ^ (m + p))⁻¹ * g z := fun t ht z => by
    simp only [g, hP.ckGeneralizedCauchyKernel_smul ht, map_smul, smul_eq_mul]
  have hN : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin m) =>
      ℓ ((z.1 • (1 : EuclideanCliffordAlgebra m) - vecAt m z.2) * polyAt m P b z.2) := by
    have hpv := continuous_dual_vecAt (m := m)
    simp only [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul]
    refine (continuous_fst.mul ((hP.continuous_dual_polyAt ℓ).comp continuous_snd)).sub ?_
    simp only [polyAt, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    exact continuous_finsetSum _ fun k _ =>
      (((hP.contDiff k).continuous.comp ((euclideanSpaceEquiv m).continuous.comp continuous_snd)).mul
        ((hpv (ℓ ∘ₗ LinearMap.mulRight ℝ (b k))).comp continuous_snd))
  have hcont : ContinuousOn g {z | z ≠ 0} := by
    intro z (hz : z ≠ 0)
    have hpos : z.1 ^ 2 + ‖z.2‖ ^ 2 ≠ 0 := by
      intro h0
      have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg ‖z.2‖]
      have h2 : ‖z.2‖ = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg ‖z.2‖]
      exact hz (Prod.ext h1 (norm_eq_zero.1 h2))
    have hb : ContinuousAt (fun z : ℝ × EuclideanSpace ℝ (Fin m) =>
        (cauchyConst (m + 1) p)⁻¹ * (z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p))) z :=
      continuousAt_const.mul ((by fun_prop : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin m) =>
        z.1 ^ 2 + ‖z.2‖ ^ 2).continuousAt.rpow_const (Or.inl hpos))
    exact ((hb.mul hN.continuousAt).congr (Eventually.of_forall fun z => by
      simp only [g, ckGeneralizedCauchyKernel, map_smul, smul_eq_mul, Pi.mul_apply])).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℝ × EuclideanSpace ℝ (Fin m)) 1).exists_bound_of_continuousOn
    (hcont.mono fun z hz h0 => by simp [h0] at hz)
  have hbound : ∀ z : ℝ × EuclideanSpace ℝ (Fin m), z ≠ 0 → ‖g z‖ ≤ M * (‖z‖ ^ (m + p))⁻¹ := by
    intro z hz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hu : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ℝ × EuclideanSpace ℝ (Fin m)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have e : g z = (‖z‖⁻¹ ^ (m + p))⁻¹⁻¹ * ((‖z‖⁻¹ ^ (m + p))⁻¹ * g z) := by
      rw [inv_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hn.ne')), one_mul]
    rw [e, ← hg _ (inv_pos.2 hn), norm_mul, inv_inv, norm_pow, norm_inv, norm_norm, inv_pow, mul_comm]
    gcongr
    exact hM _ hu
  have hlim : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin m) => M * (‖z‖ ^ (m + p))⁻¹)
      (cocompact _) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : m + p ≠ 0)).comp
      tendsto_norm_cocompact_atTop)).const_mul M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(tendsto_norm_cocompact_atTop.eventually_gt_atTop 0)] with z hz
  exact hbound z (norm_pos_iff.1 hz)

/-- **`𝓚_p` is homogeneous of degree `−m − p`** [BDKD10, §3.2, p. 20]: `⟨𝓚_p, φ(a ·)⟩ =
a^p⟨𝓚_p, φ⟩` for `a > 0`, read through `ℓ`, `m ≥ 1`. -/
theorem hilbertPFamily_schwartzDilation (hb : LinearIndependent ℝ b) (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {a : ℝ} (ha : 0 < a)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    hilbertPFamily m p P b ℓ (schwartzDilation _ ℂ a ha.ne' φ) =
      (a : ℂ) ^ p * hilbertPFamily m p P b ℓ φ := by
  have hW := hP.isSolidHarmonic_weightU hb ℓ
  have hlt : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) - (p + 1 : ℕ) < ((0 : ℂ) - 1).re := by
    simp only [finrank_euclideanSpace_fin, Complex.sub_re, Complex.zero_re, Complex.one_re]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    linarith
  have hF := ((hW.isFunctionDist_solidHarmonicTStar hlt).smul
    (-(2 / (cauchyConst (m + 1) p : ℂ)) * (-Complex.I) ^ (p + 1)))
  rw [← hP.fourier_hilbertPFamily hb hm] at hF
  refine apply_schwartzDilation_of_isFunctionDist_fourier hF (fun t ht ξ => ?_) ha φ
  rw [hW.homogeneous t ξ]
  simp only [Function.comp_apply, norm_smul, Real.norm_of_nonneg ht.le]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht.le (norm_nonneg _), zero_sub,
    Complex.cpow_neg_one, Complex.cpow_neg_one]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp
  ring

end IsCliffordMonogenicHomogeneous

end CliffordAnalysis
