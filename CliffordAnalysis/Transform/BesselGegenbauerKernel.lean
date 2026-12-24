/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordFourierClassKernel
public import CliffordAnalysis.Transform.CylindricalFourierSpectrum
public import ClassicalAnalysis.SpecialFunctions.BesselGegenbauerSeriesBounds

/-!
# Gegenbauer–Bessel series kernels and the Bochner-type formulas

[DBDS11, §3, pp. 7–9].  For `m ≥ 3`, `λ = (m − 2)/2` and coefficients `α_k, β_k ∈ ℂ` of polynomial
growth (`CoeffPolyBounded`), the kernel (3.1)–(3.2)

`K_−(x, y) = A(w, z) + (x ∧ y) B(w, z)`,
`A(w, z) = ∑_k α_k z^{−λ} J_{k+λ}(z) C_k^λ(w)`, `B(w, z) = ∑_{k≥1} β_k z^{−λ−1} J_{k+λ}(z)
C_{k−1}^{λ+1}(w)`,

`z = |x||y|`, `w = ⟨x, y⟩/(|x||y|)` (`bgKernel`, the `B`-series being the Gegenbauer–Bessel series
of order `λ + 1` with the coefficients `k ↦ β_{k+1}`), and the transform
`F_−[f](y) = Γ(m/2)/(2π^{m/2}) ∫ K_−(x, y) f(x) dV(x)` (`bgTransform`, the constant being
`1/σ(S^{m−1})`, `bgSphereConst_eq`).

## Main results

* `integral_unitSphere_smul_complex` — the Funk–Hecke formula on the sphere for a complex profile.
* `integral_eq_integral_Ioi_of_sphere` — polar integration with the sphere integral computed first.
* `bgTransform_radial_mul_monogenic` — **Proposition 3.1**, the first display:
  `F_−[f₀(|x|) M_k(x)](y) = (λ/(λ+k) α_k − k/(2(k+λ)) β_k) M_k(η) ∫₀^∞ r^{m+k−1} f₀(r) z^{−λ}
  J_{k+λ}(z) dr`, `z = r|y|`, `η = y/|y|`.
* `bgTransform_radial_mul_vector_monogenic` — **Proposition 3.1**, the second display, for
  `f₀(|x|) x M_k(x)`.

The integrability of the integrand is a hypothesis: the paper's `F_−[f M_k]` presupposes the
integral.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Polynomial
open scoped RealInnerProductSpace Nat

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

variable (m) in
/-- **The kernel (3.1)** `K_−(x, y) = A(w, z) + (x ∧ y) B(w, z)`, `z = |x||y|`,
`w = ⟨x, y⟩/(|x||y|)`, `λ = (m − 2)/2`, with the series (3.2). -/
def bgKernel (α β : ℕ → ℂ) (p : E × E) : CliffordCoordVec m :=
  besselGegenbauerSeries (((m : ℝ) - 2) / 2) α (⟪p.1, p.2⟫ / (‖p.1‖ * ‖p.2‖)) (‖p.1‖ * ‖p.2‖) •
      cliffordC m 1 +
    besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) (⟪p.1, p.2⟫ / (‖p.1‖ * ‖p.2‖))
      (‖p.1‖ * ‖p.2‖) • cliffordC m (euclideanWedge p.1 p.2)

variable (m) in
/-- The normalization `1/σ(S^{m−1}) = Γ(m/2)/(2π^{m/2})` (`bgSphereConst_eq`). -/
def bgSphereConst : ℝ := ((sphereMeasure m).real univ)⁻¹

variable (m) in
/-- **The transform** `F[f](y) = Γ(m/2)/(2π^{m/2}) ∫ K(x, y) f(x) dV(x)` of [DBDS11, p. 8]. -/
def bgTransform (K : E × E → CliffordCoordVec m) (f : E → CliffordCoordVec m) (y : E) :
    CliffordCoordVec m :=
  bgSphereConst m • ∫ x, cliffordCoordMul (K (x, y)) (f x)

/-- `1/σ(S^{m−1}) = Γ(m/2)/(2π^{m/2})`. -/
theorem bgSphereConst_eq : bgSphereConst m = Gamma ((m : ℝ) / 2) / (2 * π ^ ((m : ℝ) / 2)) := by
  rw [bgSphereConst, sphereMeasure_real_univ_eq_two_mul, inv_div, Real.sqrt_eq_rpow,
    ← rpow_natCast, ← rpow_mul pi_pos.le]
  ring_nf

/-! ## The Funk–Hecke formula for complex profiles -/

/-- The weighted Funk–Hecke integral `σ(S^{m−2})/C_j^λ(1) ∫_{−1}^{1} Φ(t) (1 − t²)^{(m−3)/2}
C_j^λ(t)
dt` of a complex profile, `λ = (m − 2)/2`. -/
def funkHeckeC (m j : ℕ) (Φ : ℝ → ℂ) : ℂ :=
  (((sphereMeasure (m - 1)).real univ / (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval 1 : ℝ) :
    ℂ) * ∫ t in (-1 : ℝ)..1, Φ t * (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t : ℝ) : ℂ)

private theorem uIcc_neg_one_one : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)

/-- A complex interval integral against a real weight, in real and imaginary parts. -/
private theorem intervalIntegral_mul_ofReal {Φ : ℝ → ℂ} (hΦ : ContinuousOn Φ (Icc (-1) 1))
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume (-1) 1) :
    ∫ t in (-1 : ℝ)..1, Φ t * (h t : ℂ) =
      ((∫ t in (-1 : ℝ)..1, (Φ t).re * h t : ℝ) : ℂ) +
        Complex.I * ((∫ t in (-1 : ℝ)..1, (Φ t).im * h t : ℝ) : ℂ) := by
  have hre : IntervalIntegrable (fun t => (Φ t).re * h t) volume (-1) 1 :=
    hh.continuousOn_mul (by rw [uIcc_neg_one_one]; exact Complex.continuous_re.comp_continuousOn hΦ)
  have him : IntervalIntegrable (fun t => (Φ t).im * h t) volume (-1) 1 :=
    hh.continuousOn_mul (by rw [uIcc_neg_one_one]; exact Complex.continuous_im.comp_continuousOn hΦ)
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    apply Complex.ext <;> simp
  · exact ⟨hre.1.ofReal, hre.2.ofReal⟩
  · exact IntervalIntegrable.const_mul ⟨him.1.ofReal, him.2.ofReal⟩ _

private theorem continuous_realizeC' (P : CliffordPolynomial m) :
    Continuous fun x : E => cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) :=
  (hasTemperateGrowth_realizeC P).1.continuous

/-- **The Funk–Hecke formula on the sphere for a complex profile**: for `Φ` continuous on
`[−1, 1]` and `Q` a Clifford polynomial, homogeneous of degree `j` and harmonic, `m ≥ 3`,
`∫_{S^{m−1}} Φ(⟨ω, η⟩) Q(ω) dσ(ω) = λ_j(Φ) Q(η)`, `λ_j` in its integral form `funkHeckeC`. -/
theorem integral_unitSphere_smul_complex (hm : 3 ≤ m) {Φ : ℝ → ℂ}
    (hΦ : ContinuousOn Φ (Icc (-1) 1)) {j : ℕ} {Q : CliffordPolynomial m}
    (hQh : Q ∈ homogeneousCliffordSubmodule m j) (hQΔ : PolynomialHarmonic Q) (η : unitSphere m) :
    ∫ ω, Φ ⟪(ω : E), η⟫ • cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (ω : E)))
        ∂sphereMeasure m =
      funkHeckeC m j Φ • cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (η : E))) := by
  have hv : Continuous fun ω : unitSphere m =>
      cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (ω : E))) :=
    (continuous_realizeC' Q).comp continuous_subtype_val
  have hin : Continuous fun ω : unitSphere m => ⟪(ω : E), η⟫ :=
    continuous_subtype_val.inner continuous_const
  have hmem : ∀ ω : unitSphere m, ⟪(ω : E), η⟫ ∈ Icc (-1 : ℝ) 1 := fun ω =>
    inner_unitSphere_mem_Icc ω η
  have hre : ContinuousOn (fun t => (Φ t).re) (Icc (-1) 1) :=
    Complex.continuous_re.comp_continuousOn hΦ
  have him : ContinuousOn (fun t => (Φ t).im) (Icc (-1) 1) :=
    Complex.continuous_im.comp_continuousOn hΦ
  have hcre : Continuous fun ω : unitSphere m => (Φ ⟪(ω : E), η⟫).re := hre.comp_continuous hin hmem
  have hcim : Continuous fun ω : unitSphere m => (Φ ⟪(ω : E), η⟫).im := him.comp_continuous hin hmem
  have e : ∀ ω : unitSphere m,
      Φ ⟪(ω : E), η⟫ • cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (ω : E))) =
        (Φ ⟪(ω : E), η⟫).re • cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (ω : E))) +
          Complex.I • ((Φ ⟪(ω : E), η⟫).im •
            cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (ω : E)))) := by
    intro ω
    conv_lhs => rw [← Complex.re_add_im (Φ ⟪(ω : E), η⟫)]
    rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul]
  simp_rw [e]
  have h1 := integral_comp_inner_smul_cliffordC_realize (G := fun t => (Φ t).re) hre hQh hQΔ η
  have h2 := integral_comp_inner_smul_cliffordC_realize (G := fun t => (Φ t).im) him hQh hQΔ η
  have i1 : Integrable (fun ω : unitSphere m => (Φ ⟪(ω : E), η⟫).re •
      cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (ω : E)))) (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous (hcre.smul hv)
  have i2 : Integrable (fun ω : unitSphere m => Complex.I • ((Φ ⟪(ω : E), η⟫).im •
      cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (ω : E))))) (sphereMeasure m) :=
    (integrable_sphereMeasure_of_continuous (hcim.smul hv)).smul Complex.I
  rw [integral_add i1 i2, integral_smul,
    h1, h2, funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn hm hre,
    funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn hm him, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_smul, ← add_smul, funkHeckeC,
    intervalIntegral_mul_ofReal hΦ (intervalIntegrable_weight_mul_eval (by omega) _)]
  congr 1
  set c := (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval 1
  have hd : ∀ g : ℝ → ℝ, ∫ t in (-1 : ℝ)..1, g t *
      ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t / c) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2)
          =
      (∫ t in (-1 : ℝ)..1, g t * ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
        (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t)) / c := fun g => by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [hd, hd]
  push_cast
  ring

/-- **Polar integration, the sphere integral first**: if `g` is integrable and
`∫_{S^{m−1}} g(rω) dσ(ω) = c(r)` for `r > 0`, then `∫ g = ∫₀^∞ r^{m−1} c(r) dr`. -/
theorem integral_eq_integral_Ioi_of_sphere (hm : 0 < m) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : E → V} (hg : Integrable g) {c : ℝ → V}
    (hc : ∀ r : ℝ, 0 < r → ∫ ω, g (r • (ω : E)) ∂sphereMeasure m = c r) :
    ∫ x, g x = ∫ r in Ioi (0 : ℝ), r ^ (m - 1) • c r := by
  have hg' := (integrable_euclideanSpace_iff_integrable_unitSphere_prod hm).1 hg
  rw [integral_euclideanSpace_eq_integral_unitSphere_prod hm, integral_prod_symm _ hg',
    ← integral_volumeIoiPow (m - 1) c]
  exact integral_congr_ae (Filter.Eventually.of_forall fun r => hc r.1 r.2)

/-! ## The kernel at `x = rω`, `y = ρη` -/

/-- `x P(x) = x · P(x)` in `ℂ_m`. -/
theorem cliffordC_realize_polynomialPosition (P : CliffordPolynomial m) (x : E) :
    cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)) =
      cliffordC m (euclideanVec x * cliffordPolynomialRealize m P (WithLp.ofLp x)) := by
  rw [cliffordPolynomialRealize_polynomialPosition]
  rfl

/-- `η (η P(η)) = −P(η)`, `|η| = 1`. -/
theorem cliffordMulC_realize_polynomialPosition_of_norm_eq_one (P : CliffordPolynomial m) {η : E}
    (hη : ‖η‖ = 1) :
    cliffordMulC (euclideanVec η)
        (cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp η))) =
      -cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  rw [cliffordC_realize_polynomialPosition, cliffordMulC_cliffordC, ← mul_assoc,
    euclideanVec_mul_self, hη, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    map_smul]
  norm_num

/-- **The kernel at polar points**: `K_−(rω, ρη) = A(t, rρ) + rρ B(t, rρ) (ω ∧ η)`,
`t = ⟨ω, η⟩`, `r, ρ > 0`, `|ω| = |η| = 1`. -/
theorem bgKernel_smul_smul (α β : ℕ → ℂ) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) {ω η : E}
    (hω : ‖ω‖ = 1) (hη : ‖η‖ = 1) :
    bgKernel m α β (r • ω, ρ • η) =
      besselGegenbauerSeries (((m : ℝ) - 2) / 2) α ⟪ω, η⟫ (r * ρ) • cliffordC m 1 +
        (((r * ρ : ℝ) : ℂ) * besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) ⟪ω, η⟫
          (r * ρ)) • cliffordC m (euclideanWedge ω η) := by
  have hn : ‖r • ω‖ * ‖ρ • η‖ = r * ρ := by
    rw [norm_smul, norm_smul, hω, hη, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hρ.le]; ring
  have hw : ⟪r • ω, ρ • η⟫ / (‖r • ω‖ * ‖ρ • η‖) = ⟪ω, η⟫ := by
    rw [hn, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hW : cliffordC m (euclideanWedge (r • ω) (ρ • η)) =
      ((r * ρ : ℝ) : ℂ) • cliffordC m (euclideanWedge ω η) := by
    rw [euclideanWedge_smul_left, euclideanWedge_smul_right, smul_smul, map_smul,
      Complex.coe_smul]
  rw [bgKernel]
  dsimp only
  rw [hw, hn, hW, smul_smul, mul_comm ((r * ρ : ℝ) : ℂ)]

/-- `(ω ∧ η) a = −⟨ω, η⟩ a − η (ω a)`. -/
theorem cliffordMulC_euclideanWedge_cliffordC (ω η : E) (a : EuclideanCliffordAlgebra m) :
    cliffordMulC (euclideanWedge ω η) (cliffordC m a) =
      -(⟪ω, η⟫ • cliffordC m a) - cliffordMulC (euclideanVec η) (cliffordC m (euclideanVec ω *
          a)) := by
  rw [cliffordMulC_cliffordC, cliffordMulC_cliffordC, euclideanWedge_eq_neg_inner_sub, sub_mul,
    neg_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_assoc, map_sub, map_neg,
    map_smul]

/-- **The integrand at `x = rω`, `y = ρη`**: for `Q` homogeneous of degree `j`,
`K_−(rω, ρη) f₀(r) Q(rω) = f₀(r) rʲ ((A − zt B)(t) Q(ω) − z B(t) η (ω Q(ω)))`, `z = rρ`,
`t = ⟨ω, η⟩`. -/
theorem cliffordCoordMul_bgKernel_smul_smul (α β : ℕ → ℂ) (f₀ : ℝ → ℝ) {j : ℕ}
    {Q : CliffordPolynomial m} (hQ : Q ∈ homogeneousCliffordSubmodule m j) {r ρ : ℝ} (hr : 0 < r)
    (hρ : 0 < ρ) {ω η : E} (hω : ‖ω‖ = 1) (hη : ‖η‖ = 1) :
    cliffordCoordMul (bgKernel m α β (r • ω, ρ • η))
        (f₀ ‖r • ω‖ • cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (r • ω)))) =
      (f₀ r * r ^ j) •
        ((besselGegenbauerSeries (((m : ℝ) - 2) / 2) α ⟪ω, η⟫ (r * ρ) -
            ((r * ρ * ⟪ω, η⟫ : ℝ) : ℂ) *
              besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) ⟪ω, η⟫ (r * ρ)) •
            cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp ω)) +
          (-((r * ρ : ℝ) : ℂ) *
              besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) ⟪ω, η⟫ (r * ρ)) •
            cliffordMulC (euclideanVec η)
              (cliffordC m (cliffordPolynomialRealize m (polynomialPosition Q) (WithLp.ofLp
                  ω)))) := by
  rw [bgKernel_smul_smul α β hr hρ hω hη, norm_smul, hω, Real.norm_of_nonneg hr.le, mul_one,
    cliffordC_realize_smul hQ r ω, cliffordC_realize_polynomialPosition, cliffordCoordMul_add_left,
    cliffordCoordMul_smul_left, cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_left,
    cliffordCoordMul_cliffordC_left, cliffordMulC_one, smul_smul]
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul_of_tower,
    cliffordMulC_euclideanWedge_cliffordC]
  set A := besselGegenbauerSeries (((m : ℝ) - 2) / 2) α ⟪ω, η⟫ (r * ρ)
  set B := besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) ⟪ω, η⟫ (r * ρ)
  set v := cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp ω))
  set u := cliffordMulC (euclideanVec η)
    (cliffordC m (euclideanVec ω * cliffordPolynomialRealize m Q (WithLp.ofLp ω)))
  simp only [← Complex.coe_smul]
  push_cast
  module

/-! ## The Funk–Hecke coefficients of the series -/

private theorem intervalIntegrable_mul_ofReal {Φ : ℝ → ℂ} (hΦ : ContinuousOn Φ (Icc (-1) 1))
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume (-1) 1) :
    IntervalIntegrable (fun t => Φ t * (h t : ℂ)) volume (-1) 1 :=
  IntervalIntegrable.continuousOn_mul ⟨hh.1.ofReal, hh.2.ofReal⟩ (by rwa [uIcc_neg_one_one])

/-- The Funk–Hecke weight `(1 − t²)^{(m−3)/2} C_j^λ(t)`, `λ = (m − 2)/2`. -/
private def gw (m j : ℕ) (t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval t

/-- `C_j^λ(1)`, `λ = (m − 2)/2`. -/
private def gc (m j : ℕ) : ℝ := (gegenbauerPolynomial (((m : ℝ) - 2) / 2) j).eval 1

private theorem gc_ne_zero (hm : 3 ≤ m) (j : ℕ) : gc m j ≠ 0 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact (gegenbauerPolynomial_eval_one_pos' (by linarith) j).ne'

private theorem intervalIntegrable_gw (hm : 3 ≤ m) (j : ℕ) :
    IntervalIntegrable (gw m j) volume (-1) 1 :=
  intervalIntegrable_weight_mul_eval (by omega) _

private theorem funkHeckeC_eq_gw (m j : ℕ) (Φ : ℝ → ℂ) :
    funkHeckeC m j Φ = (((sphereMeasure (m - 1)).real univ : ℝ) : ℂ) *
      ∫ t in (-1 : ℝ)..1, Φ t * ((gw m j t / gc m j : ℝ) : ℂ) := by
  rw [funkHeckeC, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [gw, gc]
  push_cast
  ring

/-- `∫ S(t, z) (1 − t²)^{(m−3)/2} C_k^λ(t)/C_k^λ(1) dt = α_k z^{−λ} J_{k+λ}(z) h_k^λ/C_k^λ(1)`,
`λ = (m − 2)/2`. -/
private theorem integral_series_mul_gw (hm : 3 ≤ m) {α : ℕ → ℂ} (hα : CoeffPolyBounded α)
    {z : ℝ} (hz : 0 < z) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t z *
        ((gw m k t / gc m k : ℝ) : ℂ) =
      α k * ((z ^ (-(((m : ℝ) - 2) / 2)) * besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) z *
        (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t ^ 2) / gc m k : ℝ) : ℂ) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < ((m : ℝ) - 2) / 2 := by linarith
  have h := integral_besselGegenbauerSeries_mul_gegenbauer hl hα hz k
  rw [show ((m : ℝ) - 2) / 2 - 1 / 2 = ((m : ℝ) - 3) / 2 by ring] at h ⊢
  have e : ∀ t : ℝ, besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t z *
      ((gw m k t / gc m k : ℝ) : ℂ) = (((gc m k)⁻¹ : ℝ) : ℂ) *
        (besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t z *
          (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
            (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t : ℝ) : ℂ)) := fun t => by
    simp only [gw]; push_cast; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, h]
  push_cast
  ring

/-- `∫ B(t, z) z (1 − t²)^{(m−3)/2} (P_{k+1}(t) − t P_k(t)) dt
= −2λ/((k + 2λ) C_k^λ(1)) β_k z^{−λ} J_{k+λ}(z) h_{k−1}^{λ+1}`, `k ≥ 1`. -/
private theorem integral_series_mul_gw_succ_sub (hm : 3 ≤ m) {β : ℕ → ℂ}
    (hβ : CoeffPolyBounded β) {z : ℝ} (hz : 0 < z) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (-1 : ℝ)..1, besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z *
        ((z * (gw m (k + 1) t / gc m (k + 1) - t * (gw m k t / gc m k)) : ℝ) : ℂ) =
      β k * ((-(2 * (((m : ℝ) - 2) / 2) / (((k : ℝ) + 2 * (((m : ℝ) - 2) / 2)) * gc m k)) *
        (z ^ (-(((m : ℝ) - 2) / 2)) * besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) z *
          ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((m : ℝ) / 2 - 1 / 2) *
            (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t ^ 2) : ℝ) : ℂ) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < ((m : ℝ) - 2) / 2 := by linarith
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h := integral_besselGegenbauerSeries_mul_gegenbauer (by linarith : (0 : ℝ) < (m : ℝ) / 2)
    (CoeffPolyBounded.shift hβ) hz (k - 1)
  rw [show k - 1 + 1 = k by omega] at h
  have e : ∀ t ∈ uIcc (-1 : ℝ) 1, besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z *
      ((z * (gw m (k + 1) t / gc m (k + 1) - t * (gw m k t / gc m k)) : ℝ) : ℂ) =
      ((-(z * (2 * (((m : ℝ) - 2) / 2) / (((k : ℝ) + 2 * (((m : ℝ) - 2) / 2)) * gc m k))) : ℝ) :
        ℂ) * (besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z *
          (((1 - t ^ 2) ^ ((m : ℝ) / 2 - 1 / 2) *
            (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t : ℝ) : ℂ)) := fun t ht => by
    rw [uIcc_neg_one_one] at ht
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hg := gegenbauer_div_succ_sub_mul_div hl hk t
    rw [show (((m : ℝ) - 2) / 2) + 1 = (m : ℝ) / 2 by ring] at hg
    have hw : (1 - t ^ 2) ^ ((m : ℝ) / 2 - 1 / 2) =
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (1 - t ^ 2) := by
      rw [show (m : ℝ) / 2 - 1 / 2 = ((m : ℝ) - 3) / 2 + 1 by ring, rpow_add' h0 (by linarith),
        rpow_one]
    have e1 : gw m (k + 1) t / gc m (k + 1) - t * (gw m k t / gc m k) =
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) (k + 1)).eval t /
              (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (k + 1)).eval 1 -
            t * ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t /
              (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval 1)) := by
      simp only [gw, gc]; ring
    rw [e1, hg, hw]
    simp only [gc]
    push_cast
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul, h]
  have hJ : ((k - 1 : ℕ) : ℝ) + (m : ℝ) / 2 = (k : ℝ) + ((m : ℝ) - 2) / 2 := by
    rw [Nat.cast_sub hk]; push_cast; ring
  have hzz : z ^ (-((m : ℝ) / 2)) = z ^ (-(((m : ℝ) - 2) / 2)) * z⁻¹ := by
    rw [show -((m : ℝ) / 2) = -(((m : ℝ) - 2) / 2) + (-1) by ring, rpow_add hz, rpow_neg_one]
  rw [hJ, hzz]
  have hz0 : z ≠ 0 := hz.ne'
  have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz0
  push_cast
  field_simp

/-- `∫ B(t, z) z (1 − t²)^{(m−3)/2} (P_k(t) − t P_{k+1}(t)) dt
= 2λ/((k + 2λ) C_k^λ(1)) β_{k+1} z^{−λ} J_{k+1+λ}(z) h_k^{λ+1}`. -/
private theorem integral_series_mul_gw_sub_succ (hm : 3 ≤ m) {β : ℕ → ℂ}
    (hβ : CoeffPolyBounded β) {z : ℝ} (hz : 0 < z) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z *
        ((z * (gw m k t / gc m k - t * (gw m (k + 1) t / gc m (k + 1))) : ℝ) : ℂ) =
      β (k + 1) * ((2 * (((m : ℝ) - 2) / 2) / (((k : ℝ) + 2 * (((m : ℝ) - 2) / 2)) * gc m k) *
        (z ^ (-(((m : ℝ) - 2) / 2)) * besselJ (((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) z *
          ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((m : ℝ) / 2 - 1 / 2) *
            (gegenbauerPolynomial ((m : ℝ) / 2) k).eval t ^ 2) : ℝ) : ℂ) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < ((m : ℝ) - 2) / 2 := by linarith
  have h := integral_besselGegenbauerSeries_mul_gegenbauer (by linarith : (0 : ℝ) < (m : ℝ) / 2)
    (CoeffPolyBounded.shift hβ) hz k
  have e : ∀ t ∈ uIcc (-1 : ℝ) 1, besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z *
      ((z * (gw m k t / gc m k - t * (gw m (k + 1) t / gc m (k + 1))) : ℝ) : ℂ) =
      ((z * (2 * (((m : ℝ) - 2) / 2) / (((k : ℝ) + 2 * (((m : ℝ) - 2) / 2)) * gc m k)) : ℝ) :
        ℂ) * (besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z *
          (((1 - t ^ 2) ^ ((m : ℝ) / 2 - 1 / 2) *
            (gegenbauerPolynomial ((m : ℝ) / 2) k).eval t : ℝ) : ℂ)) := fun t ht => by
    rw [uIcc_neg_one_one] at ht
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hg := gegenbauer_div_sub_mul_div_succ hl k t
    rw [show (((m : ℝ) - 2) / 2) + 1 = (m : ℝ) / 2 by ring] at hg
    have hw : (1 - t ^ 2) ^ ((m : ℝ) / 2 - 1 / 2) =
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (1 - t ^ 2) := by
      rw [show (m : ℝ) / 2 - 1 / 2 = ((m : ℝ) - 3) / 2 + 1 by ring, rpow_add' h0 (by linarith),
        rpow_one]
    have e1 : gw m k t / gc m k - t * (gw m (k + 1) t / gc m (k + 1)) =
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t /
              (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval 1 -
            t * ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) (k + 1)).eval t /
              (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (k + 1)).eval 1)) := by
      simp only [gw, gc]; ring
    rw [e1, hg, hw]
    simp only [gc]
    push_cast
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul, h]
  have hJ : (k : ℝ) + (m : ℝ) / 2 = ((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2 := by push_cast; ring
  have hzz : z ^ (-((m : ℝ) / 2)) = z ^ (-(((m : ℝ) - 2) / 2)) * z⁻¹ := by
    rw [show -((m : ℝ) / 2) = -(((m : ℝ) - 2) / 2) + (-1) by ring, rpow_add hz, rpow_neg_one]
  rw [hJ, hzz]
  have hz0 : z ≠ 0 := hz.ne'
  have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz0
  push_cast
  field_simp

private theorem alg_one {S S' h c L k : ℝ} (hc : c ≠ 0) (hL : L ≠ 0) (hLk : L + k ≠ 0)
    (hk2 : k + 2 * L ≠ 0) (I1 : S' * h / c = S * (L / (L + k))) {h' : ℝ}
    (I2 : 4 * L ^ 2 * h' = (k + 2 * L) * k * h) :
    S' * (2 * L / ((k + 2 * L) * c)) * h' = S * (k / (2 * (k + L))) := by
  have e : h' = (k + 2 * L) * k * h / (4 * L ^ 2) := by
    rw [eq_div_iff (by positivity)]; linarith
  have e2 : S = S' * h / c / (L / (L + k)) := by rw [I1]; field_simp
  have hkL : k + L ≠ 0 := by rwa [add_comm]
  rw [e, e2]
  field_simp
  ring

private theorem alg_two {S S' h1 c c1 L k : ℝ} (hc1 : c1 ≠ 0) (hL : L ≠ 0) (hLk : L + (k + 1) ≠ 0)
    (hk2 : k + 2 * L ≠ 0) (hk1 : k + 1 ≠ 0) (I1 : S' * h1 / c1 = S * (L / (L + (k + 1))))
    (C1 : (k + 1) * c1 = (k + 2 * L) * c) {h' : ℝ}
    (I2 : 4 * L ^ 2 * h' = (k + 1 + 2 * L) * (k + 1) * h1) :
    S' * (2 * L / ((k + 2 * L) * c)) * h' =
      S * ((k + 1 + 2 * L) / (2 * (L + (k + 1)))) := by
  have e : h' = (k + 1 + 2 * L) * (k + 1) * h1 / (4 * L ^ 2) := by
    rw [eq_div_iff (by positivity)]; linarith
  have e1 : c = (k + 1) * c1 / (k + 2 * L) := by rw [eq_div_iff hk2]; linarith
  have e2 : S = S' * h1 / c1 / (L / (L + (k + 1))) := by rw [I1]; field_simp
  rw [e, e1, e2]
  field_simp
  ring

/-- **The coefficient of Proposition 3.1, first display**: with `λ = (m − 2)/2`, `z > 0`,
`A(t) = ∑ α_k z^{−λ}J_{k+λ}(z)C_k^λ(t)`, `B(t) = ∑ β_{k+1} z^{−λ−1}J_{k+1+λ}(z)C_k^{λ+1}(t)`,
`λ_k(A − ztB) − λ_{k+1}(−zB) = σ(S^{m−1}) (λ/(λ+k) α_k − k/(2(k+λ)) β_k) z^{−λ}J_{k+λ}(z)`. -/
theorem funkHeckeC_sub_funkHeckeC_succ (hm : 3 ≤ m) {α β : ℕ → ℂ} (hα : CoeffPolyBounded α)
    (hβ : CoeffPolyBounded β) {z : ℝ} (hz : 0 < z) (k : ℕ) :
    funkHeckeC m k (fun t => besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t z -
        ((z * t : ℝ) : ℂ) * besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z) -
      funkHeckeC m (k + 1) (fun t => -((z : ℝ) : ℂ) *
        besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z) =
    ((sphereMeasure m).real univ : ℂ) *
      ((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * α k -
        (((k : ℝ) / (2 * ((k : ℝ) + ((m : ℝ) - 2) / 2)) : ℝ) : ℂ) * β k) *
      ((z ^ (-(((m : ℝ) - 2) / 2)) * besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) z : ℝ) : ℂ) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < ((m : ℝ) - 2) / 2 := by linarith
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have I1 := sphereMeasure_mul_gegenbauer_sq_div_eval_one hm k
  have hA := continuousOn_besselGegenbauerSeriesC (z := z) hl hα hz
  have hB := continuousOn_besselGegenbauerSeriesC (z := z) (by linarith : (0 : ℝ) < (m : ℝ) / 2)
    (CoeffPolyBounded.shift hβ) hz
  have hzt : ContinuousOn (fun t : ℝ => ((z * t : ℝ) : ℂ)) (Icc (-1) 1) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn
  have hc := gc_ne_zero hm k
  have hc1 := gc_ne_zero hm (k + 1)
  have i1 := intervalIntegrable_mul_ofReal (Φ := fun t =>
      besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t z -
        ((z * t : ℝ) : ℂ) * besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z)
    (hA.sub (hzt.mul hB)) ((intervalIntegrable_gw hm k).div_const (gc m k))
  have i2 := intervalIntegrable_mul_ofReal (Φ := fun t => -((z : ℝ) : ℂ) *
      besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z)
    (continuousOn_const.mul hB) ((intervalIntegrable_gw hm (k + 1)).div_const (gc m (k + 1)))
  have i3 := intervalIntegrable_mul_ofReal hA ((intervalIntegrable_gw hm k).div_const (gc m k))
  have i4 := intervalIntegrable_mul_ofReal hB
    ((((intervalIntegrable_gw hm (k + 1)).div_const (gc m (k + 1))).sub
      (((intervalIntegrable_gw hm k).div_const (gc m k)).continuousOn_mul
        (g := fun t => t) continuousOn_id)).const_mul z)
  have hsplit : funkHeckeC m k (fun t => besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t z -
        ((z * t : ℝ) : ℂ) * besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z) -
      funkHeckeC m (k + 1) (fun t => -((z : ℝ) : ℂ) *
        besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z) =
      (((sphereMeasure (m - 1)).real univ : ℝ) : ℂ) *
        ((∫ t in (-1 : ℝ)..1, besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t z *
            ((gw m k t / gc m k : ℝ) : ℂ)) +
          ∫ t in (-1 : ℝ)..1, besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z *
            ((z * (gw m (k + 1) t / gc m (k + 1) - t * (gw m k t / gc m k)) : ℝ) : ℂ)) := by
    rw [funkHeckeC_eq_gw, funkHeckeC_eq_gw, ← mul_sub, ← intervalIntegral.integral_sub i1 i2,
      ← intervalIntegral.integral_add i3 i4]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast
    ring
  rw [hsplit, integral_series_mul_gw hm hα hz k]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hz0 : ∫ t in (-1 : ℝ)..1, besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z *
        ((z * (gw m (0 + 1) t / gc m (0 + 1) - t * (gw m 0 t / gc m 0)) : ℝ) : ℂ) = 0 := by
      refine (intervalIntegral.integral_congr fun t _ => ?_).trans intervalIntegral.integral_zero
      have h2l : 2 * (((m : ℝ) - 2) / 2) ≠ 0 := by positivity
      simp only [gw, gc, zero_add, gegenbauerPolynomial_one, gegenbauerPolynomial_zero, eval_mul,
        eval_C, eval_X, eval_one]
      have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
      rw [show (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (2 * (((m : ℝ) - 2) / 2) * t) /
          (2 * (((m : ℝ) - 2) / 2) * 1) - t * ((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * 1 / 1) = 0 by
        rw [mul_one, mul_one, div_one, mul_div_assoc, mul_div_cancel_left₀ _ h2l]; ring]
      simp
    rw [hz0, add_zero]
    simp only [gc] at hc ⊢
    linear_combination (norm := skip) (α 0 * ((z ^ (-(((m : ℝ) - 2) / 2)) *
      besselJ (((0 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) z : ℝ) : ℂ)) *
        congrArg (fun r : ℝ => (r : ℂ)) I1
    push_cast
    ring
  · rw [integral_series_mul_gw_succ_sub hm hβ hz hk]
    have I2 := four_mul_sq_mul_gegenbauer_sq_succ hl (k - 1)
    rw [show ((m : ℝ) - 2) / 2 + 1 = (m : ℝ) / 2 by ring, show k - 1 + 1 = k by omega,
      show ((k - 1 : ℕ) : ℝ) + 1 = k by rw [Nat.cast_sub hk]; push_cast; ring] at I2
    simp only [gc] at hc ⊢
    have K2 := alg_one (S := (sphereMeasure m).real univ) hc hl.ne' (ne_of_gt (by linarith))
      (ne_of_gt (by linarith)) I1 I2
    linear_combination (norm := skip) (α k * ((z ^ (-(((m : ℝ) - 2) / 2)) *
        besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) z : ℝ) : ℂ)) * congrArg (fun r : ℝ => (r : ℂ)) I1 -
      (β k * ((z ^ (-(((m : ℝ) - 2) / 2)) * besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) z : ℝ) : ℂ)) *
        congrArg (fun r : ℝ => (r : ℂ)) K2
    push_cast
    ring

/-- **The coefficient of Proposition 3.1, second display**:
`λ_{k+1}(A − ztB) + λ_k(zB) = σ(S^{m−1}) (λ/(λ+k+1) α_{k+1} + (k+1+2λ)/(2(λ+k+1)) β_{k+1})
z^{−λ}J_{k+1+λ}(z)`. -/
theorem funkHeckeC_succ_add_funkHeckeC (hm : 3 ≤ m) {α β : ℕ → ℂ} (hα : CoeffPolyBounded α)
    (hβ : CoeffPolyBounded β) {z : ℝ} (hz : 0 < z) (k : ℕ) :
    funkHeckeC m (k + 1) (fun t => besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t z -
        ((z * t : ℝ) : ℂ) * besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z) +
      funkHeckeC m k (fun t => ((z : ℝ) : ℂ) *
        besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z) =
    ((sphereMeasure m).real univ : ℂ) *
      ((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + (k + 1)) : ℝ) : ℂ) * α (k + 1) +
        ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + (k + 1))) : ℝ) :
          ℂ) * β (k + 1)) *
      ((z ^ (-(((m : ℝ) - 2) / 2)) * besselJ (((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) z : ℝ) :
        ℂ) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < ((m : ℝ) - 2) / 2 := by linarith
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have I1 := sphereMeasure_mul_gegenbauer_sq_div_eval_one hm (k + 1)
  have I2 := four_mul_sq_mul_gegenbauer_sq_succ hl k
  have C1 := succ_mul_gegenbauerPolynomial_eval_one (((m : ℝ) - 2) / 2) k
  rw [show ((m : ℝ) - 2) / 2 + 1 = (m : ℝ) / 2 by ring] at I2
  have hA := continuousOn_besselGegenbauerSeriesC (z := z) hl hα hz
  have hB := continuousOn_besselGegenbauerSeriesC (z := z) (by linarith : (0 : ℝ) < (m : ℝ) / 2)
    (CoeffPolyBounded.shift hβ) hz
  have hzt : ContinuousOn (fun t : ℝ => ((z * t : ℝ) : ℂ)) (Icc (-1) 1) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn
  have hc := gc_ne_zero hm k
  have hc1 := gc_ne_zero hm (k + 1)
  have i1 := intervalIntegrable_mul_ofReal (Φ := fun t =>
      besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t z -
        ((z * t : ℝ) : ℂ) * besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z)
    (hA.sub (hzt.mul hB)) ((intervalIntegrable_gw hm (k + 1)).div_const (gc m (k + 1)))
  have i2 := intervalIntegrable_mul_ofReal (Φ := fun t => ((z : ℝ) : ℂ) *
      besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z)
    (continuousOn_const.mul hB) ((intervalIntegrable_gw hm k).div_const (gc m k))
  have i3 := intervalIntegrable_mul_ofReal hA
    ((intervalIntegrable_gw hm (k + 1)).div_const (gc m (k + 1)))
  have i4 := intervalIntegrable_mul_ofReal hB
    ((((intervalIntegrable_gw hm k).div_const (gc m k)).sub
      (((intervalIntegrable_gw hm (k + 1)).div_const (gc m (k + 1))).continuousOn_mul
        (g := fun t => t) continuousOn_id)).const_mul z)
  have hsplit : funkHeckeC m (k + 1) (fun t => besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t z -
        ((z * t : ℝ) : ℂ) * besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z) +
      funkHeckeC m k (fun t => ((z : ℝ) : ℂ) *
        besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z) =
      (((sphereMeasure (m - 1)).real univ : ℝ) : ℂ) *
        ((∫ t in (-1 : ℝ)..1, besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t z *
            ((gw m (k + 1) t / gc m (k + 1) : ℝ) : ℂ)) +
          ∫ t in (-1 : ℝ)..1, besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t z *
            ((z * (gw m k t / gc m k - t * (gw m (k + 1) t / gc m (k + 1))) : ℝ) : ℂ)) := by
    rw [funkHeckeC_eq_gw, funkHeckeC_eq_gw, ← mul_add, ← intervalIntegral.integral_add i1 i2,
      ← intervalIntegral.integral_add i3 i4]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast
    ring
  rw [hsplit, integral_series_mul_gw hm hα hz (k + 1), integral_series_mul_gw_sub_succ hm hβ hz k]
  simp only [gc] at hc hc1 ⊢
  push_cast at I1 C1
  have K2 := alg_two (S := (sphereMeasure m).real univ) hc1 hl.ne' (ne_of_gt (by linarith))
    (ne_of_gt (by linarith)) (by positivity) I1 C1 I2
  linear_combination (norm := skip) (α (k + 1) * ((z ^ (-(((m : ℝ) - 2) / 2)) *
      besselJ (((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) z : ℝ) : ℂ)) *
        congrArg (fun r : ℝ => (r : ℂ)) I1 +
    (β (k + 1) * ((z ^ (-(((m : ℝ) - 2) / 2)) *
      besselJ (((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) z : ℝ) : ℂ)) *
        congrArg (fun r : ℝ => (r : ℂ)) K2
  push_cast
  ring

/-! ## Proposition 3.1 -/

private theorem continuous_profile_smul {Φ : ℝ → ℂ} (hΦ : ContinuousOn Φ (Icc (-1) 1))
    {v : unitSphere m → CliffordCoordVec m} (hv : Continuous v) (η : unitSphere m) :
    Continuous fun ω : unitSphere m => Φ ⟪(ω : E), η⟫ • v ω :=
  (hΦ.comp_continuous (continuous_subtype_val.inner continuous_const)
    fun ω => inner_unitSphere_mem_Icc ω η).smul hv

/-- **The sphere integral of the integrand**: for `Q`, `Q'` homogeneous of degrees `j`, `j'` and
harmonic, `∫ s (Φ₁(t) Q(ω) + Φ₂(t) η Q'(ω)) dσ(ω) = s (λ_j(Φ₁) Q(η) + λ_{j'}(Φ₂) η Q'(η))`,
`t = ⟨ω, η⟩`. -/
private theorem integral_unitSphere_two (hm : 3 ≤ m) {Φ₁ Φ₂ : ℝ → ℂ}
    (h₁ : ContinuousOn Φ₁ (Icc (-1) 1)) (h₂ : ContinuousOn Φ₂ (Icc (-1) 1)) {j j' : ℕ}
    {Q Q' : CliffordPolynomial m} (hQh : Q ∈ homogeneousCliffordSubmodule m j)
    (hQΔ : PolynomialHarmonic Q) (hQh' : Q' ∈ homogeneousCliffordSubmodule m j')
    (hQΔ' : PolynomialHarmonic Q') (s : ℝ) (η : unitSphere m) :
    ∫ ω, s • (Φ₁ ⟪(ω : E), η⟫ • cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (ω : E))) +
        Φ₂ ⟪(ω : E), η⟫ • cliffordMulC (euclideanVec (η : E))
          (cliffordC m (cliffordPolynomialRealize m Q' (WithLp.ofLp (ω : E)))))
        ∂sphereMeasure m =
      s • (funkHeckeC m j Φ₁ • cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (η : E))) +
        funkHeckeC m j' Φ₂ • cliffordMulC (euclideanVec (η : E))
          (cliffordC m (cliffordPolynomialRealize m Q' (WithLp.ofLp (η : E))))) := by
  set L := cliffordMulC (m := m) (euclideanVec (η : E))
  have hv : Continuous fun ω : unitSphere m =>
      cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (ω : E))) :=
    (continuous_realizeC' Q).comp continuous_subtype_val
  have hv' : Continuous fun ω : unitSphere m =>
      cliffordC m (cliffordPolynomialRealize m Q' (WithLp.ofLp (ω : E))) :=
    (continuous_realizeC' Q').comp continuous_subtype_val
  have i1 : Integrable (fun ω : unitSphere m => Φ₁ ⟪(ω : E), η⟫ •
      cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp (ω : E)))) (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous (continuous_profile_smul h₁ hv η)
  have i2 : Integrable (fun ω : unitSphere m => Φ₂ ⟪(ω : E), η⟫ •
      cliffordC m (cliffordPolynomialRealize m Q' (WithLp.ofLp (ω : E)))) (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous (continuous_profile_smul h₂ hv' η)
  have e : ∀ ω : unitSphere m, Φ₂ ⟪(ω : E), η⟫ • L
      (cliffordC m (cliffordPolynomialRealize m Q' (WithLp.ofLp (ω : E)))) =
      L (Φ₂ ⟪(ω : E), η⟫ • cliffordC m (cliffordPolynomialRealize m Q' (WithLp.ofLp (ω : E)))) :=
    fun ω => (map_smul L _ _).symm
  simp_rw [e]
  rw [integral_smul, integral_add i1 (L.integrable_comp i2), L.integral_comp_comm i2,
    integral_unitSphere_smul_complex hm h₁ hQh hQΔ η,
    integral_unitSphere_smul_complex hm h₂ hQh' hQΔ' η, map_smul]

/-- **[DBDS11, Proposition 3.1], the first display, p. 8**: for `m ≥ 3`, `λ = (m − 2)/2`,
`M_k ∈ M_k`, `f(x) = f₀(|x|)` and `y ≠ 0`, `η = y/|y|`, `z = r|y|`:
`F_−[f(x) M_k(x)](y) = (λ/(λ + k) α_k − k/(2(k + λ)) β_k) M_k(η)
∫₀^∞ r^{m+k−1} f₀(r) z^{−λ} J_{k+λ}(z) dr`, whenever the integral defining `F_−` converges. -/
theorem bgTransform_radial_mul_monogenic (hm : 3 ≤ m) {α β : ℕ → ℂ} (hα : CoeffPolyBounded α)
    (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (f₀ : ℝ → ℝ) {y : E} (hy : y ≠ 0)
    (hint : Integrable fun x : E => cliffordCoordMul (bgKernel m α β (x, y))
      (f₀ ‖x‖ • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)))) :
    bgTransform m (bgKernel m α β)
        (fun x => f₀ ‖x‖ • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * α k -
          (((k : ℝ) / (2 * ((k : ℝ) + ((m : ℝ) - 2) / 2)) : ℝ) : ℂ) * β k) *
        ((∫ r in Ioi (0 : ℝ), r ^ (m + k - 1) * f₀ r * ((r * ‖y‖) ^ (-(((m : ℝ) - 2) / 2)) *
          besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) (r * ‖y‖)) : ℝ) : ℂ)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖y‖⁻¹ • y))) := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hPΔ : PolynomialHarmonic P := hPm.polynomialHarmonic
  have hQh := polynomialPosition_mem_homogeneous hPh
  have hQΔ := polynomialHarmonic_polynomialPosition hP
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set ρ := ‖y‖ with hρdef
  have hρ : 0 < ρ := norm_pos_iff.2 hy
  have hη1 : ‖ρ⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_cancel₀ hρ.ne']
  set η : unitSphere m := ⟨ρ⁻¹ • y, mem_unitSphere_iff.2 hη1⟩
  have hyη : y = ρ • (η : E) := by simp [η, smul_smul, hρ.ne']
  set S := (sphereMeasure m).real univ with hSdef
  have hS : S ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  set coef : ℂ := (((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * α k -
    (((k : ℝ) / (2 * ((k : ℝ) + ((m : ℝ) - 2) / 2)) : ℝ) : ℂ) * β k
  set JJ := fun r : ℝ => (r * ρ) ^ (-(((m : ℝ) - 2) / 2)) *
    besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) (r * ρ) with hJJ
  set v := cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (η : E)))
  have hc : ∀ r : ℝ, 0 < r → ∫ ω, cliffordCoordMul (bgKernel m α β (r • (ω : E), y))
      (f₀ ‖r • (ω : E)‖ • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (r • (ω : E)))))
        ∂sphereMeasure m = ((((f₀ r * r ^ k : ℝ) : ℂ) * ((S : ℂ) * coef * (JJ r : ℂ)))) • v := by
    intro r hr
    have hz : 0 < r * ρ := mul_pos hr hρ
    have hA := continuousOn_besselGegenbauerSeriesC (z := r * ρ) (by linarith : (0 : ℝ) <
      ((m : ℝ) - 2) / 2) hα hz
    have hB := continuousOn_besselGegenbauerSeriesC (z := r * ρ) (by linarith : (0 : ℝ) <
      (m : ℝ) / 2) (CoeffPolyBounded.shift hβ) hz
    have hzt : ContinuousOn (fun t : ℝ => ((r * ρ * t : ℝ) : ℂ)) (Icc (-1) 1) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn
    have hΦ1 : ContinuousOn (fun t => besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t (r * ρ) -
        ((r * ρ * t : ℝ) : ℂ) *
          besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t (r * ρ)) (Icc (-1) 1) :=
      hA.sub (hzt.mul hB)
    have hΦ2 : ContinuousOn (fun t => -((r * ρ : ℝ) : ℂ) *
        besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t (r * ρ)) (Icc (-1) 1) :=
      continuousOn_const.mul hB
    have e : ∀ ω : unitSphere m, cliffordCoordMul (bgKernel m α β (r • (ω : E), y))
        (f₀ ‖r • (ω : E)‖ • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (r • (ω :
            E))))) =
        (f₀ r * r ^ k) •
          ((fun t => besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t (r * ρ) -
              ((r * ρ * t : ℝ) : ℂ) *
                besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t (r * ρ)) ⟪(ω : E), η⟫ •
              cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (ω : E))) +
            (fun t => -((r * ρ : ℝ) : ℂ) *
                besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t (r * ρ)) ⟪(ω : E), η⟫ •
              cliffordMulC (euclideanVec (η : E))
                (cliffordC m (cliffordPolynomialRealize m (polynomialPosition P)
                  (WithLp.ofLp (ω : E))))) := fun ω => by
      rw [hyη]
      exact cliffordCoordMul_bgKernel_smul_smul α β f₀ hPh hr hρ (norm_coe_unitSphere ω)
        (norm_coe_unitSphere η)
    rw [integral_congr_ae (Filter.Eventually.of_forall e),
      integral_unitSphere_two hm hΦ1 hΦ2 hPh hPΔ hQh hQΔ _ η,
      cliffordMulC_realize_polynomialPosition_of_norm_eq_one P (norm_coe_unitSphere η), smul_neg,
      ← sub_eq_add_neg, ← sub_smul, funkHeckeC_sub_funkHeckeC_succ hm hα hβ hz k,
      ← Complex.coe_smul, smul_smul]
  rw [bgTransform, integral_eq_integral_Ioi_of_sphere (by omega) hint hc]
  have e2 : ∀ r : ℝ, r ^ (m - 1) • ((((f₀ r * r ^ k : ℝ) : ℂ) * ((S : ℂ) * coef * (JJ r : ℂ))) • v)
      =
      (((r ^ (m + k - 1) * f₀ r * JJ r : ℝ) : ℂ) * ((S : ℂ) * coef)) • v := fun r => by
    rw [← Complex.coe_smul, smul_smul, show m + k - 1 = (m - 1) + k by omega, pow_add]
    push_cast
    ring_nf
  simp_rw [e2]
  rw [integral_smul_const, bgSphereConst, ← Complex.coe_smul, smul_smul, integral_mul_const,
    integral_complex_ofReal, ← hSdef]
  congr 1
  generalize (∫ r in Ioi (0 : ℝ), r ^ (m + k - 1) * f₀ r * JJ r) = I
  have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  push_cast
  field_simp

/-- `x (x P(x)) = −P(x)`, `|x| = 1`. -/
theorem cliffordC_realize_polynomialPosition_polynomialPosition (P : CliffordPolynomial m) {x : E}
    (hx : ‖x‖ = 1) :
    cliffordC m (cliffordPolynomialRealize m (polynomialPosition (polynomialPosition P))
        (WithLp.ofLp x)) = -cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) := by
  rw [cliffordC_realize_polynomialPosition, cliffordPolynomialRealize_polynomialPosition]
  change cliffordC m (euclideanVec x * (euclideanVec x * cliffordPolynomialRealize m P
    (WithLp.ofLp x))) = _
  rw [← mul_assoc, euclideanVec_mul_self, hx, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, map_smul]
  norm_num

/-- **[DBDS11, Proposition 3.1], the second display, p. 8**: for `m ≥ 3`, `λ = (m − 2)/2`,
`M_k ∈ M_k`, `f(x) = f₀(|x|)` and `y ≠ 0`, `η = y/|y|`, `z = r|y|`:
`F_−[f(x) x M_k(x)](y) = (λ/(λ + k + 1) α_{k+1} + (k + 1 + 2λ)/(2(k + 1 + λ)) β_{k+1}) η M_k(η)
∫₀^∞ r^{m+k} f₀(r) z^{−λ} J_{k+1+λ}(z) dr`, whenever the integral defining `F_−` converges. -/
theorem bgTransform_radial_mul_vector_monogenic (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (f₀ : ℝ → ℝ) {y : E} (hy : y ≠ 0)
    (hint : Integrable fun x : E => cliffordCoordMul (bgKernel m α β (x, y))
      (f₀ ‖x‖ • cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)))) :
    bgTransform m (bgKernel m α β)
        (fun x => f₀ ‖x‖ •
          cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x))) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + (k + 1)) : ℝ) : ℂ) * α (k + 1) +
          ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + (k + 1))) : ℝ) :
            ℂ) * β (k + 1)) *
        ((∫ r in Ioi (0 : ℝ), r ^ (m + k) * f₀ r * ((r * ‖y‖) ^ (-(((m : ℝ) - 2) / 2)) *
          besselJ (((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) (r * ‖y‖)) : ℝ) : ℂ)) •
        cliffordC m (euclideanVec (‖y‖⁻¹ • y) *
          cliffordPolynomialRealize m P (WithLp.ofLp (‖y‖⁻¹ • y))) := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hPΔ : PolynomialHarmonic P := hPm.polynomialHarmonic
  have hQh := polynomialPosition_mem_homogeneous hPh
  have hQΔ := polynomialHarmonic_polynomialPosition hP
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set ρ := ‖y‖ with hρdef
  have hρ : 0 < ρ := norm_pos_iff.2 hy
  have hη1 : ‖ρ⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_cancel₀ hρ.ne']
  set η : unitSphere m := ⟨ρ⁻¹ • y, mem_unitSphere_iff.2 hη1⟩
  have hyη : y = ρ • (η : E) := by simp [η, smul_smul, hρ.ne']
  set S := (sphereMeasure m).real univ with hSdef
  have hS : S ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  set coef : ℂ := (((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + (k + 1)) : ℝ) : ℂ) * α (k + 1) +
    ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + (k + 1))) : ℝ) : ℂ) *
      β (k + 1)
  set JJ := fun r : ℝ => (r * ρ) ^ (-(((m : ℝ) - 2) / 2)) *
    besselJ (((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) (r * ρ) with hJJ
  set v := cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp (η : E)))
    with hvdef
  have hc : ∀ r : ℝ, 0 < r → ∫ ω, cliffordCoordMul (bgKernel m α β (r • (ω : E), y))
      (f₀ ‖r • (ω : E)‖ • cliffordC m (cliffordPolynomialRealize m (polynomialPosition P)
        (WithLp.ofLp (r • (ω : E))))) ∂sphereMeasure m =
        ((((f₀ r * r ^ (k + 1) : ℝ) : ℂ) * ((S : ℂ) * coef * (JJ r : ℂ)))) • v := by
    intro r hr
    have hz : 0 < r * ρ := mul_pos hr hρ
    have hA := continuousOn_besselGegenbauerSeriesC (z := r * ρ) (by linarith : (0 : ℝ) <
      ((m : ℝ) - 2) / 2) hα hz
    have hB := continuousOn_besselGegenbauerSeriesC (z := r * ρ) (by linarith : (0 : ℝ) <
      (m : ℝ) / 2) (CoeffPolyBounded.shift hβ) hz
    have hzt : ContinuousOn (fun t : ℝ => ((r * ρ * t : ℝ) : ℂ)) (Icc (-1) 1) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn
    have hΦ1 : ContinuousOn (fun t => besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t (r * ρ) -
        ((r * ρ * t : ℝ) : ℂ) *
          besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t (r * ρ)) (Icc (-1) 1) :=
      hA.sub (hzt.mul hB)
    have hΦ2 : ContinuousOn (fun t => ((r * ρ : ℝ) : ℂ) *
        besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t (r * ρ)) (Icc (-1) 1) :=
      continuousOn_const.mul hB
    have e : ∀ ω : unitSphere m, cliffordCoordMul (bgKernel m α β (r • (ω : E), y))
        (f₀ ‖r • (ω : E)‖ • cliffordC m (cliffordPolynomialRealize m (polynomialPosition P)
          (WithLp.ofLp (r • (ω : E))))) =
        (f₀ r * r ^ (k + 1)) •
          ((fun t => besselGegenbauerSeries (((m : ℝ) - 2) / 2) α t (r * ρ) -
              ((r * ρ * t : ℝ) : ℂ) *
                besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t (r * ρ)) ⟪(ω : E), η⟫ •
              cliffordC m (cliffordPolynomialRealize m (polynomialPosition P)
                (WithLp.ofLp (ω : E))) +
            (fun t => ((r * ρ : ℝ) : ℂ) *
                besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1)) t (r * ρ)) ⟪(ω : E), η⟫ •
              cliffordMulC (euclideanVec (η : E))
                (cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (ω : E))))) := fun ω => by
      rw [hyη, cliffordCoordMul_bgKernel_smul_smul α β f₀ hQh hr hρ (norm_coe_unitSphere ω)
        (norm_coe_unitSphere η),
        cliffordC_realize_polynomialPosition_polynomialPosition P (norm_coe_unitSphere ω), map_neg,
        smul_neg, ← neg_smul]
      simp only [neg_mul, neg_neg]
    rw [integral_congr_ae (Filter.Eventually.of_forall e),
      integral_unitSphere_two hm hΦ1 hΦ2 hQh hQΔ hPh hPΔ _ η, cliffordMulC_cliffordC, ←
          cliffordC_realize_polynomialPosition,
      ← add_smul, funkHeckeC_succ_add_funkHeckeC hm hα hβ hz k, ← Complex.coe_smul, smul_smul]
  rw [bgTransform, integral_eq_integral_Ioi_of_sphere (by omega) hint hc]
  have e2 : ∀ r : ℝ, r ^ (m - 1) • ((((f₀ r * r ^ (k + 1) : ℝ) : ℂ) *
      ((S : ℂ) * coef * (JJ r : ℂ))) • v) =
      (((r ^ (m + k) * f₀ r * JJ r : ℝ) : ℂ) * ((S : ℂ) * coef)) • v := fun r => by
    rw [← Complex.coe_smul, smul_smul, show m + k = (m - 1) + (k + 1) by omega, pow_add]
    push_cast
    ring_nf
  simp_rw [e2]
  rw [integral_smul_const, bgSphereConst, ← Complex.coe_smul, smul_smul, integral_mul_const,
    integral_complex_ofReal, ← hSdef, hvdef, cliffordC_realize_polynomialPosition]
  congr 1
  generalize (∫ r in Ioi (0 : ℝ), r ^ (m + k) * f₀ r * JJ r) = I
  have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  push_cast
  field_simp

end CliffordAnalysis
