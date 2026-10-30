/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.InvariantDomain
public import CliffordAnalysis.GeneralizedTaylor.SphereSupBound
public import CliffordAnalysis.Polyaxial.Expansion
public import Mathlib.Analysis.PSeries

/-!
# `f = ∑_k f_k` on the invariant domain

For `ℝ^{a+b} = ℝ^a × ℝ^b` and `f` monogenic on an open `Ω` whose spheres `{(|x|ω, y)}` stay in
it: `f = ∑_k f_k` at every point of `Ω` ([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]). On every
sphere `{(ρω, y)}` of `Ω` the representatives of `D(k) f(ρ ·, y)` are bounded by
`c (k + 1)^a ‖D(k) f(ρ ·, y)‖` (`norm_apply_le_of_mem_xSphereDegreeC`) and `‖D(k) f(ρ ·, y)‖`
decays faster than every power of `k` (`exists_norm_sphereGeneralizedTaylorFunction_mul_le`), so
the series converges uniformly on the sphere, to `f(ρ ·, y)` since it does in `L₂`.

* `norm_le_div_pow_of_decay` — the arithmetic of the decay.
* `norm_xSphereDegreeRep_le` — the representatives are `O((k + 1)^{−2})` in `C(S^{a−1})`.
* `hasSum_xSphereDegreeRep` — **`f(ρ ·, y) = ∑_k f_k(ρ ·, y)` uniformly on every sphere of `Ω`**,
  `ρ > 0`, for `f` with `C^∞` coordinates.
* `hasSum_offAxisGeneralizedTaylorFunction` — **`f = ∑_k f_k` at every point of `Ω` off the
  axis**.
* `hasSum_generalizedTaylorFunctionDomain_of_mem` — **`f = ∑_k f_k` at every point of `Ω`**, for
  `f` monogenic, with the one `f_k` of `GeneralizedTaylor/InvariantDomain.lean`.

## Deviations from the source

The convergence here is pointwise on `Ω` and uniform on every sphere `{(ρω, y)}` of `Ω`; the
locally uniform convergence on `Ω` is
`tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionDomain_of_mem`
(`GeneralizedTaylor/DomainUniform.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- `‖D(k) u‖ ≤ C/(k + 1)^{2s}` from the decay `‖D(k) u‖ (k (k + a − 1))^s ≤ C`. -/
theorem norm_le_div_pow_of_decay {k s : ℕ} (ha : 0 < a) {x C u : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u)
    (hC : x * ((k : ℝ) * (k + a - 1)) ^ s ≤ C) :
    x ≤ max (4 ^ s * C) u / ((k : ℝ) + 1) ^ (2 * s) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (by positivity)]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [CharP.cast_eq_zero, zero_add, one_pow, mul_one]
    exact hxu.trans (le_max_right _ _)
  · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hb : ((k : ℝ) + 1) ^ 2 ≤ 4 * ((k : ℝ) * (k + a - 1)) := by nlinarith
    have hb' : ((k : ℝ) + 1) ^ (2 * s) ≤ 4 ^ s * ((k : ℝ) * (k + a - 1)) ^ s := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hb s
    calc x * ((k : ℝ) + 1) ^ (2 * s) ≤ x * (4 ^ s * ((k : ℝ) * (k + a - 1)) ^ s) :=
          mul_le_mul_of_nonneg_left hb' hx
      _ = 4 ^ s * (x * ((k : ℝ) * (k + a - 1)) ^ s) := by ring
      _ ≤ 4 ^ s * C := mul_le_mul_of_nonneg_left hC (by positivity)
      _ ≤ _ := le_max_left _ _

/-- The representatives of `D(k) u` from the decay `‖D(k) u‖ (k (k + a − 1))^{a+1} ≤ C`:
`‖R_k‖ ≤ (2 · 2^a/√σ_a) max (4^{a+1} C) ‖u‖/(k + 1)²` in `C(S^{a−1})`. -/
theorem norm_xSphereDegreeRep_le (ha : 0 < a) (hb : 0 < b) (u : XSphereL2 a b) {C : ℝ}
    (hC : ∀ k : ℕ, ‖xSphereDegreeProjection k u‖ * ((k : ℝ) * (k + a - 1)) ^ (a + 1) ≤ C)
    (k : ℕ) :
    ‖xSphereDegreeRep ha hb k u‖ ≤
      (2 * 2 ^ a / Real.sqrt ((sphereMeasure a).real Set.univ) *
        max (4 ^ (a + 1) * C) ‖u‖) / ((k : ℝ) + 1) ^ 2 := by
  set σa := Real.sqrt ((sphereMeasure a).real Set.univ) with hσa
  set C' := max (4 ^ (a + 1) * C) ‖u‖ with hC'
  have hD : ‖xSphereDegreeProjection k u‖ ≤ C' / ((k : ℝ) + 1) ^ (2 * (a + 1)) :=
    norm_le_div_pow_of_decay ha (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) (hC k)
  have hσpos : 0 ≤ σa := Real.sqrt_nonneg _
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun ω => ?_
  have h1 := norm_apply_le_of_mem_xSphereDegreeC ha hb (xSphereDegreeRep_mem ha hb k u) ω
  rw [xSphereContinuousL2_xSphereDegreeRep] at h1
  have hpi : ‖xSphereDegreeRep ha hb k u ω‖ ≤
      ‖cliffordCoordinatesEuclideanEquiv (a + b) (xSphereDegreeRep ha hb k u ω)‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun S => ?_
    simpa [cliffordCoordinatesEuclideanEquiv] using
      PiLp.norm_apply_le (cliffordCoordinatesEuclideanEquiv (a + b)
        (xSphereDegreeRep ha hb k u ω)) S
  have hc1 := sphericalHarmonicSupConst_le ha k
  have hc2 := sphericalHarmonicSupConst_le ha (k + 1)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpow : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by push_cast; linarith
  have hpow' : (((k + 1 : ℕ) : ℝ) + 1) ^ a ≤ 2 ^ a * ((k : ℝ) + 1) ^ a := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpow a
  have hsum : sphericalHarmonicSupConst a k + sphericalHarmonicSupConst a (k + 1) ≤
      2 * 2 ^ a * ((k : ℝ) + 1) ^ a / σa := by
    have h1' : ((k : ℝ) + 1) ^ a ≤ 2 ^ a * ((k : ℝ) + 1) ^ a :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    calc _ ≤ ((k : ℝ) + 1) ^ a / σa + (((k + 1 : ℕ) : ℝ) + 1) ^ a / σa := add_le_add hc1 hc2
      _ ≤ 2 ^ a * ((k : ℝ) + 1) ^ a / σa + 2 ^ a * ((k : ℝ) + 1) ^ a / σa :=
        add_le_add (div_le_div_of_nonneg_right h1' hσpos)
          (div_le_div_of_nonneg_right hpow' hσpos)
      _ = _ := by ring
  have hC'0 : 0 ≤ C' := (norm_nonneg u).trans (le_max_right _ _)
  calc ‖xSphereDegreeRep ha hb k u ω‖
      ≤ (sphericalHarmonicSupConst a k + sphericalHarmonicSupConst a (k + 1)) *
          ‖xSphereDegreeProjection k u‖ := hpi.trans h1
    _ ≤ (2 * 2 ^ a * ((k : ℝ) + 1) ^ a / σa) * (C' / ((k : ℝ) + 1) ^ (2 * (a + 1))) :=
        mul_le_mul hsum hD (norm_nonneg _) (by positivity)
    _ = (2 * 2 ^ a / σa * C') / ((k : ℝ) + 1) ^ 2 * (1 / ((k : ℝ) + 1) ^ a) := by
        field_simp
        ring
    _ ≤ (2 * 2 ^ a / σa * C') / ((k : ℝ) + 1) ^ 2 := by
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by linarith)

/-- **`f = ∑_k f_k` uniformly on every sphere `{(ρω, y)}` of `Ω`**, `ρ > 0` ([DSS92, II.5.2,
Theorem 5.2.2 (i), p. 269]): for `f` with `C^∞` coordinates on an open `Ω`, the representatives
of `D(k) f(ρ ·, y)` sum to `f(ρ ·, y)` in `C(S^{a−1})`: they are bounded by
`c (k + 1)^a ‖D(k) f(ρ ·, y)‖` (`norm_apply_le_of_mem_xSphereDegreeC`), which decays faster than
every power of `k` (`exists_norm_sphereGeneralizedTaylorFunction_mul_le`). -/
theorem hasSum_xSphereDegreeRep (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f) Ω) {ρ : ℝ} (hρ : 0 < ρ)
    {y : EuclideanPoint b} (hS : (ρ, y) ∈ xSphereParams a Ω) :
    HasSum (fun k => xSphereDegreeRep ha hb k (xSphereFunctionL2 f ρ y))
      ⟨fun ω => 𝔈 (f (xSpherePoint ρ y ω)),
        hf.continuousOn.comp_continuous (continuous_xSpherePoint ρ y) hS⟩ := by
  set u := xSphereFunctionL2 f ρ y with hu
  set σa := Real.sqrt ((sphereMeasure a).real Set.univ) with hσa
  obtain ⟨C, hC⟩ := exists_norm_sphereGeneralizedTaylorFunction_mul_le ha hb hΩ hf hρ.ne' hS
    (a + 1)
  set C' := max (4 ^ (a + 1) * C) ‖u‖ with hC'
  -- the sup norms of the representatives
  have hrep : ∀ k, ‖xSphereDegreeRep ha hb k u‖ ≤
      (2 * 2 ^ a / σa * C') / ((k : ℝ) + 1) ^ 2 := fun k => by
    refine norm_xSphereDegreeRep_le ha hb u (fun k => ?_) k
    have h := hC k
    rwa [sphereGeneralizedTaylorFunction_eq_xSphereDegreeProjection ha hb f k hρ.ne' y] at h
  have hsummable : Summable fun k : ℕ => (2 * 2 ^ a / σa * C') / ((k : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine (h.mul_left (2 * 2 ^ a / σa * C')).congr fun k => ?_
    push_cast
    ring
  obtain ⟨S, hS'⟩ := Summable.of_norm_bounded hsummable hrep
  -- identify the sum
  have hcf : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint ρ y ω)) :=
    hf.continuousOn.comp_continuous (continuous_xSpherePoint ρ y) hS
  have hL2 := hS'.map (xSphereContinuousL2 a b) (xSphereContinuousL2 a b).continuous
  simp only [Function.comp_def, xSphereContinuousL2_xSphereDegreeRep] at hL2
  have hu' := hasSum_xSphereDegreeProjection ha hb u
  have hSu : S = ⟨_, hcf⟩ := by
    apply xSphereContinuousL2_injective
    rw [hL2.unique hu', hu, xSphereFunctionL2_of_continuous hcf]
  rw [← hSu]
  exact hS'

/-- **`f = ∑_k f_k` off the axis** ([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]): for `f` with
`C^∞` coordinates on an open `Ω` whose spheres `{(|x|ω, y)}` stay in it, `f(z) = ∑_k f_k(z)` at
every point `z` of `Ω` with `x ≠ 0`, in coordinates. -/
theorem hasSum_offAxisGeneralizedTaylorFunction (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f) Ω)
    (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
    {z : EuclideanPoint (a + b)} (hz : z ∈ Ω) (hx : ‖axialXPart z‖ ≠ 0) :
    HasSum (fun k => cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k) z)
      (cliffordCoordinates f z) := by
  have hρ : 0 < ‖axialXPart z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  have h := hasSum_xSphereDegreeRep ha hb hΩ hf hρ (hsym z hz)
  have hz' := xSpherePoint_axialXPart hx
  set ω₀ : unitSphere a := ⟨‖axialXPart z‖⁻¹ • axialXPart z, mem_sphere_zero_iff_norm.2
    (norm_inv_smul_axialXPart hx)⟩ with hω₀
  have hev := h.map (ContinuousMap.evalCLM ℝ ω₀) (ContinuousMap.evalCLM ℝ ω₀).continuous
  simp only [Function.comp_def, ContinuousMap.evalCLM_apply] at hev
  rw [← hz']
  refine hev.congr_fun fun k => ?_
  simp only [cliffordCoordinates_apply]
  rw [offAxisGeneralizedTaylorFunction_xSpherePoint ha hb f k hρ]
  rfl

section Domain

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
  (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
include ha hb hΩ hf hD hsym

/-- **`f = ∑_k f_k` at every point of `Ω`** ([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]): for `f`
monogenic on an open `Ω` whose spheres `{(|x|ω, y)}` stay in it, pointwise, in coordinates; on the
axis region by the axis balls, off the axis by the decay of `D(k)` on the spheres. -/
theorem hasSum_generalizedTaylorFunctionDomain_of_mem {z : EuclideanPoint (a + b)} (hz : z ∈ Ω) :
    HasSum (fun k => cliffordCoordinates (generalizedTaylorFunctionDomain ha hb Ω f k) z)
      (cliffordCoordinates f z) := by
  rcases mem_axisBallRegion_or_offAxis hΩ hz with h | h
  · have hs := hasSum_generalizedTaylorFunctionDomain ha hb hΩ hf hD h
    simpa [cliffordCoordinatesL2] using hs
  · have hf' := contDiffOn_cliffordCoordinates_of_monogenic (by omega) hΩ hf hD
    refine (hasSum_offAxisGeneralizedTaylorFunction ha hb hΩ hf' hsym hz h).congr_fun fun k => ?_
    simp only [cliffordCoordinates_apply]
    rw [generalizedTaylorFunctionDomain_eq_offAxis ha hb hΩ hf hD k h]

end Domain

end CliffordAnalysis
