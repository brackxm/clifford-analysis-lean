/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.MultivectorDirac
public import CliffordAnalysis.FunctionTheory.SpinorFormsOpen
public import ClassicalAnalysis.Forms.ContractiblePoincare
public import ClassicalAnalysis.Forms.HomogeneousExpansion

/-!
# The Poincaré and dual Poincaré lemmata for multi-vector functions and forms

[BDS05, §5].  On `𝓔(Ω)` (`multivectorOnZero`, `Ω ⊆ ℝ^{m+1}` open) with `∂^+ = d`, `∂^− = d*` of
`multivectorCalculus`:

* `exists_neg_laplacian_eq` — `Δ` maps `𝓔_r(Ω)` onto itself (the library's solution of Poisson's
  equation on an open set, `m ≥ 1`, followed by `[·]_r`);
* `exists_helmholtz` — **Proposition 5.2**, the Helmholtz decomposition
  `F_r = ∂^−A_{r+1} + ∂^+B_{r−1}`, `∂^+A_{r+1} = 0`, `∂^−B_{r−1} = 0`;
* `exists_d_eq_of_d_eq_zero`, `exists_dStar_eq_of_dStar_eq_zero` — the classical Poincaré and dual
  Poincaré lemmata on an open `Ω` star-shaped about `0`, with the homotopies
  `F ↦ (−x ·) J_{2r−1}F` and `F ↦ (−x ∧) J_{2(m+1−r)−1}F`, `J_p F(x) = ∫₀¹ 2uᵖ F(u²x) du`
  (`mvRayIntegral`), from Corollaries 4.4 (ii) and 4.8 (ii);
* `exists_d_eq_of_d_eq_zero_of_contractible`, `exists_dStar_eq_of_dStar_eq_zero_of_contractible` —
  the same on an open `Ω` smoothly contractible to a point, by the homotopy operator of
  `exists_d_eq_of_d_eq_zero_of_isSmoothlyContractible` through `formMultivectorEquiv`, and for the
  dual lemma the Hodge star `F ↦ F e_M` exchanging `∂^+` and `∂^−` (`d_mvMulPseudoscalar`);
* `exists_d_eq_dStar_eq_zero`, `exists_dStar_eq_d_eq_zero` — **Lemmas 5.4 and 5.6** (refined);
* `exists_dStar_d_eq`, `exists_d_dStar_eq`, `exists_modLaplacian_eq` — **Corollary 5.7**;
* `monogenic_tfae` — **Theorem 5.9**; `ker_hodgeDirac_eq_image_d`, `…_dStar` — Remark 5.10 (i).

The same for smooth forms through `formMultivectorEquiv`, `D = d + d*` for `∂`: Proposition 5.1,
Lemmas 5.3 and 5.5, Theorem 5.8, Remark 5.10 (`form_exists_helmholtz`, …, `form_harmonic_tfae`,
`form_ker_hodgeDirac_eq`).  And [BDS05, §6]: `d_eulerContract_mvRayIntegral`, the homotopy formula
`∂^+((−x ·)J_{2r−1}F) = F`; `formRayIntegral` — `𝓛_E^{−1}ω = ∫₀¹ t^{r−1}ω(tx) dt`;
`form_homogeneous_expansion_poincare` — a closed form, the locally uniform sum of its homogeneous
expansion `∑ₖ ω_k^r`, is `d(E⌋𝓛_E^{−1}ω)` with `𝓛_E^{−1}ω = ∑ₖ (k + r)^{−1}ω_k^r`;
`form_analytic_poincare` — the same for a closed form whose coefficients have power series at `0`
on `B(0, R)`, the expansion being `taylorForm`; `form_analyticAt_poincare` — a closed form
real-analytic at `0` is `d(E⌋𝓛_E^{−1}ω)` on some ball `B(0, ρ)`.

## Deviations from the source

"Contractible" is read as smoothly contractible (`IsSmoothlyContractible`): a contraction
`H : ℝ × ℝ^{m+1} → ℝ^{m+1}` that is `C^∞` on an open set containing `[0, 1] × Ω`.  §5's results
(Lemmas 5.3–5.6, Corollary 5.7, Theorems 5.8–5.9, Remark 5.10) are stated for such `Ω`; star-shaped
sets are a special case (`isSmoothlyContractible_of_starConvex`), where the explicit homotopies
above apply.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ} {Ω : Set (EuclideanPoint (m + 1))}

local notation "𝔼" => multivectorOnZero Ω
local notation "⇑ᵥ" G => ((G : multivectorOnZero Ω) : EuclideanPoint (m + 1) →
  EuclideanCliffordAlgebra (m + 1))

/-! ## The ray integral on `𝓔(Ω)` -/

section Ray

variable (hΩo : IsOpen Ω) (hΩs : StarConvex ℝ 0 Ω)
include hΩo hΩs

/-- **The ray integral `J_p F(x) = ∫₀¹ 2uᵖ F(u²x) du` on `𝓔(Ω)`**, `Ω` star-shaped about `0`. -/
def mvRayIntegral (p : ℕ) : Module.End ℝ 𝔼 where
  toFun F := ⟨Ω.indicator (rayIntegral p (⇑ᵥ F)),
    indicator_mem_multivectorOnZero ((MultivectorOnZero.smooth F).rayIntegral hΩo hΩs p)⟩
  map_add' F G := by
    refine multivectorOnZero_ext fun x hx => ?_
    change Ω.indicator (rayIntegral p (fun y => (⇑ᵥ F) y + (⇑ᵥ G) y)) x =
      Ω.indicator (rayIntegral p (⇑ᵥ F)) x + Ω.indicator (rayIntegral p (⇑ᵥ G)) x
    rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
    have h := rayIntegral_smul_add hΩs ((MultivectorOnZero.smooth F).continuousOn) ((MultivectorOnZero.smooth G).continuousOn) 1 p hx
    simpa using h
  map_smul' c F := by
    refine multivectorOnZero_ext fun x hx => ?_
    change Ω.indicator (rayIntegral p (fun y => c • (⇑ᵥ F) y)) x =
      c • Ω.indicator (rayIntegral p (⇑ᵥ F)) x
    rw [indicator_of_mem hx, indicator_of_mem hx]
    exact rayIntegral_const_smul c p _ x

theorem mvRayIntegral_apply_of_mem (p : ℕ) (F : 𝔼) {x : EuclideanPoint (m + 1)} (hx : x ∈ Ω) :
    (⇑ᵥ (mvRayIntegral hΩo hΩs p F)) x = rayIntegral p (⇑ᵥ F) x := by
  simp [mvRayIntegral, indicator_of_mem hx]

/-- `J_p` commutes with the pointwise linear maps. -/
theorem mvPointwise_mul_mvRayIntegral
    (L : EuclideanCliffordAlgebra (m + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (m + 1)) (p : ℕ) :
    mvPointwise L * mvRayIntegral hΩo hΩs p = mvRayIntegral hΩo hΩs p * mvPointwise L := by
  refine LinearMap.ext fun F => multivectorOnZero_ext fun x hx => ?_
  simp only [Module.End.mul_apply, mvPointwise_apply, mvRayIntegral_apply_of_mem hΩo hΩs _ _ hx]
  exact (rayIntegral_comp_linearMap hΩs L ((MultivectorOnZero.smooth F).continuousOn) p hx).symm

/-- **`∂ⱼ J_p = J_{p+2} ∂ⱼ`**. -/
theorem mvPartial_mul_mvRayIntegral (j : Fin (m + 1)) (p : ℕ) :
    mvPartial Ω hΩo j * mvRayIntegral hΩo hΩs p =
      mvRayIntegral hΩo hΩs (p + 2) * mvPartial Ω hΩo j := by
  refine LinearMap.ext fun F => multivectorOnZero_ext fun x hx => ?_
  simp only [Module.End.mul_apply, mvPartial_apply_of_mem hΩo _ _ hx,
    mvRayIntegral_apply_of_mem hΩo hΩs _ _ hx]
  have hloc : (⇑ᵥ (mvRayIntegral hΩo hΩs p F)) =ᶠ[𝓝 x] rayIntegral p (⇑ᵥ F) :=
    Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy => mvRayIntegral_apply_of_mem hΩo hΩs p F hy
  rw [smoothPartial_congr_of_eventuallyEq j hloc,
    smoothPartial_rayIntegral hΩo hΩs (MultivectorOnZero.smooth F) p j hx]
  exact rayIntegral_eqOn_of_eqOn hΩs (fun y hy => (mvPartial_apply_of_mem hΩo j F hy).symm) _ hx

/-- **`∂^+ J_p = J_{p+2} ∂^+`**. -/
theorem d_mul_mvRayIntegral (p : ℕ) :
    (multivectorCalculus hΩo).d * mvRayIntegral hΩo hΩs p =
      mvRayIntegral hΩo hΩs (p + 2) * (multivectorCalculus hΩo).d := by
  rw [FormCalculus.d, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [multivectorCalculus_W, multivectorCalculus_D, mul_assoc, mvPartial_mul_mvRayIntegral hΩo hΩs,
    ← mul_assoc, mvWedge, mvPointwise_mul_mvRayIntegral hΩo hΩs, mul_assoc]

/-- **`∂^− J_p = J_{p+2} ∂^−`**. -/
theorem dStar_mul_mvRayIntegral (p : ℕ) :
    (multivectorCalculus hΩo).dStar * mvRayIntegral hΩo hΩs p =
      mvRayIntegral hΩo hΩs (p + 2) * (multivectorCalculus hΩo).dStar := by
  have h : ∀ j, mvInner Ω j * mvPartial Ω hΩo j * mvRayIntegral hΩo hΩs p =
      mvRayIntegral hΩo hΩs (p + 2) * (mvInner Ω j * mvPartial Ω hΩo j) := fun j => by
    rw [mul_assoc, mvPartial_mul_mvRayIntegral hΩo hΩs, ← mul_assoc, mvInner,
      mvPointwise_mul_mvRayIntegral hΩo hΩs, mul_assoc]
  refine LinearMap.ext fun F => ?_
  simp only [FormCalculus.dStar, multivectorCalculus_C, multivectorCalculus_D, Module.End.mul_apply,
    LinearMap.neg_apply, LinearMap.sum_apply, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have := LinearMap.congr_fun (h j) F
  simp only [Module.End.mul_apply] at this
  rw [this]

/-- `J_p` preserves the grade. -/
theorem IsMultivectorGrade.mvRayIntegral {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) (p : ℕ) :
    IsMultivectorGrade r (mvRayIntegral hΩo hΩs p F) := by
  have h := congrArg (fun T : Module.End ℝ 𝔼 => T F) (mvPointwise_mul_mvRayIntegral hΩo hΩs
    (gradeProj (m + 1) r) p)
  simp only [Module.End.mul_apply, mvPointwise_gradeProj_of_grade hF] at h
  rw [← h]
  exact isMultivectorGrade_mvPointwise_gradeProj r _

/-- **`(E + s) J_{2s−1} F = F`** for `s ≥ 1`. -/
theorem euler_add_mvRayIntegral {s : ℕ} (hs : 1 ≤ s) (F : 𝔼) :
    (multivectorCalculus hΩo).euler (mvRayIntegral hΩo hΩs (2 * s - 1) F) +
      (s : ℝ) • mvRayIntegral hΩo hΩs (2 * s - 1) F = F := by
  refine multivectorOnZero_ext fun x hx => ?_
  rw [Submodule.coe_add, Pi.add_apply, SetLike.val_smul, Pi.smul_apply,
    multivectorCalculus_euler_apply hΩo _ hx, mvRayIntegral_apply_of_mem hΩo hΩs _ _ hx]
  have hloc : (⇑ᵥ (mvRayIntegral hΩo hΩs (2 * s - 1) F)) =ᶠ[𝓝 x] rayIntegral (2 * s - 1) (⇑ᵥ F) :=
    Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy => mvRayIntegral_apply_of_mem hΩo hΩs _ F hy
  rw [smoothEuler_congr_of_eventuallyEq hloc]
  have h := smul_rayIntegral_add_smoothEuler hΩo hΩs (MultivectorOnZero.smooth F) (2 * s - 1) hx
  rw [show (((2 * s - 1 : ℕ) : ℝ) + 1) / 2 = s by rw [Nat.cast_sub (by omega)]; push_cast; ring] at h
  exact (add_comm _ _).trans h

/-- **The homotopy formula** for a closed `r`-vector function, `r ≥ 1`:
`∂^+((−x ·) J_{2r−1} F) = F`. -/
theorem d_eulerContract_mvRayIntegral {r : ℕ} (hr : 1 ≤ r) {F : 𝔼} (hF : IsMultivectorGrade r F)
    (hdF : (multivectorCalculus hΩo).d F = 0) :
    (multivectorCalculus hΩo).d ((multivectorCalculus hΩo).eulerContract
      (mvRayIntegral hΩo hΩs (2 * r - 1) F)) = F := by
  let H := mvRayIntegral hΩo hΩs (2 * r - 1) F
  have hH : IsMultivectorGrade r H := hF.mvRayIntegral hΩo hΩs _
  have hdH : (multivectorCalculus hΩo).d H = 0 := by
    have h := congrArg (fun T : Module.End ℝ 𝔼 => T F) (d_mul_mvRayIntegral hΩo hΩs (2 * r - 1))
    simp only [Module.End.mul_apply, hdF, map_zero] at h
    exact h
  have hL := congrArg (fun T : Module.End ℝ 𝔼 => T H) (multivectorCalculus hΩo).lieEuler_eq
  simp only [FormCalculus.lieEuler, LinearMap.add_apply, Module.End.mul_apply, hdH, map_zero,
    zero_add, multivectorCalculus_degreeOp_of_grade hΩo hH] at hL
  rw [hL]
  exact euler_add_mvRayIntegral hΩo hΩs hr F

/-- **The Poincaré lemma for multi-vector functions** on a star-shaped open set: a closed
`r`-vector function, `r ≥ 1`, is `∂^+` of the `(r − 1)`-vector function `(−x ·) J_{2r−1} F`. -/
theorem exists_d_eq_of_d_eq_zero {r : ℕ} (hr : 1 ≤ r) {F : 𝔼} (hF : IsMultivectorGrade r F)
    (hdF : (multivectorCalculus hΩo).d F = 0) :
    ∃ G : 𝔼, IsMultivectorGrade (r - 1) G ∧ (multivectorCalculus hΩo).d G = F := by
  have hH : IsMultivectorGrade r (mvRayIntegral hΩo hΩs (2 * r - 1) F) := hF.mvRayIntegral hΩo hΩs _
  refine ⟨(multivectorCalculus hΩo).eulerContract (mvRayIntegral hΩo hΩs (2 * r - 1) F),
    fun x => ?_, d_eulerContract_mvRayIntegral hΩo hΩs hr hF hdF⟩
  rw [multivectorCalculus_eulerContract_apply]
  exact Submodule.neg_mem _ (vectorInner_mem_euclideanGrade _ (hH x))

/-- **The dual Poincaré lemma for multi-vector functions** on a star-shaped open set: a co-closed
`r`-vector function, `r < m + 1`, is `∂^−` of the `(r + 1)`-vector function
`(−x ∧) J_{2(m+1−r)−1} F`. -/
theorem exists_dStar_eq_of_dStar_eq_zero {r : ℕ} (hr : r < m + 1) {F : 𝔼}
    (hF : IsMultivectorGrade r F) (hdF : (multivectorCalculus hΩo).dStar F = 0) :
    ∃ G : 𝔼, IsMultivectorGrade (r + 1) G ∧ (multivectorCalculus hΩo).dStar G = F := by
  let H := mvRayIntegral hΩo hΩs (2 * (m + 1 - r) - 1) F
  have hH : IsMultivectorGrade r H := hF.mvRayIntegral hΩo hΩs _
  refine ⟨(multivectorCalculus hΩo).eulerInflate H, fun x => ?_, ?_⟩
  · rw [multivectorCalculus_eulerInflate_apply]
    exact Submodule.neg_mem _ (vectorOuter_mem_euclideanGrade _ (hH x))
  · have hdH : (multivectorCalculus hΩo).dStar H = 0 := by
      have h := congrArg (fun T : Module.End ℝ 𝔼 => T F)
        (dStar_mul_mvRayIntegral hΩo hΩs (2 * (m + 1 - r) - 1))
      simp only [Module.End.mul_apply, hdF, map_zero] at h
      exact h
    have hL := congrArg (fun T : Module.End ℝ 𝔼 => T H) (multivectorCalculus hΩo).lieEulerStar_eq
    simp only [FormCalculus.lieEulerStar, LinearMap.add_apply, Module.End.mul_apply, hdH, map_zero,
      zero_add, multivectorCalculus_codegreeOp_of_grade hΩo hH] at hL
    rw [hL, show ((m + 1 : ℕ) : ℝ) - r = ((m + 1 - r : ℕ) : ℝ) by rw [Nat.cast_sub hr.le]]
    exact euler_add_mvRayIntegral hΩo hΩs (by omega) F

end Ray

/-! ## The Poincaré lemmata on a smoothly contractible open set -/

section Contractible

variable (hΩo : IsOpen Ω) (hΩc : IsSmoothlyContractible Ω)

include hΩc in
/-- **The Poincaré lemma for multi-vector functions** on a smoothly contractible open set: a closed
`r`-vector function, `r ≥ 1`, is `∂^+` of an `(r − 1)`-vector function.  The homotopy operator of
`exists_d_eq_of_d_eq_zero_of_isSmoothlyContractible` through `formMultivectorEquiv`. -/
theorem exists_d_eq_of_d_eq_zero_of_contractible {r : ℕ} (hr : 1 ≤ r) {F : 𝔼}
    (hF : IsMultivectorGrade r F) (hdF : (multivectorCalculus hΩo).d F = 0) :
    ∃ G : 𝔼, IsMultivectorGrade (r - 1) G ∧ (multivectorCalculus hΩo).d G = F := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  set w := (formMultivectorEquiv Ω).symm F
  have hw : IsFormDegree (s + 1) w := (isMultivectorGrade_iff_isFormDegree F).1 hF
  have hdw : (smoothFormCalculus hΩo).d w = 0 := by
    rw [form_d_eq_zero_iff hΩo, LinearEquiv.apply_symm_apply, hdF]
  obtain ⟨v, hv, hdv⟩ := exists_d_eq_of_d_eq_zero_of_isSmoothlyContractible hΩo hΩc hw hdw
  refine ⟨formMultivectorEquiv Ω v, by
    simpa using (isMultivectorGrade_formMultivectorEquiv_iff v).2 hv, ?_⟩
  rw [← formMultivectorEquiv_d, hdv, LinearEquiv.apply_symm_apply]

include hΩc in
/-- **The dual Poincaré lemma for multi-vector functions** on a smoothly contractible open set: a
co-closed `r`-vector function, `r < m + 1`, is `∂^−` of an `(r + 1)`-vector function.  By the
Hodge star `F ↦ F e_M`, which exchanges `∂^+` and `∂^−` (`d_mvMulPseudoscalar`), as in [BDS05,
proof of Lemma 5.6, p. 24]. -/
theorem exists_dStar_eq_of_dStar_eq_zero_of_contractible {r : ℕ} (hr : r < m + 1) {F : 𝔼}
    (hF : IsMultivectorGrade r F) (hdF : (multivectorCalculus hΩo).dStar F = 0) :
    ∃ G : 𝔼, IsMultivectorGrade (r + 1) G ∧ (multivectorCalculus hΩo).dStar G = F := by
  set ε := euclideanMonomialSign (Finset.univ : Finset (Fin (m + 1))) Finset.univ
  have hF' := isMultivectorGrade_mvMulPseudoscalar hF
  have hdF' : (multivectorCalculus hΩo).d (mvMulPseudoscalar Ω F) = 0 := by
    rw [d_mvMulPseudoscalar, hdF, map_zero]
  obtain ⟨G, hG, hGF⟩ :=
    exists_d_eq_of_d_eq_zero_of_contractible hΩo hΩc (by omega) hF' hdF'
  refine ⟨ε • mvMulPseudoscalar Ω G, ?_, ?_⟩
  · have := (isMultivectorGrade_mvMulPseudoscalar hG).smul ε
    rwa [show m + 1 - (m + 1 - r - 1) = r + 1 by omega] at this
  · rw [map_smul, dStar_mvMulPseudoscalar, hGF, mvMulPseudoscalar_mvMulPseudoscalar, smul_smul,
      euclideanMonomialSign_mul_self, one_smul]

end Contractible

/-! ## Poisson's equation and the Helmholtz decomposition -/

theorem mvPointwise_commute_laplacian (hΩ : IsOpen Ω)
    (L : EuclideanCliffordAlgebra (m + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (m + 1)) :
    mvPointwise L * (multivectorCalculus hΩ).laplacian =
      (multivectorCalculus hΩ).laplacian * mvPointwise L := by
  simp only [WeylSystem.laplacian, multivectorCalculus_D, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mvPartial_mul_mvPointwise, mul_assoc, ← mvPartial_mul_mvPointwise, mul_assoc]

/-- **`Δ` maps `𝓔_r(Ω)` onto itself** (`m ≥ 1`): for `F ∈ 𝓔_r(Ω)` there is `G ∈ 𝓔_r(Ω)` with
`−ΔG = F`. -/
theorem exists_neg_laplacian_eq (hm : 1 ≤ m) (hΩ : IsOpen Ω) {r : ℕ} {F : 𝔼}
    (hF : IsMultivectorGrade r F) :
    ∃ G : 𝔼, IsMultivectorGrade r G ∧ -(multivectorCalculus hΩ).laplacian G = F := by
  obtain ⟨u, hu, hΔu⟩ := exists_smoothLaplacian_eqOn_of_cliffordSmoothOn (by omega) hΩ
    ((MultivectorOnZero.smooth F).comp_linearMap (-LinearMap.id))
  set G₀ : 𝔼 := ⟨Ω.indicator u, indicator_mem_multivectorOnZero hu⟩
  have hG₀ : -(multivectorCalculus hΩ).laplacian G₀ = F := by
    refine multivectorOnZero_ext fun x hx => ?_
    rw [Submodule.coe_neg, Pi.neg_apply, multivectorCalculus_laplacian_apply hΩ _ hx]
    have hloc : (⇑ᵥ G₀) =ᶠ[𝓝 x] u :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => indicator_of_mem hy u
    rw [smoothLaplacian_congr_of_eventuallyEq hloc, hΔu hx]
    simp
  refine ⟨mvPointwise (gradeProj (m + 1) r) G₀, isMultivectorGrade_mvPointwise_gradeProj r G₀, ?_⟩
  have h := congrArg (fun T : Module.End ℝ 𝔼 => T G₀) (mvPointwise_commute_laplacian hΩ
    (gradeProj (m + 1) r))
  simp only [Module.End.mul_apply] at h
  rw [← h, ← map_neg, hG₀, mvPointwise_gradeProj_of_grade hF]

/-- **Proposition 5.2, the Helmholtz decomposition**: `F_r = ∂^−A_{r+1} + ∂^+B_{r−1}` with
`∂^+A_{r+1} = 0`, `∂^−B_{r−1} = 0`, `A = ∂^+G`, `B = ∂^−G`, `−ΔG = F`. -/
theorem exists_helmholtz (hm : 1 ≤ m) (hΩ : IsOpen Ω) {r : ℕ} {F : 𝔼}
    (hF : IsMultivectorGrade r F) :
    ∃ A B : 𝔼, IsMultivectorGrade (r + 1) A ∧ IsMultivectorGrade (r - 1) B ∧
      (multivectorCalculus hΩ).d A = 0 ∧ (multivectorCalculus hΩ).dStar B = 0 ∧
      F = (multivectorCalculus hΩ).dStar A + (multivectorCalculus hΩ).d B := by
  obtain ⟨G, hG, hGF⟩ := exists_neg_laplacian_eq hm hΩ hF
  refine ⟨(multivectorCalculus hΩ).d G, (multivectorCalculus hΩ).dStar G, hG.d hΩ, hG.dStar hΩ, ?_, ?_, ?_⟩
  · rw [← Module.End.mul_apply, (multivectorCalculus hΩ).d_mul_d, LinearMap.zero_apply]
  · rw [← Module.End.mul_apply, (multivectorCalculus hΩ).dStar_mul_dStar, LinearMap.zero_apply]
  · rw [← hGF]
    have h := LinearMap.congr_fun (multivectorCalculus hΩ).d_mul_dStar_add_dStar_mul_d G
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.neg_apply] at h
    rw [← h]
    exact add_comm _ _

/-! ## The refined Poincaré lemmata -/

section Refined

variable (hm : 1 ≤ m) (hΩo : IsOpen Ω) (hΩc : IsSmoothlyContractible Ω)

local notation "𝕊" => multivectorCalculus hΩo

/-- `∂^+∂^−` keeps the grade. -/
theorem IsMultivectorGrade.d_dStar {s : ℕ} {F : 𝔼} (hF : IsMultivectorGrade s F) :
    IsMultivectorGrade s ((𝕊).d ((𝕊).dStar F)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [hF.dStar_zero hΩo, map_zero]
    exact IsMultivectorGrade.zero 0
  · have := (hF.dStar hΩo).d hΩo
    rwa [Nat.sub_add_cancel hs] at this

/-- `∂^−∂^+` keeps the grade. -/
theorem IsMultivectorGrade.dStar_d {s : ℕ} {F : 𝔼} (hF : IsMultivectorGrade s F) :
    IsMultivectorGrade s ((𝕊).dStar ((𝕊).d F)) := by
  have := (hF.d hΩo).dStar hΩo
  rwa [Nat.add_sub_cancel] at this

theorem neg_laplacian_apply (G : 𝔼) :
    -(𝕊).laplacian G = (𝕊).d ((𝕊).dStar G) + (𝕊).dStar ((𝕊).d G) := by
  have h := LinearMap.congr_fun (𝕊).d_mul_dStar_add_dStar_mul_d G
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.neg_apply] at h
  exact h.symm

theorem modLaplacian_apply (G : 𝔼) :
    (𝕊).modLaplacian G = (𝕊).dStar ((𝕊).d G) - (𝕊).d ((𝕊).dStar G) := rfl

/-- `Δ̃` keeps the grade. -/
theorem IsMultivectorGrade.modLaplacian {s : ℕ} {F : 𝔼} (hF : IsMultivectorGrade s F) :
    IsMultivectorGrade s ((𝕊).modLaplacian F) := by
  rw [modLaplacian_apply]
  exact (hF.dStar_d hΩo).sub (hF.d_dStar hΩo)

theorem d_d_apply (G : 𝔼) : (𝕊).d ((𝕊).d G) = 0 := by
  rw [← Module.End.mul_apply, (𝕊).d_mul_d, LinearMap.zero_apply]

theorem dStar_dStar_apply (G : 𝔼) : (𝕊).dStar ((𝕊).dStar G) = 0 := by
  rw [← Module.End.mul_apply, (𝕊).dStar_mul_dStar, LinearMap.zero_apply]

include hm hΩc in
/-- **Lemma 5.4 (Poincaré)**: for `r ≥ 1` and `∂^+F_r = 0` there is `F_{r−1}` with `∂^−F_{r−1} = 0`
and `F_r = ∂^+F_{r−1}`. -/
theorem exists_d_eq_dStar_eq_zero {r : ℕ} (hr : 1 ≤ r) {F : 𝔼} (hF : IsMultivectorGrade r F)
    (hdF : (𝕊).d F = 0) :
    ∃ G : 𝔼, IsMultivectorGrade (r - 1) G ∧ (𝕊).dStar G = 0 ∧ (𝕊).d G = F := by
  obtain ⟨α, hα, hαF⟩ := exists_d_eq_of_d_eq_zero_of_contractible hΩo hΩc hr hF hdF
  obtain ⟨β, hβ, hβα⟩ := exists_neg_laplacian_eq hm hΩo hα
  refine ⟨α - (𝕊).d ((𝕊).dStar β), hα.sub (hβ.d_dStar hΩo), ?_, ?_⟩
  · have h1 : (𝕊).dStar α = (𝕊).dStar ((𝕊).d ((𝕊).dStar β)) := by
      rw [← hβα, neg_laplacian_apply, map_add, dStar_dStar_apply, add_zero]
    rw [map_sub, h1, sub_self]
  · rw [map_sub, d_d_apply, sub_zero, hαF]

include hm hΩc in
/-- **Lemma 5.6 (dual Poincaré)**: for `r < m + 1` and `∂^−F_r = 0` there is `F_{r+1}` with
`∂^+F_{r+1} = 0` and `F_r = ∂^−F_{r+1}`. -/
theorem exists_dStar_eq_d_eq_zero {r : ℕ} (hr : r < m + 1) {F : 𝔼} (hF : IsMultivectorGrade r F)
    (hdF : (𝕊).dStar F = 0) :
    ∃ G : 𝔼, IsMultivectorGrade (r + 1) G ∧ (𝕊).d G = 0 ∧ (𝕊).dStar G = F := by
  obtain ⟨α, hα, hαF⟩ := exists_dStar_eq_of_dStar_eq_zero_of_contractible hΩo hΩc hr hF hdF
  obtain ⟨β, hβ, hβα⟩ := exists_neg_laplacian_eq hm hΩo hα
  refine ⟨α - (𝕊).dStar ((𝕊).d β), hα.sub (hβ.dStar_d hΩo), ?_, ?_⟩
  · have hc := LinearMap.congr_fun (𝕊).d_mul_laplacian β
    simp only [Module.End.mul_apply] at hc
    have h1 : (𝕊).d ((𝕊).dStar ((𝕊).d β)) = -(𝕊).laplacian ((𝕊).d β) := by
      rw [neg_laplacian_apply, d_d_apply, map_zero, add_zero]
    have h2 : (𝕊).d α = (𝕊).d ((𝕊).dStar ((𝕊).d β)) := by rw [← hβα, map_neg, hc, h1]
    rw [map_sub, h2, sub_self]
  · rw [map_sub, dStar_dStar_apply, sub_zero, hαF]

include hm hΩc in
/-- **Corollary 5.7 (i)**: `∂^−∂^+` maps `ker^r ∂^−` onto itself, `r < m + 1`. -/
theorem exists_dStar_d_eq {r : ℕ} (hr : r < m + 1) {F : 𝔼} (hF : IsMultivectorGrade r F)
    (hdF : (𝕊).dStar F = 0) :
    ∃ G : 𝔼, IsMultivectorGrade r G ∧ (𝕊).dStar G = 0 ∧ (𝕊).dStar ((𝕊).d G) = F := by
  obtain ⟨F₁, hF₁, hdF₁, hF₁F⟩ := exists_dStar_eq_d_eq_zero hm hΩo hΩc hr hF hdF
  obtain ⟨G, hG, hdG, hGF₁⟩ := exists_d_eq_dStar_eq_zero hm hΩo hΩc (by omega) hF₁ hdF₁
  exact ⟨G, by simpa using hG, hdG, by rw [hGF₁, hF₁F]⟩

include hm hΩc in
/-- **Corollary 5.7 (ii)**: `∂^+∂^−` maps `ker^r ∂^+` onto itself, `r ≥ 1`. -/
theorem exists_d_dStar_eq {r : ℕ} (hr : 1 ≤ r) {F : 𝔼} (hF : IsMultivectorGrade r F)
    (hdF : (𝕊).d F = 0) :
    ∃ G : 𝔼, IsMultivectorGrade r G ∧ (𝕊).d G = 0 ∧ (𝕊).d ((𝕊).dStar G) = F := by
  by_cases hr' : r ≤ m + 1
  · obtain ⟨F₁, hF₁, hdF₁, hF₁F⟩ := exists_d_eq_dStar_eq_zero hm hΩo hΩc hr hF hdF
    obtain ⟨G, hG, hdG, hGF₁⟩ := exists_dStar_eq_d_eq_zero hm hΩo hΩc (by omega) hF₁ hdF₁
    exact ⟨G, by rwa [Nat.sub_add_cancel hr] at hG, hdG, by rw [hGF₁, hF₁F]⟩
  · exact ⟨0, IsMultivectorGrade.zero r, map_zero _, by
      rw [map_zero, map_zero, (hF.eq_zero (by omega))]⟩

include hm hΩc in
/-- **Corollary 5.7 (iii)**: `Δ̃ = ∂^−∂^+ − ∂^+∂^−` maps `𝓔_r(Ω)` onto itself. -/
theorem exists_modLaplacian_eq {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    ∃ G : 𝔼, IsMultivectorGrade r G ∧ (𝕊).modLaplacian G = F := by
  obtain ⟨H, hH, hHF⟩ := exists_neg_laplacian_eq hm hΩo hF
  -- `F = ∂^−A + ∂^+B` with `A = ∂^+H`, `B = ∂^−H`
  obtain ⟨G₁, hG₁, hdG₁, hG₁A⟩ : ∃ G₁ : 𝔼, IsMultivectorGrade r G₁ ∧ (𝕊).dStar G₁ = 0 ∧
      (𝕊).dStar ((𝕊).d G₁) = (𝕊).dStar ((𝕊).d H) := by
    by_cases hr : r < m + 1
    · exact exists_dStar_d_eq hm hΩo hΩc hr (hH.dStar_d hΩo) (dStar_dStar_apply hΩo _)
    · refine ⟨0, IsMultivectorGrade.zero r, map_zero _, ?_⟩
      simp [((hH.d hΩo).eq_zero (by omega))]
  obtain ⟨G₂, hG₂, hdG₂, hG₂B⟩ : ∃ G₂ : 𝔼, IsMultivectorGrade r G₂ ∧ (𝕊).d G₂ = 0 ∧
      (𝕊).d ((𝕊).dStar G₂) = -(𝕊).d ((𝕊).dStar H) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine ⟨0, IsMultivectorGrade.zero 0, map_zero _, ?_⟩
      simp [hH.dStar_zero hΩo]
    · exact exists_d_dStar_eq hm hΩo hΩc hr ((hH.d_dStar hΩo).neg) (by rw [map_neg, d_d_apply,
        neg_zero])
  refine ⟨G₁ + G₂, hG₁.add hG₂, ?_⟩
  rw [modLaplacian_apply, map_add, map_add, map_add, map_add, hdG₁, hdG₂, map_zero, map_zero,
    add_zero, zero_add, hG₁A, hG₂B, sub_neg_eq_add, ← hHF, neg_laplacian_apply]
  exact add_comm _ _

include hm hΩc in
/-- **Theorem 5.9**: for `0 < r < m + 1`, an `r`-vector function is monogenic iff it is
`∂^+F_{r−1}` with `∂^−F_{r−1} = 0` and `ΔF_{r−1} = 0` (or `Δ̃F_{r−1} = 0`), iff it is
`∂^−F_{r+1}` with `∂^+F_{r+1} = 0` and `ΔF_{r+1} = 0` (or `Δ̃F_{r+1} = 0`). -/
theorem monogenic_tfae {r : ℕ} (hr0 : 0 < r) (hr : r < m + 1) {F : 𝔼}
    (hF : IsMultivectorGrade r F) :
    ((𝕊).hodgeDirac F = 0 ↔ ∃ G : 𝔼, IsMultivectorGrade (r - 1) G ∧ (𝕊).dStar G = 0 ∧
        (𝕊).laplacian G = 0 ∧ F = (𝕊).d G) ∧
      ((𝕊).hodgeDirac F = 0 ↔ ∃ G : 𝔼, IsMultivectorGrade (r - 1) G ∧ (𝕊).dStar G = 0 ∧
        (𝕊).modLaplacian G = 0 ∧ F = (𝕊).d G) ∧
      ((𝕊).hodgeDirac F = 0 ↔ ∃ G : 𝔼, IsMultivectorGrade (r + 1) G ∧ (𝕊).d G = 0 ∧
        (𝕊).laplacian G = 0 ∧ F = (𝕊).dStar G) ∧
      ((𝕊).hodgeDirac F = 0 ↔ ∃ G : 𝔼, IsMultivectorGrade (r + 1) G ∧ (𝕊).d G = 0 ∧
        (𝕊).modLaplacian G = 0 ∧ F = (𝕊).dStar G) := by
  rw [hodgeDirac_eq_zero_iff hΩo hF]
  have hneg : ∀ G : 𝔼, -(𝕊).laplacian G = 0 ↔ (𝕊).laplacian G = 0 := fun G => neg_eq_zero
  refine ⟨⟨fun ⟨hd, hs⟩ => ?_, fun ⟨G, _, hsG, hΔG, hFG⟩ => ?_⟩,
    ⟨fun ⟨hd, hs⟩ => ?_, fun ⟨G, _, hsG, hΔG, hFG⟩ => ?_⟩,
    ⟨fun ⟨hd, hs⟩ => ?_, fun ⟨G, _, hdG, hΔG, hFG⟩ => ?_⟩,
    ⟨fun ⟨hd, hs⟩ => ?_, fun ⟨G, _, hdG, hΔG, hFG⟩ => ?_⟩⟩
  · obtain ⟨G, hG, hsG, hGF⟩ := exists_d_eq_dStar_eq_zero hm hΩo hΩc hr0 hF hd
    refine ⟨G, hG, hsG, (hneg G).1 ?_, hGF.symm⟩
    rw [neg_laplacian_apply, hsG, map_zero, zero_add, hGF, hs]
  · refine ⟨by rw [hFG, d_d_apply], ?_⟩
    have h := neg_laplacian_apply hΩo G
    rw [hΔG, hsG, map_zero, zero_add, neg_zero] at h
    rw [hFG, ← h]
  · obtain ⟨G, hG, hsG, hGF⟩ := exists_d_eq_dStar_eq_zero hm hΩo hΩc hr0 hF hd
    refine ⟨G, hG, hsG, ?_, hGF.symm⟩
    rw [modLaplacian_apply, hsG, map_zero, sub_zero, hGF, hs]
  · refine ⟨by rw [hFG, d_d_apply], ?_⟩
    have h := modLaplacian_apply hΩo G
    rw [hΔG, hsG, map_zero, sub_zero] at h
    rw [hFG, ← h]
  · obtain ⟨G, hG, hdG, hGF⟩ := exists_dStar_eq_d_eq_zero hm hΩo hΩc hr hF hs
    refine ⟨G, hG, hdG, (hneg G).1 ?_, hGF.symm⟩
    rw [neg_laplacian_apply, hdG, map_zero, add_zero, hGF, hd]
  · refine ⟨?_, by rw [hFG, dStar_dStar_apply]⟩
    have h := neg_laplacian_apply hΩo G
    rw [hΔG, hdG, map_zero, add_zero, neg_zero] at h
    rw [hFG, ← h]
  · obtain ⟨G, hG, hdG, hGF⟩ := exists_dStar_eq_d_eq_zero hm hΩo hΩc hr hF hs
    refine ⟨G, hG, hdG, ?_, hGF.symm⟩
    rw [modLaplacian_apply, hdG, map_zero, zero_sub, hGF, hd, neg_zero]
  · refine ⟨?_, by rw [hFG, dStar_dStar_apply]⟩
    have h := modLaplacian_apply hΩo G
    rw [hΔG, hdG, map_zero, zero_sub, eq_comm, neg_eq_zero] at h
    rw [hFG, h]

include hm hΩc in
/-- **Remark 5.10 (i)**, for multi-vector functions, `0 < r < m + 1`:
`ker^r ∂ = ∂^+(ker^{r−1} ∂^− ∩ ker^{r−1} ∂^−∂^+) = ∂^+(ker^{r−1} Δ ∩ ker^{r−1} ∂^−)
= ∂^+(ker^{r−1} Δ̃ ∩ ker^{r−1} ∂^−)`. -/
theorem ker_hodgeDirac_eq_image_d {r : ℕ} (hr0 : 0 < r) (hr : r < m + 1) :
    {F : 𝔼 | IsMultivectorGrade r F ∧ (𝕊).hodgeDirac F = 0} =
        (𝕊).d '' {G | IsMultivectorGrade (r - 1) G ∧ (𝕊).dStar G = 0 ∧
          (𝕊).dStar ((𝕊).d G) = 0} ∧
      {F : 𝔼 | IsMultivectorGrade r F ∧ (𝕊).hodgeDirac F = 0} =
        (𝕊).d '' {G | IsMultivectorGrade (r - 1) G ∧ (𝕊).laplacian G = 0 ∧ (𝕊).dStar G = 0} ∧
      {F : 𝔼 | IsMultivectorGrade r F ∧ (𝕊).hodgeDirac F = 0} =
        (𝕊).d '' {G | IsMultivectorGrade (r - 1) G ∧ (𝕊).modLaplacian G = 0 ∧ (𝕊).dStar G = 0} := by
  have hgrade : ∀ G : 𝔼, IsMultivectorGrade (r - 1) G → IsMultivectorGrade r ((𝕊).d G) := fun G hG => by
    have := hG.d hΩo
    rwa [Nat.sub_add_cancel hr0] at this
  refine ⟨Set.ext fun F => ⟨fun ⟨hF, hD⟩ => ?_, ?_⟩, Set.ext fun F => ⟨fun ⟨hF, hD⟩ => ?_, ?_⟩,
    Set.ext fun F => ⟨fun ⟨hF, hD⟩ => ?_, ?_⟩⟩
  · obtain ⟨G, hG, hsG, -, hFG⟩ := ((monogenic_tfae hm hΩo hΩc hr0 hr hF).1).1 hD
    exact ⟨G, ⟨hG, hsG, by rw [← hFG]; exact ((hodgeDirac_eq_zero_iff hΩo hF).1 hD).2⟩, hFG.symm⟩
  · rintro ⟨G, ⟨hG, hsG, hsdG⟩, rfl⟩
    refine ⟨hgrade G hG, ?_⟩
    rw [hodgeDirac_eq_zero_iff hΩo (hgrade G hG)]
    exact ⟨d_d_apply hΩo G, hsdG⟩
  · obtain ⟨G, hG, hsG, hΔG, hFG⟩ := ((monogenic_tfae hm hΩo hΩc hr0 hr hF).1).1 hD
    exact ⟨G, ⟨hG, hΔG, hsG⟩, hFG.symm⟩
  · rintro ⟨G, ⟨hG, hΔG, hsG⟩, rfl⟩
    exact ⟨hgrade G hG, ((monogenic_tfae hm hΩo hΩc hr0 hr (hgrade G hG)).1).2 ⟨G, hG, hsG, hΔG, rfl⟩⟩
  · obtain ⟨G, hG, hsG, hΔG, hFG⟩ := ((monogenic_tfae hm hΩo hΩc hr0 hr hF).2.1).1 hD
    exact ⟨G, ⟨hG, hΔG, hsG⟩, hFG.symm⟩
  · rintro ⟨G, ⟨hG, hΔG, hsG⟩, rfl⟩
    exact ⟨hgrade G hG,
      ((monogenic_tfae hm hΩo hΩc hr0 hr (hgrade G hG)).2.1).2 ⟨G, hG, hsG, hΔG, rfl⟩⟩

include hm hΩc in
/-- **Remark 5.10 (i)**, the dual rows: `ker^r ∂ = ∂^−(ker^{r+1} ∂^+ ∩ ker^{r+1} ∂^+∂^−)
= ∂^−(ker^{r+1} Δ ∩ ker^{r+1} ∂^+) = ∂^−(ker^{r+1} Δ̃ ∩ ker^{r+1} ∂^+)`. -/
theorem ker_hodgeDirac_eq_image_dStar {r : ℕ} (hr0 : 0 < r) (hr : r < m + 1) :
    {F : 𝔼 | IsMultivectorGrade r F ∧ (𝕊).hodgeDirac F = 0} =
        (𝕊).dStar '' {G | IsMultivectorGrade (r + 1) G ∧ (𝕊).d G = 0 ∧
          (𝕊).d ((𝕊).dStar G) = 0} ∧
      {F : 𝔼 | IsMultivectorGrade r F ∧ (𝕊).hodgeDirac F = 0} =
        (𝕊).dStar '' {G | IsMultivectorGrade (r + 1) G ∧ (𝕊).laplacian G = 0 ∧ (𝕊).d G = 0} ∧
      {F : 𝔼 | IsMultivectorGrade r F ∧ (𝕊).hodgeDirac F = 0} =
        (𝕊).dStar '' {G | IsMultivectorGrade (r + 1) G ∧ (𝕊).modLaplacian G = 0 ∧ (𝕊).d G = 0} := by
  have hgrade : ∀ G : 𝔼, IsMultivectorGrade (r + 1) G → IsMultivectorGrade r ((𝕊).dStar G) :=
    fun G hG => by simpa using hG.dStar hΩo
  refine ⟨Set.ext fun F => ⟨fun ⟨hF, hD⟩ => ?_, ?_⟩, Set.ext fun F => ⟨fun ⟨hF, hD⟩ => ?_, ?_⟩,
    Set.ext fun F => ⟨fun ⟨hF, hD⟩ => ?_, ?_⟩⟩
  · obtain ⟨G, hG, hdG, -, hFG⟩ := ((monogenic_tfae hm hΩo hΩc hr0 hr hF).2.2.1).1 hD
    exact ⟨G, ⟨hG, hdG, by rw [← hFG]; exact ((hodgeDirac_eq_zero_iff hΩo hF).1 hD).1⟩, hFG.symm⟩
  · rintro ⟨G, ⟨hG, hdG, hdsG⟩, rfl⟩
    refine ⟨hgrade G hG, ?_⟩
    rw [hodgeDirac_eq_zero_iff hΩo (hgrade G hG)]
    exact ⟨hdsG, dStar_dStar_apply hΩo G⟩
  · obtain ⟨G, hG, hdG, hΔG, hFG⟩ := ((monogenic_tfae hm hΩo hΩc hr0 hr hF).2.2.1).1 hD
    exact ⟨G, ⟨hG, hΔG, hdG⟩, hFG.symm⟩
  · rintro ⟨G, ⟨hG, hΔG, hdG⟩, rfl⟩
    exact ⟨hgrade G hG,
      ((monogenic_tfae hm hΩo hΩc hr0 hr (hgrade G hG)).2.2.1).2 ⟨G, hG, hdG, hΔG, rfl⟩⟩
  · obtain ⟨G, hG, hdG, hΔG, hFG⟩ := ((monogenic_tfae hm hΩo hΩc hr0 hr hF).2.2.2).1 hD
    exact ⟨G, ⟨hG, hΔG, hdG⟩, hFG.symm⟩
  · rintro ⟨G, ⟨hG, hΔG, hdG⟩, rfl⟩
    exact ⟨hgrade G hG,
      ((monogenic_tfae hm hΩo hΩc hr0 hr (hgrade G hG)).2.2.2).2 ⟨G, hG, hdG, hΔG, rfl⟩⟩

end Refined

/-! ## The same for smooth forms -/

section Forms

variable (hm : 1 ≤ m) (hΩo : IsOpen Ω) (hΩc : IsSmoothlyContractible Ω)

local notation "𝕊" => multivectorCalculus hΩo
local notation "𝔽" => smoothFormCalculus hΩo
local notation "Φ" => formMultivectorEquiv Ω
local notation "⋀Ω" => Finset (Fin (m + 1)) → smoothOnZero Ω

theorem formMultivectorEquiv_symm_d (F : 𝔼) : (Φ).symm ((𝕊).d F) = (𝔽).d ((Φ).symm F) :=
  (Φ).injective (by rw [LinearEquiv.apply_symm_apply, formMultivectorEquiv_d, LinearEquiv.apply_symm_apply])

theorem formMultivectorEquiv_symm_dStar (F : 𝔼) :
    (Φ).symm ((𝕊).dStar F) = (𝔽).dStar ((Φ).symm F) :=
  (Φ).injective (by
    rw [LinearEquiv.apply_symm_apply, formMultivectorEquiv_dStar, LinearEquiv.apply_symm_apply])

theorem formMultivectorEquiv_symm_laplacian (F : 𝔼) :
    (Φ).symm ((𝕊).laplacian F) = (𝔽).laplacian ((Φ).symm F) :=
  (Φ).injective (by
    rw [LinearEquiv.apply_symm_apply, formMultivectorEquiv_laplacian, LinearEquiv.apply_symm_apply])

theorem formMultivectorEquiv_symm_modLaplacian (F : 𝔼) :
    (Φ).symm ((𝕊).modLaplacian F) = (𝔽).modLaplacian ((Φ).symm F) :=
  (Φ).injective (by
    rw [LinearEquiv.apply_symm_apply, formMultivectorEquiv_modLaplacian, LinearEquiv.apply_symm_apply])

theorem isFormDegree_symm_iff {r : ℕ} (F : 𝔼) :
    IsFormDegree r ((Φ).symm F) ↔ IsMultivectorGrade r F :=
  (isMultivectorGrade_iff_isFormDegree F).symm

include hm in
/-- **Proposition 5.1, the Helmholtz decomposition for forms**: `ω^r = d*a^{r+1} + d b^{r−1}` with
`d a^{r+1} = 0`, `d* b^{r−1} = 0`. -/
theorem form_exists_helmholtz {r : ℕ} {w : ⋀Ω} (hw : IsFormDegree r w) :
    ∃ a b : ⋀Ω, IsFormDegree (r + 1) a ∧ IsFormDegree (r - 1) b ∧ (𝔽).d a = 0 ∧
      (𝔽).dStar b = 0 ∧ w = (𝔽).dStar a + (𝔽).d b := by
  obtain ⟨A, B, hA, hB, hdA, hsB, hF⟩ :=
    exists_helmholtz hm hΩo ((isMultivectorGrade_formMultivectorEquiv_iff w).2 hw)
  refine ⟨(Φ).symm A, (Φ).symm B, (isFormDegree_symm_iff A).2 hA, (isFormDegree_symm_iff B).2 hB,
    ?_, ?_, ?_⟩
  · rw [← formMultivectorEquiv_symm_d, hdA, map_zero]
  · rw [← formMultivectorEquiv_symm_dStar, hsB, map_zero]
  · rw [← formMultivectorEquiv_symm_dStar, ← formMultivectorEquiv_symm_d, ← map_add, ← hF,
      LinearEquiv.symm_apply_apply]

include hΩc in
/-- **The classical Poincaré lemma for forms** on a smoothly contractible open set. -/
theorem form_exists_d_eq_of_d_eq_zero {r : ℕ} (hr : 1 ≤ r) {w : ⋀Ω} (hw : IsFormDegree r w)
    (hdw : (𝔽).d w = 0) : ∃ v : ⋀Ω, IsFormDegree (r - 1) v ∧ (𝔽).d v = w := by
  obtain ⟨G, hG, hGF⟩ := exists_d_eq_of_d_eq_zero_of_contractible hΩo hΩc hr
    ((isMultivectorGrade_formMultivectorEquiv_iff w).2 hw) ((form_d_eq_zero_iff hΩo w).1 hdw)
  exact ⟨(Φ).symm G, (isFormDegree_symm_iff G).2 hG, by
    rw [← formMultivectorEquiv_symm_d, hGF, LinearEquiv.symm_apply_apply]⟩

include hΩc in
/-- **The classical dual Poincaré lemma for forms** on a smoothly contractible open set. -/
theorem form_exists_dStar_eq_of_dStar_eq_zero {r : ℕ} (hr : r < m + 1) {w : ⋀Ω}
    (hw : IsFormDegree r w) (hdw : (𝔽).dStar w = 0) :
    ∃ v : ⋀Ω, IsFormDegree (r + 1) v ∧ (𝔽).dStar v = w := by
  obtain ⟨G, hG, hGF⟩ := exists_dStar_eq_of_dStar_eq_zero_of_contractible hΩo hΩc hr
    ((isMultivectorGrade_formMultivectorEquiv_iff w).2 hw) ((form_dStar_eq_zero_iff hΩo w).1 hdw)
  exact ⟨(Φ).symm G, (isFormDegree_symm_iff G).2 hG, by
    rw [← formMultivectorEquiv_symm_dStar, hGF, LinearEquiv.symm_apply_apply]⟩

include hm hΩc in
/-- **Lemma 5.3 (Poincaré)**: `ker^r d = d(ker^{r−1} d*)`, `r ≥ 1`. -/
theorem form_exists_d_eq_dStar_eq_zero {r : ℕ} (hr : 1 ≤ r) {w : ⋀Ω} (hw : IsFormDegree r w)
    (hdw : (𝔽).d w = 0) :
    ∃ v : ⋀Ω, IsFormDegree (r - 1) v ∧ (𝔽).dStar v = 0 ∧ (𝔽).d v = w := by
  obtain ⟨G, hG, hsG, hGF⟩ := exists_d_eq_dStar_eq_zero hm hΩo hΩc hr
    ((isMultivectorGrade_formMultivectorEquiv_iff w).2 hw) ((form_d_eq_zero_iff hΩo w).1 hdw)
  exact ⟨(Φ).symm G, (isFormDegree_symm_iff G).2 hG,
    by rw [← formMultivectorEquiv_symm_dStar, hsG, map_zero],
    by rw [← formMultivectorEquiv_symm_d, hGF, LinearEquiv.symm_apply_apply]⟩

include hm hΩc in
/-- **Lemma 5.5 (dual Poincaré)**: `ker^r d* = d*(ker^{r+1} d)`, `r < m + 1`. -/
theorem form_exists_dStar_eq_d_eq_zero {r : ℕ} (hr : r < m + 1) {w : ⋀Ω} (hw : IsFormDegree r w)
    (hdw : (𝔽).dStar w = 0) :
    ∃ v : ⋀Ω, IsFormDegree (r + 1) v ∧ (𝔽).d v = 0 ∧ (𝔽).dStar v = w := by
  obtain ⟨G, hG, hdG, hGF⟩ := exists_dStar_eq_d_eq_zero hm hΩo hΩc hr
    ((isMultivectorGrade_formMultivectorEquiv_iff w).2 hw) ((form_dStar_eq_zero_iff hΩo w).1 hdw)
  exact ⟨(Φ).symm G, (isFormDegree_symm_iff G).2 hG,
    by rw [← formMultivectorEquiv_symm_d, hdG, map_zero],
    by rw [← formMultivectorEquiv_symm_dStar, hGF, LinearEquiv.symm_apply_apply]⟩

include hm hΩc in
/-- **Theorem 5.8**: for `0 < r < m + 1` a smooth `r`-form is harmonic, `Dω = 0`, iff it is
`dω^{r−1}` with `d*ω^{r−1} = 0` and `Δω^{r−1} = 0` (or `Δ̃ω^{r−1} = 0`), iff it is `d*ω^{r+1}` with
`dω^{r+1} = 0` and `Δω^{r+1} = 0` (or `Δ̃ω^{r+1} = 0`). -/
theorem form_harmonic_tfae {r : ℕ} (hr0 : 0 < r) (hr : r < m + 1) {w : ⋀Ω}
    (hw : IsFormDegree r w) :
    ((𝔽).hodgeDirac w = 0 ↔ ∃ v : ⋀Ω, IsFormDegree (r - 1) v ∧ (𝔽).dStar v = 0 ∧
        (𝔽).laplacian v = 0 ∧ w = (𝔽).d v) ∧
      ((𝔽).hodgeDirac w = 0 ↔ ∃ v : ⋀Ω, IsFormDegree (r - 1) v ∧ (𝔽).dStar v = 0 ∧
        (𝔽).modLaplacian v = 0 ∧ w = (𝔽).d v) ∧
      ((𝔽).hodgeDirac w = 0 ↔ ∃ v : ⋀Ω, IsFormDegree (r + 1) v ∧ (𝔽).d v = 0 ∧
        (𝔽).laplacian v = 0 ∧ w = (𝔽).dStar v) ∧
      ((𝔽).hodgeDirac w = 0 ↔ ∃ v : ⋀Ω, IsFormDegree (r + 1) v ∧ (𝔽).d v = 0 ∧
        (𝔽).modLaplacian v = 0 ∧ w = (𝔽).dStar v) := by
  have hT := monogenic_tfae hm hΩo hΩc hr0 hr ((isMultivectorGrade_formMultivectorEquiv_iff w).2 hw)
  rw [← form_hodgeDirac_eq_zero_iff] at hT
  have e : ∀ (s : ℕ) (op₁ op₂ : (⋀Ω) → ⋀Ω) (op₁' op₂' : 𝔼 → 𝔼) (op₃ : (⋀Ω) → ⋀Ω) (op₃' : 𝔼 → 𝔼),
      (∀ F, (Φ).symm (op₁' F) = op₁ ((Φ).symm F)) → (∀ F, (Φ).symm (op₂' F) = op₂ ((Φ).symm F)) →
      (∀ F, (Φ).symm (op₃' F) = op₃ ((Φ).symm F)) →
      ((∃ G : 𝔼, IsMultivectorGrade s G ∧ op₁' G = 0 ∧ op₂' G = 0 ∧ Φ w = op₃' G) ↔
        ∃ v : ⋀Ω, IsFormDegree s v ∧ op₁ v = 0 ∧ op₂ v = 0 ∧ w = op₃ v) := by
    intro s op₁ op₂ op₁' op₂' op₃ op₃' h₁ h₂ h₃
    constructor
    · rintro ⟨G, hG, h1, h2, h3⟩
      refine ⟨(Φ).symm G, (isFormDegree_symm_iff G).2 hG, ?_, ?_, ?_⟩
      · rw [← h₁, h1, map_zero]
      · rw [← h₂, h2, map_zero]
      · rw [← h₃, ← h3, LinearEquiv.symm_apply_apply]
    · rintro ⟨v, hv, h1, h2, h3⟩
      refine ⟨Φ v, (isMultivectorGrade_formMultivectorEquiv_iff v).2 hv, ?_, ?_, ?_⟩
      · apply (Φ).symm.injective
        rw [h₁, LinearEquiv.symm_apply_apply, h1, map_zero]
      · apply (Φ).symm.injective
        rw [h₂, LinearEquiv.symm_apply_apply, h2, map_zero]
      · apply (Φ).symm.injective
        rw [h₃, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h3]
  refine ⟨hT.1.trans (e _ _ _ _ _ _ _ (formMultivectorEquiv_symm_dStar hΩo)
      (formMultivectorEquiv_symm_laplacian hΩo) (formMultivectorEquiv_symm_d hΩo)),
    hT.2.1.trans (e _ _ _ _ _ _ _ (formMultivectorEquiv_symm_dStar hΩo)
      (formMultivectorEquiv_symm_modLaplacian hΩo) (formMultivectorEquiv_symm_d hΩo)),
    hT.2.2.1.trans (e _ _ _ _ _ _ _ (formMultivectorEquiv_symm_d hΩo)
      (formMultivectorEquiv_symm_laplacian hΩo) (formMultivectorEquiv_symm_dStar hΩo)),
    hT.2.2.2.trans (e _ _ _ _ _ _ _ (formMultivectorEquiv_symm_d hΩo)
      (formMultivectorEquiv_symm_modLaplacian hΩo) (formMultivectorEquiv_symm_dStar hΩo))⟩

include hm hΩc in
/-- **Remark 5.10 (i)** for forms: `ker^r D = d(ker^{r−1} d* ∩ ker^{r−1} d*d) =
d(ker^{r−1} Δ ∩ ker^{r−1} d*) = d(ker^{r−1} Δ̃ ∩ ker^{r−1} d*)`, and dually with `d*`, `0 < r < m + 1`;
as images under the identification of the multi-vector rows. -/
theorem form_ker_hodgeDirac_eq {r : ℕ} (hr0 : 0 < r) (hr : r < m + 1) :
    {w : ⋀Ω | IsFormDegree r w ∧ (𝔽).hodgeDirac w = 0} =
        (𝔽).d '' {v | IsFormDegree (r - 1) v ∧ (𝔽).dStar v = 0 ∧ (𝔽).dStar ((𝔽).d v) = 0} ∧
      {w : ⋀Ω | IsFormDegree r w ∧ (𝔽).hodgeDirac w = 0} =
        (𝔽).d '' {v | IsFormDegree (r - 1) v ∧ (𝔽).laplacian v = 0 ∧ (𝔽).dStar v = 0} ∧
      {w : ⋀Ω | IsFormDegree r w ∧ (𝔽).hodgeDirac w = 0} =
        (𝔽).d '' {v | IsFormDegree (r - 1) v ∧ (𝔽).modLaplacian v = 0 ∧ (𝔽).dStar v = 0} ∧
      {w : ⋀Ω | IsFormDegree r w ∧ (𝔽).hodgeDirac w = 0} =
        (𝔽).dStar '' {v | IsFormDegree (r + 1) v ∧ (𝔽).d v = 0 ∧ (𝔽).d ((𝔽).dStar v) = 0} ∧
      {w : ⋀Ω | IsFormDegree r w ∧ (𝔽).hodgeDirac w = 0} =
        (𝔽).dStar '' {v | IsFormDegree (r + 1) v ∧ (𝔽).laplacian v = 0 ∧ (𝔽).d v = 0} ∧
      {w : ⋀Ω | IsFormDegree r w ∧ (𝔽).hodgeDirac w = 0} =
        (𝔽).dStar '' {v | IsFormDegree (r + 1) v ∧ (𝔽).modLaplacian v = 0 ∧ (𝔽).d v = 0} := by
  have hd := fun v : ⋀Ω => (Φ).symm.injective (by
    rw [formMultivectorEquiv_symm_d, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] :
      (Φ).symm ((𝕊).d (Φ v)) = (Φ).symm (Φ ((𝔽).d v)))
  have hs := fun v : ⋀Ω => (Φ).symm.injective (by
    rw [formMultivectorEquiv_symm_dStar, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] :
      (Φ).symm ((𝕊).dStar (Φ v)) = (Φ).symm (Φ ((𝔽).dStar v)))
  have hl := fun v : ⋀Ω => (Φ).symm.injective (by
    rw [formMultivectorEquiv_symm_laplacian, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply] :
      (Φ).symm ((𝕊).laplacian (Φ v)) = (Φ).symm (Φ ((𝔽).laplacian v)))
  have hml := fun v : ⋀Ω => (Φ).symm.injective (by
    rw [formMultivectorEquiv_symm_modLaplacian, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply] :
      (Φ).symm ((𝕊).modLaplacian (Φ v)) = (Φ).symm (Φ ((𝔽).modLaplacian v)))
  have hD := fun v : ⋀Ω => (formMultivectorEquiv_hodgeDirac hΩo v).symm
  -- the preimage of a multi-vector set
  have himg : ∀ (P : 𝔼 → Prop) (T : Module.End ℝ ⋀Ω) (T' : Module.End ℝ 𝔼),
      (∀ v, T' (Φ v) = Φ (T v)) → (∀ v, P (Φ v) ↔ P (Φ v)) →
      T '' {v | P (Φ v)} = (Φ).symm '' (T' '' {G | P G}) := by
    intro P T T' hT _
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨T' (Φ v), ⟨Φ v, hv, rfl⟩, by rw [hT, LinearEquiv.symm_apply_apply]⟩
    · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩
      refine ⟨(Φ).symm G, show P (Φ ((Φ).symm G)) by rwa [LinearEquiv.apply_symm_apply], ?_⟩
      apply (Φ).injective
      rw [← hT, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hker : {w : ⋀Ω | IsFormDegree r w ∧ (𝔽).hodgeDirac w = 0} =
      (Φ).symm '' {F : 𝔼 | IsMultivectorGrade r F ∧ (𝕊).hodgeDirac F = 0} := by
    ext w
    constructor
    · rintro ⟨hw, hDw⟩
      exact ⟨Φ w, ⟨(isMultivectorGrade_formMultivectorEquiv_iff w).2 hw, by rw [hD, hDw,
        map_zero]⟩, LinearEquiv.symm_apply_apply _ _⟩
    · rintro ⟨F, ⟨hF, hDF⟩, rfl⟩
      refine ⟨(isFormDegree_symm_iff F).2 hF, ?_⟩
      apply (Φ).injective
      rw [← hD, LinearEquiv.apply_symm_apply, hDF, map_zero]
  obtain ⟨h1, h2, h3⟩ := ker_hodgeDirac_eq_image_d hm hΩo hΩc hr0 hr
  obtain ⟨h4, h5, h6⟩ := ker_hodgeDirac_eq_image_dStar hm hΩo hΩc hr0 hr
  have pre : ∀ s : ℕ, ∀ v : ⋀Ω, IsFormDegree s v ↔ IsMultivectorGrade s (Φ v) := fun s v =>
    (isMultivectorGrade_formMultivectorEquiv_iff v).symm
  have z : ∀ G : ⋀Ω, Φ G = 0 ↔ G = 0 := fun G => LinearEquiv.map_eq_zero_iff _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hker, h1, ← himg (fun G => IsMultivectorGrade (r - 1) G ∧ (𝕊).dStar G = 0 ∧
      (𝕊).dStar ((𝕊).d G) = 0) _ _ hd (fun _ => Iff.rfl)]
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, pre, hd, hs, z]
  · rw [hker, h2, ← himg (fun G => IsMultivectorGrade (r - 1) G ∧ (𝕊).laplacian G = 0 ∧
      (𝕊).dStar G = 0) _ _ hd (fun _ => Iff.rfl)]
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, pre, hl, hs, z]
  · rw [hker, h3, ← himg (fun G => IsMultivectorGrade (r - 1) G ∧ (𝕊).modLaplacian G = 0 ∧
      (𝕊).dStar G = 0) _ _ hd (fun _ => Iff.rfl)]
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, pre, hml, hs, z]
  · rw [hker, h4, ← himg (fun G => IsMultivectorGrade (r + 1) G ∧ (𝕊).d G = 0 ∧
      (𝕊).d ((𝕊).dStar G) = 0) _ _ hs (fun _ => Iff.rfl)]
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, pre, hd, hs, z]
  · rw [hker, h5, ← himg (fun G => IsMultivectorGrade (r + 1) G ∧ (𝕊).laplacian G = 0 ∧
      (𝕊).d G = 0) _ _ hs (fun _ => Iff.rfl)]
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, pre, hl, hd, z]
  · rw [hker, h6, ← himg (fun G => IsMultivectorGrade (r + 1) G ∧ (𝕊).modLaplacian G = 0 ∧
      (𝕊).d G = 0) _ _ hs (fun _ => Iff.rfl)]
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, pre, hml, hd, z]

end Forms

/-! ## §6: forms given by their homogeneous expansion -/

section Analytic

variable (hΩo : IsOpen Ω) (hΩs : StarConvex ℝ 0 Ω)

local notation "𝕊" => multivectorCalculus hΩo
local notation "𝔽" => smoothFormCalculus hΩo
local notation "Φ" => formMultivectorEquiv Ω
local notation "⋀Ω" => Finset (Fin (m + 1)) → smoothOnZero Ω

/-- **The ray integral of a form**: `𝓛_E^{−1}ω`, `(𝓛_E^{−1}ω)_A(x) = ∫₀¹ t^{r−1} ω_A(t x) dt`
(as `∫₀¹ 2u^{2r−1} ω_A(u²x) du`). -/
def formRayIntegral (r : ℕ) (w : ⋀Ω) : ⋀Ω :=
  (Φ).symm (mvRayIntegral hΩo hΩs (2 * r - 1) (Φ w))

omit hΩs in
theorem coord_symm_apply (F : 𝔼) (A : Finset (Fin (m + 1))) (x : EuclideanPoint (m + 1)) :
    ((((Φ).symm F) A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) x =
      euclideanCliffordCoordinateEquiv (m + 1) ((⇑ᵥ F) x) A := rfl

theorem formRayIntegral_apply (r : ℕ) (w : ⋀Ω) (A : Finset (Fin (m + 1)))
    {x : EuclideanPoint (m + 1)} (hx : x ∈ Ω) :
    (((formRayIntegral hΩo hΩs r w) A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) x =
      ∫ u in (0 : ℝ)..1, 2 * u ^ (2 * r - 1) *
        ((w A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) (u ^ 2 • x) := by
  rw [formRayIntegral, coord_symm_apply, mvRayIntegral_apply_of_mem hΩo hΩs _ _ hx,
    ← cliffordCoordinates_apply, cliffordCoordinates_rayIntegral]
  have hint := integrable_rayIntegrand hΩs ((MultivectorOnZero.smooth (Φ w)).continuousOn) (2 * r - 1) hx
  have h := (ContinuousLinearMap.proj A : EuclideanCliffordCoordinates (m + 1) →L[ℝ] ℝ).integral_comp_comm
    hint
  simp only [ContinuousLinearMap.proj_apply] at h
  rw [← h, integral_unitInterval_eq_intervalIntegral (V := ℝ)
    (fun u => ((2 * u ^ (2 * r - 1)) • cliffordCoordinates (⇑ᵥ (Φ w)) (u ^ 2 • x)) A)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, cliffordCoordinates_apply, coord_formMultivectorEquiv]

/-- **[BDS05, §6], the Poincaré lemma for forms given by their homogeneous expansion** on an open
`Ω` star-shaped about `0` (the paper: a real-analytic form on a ball centred at `0`): let
`ω^r = ∑ₖ ω_k^r`, `ω_k^r ∈ Φ_k^r`, the partial sums converging locally uniformly on `Ω`, `r ≥ 1`,
`dω^r = 0`.  Then `𝓛_E^{−1}ω^r = ∑ₖ 𝓛_E^{−1}ω_k^r = ∑ₖ (k + r)^{−1}ω_k^r` converges on `Ω` (to the
ray integral `∫₀¹ t^{r−1}ω(tx) dt`; the partial sums converge), and `ω^r = d(E⌋𝓛_E^{−1}ω^r)`. -/
theorem form_homogeneous_expansion_poincare {r : ℕ} (hr : 1 ≤ r) {w : ⋀Ω} (hw : IsFormDegree r w)
    (hdw : (𝔽).d w = 0) (wk : ℕ → Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ)
    (hwk : ∀ k, IsPolyFormComponent k r (wk k))
    (hconv : ∀ A, TendstoLocallyUniformlyOn
      (fun N x => ∑ k ∈ Finset.range N, MvPolynomial.eval x (wk k A))
      ((w A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) Filter.atTop Ω) :
    (∀ x ∈ Ω, ∀ A, Filter.Tendsto
      (fun N => ∑ k ∈ Finset.range N, ((k : ℝ) + r)⁻¹ * MvPolynomial.eval x (wk k A)) Filter.atTop
      (nhds ((((formRayIntegral hΩo hΩs r w) A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) x))) ∧
      w = (𝔽).d ((𝔽).eulerContract (formRayIntegral hΩo hΩs r w)) := by
  constructor
  · intro x hx A
    rw [formRayIntegral_apply hΩo hΩs r w A hx]
    -- the partial sums are integrals
    have hpart : ∀ N, ∑ k ∈ Finset.range N, ((k : ℝ) + r)⁻¹ * MvPolynomial.eval x (wk k A) =
        ∫ u in (0 : ℝ)..1, 2 * u ^ (2 * r - 1) *
          ∑ k ∈ Finset.range N, MvPolynomial.eval (u ^ 2 • x) (wk k A) := by
      intro N
      simp_rw [Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum fun k _ => by
        exact (Continuous.intervalIntegrable (by
          exact (continuous_const.mul (continuous_pow _)).mul
            ((MvPolynomial.continuous_eval _).comp ((continuous_pow 2).smul continuous_const))) _ _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ∀ u : ℝ, 2 * u ^ (2 * r - 1) * MvPolynomial.eval (u ^ 2 • x) (wk k A) =
          (2 * MvPolynomial.eval x (wk k A)) * u ^ (2 * (k + r) - 1) := by
        intro u
        rw [mvPolynomial_eval_smul_of_isHomogeneous ((hwk k).2 A), ← pow_mul,
          show 2 * (k + r) - 1 = (2 * r - 1) + 2 * k by omega, pow_add]
        ring
      simp_rw [hk]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have hpos : (0 : ℝ) < k + r := by positivity
      rw [show ((2 * (k + r) - 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + r) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring]
      field_simp
      ring
    -- uniform convergence along the segment
    have hK : IsCompact ((fun u : ℝ => u ^ 2 • x) '' Set.Icc 0 1) :=
      isCompact_Icc.image (by fun_prop)
    have hKΩ : (fun u : ℝ => u ^ 2 • x) '' Set.Icc 0 1 ⊆ Ω := by
      rintro _ ⟨u, hu, rfl⟩
      exact hΩs.smul_mem hx (sq_nonneg u) (by nlinarith [hu.1, hu.2])
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩo).1 (hconv A) _ hKΩ hK
    have hunif' : TendstoUniformlyOn
        (fun N u => 2 * u ^ (2 * r - 1) *
          ∑ k ∈ Finset.range N, MvPolynomial.eval (u ^ 2 • x) (wk k A))
        (fun u => 2 * u ^ (2 * r - 1) *
          ((w A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) (u ^ 2 • x))
        Filter.atTop (Set.uIcc 0 1) := by
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
      intro ε hε
      filter_upwards [hunif (ε / 2) (by positivity)] with N hN u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h1 := hN _ ⟨u, hu, rfl⟩
      rw [Real.dist_eq] at h1 ⊢
      rw [← mul_sub, abs_mul]
      have h2 : |2 * u ^ (2 * r - 1)| ≤ 2 := by
        rw [abs_of_nonneg (by have := hu.1; positivity)]
        have : u ^ (2 * r - 1) ≤ 1 := pow_le_one₀ hu.1 hu.2
        linarith
      calc |2 * u ^ (2 * r - 1)| * |_| ≤ 2 * |_| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left h1 two_pos
        _ = ε := by ring
    have hlim := hunif'.tendsto_intervalIntegral_of_continuousOn (μ := MeasureTheory.volume)
      (Filter.Eventually.of_forall fun N => Continuous.continuousOn (by
        exact (continuous_const.mul (continuous_pow _)).mul
          (continuous_finsetSum _ fun k _ =>
            (MvPolynomial.continuous_eval _).comp ((continuous_pow 2).smul continuous_const))))
    simp_rw [← hpart] at hlim
    exact hlim
  · apply (Φ).injective
    rw [formMultivectorEquiv_d, formMultivectorEquiv_eulerContract, formRayIntegral,
      LinearEquiv.apply_symm_apply]
    exact (d_eulerContract_mvRayIntegral hΩo hΩs hr
      ((isMultivectorGrade_formMultivectorEquiv_iff w).2 hw)
      ((form_d_eq_zero_iff hΩo w).1 hdw)).symm


end Analytic

/-! ## §6: real-analytic forms -/

section RealAnalytic

/-- **[BDS05, §6, pp. 28–29], the Poincaré lemma for a closed real-analytic form on `B(0, R)`**,
`R` the radius of the power series at `0`: if the coefficients `ω_A` of a closed `r`-form, `r ≥ 1`,
have power series `p_A` at `0` on `B(0, R)`, then the homogeneous expansion `∑ₖ ω_k^r`,
`ω_k^r = taylorForm r p k ∈ Φ_k^r`, converges to `ω^r` locally uniformly on `B(0, R)`,
`∑ₖ 𝓛_E^{−1}ω_k^r = ∑ₖ (k + r)^{−1}ω_k^r` converges to `𝓛_E^{−1}ω^r` and
`ω^r = d(E⌋𝓛_E^{−1}ω^r)`. -/
theorem form_analytic_poincare {R : ℝ} (hR : 0 < R) {r : ℕ} (hr : 1 ≤ r)
    {w : Finset (Fin (m + 1)) → smoothOnZero (Metric.ball (0 : EuclideanPoint (m + 1)) R)}
    (hw : IsFormDegree r w) (hdw : (smoothFormCalculus Metric.isOpen_ball).d w = 0)
    {p : Finset (Fin (m + 1)) → FormalMultilinearSeries ℝ (EuclideanPoint (m + 1)) ℝ}
    (hp : ∀ A, HasFPowerSeriesOnBall ((w A : smoothOnZero _) : EuclideanPoint (m + 1) → ℝ) (p A) 0
      (ENNReal.ofReal R)) :
    (∀ A, TendstoLocallyUniformlyOn
      (fun N x => ∑ k ∈ Finset.range N, MvPolynomial.eval x (taylorForm r p k A))
      ((w A : smoothOnZero _) : EuclideanPoint (m + 1) → ℝ) Filter.atTop (Metric.ball 0 R)) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanPoint (m + 1)) R, ∀ A, Filter.Tendsto
      (fun N => ∑ k ∈ Finset.range N, ((k : ℝ) + r)⁻¹ * MvPolynomial.eval x (taylorForm r p k A))
      Filter.atTop (nhds ((((formRayIntegral Metric.isOpen_ball (starConvex_ball_zero hR) r w) A :
        smoothOnZero _) : EuclideanPoint (m + 1) → ℝ) x))) ∧
      w = (smoothFormCalculus Metric.isOpen_ball).d ((smoothFormCalculus Metric.isOpen_ball).eulerContract
        (formRayIntegral Metric.isOpen_ball (starConvex_ball_zero hR) r w)) := by
  have hconv := tendstoLocallyUniformlyOn_taylorForm hw hp
  exact ⟨hconv, form_homogeneous_expansion_poincare Metric.isOpen_ball (starConvex_ball_zero hR) hr hw
    hdw (taylorForm r p) (isPolyFormComponent_taylorForm r p) hconv⟩

/-- **[BDS05, §6], the Poincaré lemma for a closed form real-analytic at `0`**, by the Euler
operator: on some ball `B(0, ρ) ⊆ Ω` the restriction `ω'` of `ω^r` is `d(E⌋𝓛_E^{−1}ω')`. -/
theorem form_analyticAt_poincare {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) (h0 : 0 ∈ Ω)
    {r : ℕ} (hr : 1 ≤ r) {w : Finset (Fin (m + 1)) → smoothOnZero Ω} (hw : IsFormDegree r w)
    (hdw : (smoothFormCalculus hΩ).d w = 0)
    (han : ∀ A, AnalyticAt ℝ ((w A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) 0) :
    ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ∃ hρΩ : Metric.ball 0 ρ ⊆ Ω,
      (fun A => smoothOnZeroRestrict hρΩ (w A)) =
        (smoothFormCalculus Metric.isOpen_ball).d ((smoothFormCalculus Metric.isOpen_ball).eulerContract
          (formRayIntegral Metric.isOpen_ball (starConvex_ball_zero hρ) r
            fun A => smoothOnZeroRestrict hρΩ (w A))) := by
  choose p hp using han
  choose ρA hρA using hp
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ 0 h0
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ Metric.ball (0 : EuclideanPoint (m + 1)) ρ ⊆ Ω ∧
      ∀ A, HasFPowerSeriesOnBall ((w A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) (p A) 0
        (ENNReal.ofReal ρ) := by
    refine (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      ((Filter.eventually_of_mem (Ioo_mem_nhdsGT hε) fun ρ hρ =>
        (Metric.ball_subset_ball hρ.2.le).trans hεΩ).and
        (Filter.eventually_all.2 fun A => ?_))
    obtain ⟨s, -, hs0, hsA⟩ := ENNReal.lt_iff_exists_real_btwn.1 (hρA A).r_pos
    have hs : 0 < s := ENNReal.ofReal_pos.1 hs0
    filter_upwards [Ioo_mem_nhdsGT hs] with ρ hρ
    exact (hρA A).mono (ENNReal.ofReal_pos.2 hρ.1)
      ((ENNReal.ofReal_le_ofReal hρ.2.le).trans hsA.le)
  obtain ⟨ρ, hρ, hρΩ, hρp⟩ := hev.exists
  refine ⟨ρ, hρ, hρΩ, ?_⟩
  have hw' : IsFormDegree r fun A => smoothOnZeroRestrict hρΩ (w A) := fun A hA => by
    simp only [hw A hA, map_zero]
  have hdw' : (smoothFormCalculus Metric.isOpen_ball).d (fun A => smoothOnZeroRestrict hρΩ (w A)) =
      0 := by
    rw [d_smoothOnZeroRestrict Metric.isOpen_ball hΩ hρΩ, hdw]
    funext B
    exact map_zero _
  have hp' : ∀ A, HasFPowerSeriesOnBall
      ((smoothOnZeroRestrict hρΩ (w A) : smoothOnZero _) : EuclideanPoint (m + 1) → ℝ) (p A) 0
      (ENNReal.ofReal ρ) := fun A =>
    (hρp A).congr fun y hy => by
      rw [Metric.eball_ofReal] at hy
      exact (smoothOnZeroRestrict_apply_of_mem hρΩ _ hy).symm
  exact (form_analytic_poincare hρ hr hw' hdw' hp').2.2

end RealAnalytic

end CliffordAnalysis
