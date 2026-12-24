/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HelmholtzMatrixFunctions
public import ClassicalAnalysis.PDE.HelmholtzRellich

/-!
# The Liouville theorem for null solutions of `𝒟^𝒦`

[ABBDeSS12b, Proposition 4] for functions, from Rellich's lemma
(`ClassicalAnalysis.eq_zero_of_helmholtz_of_decay`): in `ℝ^{2n}` (the paper's `n` written `n + 1`,
`N = 2n − 1` for the paper's `n`), for real `k ≠ 0`,

* a `ℂ_{2n}`-valued solution `g` of `Δg + k²g = 0` on `ℝ^{2n}`, smooth, with
  `g = o(|X|^{−N/2})` uniformly in the direction, vanishes (`eq_zero_of_cLap_add_of_decay`): the
  coordinates of its real and imaginary parts solve the Helmholtz equation and decay;
* a null solution of `∂_X + k` or of `∂_{X|} + k` solves `Δg + k²g = 0`, since
  `(∂_X − k)(∂_X + k) = (∂_{X|} − k)(∂_{X|} + k) = −(Δ + k²)` (`cLap_add_of_cDirac_add`,
  `cLap_add_of_cDiracJ_add`);
* **a Helmholtz H-monogenic `G₁₂ = [[g₁, g₂], [g₂, g₁]]` on `ℝ^{2n}` with entries
  `o(|X|^{−N/2})` is `0`** (`helmholtzHMonogenic_liouville`): `g₁ − g₂` is a null solution of
  `∂_X + k`, `g₁ + g₂` of `∂_{X|} + k`.

The decay is measured in the norm of `ℂ_{2n}` as an operator algebra (`CliffordOpAlg`), as in the
radiation condition of `Hermitian/HelmholtzRadiation.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology ClassicalAnalysis
open scoped TensorProduct Laplacian ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔮" => CliffordOpAlg.equiv (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝒩" => ((n + 1 + n : ℕ) : ℝ)

/-! ## Null solutions of the perturbed Dirac operators solve the Helmholtz equation -/

/-- **`(∂_X − k)(∂_X + k) = −(Δ + k²)`**: a smooth null solution of `∂_X + k` on `ℝ^{2n}` solves
`Δg + k²g = 0`. -/
theorem cLap_add_of_cDirac_add {k : ℝ} {g : 𝔼 → 𝔸} (hg : PartsSmoothOn g univ)
    (h : ∀ x, cDirac g x + (k : ℂ) • g x = 0) (x : 𝔼) :
    cLap g x + ((k : ℂ) ^ 2) • g x = 0 := by
  have h0 : (fun y => cDirac g y + (k : ℂ) • g y) = 0 := funext h
  have hz : cDirac (0 : 𝔼 → 𝔸) x = 0 := by
    have := (isSmoothLocalOp_helmX isOpen_univ (n := n) 1 0).map_zero (mem_univ x)
    simpa [helmX] using this
  have e := cDirac_add_smul (hg.cDirac isOpen_univ) hg isOpen_univ (k : ℂ) (mem_univ x)
  rw [h0, hz, cDirac_cDirac_eq hg isOpen_univ (mem_univ x)] at e
  have hx : cDirac g x = -((k : ℂ) • g x) := eq_neg_of_add_eq_zero_left (h x)
  rw [hx, smul_neg, smul_smul, ← sq] at e
  rw [← neg_add] at e
  exact neg_eq_zero.1 e.symm

/-- **`(∂_{X|} − k)(∂_{X|} + k) = −(Δ + k²)`**: a smooth null solution of `∂_{X|} + k` on
`ℝ^{2n}` solves `Δg + k²g = 0`. -/
theorem cLap_add_of_cDiracJ_add {k : ℝ} {g : 𝔼 → 𝔸} (hg : PartsSmoothOn g univ)
    (h : ∀ x, cDiracJ g x + (k : ℂ) • g x = 0) (x : 𝔼) :
    cLap g x + ((k : ℂ) ^ 2) • g x = 0 := by
  have h0 : (fun y => cDiracJ g y + (k : ℂ) • g y) = 0 := funext h
  have hz : cDiracJ (0 : 𝔼 → 𝔸) x = 0 := by
    have := (isSmoothLocalOp_helmJ isOpen_univ (n := n) 1 0).map_zero (mem_univ x)
    simpa [helmJ] using this
  have e := cDiracJ_add_smul (hg.cDiracJ isOpen_univ) hg isOpen_univ (k : ℂ) (mem_univ x)
  rw [h0, hz, cDiracJ_cDiracJ_eq hg isOpen_univ (mem_univ x)] at e
  have hx : cDiracJ g x = -((k : ℂ) • g x) := eq_neg_of_add_eq_zero_left (h x)
  rw [hx, smul_neg, smul_smul, ← sq] at e
  rw [← neg_add] at e
  exact neg_eq_zero.1 e.symm

/-! ## Decaying solutions of the Helmholtz equation vanish -/

/-- The coordinates of the real and imaginary parts, real-linear on `ℂ_{2n}`. -/
private def partsCoordL : CliffordOpAlg (n + 1 + n + 1) →ₗ[ℝ]
    EuclideanCliffordCoordinates (n + 1 + n + 1) × EuclideanCliffordCoordinates (n + 1 + n + 1) where
  toFun a := (𝔈 (complexifyRe ((𝔮).symm a)), 𝔈 (complexifyIm ((𝔮).symm a)))
  map_add' a b := by simp only [map_add, Prod.mk_add_mk]
  map_smul' r a := by
    change (𝔈 (complexifyRe ((r : ℂ) • ((𝔮).symm a))), 𝔈 (complexifyIm ((r : ℂ) • ((𝔮).symm a)))) =
      r • _
    simp only [complexifyRe_smul, complexifyIm_smul, Complex.ofReal_re, Complex.ofReal_im,
      zero_smul, sub_zero, add_zero, map_smul, Prod.smul_mk]

/-- **The coordinates of the parts are bounded by the norm of `ℂ_{2n}`**. -/
private theorem exists_norm_coord_le : ∃ C, 0 ≤ C ∧ ∀ a : 𝔸,
    ‖𝔈 (complexifyRe a)‖ ≤ C * ‖𝔮 a‖ ∧ ‖𝔈 (complexifyIm a)‖ ≤ C * ‖𝔮 a‖ := by
  let T := LinearMap.toContinuousLinearMap (partsCoordL (n := n))
  refine ⟨‖T‖, norm_nonneg _, fun a => ?_⟩
  have h := T.le_opNorm (𝔮 a)
  have e : T (𝔮 a) = (𝔈 (complexifyRe a), 𝔈 (complexifyIm a)) := by
    change (𝔈 (complexifyRe ((𝔮).symm (𝔮 a))), _) = _
    simp only [AlgEquiv.symm_apply_apply]
  rw [e, Prod.norm_mk] at h
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- **A decaying smooth solution of the Helmholtz equation in `ℝᴺ`, with values in `ℝ_{0,N}`,
vanishes**: the coordinates `v` of `f` solve `Δv + k²v = 0`, Rellich's lemma gives `v = 0` off the
origin, and continuity at the origin. -/
private theorem eq_zero_of_smoothLaplacian_add {k : ℝ} (hk : k ≠ 0) {f : 𝔼 → ℛ}
    (hf : CliffordSmoothOn f univ) (hH : ∀ x, smoothLaplacian f x + (k ^ 2) • f x = 0)
    (hdec : ∀ ε > 0, ∃ R, ∀ x : 𝔼, R ≤ euclideanNorm x →
      ‖𝔈 (f x)‖ ^ 2 * euclideanNorm x ^ (n + 1 + n) ≤ ε) : f = 0 := by
  set v := cliffordCoordinatesL2 f with hv
  have hvc : ContDiff ℝ ∞ v :=
    (contDiffOn_univ.1 hf).comp (𝔢 : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) →L[ℝ] 𝔼).contDiff
  have hvH : ∀ y, Δ v y + (k ^ 2) • v y = 0 := fun y => by
    have h := congrArg 𝔈 (hH (𝔢 y))
    rw [map_add, map_smul, map_zero, smoothLaplacian, LinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] at h
    exact h
  have hv0 : ∀ y, 0 < ‖y‖ → v y = 0 := fun y hy => by
    refine eq_zero_of_helmholtz_of_decay (N := n + 1 + n + 1) (by omega) hk le_rfl
      (hvc.contDiffOn.of_le (by norm_num)) (fun z _ => hvH z) (fun ε hε => ?_) hy
    obtain ⟨R, hR⟩ := hdec ε hε
    refine ⟨R, fun z hz => ?_⟩
    have := hR (𝔢 z) (by rwa [euclideanNorm_euclideanSpaceEquiv])
    rwa [euclideanNorm_euclideanSpaceEquiv] at this
  have hvz : v = 0 := by
    refine Continuous.ext_on (dense_compl_singleton (0 : EuclideanSpace ℝ (Fin (n + 1 + n + 1))))
      hvc.continuous continuous_const fun y hy => ?_
    exact hv0 y (norm_pos_iff.2 hy)
  funext x
  have h : 𝔈 (f x) = 0 := by
    have := congrFun hvz ((𝔢).symm x)
    rwa [hv, cliffordCoordinatesL2, cliffordCoordinates_apply,
      ContinuousLinearEquiv.apply_symm_apply] at this
  simpa using congrArg (𝔈).symm h

/-- **A smooth solution of `Δg + k²g = 0` on `ℝ^{2n}` with `g = o(|X|^{−N/2})` vanishes**,
`k ≠ 0` real, `N = 2n − 1` for the paper's `n`: Rellich's lemma [ABBDeSS12b, Remark 2]. -/
theorem eq_zero_of_cLap_add_of_decay {k : ℝ} (hk : k ≠ 0) {g : 𝔼 → 𝔸}
    (hg : PartsSmoothOn g univ) (hH : ∀ x, cLap g x + ((k : ℂ) ^ 2) • g x = 0)
    (hdec : ∀ ε > 0, ∃ R, ∀ x : 𝔼, R ≤ euclideanNorm x →
      ‖𝔮 (g x)‖ ≤ ε * (euclideanNorm x ^ (𝒩 / 2))⁻¹) : g = 0 := by
  have hparts : ∀ x, smoothLaplacian (reF g) x + (k ^ 2) • reF g x = 0 ∧
      smoothLaplacian (imF g) x + (k ^ 2) • imF g x = 0 := fun x => by
    have h := hH x
    rw [cLap, ← cplx_re_im (g x), smul_cplx, cplx_add_cplx, cplx_eq_zero_iff] at h
    have hre : ((k : ℂ) ^ 2).re = k ^ 2 := by norm_cast
    have him : ((k : ℂ) ^ 2).im = 0 := by norm_cast
    simp only [hre, him, zero_smul, sub_zero, add_zero] at h
    exact h
  obtain ⟨C, hC, hCb⟩ := exists_norm_coord_le (n := n)
  have hdec' : ∀ (sel : 𝔸 → ℛ), (∀ a, ‖𝔈 (sel a)‖ ≤ C * ‖𝔮 a‖) →
      ∀ ε > 0, ∃ R, ∀ x : 𝔼, R ≤ euclideanNorm x →
        ‖𝔈 (sel (g x))‖ ^ 2 * euclideanNorm x ^ (n + 1 + n) ≤ ε := fun sel hsel ε hε => by
    obtain ⟨R, hR⟩ := hdec (Real.sqrt ε / (C + 1)) (by positivity)
    refine ⟨max R 1, fun x hx => ?_⟩
    have hx1 : 1 ≤ euclideanNorm x := le_of_max_le_right hx
    have hx0 : 0 < euclideanNorm x := by linarith
    have hb := hR x (le_of_max_le_left hx)
    have hpow : (euclideanNorm x ^ (𝒩 / 2)) ^ 2 = euclideanNorm x ^ (n + 1 + n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    have hP : 0 < euclideanNorm x ^ (𝒩 / 2) := Real.rpow_pos_of_pos hx0 _
    have h1 : ‖𝔈 (sel (g x))‖ * euclideanNorm x ^ (𝒩 / 2) ≤ C * (Real.sqrt ε / (C + 1)) := by
      calc ‖𝔈 (sel (g x))‖ * euclideanNorm x ^ (𝒩 / 2)
          ≤ C * ‖𝔮 (g x)‖ * euclideanNorm x ^ (𝒩 / 2) :=
            mul_le_mul_of_nonneg_right (hsel _) hP.le
        _ ≤ C * (Real.sqrt ε / (C + 1) * (euclideanNorm x ^ (𝒩 / 2))⁻¹) *
              euclideanNorm x ^ (𝒩 / 2) := by gcongr
        _ = C * (Real.sqrt ε / (C + 1)) := by field_simp
    have h2 : C * (Real.sqrt ε / (C + 1)) ≤ Real.sqrt ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg ε]
    have h3 := (h1.trans h2)
    have h4 : (‖𝔈 (sel (g x))‖ * euclideanNorm x ^ (𝒩 / 2)) ^ 2 ≤ ε := by
      calc (‖𝔈 (sel (g x))‖ * euclideanNorm x ^ (𝒩 / 2)) ^ 2 ≤ Real.sqrt ε ^ 2 :=
            pow_le_pow_left₀ (by positivity) h3 2
        _ = ε := Real.sq_sqrt hε.le
    rwa [mul_pow, hpow] at h4
  have hre := eq_zero_of_smoothLaplacian_add hk hg.1 (fun x => (hparts x).1)
    (hdec' complexifyRe fun a => (hCb a).1)
  have him := eq_zero_of_smoothLaplacian_add hk hg.2 (fun x => (hparts x).2)
    (hdec' complexifyIm fun a => (hCb a).2)
  funext x
  rw [← cplx_re_im (g x)]
  have h1 : complexifyRe (g x) = 0 := congrFun hre x
  have h2 : complexifyIm (g x) = 0 := congrFun him x
  rw [h1, h2, Pi.zero_apply]
  exact cplx_eq_zero_iff.2 ⟨rfl, rfl⟩

/-! ## The Liouville theorem -/

/-- **[ABBDeSS12b, Proposition 4] (Liouville), for functions**: for real `k ≠ 0`, a Helmholtz
H-monogenic `G₁₂ = [[g₁, g₂], [g₂, g₁]]` on `ℝ^{2n}`, smooth, with entries `o(|X|^{−N/2})`
uniformly in the direction (`N = 2n − 1` for the paper's `n`), is `0`. -/
theorem helmholtzHMonogenic_liouville {k : ℝ} (hk : k ≠ 0) {g₁ g₂ : 𝔼 → 𝔸}
    (h₁ : PartsSmoothOn g₁ univ) (h₂ : PartsSmoothOn g₂ univ)
    (hM : ∀ x, IsHelmholtzHMonogenicAt k g₁ g₂ x)
    (hdec : ∀ ε > 0, ∃ R, ∀ x : 𝔼, R ≤ euclideanNorm x →
      ‖𝔮 (g₁ x)‖ + ‖𝔮 (g₂ x)‖ ≤ ε * (euclideanNorm x ^ (𝒩 / 2))⁻¹) :
    g₁ = 0 ∧ g₂ = 0 := by
  set q : 𝔼 → 𝔸 := fun y => g₁ y + (-1 : ℂ) • g₂ y with hq
  set p : 𝔼 → 𝔸 := fun y => g₁ y + (1 : ℂ) • g₂ y with hp
  have hqs : PartsSmoothOn q univ := h₁.add_smul h₂ (-1)
  have hps : PartsSmoothOn p univ := h₁.add_smul h₂ 1
  have hqD : ∀ x, cDirac q x + (k : ℂ) • q x = 0 := fun x => by
    have h := ((isHelmholtzHMonogenicAt_iff k g₁ g₂ x).1 (hM x)).1
    rw [hq, cDirac_add_smul h₁ h₂ isOpen_univ (-1) (mem_univ x)]
    rw [← h]
    module
  have hpD : ∀ x, cDiracJ p x + (k : ℂ) • p x = 0 := fun x => by
    have h := ((isHelmholtzHMonogenicAt_iff k g₁ g₂ x).1 (hM x)).2
    rw [hp, cDiracJ_add_smul h₁ h₂ isOpen_univ 1 (mem_univ x)]
    rw [← h]
    module
  have hdec2 : ∀ (z : ℂ), ‖z‖ ≤ 1 → ∀ ε > 0, ∃ R, ∀ x : 𝔼, R ≤ euclideanNorm x →
      ‖𝔮 (g₁ x + z • g₂ x)‖ ≤ ε * (euclideanNorm x ^ (𝒩 / 2))⁻¹ := fun z hz ε hε => by
    obtain ⟨R, hR⟩ := hdec ε hε
    refine ⟨R, fun x hx => ?_⟩
    calc ‖𝔮 (g₁ x + z • g₂ x)‖ = ‖𝔮 (g₁ x) + z • 𝔮 (g₂ x)‖ := by rw [map_add, map_smul]
      _ ≤ ‖𝔮 (g₁ x)‖ + ‖z‖ * ‖𝔮 (g₂ x)‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ ‖𝔮 (g₁ x)‖ + ‖𝔮 (g₂ x)‖ := by
          gcongr; exact mul_le_of_le_one_left (norm_nonneg _) hz
      _ ≤ ε * (euclideanNorm x ^ (𝒩 / 2))⁻¹ := hR x hx
  have hq0 := eq_zero_of_cLap_add_of_decay hk hqs (cLap_add_of_cDirac_add hqs hqD)
    (hdec2 (-1) (by simp))
  have hp0 := eq_zero_of_cLap_add_of_decay hk hps (cLap_add_of_cDiracJ_add hps hpD)
    (hdec2 1 (by simp))
  have e1 : ∀ x, g₁ x + (-1 : ℂ) • g₂ x = 0 := fun x => congrFun hq0 x
  have e2 : ∀ x, g₁ x + (1 : ℂ) • g₂ x = 0 := fun x => congrFun hp0 x
  have hg₂ : ∀ x, g₂ x = 0 := fun x => by
    have := congrArg₂ (· - ·) (e2 x) (e1 x)
    simp only [sub_zero] at this
    have h2 : (2 : ℂ) • g₂ x = 0 := by rw [← this]; module
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine ⟨funext fun x => ?_, funext hg₂⟩
  have := e2 x
  rwa [hg₂ x, smul_zero, add_zero] at this

end CliffordAnalysis
