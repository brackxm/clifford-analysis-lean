/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianBoundaryDerivative

/-!
# The kernel `K` of [BDeSLS20, p. 10]

[BDeSLS20, §3, p. 10] (F. Brackx, H. De Schepper, R. Lávička, V. Souček, *The Cauchy integral
formula in Hermitian, quaternionic and osp(4|2) Clifford analysis*). On `ℝ^{2n}` (dimension
`n + 1 + n + 1`, the paper's `n` being `n + 1`), for the kernel `K = ∂_Z𝓔 = −∂_{Z†}𝓔†`
(`hermKernelK`, `hermKernelK_eq`, `Hermitian/HermitianCauchySplitting.lean`):

* **the closed form** (`hermKernelK_eq_of_ne_zero`): `K(w) = (2/(a_{2n}|w|^{2n+2}))(|w|²β − n Z†Z)`
  off the origin, `β = Σⱼ𝔣ⱼ†𝔣ⱼ` (`CliffordGens.spinElt`), and the printed form
  `K(w) = (2/(a_{2n}|w|^{2n+2}))(β ZZ† + (β − n) Z†Z)` (`hermKernelK_eq_spinElt_form`), through
  `ZZ† + Z†Z = |X|²` (`hermZ_mul_hermZDagger_add`);
* `∂_{Z†}𝓔 = 0 = ∂_Z𝓔†` off the origin (`hDiracZDagger_hermKernel`, `hDiracZ_hermKernelDagger`),
  so that `∂_{Z†}𝓔† = −K` (`hDiracZDagger_hermKernelDagger`);
* **`K` is h-monogenic off the origin** (`hDirac_hermKernelK`, `hMonogenic_hermKernelK`);
* **the integral identities** `∫_{∂Γ} K(X − Y) dσ_Z g = 0 = ∫_{∂Γ} K(X − Y) dσ_{Z†} g` for `g`
  h-monogenic in `Γ⁺`, `C¹` near `closure Γ⁺`, and `Y ∈ Γ⁺ ∪ Γ⁻`
  (`hIntegral_hermKernelK_hermSurface_eq_zero`, `hIntegral_hermKernelK_hermSurfaceDagger_eq_zero`),
  by the paper's route: `∂_Z`, resp. `∂_{Z†}`, in `Y` applied to the Cauchy formula (12)
  (`hermCauchy_split`) under the integral sign (`hasFDerivAt_hIntegral_smul`), with
  `∂_Z g = 0 = ∂_{Z†} g`.

The calculus is that of the Wirtinger derivatives `∂_{zₖ}`, `∂_{z̄ₖ}` of the scalar parts of
`𝓔 = Σⱼ (2zⱼ/(a|X|^{2n})) 𝔣ⱼ`, with `∂_Z(Σᵢ φᵢAᵢ) = Σᵢ Σₗ (∂_{zₗ}φᵢ) 𝔣ₗ†Aᵢ` and
`∂_{Z†}(φA) = Σₗ (∂_{z̄ₗ}φ) 𝔣ₗA` (`hDiracZDagger_smul_const`, in
`Hermitian/HermitianBoundaryDerivative.lean`).

Departures from the paper:

* the kernel is evaluated at `w = X − Y`, `X ∈ ∂Γ` and `Y` the interior (or exterior) point, as
  in `Hermitian/HermitianCauchySplitting.lean`; the paper's `K(v − z) = −∂_z E(v − z)` with `∂_z`
  acting on `z` is the library's `K(X − Y) = (∂_Z𝓔)(X − Y)`; the library's `Z = Σⱼ zⱼ𝔣ⱼ`,
  `𝓔 = 2Z/(a|X|^{2n})` and `∂_Z = Σⱼ 𝔣ⱼ†∂_{zⱼ}` have the paper's printed forms in the library's
  Witt basis (the negative of the paper's, see `Quaternionic/QuaternionicHermitianCauchy.lean`), and
  the printed closed form holds verbatim with `v − z ↦ Z(w)`, `v† − z† ↦ Z†(w)`;
* the identities are proved also for `Y ∈ Γ⁻`, where (12) gives `0`;
* `g` is any `ℂ_{2n}`-valued function, as in `Hermitian/HermitianCauchySplitting.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔖" => complexEucGens (n + 1 + (n + 1))
local notation "𝛃" => CliffordGens.spinElt (complexEucGens (n + 1 + (n + 1)))
local notation "𝔠" => EuclideanCliffordCoordinates (n + 1 + n + 1)
set_option quotPrecheck false in
local notation "σₛ" => (sphereMeasure (n + 1 + n + 1)).real univ

/-! ## Wirtinger derivatives -/

private theorem dzC_mul {f g : 𝔼 → ℂ} {x : 𝔼} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin (n + 1)) :
    dzC n (fun y => f y * g y) x k = dzC n f x k * g x + f x * dzC n g x k := by
  rw [dzC, dzC, dzC, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem dzC_const_mul {f : 𝔼 → ℂ} {x : 𝔼} (hf : DifferentiableAt ℝ f x) (c : ℂ)
    (k : Fin (n + 1)) : dzC n (fun y => c * f y) x k = c * dzC n f x k := by
  rw [dzC_mul (differentiableAt_const c) hf]
  simp [dzC]

private theorem dzbar_const_mul {f : 𝔼 → ℂ} {x : 𝔼} (hf : DifferentiableAt ℝ f x) (c : ℂ)
    (k : Fin (n + 1)) : dzbar n (fun y => c * f y) x k = c * dzbar n f x k := by
  rw [dzbar_mul (differentiableAt_const c) hf]
  simp [dzbar]

/-- `zⱼᶜ` as a continuous real-linear map. -/
private def zbarL (j : Fin (n + 1)) : 𝔼 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.castAdd (n + 1) j)) -
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.natAdd (n + 1) j))

private theorem zbarC_eq_zbarL (j : Fin (n + 1)) : zbarC n j = ⇑(zbarL j) :=
  funext fun y => by simp [zbarL, zbarC]

private theorem differentiableAt_zbarC (j : Fin (n + 1)) (x : 𝔼) :
    DifferentiableAt ℝ (zbarC n j) x := by
  rw [zbarC_eq_zbarL]; exact (zbarL j).differentiableAt

/-- `|x|^{−p}` as a complex function. -/
private def radC (p : ℕ) (x : 𝔼) : ℂ := (((euclideanNorm x ^ p)⁻¹ : ℝ) : ℂ)

private theorem hasFDerivAt_radC (p : ℕ) {x : 𝔼} (hx : x ≠ 0) :
    HasFDerivAt (radC (n := n) (p + 1))
      (Complex.ofRealCLM.comp ((-(((p + 1 : ℕ) : ℝ) * euclideanNorm x ^ (p + 1 - 1)) /
          (euclideanNorm x ^ (p + 1)) ^ 2) •
          ((1 / (2 * euclideanNorm x)) • ∑ i, (2 • x i ^ (2 - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1 + n + 1) => ℝ) i))) x := by
  have hs : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  exact Complex.ofRealCLM.hasFDerivAt.comp x
    (((hasDerivAt_pow _ (euclideanNorm x)).inv (pow_ne_zero _ hs.ne')).comp_hasFDerivAt x
      (hasFDerivAt_euclideanNorm hx))

private theorem differentiableAt_radC (p : ℕ) {x : 𝔼} (hx : x ≠ 0) :
    DifferentiableAt ℝ (radC (n := n) (p + 1)) x :=
  (hasFDerivAt_radC p hx).differentiableAt

/-- `∂_{zₖ}|x|^{−p} = −(p/2)|x|^{−p−2} zₖᶜ`. -/
private theorem dzC_radC (p : ℕ) {x : 𝔼} (hx : x ≠ 0) (k : Fin (n + 1)) :
    dzC n (radC (p + 1)) x k = -(((p + 1 : ℕ) : ℂ) / 2) * radC (p + 1 + 2) x * zbarC n k x := by
  have hs : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  rw [dzC, (hasFDerivAt_radC p hx).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, standardBasisVector, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.ofRealCLM_apply,
    radC, zbarC, add_tsub_cancel_right, nsmul_eq_mul, Nat.cast_ofNat]
  have hs' : (euclideanNorm x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  ring

/-- `∂_{z̄ₖ}|x|^{−p} = −(p/2)|x|^{−p−2} zₖ`. -/
private theorem dzbar_radC (p : ℕ) {x : 𝔼} (hx : x ≠ 0) (k : Fin (n + 1)) :
    dzbar n (radC (p + 1)) x k = -(((p + 1 : ℕ) : ℂ) / 2) * radC (p + 1 + 2) x * zC n k x := by
  have hs : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  rw [dzbar, (hasFDerivAt_radC p hx).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, standardBasisVector, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.ofRealCLM_apply,
    radC, zC, add_tsub_cancel_right, nsmul_eq_mul, Nat.cast_ofNat]
  have hs' : (euclideanNorm x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  ring

private theorem hermRadial_eq_radC (x : 𝔼) :
    hermRadial x = ((2 / σₛ : ℝ) : ℂ) * radC (n + 1 + n + 1) x := by
  rw [hermRadial, radC]; push_cast; ring

private theorem hermRadial_eq_fun :
    (hermRadial : 𝔼 → ℂ) = fun x => ((2 / σₛ : ℝ) : ℂ) * radC (n + 1 + n + 1) x :=
  funext hermRadial_eq_radC

/-- The coefficient `2(n+1)/(a|x|^{2n+2})` (library `n + 1` = paper `n`). -/
private def coefK (x : 𝔼) : ℂ := ((2 * (n + 1) / σₛ : ℝ) : ℂ) * radC (n + 1 + n + 1 + 2) x

private theorem dzC_hermRadial {x : 𝔼} (hx : x ≠ 0) (k : Fin (n + 1)) :
    dzC n hermRadial x k = -coefK x * zbarC n k x := by
  rw [hermRadial_eq_fun, dzC_const_mul (differentiableAt_radC (n + 1 + n) hx), dzC_radC _ hx,
    coefK]
  push_cast; ring

private theorem dzbar_hermRadial {x : 𝔼} (hx : x ≠ 0) (k : Fin (n + 1)) :
    dzbar n hermRadial x k = -coefK x * zC n k x := by
  rw [hermRadial_eq_fun, dzbar_const_mul (differentiableAt_radC (n + 1 + n) hx), dzbar_radC _ hx,
    coefK]
  push_cast; ring

/-! ## `∂_Z`, `∂_{Z†}` of `Σᵢ φᵢ Aᵢ` -/

private theorem hasFDerivAt_sum_smul_const {ι : Type*} [Fintype ι] {φ : ι → 𝔼 → ℂ} {x : 𝔼}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) x) (A : ι → 𝔸) :
    HasFDerivAt (fun y => cCoordEquiv n (∑ i, φ i y • A i))
      (∑ i, ((cSmulL n).flip (cCoordEquiv n (A i))).comp (fderiv ℝ (φ i) x)) x := by
  simp only [map_sum, cCoordEquiv_smul]
  exact HasFDerivAt.fun_sum fun i _ =>
    ((cSmulL n).flip (cCoordEquiv n (A i))).hasFDerivAt.comp x (hφ i).hasFDerivAt

private theorem partsDifferentiableAt_of_hasFDerivAt {F : 𝔼 → 𝔸} {x : 𝔼} {L : 𝔼 →L[ℝ] 𝔠 × 𝔠}
    (h : HasFDerivAt (fun y => cCoordEquiv n (F y)) L x) : PartsDifferentiableAt F x :=
  ⟨((ContinuousLinearMap.fst ℝ 𝔠 𝔠).hasFDerivAt.comp x h).differentiableAt,
    ((ContinuousLinearMap.snd ℝ 𝔠 𝔠).hasFDerivAt.comp x h).differentiableAt⟩

private theorem cPartial_sum_smul_const {ι : Type*} [Fintype ι] {φ : ι → 𝔼 → ℂ} {x : 𝔼}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) x) (A : ι → 𝔸) (k : Fin (n + 1 + n + 1)) :
    cPartial k (fun y => ∑ i, φ i y • A i) x =
      ∑ i, fderiv ℝ (φ i) x (standardBasisVector k) • A i := by
  rw [cPartial_of_hasFDerivAt (hasFDerivAt_sum_smul_const hφ A)]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_sum,
    cCoordEquiv_symm_cSmulL, LinearEquiv.symm_apply_apply]

private theorem partsDifferentiableAt_smul_const {φ : 𝔼 → ℂ} {x : 𝔼}
    (hφ : DifferentiableAt ℝ φ x) (A : 𝔸) : PartsDifferentiableAt (fun y => φ y • A) x := by
  have h := hasFDerivAt_sum_smul_const (ι := Unit) (fun _ => hφ) (fun _ => A)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  exact partsDifferentiableAt_of_hasFDerivAt h

/-- **`∂_Z Σᵢ φᵢ Aᵢ = Σᵢ Σₗ (∂_{zₗ}φᵢ) 𝔣ₗ† Aᵢ`**. -/
private theorem hDiracZ_sum_smul_const {ι : Type*} [Fintype ι] {φ : ι → 𝔼 → ℂ} {x : 𝔼}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) x) (A : ι → 𝔸) :
    hDiracZ (fun y => ∑ i, φ i y • A i) x =
      ∑ i, ∑ l, dzC n (φ i) x l • ((𝔖).wittDagger l * A i) := by
  rw [show (∑ i, ∑ l, dzC n (φ i) x l • ((𝔖).wittDagger l * A i)) =
      ∑ i, hDiracZ (fun y => φ i y • A i) x from
    Finset.sum_congr rfl fun i _ => (hDiracZ_smul_const (hφ i) (A i)).symm,
    hDiracZ_eq_sum (partsDifferentiableAt_of_hasFDerivAt (hasFDerivAt_sum_smul_const hφ A))]
  simp only [fun i => hDiracZ_eq_sum (partsDifferentiableAt_smul_const (hφ i) (A i)),
    cPartial_smul_const (hφ _), cPartial_sum_smul_const hφ, Finset.mul_sum]
  rw [← Finset.smul_sum, Finset.sum_comm]

/-- **`∂_{Z†} Σᵢ φᵢ Aᵢ = Σᵢ Σₗ (∂_{z̄ₗ}φᵢ) 𝔣ₗ Aᵢ`**. -/
private theorem hDiracZDagger_sum_smul_const {ι : Type*} [Fintype ι] {φ : ι → 𝔼 → ℂ} {x : 𝔼}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) x) (A : ι → 𝔸) :
    hDiracZDagger (fun y => ∑ i, φ i y • A i) x =
      ∑ i, ∑ l, dzbar n (φ i) x l • ((𝔖).witt l * A i) := by
  rw [show (∑ i, ∑ l, dzbar n (φ i) x l • ((𝔖).witt l * A i)) =
      ∑ i, hDiracZDagger (fun y => φ i y • A i) x from
    Finset.sum_congr rfl fun i _ => (hDiracZDagger_smul_const (hφ i) (A i)).symm,
    hDiracZDagger_eq_sum (partsDifferentiableAt_of_hasFDerivAt (hasFDerivAt_sum_smul_const hφ A))]
  simp only [fun i => hDiracZDagger_eq_sum (partsDifferentiableAt_smul_const (hφ i) (A i)),
    cPartial_smul_const (hφ _), cPartial_sum_smul_const hφ, Finset.mul_sum]
  rw [← Finset.smul_sum, Finset.sum_comm]

/-! ## Algebra of the Hermitean vector variables -/

private theorem sum_sum_smul_witt_mul_witt (c : ℂ) (a : Fin (n + 1) → ℂ) :
    ∑ j, ∑ l, (c * a l * a j) • ((𝔖).witt l * (𝔖).witt j) = 0 := by
  set T := ∑ j, ∑ l, (c * a l * a j) • ((𝔖).witt l * (𝔖).witt j) with hT
  have h : T = -T := by
    conv_lhs => rw [hT, Finset.sum_comm]
    simp only [hT, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(𝔖).witt_mul_witt, smul_neg, mul_right_comm c]
  have h2 : (2 : ℂ) • T = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel T
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

private theorem sum_sum_smul_wittDagger_mul_wittDagger (c : ℂ) (a : Fin (n + 1) → ℂ) :
    ∑ j, ∑ l, (c * a l * a j) • ((𝔖).wittDagger l * (𝔖).wittDagger j) = 0 := by
  set T := ∑ j, ∑ l, (c * a l * a j) • ((𝔖).wittDagger l * (𝔖).wittDagger j) with hT
  have h : T = -T := by
    conv_lhs => rw [hT, Finset.sum_comm]
    simp only [hT, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(𝔖).wittDagger_mul_wittDagger, smul_neg, mul_right_comm c]
  have h2 : (2 : ℂ) • T = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel T
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- `Σₗ zₗ zₗᶜ = |x|²`. -/
private theorem sum_zC_mul_zbarC (x : 𝔼) :
    ∑ l, zC n l x * zbarC n l x = ((euclideanNorm x ^ 2 : ℝ) : ℂ) := by
  have e : ((euclideanNormSq x : ℝ) : ℂ) = ∑ i : Fin (n + 1 + (n + 1)), ((x i : ℝ) : ℂ) ^ 2 := by
    rw [euclideanNormSq]; push_cast; rfl
  rw [sq_euclideanNorm, e, Fin.sum_univ_add (f := fun i : Fin (n + 1 + (n + 1)) => ((x i : ℝ) : ℂ) ^ 2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [zC, zbarC]
  linear_combination (-((x (Fin.natAdd (n + 1) l) : ℝ) : ℂ) ^ 2) * Complex.I_sq

private theorem hermZDagger_mul_hermZ_eq_sum (x : 𝔼) :
    hermZDagger x * hermZ x =
      ∑ j, ∑ l, (zbarC n l x * zC n j x) • ((𝔖).wittDagger l * (𝔖).witt j) := by
  rw [hermZDagger_eq_sum, hermZ_eq_sum, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [smul_mul_smul_comm]

/-- **`ZZ† + Z†Z = |X|²`**. -/
theorem hermZ_mul_hermZDagger_add (x : 𝔼) :
    hermZ x * hermZDagger x + hermZDagger x * hermZ x = ((euclideanNorm x ^ 2 : ℝ) : ℂ) • 1 := by
  rw [hermZDagger_mul_hermZ_eq_sum, hermZ_eq_sum, hermZDagger_eq_sum, Finset.sum_mul_sum,
    ← sum_zC_mul_zbarC, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  have e : ∀ l, (zC n j x • (𝔖).witt j) * (zbarC n l x • (𝔖).wittDagger l) +
      (zbarC n l x * zC n j x) • ((𝔖).wittDagger l * (𝔖).witt j) =
        (zC n j x * zbarC n l x) • (if j = l then (1 : 𝔸) else 0) := fun l => by
    rw [smul_mul_smul_comm, mul_comm (zbarC n l x), ← smul_add, (𝔖).witt_mul_wittDagger_add]
  simp only [e, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ## The closed form of `K` -/

private theorem hermKernel_eq_fun :
    (hermKernel : 𝔼 → 𝔸) = fun x => ∑ j, (hermRadial x * zC n j x) • (𝔖).witt j := by
  funext x
  rw [hermKernel_eq, hermZ_eq_sum, Finset.smul_sum]
  simp only [smul_smul]
  rfl

private theorem hermKernelDagger_eq_fun :
    (hermKernelDagger : 𝔼 → 𝔸) = fun x => ∑ j, (hermRadial x * zbarC n j x) • (𝔖).wittDagger j := by
  funext x
  rw [hermKernelDagger_eq, hermZDagger_eq_sum, Finset.smul_sum]
  simp only [smul_smul]
  rfl

/-- `K = Σⱼ Σₗ ∂_{zₗ}(2zⱼ/(a|x|^{2n})) 𝔣ₗ†𝔣ⱼ`. -/
private theorem hermKernelK_eq_sum {x : 𝔼} (hx : x ≠ 0) :
    hermKernelK x = ∑ j, ∑ l, (-coefK x * zbarC n l x * zC n j x +
      (if l = j then hermRadial x else 0)) • ((𝔖).wittDagger l * (𝔖).witt j) := by
  change hDiracZ hermKernel x = _
  rw [hermKernel_eq_fun,
    hDiracZ_sum_smul_const (φ := fun j y => hermRadial y * zC n j y)
      fun j => (differentiableAt_hermRadial hx).mul (differentiable_zC j x)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [dzC_mul (differentiableAt_hermRadial hx) (differentiable_zC j x), dzC_hermRadial hx, dzC_zC]
  split_ifs <;> ring_nf

/-- `K = −(2(n+1)/(a|x|^{2n+2})) Z†Z + (2/(a|x|^{2n})) β`. -/
private theorem hermKernelK_eq_coef {x : 𝔼} (hx : x ≠ 0) :
    hermKernelK x = (-coefK x) • (hermZDagger x * hermZ x) + hermRadial x • 𝛃 := by
  rw [hermKernelK_eq_sum hx, hermZDagger_mul_hermZ_eq_sum, CliffordGens.spinElt, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1; ring

/-- **[BDeSLS20, p. 10], the closed form of `K`**: off the origin,
`K(w) = (2/(a_{2n}|w|^{2n+2}))(|w|²β − n Z†(w)Z(w))` (the paper's `n` is the library's `n + 1`,
`a_{2n}` the area of the unit sphere of `ℝ^{2n}`). -/
theorem hermKernelK_eq_of_ne_zero {w : 𝔼} (hw : w ≠ 0) :
    hermKernelK w = ((2 / (σₛ * euclideanNorm w ^ (n + 1 + n + 1 + 2)) : ℝ) : ℂ) •
      (((euclideanNorm w ^ 2 : ℝ) : ℂ) • 𝛃 - ((n + 1 : ℕ) : ℂ) • (hermZDagger w * hermZ w)) := by
  have hs : euclideanNorm w ≠ 0 := euclideanNorm_ne_zero hw
  have hσ : σₛ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have h1 : coefK w = ((2 / (σₛ * euclideanNorm w ^ (n + 1 + n + 1 + 2)) : ℝ) : ℂ) *
      ((n + 1 : ℕ) : ℂ) := by
    rw [coefK, radC]; push_cast; ring
  have h2 : hermRadial w = ((2 / (σₛ * euclideanNorm w ^ (n + 1 + n + 1 + 2)) : ℝ) : ℂ) *
      ((euclideanNorm w ^ 2 : ℝ) : ℂ) := by
    rw [hermRadial, ← Complex.ofReal_mul]; congr 1; field_simp; ring
  rw [hermKernelK_eq_coef hw, h1, h2]
  module

/-- **[BDeSLS20, p. 10], the printed form of `K`**: off the origin,
`K(w) = (2/(a_{2n}|w|^{2n+2}))(β Z(w)Z†(w) + (β − n) Z†(w)Z(w))`, the paper's
`β(v − z)(v† − z†) + (β − n)(v† − z†)(v − z)` with `v − z ↦ Z(w)`, `v† − z† ↦ Z†(w)` (invariant
under the change of sign of the Witt basis between the paper and the library). -/
theorem hermKernelK_eq_spinElt_form {w : 𝔼} (hw : w ≠ 0) :
    hermKernelK w = ((2 / (σₛ * euclideanNorm w ^ (n + 1 + n + 1 + 2)) : ℝ) : ℂ) •
      (𝛃 * (hermZ w * hermZDagger w) +
        (𝛃 - ((n + 1 : ℕ) : ℂ) • (1 : 𝔸)) * (hermZDagger w * hermZ w)) := by
  rw [hermKernelK_eq_of_ne_zero hw, sub_mul, ← add_sub_assoc, ← mul_add, hermZ_mul_hermZDagger_add,
    mul_smul_comm, mul_one, smul_mul_assoc, one_mul]

/-! ## `∂_{Z†}𝓔 = 0 = ∂_Z𝓔†` off the origin -/

/-- **`∂_{Z†}𝓔 = 0`** off the origin: `𝓔 = 2Z/(a|X|^{2n})` and `Z² = 0`. -/
theorem hDiracZDagger_hermKernel {x : 𝔼} (hx : x ≠ 0) : hDiracZDagger hermKernel x = 0 := by
  rw [hermKernel_eq_fun,
    hDiracZDagger_sum_smul_const (φ := fun j y => hermRadial y * zC n j y)
      fun j => (differentiableAt_hermRadial hx).mul (differentiable_zC j x)]
  simp only [dzbar_mul (differentiableAt_hermRadial hx) (differentiable_zC _ x), dzbar_hermRadial hx,
    dzbar_zC, mul_zero, add_zero]
  exact sum_sum_smul_witt_mul_witt (-coefK x) fun j => zC n j x

/-- **`∂_Z𝓔† = 0`** off the origin: `𝓔† = 2Z†/(a|X|^{2n})` and `(Z†)² = 0`. -/
theorem hDiracZ_hermKernelDagger {x : 𝔼} (hx : x ≠ 0) : hDiracZ hermKernelDagger x = 0 := by
  rw [hermKernelDagger_eq_fun,
    hDiracZ_sum_smul_const (φ := fun j y => hermRadial y * zbarC n j y)
      fun j => (differentiableAt_hermRadial hx).mul (differentiableAt_zbarC j x)]
  simp only [dzC_mul (differentiableAt_hermRadial hx) (differentiableAt_zbarC _ x), dzC_hermRadial hx,
    dzC_zbarC, mul_zero, add_zero]
  exact sum_sum_smul_wittDagger_mul_wittDagger (-coefK x) fun j => zbarC n j x

/-- **`∂_{Z†}𝓔† = −K`** off the origin ([BDeSLS20, p. 10]). -/
theorem hDiracZDagger_hermKernelDagger {x : 𝔼} (hx : x ≠ 0) :
    hDiracZDagger hermKernelDagger x = (-1 : ℂ) • hermKernelK x := by
  rw [hermKernelK_eq hx, neg_one_smul, neg_neg]

/-! ## `K` is h-monogenic off the origin -/

private theorem dzC_neg (f : 𝔼 → ℂ) (x : 𝔼) (k : Fin (n + 1)) :
    dzC n (fun y => -f y) x k = -dzC n f x k := by
  rw [dzC, dzC, fderiv_fun_neg]
  simp only [neg_apply]
  ring

private theorem dzbar_neg (f : 𝔼 → ℂ) (x : 𝔼) (k : Fin (n + 1)) :
    dzbar n (fun y => -f y) x k = -dzbar n f x k := by
  rw [dzbar, dzbar, fderiv_fun_neg]
  simp only [neg_apply]
  ring

/-- The coefficient `2(n+1)(n+2)/(a|x|^{2n+4})`. -/
private def coefK2 (x : 𝔼) : ℂ :=
  ((2 * (n + 1) * (n + 2) / σₛ : ℝ) : ℂ) * radC (n + 1 + n + 1 + 1 + 1 + 2) x

private theorem coefK_eq_fun :
    (coefK : 𝔼 → ℂ) = fun x => ((2 * (n + 1) / σₛ : ℝ) : ℂ) * radC (n + 1 + n + 1 + 1 + 1) x :=
  rfl

private theorem differentiableAt_coefK {x : 𝔼} (hx : x ≠ 0) :
    DifferentiableAt ℝ (coefK (n := n)) x := by
  rw [coefK_eq_fun]
  exact (differentiableAt_radC (n + 1 + n + 1 + 1) hx).const_mul _

private theorem dzC_coefK {x : 𝔼} (hx : x ≠ 0) (k : Fin (n + 1)) :
    dzC n coefK x k = -coefK2 x * zbarC n k x := by
  rw [coefK_eq_fun, dzC_const_mul (differentiableAt_radC _ hx), dzC_radC _ hx, coefK2]
  push_cast; ring

private theorem dzbar_coefK {x : 𝔼} (hx : x ≠ 0) (k : Fin (n + 1)) :
    dzbar n coefK x k = -coefK2 x * zC n k x := by
  rw [coefK_eq_fun, dzbar_const_mul (differentiableAt_radC _ hx), dzbar_radC _ hx, coefK2]
  push_cast; ring

private theorem coefK2_mul {x : 𝔼} (hx : x ≠ 0) :
    coefK2 x * ((euclideanNorm x ^ 2 : ℝ) : ℂ) = coefK x * ((n : ℂ) + 2) := by
  have hs : euclideanNorm x ≠ 0 := euclideanNorm_ne_zero hx
  have e : ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
  rw [coefK2, coefK, radC, radC, e]
  simp only [← Complex.ofReal_mul]
  congr 1
  field_simp
  ring

/-- The scalar coefficients of `K` near a point off the origin. -/
private def kerφ (i : Fin (n + 1) ⊕ Fin (n + 1) × Fin (n + 1)) (y : 𝔼) : ℂ :=
  Sum.elim (fun _ => hermRadial y) (fun p => -coefK y * (zbarC n p.1 y * zC n p.2 y)) i

/-- The Clifford coefficients of `K`. -/
private def kerA (i : Fin (n + 1) ⊕ Fin (n + 1) × Fin (n + 1)) : 𝔸 :=
  Sum.elim (fun j => (𝔖).wittDagger j * (𝔖).witt j)
    (fun p => (𝔖).wittDagger p.1 * (𝔖).witt p.2) i

private theorem hermKernelK_eq_ker {y : 𝔼} (hy : y ≠ 0) :
    hermKernelK y = ∑ i, kerφ i y • kerA i := by
  rw [hermKernelK_eq_coef hy, hermZDagger_mul_hermZ_eq_sum, CliffordGens.spinElt]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, kerφ, kerA, Sum.elim_inl, Sum.elim_inr,
    Finset.smul_sum, smul_smul]
  exact (add_comm _ _).trans (congrArg (_ + ·) Finset.sum_comm)

private theorem differentiableAt_kerφ {y : 𝔼} (hy : y ≠ 0) (i) :
    DifferentiableAt ℝ (kerφ (n := n) i) y := by
  rcases i with j | ⟨a, b⟩
  · exact differentiableAt_hermRadial hy
  · exact (differentiableAt_coefK hy).neg.mul
      ((differentiableAt_zbarC a y).mul (differentiable_zC b y))

private theorem hDirac_congr {F G : 𝔼 → 𝔸} {Y : 𝔼} (h : F =ᶠ[𝓝 Y] G) :
    hDiracZ F Y = hDiracZ G Y ∧ hDiracZDagger F Y = hDiracZDagger G Y := by
  have h₁ : reF F =ᶠ[𝓝 Y] reF G := h.fun_comp complexifyRe
  have h₂ : imF F =ᶠ[𝓝 Y] imF G := h.fun_comp complexifyIm
  have hd : ∀ {f g : 𝔼 → EuclideanCliffordAlgebra (n + 1 + n + 1)}, f =ᶠ[𝓝 Y] g →
      smoothDirac f Y = smoothDirac g Y := fun {f g} hfg => by
    simp only [smoothDirac]
    exact Finset.sum_congr rfl fun i _ => by rw [smoothPartial_congr_of_eventuallyEq i hfg]
  have hr : ∀ {f g : 𝔼 → EuclideanCliffordAlgebra (n + 1 + n + 1)}, f =ᶠ[𝓝 Y] g →
      rotDirac (sJSpin n) f Y = rotDirac (sJSpin n) g Y := fun {f g} hfg => by
    simp only [rotDirac]
    rw [hd (f := fun y => spinAd (star (sJSpin n)) (f y))
      (g := fun y => spinAd (star (sJSpin n)) (g y)) (hfg.mono fun y hy => congrArg _ hy)]
  simp only [hDiracZ, hDiracZDagger, cDirac, cDiracJ, hd h₁, hd h₂, hr h₁, hr h₂]
  exact ⟨trivial, trivial⟩

private theorem hermKernelK_eventuallyEq {w : 𝔼} (hw : w ≠ 0) :
    (hermKernelK : 𝔼 → 𝔸) =ᶠ[𝓝 w] fun y => ∑ i, kerφ i y • kerA i := by
  filter_upwards [isOpen_ne.mem_nhds hw] with y hy
  exact hermKernelK_eq_ker hy

/-- `Z² = 0`. -/
private theorem hermZ_mul_self (x : 𝔼) : hermZ x * hermZ x = 0 := by
  have h := sum_sum_smul_witt_mul_witt (n := n) 1 fun j => zC n j x
  simp only [one_mul] at h
  rw [hermZ_eq_sum, Finset.sum_mul_sum, Finset.sum_comm, ← h]
  simp only [smul_mul_smul_comm]

private theorem sum_witt_mul_wittDagger :
    ∑ a, (𝔖).witt a * (𝔖).wittDagger a = ((n : ℂ) + 1) • (1 : 𝔸) - 𝛃 := by
  simp only [witt_mul_wittDagger_self, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, CliffordGens.spinElt]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast; rfl

private theorem sum3 (c : ℂ) (p q r : Fin (n + 1) → ℂ) (X Y W : Fin (n + 1) → 𝔸) :
    ∑ a, ∑ b, ∑ k, (c * p k * (q a * r b)) • (X k * (Y a * W b)) =
      c • ((∑ k, p k • X k) * ((∑ a, q a • Y a) * ∑ b, r b • W b)) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
  congr 1; ring

/-- `(Z†)² = 0`. -/
private theorem hermZDagger_mul_self (x : 𝔼) : hermZDagger x * hermZDagger x = 0 := by
  have h := sum_sum_smul_wittDagger_mul_wittDagger (n := n) 1 fun j => zbarC n j x
  simp only [one_mul] at h
  rw [hermZDagger_eq_sum, Finset.sum_mul_sum, Finset.sum_comm, ← h]
  simp only [smul_mul_smul_comm]

/-- **`∂_Z K = 0`** off the origin. -/
private theorem hDiracZ_hermKernelK {w : 𝔼} (hw : w ≠ 0) : hDiracZ hermKernelK w = 0 := by
  rw [(hDirac_congr (hermKernelK_eventuallyEq hw)).1,
    hDiracZ_sum_smul_const (differentiableAt_kerφ hw), Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hd2 : ∀ a b k, dzC n (kerφ (Sum.inr (a, b))) w k =
      coefK2 w * zbarC n k w * (zbarC n a w * zC n b w) -
        coefK w * (zbarC n a w * (if k = b then 1 else 0)) := fun a b k => by
    change dzC n (fun y => -coefK y * (zbarC n a y * zC n b y)) w k = _
    rw [dzC_mul (f := fun y => -coefK y) (g := fun y => zbarC n a y * zC n b y)
      (differentiableAt_coefK hw).neg ((differentiableAt_zbarC a w).mul (differentiable_zC b w)),
      dzC_mul (f := zbarC n a) (g := zC n b) (differentiableAt_zbarC a w) (differentiable_zC b w),
      dzC_zbarC, dzC_zC, dzC_neg, dzC_coefK hw]
    ring
  have hd1 : ∀ j k, dzC n (kerφ (Sum.inl j)) w k = -coefK w * zbarC n k w := fun j k =>
    dzC_hermRadial hw k
  simp only [hd1, hd2, kerA, Sum.elim_inl, Sum.elim_inr, sub_smul, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hB : ∑ a, ∑ b, ∑ k, (coefK2 w * zbarC n k w * (zbarC n a w * zC n b w)) •
      ((𝔖).wittDagger k * ((𝔖).wittDagger a * (𝔖).witt b)) = 0 := by
    have h3 := sum3 (coefK2 w) (fun k => zbarC n k w) (fun a => zbarC n a w) (fun b => zC n b w)
      (𝔖).wittDagger (𝔖).wittDagger (𝔖).witt
    simp only at h3
    rw [h3, ← hermZDagger_eq_sum, ← hermZ_eq_sum, ← mul_assoc,
      hermZDagger_mul_self, zero_mul, smul_zero]
  have hC : ∑ a, ∑ b, (coefK w * zbarC n a w) •
      ((𝔖).wittDagger b * ((𝔖).wittDagger a * (𝔖).witt b)) =
      ∑ j, ∑ l, (-coefK w * zbarC n l w) •
        ((𝔖).wittDagger l * ((𝔖).wittDagger j * (𝔖).witt j)) := by
    rw [Finset.sum_comm (f := fun j l => (-coefK w * zbarC n l w) •
      ((𝔖).wittDagger l * ((𝔖).wittDagger j * (𝔖).witt j)))]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have key : (𝔖).wittDagger b * ((𝔖).wittDagger a * (𝔖).witt b) +
        (𝔖).wittDagger a * ((𝔖).wittDagger b * (𝔖).witt b) = 0 := by
      rw [← mul_assoc, ← mul_assoc, ← add_mul, (𝔖).wittDagger_anticomm b a, zero_mul]
    rw [show -coefK w * zbarC n a w = -(coefK w * zbarC n a w) by ring, neg_smul]
    exact eq_neg_of_add_eq_zero_left (by rw [← smul_add, key, smul_zero])
  rw [hB, hC, zero_sub, add_neg_cancel]

/-- **`∂_{Z†} K = 0`** off the origin. -/
private theorem hDiracZDagger_hermKernelK {w : 𝔼} (hw : w ≠ 0) :
    hDiracZDagger hermKernelK w = 0 := by
  rw [(hDirac_congr (hermKernelK_eventuallyEq hw)).2,
    hDiracZDagger_sum_smul_const (differentiableAt_kerφ hw), Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  have hd2 : ∀ a b k, dzbar n (kerφ (Sum.inr (a, b))) w k =
      coefK2 w * zC n k w * (zbarC n a w * zC n b w) -
        coefK w * ((if k = a then 1 else 0) * zC n b w) := fun a b k => by
    change dzbar n (fun y => -coefK y * (zbarC n a y * zC n b y)) w k = _
    rw [dzbar_mul (f := fun y => -coefK y) (g := fun y => zbarC n a y * zC n b y)
      (differentiableAt_coefK hw).neg ((differentiableAt_zbarC a w).mul (differentiable_zC b w)),
      dzbar_mul (f := zbarC n a) (g := zC n b) (differentiableAt_zbarC a w) (differentiable_zC b w),
      dzbar_zbarC, dzbar_zC, dzbar_neg, dzbar_coefK hw]
    ring
  have hd1 : ∀ j k, dzbar n (kerφ (Sum.inl j)) w k = -coefK w * zC n k w := fun j k =>
    dzbar_hermRadial hw k
  simp only [hd1, hd2, kerA, Sum.elim_inl, Sum.elim_inr, sub_smul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hA : ∑ j, ∑ l, (-coefK w * zC n l w) • ((𝔖).witt l * ((𝔖).wittDagger j * (𝔖).witt j)) =
      (-coefK w) • (hermZ w * 𝛃) := by
    rw [hermZ_eq_sum, CliffordGens.spinElt, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, smul_smul]
  have hB : ∑ a, ∑ b, ∑ k, (coefK2 w * zC n k w * (zbarC n a w * zC n b w)) •
      ((𝔖).witt k * ((𝔖).wittDagger a * (𝔖).witt b)) =
      coefK2 w • (hermZ w * (hermZDagger w * hermZ w)) := by
    have h3 := sum3 (coefK2 w) (fun k => zC n k w) (fun a => zbarC n a w) (fun b => zC n b w)
      (𝔖).witt (𝔖).wittDagger (𝔖).witt
    simp only at h3
    rw [h3, ← hermZDagger_eq_sum, ← hermZ_eq_sum]
  have hC : ∑ a, ∑ b, (coefK w * zC n b w) • ((𝔖).witt a * ((𝔖).wittDagger a * (𝔖).witt b)) =
      coefK w • ((∑ a, (𝔖).witt a * (𝔖).wittDagger a) * hermZ w) := by
    rw [hermZ_eq_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_smul_comm, smul_smul, mul_assoc, mul_comm (coefK w)]
  have hZZ : hermZ w * (hermZDagger w * hermZ w) = ((euclideanNorm w ^ 2 : ℝ) : ℂ) • hermZ w := by
    rw [← mul_assoc, eq_sub_of_add_eq (hermZ_mul_hermZDagger_add w), sub_mul, mul_assoc,
      hermZ_mul_self, mul_zero, sub_zero, smul_mul_assoc, one_mul]
  have hβ : hermZ w * 𝛃 = 𝛃 * hermZ w + hermZ w := by
    rw [spinElt_mul_hermZ]; abel
  rw [hA, hB, hC, sum_witt_mul_wittDagger, hβ, hZZ, smul_smul, coefK2_mul hw]
  simp only [sub_mul, smul_mul_assoc, one_mul]
  module

/-- **[BDeSLS20, p. 10]: `K` is h-monogenic off the origin**: `∂_Z K = 0 = ∂_{Z†} K`. -/
theorem hDirac_hermKernelK {w : 𝔼} (hw : w ≠ 0) :
    hDiracZ hermKernelK w = 0 ∧ hDiracZDagger hermKernelK w = 0 :=
  ⟨hDiracZ_hermKernelK hw, hDiracZDagger_hermKernelK hw⟩

/-- **[BDeSLS20, p. 10]: `K` is h-monogenic off the origin** in the real form `∂_X K = 0`,
`∂_{X|} K = 0`. -/
theorem hMonogenic_hermKernelK {w : 𝔼} (hw : w ≠ 0) :
    cDirac hermKernelK w = 0 ∧ cDiracJ hermKernelK w = 0 :=
  (cDirac_eq_zero_and_iff _ w).2 (hDirac_hermKernelK hw)

/-! ## The integral identities of p. 10 -/

section Integral

variable {D : SmoothDomain (n + 1 + n + 1)}

private theorem integrable_sum_smul {ι : Type*} [Fintype ι] {φ : ι → 𝔼 → ℂ}
    (hφ : ∀ i, ContinuousOn (φ i) {x | x ≠ 0}) {C : ι → 𝔼₂ → 𝔸}
    (hC : ∀ i, ContinuousOn (fun ζ => cCoordEquiv n (C i ζ)) D.boundary) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    Integrable (fun ζ => cCoordEquiv n (∑ i, φ i (𝔢 ζ - Y) • C i ζ)) D.surfaceMeasure := by
  simp only [map_sum]
  exact integrable_finsetSum _ fun i _ => integrable_cCoordEquiv_smul D (hφ i) (hC i) hY

private theorem cInt_of_integrable {F : 𝔼₂ → 𝔸}
    (h : Integrable (fun ζ => cCoordEquiv n (F ζ)) D.surfaceMeasure) : CInt D.surfaceMeasure F :=
  ⟨(ContinuousLinearMap.fst ℝ 𝔠 𝔠).integrable_comp h,
    (ContinuousLinearMap.snd ℝ 𝔠 𝔠).integrable_comp h⟩

private theorem continuousOn_neg_fderiv {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ {x | x ≠ 0})
    (k : Fin (n + 1 + n + 1)) :
    ContinuousOn (fun x => -fderiv ℝ φ x (standardBasisVector k)) {x | x ≠ 0} :=
  ((hφ.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl).clm_apply continuousOn_const).neg

/-- **Differentiation of a Cauchy-type representation under the integral sign**: if
`F(Y') = ∫_{∂Γ} Σᵢ φᵢ(ζ − Y') Cᵢ(ζ) dσ` near `Y ∉ ∂Γ`, with `φᵢ` of class `C¹` off the origin and
`Cᵢ` continuous on `∂Γ`, then `∂ₖF(Y) = ∫_{∂Γ} Σᵢ (−∂ₖφᵢ)(ζ − Y) Cᵢ(ζ) dσ`. -/
private theorem cPartial_eq_of_rep {ι : Type*} [Fintype ι] {φ : ι → 𝔼 → ℂ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) {x | x ≠ 0}) {C : ι → 𝔼₂ → 𝔸}
    (hC : ∀ i, ContinuousOn (fun ζ => cCoordEquiv n (C i ζ)) D.boundary) {F : 𝔼 → 𝔸} {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) {L : 𝔼 →L[ℝ] 𝔠 × 𝔠}
    (hF : HasFDerivAt (fun y => cCoordEquiv n (F y)) L Y)
    (hrep : ∀ᶠ Y' in 𝓝 Y, hIntegral D (fun ζ => ∑ i, φ i (𝔢 ζ - Y') • C i ζ) = F Y')
    (k : Fin (n + 1 + n + 1)) :
    cPartial k F Y = hIntegral D (fun ζ =>
      ∑ i, (-fderiv ℝ (φ i) (𝔢 ζ - Y) (standardBasisVector k)) • C i ζ) := by
  have hU' : IsOpen (domainBoundary D)ᶜ := (isClosed_domainBoundary D).isOpen_compl
  choose hint hD using fun i => hasFDerivAt_hIntegral_smul D (hφ i) (hC i) hY
  set Lζ : ι → 𝔼₂ → (𝔼 →L[ℝ] 𝔠 × 𝔠) := fun i ζ =>
    ((cSmulL n).flip (D.boundary.indicator (fun ζ => cCoordEquiv n (C i ζ)) ζ)).comp
      (fderiv ℝ (fun Y' => φ i (𝔢 ζ - Y')) Y) with hLζ
  have hΦ : HasFDerivAt
      (fun Y' => cCoordEquiv n (hIntegral D fun ζ => ∑ i, φ i (𝔢 ζ - Y') • C i ζ))
      (∑ i, ∫ ζ, Lζ i ζ ∂D.surfaceMeasure) Y := by
    refine (HasFDerivAt.fun_sum fun i _ => hD i).congr_of_eventuallyEq ?_
    filter_upwards [hU'.mem_nhds hY] with Y' hY'
    have hi := fun i => integrable_cCoordEquiv_smul D (hφ i).continuousOn (hC i) hY'
    rw [cCoordEquiv_hIntegral D (integrable_sum_smul (fun i => (hφ i).continuousOn) hC hY')]
    simp only [map_sum]
    rw [integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_congr rfl fun i _ => (cCoordEquiv_hIntegral D (hi i)).symm
  have hL : L = ∑ i, ∫ ζ, Lζ i ζ ∂D.surfaceMeasure :=
    hF.unique (hΦ.congr_of_eventuallyEq (hrep.mono fun Y' h => by simp only [h]))
  have hpt : ∀ i, (fun ζ => Lζ i ζ (standardBasisVector k)) =ᵐ[D.surfaceMeasure]
      fun ζ => cCoordEquiv n ((-fderiv ℝ (φ i) (𝔢 ζ - Y) (standardBasisVector k)) • C i ζ) :=
    fun i => by
      filter_upwards [D.ae_mem_boundary] with ζ hζ
      have hd : HasFDerivAt (fun Y' => φ i (𝔢 ζ - Y'))
          ((fderiv ℝ (φ i) (𝔢 ζ - Y)).comp (-ContinuousLinearMap.id ℝ 𝔼)) Y :=
        (((hφ i).differentiableOn one_ne_zero).differentiableAt
          (isOpen_ne.mem_nhds (sub_ne_zero_of_mem_boundary D hY hζ))).hasFDerivAt.comp Y
            ((hasFDerivAt_id Y).const_sub _)
      simp only [hLζ, indicator_of_mem hζ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, hd.fderiv, neg_apply, ContinuousLinearMap.id_apply,
        map_neg, cCoordEquiv_smul]
  rw [cPartial_of_hasFDerivAt hF, hL]
  apply (cCoordEquiv n).injective
  rw [LinearEquiv.apply_symm_apply, sum_apply,
    cCoordEquiv_hIntegral D (integrable_sum_smul (fun i => continuousOn_neg_fderiv (hφ i) k) hC hY)]
  simp only [map_sum]
  rw [integral_finsetSum _ fun i _ =>
    integrable_cCoordEquiv_smul D (continuousOn_neg_fderiv (hφ i) k) (hC i) hY]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.integral_apply (hint i)]
  exact integral_congr_ae (hpt i)

/-- The scalar parts of `𝓔` and `𝓔†`. -/
private def repφ (i : Fin (n + 1) ⊕ Fin (n + 1)) (x : 𝔼) : ℂ :=
  Sum.elim (fun j => hermRadial x * zC n j x) (fun j => hermRadial x * zbarC n j x) i

/-- The boundary parts of `(𝓔 dσ_Z − 𝓔† dσ_{Z†}) g`. -/
private def repC (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (i : Fin (n + 1) ⊕ Fin (n + 1))
    (ζ : 𝔼₂) : 𝔸 :=
  Sum.elim (fun j => (𝔖).witt j * hermSurface D ζ * g (𝔢 ζ))
    (fun j => (-1 : ℂ) • ((𝔖).wittDagger j * hermSurfaceDagger D ζ * g (𝔢 ζ))) i

private theorem repφ_contDiffOn (i) : ContDiffOn ℝ 1 (repφ (n := n) i) {x | x ≠ 0} := by
  rcases i with j | j
  · exact contDiffOn_hermRadial_mul (contDiff_zC j)
  · exact contDiffOn_hermRadial_mul (contDiff_zbarC j)

private theorem repC_continuousOn {U : Set 𝔼} (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (i) :
    ContinuousOn (fun ζ => cCoordEquiv n (repC D g i ζ)) D.boundary := by
  have hgt := hg.cCont_trace hsub
  rcases i with j | j
  · exact (((cCont_const ((𝔖).witt j)).mul cCont_hermSurface).mul hgt).cCoordEquiv
  · exact ((((cCont_const ((𝔖).wittDagger j)).mul cCont_hermSurfaceDagger).mul hgt).smul
      (-1 : ℂ)).cCoordEquiv

private theorem sum_repφ_repC (g : 𝔼 → 𝔸) (x : 𝔼) (ζ : 𝔼₂) :
    ∑ i, repφ i x • repC D g i ζ =
      hermKernel x * hermSurface D ζ * g (𝔢 ζ) -
        hermKernelDagger x * hermSurfaceDagger D ζ * g (𝔢 ζ) := by
  rw [hermKernel_eq_fun, hermKernelDagger_eq_fun, Fintype.sum_sum_type]
  simp only [repφ, repC, Sum.elim_inl, Sum.elim_inr, Finset.sum_mul, smul_mul_assoc, neg_smul,
    one_smul, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

open Classical in
/-- (12) in the summed form. -/
private theorem hIntegral_rep {U : Set 𝔼} {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    hIntegral D (fun ζ => ∑ i, repφ i (𝔢 ζ - Y) • repC D g i ζ) =
      if Y ∈ domainInner D then hermConst n • g Y else 0 := by
  have hbY : Y ∉ domainBoundary D := hY.elim (notMem_domainBoundary_of_mem_domainInner D)
    (notMem_domainBoundary_of_mem_domainOuter D)
  have hgt := hg.cCont_trace hsub
  have hA := CCont.cInt_surface (((cCont_hermKernel_trace hbY).mul
    (cCont_hermSurface (D := D))).mul hgt)
  have hB := CCont.cInt_surface (((cCont_hermKernelDagger_trace hbY).mul
    (cCont_hermSurfaceDagger (D := D))).mul hgt)
  rw [← hermCauchy_split hY hU hsub hg hmon]
  simp only [sum_repφ_repC, hIntegral_eq_cInt]
  exact cInt_sub hA hB

/-- **Applying `Σₖ Bₖ∂ₖ` to (12)**: for an operator `Σₖ Bₖ∂ₖ` annihilating `g` in `Γ⁺` and
`Y ∈ Γ⁺ ∪ Γ⁻`, `Σₖ Bₖ ∫_{∂Γ} ∂ₖ^Y[(𝓔(X − Y) dσ_Z − 𝓔†(X − Y) dσ_{Z†}) g] = 0`. -/
private theorem sum_mul_hIntegral_eq_zero (B : Fin (n + 1 + n + 1) → 𝔸) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0)
    (hB : ∀ x ∈ domainInner D, ∑ k, B k * cPartial k g x = 0) :
    ∑ k, B k * hIntegral D (fun ζ => ∑ i,
      (-fderiv ℝ (repφ i) (𝔢 ζ - Y) (standardBasisVector k)) • repC D g i ζ) = 0 := by
  have hbY : Y ∉ domainBoundary D := hY.elim (notMem_domainBoundary_of_mem_domainInner D)
    (notMem_domainBoundary_of_mem_domainOuter D)
  have hC := repC_continuousOn hsub hg
  rcases hY with hY | hY
  · have hg' := hg.hasFDerivAt hU (hsub (subset_closure hY))
    have hcg : HasFDerivAt (fun Y' => cCoordEquiv n (hermConst n • g Y'))
        ((cSmulL n (hermConst n)).comp (fderiv ℝ (fun y => cCoordEquiv n (g y)) Y)) Y := by
      simp only [cCoordEquiv_smul]
      exact (cSmulL n (hermConst n)).hasFDerivAt.comp Y hg'
    have hrep : ∀ᶠ Y' in 𝓝 Y, hIntegral D (fun ζ => ∑ i, repφ i (𝔢 ζ - Y') • repC D g i ζ) =
        hermConst n • g Y' := by
      filter_upwards [(isOpen_domainInner D).mem_nhds hY] with Y' hY'
      rw [hIntegral_rep (Or.inl hY') hU hsub hg hmon]
      simp only [hY', ↓reduceIte]
    have e : ∀ k, cPartial k (fun Y' => hermConst n • g Y') Y = hermConst n • cPartial k g Y :=
      fun k => by
        rw [cPartial_of_hasFDerivAt hcg, cPartial_of_hasFDerivAt hg', ContinuousLinearMap.comp_apply,
          cCoordEquiv_symm_cSmulL]
    simp only [← cPartial_eq_of_rep repφ_contDiffOn hC hbY hcg hrep, e, mul_smul_comm,
      ← Finset.smul_sum, hB Y hY, smul_zero]
  · have hz : HasFDerivAt (fun Y' => cCoordEquiv n ((fun _ => (0 : 𝔸)) Y')) (0 : 𝔼 →L[ℝ] 𝔠 × 𝔠) Y :=
      hasFDerivAt_const _ _
    have hrep : ∀ᶠ Y' in 𝓝 Y, hIntegral D (fun ζ => ∑ i, repφ i (𝔢 ζ - Y') • repC D g i ζ) =
        (fun _ => (0 : 𝔸)) Y' := by
      filter_upwards [(isOpen_domainOuter D).mem_nhds hY] with Y' hY'
      have hn : Y' ∉ domainInner D := fun h =>
        notMem_closure_domainInner_of_mem_domainOuter D hY' (subset_closure h)
      rw [hIntegral_rep (Or.inr hY') hU hsub hg hmon]
      simp only [hn, ↓reduceIte]
    simp only [← cPartial_eq_of_rep repφ_contDiffOn hC hbY hz hrep, cPartial_of_hasFDerivAt hz,
      zero_apply, map_zero, mul_zero, Finset.sum_const_zero]

/-- The kernels behind the summed form, as derivatives: off the boundary point,
`Σᵢ (−∂ₖφᵢ)(x) Cᵢ = −(∂ₖ𝓔)(x) dσ_Z g + (∂ₖ𝓔†)(x) dσ_{Z†} g`. -/
private theorem sum_neg_fderiv_repφ {x : 𝔼} (hx : x ≠ 0) (g : 𝔼 → 𝔸) (ζ : 𝔼₂)
    (k : Fin (n + 1 + n + 1)) :
    ∑ i, (-fderiv ℝ (repφ i) x (standardBasisVector k)) • repC D g i ζ =
      (-1 : ℂ) • (cPartial k hermKernel x * hermSurface D ζ * g (𝔢 ζ)) +
        cPartial k hermKernelDagger x * hermSurfaceDagger D ζ * g (𝔢 ζ) := by
  have hd1 : ∀ j, DifferentiableAt ℝ (fun y => hermRadial y * zC n j y) x := fun j =>
    (differentiableAt_hermRadial hx).mul (differentiable_zC j x)
  have hd2 : ∀ j, DifferentiableAt ℝ (fun y => hermRadial y * zbarC n j y) x := fun j =>
    (differentiableAt_hermRadial hx).mul (differentiableAt_zbarC j x)
  have e1 : ∀ j, repφ (n := n) (Sum.inl j) = fun y => hermRadial y * zC n j y := fun j => rfl
  have e2 : ∀ j, repφ (n := n) (Sum.inr j) = fun y => hermRadial y * zbarC n j y := fun j => rfl
  rw [hermKernel_eq_fun, hermKernelDagger_eq_fun, cPartial_sum_smul_const hd1,
    cPartial_sum_smul_const hd2, Fintype.sum_sum_type]
  simp only [e1, e2, repC, Sum.elim_inl, Sum.elim_inr, Finset.sum_mul, smul_mul_assoc, smul_smul,
    Finset.smul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> congr 1 <;> ring

private theorem partsDifferentiableAt_hermKernel {x : 𝔼} (hx : x ≠ 0) :
    PartsDifferentiableAt (hermKernel (n := n)) x := by
  rw [hermKernel_eq_fun]
  exact partsDifferentiableAt_of_hasFDerivAt (hasFDerivAt_sum_smul_const
    (φ := fun j y => hermRadial y * zC n j y)
    (fun j => (differentiableAt_hermRadial hx).mul (differentiable_zC j x)) _)

private theorem partsDifferentiableAt_hermKernelDagger {x : 𝔼} (hx : x ≠ 0) :
    PartsDifferentiableAt (hermKernelDagger (n := n)) x := by
  rw [hermKernelDagger_eq_fun]
  exact partsDifferentiableAt_of_hasFDerivAt (hasFDerivAt_sum_smul_const
    (φ := fun j y => hermRadial y * zbarC n j y)
    (fun j => (differentiableAt_hermRadial hx).mul (differentiableAt_zbarC j x)) _)

/-- The common last step: move `Σₖ Bₖ` under the integral and read off the kernels. -/
private theorem hIntegral_op_eq {B : Fin (n + 1 + n + 1) → 𝔸} {U : Set 𝔼} {Y : 𝔼}
    (hbY : Y ∉ domainBoundary D) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) :
    ∑ k, B k * hIntegral D (fun ζ => ∑ i,
      (-fderiv ℝ (repφ i) (𝔢 ζ - Y) (standardBasisVector k)) • repC D g i ζ) =
    hIntegral D (fun ζ =>
      (-1 : ℂ) • ((∑ k, B k * cPartial k hermKernel (𝔢 ζ - Y)) * hermSurface D ζ * g (𝔢 ζ)) +
        (∑ k, B k * cPartial k hermKernelDagger (𝔢 ζ - Y)) * hermSurfaceDagger D ζ * g (𝔢 ζ)) := by
  have hC := repC_continuousOn hsub hg
  have hI : ∀ k, CInt D.surfaceMeasure (fun ζ => ∑ i,
      (-fderiv ℝ (repφ i) (𝔢 ζ - Y) (standardBasisVector k)) • repC D g i ζ) := fun k =>
    cInt_of_integrable (integrable_sum_smul (fun i => continuousOn_neg_fderiv (repφ_contDiffOn i) k)
      hC hbY)
  calc _ = ∑ k, hIntegral D (fun ζ => B k * ∑ i,
          (-fderiv ℝ (repφ i) (𝔢 ζ - Y) (standardBasisVector k)) • repC D g i ζ) :=
        Finset.sum_congr rfl fun k _ => (cInt_mul_left _ (hI k)).symm
    _ = hIntegral D (fun ζ => ∑ k, B k * ∑ i,
          (-fderiv ℝ (repφ i) (𝔢 ζ - Y) (standardBasisVector k)) • repC D g i ζ) :=
        (cInt_sum _ fun k => (hI k).mul_left (B k)).symm
    _ = _ := hIntegral_congr_ae (by
        filter_upwards [D.ae_mem_boundary] with ζ hζ
        simp only [sum_neg_fderiv_repφ (sub_ne_zero_of_mem_boundary D hbY hζ) g ζ, mul_add, mul_smul_comm,
          Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_mul, mul_assoc])

private theorem CInt.congr_ae' {F G : 𝔼₂ → 𝔸} (hF : CInt D.surfaceMeasure F)
    (h : F =ᵐ[D.surfaceMeasure] G) : CInt D.surfaceMeasure G :=
  ⟨hF.1.congr (h.mono fun ζ hζ => by simp only [reF, hζ]),
    hF.2.congr (h.mono fun ζ hζ => by simp only [imF, hζ])⟩

private theorem continuousOn_kerφ (i : Fin (n + 1) ⊕ Fin (n + 1) × Fin (n + 1)) :
    ContinuousOn (kerφ (n := n) i) {x | x ≠ 0} := fun _ hx =>
  (differentiableAt_kerφ hx i).continuousAt.continuousWithinAt

/-- `ζ ↦ K(ζ − Y) S(ζ) g(ζ)` is integrable on `∂Γ` for `S` continuous. -/
private theorem cInt_hermKernelK {U : Set 𝔼} {Y : 𝔼} (hbY : Y ∉ domainBoundary D)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) (S : 𝔼₂ → 𝔸)
    (hS : CCont D.boundary S) :
    CInt D.surfaceMeasure (fun ζ => hermKernelK (𝔢 ζ - Y) * S ζ * g (𝔢 ζ)) := by
  have hgt := hg.cCont_trace hsub
  refine CInt.congr_ae' (cInt_of_integrable (integrable_sum_smul (φ := kerφ)
    (C := fun i ζ => kerA i * S ζ * g (𝔢 ζ)) continuousOn_kerφ
    (fun i => (((cCont_const (kerA i)).mul hS).mul hgt).cCoordEquiv) hbY)) ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  rw [hermKernelK_eq_ker (sub_ne_zero_of_mem_boundary D hbY hζ), Finset.sum_mul, Finset.sum_mul]
  simp only [smul_mul_assoc]

private theorem sum_opZ {F : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x) :
    ∑ k, ((1 / 2 : ℂ) • hermZDagger (standardBasisVector k)) * cPartial k F x = hDiracZ F x := by
  rw [hDiracZ_eq_sum hF, Finset.smul_sum]
  simp only [smul_mul_assoc]

private theorem sum_opZDagger {F : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x) :
    ∑ k, ((1 / 2 : ℂ) • hermZ (standardBasisVector k)) * cPartial k F x = hDiracZDagger F x := by
  rw [hDiracZDagger_eq_sum hF, Finset.smul_sum]
  simp only [smul_mul_assoc]

/-- **[BDeSLS20, p. 10], first identity**: for `g` h-monogenic in `Γ⁺` and of class `C¹` near
`closure Γ⁺`, and `Y ∈ Γ⁺ ∪ Γ⁻`, `∫_{∂Γ} K(X − Y) dσ_Z g(X) = 0`, `K = ∂_Z𝓔`: `∂_Z` (in `Y`) of
the Cauchy formula (12) under the integral sign, with `∂_Z g = 0` and `∂_Z𝓔† = 0`. -/
theorem hIntegral_hermKernelK_hermSurface_eq_zero {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    hIntegral D (fun ζ => hermKernelK (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) = 0 := by
  have hbY : Y ∉ domainBoundary D := hY.elim (notMem_domainBoundary_of_mem_domainInner D)
    (notMem_domainBoundary_of_mem_domainOuter D)
  have h := sum_mul_hIntegral_eq_zero _ hY hU hsub hg hmon fun x hx => by
    rw [sum_opZ (hg.partsDifferentiableAt hU (hsub (subset_closure hx)))]
    exact ((cDirac_eq_zero_and_iff g x).1 (hmon x hx)).1
  rw [hIntegral_op_eq hbY hsub hg] at h
  have e : hIntegral D (fun ζ =>
      (-1 : ℂ) • ((∑ k, ((1 / 2 : ℂ) • hermZDagger (standardBasisVector k)) *
          cPartial k hermKernel (𝔢 ζ - Y)) * hermSurface D ζ * g (𝔢 ζ)) +
        (∑ k, ((1 / 2 : ℂ) • hermZDagger (standardBasisVector k)) *
          cPartial k hermKernelDagger (𝔢 ζ - Y)) * hermSurfaceDagger D ζ * g (𝔢 ζ)) =
      hIntegral D (fun ζ => (-1 : ℂ) • (hermKernelK (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ))) := by
    refine hIntegral_congr_ae ?_
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    have hne := sub_ne_zero_of_mem_boundary D hbY hζ
    rw [sum_opZ (partsDifferentiableAt_hermKernel hne),
      sum_opZ (partsDifferentiableAt_hermKernelDagger hne), hDiracZ_hermKernelDagger hne,
      zero_mul, zero_mul, add_zero]
    rfl
  rw [e, hIntegral_eq_cInt, cInt_smul _ (cInt_hermKernelK hbY hsub hg _ cCont_hermSurface)] at h
  exact (smul_eq_zero.1 h).resolve_left (by norm_num)

/-- **[BDeSLS20, p. 10], second identity**: for `g` h-monogenic in `Γ⁺` and of class `C¹` near
`closure Γ⁺`, and `Y ∈ Γ⁺ ∪ Γ⁻`, `∫_{∂Γ} K(X − Y) dσ_{Z†} g(X) = 0`: `∂_{Z†}` (in `Y`) of (12)
under the integral sign, with `∂_{Z†} g = 0`, `∂_{Z†}𝓔 = 0` and `∂_{Z†}𝓔† = −K`. -/
theorem hIntegral_hermKernelK_hermSurfaceDagger_eq_zero {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    hIntegral D (fun ζ => hermKernelK (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) = 0 := by
  have hbY : Y ∉ domainBoundary D := hY.elim (notMem_domainBoundary_of_mem_domainInner D)
    (notMem_domainBoundary_of_mem_domainOuter D)
  have h := sum_mul_hIntegral_eq_zero _ hY hU hsub hg hmon fun x hx => by
    rw [sum_opZDagger (hg.partsDifferentiableAt hU (hsub (subset_closure hx)))]
    exact ((cDirac_eq_zero_and_iff g x).1 (hmon x hx)).2
  rw [hIntegral_op_eq hbY hsub hg] at h
  have e : hIntegral D (fun ζ =>
      (-1 : ℂ) • ((∑ k, ((1 / 2 : ℂ) • hermZ (standardBasisVector k)) *
          cPartial k hermKernel (𝔢 ζ - Y)) * hermSurface D ζ * g (𝔢 ζ)) +
        (∑ k, ((1 / 2 : ℂ) • hermZ (standardBasisVector k)) *
          cPartial k hermKernelDagger (𝔢 ζ - Y)) * hermSurfaceDagger D ζ * g (𝔢 ζ)) =
      hIntegral D (fun ζ => (-1 : ℂ) • (hermKernelK (𝔢 ζ - Y) * hermSurfaceDagger D ζ *
        g (𝔢 ζ))) := by
    refine hIntegral_congr_ae ?_
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    have hne := sub_ne_zero_of_mem_boundary D hbY hζ
    rw [sum_opZDagger (partsDifferentiableAt_hermKernel hne),
      sum_opZDagger (partsDifferentiableAt_hermKernelDagger hne), hDiracZDagger_hermKernel hne,
      hDiracZDagger_hermKernelDagger hne, zero_mul, zero_mul, smul_zero, zero_add, smul_mul_assoc,
      smul_mul_assoc]
  rw [e, hIntegral_eq_cInt,
    cInt_smul _ (cInt_hermKernelK hbY hsub hg _ cCont_hermSurfaceDagger)] at h
  exact (smul_eq_zero.1 h).resolve_left (by norm_num)

end Integral

end CliffordAnalysis
