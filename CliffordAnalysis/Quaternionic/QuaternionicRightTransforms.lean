/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.QuaternionicMatrixCauchy
public import CliffordAnalysis.Quaternionic.QuaternionicMatrixHilbert
public import ClassicalAnalysis.DiracWeyl.QuaternionicCirculantModes

/-!
# Right-hand quaternionic Hermitean transforms and the Fourier modes of `𝒟ᵀ`

[ABBDeSS12d, §§2–3]. On `ℝ^{4n}` (`EuclideanPoint (4 * n + 4)`), for a smooth domain `Γ⁺` with
boundary `∂Γ`:

* **the Hermitean conjugation** `λ† = ∑_A ē_A λ̄_A` of `ℍ_{4n}` (`qDagger`) is an involutive
  anti-automorphism (`qDagger_qDagger`, `qDagger_mul`), sends the units to `ū_q = σ(0, q) u_q`
  (`qDagger_qu`) and the parts to `±` their Clifford conjugates (`qPart_qDagger`); it turns the
  right operators into the left ones: `(g ∂_{X_q})† = −∂_{X_q} g†` (`qDagger_qRightDiracX`);
* **right q-Hermitean monogenicity** (`IsQHRightMonogenicAt`, `g ∂_{Z_s} = 0`) is left
  q-Hermitean monogenicity of `g†` (`isQHRightMonogenicAt_iff`), and **right Q-Hermitean
  monogenicity** of a circulant matrix (`IsQRightMonogenicAt`, `G𝒟ᵀ = O`) is left Q-Hermitean
  monogenicity of `G†` (`isQRightMonogenicAt_iff`): both systems decouple into the same four
  Fourier modes (`ClassicalAnalysis/DiracWeyl/QuaternionicCirculantModes.lean`);
* **the Fourier modes of `𝒟ᵀ`**: with `ĝ_m = ∑_c j^{mc} g_c` (`qFourierMode`) and the twisted
  operators `∂_P` of any real matrix on `ℍ_{4n}` (`qTwistDirac`), a circulant matrix is
  Q-Hermitean monogenic iff `∂_{P_m} ĝ_m = 0`, `m = 0, …, 3`, for the Fourier matrices `P_m`
  (`isQMonogenicAt_iff_qFourierMode`);
* **the right-hand transforms** of [ABBDeSS12d, p. 7]: `g C_{r,s} = ∫ g n_s E_r` and
  `g H_{r,s} = 2 p.v. ∫ g n_s E_r` (`qRightTwistCauchy`, `qRightTwistHilbert`, as `† C_{r,s} †`,
  `† H_{r,s} †`; `qRightTwistCauchy_eq_qInt`, `tendsto_two_smul_qRightTwistCauchyTrunc`), the
  right Q-Hermitean Cauchy transform `[G]C = ∫ G 𝒩ᵀ 𝓔` (`qRightCauchyMat`), the circulant
  matrix of the first column `[G]C = ∑_c [g_c] B_{a−c}` (`qRightCauchyCol`,
  `qRightCauchyMat_eq`, `qRightCauchyCol_eq`) with
  `B₀ = ¼(C₀₀ + C₁₁ + C₂₂ + C₃₃)`, `B₁ = ¼(C₀₀ − C₂₂ − (C₁₃ + C₃₁) j)`,
  `B₂ = ¼(C₀₀ − C₁₁ + C₂₂ − C₃₃)`, `B₃ = ¼(C₀₀ − C₂₂ + (C₁₃ + C₃₁) j)` acting on the right, and
  likewise `[G]H` (`qRightHilbertCol`, `qRightHilbertCol_eq`); `[G]C` is right Q-Hermitean
  monogenic off `∂Γ` and vanishes at infinity, has the boundary values `½([G]H ± G)`, and `[G]H`
  is an involution on `C^{0,α}(Γ)`, bounded by Privalov's estimate.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct Quaternion NNReal ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (4 * n + 4)
local notation "ℍ𝔸" => QAlg (4 * n + 4)
local notation "𝔼" => EuclideanPoint (4 * n + 4)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (4 * n + 4))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (4 * n + 4)
local notation "𝔢" => euclideanSpaceEquiv (4 * n + 4)
local notation "𝐌" => quatStructure n
local notation "𝕄at" => Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ

/-! ## The Hermitean conjugation -/

section Dagger

/-- `λ†† = λ`. -/
theorem qDagger_qDagger (x : ℍ𝔸) : qDagger (qDagger x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a p => rw [qDagger_tmul, qDagger_tmul, cliffordConj_cliffordConj, star_star]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **`†` reverses products**: `(λμ)† = μ†λ†`. -/
theorem qDagger_mul (x y : ℍ𝔸) : qDagger (x * y) = qDagger y * qDagger x := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, mul_add]
  | tmul a p =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, add_mul]
    | tmul b q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, qDagger_tmul, qDagger_tmul, qDagger_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, cliffordConj_mul, star_mul]

/-- `ū_q = σ(0, q) u_q`: `1̄ = 1`, `ī = −i`, `j̄ = −j`, `k̄ = −k`. -/
private theorem qDagger_qu (q : Fin 4) : qDagger (qu q : ℍ𝔸) = qSignBar 0 q • qu q := by
  rw [qu_eq, qDagger_tmul, star_qb, cliffordConj_one, TensorProduct.tmul_smul]

/-- The parts of `λ†` are `±` the Clifford conjugates of the parts of `λ`. -/
private theorem qPart_qDagger (w : Fin 4) (x : ℍ𝔸) :
    qPart w (qDagger x) = (qSignBar 0 w : ℝ) • cliffordConj (qPart w x) := by
  conv_lhs => rw [eq_sum_qPart x]
  have e : ∀ v, qDagger (qPart v x ⊗ₜ qb v : ℍ𝔸) =
      ((qSignBar 0 v : ℝ) • cliffordConj (qPart v x)) ⊗ₜ qb v := fun v => by
    rw [qDagger_tmul, star_qb, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℝ,
      TensorProduct.smul_tmul']
  rw [map_sum]
  simp only [e]
  rw [qPart_sum_tmul]

/-- `(a ⊗ 1)† = ā ⊗ 1`. -/
private theorem qDagger_tmul_one (a : 𝔸) :
    qDagger (a ⊗ₜ (1 : ℍ[ℝ]) : ℍ𝔸) = cliffordConj a ⊗ₜ 1 := by
  rw [qDagger_tmul, star_one]

/-- `qDagger` as a linear equivalence. -/
private def qDaggerEquiv : ℍ𝔸 ≃ₗ[ℝ] ℍ𝔸 := LinearEquiv.ofInvolutive qDagger qDagger_qDagger

theorem qDagger_injective : Function.Injective (qDagger : ℍ𝔸 → ℍ𝔸) :=
  (qDaggerEquiv (n := n)).injective

private theorem qDagger_eq_zero_iff {x : ℍ𝔸} : qDagger x = 0 ↔ x = 0 :=
  ⟨fun h => qDagger_injective (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

end Dagger

/-! ## Coordinates of `ℍ_{4n}`-valued functions under linear maps -/

section Coord

/-- The coordinates of a real-linear map of `ℍ_{4n}`, as a continuous linear map. -/
def qCoordCLM (T : ℍ𝔸 →ₗ[ℝ] ℍ𝔸) :
    (Fin 4 → EuclideanCliffordCoordinates (4 * n + 4)) →L[ℝ]
      (Fin 4 → EuclideanCliffordCoordinates (4 * n + 4)) :=
  LinearMap.toContinuousLinearMap (qCoordEquiv.toLinearMap ∘ₗ T ∘ₗ qCoordEquiv.symm.toLinearMap)

theorem qCoord_map (T : ℍ𝔸 →ₗ[ℝ] ℍ𝔸) (x : ℍ𝔸) : qCoord (T x) = qCoordCLM T (qCoord x) := by
  show qCoordEquiv (T x) = qCoordEquiv (T (qCoordEquiv.symm (qCoordEquiv x)))
  rw [LinearEquiv.symm_apply_apply]

/-- `QC1` is `C¹` regularity of the coordinates. -/
theorem qc1_iff {g : 𝔼 → ℍ𝔸} {U : Set 𝔼} :
    QC1 g U ↔ ContDiffOn ℝ 1 (fun y => qCoord (g y)) U := by
  rw [contDiffOn_pi]
  exact Iff.rfl

/-- `QC1` is preserved by real-linear maps. -/
theorem QC1.map (T : ℍ𝔸 →ₗ[ℝ] ℍ𝔸) {g : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hg : QC1 g U) :
    QC1 (fun y => T (g y)) U := by
  rw [qc1_iff] at hg ⊢
  simp only [qCoord_map]
  exact (qCoordCLM T).contDiff.comp_contDiffOn hg

theorem QC1.add {g g' : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hg : QC1 g U) (hg' : QC1 g' U) :
    QC1 (fun y => g y + g' y) U := by
  rw [qc1_iff] at hg hg' ⊢
  simp only [qCoord_add]
  exact hg.add hg'

theorem QC1.sub {g g' : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hg : QC1 g U) (hg' : QC1 g' U) :
    QC1 (fun y => g y - g' y) U := by
  rw [qc1_iff] at hg hg' ⊢
  simp only [qCoord_sub]
  exact hg.sub hg'

theorem QC1.congr {g g' : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hg : QC1 g U) (h : ∀ y ∈ U, g' y = g y) :
    QC1 g' U := by
  rw [qc1_iff] at hg ⊢
  exact hg.congr fun y hy => by rw [h y hy]

theorem QC1.mono {g : 𝔼 → ℍ𝔸} {U V : Set 𝔼} (hg : QC1 g U) (h : V ⊆ U) : QC1 g V := by
  rw [qc1_iff] at hg ⊢
  exact hg.mono h

/-- A `QC1` function on an open set is differentiable there, in coordinates. -/
theorem QC1.differentiableAt {g : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hg : QC1 g U) (hU : IsOpen U) {y : 𝔼}
    (hy : y ∈ U) : DifferentiableAt ℝ (fun y => qCoord (g y)) y :=
  ((qc1_iff.1 hg).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)

private theorem differentiableAt_qCoord_map (T : ℍ𝔸 →ₗ[ℝ] ℍ𝔸) {g : 𝔼 → ℍ𝔸} {y : 𝔼}
    (hg : DifferentiableAt ℝ (fun y => qCoord (g y)) y) :
    DifferentiableAt ℝ (fun y => qCoord (T (g y))) y := by
  simp only [qCoord_map]
  exact (qCoordCLM T).differentiableAt.comp y hg

end Coord

/-! ## The twisted operators on `ℍ_{4n}` and the Fourier modes of `𝒟ᵀ` -/

section Modes

/-- **The twisted Dirac operator `∂_P`** of a real matrix on `ℍ_{4n}`-valued functions, on the
parts; `∂_{X_r} = ∂_{M_r}`. -/
def qTwistDirac (P : 𝕄at) (g : 𝔼 → ℍ𝔸) (x : 𝔼) : ℍ𝔸 :=
  ∑ w, twistDirac P (fun y => qPart w (g y)) x ⊗ₜ qb w

theorem qDiracX_eq_qTwistDirac (r : Fin 4) (g : 𝔼 → ℍ𝔸) (x : 𝔼) :
    qDiracX r g x = qTwistDirac (𝐌 r) g x := rfl

theorem qPart_qTwistDirac (P : 𝕄at) (g : 𝔼 → ℍ𝔸) (x : 𝔼) (w : Fin 4) :
    qPart w (qTwistDirac P g x) = twistDirac P (fun y => qPart w (g y)) x := by
  rw [qTwistDirac, qPart_sum_tmul]

private theorem twistDirac_matrix_add (M M' : 𝕄at) (f : 𝔼 → 𝔸) (x : 𝔼) :
    twistDirac (M + M') f x = twistDirac M f x + twistDirac M' f x := by
  simp only [twistDirac, twistGen_add, add_mul, Finset.sum_add_distrib]

private theorem twistDirac_matrix_smul (c : ℝ) (M : 𝕄at) (f : 𝔼 → 𝔸) (x : 𝔼) :
    twistDirac (c • M) f x = c • twistDirac M f x := by
  simp only [twistDirac, twistGen_smul, smul_mul_assoc, Finset.smul_sum]

private theorem twistDirac_matrix_sub (M M' : 𝕄at) (f : 𝔼 → 𝔸) (x : 𝔼) :
    twistDirac (M - M') f x = twistDirac M f x - twistDirac M' f x := by
  rw [sub_eq_add_neg, twistDirac_matrix_add, ← neg_one_smul ℝ M', twistDirac_matrix_smul,
    neg_one_smul, sub_eq_add_neg]

/-- `∂_{P₁} = (∂_{X₁} − ∂_{X₃})/√2` and `∂_{P₃} = (∂_{X₁} + ∂_{X₃})/√2`; `∂_{P₀} = ∂_{X₀}`,
`∂_{P₂} = ∂_{X₂}`. -/
theorem qTwistDirac_qP (g : 𝔼 → ℍ𝔸) (x : 𝔼) :
    qTwistDirac (qP n 0) g x = qDiracX 0 g x ∧
      qTwistDirac (qP n 1) g x = (Real.sqrt 2)⁻¹ • (qDiracX 1 g x - qDiracX 3 g x) ∧
      qTwistDirac (qP n 2) g x = qDiracX 2 g x ∧
      qTwistDirac (qP n 3) g x = (Real.sqrt 2)⁻¹ • (qDiracX 1 g x + qDiracX 3 g x) := by
  refine ⟨rfl, qext fun w => ?_, rfl, qext fun w => ?_⟩ <;>
    simp only [qPart_qTwistDirac, map_smul, map_sub, map_add,
      qDiracX, qPart_sum_tmul, qP, Matrix.cons_val, Fin.isValue, twistDirac_matrix_smul,
      twistDirac_matrix_sub, twistDirac_matrix_add]

/-- The left multiplication by `j`,
    as in `ClassicalAnalysis/DiracWeyl/QuaternionicCirculantModes`. -/
abbrev qJ : ℍ𝔸 →ₗ[ℝ] ℍ𝔸 := (quatUnitsQ (m := 4 * n + 4)).jL

/-- **The Fourier modes** `ĝ_m(y) = ∑_c j^{mc} g_c(y)` of the circulant matrix with first column
`g`. -/
def qFourierMode (g : Fin 4 → 𝔼 → ℍ𝔸) (m : Fin 4) (y : 𝔼) : ℍ𝔸 :=
  jFourier qJ (fun c => g c y) m

/-- Fourier inversion: `g_a = ¼ ∑_m j^{−ma} ĝ_m`. -/
theorem eq_sum_qFourierMode (g : Fin 4 → 𝔼 → ℍ𝔸) (a : Fin 4) (y : 𝔼) :
    g a y = (1 / 4 : ℝ) • ∑ m, jPow qJ (-(m * a)) (qFourierMode g m y) :=
  eq_sum_jFourier (quatUnitsQ (m := 4 * n + 4)).jL_comp_jL (fun c => g c y) a

private theorem jPow_qJ_tmul_one (k : Fin 4) (a : 𝔸) (x : ℍ𝔸) :
    jPow qJ k ((a ⊗ₜ (1 : ℍ[ℝ])) * x) = (a ⊗ₜ (1 : ℍ[ℝ])) * jPow qJ k x := by
  have hc : ∀ y : ℍ𝔸, qJ ((a ⊗ₜ (1 : ℍ[ℝ])) * y) = (a ⊗ₜ (1 : ℍ[ℝ])) * qJ y := fun y => by
    simp only [QuatUnits.jL_apply]
    rw [← mul_assoc, ← mul_assoc, show (quatUnitsQ (m := 4 * n + 4)).qj = qu 2 from rfl,
      ← qu_commute]
  fin_cases k <;> simp [jPow, hc] <;>
    rw [eq_comm, eq_neg_iff_add_eq_zero, ← mul_add, neg_add_cancel, mul_zero]

/-- `∂_{X_q} ĝ_m = (∂_{X_q} g)^_m` for `g` differentiable at the point. -/
private theorem qDiracX_qFourierMode (q : Fin 4) {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : ∀ c, DifferentiableAt ℝ (fun y => qCoord (g c y)) x) (m : Fin 4) :
    qDiracX q (qFourierMode g m) x = jFourier qJ (fun c => qDiracX q (g c) x) m := by
  have hd : ∀ c, DifferentiableAt ℝ (fun y => qCoord (jPow qJ (m * c) (g c y))) x := fun c =>
    differentiableAt_qCoord_map _ (hg c)
  show qDiracX q (fun y => jFourier qJ (fun c => g c y) m) x = _
  simp only [jFourier_apply]
  rw [(qDiracX_sum q (f := fun c y => jPow qJ (m * c) (g c y)) hd).2]
  exact Finset.sum_congr rfl fun c _ => (qDiracX_map q _ (jPow_qJ_tmul_one _) (hg c)).2

/-- `qFourierMode` is differentiable where `g` is. -/
theorem differentiableAt_qFourierMode {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : ∀ c, DifferentiableAt ℝ (fun y => qCoord (g c y)) x) (m : Fin 4) :
    DifferentiableAt ℝ (fun y => qCoord (qFourierMode g m y)) x := by
  simp only [qFourierMode, jFourier_apply, qCoord_sum]
  exact DifferentiableAt.fun_sum fun c _ => differentiableAt_qCoord_map _ (hg c)

/-- `𝒟ᵀG` in the column system of `QuaternionicCirculantModes`: the column `a` is
`(1/16) ∑_c ∑_q ε(c − a, q) u_q ∂_{X_q} g_c`. -/
private theorem sum_qDiracZ_eq_colSys (g : Fin 4 → 𝔼 → ℍ𝔸) (x : 𝔼) (a : Fin 4) :
    ∑ c, qDiracZ (c - a) (g c) x =
      (1 / 16 : ℝ) • (quatUnitsQ (m := 4 * n + 4)).colSys qSign
        (fun q c => qDiracX q (g c) x) a := by
  simp only [qDiracZ, QuatUnits.colSys, Finset.smul_sum]

private theorem one_sixteenth_smul_eq_zero {y : ℍ𝔸} : (1 / 16 : ℝ) • y = 0 ↔ y = 0 :=
  smul_eq_zero_iff_right (by norm_num)

/-- **Q-Hermitean monogenicity in the Fourier modes**: `𝒟ᵀG = O` at `x` iff the four modes of
`∂_{X_q} g_c` vanish. -/
private theorem isQMonogenicAt_iff_modes (g : Fin 4 → 𝔼 → ℍ𝔸) (x : 𝔼) :
    IsQMonogenicAt g x ↔
      ∀ m, (quatUnitsQ (m := 4 * n + 4)).modes (fun q c => qDiracX q (g c) x) m = 0 := by
  rw [isQMonogenicAt_iff_column, ← QuatUnits.colSys_qSign_eq_zero_iff]
  simp only [sum_qDiracZ_eq_colSys, one_sixteenth_smul_eq_zero]

private theorem sqrt_two_inv_smul_eq_zero {y : ℍ𝔸} : (Real.sqrt 2)⁻¹ • y = 0 ↔ y = 0 :=
  smul_eq_zero_iff_right (by positivity)

private theorem qTwistDirac_qFourierMode_zero {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : ∀ c, DifferentiableAt ℝ (fun y => qCoord (g c y)) x) :
    qTwistDirac (qP n 0) (qFourierMode g 0) x =
      (quatUnitsQ (m := 4 * n + 4)).modes (fun q c => qDiracX q (g c) x) 0 := by
  rw [(qTwistDirac_qP _ x).1, qDiracX_qFourierMode 0 hg]
  rfl

private theorem qTwistDirac_qFourierMode_one {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : ∀ c, DifferentiableAt ℝ (fun y => qCoord (g c y)) x) :
    qTwistDirac (qP n 1) (qFourierMode g 1) x = (Real.sqrt 2)⁻¹ •
      (quatUnitsQ (m := 4 * n + 4)).modes (fun q c => qDiracX q (g c) x) 1 := by
  rw [(qTwistDirac_qP _ x).2.1, qDiracX_qFourierMode 1 hg, qDiracX_qFourierMode 3 hg,
    ← Pi.sub_apply, ← map_sub]
  rfl

private theorem qTwistDirac_qFourierMode_two {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : ∀ c, DifferentiableAt ℝ (fun y => qCoord (g c y)) x) :
    qTwistDirac (qP n 2) (qFourierMode g 2) x =
      (quatUnitsQ (m := 4 * n + 4)).modes (fun q c => qDiracX q (g c) x) 2 := by
  rw [(qTwistDirac_qP _ x).2.2.1, qDiracX_qFourierMode 2 hg]
  rfl

private theorem qTwistDirac_qFourierMode_three {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : ∀ c, DifferentiableAt ℝ (fun y => qCoord (g c y)) x) :
    qTwistDirac (qP n 3) (qFourierMode g 3) x = (Real.sqrt 2)⁻¹ •
      (quatUnitsQ (m := 4 * n + 4)).modes (fun q c => qDiracX q (g c) x) 3 := by
  rw [(qTwistDirac_qP _ x).2.2.2, qDiracX_qFourierMode 1 hg, qDiracX_qFourierMode 3 hg,
    ← Pi.add_apply, ← map_add]
  rfl

/-- **A circulant matrix is Q-Hermitean monogenic iff its Fourier modes are monogenic for the
Fourier operators**: `𝒟ᵀG = O` at `x` iff `∂_{P_m} ĝ_m = 0`, `m = 0, …, 3`. -/
theorem isQMonogenicAt_iff_qFourierMode {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : ∀ c, DifferentiableAt ℝ (fun y => qCoord (g c y)) x) :
    IsQMonogenicAt g x ↔ ∀ m, qTwistDirac (qP n m) (qFourierMode g m) x = 0 := by
  rw [isQMonogenicAt_iff_modes]
  have e : ∀ m, qTwistDirac (qP n m) (qFourierMode g m) x = 0 ↔
      (quatUnitsQ (m := 4 * n + 4)).modes (fun q c => qDiracX q (g c) x) m = 0 := fun m => by
    fin_cases m
    · exact iff_of_eq (congrArg (· = 0) (qTwistDirac_qFourierMode_zero hg))
    · exact (iff_of_eq (congrArg (· = 0) (qTwistDirac_qFourierMode_one hg))).trans
        sqrt_two_inv_smul_eq_zero
    · exact iff_of_eq (congrArg (· = 0) (qTwistDirac_qFourierMode_two hg))
    · exact (iff_of_eq (congrArg (· = 0) (qTwistDirac_qFourierMode_three hg))).trans
        sqrt_two_inv_smul_eq_zero
  exact forall_congr' fun m => (e m).symm

end Modes

/-! ## Right operators through the Hermitean conjugation -/

section RightOperators

private theorem cliffordConj_twistGen (M : 𝕄at) (b : Fin (4 * n + 4)) :
    cliffordConj (twistGen M b) = -twistGen M b := by
  rw [twistGen, cliffordConj_ι]

private theorem cliffordConj_twistRightDirac (M : 𝕄at) {f : 𝔼 → 𝔸} {x : 𝔼}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    cliffordConj (twistRightDirac M f x) = -twistDirac M (fun y => cliffordConj (f y)) x := by
  simp only [twistRightDirac, twistDirac, map_sum, cliffordConj_mul, cliffordConj_twistGen,
    smoothPartial_comp_linearMap_apply _ cliffordConj hf, neg_mul, Finset.sum_neg_distrib]

/-- The parts of a function differentiable in the coordinates are differentiable. -/
theorem differentiableAt_qPart {g : 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : DifferentiableAt ℝ (fun y => qCoord (g y)) x) (w : Fin 4) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => qPart w (g y)) x := by
  have hc : cliffordCoordinates (fun y => qPart w (g y)) = fun y => qCoord (g y) w := by
    funext y
    rw [cliffordCoordinates_apply]
    rfl
  rw [hc]
  exact differentiableAt_pi.1 hg w

/-- **`(g ∂_{X_q})† = −∂_{X_q} g†`**. -/
theorem qDagger_qRightDiracX (q : Fin 4) {g : 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : DifferentiableAt ℝ (fun y => qCoord (g y)) x) :
    qDagger (qRightDiracX q g x) = -qDiracX q (fun y => qDagger (g y)) x := by
  refine qext fun w => ?_
  rw [qPart_qDagger, map_neg, qRightDiracX, qDiracX, qPart_sum_tmul, qPart_sum_tmul]
  simp only [qPart_qDagger]
  rw [twistDirac_real_smul, cliffordConj_twistRightDirac _ (differentiableAt_qPart hg w),
    smul_neg]

/-- **Right q-Hermitean monogenicity** at `x` [ABBDeSS12d, p. 3]: `g ∂_{Z_s} = 0`,
`s = 0, …, 3`. -/
def IsQHRightMonogenicAt (g : 𝔼 → ℍ𝔸) (x : 𝔼) : Prop := ∀ s, qRightDiracZ s g x = 0

private theorem qMulSign_self_mul_self (r : Fin 4) : qMulSign r r * qMulSign r r = 1 := by
  fin_cases r <;> rfl

/-- The two right systems are equivalent: `g ∂_{Z_s} = 0` (`s = 0..3`) iff `g ∂_{X_r} = 0`
(`r = 0..3`). -/
theorem isQHRightMonogenicAt_iff_qRightDiracX {g : 𝔼 → ℍ𝔸} {x : 𝔼} :
    IsQHRightMonogenicAt g x ↔ ∀ r, qRightDiracX r g x = 0 := by
  constructor
  · intro h r
    have e1 : ∀ s, (16 : ℝ) • qRightDiracZ s g x = ∑ q, qSign s q • (qRightDiracX q g x * qu q) :=
      fun s => by rw [qRightDiracZ, smul_smul]; norm_num
    have e : ∑ s, qSign s r • ((16 : ℝ) • qRightDiracZ s g x) =
        (4 : ℤ) • (qRightDiracX r g x * qu r) := by
      simp only [e1, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, sum_qSign_mul_qSign, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h' : ∀ s, qRightDiracZ s g x = 0 := h
    simp only [h', smul_zero, Finset.sum_const_zero] at e
    have h4 : qRightDiracX r g x * qu r = 0 := by
      have := congrArg (fun z : ℍ𝔸 => (1 / 4 : ℝ) • z) e
      simp only [smul_zero] at this
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul] at this
      norm_num at this
      exact this.symm
    have hsq := (quatUnitsQ (m := 4 * n + 4)).u_mul_u_self r
    calc qRightDiracX r g x = (qMulSign r r * qMulSign r r) • qRightDiracX r g x := by
          rw [qMulSign_self_mul_self, one_smul]
      _ = qMulSign r r • (qRightDiracX r g x * qu r * qu r) := by
          rw [mul_assoc, hsq, mul_smul_comm, mul_one, smul_smul]
      _ = 0 := by rw [h4, zero_mul, smul_zero]
  · intro h s
    simp [qRightDiracZ, h]

/-- **Right q-Hermitean monogenicity of `g` is left q-Hermitean monogenicity of `g†`**. -/
theorem isQHRightMonogenicAt_iff {g : 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : DifferentiableAt ℝ (fun y => qCoord (g y)) x) :
    IsQHRightMonogenicAt g x ↔ IsQHMonogenicAt (fun y => qDagger (g y)) x := by
  rw [isQHRightMonogenicAt_iff_qRightDiracX, isQHMonogenicAt_iff]
  refine forall_congr' fun r => ?_
  rw [← qDagger_eq_zero_iff, qDagger_qRightDiracX r hg, neg_eq_zero]

/-- **Right Q-Hermitean monogenicity** of the circulant matrix with first column `g` at `x`
[ABBDeSS12d, p. 5]: `G𝒟ᵀ = O`. -/
def IsQRightMonogenicAt (g : Fin 4 → 𝔼 → ℍ𝔸) (x : 𝔼) : Prop := qRightDiracMatT g x = 0



private theorem qDagger_qRightDiracZ (s : Fin 4) {h : 𝔼 → ℍ𝔸} {x : 𝔼}
    (hh : DifferentiableAt ℝ (fun y => qCoord (h y)) x) :
    qDagger (qRightDiracZ s h x) = -((1 / 16 : ℝ) • ∑ q, qSignBar s q •
      (qu q * qDiracX q (fun y => qDagger (h y)) x)) := by
  have e : ∀ q, qDagger (qSign s q • (qRightDiracX q h x * qu q)) =
      -(qSignBar s q • (qu q * qDiracX q (fun y => qDagger (h y)) x)) := fun q => by
    rw [map_zsmul, qDagger_mul, qDagger_qu, qDagger_qRightDiracX q hh, smul_mul_assoc, qmul_neg',
      smul_neg, smul_neg, smul_smul, qSignBar_eq_mul s q]
  rw [qRightDiracZ, map_smul, map_sum]
  simp only [e, Finset.sum_neg_distrib, smul_neg]

private theorem qDagger_qRightDiracMatT {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : ∀ c, DifferentiableAt ℝ (fun y => qCoord (g c y)) x) (a b : Fin 4) :
    qDagger (qRightDiracMatT g x a b) = -((1 / 16 : ℝ) • (quatUnitsQ (m := 4 * n + 4)).colSys
      qSignBar (fun q c => qDiracX q (fun y => qDagger (g c y)) x) (a - b)) := by
  rw [qRightDiracMatT, map_sum]
  simp only [qDagger_qRightDiracZ _ (hg _)]
  rw [Finset.sum_neg_distrib, ← Finset.smul_sum]
  refine congrArg (fun z => -((1 / 16 : ℝ) • z)) ?_
  exact Fintype.sum_equiv (Equiv.subLeft a) _ _ fun c => by
    simp only [Equiv.subLeft_apply, sub_sub_sub_cancel_left]

/-- **Right Q-Hermitean monogenicity of `G` is left Q-Hermitean monogenicity of `G†`**: the right
system `G𝒟ᵀ = O`, read through `†`, decouples into the same Fourier modes as `𝒟ᵀG† = O`. -/
theorem isQRightMonogenicAt_iff {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : ∀ c, DifferentiableAt ℝ (fun y => qCoord (g c y)) x) :
    IsQRightMonogenicAt g x ↔ IsQMonogenicAt (fun c y => qDagger (g c y)) x := by
  rw [isQMonogenicAt_iff_modes, ← QuatUnits.colSys_qSignBar_eq_zero_iff]
  constructor
  · intro h a
    have h0 := congrArg qDagger (congrFun (congrFun h a) 0)
    rw [qDagger_qRightDiracMatT hg, sub_zero, Matrix.zero_apply, map_zero, neg_eq_zero] at h0
    exact (smul_eq_zero_iff_right (by norm_num)).1 h0
  · intro h
    funext a b
    apply qDagger_injective
    rw [qDagger_qRightDiracMatT hg, h, smul_zero, neg_zero, Matrix.zero_apply, map_zero]

end RightOperators

/-! ## The right-hand transforms -/

section RightTransforms

variable (D : SmoothDomain (4 * n + 4))

/-- **The right Cauchy integral** `g C_{M,N}(Y) = ∫_{∂Γ} g(X) n_N(X) E_M(X − Y) dS(X)`
[ABBDeSS12d, p. 7], as `(C_{M,N} g†)†`. -/
def qRightTwistCauchy (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) : ℍ𝔸 :=
  qDagger (qTwistCauchy D M N (fun ζ => qDagger (g ζ)) Y)

/-- The truncated right Cauchy integral. -/
def qRightTwistCauchyTrunc (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (ξ : 𝔼₂) (ε : ℝ) : ℍ𝔸 :=
  qDagger (qTwistCauchyTrunc D M N (fun ζ => qDagger (g ζ)) ξ ε)

/-- **The right Hilbert transform** `g H_{M,N}(U) = 2 p.v. ∫_{∂Γ} g(X) n_N(X) E_M(X − U) dS(X)`
[ABBDeSS12d, p. 7], as `(H_{M,N} g†)†`. -/
def qRightTwistHilbert (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (ξ : 𝔼₂) : ℍ𝔸 :=
  qDagger (qTwistHilbert D M N (fun ζ => qDagger (g ζ)) ξ)

/-- **The first column of the right Q-Hermitean Cauchy transform** `[G]C`, as `(C[G†])†`. -/
def qRightCauchyCol (G : Fin 4 → 𝔼₂ → ℍ𝔸) (a : Fin 4) (Y : 𝔼) : ℍ𝔸 :=
  qDagger (qCauchyCol D (fun c ζ => qDagger (G c ζ)) a Y)

/-- **The first column of the right Q-Hermitean Hilbert transform** `[G]H`, as `(H[G†])†`. -/
def qRightHilbertCol (G : Fin 4 → 𝔼₂ → ℍ𝔸) (a : Fin 4) (ξ : 𝔼₂) : ℍ𝔸 :=
  qDagger (qHilbertCol D (fun c ζ => qDagger (G c ζ)) a ξ)

/-- **The right Q-Hermitean Cauchy transform** `[G]C(Y) = ∫_{∂Γ} G(X) 𝒩ᵀ(Z) 𝓔(Z − V) dS(X)`
[ABBDeSS12d, p. 7] of the circulant matrix with first column `G`. -/
def qRightCauchyMat (G : Fin 4 → 𝔼₂ → ℍ𝔸) (Y : 𝔼) : Matrix (Fin 4) (Fin 4) ℍ𝔸 :=
  qIntMat D.surfaceMeasure (fun ζ => circ4 (fun c => G c ζ) *
    (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun s => qKernel s (𝔢 ζ - Y)))

/-- **The right column**: `[g](¼(T₀₀ + T₁₁ + T₂₂ + T₃₃), ¼(T₀₀ − T₂₂ − (T₁₃ + T₃₁) j),
¼(T₀₀ − T₁₁ + T₂₂ − T₃₃), ¼(T₀₀ − T₂₂ + (T₁₃ + T₃₁) j))`, the unit `j` acting on the right. -/
def qRightComb (T : Fin 4 → Fin 4 → ℍ𝔸) : Fin 4 → ℍ𝔸 :=
  ![(1 / 4 : ℝ) • (T 0 0 + T 1 1 + T 2 2 + T 3 3),
    (1 / 4 : ℝ) • (T 0 0 - T 2 2 - (T 1 3 + T 3 1) * qu 2),
    (1 / 4 : ℝ) • (T 0 0 - T 1 1 + T 2 2 - T 3 3),
    (1 / 4 : ℝ) • (T 0 0 - T 2 2 + (T 1 3 + T 3 1) * qu 2)]

variable {D}

private theorem qDagger_qj : qDagger (quatUnitsQ (m := 4 * n + 4)).qj = -(quatUnitsQ).qj := by
  have h := qDagger_qu (n := n) 2
  simp only [qSignBar, qSign] at h
  simpa using h

/-- `(A_k[T])† = B_k[T†]`: the Hermitean conjugate of the printed left column is the right one. -/
private theorem qDagger_qComb (T : Fin 4 → Fin 4 → ℍ𝔸) (k : Fin 4) :
    qDagger (qComb T k) = qRightComb (fun r s => qDagger (T r s)) k := by
  fin_cases k <;>
    simp [qComb, qRightComb, qDagger_mul, map_add, map_sub, map_smul] <;> rw [qDagger_qj] <;>
    rw [qmul_neg'] <;> module

/-- **[ABBDeSS12d, p. 7]**: `[G]C = circ(∑_c [g_c] B_{a−c})` with the right column `B` of the
right Cauchy integrals `g C_{r,s}`. -/
theorem qRightCauchyCol_eq (G : Fin 4 → 𝔼₂ → ℍ𝔸) (a : Fin 4) (Y : 𝔼) :
    qRightCauchyCol D G a Y =
      ∑ c, qRightComb (fun r s => qRightTwistCauchy D (𝐌 r) (𝐌 s) (G c) Y) (a - c) := by
  simp only [qRightCauchyCol, qCauchyCol, qCauchyCoeff, map_sum, qDagger_qComb]
  rfl

/-- **[ABBDeSS12d, p. 7]**: `[G]H = circ(∑_c [g_c] B_{a−c})` with the right column `B` of the
right Hilbert transforms `g H_{r,s}`. -/
theorem qRightHilbertCol_eq (G : Fin 4 → 𝔼₂ → ℍ𝔸) (a : Fin 4) (ξ : 𝔼₂) :
    qRightHilbertCol D G a ξ =
      ∑ c, qRightComb (fun r s => qRightTwistHilbert D (𝐌 r) (𝐌 s) (G c) ξ) (a - c) := by
  simp only [qRightHilbertCol, qHilbertCol, qHilbertCoeff, map_sum, qDagger_qComb]
  rfl

end RightTransforms

/-! ## Regularity and limits through the Hermitean conjugation -/

section Analysis

variable {D : SmoothDomain (4 * n + 4)}

private theorem coord_qPart_qDagger (w : Fin 4) (x : ℍ𝔸) :
    𝔈 (qPart w (qDagger x)) =
      ((qSignBar 0 w : ℝ) • (cliffordConjCoordEquiv (4 * n + 4)).toContinuousLinearMap)
        (𝔈 (qPart w x)) := by
  rw [qPart_qDagger, map_smul, smul_apply,
    ContinuousLinearEquiv.coe_coe, cliffordConjCoordEquiv_apply]

/-- `g†` is `ν`-Hölder on `∂Γ` when `g` is. -/
theorem QHolder.qDagger {ν : ℝ≥0} {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    QHolder D ν (fun ζ => qDagger (g ζ)) := fun w => by
  obtain ⟨L, hL⟩ := hg w
  set T := ((qSignBar 0 w : ℝ) • (cliffordConjCoordEquiv (4 * n + 4)).toContinuousLinearMap)
  have h := (holderWith_one.2 T.lipschitzWith).comp_holderOnWith hL
  exact ⟨_, by simpa [Function.comp_def, coord_qPart_qDagger, T] using h⟩

/-- `g†` is continuous on `∂Γ` when `g` is. -/
theorem QCont.qDagger {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) :
    QCont D (fun ζ => qDagger (g ζ)) := fun w => by
  simp only [coord_qPart_qDagger]
  exact (ContinuousLinearMap.continuous _).comp_continuousOn (hg w)

/-- The coordinates of `C_{M,N}[g]` are smooth off `∂Γ`. -/
theorem contDiffOn_qCoord_qTwistCauchy (M N : 𝕄at) {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) :
    ContDiffOn ℝ ∞ (fun Y => qCoord (qTwistCauchy D M N g Y)) (domainBoundary D)ᶜ := by
  rw [contDiffOn_pi]
  intro w
  have h := contDiffOn_coord_twistCauchy (D := D) M N (hg w)
  refine h.congr fun Y _ => ?_
  simp only [qCoord, qPart_qTwistCauchy, cliffordCoordinates_apply]

/-- The coordinates of the first column of `C[G]` are smooth off `∂Γ`. -/
private theorem contDiffOn_qCoord_qCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c))
    (a : Fin 4) :
    ContDiffOn ℝ ∞ (fun Y => qCoord (qCauchyCol D G a Y)) (domainBoundary D)ᶜ := by
  have e : ∀ Y, qCoord (qCauchyCol D G a Y) = (1 / 4 : ℝ) • ∑ x : Fin 4 × Fin 4 × Fin 4,
      combTab (a - x.1) x.2.1 x.2.2 • qCoordCLM (LinearMap.mulLeft ℝ (qu (qMulIdx x.2.1 x.2.2)))
        (qCoord (qTwistCauchy D (𝐌 x.2.1) (𝐌 x.2.2) (G x.1) Y)) := fun Y => by
    rw [qCauchyCol_eq_sum, qCoord_smul, qCoord_sum]
    simp only [qCoord_zsmul, ← qCoord_map, LinearMap.mulLeft_apply]
  simp only [e]
  refine ContDiffOn.const_smul _ (ContDiffOn.sum fun x _ => ContDiffOn.const_smul _ ?_)
  exact (qCoordCLM _).contDiff.comp_contDiffOn (contDiffOn_qCoord_qTwistCauchy _ _ (hG x.1))

/-- The first column of `C[G]` is `C¹` off `∂Γ`. -/
theorem QC1.qCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c)) (a : Fin 4) :
    QC1 (qCauchyCol D G a) (domainBoundary D)ᶜ :=
  qc1_iff.2 ((contDiffOn_qCoord_qCauchyCol hG a).of_le (by simp))

/-- The first column of `C[G]` is differentiable off `∂Γ`. -/
private theorem differentiableAt_qCoord_qCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c))
    (a : Fin 4) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    DifferentiableAt ℝ (fun y => qCoord (qCauchyCol D G a y)) Y :=
  (QC1.qCauchyCol hG a).differentiableAt (isClosed_domainBoundary D).isOpen_compl hY

/-- The first column of `[G]C` is `C¹` off `∂Γ`. -/
private theorem QC1.qRightCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c)) (a : Fin 4) :
    QC1 (qRightCauchyCol D G a) (domainBoundary D)ᶜ :=
  (QC1.qCauchyCol (fun c => (hG c).qDagger) a).map qDagger

/-- **`[G]C` is right Q-Hermitean monogenic off `∂Γ`** [ABBDeSS12d, p. 7]. -/
theorem isQRightMonogenicAt_qRightCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c))
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) : IsQRightMonogenicAt (qRightCauchyCol D G) Y := by
  show IsQRightMonogenicAt (fun c y => qDagger (qCauchyCol D (fun c ζ => qDagger (G c ζ)) c y)) Y
  rw [isQRightMonogenicAt_iff fun c => differentiableAt_qCoord_map qDagger
    (differentiableAt_qCoord_qCauchyCol (fun c => (hG c).qDagger) c hY)]
  simp only [qDagger_qDagger]
  exact isQMonogenicAt_qCauchyCol (fun c => (hG c).qDagger) hY

/-- **`[G]C` vanishes at infinity** [ABBDeSS12d, p. 7]. -/
theorem tendsto_qRightCauchyCol_cocompact {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c))
    (a : Fin 4) : Tendsto (fun Y => qCoord (qRightCauchyCol D G a Y)) (cocompact 𝔼) (𝓝 0) := by
  have h := tendsto_qCoord_map qDagger
    (L := 0) (by simpa [qCoord_zero] using tendsto_qCauchyCol_cocompact (fun c => (hG c).qDagger) a)
  simpa [qCoord_zero, qRightCauchyCol] using h

variable {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
include hν hν1

/-- **The right Plemelj–Sokhotski formula from inside** [ABBDeSS12d, p. 7]:
`[G]C⁺(U) = ½([G]H(U) + G(U))`. -/
theorem tendsto_qRightCauchyCol_domainInner {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c))
    (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qRightCauchyCol D G a Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qRightHilbertCol D G a ξ + G a ξ)))) := by
  have h := tendsto_qCoord_map qDagger
    (tendsto_qCauchyCol_domainInner hν hν1 (fun c => (hG c).qDagger) a hξ)
  simpa only [map_smul, map_add, qDagger_qDagger, qRightHilbertCol, qRightCauchyCol] using h

/-- **The right Plemelj–Sokhotski formula from outside** [ABBDeSS12d, p. 7]:
`[G]C⁻(U) = ½([G]H(U) − G(U))`. -/
theorem tendsto_qRightCauchyCol_domainOuter {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c))
    (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qRightCauchyCol D G a Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qRightHilbertCol D G a ξ - G a ξ)))) := by
  have h := tendsto_qCoord_map qDagger
    (tendsto_qCauchyCol_domainOuter hν hν1 (fun c => (hG c).qDagger) a hξ)
  simpa only [map_smul, map_sub, qDagger_qDagger, qRightHilbertCol, qRightCauchyCol] using h

omit hν1 in
/-- **`[G]H` is an involution on `C^{0,ν}(Γ)`**, `0 < ν < 1` [ABBDeSS12d, p. 7]. -/
theorem qRightHilbertCol_qRightHilbertCol (hν1 : ν < 1) {G : Fin 4 → 𝔼₂ → ℍ𝔸}
    (hG : ∀ c, QHolder D ν (G c)) (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    qRightHilbertCol D (qRightHilbertCol D G) a ξ = G a ξ := by
  have h := qHilbertCol_qHilbertCol hν hν1 (fun c => (hG c).qDagger) a hξ
  simp only [qRightHilbertCol, qDagger_qDagger]
  rw [h, qDagger_qDagger]

end Analysis

/-! ## The right-hand transforms as integrals -/

section RightIntegrals

variable {D : SmoothDomain (4 * n + 4)}

private theorem cliffordConj_rInt {α : Type*} [MeasurableSpace α] (μ : Measure α) (A : α → 𝔸) :
    rInt μ (fun x => cliffordConj (A x)) = cliffordConj (rInt μ A) := by
  apply (𝔈).injective
  simp only [rInt, LinearEquiv.apply_symm_apply, ← cliffordConjCoordEquiv_apply]
  exact (cliffordConjCoordEquiv _).integral_comp_comm _

private theorem rInt_real_smul {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ)
    (A : α → 𝔸) : rInt μ (fun x => c • A x) = c • rInt μ A := by
  simp only [rInt, map_smul, integral_smul]

/-- `(∫ F)† = ∫ F†`. -/
private theorem qDagger_qInt {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : α → ℍ𝔸) :
    qDagger (qInt μ F) = qInt μ (fun x => qDagger (F x)) := by
  refine qext fun w => ?_
  rw [qPart_qDagger, qInt, qInt, qPart_sum_tmul, qPart_sum_tmul]
  simp only [qPart_qDagger]
  rw [rInt_real_smul, cliffordConj_rInt]

/-- `E_r† = −E_r`. -/
private theorem qDagger_qE (r : Fin 4) (z : 𝔼) : qDagger (qE r z) = -qE r z := by
  rw [qE, qDagger_tmul_one, ← TensorProduct.neg_tmul]
  congr 1
  simp only [twistFund, map_sum, map_smul, cliffordConj_twistGen, smul_neg,
    Finset.sum_neg_distrib]

/-- `n_r† = −n_r`. -/
private theorem qDagger_qNormal (r : Fin 4) (ζ : 𝔼₂) :
    qDagger (qNormal D r ζ) = -qNormal D r ζ := by
  rw [qNormal, qDagger_tmul_one, ← TensorProduct.neg_tmul, twistNormal, twistVec, cliffordConj_ι]

private theorem qneg_mul_neg (a b : ℍ𝔸) : -a * -b = a * b := by
  have h := neg_mul_neg a b
  exact h

private theorem qDagger_triple (r s : Fin 4) (z : 𝔼) (ζ : 𝔼₂) (h : ℍ𝔸) :
    qDagger (qE r z * qNormal D s ζ * qDagger h) = h * qNormal D s ζ * qE r z := by
  rw [qDagger_mul, qDagger_mul, qDagger_qDagger, qDagger_qE, qDagger_qNormal, mul_assoc,
    qneg_mul_neg]

/-- **[ABBDeSS12d, p. 7]**: `g C_{r,s}(Y) = ∫_{∂Γ} g(X) n_s(X) E_r(X − Y) dS(X)`. -/
theorem qRightTwistCauchy_eq_qInt (r s : Fin 4) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) :
    qRightTwistCauchy D (𝐌 r) (𝐌 s) g Y =
      qInt D.surfaceMeasure (fun ζ => g ζ * qNormal D s ζ * qE r (𝔢 ζ - Y)) := by
  rw [qRightTwistCauchy, qTwistCauchy_eq_qInt, qDagger_qInt]
  simp only [qDagger_triple]

/-- The truncated Cauchy integral `∫_{|X − U| > ε} E_r(X − U) n_s(X) g(X) dS(X)`. -/
private theorem qTwistCauchyTrunc_eq_qInt (r s : Fin 4) (g : 𝔼₂ → ℍ𝔸) (ξ : 𝔼₂) (ε : ℝ) :
    qTwistCauchyTrunc D (𝐌 r) (𝐌 s) g ξ ε =
      qInt (D.surfaceMeasure.restrict {ζ | ε < ‖ζ - ξ‖})
        (fun ζ => qE r (𝔢 ζ - 𝔢 ξ) * qNormal D s ζ * g ζ) := by
  rw [qTwistCauchyTrunc, qInt]
  refine Finset.sum_congr rfl fun w _ => congrArg (· ⊗ₜ[ℝ] qb w) ?_
  simp only [rInt, twistCauchyTrunc, qE, qNormal, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    qPart_tmul_one_mul]

/-- The truncated right Cauchy integral `∫_{|X − U| > ε} g(X) n_s(X) E_r(X − U) dS(X)`. -/
theorem qRightTwistCauchyTrunc_eq_qInt (r s : Fin 4) (g : 𝔼₂ → ℍ𝔸) (ξ : 𝔼₂) (ε : ℝ) :
    qRightTwistCauchyTrunc D (𝐌 r) (𝐌 s) g ξ ε =
      qInt (D.surfaceMeasure.restrict {ζ | ε < ‖ζ - ξ‖})
        (fun ζ => g ζ * qNormal D s ζ * qE r (𝔢 ζ - 𝔢 ξ)) := by
  rw [qRightTwistCauchyTrunc, qTwistCauchyTrunc_eq_qInt, qDagger_qInt]
  simp only [qDagger_triple]

/-- **[ABBDeSS12d, p. 7], the principal value**: for `ν`-Hölder `g`,
`2 ∫_{|X − U| > ε} g(X) n_s(X) E_r(X − U) dS(X) → g H_{r,s}(U)` as `ε → 0`. -/
theorem tendsto_two_smul_qRightTwistCauchyTrunc {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 : ℝ) • qCoord (qRightTwistCauchyTrunc D (𝐌 r) (𝐌 s) g ξ ε)) (𝓝[>] 0)
      (𝓝 (qCoord (qRightTwistHilbert D (𝐌 r) (𝐌 s) g ξ))) := by
  have h := ((qCoordCLM qDagger).continuous.tendsto _).comp
    (tendsto_two_smul_qTwistCauchyTrunc (quatSpin_spec r) (quatStructure_transpose_mul_self n r)
      hν hν1 (𝐌 s) hg.qDagger hξ)
  simp only [Function.comp_def, map_smul, ← qCoord_map] at h
  exact h

end RightIntegrals

/-! ## The right Q-Hermitean Cauchy transform as an integral -/

section RightMatrix

variable {D : SmoothDomain (4 * n + 4)}

private theorem qneg_mul (a b : ℍ𝔸) : -a * b = -(a * b) := by
  have h := neg_mul a b
  exact h

private theorem qE_mul_qu (r q : Fin 4) (z : 𝔼) : qE r z * qu q = qu q * qE r z :=
  (qu_commute q _).symm

private theorem qNormal_mul_qu (r q : Fin 4) (ζ : 𝔼₂) :
    qNormal D r ζ * qu q = qu q * qNormal D r ζ :=
  (qu_commute q _).symm

private theorem sign_sq (q : Fin 4) : qSignBar 0 q * qSignBar 0 q = 1 := by
  fin_cases q <;> rfl

/-- `𝓔_s† = −∑_r ε(s, r) u_r E_r`. -/
private theorem qDagger_qKernel (s : Fin 4) (z : 𝔼) :
    qDagger (qKernel s z) = -∑ r, qSign s r • (qu r * qE r z) := by
  rw [qKernel, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, qDagger_mul, qDagger_qE, qDagger_qu, mul_smul_comm, qneg_mul, qE_mul_qu,
    smul_neg, smul_neg, smul_smul, qSignBar_eq_mul s r, mul_assoc, sign_sq, mul_one]

/-- `𝒩_s† = −(1/16) ∑_q σ(s, q) u_q n_q`. -/
private theorem qDagger_qNormalZ (s : Fin 4) (ζ : 𝔼₂) :
    qDagger (qNormalZ D s ζ) = -((1 / 16 : ℝ) • ∑ q, qSignBar s q • (qu q * qNormal D q ζ)) := by
  have e : ∀ q, qDagger (qSign s q • (qu q * qNormal D q ζ)) =
      -(qSignBar s q • (qu q * qNormal D q ζ)) := fun q => by
    rw [map_zsmul, qDagger_mul, qDagger_qNormal, qDagger_qu, mul_smul_comm, qneg_mul,
      qNormal_mul_qu, smul_neg, smul_neg, smul_smul, ← qSignBar_eq_mul]
  rw [qNormalZ, map_smul, map_sum]
  simp only [e, Finset.sum_neg_distrib, smul_neg]

/-- `𝓔_s† (𝒩_{s'}† h) = (1/16) ∑_{r,q} ε(s, r) σ(s', q) u_r u_q E_r n_q h`. -/
private theorem qDagger_qKernel_mul (s s' : Fin 4) (z : 𝔼) (ζ : 𝔼₂) (h : ℍ𝔸) :
    qDagger (qKernel s z) * (qDagger (qNormalZ D s' ζ) * h) = (1 / 16 : ℝ) •
      ∑ r, ∑ q, (qSign s r * qSignBar s' q) • (qu r * qu q * (qE r z * qNormal D q ζ * h)) := by
  have e : qDagger (qNormalZ D s' ζ) * h =
      -((1 / 16 : ℝ) • ∑ q, qSignBar s' q • (qu q * (qNormal D q ζ * h))) := by
    rw [qDagger_qNormalZ, qneg_mul, smul_mul_assoc, Finset.sum_mul]
    simp only [smul_mul_assoc, mul_assoc]
  rw [e, qDagger_qKernel, qneg_mul_neg]
  simp only [qE]
  rw [sum_qu_mul_sum_qu]
  simp only [mul_assoc]

private theorem coeff_tab_right : ∀ b c r q : Fin 4,
    (∑ d, qSign (d - b) r * qSignBar (d - c) q) * qMulSign r q = 4 * combTab (c - b) r q := by
  decide

/-- The algebra behind the right column [ABBDeSS12d, p. 7]:
`(1/16) ∑_d ∑_{r,q} ε(d − b, r) σ(d − c, q) u_r u_q T_{rq} = A_{c−b}[T]`. -/
private theorem sum_qDagger_comb (T : Fin 4 → Fin 4 → ℍ𝔸) (b c : Fin 4) :
    ∑ d, (1 / 16 : ℝ) • ∑ r, ∑ q, (qSign (d - b) r * qSignBar (d - c) q) •
      (qu r * qu q * T r q) = qComb T (c - b) := by
  have e1 : ∀ r q, ∑ d, (qSign (d - b) r * qSignBar (d - c) q) • (qu r * qu q * T r q) =
      (4 : ℤ) • (combTab (c - b) r q • (qu (qMulIdx r q) * T r q)) := fun r q => by
    rw [← Finset.sum_smul, quatUnitsQ.u_mul_u, smul_mul_assoc, smul_smul, coeff_tab_right,
      mul_smul]
  rw [← Finset.smul_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
  simp only [e1, ← Finset.smul_sum]
  rw [qComb_eq_tab, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  norm_num

/-- **[ABBDeSS12d, p. 7]**: the right Q-Hermitean Cauchy transform
`[G]C = ∫_{∂Γ} G 𝒩ᵀ 𝓔(Z − V) dS` is the circulant matrix of the column `qRightCauchyCol`, i.e.
`[G]C = circ(∑_c [g_c] B_{a−c})` (`qRightCauchyCol_eq`). -/
theorem qRightCauchyMat_eq {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c)) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    qRightCauchyMat D G Y = circ4 (fun a => qRightCauchyCol D G a Y) := by
  ext a b
  apply qDagger_injective
  have hpt : ∀ ζ, qDagger ((circ4 (fun c => G c ζ) * (circ4 (fun s => qNormalZ D s ζ)).transpose *
      circ4 (fun s => qKernel s (𝔢 ζ - Y))) a b) =
        ∑ c, ∑ d, (1 / 16 : ℝ) • ∑ r, ∑ q, (qSign (d - b) r * qSignBar (d - c) q) •
          (qu r * qu q * (qE r (𝔢 ζ - Y) * qNormal D q ζ * qDagger (G (a - c) ζ))) := fun ζ => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, circ4, map_sum, qDagger_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      qDagger_qKernel_mul _ _ _ _ _
  have hQ : ∀ c r q, QInt D.surfaceMeasure
      (fun ζ => qE r (𝔢 ζ - Y) * qNormal D q ζ * qDagger (G (a - c) ζ)) := fun c r q =>
    QInt.cauchy_piece (hG _).qDagger hY r q
  simp only [qRightCauchyMat, qIntMat, qDagger_qInt, hpt, circ4, qRightCauchyCol, qDagger_qDagger]
  rw [qInt_finset_sum _ fun c _ => QInt.sum _ fun d _ => QInt.expand (hQ c)
    (fun r q => qSign (d - b) r * qSignBar (d - c) q)]
  simp only [qCauchyCol, qCauchyCoeff]
  refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun c => ?_
  rw [qInt_finset_sum _ fun d _ => QInt.expand (hQ c)
    (fun r q => qSign (d - b) r * qSignBar (d - c) q)]
  simp only [qInt_expand (hQ c), ← qTwistCauchy_eq_qInt]
  rw [sum_qDagger_comb, Equiv.subLeft_apply, sub_sub_sub_cancel_left]

end RightMatrix

end CliffordAnalysis
