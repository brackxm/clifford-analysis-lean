/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.QuaternionicCauchy
public import CliffordAnalysis.Quaternionic.TwistedCauchy

/-!
# Quaternionic Hermitean Cauchy integrals and Hilbert transforms on the parts

[ABBDeSS13, §§3–4]. On `ℝ^{4n}` (`EuclideanPoint (4 * n + 4)`), for a smooth domain `Γ⁺` and
`ℍ_{4n}`-valued densities `g` on `∂Γ`, read on their four `ℝ_{0,4n}`-valued parts:

* **the spin lifts**: the structure matrices `M_r` and the Fourier matrices `P_m`
  (`P₀ = M₀`, `P₁ = (M₁ − M₃)/√2`, `P₂ = M₂`, `P₃ = (M₁ + M₃)/√2`, `qP`) are orthogonal of
  determinant `1` (`det_quatStructure`, `qP_transpose_mul_self`, `det_qP`), so each is the rotation
  of a spin element (`quatSpin`, `qPSpin`);
* the Cauchy integrals `C_{M,N}[g]` (`qTwistCauchy`; for `M = M_r`, `N = M_s` the paper's
  `C_{r,s}`, (6), `qTwistCauchy_eq_qInt`), the Hilbert transforms `H_{M,N}[g]` (`qTwistHilbert`)
  and the densities `−n_M n_N g` (`qTwistDensity`) on the parts;
* **[ABBDeSS13, Lemma 1]**: `∂_{Y_r} C_{r,s} g = 0` and `∂_{Y_r} C_{s,t} g + ∂_{Y_s} C_{r,t} g = 0`
  off `∂Γ` (`qDiracX_qTwistCauchy_self`, `qDiracX_qTwistCauchy_add`);
* **[ABBDeSS13, Lemma 2]**: the principal value and the Plemelj–Sokhotski formulae
  `C^±_{P,N} g = ∓½ n_P n_N g + ½ H_{P,N} g` for `ν`-Hölder `g` (`tendsto_two_smul_qTwistCauchyTrunc`,
  `tendsto_qTwistCauchy_domainInner`, `tendsto_qTwistCauchy_domainOuter`);
* **[ABBDeSS13, Lemma 3]**: `(C_{r,s} + C_{s,r})^± g = ½(H_{r,s} + H_{s,r}) g ± δ_{rs} g`
  (`tendsto_qTwistCauchy_add_domainInner`, `tendsto_qTwistCauchy_add_domainOuter`), from
  `n_r n_s + n_s n_r = −2δ_{rs}` on `∂Γ` (`qTwistDensity_add_qTwistDensity`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct NNReal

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

/-! ## Spin lifts -/

section Spin

private theorem det_quatBlockHom (B : Matrix (Fin 4) (Fin 4) ℤ) :
    (quatBlockHom n B).det = ((B.det : ℤ) : ℝ) ^ (n + 1) := by
  rw [quatBlockHom, RingHom.comp_apply, RingHom.comp_apply, ← RingHom.map_det]
  simp [Matrix.det_kronecker]

/-- The structure matrices `M_r` have determinant `1`. -/
theorem det_quatStructure (r : Fin 4) : (𝐌 r).det = 1 := by
  rw [quatStructure, det_quatBlockHom]
  have : (quatBlockZ r).det = 1 := by fin_cases r <;> decide
  simp [this]

/-- **The Fourier matrices** `P₀ = M₀`, `P₁ = (M₁ − M₃)/√2`, `P₂ = M₂`, `P₃ = (M₁ + M₃)/√2`. -/
def qP (n : ℕ) : Fin 4 → Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ :=
  ![quatStructure n 0, (Real.sqrt 2)⁻¹ • (quatStructure n 1 - quatStructure n 3),
    quatStructure n 2, (Real.sqrt 2)⁻¹ • (quatStructure n 1 + quatStructure n 3)]

private theorem sqrt_two_inv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- The Fourier matrices are orthogonal. -/
theorem qP_transpose_mul_self (m : Fin 4) : (qP n m).transpose * qP n m = 1 := by
  have h11 := quatStructure_transpose_mul_self n 1
  have h33 := quatStructure_transpose_mul_self n 3
  have h13 := eq_neg_of_add_eq_zero_right
    (quatStructure_transpose_mul_add n (show (1 : Fin 4) ≠ 3 by decide))
  have key : ∀ A : 𝕄at, A.transpose * A = (2 : ℝ) • 1 →
      ((Real.sqrt 2)⁻¹ • A).transpose * ((Real.sqrt 2)⁻¹ • A) = 1 := fun A h => by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul,
      sqrt_two_inv_sq]
    norm_num
  fin_cases m
  · exact quatStructure_transpose_mul_self n 0
  · refine key _ ?_
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h11, h33, h13]
    module
  · exact quatStructure_transpose_mul_self n 2
  · refine key _ ?_
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h11, h33, h13]
    module

private theorem det_sqrt_two_inv_smul (B : Matrix (Fin 4) (Fin 4) ℤ) (hB : B.det = 4) :
    ((Real.sqrt 2)⁻¹ • quatBlockHom n B).det = 1 := by
  rw [Matrix.det_smul, det_quatBlockHom, hB, Fintype.card_fin,
    show 4 * n + 4 = 4 * (n + 1) by ring, pow_mul, ← mul_pow]
  have : (Real.sqrt 2)⁻¹ ^ 4 = (1 / 4 : ℝ) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [inv_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, h2]; norm_num
  rw [this]; norm_num

/-- The Fourier matrices have determinant `1`. -/
theorem det_qP (m : Fin 4) : (qP n m).det = 1 := by
  fin_cases m
  · exact det_quatStructure 0
  · simp only [qP, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, quatStructure,
      ← map_sub]
    exact det_sqrt_two_inv_smul _ (by decide)
  · exact det_quatStructure 2
  · simp only [qP, quatStructure, ← map_add]
    exact det_sqrt_two_inv_smul _ (by decide)

/-- `P_m` is the rotation `v ↦ s v s̄` of a spin element. -/
theorem exists_qP_spin (m : Fin 4) : ∃ s : spinGroup (euclideanQuadraticForm (4 * n + 4)),
    ∀ v, spinAd s (CliffordAlgebra.ι _ v) = twistVec (qP n m) v :=
  exists_spinAd_eq_twistVec (qP_transpose_mul_self m) (det_qP m)

/-- The spin lift of `P_m`. -/
def qPSpin (n : ℕ) (m : Fin 4) : spinGroup (euclideanQuadraticForm (4 * n + 4)) :=
  Classical.choose (exists_qP_spin (n := n) m)

theorem qPSpin_spec (m : Fin 4) (v : Fin (4 * n + 4) → ℝ) :
    spinAd (qPSpin n m) (CliffordAlgebra.ι _ v) = twistVec (qP n m) v :=
  Classical.choose_spec (exists_qP_spin (n := n) m) v

/-- The spin lift of `M_r`. -/
def quatSpin (n : ℕ) (r : Fin 4) : spinGroup (euclideanQuadraticForm (4 * n + 4)) :=
  Classical.choose (exists_spinAd_eq_twistVec (quatStructure_transpose_mul_self n r)
    (det_quatStructure r))

theorem quatSpin_spec (r : Fin 4) (v : Fin (4 * n + 4) → ℝ) :
    spinAd (quatSpin n r) (CliffordAlgebra.ι _ v) = twistVec (𝐌 r) v :=
  Classical.choose_spec (exists_spinAd_eq_twistVec (quatStructure_transpose_mul_self n r)
    (det_quatStructure r)) v

end Spin

/-! ## The transforms on the parts -/

section Transforms

variable (D : SmoothDomain (4 * n + 4))

/-- **The Cauchy integral `C_{M,N}[g]`** of an `ℍ_{4n}`-valued density, on the parts; for
`M = M_r`, `N = M_s` the paper's `C_{r,s} g` [ABBDeSS13, (6)]. -/
def qTwistCauchy (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) : ℍ𝔸 :=
  ∑ w, twistCauchy D M N (fun ζ => qPart w (g ζ)) Y ⊗ₜ qb w

/-- The truncated Cauchy integral on the parts. -/
def qTwistCauchyTrunc (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (ξ : 𝔼₂) (ε : ℝ) : ℍ𝔸 :=
  ∑ w, twistCauchyTrunc D M N (fun ζ => qPart w (g ζ)) ξ ε ⊗ₜ qb w

/-- **The Hilbert transform `H_{M,N}[g]`** on the parts; for `M = M_r`, `N = M_s` the paper's
`H_{r,s} g = 2 p.v. ∫ E_r n_s g` [ABBDeSS13, p. 12]. -/
def qTwistHilbert (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (ξ : 𝔼₂) : ℍ𝔸 :=
  ∑ w, twistHilbert D M N (fun ζ => qPart w (g ζ)) ξ ⊗ₜ qb w

/-- The density `−n_M n_N g`. -/
def qTwistDensity (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (ζ : 𝔼₂) : ℍ𝔸 :=
  ∑ w, twistDensity D M N (fun ζ => qPart w (g ζ)) ζ ⊗ₜ qb w

/-- The parts of `g` are `ν`-Hölder on `∂Γ`, in coordinates. -/
def QHolder (ν : ℝ≥0) (g : 𝔼₂ → ℍ𝔸) : Prop :=
  ∀ w, ∃ L, HolderOnWith L ν (fun ζ => 𝔈 (qPart w (g ζ))) D.boundary

/-- The parts of `g` are continuous on `∂Γ`, in coordinates. -/
def QCont (g : 𝔼₂ → ℍ𝔸) : Prop := ∀ w, ContinuousOn (fun ζ => 𝔈 (qPart w (g ζ))) D.boundary

variable {D}

theorem QHolder.qCont {ν : ℝ≥0} (hν : 0 < ν) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    QCont D g := fun w => by
  obtain ⟨L, hL⟩ := hg w
  exact hL.continuousOn hν

theorem qPart_qTwistCauchy (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) (w : Fin 4) :
    qPart w (qTwistCauchy D M N g Y) = twistCauchy D M N (fun ζ => qPart w (g ζ)) Y := by
  rw [qTwistCauchy, qPart_sum_tmul]

theorem qPart_qTwistHilbert (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (ξ : 𝔼₂) (w : Fin 4) :
    qPart w (qTwistHilbert D M N g ξ) = twistHilbert D M N (fun ζ => qPart w (g ζ)) ξ := by
  rw [qTwistHilbert, qPart_sum_tmul]

theorem qPart_qTwistDensity (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (ζ : 𝔼₂) (w : Fin 4) :
    qPart w (qTwistDensity D M N g ζ) = twistDensity D M N (fun ζ => qPart w (g ζ)) ζ := by
  rw [qTwistDensity, qPart_sum_tmul]

/-- **[ABBDeSS13, (6)]**: `C_{r,s} g(Y) = ∫_{∂Γ} E_r(X − Y) n_s(X) g(X) dS(X)`. -/
theorem qTwistCauchy_eq_qInt (r s : Fin 4) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) :
    qTwistCauchy D (𝐌 r) (𝐌 s) g Y =
      qInt D.surfaceMeasure (fun ζ => qE r (𝔢 ζ - Y) * qNormal D s ζ * g ζ) := by
  rw [qTwistCauchy, qInt]
  refine Finset.sum_congr rfl fun w _ => congrArg (· ⊗ₜ[ℝ] qb w) ?_
  simp only [rInt, twistCauchy, qE, qNormal, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    qPart_tmul_one_mul]

/-- `−n_r n_r g = g` on `∂Γ`, and `−(n_r n_s + n_s n_r) g = 0` for `r ≠ s`: the densities of
[ABBDeSS13, Lemma 3] add to `2δ_{rs} g`. -/
theorem qTwistDensity_add_qTwistDensity (r s : Fin 4) (g : 𝔼₂ → ℍ𝔸) {ζ : 𝔼₂}
    (hζ : ζ ∈ D.boundary) :
    qTwistDensity D (𝐌 r) (𝐌 s) g ζ + qTwistDensity D (𝐌 s) (𝐌 r) g ζ =
      if r = s then (2 : ℝ) • g ζ else 0 := by
  apply qext
  intro w
  rw [map_add, qPart_qTwistDensity, qPart_qTwistDensity]
  split_ifs with h
  · subst h
    rw [twistDensity_self (quatStructure_transpose_mul_self n r) _ hζ, map_smul, two_smul]
  · have ha := twistVec_anticomm (quatStructure_transpose_mul_add n h) (𝔢 (D.normal ζ))
    simp only [twistDensity, twistNormal, map_zero]
    rw [← neg_add, ← add_mul, ha, zero_mul, neg_zero]

/-! ### [ABBDeSS13, Lemma 1] -/

private theorem qDiracX_qTwistCauchy (q : Fin 4) (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) :
    qDiracX q (qTwistCauchy D M N g) Y =
      ∑ w, twistDirac (𝐌 q) (twistCauchy D M N (fun ζ => qPart w (g ζ))) Y ⊗ₜ qb w := by
  rw [qDiracX]
  simp only [qPart_qTwistCauchy]

/-- **[ABBDeSS13, Lemma 1 (i)]**: `∂_{Y_r} C_{r,s} g = 0` off `∂Γ`. -/
theorem qDiracX_qTwistCauchy_self (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) : qDiracX r (qTwistCauchy D (𝐌 r) (𝐌 s) g) Y = 0 := by
  rw [qDiracX_qTwistCauchy]
  simp only [twistDirac_twistCauchy_self (quatStructure_transpose_mul_self n r) _ (hg _) hY,
    TensorProduct.zero_tmul, Finset.sum_const_zero]

/-- **[ABBDeSS13, Lemma 1 (ii)]**: `∂_{Y_r} C_{s,t} g + ∂_{Y_s} C_{r,t} g = 0` off `∂Γ`. -/
theorem qDiracX_qTwistCauchy_add (r s t : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    qDiracX r (qTwistCauchy D (𝐌 s) (𝐌 t) g) Y + qDiracX s (qTwistCauchy D (𝐌 r) (𝐌 t) g) Y =
      0 := by
  by_cases h : r = s
  · subst h
    rw [qDiracX_qTwistCauchy_self r t hg hY, add_zero]
  rw [qDiracX_qTwistCauchy, qDiracX_qTwistCauchy, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [← TensorProduct.add_tmul, twistDirac_twistCauchy_add
    (quatStructure_transpose_mul_add n (Ne.symm h)) _ (hg w) hY, TensorProduct.zero_tmul]

/-! ### [ABBDeSS13, Lemmas 2 and 3] -/

private theorem tendsto_qCoord_of_parts {ι : Type*} {l : Filter ι} {F : ι → ℍ𝔸} {x : ℍ𝔸}
    (h : ∀ w, Tendsto (fun i => 𝔈 (qPart w (F i))) l (𝓝 (𝔈 (qPart w x)))) :
    Tendsto (fun i => qCoord (F i)) l (𝓝 (qCoord x)) :=
  tendsto_pi_nhds.2 h

variable {P : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ} {s : spinGroup (euclideanQuadraticForm (4 * n + 4))}
  (hs : ∀ v : Fin (4 * n + 4) → ℝ,
    spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (4 * n + 4)) v) = twistVec P v)
  (hP : P.transpose * P = 1) {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
include hs hP hν hν1

/-- **The principal value** [ABBDeSS13, Lemma 2]:
`2 ∫_{|X − U| > ε} E_P(X − U) n_N(X) g(X) dS(X) → H_{P,N} g(U)`. -/
theorem tendsto_two_smul_qTwistCauchyTrunc (N : 𝕄at) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g)
    {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 : ℝ) • qCoord (qTwistCauchyTrunc D P N g ξ ε)) (𝓝[>] 0)
      (𝓝 (qCoord (qTwistHilbert D P N g ξ))) := by
  refine tendsto_pi_nhds.2 fun w => ?_
  obtain ⟨L, hL⟩ := hg w
  have h := tendsto_two_smul_twistCauchyTrunc hs hP (by omega) hν hν1 N hL hξ
  simpa only [qCoord, Pi.smul_apply, qTwistCauchyTrunc, qTwistHilbert, qPart_sum_tmul] using h

/-- **The Plemelj–Sokhotski formula from inside** [ABBDeSS13, Lemma 2]:
`C_{P,N} g(Y) → −½ n_P n_N g(U) + ½ H_{P,N} g(U)` as `Y → U` in `Γ⁺`. -/
theorem tendsto_qTwistCauchy_domainInner (N : 𝕄at) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g)
    {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qTwistCauchy D P N g Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • qTwistDensity D P N g ξ + (2 : ℝ)⁻¹ • qTwistHilbert D P N g ξ))) := by
  refine tendsto_qCoord_of_parts fun w => ?_
  obtain ⟨L, hL⟩ := hg w
  have h := tendsto_twistCauchy_domainInner hs hP (by omega) hν hν1 N hL hξ
  convert h using 2
  · funext Y
    rw [qPart_qTwistCauchy, cliffordCoordinates_apply]
  · simp only [map_add, map_smul, qPart_qTwistDensity, qPart_qTwistHilbert]

/-- **The Plemelj–Sokhotski formula from outside** [ABBDeSS13, Lemma 2]:
`C_{P,N} g(Y) → ½ n_P n_N g(U) + ½ H_{P,N} g(U)` as `Y → U` in `Γ⁻`. -/
theorem tendsto_qTwistCauchy_domainOuter (N : 𝕄at) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g)
    {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qTwistCauchy D P N g Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord (-((2 : ℝ)⁻¹ • qTwistDensity D P N g ξ) +
        (2 : ℝ)⁻¹ • qTwistHilbert D P N g ξ))) := by
  refine tendsto_qCoord_of_parts fun w => ?_
  obtain ⟨L, hL⟩ := hg w
  have h := tendsto_twistCauchy_domainOuter hs hP (by omega) hν hν1 N hL hξ
  convert h using 2
  · funext Y
    rw [qPart_qTwistCauchy, cliffordCoordinates_apply]
  · simp only [map_add, map_neg, map_smul, qPart_qTwistDensity, qPart_qTwistHilbert]

end Transforms

/-! ### [ABBDeSS13, Lemma 3] -/

section Lemma3

variable {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
include hν hν1

/-- **[ABBDeSS13, Lemma 3], from inside**: `(C_{r,s} + C_{s,r}) g(Y) →
½(H_{r,s} + H_{s,r}) g(U) + δ_{rs} g(U)`. -/
theorem tendsto_qTwistCauchy_add_domainInner (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g)
    {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g Y + qTwistCauchy D (𝐌 s) (𝐌 r) g Y))
      (𝓝[domainInner D] (𝔢 ξ)) (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qTwistHilbert D (𝐌 r) (𝐌 s) g ξ +
        qTwistHilbert D (𝐌 s) (𝐌 r) g ξ) + if r = s then g ξ else 0))) := by
  have h := (tendsto_qTwistCauchy_domainInner (quatSpin_spec r)
    (quatStructure_transpose_mul_self n r) hν hν1 (𝐌 s) hg hξ).add
    (tendsto_qTwistCauchy_domainInner (quatSpin_spec s)
      (quatStructure_transpose_mul_self n s) hν hν1 (𝐌 r) hg hξ)
  simp only [← qCoord_add] at h
  convert h using 2
  have e := qTwistDensity_add_qTwistDensity (D := D) r s g hξ
  rw [show ∀ a b c d : ℍ𝔸, (2 : ℝ)⁻¹ • a + (2 : ℝ)⁻¹ • c + ((2 : ℝ)⁻¹ • b + (2 : ℝ)⁻¹ • d) =
    (2 : ℝ)⁻¹ • (c + d) + (2 : ℝ)⁻¹ • (a + b) from fun a b c d => by module, e]
  split_ifs <;> simp [smul_smul]

/-- **[ABBDeSS13, Lemma 3], from outside**: `(C_{r,s} + C_{s,r}) g(Y) →
½(H_{r,s} + H_{s,r}) g(U) − δ_{rs} g(U)`. -/
theorem tendsto_qTwistCauchy_add_domainOuter (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g)
    {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g Y + qTwistCauchy D (𝐌 s) (𝐌 r) g Y))
      (𝓝[domainOuter D] (𝔢 ξ)) (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qTwistHilbert D (𝐌 r) (𝐌 s) g ξ +
        qTwistHilbert D (𝐌 s) (𝐌 r) g ξ) - if r = s then g ξ else 0))) := by
  have h := (tendsto_qTwistCauchy_domainOuter (quatSpin_spec r)
    (quatStructure_transpose_mul_self n r) hν hν1 (𝐌 s) hg hξ).add
    (tendsto_qTwistCauchy_domainOuter (quatSpin_spec s)
      (quatStructure_transpose_mul_self n s) hν hν1 (𝐌 r) hg hξ)
  simp only [← qCoord_add] at h
  convert h using 2
  have e := qTwistDensity_add_qTwistDensity (D := D) r s g hξ
  rw [show ∀ a b c d : ℍ𝔸, -((2 : ℝ)⁻¹ • a) + (2 : ℝ)⁻¹ • c + (-((2 : ℝ)⁻¹ • b) +
    (2 : ℝ)⁻¹ • d) = (2 : ℝ)⁻¹ • (c + d) - (2 : ℝ)⁻¹ • (a + b) from fun a b c d => by module, e]
  split_ifs <;> simp [smul_smul]

end Lemma3

/-! ## The printed columns -/

section Columns

variable (D : SmoothDomain (4 * n + 4))

/-- **The printed circulant column** of [ABBDeSS13, p. 9 and (11)] for a table `T_{r,s}`:
`(¼(T₀₀ + T₁₁ + T₂₂ + T₃₃), ¼(T₀₀ − T₂₂ + j(T₁₃ + T₃₁)), ¼(T₀₀ − T₁₁ + T₂₂ − T₃₃),
¼(T₀₀ − T₂₂ − j(T₁₃ + T₃₁)))`. -/
def qComb (T : Fin 4 → Fin 4 → ℍ𝔸) : Fin 4 → ℍ𝔸 :=
  ![(1 / 4 : ℝ) • (T 0 0 + T 1 1 + T 2 2 + T 3 3),
    (1 / 4 : ℝ) • (T 0 0 - T 2 2 + qu 2 * (T 1 3 + T 3 1)),
    (1 / 4 : ℝ) • (T 0 0 - T 1 1 + T 2 2 - T 3 3),
    (1 / 4 : ℝ) • (T 0 0 - T 2 2 - qu 2 * (T 1 3 + T 3 1))]

/-- The `k`-th entry of the circulant column of `C[·]` [ABBDeSS13, p. 9], applied to `h` at `Y`. -/
def qCauchyCoeff (k : Fin 4) (h : 𝔼₂ → ℍ𝔸) (Y : 𝔼) : ℍ𝔸 :=
  qComb (fun r s => qTwistCauchy D (𝐌 r) (𝐌 s) h Y) k

/-- The `k`-th entry of the circulant column of `H[·]` [ABBDeSS13, (11)], applied to `h` at `U`. -/
def qHilbertCoeff (k : Fin 4) (h : 𝔼₂ → ℍ𝔸) (ξ : 𝔼₂) : ℍ𝔸 :=
  qComb (fun r s => qTwistHilbert D (𝐌 r) (𝐌 s) h ξ) k

/-- **The first column of `C[G]`**, `G` the circulant matrix with first column `G`:
`C[G]_{a0} = ∑_c A_{a−c}[g_c]`. -/
def qCauchyCol (G : Fin 4 → 𝔼₂ → ℍ𝔸) (a : Fin 4) (Y : 𝔼) : ℍ𝔸 :=
  ∑ c, qCauchyCoeff D (a - c) (G c) Y

/-- **The first column of `H[G]`** [ABBDeSS13, (11)]. -/
def qHilbertCol (G : Fin 4 → 𝔼₂ → ℍ𝔸) (a : Fin 4) (ξ : 𝔼₂) : ℍ𝔸 :=
  ∑ c, qHilbertCoeff D (a - c) (G c) ξ

end Columns

end CliffordAnalysis
