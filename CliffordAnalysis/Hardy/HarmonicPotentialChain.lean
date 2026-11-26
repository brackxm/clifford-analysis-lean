/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MultivectorHarmonicConjugate
public import ClassicalAnalysis.HalfSpace.PotentialChain
public import CliffordAnalysis.Smooth.ComplexCliffordCoordinates

/-!
# The chain of harmonic and monogenic potentials in `ℝ₊^{m+1}`

[BDeBDeS14]. In `ℝ_{0,m+1}` (`EuclideanCliffordAlgebra (m + 1)`, `e₀ = ι e_0`, `ē₀ = −e₀`,
`eⱼ = ι e_{j+1}`), the potentials `C_k = ½A_k + ½ē₀B_k` of the upper half space and their boundary
values `c_k = ½a_k + ½ē₀b_k` are all read on the Fourier side: their symbols are
`σ_k(ξ) e^{−2π|ξ|x₀} X(ξ)`, `σ_k = (−2π|ξ|)^{−k−1}` (`chainSymbol`), with `X(ξ)` in the
four-dimensional algebra spanned by `1`, `h = (i/|ξ|)ξ̲` (the symbol of the Hilbert transform),
`ē₀` and `ē₀h`, where `h² = 1`, `ē₀² = −1`, `hē₀ = −ē₀h` (`ChainCoeff`): `A_k ↔ 1`, `B_k ↔ h`,
`ē₀B_k ↔ ē₀h`, `C_k ↔ ½(1 + ē₀h)`.

* `ChainCoeff` — the coefficients `α + βh + γē₀ + δē₀h`, their product, and `a`, `b`, `e0b`, `c`;
  `chainCoeffEval` — `ℓ` of the complexified symbol at `ξ`;
  `sum_dual_mul_chainCoeffEval` — **the product rule** `∑_{I,J} ℓ(e_Ie_J) X_I(ξ) Y_J(ξ) = ℓ((XY)(ξ))`;
* `chainDist m k t X` — the `ℝ_{0,m+1}`-valued tempered distribution with symbol
  `σ_k e^{−2π|ξ|t} X`, read through every `ℓ` (the convention of
  `ClassicalAnalysis/DistributionTheory/AlgebraValuedConvolution.lean`):
  for `t > 0` the kernel `C(·, t)`, for `t = 0` its boundary value;
  `isFunctionDist_fourier_chainDist`;
* `isBasisConvolution_chainDist` — **the convolution rule** of the chain:
  `D(j, s, X) ∗ D(k, t, Y) = D(j + k + 1, s + t, XY)`, genuine, for `j + 1, k + 1, j + k + 2 < m`;
* `chainDiracDist` — `∂D = ∑ⱼ eⱼ∂ⱼD` on such distributions; `neg_chainDiracDist_chainDist` —
  `−∂D(k, t, X) = D(k − 1, t, hX)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Module Set ClassicalAnalysis
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv

namespace CliffordAnalysis

variable {m : ℕ}

set_option hygiene false in
local notation "Cl" => EuclideanCliffordAlgebra (m + 1)
set_option hygiene false in
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## The coefficient algebra -/

/-- **The coefficients** `α + βh + γē₀ + δē₀h` of a symbol of the chain, `h = (i/|ξ|)ξ̲`. -/
@[ext]
structure ChainCoeff where
  /-- The coefficient of `1`. -/
  one : ℂ
  /-- The coefficient of `h`. -/
  hil : ℂ
  /-- The coefficient of `ē₀`. -/
  ezero : ℂ
  /-- The coefficient of `ē₀h`. -/
  ezeroHil : ℂ

namespace ChainCoeff

/-- The product, from `h² = 1`, `ē₀² = −1`, `hē₀ = −ē₀h`. -/
instance : Mul ChainCoeff :=
  ⟨fun X Y => ⟨X.one * Y.one + X.hil * Y.hil - X.ezero * Y.ezero + X.ezeroHil * Y.ezeroHil,
    X.one * Y.hil + X.hil * Y.one - X.ezero * Y.ezeroHil + X.ezeroHil * Y.ezero,
    X.one * Y.ezero - X.hil * Y.ezeroHil + X.ezero * Y.one + X.ezeroHil * Y.hil,
    X.one * Y.ezeroHil - X.hil * Y.ezero + X.ezero * Y.hil + X.ezeroHil * Y.one⟩⟩

theorem mul_def (X Y : ChainCoeff) : X * Y =
    ⟨X.one * Y.one + X.hil * Y.hil - X.ezero * Y.ezero + X.ezeroHil * Y.ezeroHil,
    X.one * Y.hil + X.hil * Y.one - X.ezero * Y.ezeroHil + X.ezeroHil * Y.ezero,
    X.one * Y.ezero - X.hil * Y.ezeroHil + X.ezero * Y.one + X.ezeroHil * Y.hil,
    X.one * Y.ezeroHil - X.hil * Y.ezero + X.ezero * Y.hil + X.ezeroHil * Y.one⟩ := rfl

/-- `1`: the scalar potentials `A_k` and their boundary values `a_k`. -/
def a : ChainCoeff := ⟨1, 0, 0, 0⟩

/-- `h`: the vector potentials `B_k` and their boundary values `b_k`. -/
def b : ChainCoeff := ⟨0, 1, 0, 0⟩

/-- `ē₀h`: `ē₀B_k` and `ē₀b_k`. -/
def e0b : ChainCoeff := ⟨0, 0, 0, 1⟩

/-- `ē₀`. -/
def e0 : ChainCoeff := ⟨0, 0, 1, 0⟩

/-- `½(1 + ē₀h)`: the monogenic potentials `C_k = ½A_k + ½ē₀B_k` and `c_k`. -/
def c : ChainCoeff := ⟨1 / 2, 0, 0, 1 / 2⟩

end ChainCoeff

/-- **`ℓ` of the complexified symbol** `X(ξ) = α + βh(ξ) + γē₀ + δē₀h(ξ)`, `h(ξ) = (i/|ξ|)ξ̲`. -/
def chainCoeffEval (ℓ : Module.Dual ℝ Cl) (X : ChainCoeff) (ξ : 𝔼) : ℂ :=
  X.one * (ℓ 1 : ℂ) + X.ezero * (ℓ (conjGenZero m) : ℂ) +
    Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ) * (X.hil * (ℓ (ι (spatialVec ξ)) : ℂ) +
      X.ezeroHil * (ℓ (conjGenZero m * ι (spatialVec ξ)) : ℂ))

theorem conjGenZero_mul_self : conjGenZero m * conjGenZero m = -1 := by
  rw [conjGenZero, cliffordConj_ι, neg_mul_neg, ι_zero_mul_self]

theorem spatialVec_mul_conjGenZero (ξ : 𝔼) :
    ι (spatialVec ξ) * conjGenZero m = -(conjGenZero m * ι (spatialVec ξ)) := by
  rw [conjGenZero, cliffordConj_ι, mul_neg, neg_mul, neg_neg, ι_zero_mul_spatialVec]

theorem spatialVec_mul_self (ξ : 𝔼) :
    ι (spatialVec ξ) * ι (spatialVec ξ) = -(‖ξ‖ ^ 2) • (1 : Cl) := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum, sum_sq_spatialVec,
    Algebra.algebraMap_eq_smul_one]

theorem spatialVec_mul_conjGenZero_mul_spatialVec (ξ : 𝔼) :
    ι (spatialVec ξ) * (conjGenZero m * ι (spatialVec ξ)) = (‖ξ‖ ^ 2) • conjGenZero m := by
  rw [← mul_assoc, spatialVec_mul_conjGenZero, neg_mul, mul_assoc, spatialVec_mul_self,
    mul_smul_comm, mul_one, neg_smul, neg_neg]

/-- `∑_{I,J} ℓ(e_Ie_J)(∑ᵢ cᵢ (rᵢ)_I)(∑ⱼ dⱼ (sⱼ)_J) = ∑ᵢⱼ cᵢdⱼ ℓ(rᵢsⱼ)`: `ℓ(xy)` extended
bilinearly to complex combinations. -/
theorem sum_dual_mul_sum {κ : Type*} [Fintype κ] {𝔄 : Type*} [Ring 𝔄] [Algebra ℝ 𝔄]
    (bs : Module.Basis κ ℝ 𝔄) (ℓ : Module.Dual ℝ 𝔄) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (c : ι₁ → ℂ) (r : ι₁ → 𝔄) (d : ι₂ → ℂ) (s : ι₂ → 𝔄) :
    ∑ I : κ × κ, (ℓ (bs I.1 * bs I.2) : ℂ) * (∑ i, c i * (bs.coord I.1 (r i) : ℂ)) *
        (∑ j, d j * (bs.coord I.2 (s j) : ℂ)) =
      ∑ i, ∑ j, c i * d j * (ℓ (r i * s j) : ℂ) := by
  calc _ = ∑ I : κ × κ, ∑ i, ∑ j, (ℓ (bs I.1 * bs I.2) : ℂ) * (c i * (bs.coord I.1 (r i) : ℂ)) *
        (d j * (bs.coord I.2 (s j) : ℂ)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ I : κ × κ, (ℓ (bs I.1 * bs I.2) : ℂ) * (c i * (bs.coord I.1 (r i) : ℂ)) *
        (d j * (bs.coord I.2 (s j) : ℂ)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [dual_mul_eq_sum bs ℓ (r i) (s j)]
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ => by ring

theorem chainCoeffEval_eq_sum (ℓ : Module.Dual ℝ Cl) (X : ChainCoeff) (ξ : 𝔼) :
    chainCoeffEval ℓ X ξ = ∑ i : Fin 4, ![X.one, X.ezero,
      Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ) * X.hil, Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ) * X.ezeroHil] i *
        (ℓ (![1, conjGenZero m, ι (spatialVec ξ), conjGenZero m * ι (spatialVec ξ)] i) : ℂ) := by
  simp only [chainCoeffEval, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The product rule of the symbols**: for `ξ ≠ 0`,
`∑_{I,J} ℓ(e_Ie_J) X_I(ξ) Y_J(ξ) = ℓ((XY)(ξ))`, `X_I` the coordinates of the complexified `X(ξ)`. -/
theorem sum_dual_mul_chainCoeffEval (ℓ : Module.Dual ℝ Cl) (X Y : ChainCoeff) {ξ : 𝔼}
    (hξ : ξ ≠ 0) :
    ∑ I : Finset (Fin (m + 1)) × Finset (Fin (m + 1)),
        (ℓ (euclideanCliffordBasis (m + 1) I.1 * euclideanCliffordBasis (m + 1) I.2) : ℂ) *
          chainCoeffEval ((euclideanCliffordBasis (m + 1)).coord I.1) X ξ *
          chainCoeffEval ((euclideanCliffordBasis (m + 1)).coord I.2) Y ξ =
      chainCoeffEval ℓ (X * Y) ξ := by
  simp only [chainCoeffEval_eq_sum]
  rw [sum_dual_mul_sum]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul,
    mul_one, conjGenZero_mul_self]
  have h1 : conjGenZero m * (conjGenZero m * ι (spatialVec ξ)) = -ι (spatialVec ξ) := by
    rw [← mul_assoc, conjGenZero_mul_self, neg_one_mul]
  have h2 : ι (spatialVec ξ) * conjGenZero m = -(conjGenZero m * ι (spatialVec ξ)) :=
    spatialVec_mul_conjGenZero ξ
  have h3 : ι (spatialVec ξ) * ι (spatialVec ξ) = -(‖ξ‖ ^ 2) • (1 : Cl) := spatialVec_mul_self ξ
  have h4 : ι (spatialVec ξ) * (conjGenZero m * ι (spatialVec ξ)) =
      (‖ξ‖ ^ 2) • conjGenZero m := by
    rw [← mul_assoc, h2, neg_mul, mul_assoc, h3, mul_smul_comm, mul_one, neg_smul, neg_neg]
  have h5 : conjGenZero m * ι (spatialVec ξ) * conjGenZero m = ι (spatialVec ξ) := by
    rw [mul_assoc, h2, mul_neg, ← mul_assoc, conjGenZero_mul_self, neg_one_mul, neg_neg]
  have h6 : conjGenZero m * ι (spatialVec ξ) * ι (spatialVec ξ) =
      -(‖ξ‖ ^ 2) • conjGenZero m := by
    rw [mul_assoc, h3, mul_smul_comm, mul_one]
  have h7 : conjGenZero m * ι (spatialVec ξ) * (conjGenZero m * ι (spatialVec ξ)) =
      -(‖ξ‖ ^ 2) • (1 : Cl) := by
    rw [← mul_assoc, h5, h3]
  rw [h1, h2, h3, h4, h5, h6, h7]
  simp only [map_neg, map_smul, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_pow, ChainCoeff.mul_def]
  have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  push_cast
  field_simp
  linear_combination (-((ℓ 1 : ℂ) * (‖ξ‖ : ℂ) * (Y.hil * X.hil + Y.ezeroHil * X.ezeroHil)) -
    (ℓ (conjGenZero m) : ℂ) * (‖ξ‖ : ℂ) * (Y.hil * X.ezeroHil - Y.ezeroHil * X.hil)) *
      Complex.I_sq

/-- `|ℓ(ξ̲)| ≤ |ξ| ∑ⱼ |ℓ(a eⱼ)|`, and likewise after left multiplication by `a`. -/
theorem abs_dual_mul_spatialVec_le (ℓ : Module.Dual ℝ Cl) (a : Cl) (ξ : 𝔼) :
    |ℓ (a * ι (spatialVec ξ))| ≤ ‖ξ‖ * ∑ j : Fin m, |ℓ (a * ι (standardBasisVector j.succ))| := by
  have h : ℓ (a * ι (spatialVec ξ)) = ∑ j : Fin m, ξ j * ℓ (a * ι (standardBasisVector j.succ)) := by
    simp [spatialVec, map_sum, Finset.mul_sum]
  rw [h, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  gcongr
  exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le ξ j)

/-- **The symbols of the chain are bounded** in `ξ`: `|ℓ(X(ξ))| ≤ C`. -/
theorem exists_norm_chainCoeffEval_le (ℓ : Module.Dual ℝ Cl) (X : ChainCoeff) :
    ∃ C, 0 ≤ C ∧ ∀ ξ : 𝔼, ‖chainCoeffEval ℓ X ξ‖ ≤ C := by
  set S₁ := ∑ j : Fin m, |ℓ (1 * ι (standardBasisVector j.succ))|
  set S₂ := ∑ j : Fin m, |ℓ (conjGenZero m * ι (standardBasisVector j.succ))|
  refine ⟨‖X.one‖ * |ℓ 1| + ‖X.ezero‖ * |ℓ (conjGenZero m)| + (‖X.hil‖ * S₁ + ‖X.ezeroHil‖ * S₂),
    by positivity, fun ξ => ?_⟩
  have h1 := abs_dual_mul_spatialVec_le ℓ 1 ξ
  have h2 := abs_dual_mul_spatialVec_le ℓ (conjGenZero m) ξ
  rw [one_mul] at h1
  have hk : ‖ξ‖⁻¹ * ‖ξ‖ ≤ 1 := by
    rcases eq_or_ne ξ 0 with rfl | h0
    · simp
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  rw [chainCoeffEval]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.2 (norm_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_add]
    have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hi : 0 ≤ ‖ξ‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    have ha : ‖ξ‖⁻¹ * |ℓ (ι (spatialVec ξ))| ≤ S₁ :=
      calc ‖ξ‖⁻¹ * |ℓ (ι (spatialVec ξ))| ≤ ‖ξ‖⁻¹ * (‖ξ‖ * S₁) := by gcongr
        _ = S₁ * (‖ξ‖⁻¹ * ‖ξ‖) := by ring
        _ ≤ S₁ * 1 := by gcongr
        _ = S₁ := mul_one _
    have hb : ‖ξ‖⁻¹ * |ℓ (conjGenZero m * ι (spatialVec ξ))| ≤ S₂ :=
      calc ‖ξ‖⁻¹ * |ℓ (conjGenZero m * ι (spatialVec ξ))| ≤ ‖ξ‖⁻¹ * (‖ξ‖ * S₂) := by gcongr
        _ = S₂ * (‖ξ‖⁻¹ * ‖ξ‖) := by ring
        _ ≤ S₂ * 1 := by gcongr
        _ = S₂ := mul_one _
    calc ‖ξ‖⁻¹ * (‖X.hil‖ * |ℓ (ι (spatialVec ξ))|) +
          ‖ξ‖⁻¹ * (‖X.ezeroHil‖ * |ℓ (conjGenZero m * ι (spatialVec ξ))|)
        = ‖X.hil‖ * (‖ξ‖⁻¹ * |ℓ (ι (spatialVec ξ))|) +
          ‖X.ezeroHil‖ * (‖ξ‖⁻¹ * |ℓ (conjGenZero m * ι (spatialVec ξ))|) := by ring
      _ ≤ ‖X.hil‖ * S₁ + ‖X.ezeroHil‖ * S₂ := by gcongr

/-! ## The `ℝ_{0,m+1}`-valued members of the chain -/

variable (m) in
/-- **The `ℝ_{0,m+1}`-valued tempered distribution with symbol `σ_k e^{−2π|ξ|t} X`**, read through
every `ℓ`: `ℓ(D) = (α ℓ(1) + γ ℓ(ē₀)) A + ∑ⱼ (β ℓ(eⱼ) + δ ℓ(ē₀eⱼ)) Bⱼ` with `A = chainDistA k t`,
`Bⱼ = chainDistB k t j`. For `t > 0` it is the potential `C(·, t)` of coefficients `X`; for `t = 0`
its boundary value. -/
def chainDist (k : ℤ) (t : ℝ) (X : ChainCoeff) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) :
    𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  (X.one * (ℓ 1 : ℂ) + X.ezero * (ℓ (conjGenZero m) : ℂ)) • chainDistA k t +
    ∑ j : Fin m, (X.hil * (ℓ (ι (standardBasisVector j.succ)) : ℂ) +
      X.ezeroHil * (ℓ (conjGenZero m * ι (standardBasisVector j.succ)) : ℂ)) • chainDistB k t j

/-- **The Fourier transform of `D(k, t, X)`** is the function `e^{−2π|ξ|t} σ_k(ξ) ℓ(X(ξ))`. -/
theorem isFunctionDist_fourier_chainDist {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t)
    (X : ChainCoeff) (ℓ : Module.Dual ℝ Cl) :
    IsFunctionDist (𝓕 (chainDist m k t X ℓ))
      fun ξ => expC t ξ * chainSymbol k ξ * chainCoeffEval ℓ X ξ := by
  rw [chainDist, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    FourierTransform.fourier_sum]
  simp only [FourierTransform.fourier_smul]
  refine (((isFunctionDist_fourier_chainDistA hk ht).smul _).add (IsFunctionDist.sum _
    fun j _ => (isFunctionDist_fourier_chainDistB hk ht j).smul _)).congr_ae
    (ae_of_all _ fun ξ => ?_)
  have hv : ∀ a : Cl, (ℓ (a * ι (spatialVec ξ)) : ℂ) =
      ∑ j : Fin m, (ξ j : ℂ) * (ℓ (a * ι (standardBasisVector j.succ)) : ℂ) := fun a => by
    simp [spatialVec, map_sum, Finset.mul_sum]
  have h1 := hv 1
  simp only [one_mul] at h1
  simp only [chainCoeffEval, h1, hv, rieszCoordSymbol_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, mul_add, add_mul]
  push_cast
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ => by ring)

theorem continuous_dual_mul_spatialVec (ℓ : Module.Dual ℝ Cl) (a : Cl) :
    Continuous fun ξ : 𝔼 => ℓ (a * ι (spatialVec ξ)) := by
  have h : (fun ξ : 𝔼 => ℓ (a * ι (spatialVec ξ))) =
      fun ξ => ∑ j : Fin m, ξ j * ℓ (a * ι (standardBasisVector j.succ)) := by
    funext ξ; simp [spatialVec, map_sum, Finset.mul_sum]
  rw [h]
  fun_prop

theorem measurable_chainCoeffEval (ℓ : Module.Dual ℝ Cl) (X : ChainCoeff) :
    Measurable fun ξ : 𝔼 => chainCoeffEval ℓ X ξ := by
  have h1 := continuous_dual_mul_spatialVec ℓ 1
  simp only [one_mul] at h1
  have h2 := continuous_dual_mul_spatialVec ℓ (conjGenZero m)
  unfold chainCoeffEval
  refine measurable_const.add (((measurable_const.mul
    (Complex.measurable_ofReal.comp measurable_norm.inv)).mul ?_))
  exact (measurable_const.mul (Complex.measurable_ofReal.comp h1.measurable)).add
    (measurable_const.mul (Complex.measurable_ofReal.comp h2.measurable))

/-- `|e^{−2π|ξ|t} σ_k(ξ) ℓ(X(ξ))| ≤ C|ξ|^{−k−1}`. -/
theorem exists_norm_chainSymbol_eval_le (k : ℤ) {t : ℝ} (ht : 0 ≤ t) (ℓ : Module.Dual ℝ Cl)
    (X : ChainCoeff) : ∃ C, 0 ≤ C ∧ ∀ ξ : 𝔼,
      ‖expC t ξ * chainSymbol k ξ * chainCoeffEval ℓ X ξ‖ ≤ C * ‖ξ‖ ^ ((-k - 1 : ℤ) : ℝ) := by
  obtain ⟨E, hE0, hE⟩ := exists_norm_chainCoeffEval_le ℓ X
  refine ⟨(2 * π) ^ ((-k - 1 : ℤ) : ℝ) * E, by positivity, fun ξ => ?_⟩
  rw [norm_mul, norm_mul, norm_chainSymbol, expC, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have he : Real.exp (-(2 * π * ‖ξ‖ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := norm_nonneg ξ; have := Real.pi_pos; rw [neg_nonpos]; positivity)
  calc Real.exp (-(2 * π * ‖ξ‖ * t)) * ((2 * π) ^ ((-k - 1 : ℤ) : ℝ) * ‖ξ‖ ^ ((-k - 1 : ℤ) : ℝ)) *
        ‖chainCoeffEval ℓ X ξ‖
      ≤ 1 * ((2 * π) ^ ((-k - 1 : ℤ) : ℝ) * ‖ξ‖ ^ ((-k - 1 : ℤ) : ℝ)) * E := by gcongr; exact hE ξ
    _ = _ := by ring

/-- **The convolution rule of the chain**: `D(j, s, X) ∗ D(k, t, Y) = D(j + k + 1, s + t, XY)`,
a genuine convolution of `ℝ_{0,m+1}`-valued tempered distributions, for `j + 1 < m`, `k + 1 < m`,
`j + k + 2 < m` and `s, t ≥ 0`: the symbols multiply, `σ_jσ_k = σ_{j+k+1}`. -/
theorem isBasisConvolution_chainDist (hm : 0 < m) {j k : ℤ} (hj : j + 1 < m) (hk : k + 1 < m)
    (hjk : j + k + 2 < m) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X Y : ChainCoeff) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s X) (chainDist m k t Y)
      (chainDist m (j + k + 1) (s + t) (X * Y)) := by
  intro ℓ
  set bs := euclideanCliffordBasis (m + 1)
  refine Or.inl ⟨fun I ξ => (ℓ (bs I.1 * bs I.2) : ℂ) *
      (expC s ξ * chainSymbol j ξ * chainCoeffEval (bs.coord I.1) X ξ),
    fun I ξ => expC t ξ * chainSymbol k ξ * chainCoeffEval (bs.coord I.2) Y ξ,
    fun I => ?_, fun I => isFunctionDist_fourier_chainDist hk ht Y _, fun I φ => ?_, ?_⟩
  · show IsFunctionDist (𝓕 ((ℓ (bs I.1 * bs I.2) : ℂ) • chainDist m j s X (bs.coord I.1))) _
    rw [FourierTransform.fourier_smul]
    exact (isFunctionDist_fourier_chainDist hj hs X _).smul _
  · obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_chainSymbol_eval_le j hs (bs.coord I.1) X
    obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_chainSymbol_eval_le k ht (bs.coord I.2) Y
    have hm1 := (measurable_chainCoeffEval (bs.coord I.1) X).aestronglyMeasurable (μ := volume)
    have hm2 := (measurable_chainCoeffEval (bs.coord I.2) Y).aestronglyMeasurable (μ := volume)
    have hσ := (measurable_chainSymbol (m := m) j).aestronglyMeasurable (μ := volume)
    have hσ' := (measurable_chainSymbol (m := m) k).aestronglyMeasurable (μ := volume)
    have hjk' : -(m : ℝ) < ((-j - 1 : ℤ) : ℝ) + ((-k - 1 : ℤ) : ℝ) := by
      have : ((j : ℝ) + k + 2) < m := by exact_mod_cast hjk
      push_cast; linarith
    refine integrable_weight_mul_schwartz (V := 𝔼) (σ := ((-j - 1 : ℤ) : ℝ) + ((-k - 1 : ℤ) : ℝ))
      (C := ‖(ℓ (bs I.1 * bs I.2) : ℂ)‖ * C₁ * C₂) ?_ (by simpa using hjk') (fun ξ => ?_) φ
    · exact aestronglyMeasurable_const.mul
        (((by fun_prop : Continuous (expC (n := m) s)).aestronglyMeasurable.mul hσ).mul hm1) |>.mul
        (((by fun_prop : Continuous (expC (n := m) t)).aestronglyMeasurable.mul hσ').mul hm2)
    · rw [norm_mul, norm_mul]
      calc ‖(ℓ (bs I.1 * bs I.2) : ℂ)‖ *
            ‖expC s ξ * chainSymbol j ξ * chainCoeffEval (bs.coord I.1) X ξ‖ *
            ‖expC t ξ * chainSymbol k ξ * chainCoeffEval (bs.coord I.2) Y ξ‖
          ≤ ‖(ℓ (bs I.1 * bs I.2) : ℂ)‖ * (C₁ * ‖ξ‖ ^ ((-j - 1 : ℤ) : ℝ)) *
            (C₂ * ‖ξ‖ ^ ((-k - 1 : ℤ) : ℝ)) := by gcongr; exacts [h₁ ξ, h₂ ξ]
        _ = ‖(ℓ (bs I.1 * bs I.2) : ℂ)‖ * C₁ * C₂ *
            (‖ξ‖ ^ ((-j - 1 : ℤ) : ℝ) * ‖ξ‖ ^ ((-k - 1 : ℤ) : ℝ)) := by ring
        _ ≤ _ := by gcongr; exact Real.le_rpow_add (norm_nonneg _) _ _
  · have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
    refine (isFunctionDist_fourier_chainDist (by omega) (add_nonneg hs ht) (X * Y) ℓ).congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    rw [← sum_dual_mul_chainCoeffEval ℓ X Y hξ, ← chainSymbol_mul hξ, ← expC_mul_expC,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring

/-! ## The products of the coefficients -/

namespace ChainCoeff

@[simp] theorem a_mul (X : ChainCoeff) : a * X = X := by ext <;> simp [mul_def, a]
@[simp] theorem mul_a (X : ChainCoeff) : X * a = X := by ext <;> simp [mul_def, a]
@[simp] theorem b_mul_b : b * b = a := by ext <;> simp [mul_def, a, b]
@[simp] theorem e0b_mul_e0b : e0b * e0b = a := by ext <;> simp [mul_def, a, e0b]
@[simp] theorem c_mul_c : c * c = c := by ext <;> simp only [mul_def, c] <;> ring
@[simp] theorem c_mul_e0b : c * e0b = c := by ext <;> simp [mul_def, c, e0b]
@[simp] theorem e0b_mul_c : e0b * c = c := by ext <;> simp [mul_def, c, e0b]

end ChainCoeff

/-! ## The Dirac operator and `ē₀` on `ℝ_{0,m+1}`-valued distributions -/

/-- **The Dirac operator** `∂ = ∑ⱼ eⱼ∂ⱼ` of `ℝᵐ` on an `ℝ_{0,m+1}`-valued distribution read through
every `ℓ`: `ℓ(∂D) = ∑ⱼ ∂ⱼ ℓ(eⱼD)`. -/
def chainDiracDist (D : Module.Dual ℝ Cl → 𝓢'(𝔼, ℂ)) (ℓ : Module.Dual ℝ Cl) : 𝓢'(𝔼, ℂ) :=
  ∑ j : Fin m, ∂_{EuclideanSpace.single j (1 : ℝ)}
    (D (ℓ ∘ₗ LinearMap.mulLeft ℝ (ι (standardBasisVector j.succ))))

/-- **Left multiplication by a constant** `a` of an `ℝ_{0,m+1}`-valued distribution:
`ℓ(aD) = (ℓ ∘ a·)(D)`. -/
def cliffordMulLeftDist (a : Cl) (D : Module.Dual ℝ Cl → 𝓢'(𝔼, ℂ)) (ℓ : Module.Dual ℝ Cl) :
    𝓢'(𝔼, ℂ) :=
  D (ℓ ∘ₗ LinearMap.mulLeft ℝ a)

theorem chainCoeffEval_comp_mulLeft (ℓ : Module.Dual ℝ Cl) (X : ChainCoeff) (ξ : 𝔼) :
    chainCoeffEval (ℓ ∘ₗ LinearMap.mulLeft ℝ (conjGenZero m)) X ξ =
      chainCoeffEval ℓ (ChainCoeff.e0 * X) ξ := by
  simp only [chainCoeffEval, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one,
    conjGenZero_mul_self, ← mul_assoc, neg_one_mul, map_neg, ChainCoeff.mul_def, ChainCoeff.e0]
  push_cast
  ring

/-- **`ē₀D(k, t, X) = D(k, t, ē₀X)`.** -/
theorem cliffordMulLeftDist_chainDist {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t)
    (X : ChainCoeff) (ℓ : Module.Dual ℝ Cl) :
    cliffordMulLeftDist (conjGenZero m) (chainDist m k t X) ℓ =
      chainDist m k t (ChainCoeff.e0 * X) ℓ := by
  refine eq_of_isFunctionDist_fourier (isFunctionDist_fourier_chainDist hk ht X _) ?_
  refine (isFunctionDist_fourier_chainDist hk ht _ ℓ).congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [chainCoeffEval_comp_mulLeft]

/-- **`−∂D(k, t, X) = D(k − 1, t, hX)`**: the symbol of `−∂` is `−2πiξ̲ = −2π|ξ|h`. -/
theorem neg_chainDiracDist_chainDist (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t)
    (X : ChainCoeff) (ℓ : Module.Dual ℝ Cl) :
    -chainDiracDist (chainDist m k t X) ℓ = chainDist m (k - 1) t (ChainCoeff.b * X) ℓ := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine eq_of_isFunctionDist_fourier ?_ (isFunctionDist_fourier_chainDist (by omega) ht _ ℓ)
  rw [FourierTransform.fourier_neg, chainDiracDist, FourierTransform.fourier_sum,
    ← neg_one_smul ℂ]
  simp only [fourier_lineDerivOp_eq_smulLeftCLM]
  refine ((IsFunctionDist.sum _ fun j _ => (isFunctionDist_fourier_chainDist hk ht X _).smulLeftCLM
    (hasTemperateGrowth_inner_const _ _)).smul (-1)).congr_ae ?_
  filter_upwards [Measure.ae_ne volume 0] with ξ hξ
  have hv : ∀ w : Cl, ∑ j : Fin m, (ξ j : ℂ) * (ℓ (ι (standardBasisVector j.succ) * w) : ℂ) =
      (ℓ (ι (spatialVec ξ) * w) : ℂ) := fun w => by
    simp [spatialVec, map_sum, Finset.sum_mul]
  have hsum : ∑ j : Fin m, (2 * π * Complex.I * ((⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) *
      (expC t ξ * chainSymbol k ξ *
        chainCoeffEval (ℓ ∘ₗ LinearMap.mulLeft ℝ (ι (standardBasisVector j.succ))) X ξ) =
      2 * π * Complex.I * (expC t ξ * chainSymbol k ξ) *
        (X.one * (ℓ (ι (spatialVec ξ) * 1) : ℂ) +
          X.ezero * (ℓ (ι (spatialVec ξ) * conjGenZero m) : ℂ) +
          Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ) * (X.hil * (ℓ (ι (spatialVec ξ) * ι (spatialVec ξ)) : ℂ) +
            X.ezeroHil * (ℓ (ι (spatialVec ξ) * (conjGenZero m * ι (spatialVec ξ))) : ℂ))) := by
    rw [← hv, ← hv, ← hv, ← hv, Finset.mul_sum]
    simp only [chainCoeffEval, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, Finset.mul_sum, mul_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_one]
    ring
  rw [hsum, ← neg_two_pi_norm_mul_chainSymbol k hξ, mul_one, spatialVec_mul_conjGenZero,
    spatialVec_mul_self, spatialVec_mul_conjGenZero_mul_spatialVec]
  simp only [map_neg, map_smul, smul_eq_mul, chainCoeffEval, ChainCoeff.mul_def, ChainCoeff.b]
  have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  push_cast
  field_simp
  linear_combination (chainSymbol k ξ * (‖ξ‖ : ℂ) * (X.hil * (ℓ 1 : ℂ) -
    X.ezeroHil * (ℓ (conjGenZero m) : ℂ))) * Complex.I_sq

/-- `ξ̲ X(ξ) = −i|ξ| (hX)(ξ)`, read through `ℓ`, for `ξ ≠ 0`. -/
theorem chainCoeffEval_comp_mulLeft_spatialVec (ℓ : Module.Dual ℝ Cl) (X : ChainCoeff) {ξ : 𝔼}
    (hξ : ξ ≠ 0) :
    chainCoeffEval (ℓ ∘ₗ LinearMap.mulLeft ℝ (ι (spatialVec ξ))) X ξ =
      (-Complex.I * (‖ξ‖ : ℂ)) * chainCoeffEval ℓ (ChainCoeff.b * X) ξ := by
  simp only [chainCoeffEval, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one,
    spatialVec_mul_conjGenZero, spatialVec_mul_self, spatialVec_mul_conjGenZero_mul_spatialVec,
    map_neg, map_smul, smul_eq_mul, ChainCoeff.mul_def, ChainCoeff.b]
  have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  push_cast
  field_simp
  linear_combination (X.one * (ℓ (ι (spatialVec ξ)) : ℂ) -
    X.ezero * (ℓ (conjGenZero m * ι (spatialVec ξ)) : ℂ)) * Complex.I_sq

/-! ## The potentials as `ℂ_{m+1}`-valued functions -/

theorem cliffordC_mul_spatialVec (a : Cl) (ξ : 𝔼) :
    cliffordC (m + 1) (a * ι (spatialVec ξ)) =
      ∑ j : Fin m, (ξ j : ℂ) • cliffordC (m + 1) (a * ι (standardBasisVector j.succ)) := by
  simp [spatialVec, map_sum, Finset.mul_sum, Complex.coe_smul]

/-- **`ℓ` extended `ℂ`-linearly** to `ℂ_{m+1}`: `w ↦ ∑_A w_A ℓ(e_A)`. -/
def cliffordEvalC (ℓ : Module.Dual ℝ Cl) : CliffordC m →L[ℂ] ℂ :=
  ∑ I : Finset (Fin (m + 1)), (ℓ (euclideanCliffordBasis (m + 1) I) : ℂ) • EuclideanSpace.proj I

theorem cliffordEvalC_apply (ℓ : Module.Dual ℝ Cl) (w : CliffordC m) :
    cliffordEvalC ℓ w = ∑ I, (ℓ (euclideanCliffordBasis (m + 1) I) : ℂ) * w I := by
  simp [cliffordEvalC]

theorem cliffordEvalC_cliffordC (ℓ : Module.Dual ℝ Cl) (a : Cl) :
    cliffordEvalC ℓ (cliffordC (m + 1) a) = ℓ a := by
  rw [cliffordEvalC_apply]
  have h := congrArg ℓ ((euclideanCliffordBasis (m + 1)).sum_repr a)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  rw [← h]
  push_cast
  refine Finset.sum_congr rfl fun I _ => ?_
  simp [cliffordC_apply, euclideanCliffordCoordinateEquiv, mul_comm]

/-- The coordinate functional reads the coordinate: `e_A^*(w) = w_A`. -/
theorem cliffordEvalC_coord (I : Finset (Fin (m + 1))) (w : CliffordC m) :
    cliffordEvalC ((euclideanCliffordBasis (m + 1)).coord I) w = w I := by
  rw [cliffordEvalC_apply]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`ℂ_{m+1}` is determined by `ℓ`**: `w = w'` once `ℓ(w) = ℓ(w')` for every `ℓ`. -/
theorem cliffordC_ext {w w' : CliffordC m} (h : ∀ ℓ : Module.Dual ℝ Cl,
    cliffordEvalC ℓ w = cliffordEvalC ℓ w') : w = w' := by
  ext I
  have hI := h ((euclideanCliffordBasis (m + 1)).coord I)
  simp only [cliffordEvalC_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply] at hI
  simp only [apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hI
  exact hI

theorem cliffordEvalC_cliffordLift (ℓ : Module.Dual ℝ Cl) (L : Module.End ℝ Cl)
    (w : CliffordC m) : cliffordEvalC ℓ (cliffordLift m L w) = cliffordEvalC (ℓ ∘ₗ L) w := by
  simp only [cliffordEvalC_apply, cliffordLift_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrixAlgEquiv_apply,
    Finset.mul_sum, LinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  conv_rhs => rw [← (euclideanCliffordBasis (m + 1)).sum_repr (L (euclideanCliffordBasis (m + 1) J))]
  simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Complex.coe_algebraMap]
  ring

/-- **The complexified symbol** `X(ξ) = α + βh(ξ) + γē₀ + δē₀h(ξ)` in `ℂ_{m+1}`. -/
def chainCoeffC (X : ChainCoeff) (ξ : 𝔼) : CliffordC m :=
  X.one • cliffordC (m + 1) 1 + X.ezero • cliffordC (m + 1) (conjGenZero m) +
    (Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ) * X.hil) • cliffordC (m + 1) (ι (spatialVec ξ)) +
    (Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ) * X.ezeroHil) • cliffordC (m + 1) (conjGenZero m * ι (spatialVec ξ))

theorem cliffordEvalC_chainCoeffC (ℓ : Module.Dual ℝ Cl) (X : ChainCoeff) (ξ : 𝔼) :
    cliffordEvalC ℓ (chainCoeffC X ξ) = chainCoeffEval ℓ X ξ := by
  simp only [chainCoeffC, map_add, map_smul, cliffordEvalC_cliffordC, smul_eq_mul,
    chainCoeffEval]
  ring

namespace ChainCoeff

instance : Add ChainCoeff :=
  ⟨fun X Y => ⟨X.one + Y.one, X.hil + Y.hil, X.ezero + Y.ezero, X.ezeroHil + Y.ezeroHil⟩⟩

instance : SMul ℂ ChainCoeff := ⟨fun r X => ⟨r * X.one, r * X.hil, r * X.ezero, r * X.ezeroHil⟩⟩

theorem add_def (X Y : ChainCoeff) :
    X + Y = ⟨X.one + Y.one, X.hil + Y.hil, X.ezero + Y.ezero, X.ezeroHil + Y.ezeroHil⟩ := rfl

theorem smul_def (r : ℂ) (X : ChainCoeff) :
    r • X = ⟨r * X.one, r * X.hil, r * X.ezero, r * X.ezeroHil⟩ := rfl

/-- `c = ½a + ½ē₀b`: `C_k = ½A_k + ½ē₀B_k`. -/
theorem c_eq : c = (2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • e0b := by
  ext <;> simp [c, a, e0b, add_def, smul_def]

theorem e0_mul_b_mul (X : ChainCoeff) : e0 * (b * X) = e0b * X := by
  ext <;> simp only [mul_def, e0, b, e0b] <;> ring

/-- `cX = ½X + ½ē₀hX`. -/
theorem c_mul_eq (X : ChainCoeff) : c * X = (2⁻¹ : ℂ) • X + (2⁻¹ : ℂ) • (e0b * X) := by
  ext <;> simp only [mul_def, c, e0b, add_def, smul_def] <;> ring

/-! ### The coefficients as a `ℂ`-algebra -/

instance : Zero ChainCoeff := ⟨⟨0, 0, 0, 0⟩⟩

instance : One ChainCoeff := ⟨a⟩

instance : Neg ChainCoeff := ⟨fun X => ⟨-X.one, -X.hil, -X.ezero, -X.ezeroHil⟩⟩

theorem zero_def : (0 : ChainCoeff) = ⟨0, 0, 0, 0⟩ := rfl

theorem one_def : (1 : ChainCoeff) = a := rfl

theorem neg_def (X : ChainCoeff) : -X = ⟨-X.one, -X.hil, -X.ezero, -X.ezeroHil⟩ := rfl

@[simp] theorem zero_one : (0 : ChainCoeff).one = 0 := rfl
@[simp] theorem zero_hil : (0 : ChainCoeff).hil = 0 := rfl
@[simp] theorem zero_ezero : (0 : ChainCoeff).ezero = 0 := rfl
@[simp] theorem zero_ezeroHil : (0 : ChainCoeff).ezeroHil = 0 := rfl
@[simp] theorem neg_one' (X : ChainCoeff) : (-X).one = -X.one := rfl
@[simp] theorem neg_hil (X : ChainCoeff) : (-X).hil = -X.hil := rfl
@[simp] theorem neg_ezero (X : ChainCoeff) : (-X).ezero = -X.ezero := rfl
@[simp] theorem neg_ezeroHil (X : ChainCoeff) : (-X).ezeroHil = -X.ezeroHil := rfl

/-- **The coefficients form a ring**, with unit `a = 1`. -/
instance : Ring ChainCoeff where
  add_assoc X Y Z := by ext <;> simp only [add_def] <;> ring
  zero_add X := by ext <;> simp [add_def, zero_def]
  add_zero X := by ext <;> simp [add_def, zero_def]
  add_comm X Y := by ext <;> simp only [add_def] <;> ring
  mul_assoc X Y Z := by ext <;> simp only [mul_def] <;> ring
  one_mul X := by ext <;> simp [mul_def, one_def, a]
  mul_one X := by ext <;> simp [mul_def, one_def, a]
  zero_mul X := by ext <;> simp [mul_def, zero_def]
  mul_zero X := by ext <;> simp [mul_def, zero_def]
  left_distrib X Y Z := by ext <;> simp only [mul_def, add_def] <;> ring
  right_distrib X Y Z := by ext <;> simp only [mul_def, add_def] <;> ring
  neg_add_cancel X := by ext <;> simp [add_def, neg_def, zero_def]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- **The coefficients form a `ℂ`-algebra**: `α + βh + γē₀ + δē₀h` with `h² = 1`, `ē₀² = −1`,
`hē₀ = −ē₀h`. -/
instance : Algebra ℂ ChainCoeff :=
  letI : Module ℂ ChainCoeff :=
    { one_smul X := by ext <;> simp [smul_def]
      mul_smul r s X := by ext <;> simp only [smul_def] <;> ring
      smul_zero r := by ext <;> simp [smul_def, zero_def]
      smul_add r X Y := by ext <;> simp only [smul_def, add_def] <;> ring
      add_smul r s X := by ext <;> simp only [smul_def, add_def] <;> ring
      zero_smul X := by ext <;> simp [smul_def, zero_def] }
  Algebra.ofModule (fun r X Y => by ext <;> simp only [smul_def, mul_def] <;> ring)
    (fun r X Y => by ext <;> simp only [smul_def, mul_def] <;> ring)

end ChainCoeff

theorem chainCoeffEval_add (ℓ : Module.Dual ℝ Cl) (X Y : ChainCoeff) (ξ : 𝔼) :
    chainCoeffEval ℓ (X + Y) ξ = chainCoeffEval ℓ X ξ + chainCoeffEval ℓ Y ξ := by
  simp only [chainCoeffEval, ChainCoeff.add_def]; ring

theorem chainCoeffEval_smul (ℓ : Module.Dual ℝ Cl) (r : ℂ) (X : ChainCoeff) (ξ : 𝔼) :
    chainCoeffEval ℓ (r • X) ξ = r * chainCoeffEval ℓ X ξ := by
  simp only [chainCoeffEval, ChainCoeff.smul_def]; ring

theorem chainCoeffC_add (X Y : ChainCoeff) (ξ : 𝔼) :
    chainCoeffC (m := m) (X + Y) ξ = chainCoeffC X ξ + chainCoeffC Y ξ :=
  cliffordC_ext fun ℓ => by
    simp only [map_add, cliffordEvalC_chainCoeffC, chainCoeffEval_add]

theorem chainCoeffC_smul (r : ℂ) (X : ChainCoeff) (ξ : 𝔼) :
    chainCoeffC (m := m) (r • X) ξ = r • chainCoeffC X ξ :=
  cliffordC_ext fun ℓ => by
    simp only [map_smul, cliffordEvalC_chainCoeffC, chainCoeffEval_smul, smul_eq_mul]

/-- `ē₀X(ξ) = (ē₀X)(ξ)` in `ℂ_{m+1}`. -/
theorem cliffordLift_conjGenZeroOp_chainCoeffC (X : ChainCoeff) (ξ : 𝔼) :
    cliffordLift m (conjGenZeroOp m) (chainCoeffC X ξ) = chainCoeffC (ChainCoeff.e0 * X) ξ :=
  cliffordC_ext fun ℓ => by
    rw [cliffordEvalC_cliffordLift, cliffordEvalC_chainCoeffC, cliffordEvalC_chainCoeffC]
    exact chainCoeffEval_comp_mulLeft ℓ X ξ

/-- `ξ̲X(ξ) = −i|ξ|(hX)(ξ)` in `ℂ_{m+1}`, `ξ ≠ 0`. -/
theorem cliffordLift_mulLeft_spatialVec_chainCoeffC (X : ChainCoeff) {ξ : 𝔼} (hξ : ξ ≠ 0) :
    cliffordLift m (LinearMap.mulLeft ℝ (ι (spatialVec ξ))) (chainCoeffC X ξ) =
      (-Complex.I * (‖ξ‖ : ℂ)) • chainCoeffC (ChainCoeff.b * X) ξ :=
  cliffordC_ext fun ℓ => by
    rw [cliffordEvalC_cliffordLift, cliffordEvalC_chainCoeffC, map_smul, cliffordEvalC_chainCoeffC,
      smul_eq_mul]
    exact chainCoeffEval_comp_mulLeft_spatialVec ℓ X hξ

/-- `|w| ≤ ∑_A |w_A|` bounds the complexified symbol: `|X(ξ)| ≤ C`. -/
theorem exists_norm_chainCoeffC_le (X : ChainCoeff) :
    ∃ C, 0 ≤ C ∧ ∀ ξ : 𝔼, ‖chainCoeffC (m := m) X ξ‖ ≤ C := by
  choose C hC0 hC using fun I : Finset (Fin (m + 1)) =>
    exists_norm_chainCoeffEval_le (m := m) ((euclideanCliffordBasis (m + 1)).coord I) X
  refine ⟨∑ I, C I, Finset.sum_nonneg fun I _ => hC0 I, fun ξ => ?_⟩
  have hI : ∀ I, chainCoeffC (m := m) X ξ I =
      chainCoeffEval ((euclideanCliffordBasis (m + 1)).coord I) X ξ := fun I => by
    rw [← cliffordEvalC_chainCoeffC, cliffordEvalC_coord]
  have hs : ‖chainCoeffC (m := m) X ξ‖ ≤ ∑ I, ‖chainCoeffC (m := m) X ξ I‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun I _ => norm_nonneg _, ?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun I _ => norm_nonneg _
  exact hs.trans (Finset.sum_le_sum fun I _ => by rw [hI]; exact hC I ξ)

theorem chainCoeffC_eq_toLp (X : ChainCoeff) (ξ : 𝔼) :
    chainCoeffC (m := m) X ξ =
      WithLp.toLp 2 fun I => chainCoeffEval ((euclideanCliffordBasis (m + 1)).coord I) X ξ := by
  ext I
  change chainCoeffC X ξ I = chainCoeffEval ((euclideanCliffordBasis (m + 1)).coord I) X ξ
  rw [← cliffordEvalC_chainCoeffC, cliffordEvalC_coord]

theorem measurable_chainCoeffC (X : ChainCoeff) :
    Measurable fun ξ : 𝔼 => chainCoeffC (m := m) X ξ := by
  simp_rw [chainCoeffC_eq_toLp]
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.2 fun I => measurable_chainCoeffEval _ X)

/-! ## The kernels `C(·, x₀)` as functions -/

variable (m) in
/-- **The potential with coefficients `X`** in `ℝ₊^{m+1}`, `ℂ_{m+1}`-valued:
`C(x̲, x₀) = 𝓕⁻(σ_k e^{−2π|ξ|x₀} X(ξ))(x̲)`. `X = a`: `A_k`; `X = b`: `B_k`; `X = c`: `C_k`. -/
def chainKernel (k : ℤ) (X : ChainCoeff) (q : 𝔼 × ℝ) : CliffordC m :=
  halfSpaceExt (fun ξ => chainSymbol k ξ • chainCoeffC X ξ) q

theorem chainKernel_eq (k : ℤ) (X : ChainCoeff) :
    chainKernel m k X = halfSpaceExt fun ξ : 𝔼 => chainSymbol k ξ • chainCoeffC X ξ := rfl

theorem halfSpaceSymbol_chainKernel {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff) :
    HalfSpaceSymbol fun ξ : 𝔼 => chainSymbol k ξ • chainCoeffC X ξ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_chainCoeffC_le (m := m) X
  have hk' : (k : ℝ) + 1 < m := by exact_mod_cast hk
  have hmC := (measurable_chainCoeffC (m := m) X).aestronglyMeasurable (μ := volume)
  refine halfSpaceSymbol_of_norm_le ((measurable_chainSymbol k).aestronglyMeasurable.smul hmC)
    (s := ((-k - 1 : ℤ) : ℝ)) (C := (2 * π) ^ ((-k - 1 : ℤ) : ℝ) * C) (by push_cast; linarith)
    fun ξ => ?_
  rw [norm_smul, norm_chainSymbol]
  calc (2 * π) ^ ((-k - 1 : ℤ) : ℝ) * ‖ξ‖ ^ ((-k - 1 : ℤ) : ℝ) * ‖chainCoeffC X ξ‖
      ≤ (2 * π) ^ ((-k - 1 : ℤ) : ℝ) * ‖ξ‖ ^ ((-k - 1 : ℤ) : ℝ) * C := by gcongr; exact hC ξ
    _ = _ := by ring

theorem isPowerSymbol_chainSymbol_mul_eval {k : ℤ} (hk : k + 1 < m) (ℓ : Module.Dual ℝ Cl)
    (X : ChainCoeff) : IsPowerSymbol fun ξ : 𝔼 => chainSymbol k ξ * chainCoeffEval ℓ X ξ := by
  obtain ⟨C, -, hC⟩ := exists_norm_chainCoeffEval_le (m := m) ℓ X
  exact isPowerSymbol_chainSymbol_mul hk (measurable_chainCoeffEval ℓ X).aestronglyMeasurable hC

theorem chainDist_eq_symbolDist {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t) (X : ChainCoeff)
    (ℓ : Module.Dual ℝ Cl) :
    chainDist m k t X ℓ =
      symbolDist fun ξ => expC t ξ * (chainSymbol k ξ * chainCoeffEval ℓ X ξ) := by
  refine eq_symbolDist ((isPowerSymbol_chainSymbol_mul_eval hk ℓ X).expC_mul t ht) ?_
  exact (isFunctionDist_fourier_chainDist hk ht X ℓ).congr_ae
    (ae_of_all _ fun ξ => by simp only [mul_assoc])

theorem cliffordEvalC_chainKernel {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff) (ℓ : Module.Dual ℝ Cl)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cliffordEvalC ℓ (chainKernel m k X q) =
      halfSpaceExt (fun ξ => chainSymbol k ξ * chainCoeffEval ℓ X ξ) q := by
  rw [chainKernel, ← halfSpaceExt_clm _ (halfSpaceSymbol_chainKernel hk X) hq]
  simp only [map_smul, cliffordEvalC_chainCoeffC, smul_eq_mul]

/-- **For `x₀ > 0` the distribution `D(k, x₀, X)` is the function `C(·, x₀)`**, read through `ℓ`. -/
theorem isFunctionDist_chainDist {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 < t) (X : ChainCoeff)
    (ℓ : Module.Dual ℝ Cl) :
    IsFunctionDist (chainDist m k t X ℓ) fun x => cliffordEvalC ℓ (chainKernel m k X (x, t)) := by
  rw [chainDist_eq_symbolDist hk ht.le]
  simp_rw [cliffordEvalC_chainKernel hk X ℓ (q := (_, t)) ht]
  exact isFunctionDist_symbolDist_halfSpaceExt (isPowerSymbol_chainSymbol_mul_eval hk ℓ X) ht

/-- **The distributional boundary value** of the potential: `C(·, x₀) → D(k, 0, X)` in `𝓢'` as
`x₀ → 0⁺`, read through `ℓ`. -/
theorem tendsto_integral_chainKernel {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    (ℓ : Module.Dual ℝ Cl) (φ : 𝓢(𝔼, ℂ)) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel m k X (x, t)) * φ x) (𝓝[>] 0)
      (𝓝 (chainDist m k 0 X ℓ φ)) := by
  have h0 : chainDist m k 0 X ℓ =
      symbolDist fun ξ => chainSymbol k ξ * chainCoeffEval ℓ X ξ := by
    rw [chainDist_eq_symbolDist hk le_rfl]
    congr 1; funext ξ; simp [expC]
  rw [h0]
  refine (tendsto_integral_halfSpaceExt_mul (isPowerSymbol_chainSymbol_mul_eval hk ℓ X) φ).congr'
    ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp_rw [cliffordEvalC_chainKernel hk X ℓ (q := (_, t)) ht]

/-! ## Linearity in the coefficients and `ē₀` -/

theorem chainKernel_add {k : ℤ} (hk : k + 1 < m) (X Y : ChainCoeff) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    chainKernel m k (X + Y) q = chainKernel m k X q + chainKernel m k Y q := by
  simp only [chainKernel, chainCoeffC_add, smul_add]
  exact halfSpaceExt_add (halfSpaceSymbol_chainKernel hk X) (halfSpaceSymbol_chainKernel hk Y) hq

theorem chainKernel_smul (k : ℤ) (r : ℂ) (X : ChainCoeff) (q : 𝔼 × ℝ) :
    chainKernel m k (r • X) q = r • chainKernel m k X q := by
  simp only [chainKernel, chainCoeffC_smul, smul_comm (chainSymbol k _) r]
  exact halfSpaceExt_smul r _ q

/-- **`ē₀C(k, X) = C(k, ē₀X)`.** -/
theorem cliffordLift_conjGenZeroOp_chainKernel {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cliffordLift m (conjGenZeroOp m) (chainKernel m k X q) =
      chainKernel m k (ChainCoeff.e0 * X) q := by
  rw [chainKernel, ← halfSpaceExt_clm _ (halfSpaceSymbol_chainKernel hk X) hq]
  simp only [map_smul, cliffordLift_conjGenZeroOp_chainCoeffC, chainKernel]

/-! ## The derivatives of the potentials -/

/-- **`∂_{x₀}C(k, X) = C(k − 1, X)`**: the symbol of `∂_{x₀}` is `−2π|ξ|`. -/
theorem fderiv_chainKernel_time (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (chainKernel m k X) q (0, 1) = chainKernel m (k - 1) X q := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  rw [chainKernel_eq, fderiv_halfSpaceExt (halfSpaceSymbol_chainKernel hk X) hq, chainKernel,
    halfSpaceExt]
  refine Real.fourierInv_congr_ae ?_ q.1
  filter_upwards [Measure.ae_ne volume 0] with ξ hξ
  rw [← neg_two_pi_norm_mul_chainSymbol k hξ]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_sub, mul_one,
    ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **The Dirac operator** `∂F = ∑ⱼ eⱼ∂ⱼF` of `ℝᵐ` on `ℂ_{m+1}`-valued functions of `(x̲, x₀)`. -/
def spatialDiracHS (F : 𝔼 × ℝ → CliffordC m) (q : 𝔼 × ℝ) : CliffordC m :=
  ∑ j : Fin m, cliffordLift m (Algebra.lmul ℝ _ (ι (standardBasisVector j.succ)))
    (fderiv ℝ F q (EuclideanSpace.single j 1, 0))

/-- **The generalized Cauchy–Riemann operator** `D = ½(∂_{x₀} + ē₀∂)`. -/
def cauchyRiemannHS (F : 𝔼 × ℝ → CliffordC m) (q : 𝔼 × ℝ) : CliffordC m :=
  (2⁻¹ : ℂ) • (fderiv ℝ F q (0, 1) + cliffordLift m (conjGenZeroOp m) (spatialDiracHS F q))

/-- **Its conjugate** `D̄ = ½(∂_{x₀} − ē₀∂)`. -/
def cauchyRiemannConjHS (F : 𝔼 × ℝ → CliffordC m) (q : 𝔼 × ℝ) : CliffordC m :=
  (2⁻¹ : ℂ) • (fderiv ℝ F q (0, 1) - cliffordLift m (conjGenZeroOp m) (spatialDiracHS F q))

/-- **`−∂C(k, X) = C(k − 1, hX)`**: the symbol of `−∂` is `−2πiξ̲ = −2π|ξ|h`. -/
theorem spatialDiracHS_chainKernel (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    spatialDiracHS (chainKernel m k X) q = -chainKernel m (k - 1) (ChainCoeff.b * X) q := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hG := halfSpaceSymbol_chainKernel hk X
  have hrhs : -chainKernel m (k - 1) (ChainCoeff.b * X) q = halfSpaceExt (fun ξ =>
      (-1 : ℂ) • (chainSymbol (k - 1) ξ • chainCoeffC (ChainCoeff.b * X) ξ)) q := by
    rw [halfSpaceExt_smul, neg_one_smul]; rfl
  rw [hrhs]
  simp only [spatialDiracHS, chainKernel_eq, fderiv_halfSpaceExt hG hq]
  rw [Finset.sum_congr rfl fun j _ => continuousLinearMap_apply_fourierInv _
    (integrable_fderiv_halfSpaceExt_integrand hG hq _ _) q.1,
    ← fourierInv_sum_of_integrable _ (fun j _ => ((cliffordLift m _).integrable_comp
      (integrable_fderiv_halfSpaceExt_integrand hG hq _ _))) q.1, halfSpaceExt]
  refine Real.fourierInv_congr_ae ?_ q.1
  filter_upwards [Measure.ae_ne volume 0] with ξ hξ
  have hL : ∑ j : Fin m, (ξ j : ℂ) • cliffordLift m (Algebra.lmul ℝ _
      (ι (standardBasisVector j.succ))) (chainCoeffC X ξ) =
      cliffordLift m (Algebra.lmul ℝ _ (ι (spatialVec ξ))) (chainCoeffC X ξ) := by
    simp only [spatialVec, map_sum, map_smul, cliffordLift_smul, sum_apply,
      smul_apply, Complex.coe_smul]
  have hv := cliffordLift_mulLeft_spatialVec_chainCoeffC X hξ
  simp only [map_smul, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    Complex.ofReal_zero, mul_zero, sub_zero, smul_smul]
  set e : ℂ := ((rexp (-(2 * π * ‖ξ‖ * q.2)) : ℝ) : ℂ)
  have hsum : ∑ x : Fin m, (2 * (π : ℂ) * Complex.I * (ξ x : ℂ) * e * chainSymbol k ξ) •
      cliffordLift m (Algebra.lmul ℝ Cl (ι (standardBasisVector x.succ))) (chainCoeffC X ξ) =
      (2 * (π : ℂ) * Complex.I * e * chainSymbol k ξ) • ∑ x : Fin m, (ξ x : ℂ) •
        cliffordLift m (Algebra.lmul ℝ Cl (ι (standardBasisVector x.succ))) (chainCoeffC X ξ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_smul]
    ring_nf
  rw [hsum, hL, show Algebra.lmul ℝ Cl (ι (spatialVec ξ)) = LinearMap.mulLeft ℝ (ι (spatialVec ξ))
    from rfl, hv, smul_smul, ← neg_two_pi_norm_mul_chainSymbol k hξ, ← Complex.coe_smul, smul_smul]
  congr 1
  rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination (-(2 * (π : ℂ) * e * chainSymbol k ξ * (‖ξ‖ : ℂ))) * Complex.I_sq

/-- **`D̄C(k, X) = C(k − 1, cX)`**: the symbol of `D̄ = ½(∂_{x₀} − ē₀∂)` is
`−2π|ξ| · ½(1 + ē₀h)`. -/
theorem cauchyRiemannConjHS_chainKernel (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel m k X) q = chainKernel m (k - 1) (ChainCoeff.c * X) q := by
  rw [cauchyRiemannConjHS, fderiv_chainKernel_time hm hk X hq,
    spatialDiracHS_chainKernel hm hk X hq, map_neg, sub_neg_eq_add,
    cliffordLift_conjGenZeroOp_chainKernel (by omega) _ hq, ChainCoeff.e0_mul_b_mul,
    ChainCoeff.c_mul_eq, chainKernel_add (by omega) _ _ hq, chainKernel_smul, chainKernel_smul,
    smul_add]

/-- **`DC(k, X) = ½(C(k − 1, X) − C(k − 1, ē₀hX))`**: the symbol of `D = ½(∂_{x₀} + ē₀∂)` is
`−2π|ξ| · ½(1 − ē₀h)`. -/
theorem cauchyRiemannHS_chainKernel (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyRiemannHS (chainKernel m k X) q = (2⁻¹ : ℂ) • (chainKernel m (k - 1) X q -
      chainKernel m (k - 1) (ChainCoeff.e0b * X) q) := by
  rw [cauchyRiemannHS, fderiv_chainKernel_time hm hk X hq,
    spatialDiracHS_chainKernel hm hk X hq, map_neg,
    cliffordLift_conjGenZeroOp_chainKernel (by omega) _ hq, ChainCoeff.e0_mul_b_mul,
    ← sub_eq_add_neg]

/-- **The monogenic potentials are null solutions of `D`**: `DC_k = 0`. -/
theorem cauchyRiemannHS_chainKernel_c (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {q : 𝔼 × ℝ}
    (hq : 0 < q.2) : cauchyRiemannHS (chainKernel m k ChainCoeff.c) q = 0 := by
  rw [cauchyRiemannHS_chainKernel hm hk _ hq, ChainCoeff.e0b_mul_c, sub_self, smul_zero]

theorem cliffordLift_lmul_e0_conjGenZeroOp (w : CliffordC m) :
    cliffordLift m (Algebra.lmul ℝ Cl (ι (standardBasisVector 0)))
      (cliffordLift m (conjGenZeroOp m) w) = w := by
  change cliffordLift m (Algebra.lmul ℝ Cl _)
    (cliffordLift m (Algebra.lmul ℝ Cl (conjGenZero m)) w) = w
  rw [cliffordLift_lmul_mul_apply, conjGenZero, cliffordConj_ι, mul_neg, ι_zero_mul_self, neg_neg,
    cliffordLift_lmul_one_apply]

/-- `∂ₓF = 2e₀DF`: the Dirac operator of `ℝ^{m+1}` (`diracHS`) and `D = ½ē₀∂ₓ`. -/
theorem diracHS_eq_cauchyRiemannHS (F : 𝔼 × ℝ → CliffordC m) (q : 𝔼 × ℝ) :
    diracHS F q =
      (2 : ℂ) • cliffordLift m (Algebra.lmul ℝ Cl (ι (standardBasisVector 0)))
        (cauchyRiemannHS F q) := by
  rw [cauchyRiemannHS, map_smul, smul_smul, show (2 : ℂ) * 2⁻¹ = 1 by norm_num, one_smul,
    map_add, cliffordLift_lmul_e0_conjGenZeroOp]
  rfl

/-- **`C_k` is monogenic** in `ℝ₊^{m+1}`, `k + 1 < m`. -/
theorem isMonogenicHS_chainKernel_c (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) :
    IsMonogenicHS (chainKernel m k ChainCoeff.c) {q | 0 < q.2} :=
  ⟨contDiffOn_halfSpaceExt (halfSpaceSymbol_chainKernel hk _), fun q hq => by
    rw [diracHS_eq_cauchyRiemannHS, cauchyRiemannHS_chainKernel_c hm hk hq, map_zero, smul_zero]⟩

/-- **The potentials are harmonic** in `ℝ₊^{m+1}`: `ΔC(k, X) = 0`, `C(k, X)` of class `C²`. -/
theorem harmonic_chainKernel {k : ℤ} (hk : k + 1 < m) (X : ChainCoeff) :
    ContDiffOn ℝ 2 (chainKernel m k X) {q | 0 < q.2} ∧
      ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian (chainKernel m k X) q = 0 :=
  harmonic_halfSpaceExt (halfSpaceSymbol_chainKernel hk X)

end CliffordAnalysis
