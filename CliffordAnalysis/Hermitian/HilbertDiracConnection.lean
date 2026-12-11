/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HalfSpaceCauchyJ
public import CliffordAnalysis.Hermitian.HalfSpaceHilbertKernel
public import ClassicalAnalysis.Operator.MatrixHilbertDirac

/-!
# The Hermitean Hilbert–Dirac connection

[BDKDeS09]. On `L² = L²(ℝ^{2n}; ℂ_{2n+1})` (`Hardy/MultivectorHilbertL2.lean`, `e₀` the generator
`0`), the paper's Hilbert transform `𝓗_X`, convolution with `(2/a_{2n+1}) Pv X̄/|X|^{2n+1}`, is the
library's `H = ∑ⱼ ēⱼRⱼ` (`hilbertL2`), and `𝓗_X|` is `H|` (`hilbertJL2`); the Plemelj–Sokhotski
formulae read `𝒞^± = ±½ + ½ē₀H`.

* `anticommInvolutions_hilbert` — **`𝓗_X`, `𝓗_X|` are anticommuting self-adjoint involutions**, so
  the algebra of `ClassicalAnalysis/Operator/AnticommutingInvolutions.lean` and
  `ClassicalAnalysis/Operator/MatrixHilbertDirac.lean` applies to `𝓗_Z = ½(𝓗_X + i𝓗_X|)`,
  `𝓗_{Z†} = −½(𝓗_X − i𝓗_X|)` and the matrix `𝓗 = [[𝓗_Z, 𝓗_{Z†}], [𝓗_{Z†}, 𝓗_Z]]`;
* `fourier_hilbertJL2_diracJ`, `hilbertJL2_diracJ_eq` — **`𝓗_X|∂_X| = 𝓗_X∂_X = (−Δ)^{1/2}`** on
  Schwartz functions, the multiplier `2π|ξ|`;
* `hZ_dZ_add_eq`, `hZ_dZd_add_eq` — **(3.1)**: `𝓗_Z∂_Z f + 𝓗_{Z†}∂_{Z†} f = −½𝓗_X∂_X f` (the
  printed sign is `+`) and `𝓗_Z∂_{Z†} f + 𝓗_{Z†}∂_Z f = 0` for Schwartz `f`;
* `hilbertDiracSymbols` — at `ξ ≠ 0` the symbols `h = (i/|ξ|)ξ̲`, `k = (i/|ξ|)ξ̲|` of `𝓗_X`, `𝓗_X|`
  and `t = 2π|ξ|` of `(−Δ)^{1/2}` satisfy `HilbertDiracSymbols`, the Dirac symbols `2πiξ̲`, `2πiξ̲|`
  being `t h`, `t k` (`diracSymbol_eq`, `diracJSymbol_eq`);
* the Hermitean Cauchy integral `C[G₀]` of `[BDKDeS09, §4]` (`cauchyMat`, `cauchyMatDagger`, its
  entries `−𝒞[g] − i𝒞|[g]`, `𝒞[g] − i𝒞|[g]` at `(Y, x₀)`, `(Y, y₀)`): its four Plemelj–Sokhotski
  limits (`ae_tendsto_cauchyMat`) and its H-monogenicity off `x₀ = 0`, `y₀ = 0`
  (`isHMonogenicLiftAt_cauchyMat`), for the Hermitean Dirac operators `D_Z = 𝔣₀†∂_{z₀} + ∂_Z`,
  `D_{Z†} = 𝔣₀∂_{z̄₀} + ∂_{Z†}` of `ℝ^{2n+2}` on `ℂ_{2n+1}`-valued functions of `(Y, x₀, y₀)`, valued in
  `ℂ_{2n+2} = ℂ_{2n+1} ⊕ ẽ₀ℂ_{2n+1}` (`dZLift`, `dZdLift`, `IsHMonogenicLiftAt`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology ClassicalAnalysis Complex
open scoped ComplexInnerProductSpace SchwartzMap FourierTransform

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))

local notation "L2" => Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))

local notation "Cl" => EuclideanCliffordAlgebra (n + n + 1)

local notation "ιC" => CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1))

/-! ## `𝓗_X` and `𝓗_X|` -/

/-- **`𝓗_X = H`, `𝓗_X| = H|` are anticommuting self-adjoint involutions**, `n ≥ 1`. -/
theorem anticommInvolutions_hilbert (hn : 0 < n) :
    AnticommInvolutions (hilbertL2 (n + n)) (hilbertJL2 n) where
  U_U f := hilbertL2_hilbertL2 (by omega) f
  V_V f := hilbertJL2_hilbertJL2 hn f
  U_V f := eq_neg_of_add_eq_zero_left (hilbertL2_hilbertJL2_add f)
  inner_U f g := inner_hilbertL2 f g
  inner_V f g := inner_hilbertJL2 f g

/-! ## The Hilbert–Dirac operators on Schwartz functions -/

/-- `∂_X` on `𝓢(ℝ^{2n}; ℂ_{2n+1})`. -/
abbrev diracS (f : 𝓢(𝔼, CliffordC (n + n))) : 𝓢(𝔼, CliffordC (n + n)) :=
  diracPartSchwartz (n + n) (lmulι (n + n)) f

/-- `∂_X| = ∑ₖ J(eₖ)∂ₖ` on `𝓢(ℝ^{2n}; ℂ_{2n+1})`. -/
abbrev diracJS (f : 𝓢(𝔼, CliffordC (n + n))) : 𝓢(𝔼, CliffordC (n + n)) :=
  diracPartSchwartz (n + n) (jLmul n) f

/-- **`𝓗_X|∂_X| = (−Δ)^{1/2}`** on Schwartz functions: `𝓕[H|∂_X|f] = 2π|ξ| 𝓕f`. -/
theorem fourier_hilbertJL2_diracJ (f : 𝓢(𝔼, CliffordC (n + n))) :
    ((𝓕 (hilbertJL2 n ((diracJS f).toLp 2)) : L2) : 𝔼 → CliffordC (n + n)) =ᵐ[volume]
      fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := by
  rw [hilbertJL2_eq']
  filter_upwards [fourier_opFourierMultiplierL2_diracPartSchwartz (isL2Symbol_rieszSum (jLmul n))
    (jLmul n) f] with ξ h
  rw [h, smul_cliffordLift_mul_apply]
  simp only [jLmul, LinearMap.comp_apply, jRotSpatial_spatialVec]
  rw [lmulι_mul_self, cliffordLift_smul, map_one]
  simp only [smul_apply, one_apply_eq_self, smul_smul]
  rw [show hilbertScalar ξ = hilbertScalar (jRotVec ξ) by simp [hilbertScalar, norm_jRotVec],
    ← mul_assoc, hilbertScalar_mul_sq, norm_jRotVec]

/-- **`𝓗_X|∂_X| f = 𝓗_X∂_X f`** in `L²` for Schwartz `f`. -/
theorem hilbertJL2_diracJ_eq (f : 𝓢(𝔼, CliffordC (n + n))) :
    hilbertJL2 n ((diracJS f).toLp 2) = hilbertL2 (n + n) ((diracS f).toLp 2) := by
  refine (Lp.fourierTransformₗᵢ 𝔼 (CliffordC (n + n))).injective ?_
  change (𝓕 (hilbertJL2 n ((diracJS f).toLp 2)) : L2) = 𝓕 (hilbertL2 (n + n) ((diracS f).toLp 2))
  exact Lp.ext ((fourier_hilbertJL2_diracJ f).trans (fourier_hilbertL2_dirac f).symm)

/-- `∂_Z f = −¼(∂_X f − i∂_X| f)` in `L²`. -/
def dZL2 (f : 𝓢(𝔼, CliffordC (n + n))) : L2 :=
  (-1 / 4 : ℂ) • ((diracS f).toLp 2 volume - I • (diracJS f).toLp 2 volume)

/-- `∂_{Z†} f = ¼(∂_X f + i∂_X| f)` in `L²`. -/
def dZdL2 (f : 𝓢(𝔼, CliffordC (n + n))) : L2 :=
  (1 / 4 : ℂ) • ((diracS f).toLp 2 volume + I • (diracJS f).toLp 2 volume)

/-- The operator algebra of (3.1): for `V b = U a`, `H_Z(−¼(a − ib)) + H_{Z†}(¼(a + ib)) = −½Ua`
and `H_Z(¼(a + ib)) + H_{Z†}(−¼(a − ib)) = 0`. -/
theorem hZ_dZ_algebra {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U V : E →L[ℂ] E) {a b : E} (e : V b = U a) :
    hZOp U V ((-1 / 4 : ℂ) • (a - I • b)) + hZdOp U V ((1 / 4 : ℂ) • (a + I • b)) =
        (-1 / 2 : ℂ) • U a ∧
      hZOp U V ((1 / 4 : ℂ) • (a + I • b)) + hZdOp U V ((-1 / 4 : ℂ) • (a - I • b)) = 0 := by
  simp only [hZOp_apply, hZdOp_apply, map_smul, map_sub, map_add, e]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf

/-- **(3.1) of [BDKDeS09], corrected**: `𝓗_Z∂_Z f + 𝓗_{Z†}∂_{Z†} f = −½𝓗_X∂_X f`. -/
theorem hZ_dZ_add_eq (f : 𝓢(𝔼, CliffordC (n + n))) :
    hZOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZL2 f) +
        hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZdL2 f) =
      (-1 / 2 : ℂ) • hilbertL2 (n + n) ((diracS f).toLp 2) := by
  exact (hZ_dZ_algebra _ _ (hilbertJL2_diracJ_eq f)).1

/-- **(3.1) of [BDKDeS09]**: `𝓗_Z∂_{Z†} f + 𝓗_{Z†}∂_Z f = 0`. -/
theorem hZ_dZd_add_eq (f : 𝓢(𝔼, CliffordC (n + n))) :
    hZOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZdL2 f) +
        hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZL2 f) = 0 := by
  exact (hZ_dZ_algebra _ _ (hilbertJL2_diracJ_eq f)).2

/-- A nonzero Schwartz function has `𝓗_X∂_X f ≠ 0`. -/
theorem hilbertL2_diracS_ne_zero (hn : 0 < n) {f : 𝓢(𝔼, CliffordC (n + n))} (hf : f ≠ 0) :
    hilbertL2 (n + n) ((diracS f).toLp 2) ≠ 0 := by
  intro h0
  apply hf
  have h1 := fourier_hilbertL2_dirac (m := n + n) f
  rw [h0] at h1
  have h2 : (𝓕 (0 : L2) : L2) = 0 := (Lp.fourierTransformₗᵢ 𝔼 (CliffordC (n + n))).map_zero
  rw [h2] at h1
  have hz : ∀ᵐ ξ : 𝔼, (𝓕 f : 𝓢(𝔼, CliffordC (n + n))) ξ = 0 := by
    filter_upwards [h1, Lp.coeFn_zero (CliffordC (n + n)) 2 (volume : Measure 𝔼),
      ae_ne_zero (m := n + n) (by omega)] with ξ hξ h0' hne
    have hc : ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) ≠ 0 := by
      have : 0 < ‖ξ‖ := norm_pos_iff.2 hne
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi * ‖ξ‖).ne'
    have hs : ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • (𝓕 f : 𝓢(𝔼, CliffordC (n + n))) ξ = 0 := by
      rw [← hξ, h0']; rfl
    exact (smul_eq_zero.1 hs).resolve_left hc
  have hall : ∀ ξ, (𝓕 f : 𝓢(𝔼, CliffordC (n + n))) ξ = 0 := fun ξ =>
    congrFun (((𝓕 f : 𝓢(𝔼, CliffordC (n + n))).continuous.ae_eq_iff_eq volume
      continuous_const).1 hz) ξ
  refine (FourierTransform.fourierCLE ℂ 𝓢(𝔼, CliffordC (n + n))).injective
    (SchwartzMap.ext fun ξ => ?_)
  simpa using hall ξ

/-- A nonzero Schwartz function `φ(x) w`. -/
private theorem exists_schwartz_ne_zero : ∃ f : 𝓢(𝔼, CliffordC (n + n)), f ≠ 0 := by
  let b : ContDiffBump (0 : EuclideanPoint (n + n)) := ⟨1, 2, one_pos, one_lt_two⟩
  let w : CliffordC (n + n) := EuclideanSpace.single ∅ 1
  refine ⟨testClifford b.contDiff b.hasCompactSupport w, fun h => ?_⟩
  have := congrArg (fun g : 𝓢(𝔼, CliffordC (n + n)) => g 0) h
  simp only [testClifford_apply, zero_apply] at this
  have h0 : euclideanSpaceEquiv (n + n) (0 : 𝔼) = 0 := map_zero _
  rw [h0, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at this
  simp [w] at this

/-- **(3.1) as printed fails**: `𝓗_Z∂_Z + 𝓗_{Z†}∂_{Z†} = ½𝓗_X∂_X` does not hold on every Schwartz
function, `n ≥ 1`. -/
theorem not_forall_hZ_dZ_add_eq_half (hn : 0 < n) :
    ¬ ∀ f : 𝓢(𝔼, CliffordC (n + n)),
      hZOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZL2 f) +
          hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZdL2 f) =
        (1 / 2 : ℂ) • hilbertL2 (n + n) ((diracS f).toLp 2) := by
  intro h
  obtain ⟨f, hf⟩ := exists_schwartz_ne_zero (n := n)
  have e := (hZ_dZ_add_eq f).symm.trans (h f)
  apply hilbertL2_diracS_ne_zero hn hf
  set x := hilbertL2 (n + n) ((diracS f).toLp 2)
  calc x = (1 / 2 : ℂ) • x - (-1 / 2 : ℂ) • x := by module
    _ = 0 := by rw [e, sub_self]

/-! ## The symbols -/

/-- The symbol `t = 2π|ξ|` of `(−Δ)^{1/2}`. -/
def sqrtLapSymbol (ξ : 𝔼) : CliffordC (n + n) →L[ℂ] CliffordC (n + n) :=
  ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 1

private theorem sqrtLapSymbol_mul (ξ : 𝔼) (T : CliffordC (n + n) →L[ℂ] CliffordC (n + n)) :
    sqrtLapSymbol ξ * T = ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • T := by
  ext w : 1
  rfl

/-- **The symbols of `𝓗_X`, `𝓗_X|` and `(−Δ)^{1/2}`** at `ξ ≠ 0`. -/
theorem hilbertDiracSymbols {ξ : 𝔼} (hξ : ξ ≠ 0) :
    HilbertDiracSymbols (hilbertSymbol (n + n) ξ) (hilbertSymbol (n + n) (jRotVec ξ))
      (sqrtLapSymbol ξ) where
  h_h := ContinuousLinearMap.ext fun w => hilbertSymbol_hilbertSymbol hξ w
  k_k := ContinuousLinearMap.ext fun w => hilbertSymbol_hilbertSymbol (jRotVec_ne_zero hξ) w
  h_k := ContinuousLinearMap.ext fun w => eq_neg_of_add_eq_zero_left (hilbertSymbol_anticomm ξ w)
  t_h := by ext w : 1; simp [sqrtLapSymbol]
  t_k := by ext w : 1; simp [sqrtLapSymbol]

/-- **The symbol `2πiξ̲` of `∂_X` is `t h`**. -/
theorem diracSymbol_eq {ξ : 𝔼} (hξ : ξ ≠ 0) :
    (2 * Real.pi * I) • cliffordLift (n + n) (lmulι (n + n) (spatialVec ξ)) =
      sqrtLapSymbol ξ * hilbertSymbol (n + n) ξ := by
  have h : (‖ξ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  rw [sqrtLapSymbol_mul, hilbertSymbol, smul_smul]
  congr 1
  simp only [hilbertScalar]
  push_cast
  field_simp

/-- **The symbol `2πiξ̲|` of `∂_X|` is `t k`**. -/
theorem diracJSymbol_eq {ξ : 𝔼} (hξ : ξ ≠ 0) :
    (2 * Real.pi * I) • cliffordLift (n + n) (jLmul n (spatialVec ξ)) =
      sqrtLapSymbol ξ * hilbertSymbol (n + n) (jRotVec ξ) := by
  have h : (‖ξ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  simp only [jLmul, LinearMap.comp_apply, jRotSpatial_spatialVec]
  rw [sqrtLapSymbol_mul, hilbertSymbol, smul_smul]
  congr 1
  simp only [hilbertScalar, norm_jRotVec]
  push_cast
  field_simp

private theorem sqrtLapSymbol_ne_zero {ξ : 𝔼} (hξ : ξ ≠ 0) : sqrtLapSymbol ξ ≠ 0 := by
  intro h
  have := congrArg (fun T : CliffordC (n + n) →L[ℂ] CliffordC (n + n) =>
    T (EuclideanSpace.single ∅ 1)) h
  simp only [sqrtLapSymbol, smul_apply, one_apply_eq_self, zero_apply, smul_eq_zero] at this
  rcases this with h1 | h1
  · have : 0 < 2 * Real.pi * ‖ξ‖ := by have := norm_pos_iff.2 hξ; positivity
    exact this.ne' (by exact_mod_cast h1)
  · simpa using congrArg (fun v : CliffordC (n + n) => v ∅) h1

/-- **The matrix `𝓗𝐃_{2n} = 𝐃_{2n}𝓗` as printed fails** on the symbols: `½ diag(𝓗_X∂_X, 𝓗_X∂_X)`
would be `½ diag(t, t)`, while it is `−½ diag(t, t)` (`HilbertDiracSymbols.circ_hZ_mul_circ_dZ`). -/
theorem circ_hZ_mul_circ_dZ_ne_printed {ξ : 𝔼} (hξ : ξ ≠ 0) :
    circ (hZ (hilbertSymbol (n + n) ξ) (hilbertSymbol (n + n) (jRotVec ξ)))
        (hZd (hilbertSymbol (n + n) ξ) (hilbertSymbol (n + n) (jRotVec ξ))) *
      circ (dZ (sqrtLapSymbol ξ * hilbertSymbol (n + n) ξ)
          (sqrtLapSymbol ξ * hilbertSymbol (n + n) (jRotVec ξ)))
        (dZd (sqrtLapSymbol ξ * hilbertSymbol (n + n) ξ)
          (sqrtLapSymbol ξ * hilbertSymbol (n + n) (jRotVec ξ))) ≠
      circ ((1 / 2 : ℂ) • (hilbertSymbol (n + n) ξ *
        (sqrtLapSymbol ξ * hilbertSymbol (n + n) ξ))) 0 := by
  have s := hilbertDiracSymbols hξ
  rw [s.circ_hZ_mul_circ_dZ, s.h_mul_d]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [circ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h00
  apply sqrtLapSymbol_ne_zero hξ
  have : (1 : ℂ) • sqrtLapSymbol ξ = 0 := by
    rw [show (1 : ℂ) • sqrtLapSymbol ξ = (1 / 2 : ℂ) • sqrtLapSymbol ξ - (-1 / 2 : ℂ) • sqrtLapSymbol ξ
      by module, h00, sub_self]
  simpa using this

/-! ## The Hermitean Dirac operators of `ℝ^{2n+2}` -/

/-- `∂_{x₀}` at `(Y, x₀, y₀)`. -/
def pX0 (F : 𝔼 × ℝ × ℝ → CliffordC (n + n)) (q : 𝔼 × ℝ × ℝ) : CliffordC (n + n) :=
  fderiv ℝ F q (0, 1, 0)

/-- `∂_{y₀}` at `(Y, x₀, y₀)`. -/
def pY0 (F : 𝔼 × ℝ × ℝ → CliffordC (n + n)) (q : 𝔼 × ℝ × ℝ) : CliffordC (n + n) :=
  fderiv ℝ F q (0, 0, 1)

/-- `∂_X = ∑ₖ eₖ∂ₖ` in the variables `Y` of `(Y, x₀, y₀)`. -/
def dirXLift (F : 𝔼 × ℝ × ℝ → CliffordC (n + n)) (q : 𝔼 × ℝ × ℝ) : CliffordC (n + n) :=
  ∑ k : Fin (n + n), cliffordLift (n + n) (lmulι (n + n) (standardBasisVector k.succ))
    (fderiv ℝ F q (EuclideanSpace.single k 1, 0, 0))

/-- `∂_X| = ∑ₖ J(eₖ)∂ₖ` in the variables `Y` of `(Y, x₀, y₀)`. -/
def dirXJLift (F : 𝔼 × ℝ × ℝ → CliffordC (n + n)) (q : 𝔼 × ℝ × ℝ) : CliffordC (n + n) :=
  ∑ k : Fin (n + n), cliffordLift (n + n) (jLmul n (standardBasisVector k.succ))
    (fderiv ℝ F q (EuclideanSpace.single k 1, 0, 0))

/-- Left multiplication by `e₀`. -/
abbrev e0L : CliffordC (n + n) →L[ℂ] CliffordC (n + n) :=
  cliffordLift (n + n) (lmulι (n + n) (standardBasisVector 0))

/-- **`D_Z = 𝔣₀†∂_{z₀} + ∂_Z`** on `ℂ_{2n+1}`-valued functions of `(Y, x₀, y₀)`, with
`𝔣₀† = −½(e₀ + iẽ₀)`, `∂_{z₀} = ½(∂_{x₀} − i∂_{y₀})`, `∂_Z = −¼(∂_X − i∂_X|)`: the value
`a + ẽ₀b ∈ ℂ_{2n+2}` as the pair `(a, b)`. -/
def dZLift (F : 𝔼 × ℝ × ℝ → CliffordC (n + n)) (q : 𝔼 × ℝ × ℝ) :
    CliffordC (n + n) × CliffordC (n + n) :=
  ((-1 / 4 : ℂ) • (e0L (pX0 F q - I • pY0 F q) + (dirXLift F q - I • dirXJLift F q)),
    (-I / 4) • (pX0 F q - I • pY0 F q))

/-- **`D_{Z†} = 𝔣₀∂_{z̄₀} + ∂_{Z†}`**, `𝔣₀ = ½(e₀ − iẽ₀)`, `∂_{z̄₀} = ½(∂_{x₀} + i∂_{y₀})`,
`∂_{Z†} = ¼(∂_X + i∂_X|)`. -/
def dZdLift (F : 𝔼 × ℝ × ℝ → CliffordC (n + n)) (q : 𝔼 × ℝ × ℝ) :
    CliffordC (n + n) × CliffordC (n + n) :=
  ((1 / 4 : ℂ) • (e0L (pX0 F q + I • pY0 F q) + (dirXLift F q + I • dirXJLift F q)),
    (-I / 4) • (pX0 F q + I • pY0 F q))

/-- **H-monogenicity** [BDKDeS09, Definition 4.1]: `𝐃_{2n+2} [[g₁, g₂], [g₂, g₁]] = 𝐎`, i.e.
`D_Z g₁ + D_{Z†} g₂ = 0 = D_{Z†} g₁ + D_Z g₂`. -/
def IsHMonogenicLiftAt (g₁ g₂ : 𝔼 × ℝ × ℝ → CliffordC (n + n)) (q : 𝔼 × ℝ × ℝ) : Prop :=
  dZLift g₁ q + dZdLift g₂ q = 0 ∧ dZdLift g₁ q + dZLift g₂ q = 0

/-- **[BDKDeS09, p. 10]**: for `g₂ = 0`, H-monogenicity is `D_Z g₁ = 0 = D_{Z†} g₁`. -/
theorem isHMonogenicLiftAt_zero_iff (g : 𝔼 × ℝ × ℝ → CliffordC (n + n)) (q : 𝔼 × ℝ × ℝ) :
    IsHMonogenicLiftAt g 0 q ↔ dZLift g q = 0 ∧ dZdLift g q = 0 := by
  have h0 : dZLift (0 : 𝔼 × ℝ × ℝ → CliffordC (n + n)) q = 0 ∧
      dZdLift (0 : 𝔼 × ℝ × ℝ → CliffordC (n + n)) q = 0 := by
    simp [dZLift, dZdLift, pX0, pY0, dirXLift, dirXJLift]
  rw [IsHMonogenicLiftAt, h0.1, h0.2, add_zero, add_zero]

section Reduction

variable {A B : EuclideanSpace ℝ (Fin (n + n)) × ℝ → CliffordC (n + n)}
  {q : EuclideanSpace ℝ (Fin (n + n)) × ℝ × ℝ}

/-- `(Y, x₀, y₀) ↦ (Y, x₀)`. -/
private abbrev projX0 : 𝔼 × ℝ × ℝ →L[ℝ] 𝔼 × ℝ :=
  (ContinuousLinearMap.fst ℝ 𝔼 (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ 𝔼 (ℝ × ℝ)))

/-- `(Y, x₀, y₀) ↦ (Y, y₀)`. -/
private abbrev projY0 : 𝔼 × ℝ × ℝ →L[ℝ] 𝔼 × ℝ :=
  (ContinuousLinearMap.fst ℝ 𝔼 (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ 𝔼 (ℝ × ℝ)))

private theorem hasFDerivAt_comp_projX0 (hA : DifferentiableAt ℝ A (q.1, q.2.1)) :
    HasFDerivAt (fun p : 𝔼 × ℝ × ℝ => A (p.1, p.2.1))
      ((fderiv ℝ A (q.1, q.2.1)).comp (projX0 (n := n))) q :=
  hA.hasFDerivAt.comp q (projX0 (n := n)).hasFDerivAt

private theorem hasFDerivAt_comp_projY0 (hB : DifferentiableAt ℝ B (q.1, q.2.2)) :
    HasFDerivAt (fun p : 𝔼 × ℝ × ℝ => B (p.1, p.2.2))
      ((fderiv ℝ B (q.1, q.2.2)).comp (projY0 (n := n))) q :=
  hB.hasFDerivAt.comp q (projY0 (n := n)).hasFDerivAt

/-- The derivative of `c₁ A(Y, x₀) + c₂ B(Y, y₀)`. -/
private theorem fderiv_combo (hA : DifferentiableAt ℝ A (q.1, q.2.1))
    (hB : DifferentiableAt ℝ B (q.1, q.2.2)) (c₁ c₂ : ℂ) (v : 𝔼 × ℝ × ℝ) :
    fderiv ℝ (fun p : 𝔼 × ℝ × ℝ => c₁ • A (p.1, p.2.1) + c₂ • B (p.1, p.2.2)) q v =
      c₁ • fderiv ℝ A (q.1, q.2.1) (v.1, v.2.1) + c₂ • fderiv ℝ B (q.1, q.2.2) (v.1, v.2.2) := by
  have h : HasFDerivAt (fun p : 𝔼 × ℝ × ℝ => c₁ • A (p.1, p.2.1) + c₂ • B (p.1, p.2.2))
      (c₁ • (fderiv ℝ A (q.1, q.2.1)).comp (projX0 (n := n)) +
        c₂ • (fderiv ℝ B (q.1, q.2.2)).comp (projY0 (n := n))) q :=
    ((hasFDerivAt_comp_projX0 hA).const_smul c₁).add ((hasFDerivAt_comp_projY0 hB).const_smul c₂)
  rw [h.fderiv]
  rfl

/-- `∂_{x₀}` of `c₁A + c₂B`. -/
private theorem pX0_combo (hA : DifferentiableAt ℝ A (q.1, q.2.1))
    (hB : DifferentiableAt ℝ B (q.1, q.2.2)) (c₁ c₂ : ℂ) :
    pX0 (fun p : 𝔼 × ℝ × ℝ => c₁ • A (p.1, p.2.1) + c₂ • B (p.1, p.2.2)) q =
      c₁ • fderiv ℝ A (q.1, q.2.1) (0, 1) := by
  rw [pX0, fderiv_combo hA hB]; simp [Prod.mk_zero_zero]

/-- `∂_{y₀}` of `c₁A + c₂B`. -/
private theorem pY0_combo (hA : DifferentiableAt ℝ A (q.1, q.2.1))
    (hB : DifferentiableAt ℝ B (q.1, q.2.2)) (c₁ c₂ : ℂ) :
    pY0 (fun p : 𝔼 × ℝ × ℝ => c₁ • A (p.1, p.2.1) + c₂ • B (p.1, p.2.2)) q =
      c₂ • fderiv ℝ B (q.1, q.2.2) (0, 1) := by
  rw [pY0, fderiv_combo hA hB]; simp [Prod.mk_zero_zero]

/-- The spatial part of `diracHS` and of `diracJHS`. -/
private def spatialHS (K : (Fin (n + n + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) (A : 𝔼 × ℝ → CliffordC (n + n))
    (p : 𝔼 × ℝ) : CliffordC (n + n) :=
  ∑ k : Fin (n + n), cliffordLift (n + n) (K (standardBasisVector k.succ))
    (fderiv ℝ A p (EuclideanSpace.single k 1, 0))

private theorem dirXLift_combo (hA : DifferentiableAt ℝ A (q.1, q.2.1))
    (hB : DifferentiableAt ℝ B (q.1, q.2.2)) (c₁ c₂ : ℂ) :
    dirXLift (fun p : 𝔼 × ℝ × ℝ => c₁ • A (p.1, p.2.1) + c₂ • B (p.1, p.2.2)) q =
      c₁ • spatialHS (lmulι (n + n)) A (q.1, q.2.1) +
        c₂ • spatialHS (lmulι (n + n)) B (q.1, q.2.2) := by
  simp only [dirXLift, spatialHS, fderiv_combo hA hB, map_add, map_smul, Finset.smul_sum,
    ← Finset.sum_add_distrib]

private theorem dirXJLift_combo (hA : DifferentiableAt ℝ A (q.1, q.2.1))
    (hB : DifferentiableAt ℝ B (q.1, q.2.2)) (c₁ c₂ : ℂ) :
    dirXJLift (fun p : 𝔼 × ℝ × ℝ => c₁ • A (p.1, p.2.1) + c₂ • B (p.1, p.2.2)) q =
      c₁ • spatialHS (jLmul n) A (q.1, q.2.1) + c₂ • spatialHS (jLmul n) B (q.1, q.2.2) := by
  simp only [dirXJLift, spatialHS, fderiv_combo hA hB, map_add, map_smul, Finset.smul_sum,
    ← Finset.sum_add_distrib]

private theorem diracHS_eq_spatialHS (A : 𝔼 × ℝ → CliffordC (n + n)) (p : 𝔼 × ℝ) :
    diracHS A p = e0L (fderiv ℝ A p (0, 1)) + spatialHS (lmulι (n + n)) A p := rfl

private theorem diracJHS_eq_spatialHS (A : 𝔼 × ℝ → CliffordC (n + n)) (p : 𝔼 × ℝ) :
    diracJHS n A p = e0L (fderiv ℝ A p (0, 1)) + spatialHS (jLmul n) A p := rfl

/-- **The direct calculation of [BDKDeS09, p. 10]**: for `A(Y, x₀)`, `B(Y, y₀)` (the paper's
`E(x₀, X)`, `E|(y₀, X|)`), with `𝔼 = −A − iB`, `𝔼̃ = A − iB`:
`D_Z 𝔼 + D_{Z†} 𝔼̃ = ½((e₀∂_{x₀} + ∂_X)A + (e₀∂_{y₀} + ∂_X|)B)`, the `ẽ₀`-parts cancelling. -/
theorem dZLift_add_dZdLift (hA : DifferentiableAt ℝ A (q.1, q.2.1))
    (hB : DifferentiableAt ℝ B (q.1, q.2.2)) :
    dZLift (fun p => (-1 : ℂ) • A (p.1, p.2.1) + (-I) • B (p.1, p.2.2)) q +
        dZdLift (fun p => (1 : ℂ) • A (p.1, p.2.1) + (-I) • B (p.1, p.2.2)) q =
      ((1 / 2 : ℂ) • (diracHS A (q.1, q.2.1) + diracJHS n B (q.1, q.2.2)), 0) := by
  simp only [dZLift, dZdLift, pX0_combo hA hB, pY0_combo hA hB, dirXLift_combo hA hB,
    dirXJLift_combo hA hB, diracHS_eq_spatialHS, diracJHS_eq_spatialHS, map_add, map_sub,
    map_smul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf

/-- `D_{Z†} 𝔼 + D_Z 𝔼̃ = ½(−(e₀∂_{x₀} + ∂_X)A + (e₀∂_{y₀} + ∂_X|)B)`. -/
theorem dZdLift_add_dZLift (hA : DifferentiableAt ℝ A (q.1, q.2.1))
    (hB : DifferentiableAt ℝ B (q.1, q.2.2)) :
    dZdLift (fun p => (-1 : ℂ) • A (p.1, p.2.1) + (-I) • B (p.1, p.2.2)) q +
        dZLift (fun p => (1 : ℂ) • A (p.1, p.2.1) + (-I) • B (p.1, p.2.2)) q =
      ((1 / 2 : ℂ) • (-diracHS A (q.1, q.2.1) + diracJHS n B (q.1, q.2.2)), 0) := by
  simp only [dZLift, dZdLift, pX0_combo hA hB, pY0_combo hA hB, dirXLift_combo hA hB,
    dirXJLift_combo hA hB, diracHS_eq_spatialHS, diracJHS_eq_spatialHS, map_add, map_sub,
    map_smul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf

/-- **H-monogenicity of `[[−A − iB, A − iB], [A − iB, −A − iB]]`** where `A` is `∂`-monogenic at
`(Y, x₀)` and `B` is `∂|`-monogenic at `(Y, y₀)`. -/
theorem isHMonogenicLiftAt_of_dirac (hA : DifferentiableAt ℝ A (q.1, q.2.1))
    (hB : DifferentiableAt ℝ B (q.1, q.2.2)) (hA0 : diracHS A (q.1, q.2.1) = 0)
    (hB0 : diracJHS n B (q.1, q.2.2) = 0) :
    IsHMonogenicLiftAt (fun p => (-1 : ℂ) • A (p.1, p.2.1) + (-I) • B (p.1, p.2.2))
      (fun p => (1 : ℂ) • A (p.1, p.2.1) + (-I) • B (p.1, p.2.2)) q := by
  refine ⟨?_, ?_⟩
  · rw [dZLift_add_dZdLift hA hB, hA0, hB0]; simp
  · rw [dZdLift_add_dZLift hA hB, hA0, hB0]; simp

end Reduction

/-! ## The Hermitean Cauchy integral `C[G₀]` -/

/-- **The entry `𝔼e₀ ∗ g = −𝒞[g](Y, x₀) − i𝒞|[g](Y, y₀)`** of the Hermitean Cauchy integral
`C[G₀](x₀, y₀, Y) = ∫ 𝓔(x₀, y₀, Y − X) e₀ G₀(X) dX`. -/
def cauchyMat (g : L2) (q : 𝔼 × ℝ × ℝ) : CliffordC (n + n) :=
  (-1 : ℂ) • cauchyTransformL2 (n + n) g (q.1, q.2.1) + (-I) • cauchyJTransformL2 n g (q.1, q.2.2)

/-- **The entry `𝔼̃e₀ ∗ g = 𝒞[g](Y, x₀) − i𝒞|[g](Y, y₀)`**. -/
def cauchyMatDagger (g : L2) (q : 𝔼 × ℝ × ℝ) : CliffordC (n + n) :=
  (1 : ℂ) • cauchyTransformL2 (n + n) g (q.1, q.2.1) + (-I) • cauchyJTransformL2 n g (q.1, q.2.2)

/-- **`C[G₀]` is H-monogenic** where `x₀ ≠ 0` and `y₀ ≠ 0`, `n ≥ 1`. -/
theorem isHMonogenicLiftAt_cauchyMat (hn : 0 < n) (g : L2) {q : 𝔼 × ℝ × ℝ} (hx : q.2.1 ≠ 0)
    (hy : q.2.2 ≠ 0) : IsHMonogenicLiftAt (cauchyMat g) (cauchyMatDagger g) q := by
  have hC := isMonogenic_cauchyTransformL2 (m := n + n) (by omega) g
  have hJ := isMonogenicJ_cauchyJTransformL2 hn g
  have ho : IsOpen {p : 𝔼 × ℝ | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hA : DifferentiableAt ℝ (cauchyTransformL2 (n + n) g) (q.1, q.2.1) :=
    (hC.1.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)
  have hB : DifferentiableAt ℝ (cauchyJTransformL2 n g) (q.1, q.2.2) :=
    (hJ.1.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  exact isHMonogenicLiftAt_of_dirac hA hB (hC.2 _ hx) (hJ.2 _ hy)

/-- The vertical approach `x₀ → 0⁺` lies in every cone. -/
private theorem tendsto_vertical_coneHS (y : 𝔼) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ => (y, t)) (𝓝[>] 0) (coneHS y α) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((Continuous.prodMk_right y).tendsto' 0 (y, 0) rfl).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨ht, by simpa using mul_pos hα ht⟩

/-- The vertical approach `x₀ → 0⁻` lies in every lower cone. -/
private theorem tendsto_vertical_coneLowerHS (y : 𝔼) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ => (y, t)) (𝓝[<] 0) (coneLowerHS y α) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((Continuous.prodMk_right y).tendsto' 0 (y, 0) rfl).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨ht, by simpa using mul_pos hα (neg_pos.2 ht)⟩

/-- Joint limits of `c₁A(Y, x₀) + c₂B(Y, y₀)` from the separate ones. -/
private theorem tendsto_combo {F G : 𝔼 × ℝ → CliffordC (n + n)} {y : 𝔼} {l₁ l₂ : Filter ℝ}
    {a b : CliffordC (n + n)} (hF : Tendsto (fun t => F (y, t)) l₁ (𝓝 a))
    (hG : Tendsto (fun t => G (y, t)) l₂ (𝓝 b)) (c₁ c₂ : ℂ) :
    Tendsto (fun p : ℝ × ℝ => c₁ • F (y, p.1) + c₂ • G (y, p.2)) (l₁ ×ˢ l₂)
      (𝓝 (c₁ • a + c₂ • b)) :=
  ((hF.comp tendsto_fst).const_smul c₁).add ((hG.comp tendsto_snd).const_smul c₂)

/-- An almost everywhere quadrant limit of `c₁𝒞[g](Y, x₀) + c₂𝒞|[g](Y, y₀)` from the vertical
limits of `𝒞[g]` and `𝒞|[g]`, with the limit written as an `L²` element `r = c₁a + c₂b`. -/
private theorem ae_tendsto_quadrant {g : L2} {l₁ l₂ : Filter ℝ} {a b r : L2}
    (hF : ∀ᵐ y, Tendsto (fun t => cauchyTransformL2 (n + n) g (y, t)) l₁
      (𝓝 ((a : 𝔼 → CliffordC (n + n)) y)))
    (hG : ∀ᵐ y, Tendsto (fun t => cauchyJTransformL2 n g (y, t)) l₂
      (𝓝 ((b : 𝔼 → CliffordC (n + n)) y)))
    (c₁ c₂ : ℂ) (hr : c₁ • a + c₂ • b = r) :
    ∀ᵐ y, Tendsto (fun p : ℝ × ℝ => c₁ • cauchyTransformL2 (n + n) g (y, p.1) +
        c₂ • cauchyJTransformL2 n g (y, p.2)) (l₁ ×ˢ l₂) (𝓝 ((r : 𝔼 → CliffordC (n + n)) y)) := by
  subst hr
  filter_upwards [hF, hG, Lp.coeFn_add (c₁ • a) (c₂ • b), Lp.coeFn_smul c₁ a,
    Lp.coeFn_smul c₂ b] with y h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply]
  exact tendsto_combo h1 h2 c₁ c₂

/-- `ē₀` on `L²`. -/
abbrev conjE0L2 : L2 →L[ℂ] L2 := cliffordL2 (n + n) (conjGenZeroOp (n + n))

/-- **The values of the four Plemelj–Sokhotski formulae of [BDKDeS09, p. 11]**, in `L²`:
`−𝒞^±[g] − i𝒞|^±[g]`, `𝒞^±[g] − i𝒞|^±[g]` (with `𝒞⁺ = ½(1 + ē₀H)`, `𝒞⁻ = 𝒞⁺ − 1`, likewise
`𝒞|^±`) are `∓((1 ± i)/2) g − ē₀𝓗_Z g` and `±((1 ∓ i)/2) g − ē₀𝓗_{Z†} g` in the quadrants. -/
theorem plemelj_values (g : L2) :
    let U := hilbertXL2 n; let V := hilbertXJL2 n
    let HZ := hZOp (hilbertL2 (n + n)) (hilbertJL2 n) g
    let HZd := hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) g
    ((-1 : ℂ) • pPlus U g + (-I) • pPlus V g = (-((1 + I) / 2)) • g - conjE0L2 HZ ∧
      (1 : ℂ) • pPlus U g + (-I) • pPlus V g = ((1 - I) / 2) • g - conjE0L2 HZd) ∧
    ((-1 : ℂ) • (pPlus U - 1) g + (-I) • (pPlus V - 1) g = ((1 + I) / 2) • g - conjE0L2 HZ ∧
      (1 : ℂ) • (pPlus U - 1) g + (-I) • (pPlus V - 1) g =
        (-((1 - I) / 2)) • g - conjE0L2 HZd) ∧
    ((-1 : ℂ) • pPlus U g + (-I) • (pPlus V - 1) g = (-((1 - I) / 2)) • g - conjE0L2 HZ ∧
      (1 : ℂ) • pPlus U g + (-I) • (pPlus V - 1) g = ((1 + I) / 2) • g - conjE0L2 HZd) ∧
    ((-1 : ℂ) • (pPlus U - 1) g + (-I) • pPlus V g = ((1 - I) / 2) • g - conjE0L2 HZ ∧
      (1 : ℂ) • (pPlus U - 1) g + (-I) • pPlus V g = (-((1 + I) / 2)) • g - conjE0L2 HZd) := by
  intro U V HZ HZd
  simp only [U, V, HZ, HZd, sub_apply, one_apply_eq_self,
    pPlus_apply, hZOp_apply, hZdOp_apply, hilbertXL2_apply, hilbertXJL2_apply, map_smul, map_add,
    map_sub]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> module

/-- **The four Plemelj–Sokhotski formulae of [BDKDeS09, p. 11]**: for `g ∈ L²`, almost every
`Y`, as `(x₀, y₀)` tends to `0` in each open quadrant, `C[G₀](x₀, y₀, Y)` tends to
`[[∓(1+i)/2, ±(1−i)/2], [±(1−i)/2, ∓(1+i)/2]] G₀(Y) − ē₀ (𝓗[G₀])(Y)` for `x₀, y₀ → ±0`, and to
`[[∓(1−i)/2, ±(1+i)/2], [±(1+i)/2, ∓(1−i)/2]] G₀(Y) − ē₀ (𝓗[G₀])(Y)` for `x₀ → ±0`, `y₀ → ∓0`;
on first rows: `cauchyMat` and `cauchyMatDagger`. Hence also (4.6)–(4.9). -/
theorem ae_tendsto_cauchyMat (g : L2) :
    let HZ := hZOp (hilbertL2 (n + n)) (hilbertJL2 n) g
    let HZd := hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) g
    ∀ᵐ y : 𝔼,
      (Tendsto (fun p : ℝ × ℝ => cauchyMat g (y, p)) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
          (𝓝 (((-((1 + I) / 2)) • g - conjE0L2 HZ : L2) y)) ∧
        Tendsto (fun p : ℝ × ℝ => cauchyMatDagger g (y, p)) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
          (𝓝 ((((1 - I) / 2) • g - conjE0L2 HZd : L2) y))) ∧
      (Tendsto (fun p : ℝ × ℝ => cauchyMat g (y, p)) (𝓝[<] 0 ×ˢ 𝓝[<] 0)
          (𝓝 ((((1 + I) / 2) • g - conjE0L2 HZ : L2) y)) ∧
        Tendsto (fun p : ℝ × ℝ => cauchyMatDagger g (y, p)) (𝓝[<] 0 ×ˢ 𝓝[<] 0)
          (𝓝 (((-((1 - I) / 2)) • g - conjE0L2 HZd : L2) y))) ∧
      (Tendsto (fun p : ℝ × ℝ => cauchyMat g (y, p)) (𝓝[>] 0 ×ˢ 𝓝[<] 0)
          (𝓝 (((-((1 - I) / 2)) • g - conjE0L2 HZ : L2) y)) ∧
        Tendsto (fun p : ℝ × ℝ => cauchyMatDagger g (y, p)) (𝓝[>] 0 ×ˢ 𝓝[<] 0)
          (𝓝 ((((1 + I) / 2) • g - conjE0L2 HZd : L2) y))) ∧
      (Tendsto (fun p : ℝ × ℝ => cauchyMat g (y, p)) (𝓝[<] 0 ×ˢ 𝓝[>] 0)
          (𝓝 ((((1 - I) / 2) • g - conjE0L2 HZ : L2) y)) ∧
        Tendsto (fun p : ℝ × ℝ => cauchyMatDagger g (y, p)) (𝓝[<] 0 ×ˢ 𝓝[>] 0)
          (𝓝 (((-((1 + I) / 2)) • g - conjE0L2 HZd : L2) y))) := by
  intro HZ HZd
  obtain ⟨hCu, hCl⟩ := ae_tendsto_cauchyTransformL2_hilbertX g
  obtain ⟨hJu, hJl⟩ := ae_tendsto_cauchyJTransformL2_hilbertXJ g
  have up : ∀ᵐ y, Tendsto (fun t => cauchyTransformL2 (n + n) g (y, t)) (𝓝[>] 0)
      (𝓝 (((pPlus (hilbertXL2 n) g : L2) : 𝔼 → CliffordC (n + n)) y)) := by
    filter_upwards [hCu] with y h using (h 1 one_pos).comp (tendsto_vertical_coneHS y one_pos)
  have lo : ∀ᵐ y, Tendsto (fun t => cauchyTransformL2 (n + n) g (y, t)) (𝓝[<] 0)
      (𝓝 ((((pPlus (hilbertXL2 n) - 1) g : L2) : 𝔼 → CliffordC (n + n)) y)) := by
    filter_upwards [hCl] with y h using
      (h 1 one_pos).comp (tendsto_vertical_coneLowerHS y one_pos)
  have upJ : ∀ᵐ y, Tendsto (fun t => cauchyJTransformL2 n g (y, t)) (𝓝[>] 0)
      (𝓝 (((pPlus (hilbertXJL2 n) g : L2) : 𝔼 → CliffordC (n + n)) y)) := by
    filter_upwards [hJu] with y h using (h 1 one_pos).comp (tendsto_vertical_coneHS y one_pos)
  have loJ : ∀ᵐ y, Tendsto (fun t => cauchyJTransformL2 n g (y, t)) (𝓝[<] 0)
      (𝓝 ((((pPlus (hilbertXJL2 n) - 1) g : L2) : 𝔼 → CliffordC (n + n)) y)) := by
    filter_upwards [hJl] with y h using
      (h 1 one_pos).comp (tendsto_vertical_coneLowerHS y one_pos)
  have v := plemelj_values (n := n) g
  filter_upwards [ae_tendsto_quadrant up upJ _ _ v.1.1, ae_tendsto_quadrant up upJ _ _ v.1.2,
    ae_tendsto_quadrant lo loJ _ _ v.2.1.1, ae_tendsto_quadrant lo loJ _ _ v.2.1.2,
    ae_tendsto_quadrant up loJ _ _ v.2.2.1.1, ae_tendsto_quadrant up loJ _ _ v.2.2.1.2,
    ae_tendsto_quadrant lo upJ _ _ v.2.2.2.1, ae_tendsto_quadrant lo upJ _ _ v.2.2.2.2]
    with y h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩

/-! ## The kernels `E(x₀, X)`, `E|(y₀, X|)` and the H-monogenicity of `𝓔` -/

/-- `u ↦ (z ↦ u z)`, left multiplication by a vector of `ℝ^{2n+1}`, real-linear. -/
def liftι : (Fin (n + n + 1) → ℝ) →ₗ[ℝ] (CliffordC (n + n) →L[ℂ] CliffordC (n + n)) where
  toFun u := cliffordLift (n + n) (lmulι (n + n) u)
  map_add' u v := by rw [map_add, map_add]
  map_smul' c u := by
    rw [map_smul, cliffordLift_smul, RingHom.id_apply]
    ext z : 1
    simp only [smul_apply, Complex.coe_smul]

/-- The vector `x₀e₀ + ∑ₖ Yₖ aₖ`: `aₖ = eₖ` for `E`, `aₖ = J(eₖ)` for `E|`. -/
def vecA (a : Fin (n + n) → Fin (n + n + 1) → ℝ) (p : EuclideanSpace ℝ (Fin (n + n)) × ℝ) :
    Fin (n + n + 1) → ℝ :=
  p.2 • standardBasisVector 0 + ∑ k, p.1 k • a k

/-- `p ↦ (x₀e₀ + ∑ₖ Yₖ aₖ) w`, real-linear. -/
def vecAMap (a : Fin (n + n) → Fin (n + n + 1) → ℝ) (w : CliffordC (n + n)) :
    (EuclideanSpace ℝ (Fin (n + n)) × ℝ) →L[ℝ] CliffordC (n + n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => liftι (vecA a p) w
      map_add' := fun p p' => by
        simp only [vecA, Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul,
          Finset.sum_add_distrib, map_add, add_apply]
        abel
      map_smul' := fun c p => by
        simp only [vecA, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, ← smul_add, map_smul, RingHom.id_apply, smul_apply] }

private theorem liftι_vecA (a : Fin (n + n) → Fin (n + n + 1) → ℝ) (p : 𝔼 × ℝ) (z : CliffordC (n + n)) :
    liftι (vecA a p) z = p.2 • e0L z + ∑ k, p.1 k • liftι (a k) z := by
  simp only [vecA, map_add, map_smul, map_sum, add_apply, smul_apply,
    sum_apply]
  rfl

/-- **The kernel** `c (x₀² + |Y|²)^{−(2n+1)/2} (x₀e₀ + ∑ₖ Yₖaₖ) w`. -/
def kernelA (a : Fin (n + n) → Fin (n + n + 1) → ℝ) (c : ℝ) (w : CliffordC (n + n))
    (p : EuclideanSpace ℝ (Fin (n + n)) × ℝ) : CliffordC (n + n) :=
  (c * (p.2 * p.2 + ‖p.1‖ ^ 2) ^ (-((n + n + 1 : ℕ) : ℝ) / 2)) • vecAMap a w p

/-- `e₀∂_{x₀} + ∑ₖ aₖ∂_{Yₖ}`. -/
def diracA (a : Fin (n + n) → Fin (n + n + 1) → ℝ)
    (F : EuclideanSpace ℝ (Fin (n + n)) × ℝ → CliffordC (n + n))
    (p : EuclideanSpace ℝ (Fin (n + n)) × ℝ) : CliffordC (n + n) :=
  e0L (fderiv ℝ F p (0, 1)) + ∑ k, liftι (a k) (fderiv ℝ F p (EuclideanSpace.single k 1, 0))

private theorem diracHS_eq_diracA (F : 𝔼 × ℝ → CliffordC (n + n)) (p : 𝔼 × ℝ) :
    diracHS F p = diracA (fun k => standardBasisVector k.succ) F p := rfl

private theorem diracJHS_eq_diracA (F : 𝔼 × ℝ → CliffordC (n + n)) (p : 𝔼 × ℝ) :
    diracJHS n F p = diracA (fun k => jRotSpatial n (standardBasisVector k.succ)) F p := rfl

private theorem liftι_mul_self (u : Fin (n + n + 1) → ℝ) (z : CliffordC (n + n)) :
    liftι u (liftι u z) = (-(∑ i, u i ^ 2) : ℝ) • z := by
  change cliffordLift (n + n) (lmulι (n + n) u) (cliffordLift (n + n) (lmulι (n + n) u) z) = _
  rw [cliffordLift_cliffordLift, lmulι_mul_self, cliffordLift_smul_one, Complex.coe_smul]

private theorem kernelRho_pos {p : 𝔼 × ℝ} (hp : p ≠ 0) : 0 < p.2 * p.2 + ‖p.1‖ ^ 2 := by
  rcases eq_or_ne p.1 0 with h1 | h1
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
    have := mul_self_pos.2 h2
    rw [h1, norm_zero]; positivity
  · have := norm_pos_iff.2 h1
    have := mul_self_nonneg p.2
    positivity

/-- The derivative of the kernel off the origin. -/
theorem hasFDerivAt_kernelA (a : Fin (n + n) → Fin (n + n + 1) → ℝ) (c : ℝ)
    (w : CliffordC (n + n)) {p : 𝔼 × ℝ} (hp : p ≠ 0) :
    HasFDerivAt (kernelA a c w)
      ((c * (p.2 * p.2 + ‖p.1‖ ^ 2) ^ (-((n + n + 1 : ℕ) : ℝ) / 2)) • vecAMap a w +
        (c • ((-((n + n + 1 : ℕ) : ℝ) / 2 * (p.2 * p.2 + ‖p.1‖ ^ 2) ^
          (-((n + n + 1 : ℕ) : ℝ) / 2 - 1)) • (p.2 • ContinuousLinearMap.snd ℝ 𝔼 ℝ +
            p.2 • ContinuousLinearMap.snd ℝ 𝔼 ℝ +
              2 • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ 𝔼 ℝ)))).smulRight
          (vecAMap a w p)) p := by
  have h1 : HasFDerivAt (fun p : 𝔼 × ℝ => p.2 * p.2)
      (p.2 • ContinuousLinearMap.snd ℝ 𝔼 ℝ + p.2 • ContinuousLinearMap.snd ℝ 𝔼 ℝ) p :=
    hasFDerivAt_snd.mul hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : 𝔼 × ℝ => ‖p.1‖ ^ 2)
      (2 • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ 𝔼 ℝ)) p :=
    HasFDerivAt.norm_sq (f := fun p : 𝔼 × ℝ => p.1) hasFDerivAt_fst
  exact (((h1.add h2).rpow_const (Or.inl (kernelRho_pos hp).ne')).const_mul c).smul
    (vecAMap a w).hasFDerivAt

/-- **The kernel is monogenic off the origin**: for a frame `aₖ` with
`|x₀e₀ + ∑ Yₖaₖ|² = x₀² + |Y|²`, `(e₀∂_{x₀} + ∑ aₖ∂_{Yₖ}) kernelA = 0` at `(Y, x₀) ≠ 0`. -/
theorem diracA_kernelA (a : Fin (n + n) → Fin (n + n + 1) → ℝ)
    (hQ : ∀ p : 𝔼 × ℝ, ∑ i, vecA a p i ^ 2 = p.2 * p.2 + ‖p.1‖ ^ 2) (c : ℝ)
    (w : CliffordC (n + n)) {p : 𝔼 × ℝ} (hp : p ≠ 0) : diracA a (kernelA a c w) p = 0 := by
  set N : ℝ := ((n + n + 1 : ℕ) : ℝ) with hN
  set ρ : ℝ := p.2 * p.2 + ‖p.1‖ ^ 2 with hρdef
  have hρ : 0 < ρ := kernelRho_pos hp
  have hG := hasFDerivAt_kernelA a c w hp
  have hfd : ∀ v, fderiv ℝ (kernelA a c w) p v =
      (c * ρ ^ (-N / 2)) • vecAMap a w v +
        (c * ((-N / 2) * ρ ^ (-N / 2 - 1) * (p.2 * v.2 + p.2 * v.2 + 2 * inner ℝ p.1 v.1))) •
          vecAMap a w p := by
    intro v
    rw [hG.fderiv]
    simp [smul_eq_mul, hρdef, hN]
    ring_nf
  set s := c * ρ ^ (-N / 2)
  set K := c * ((-N / 2) * ρ ^ (-N / 2 - 1))
  set V := vecAMap a w p
  have hv0 : vecAMap a w (0, 1) = e0L w := by
    change liftι (vecA a (0, 1)) w = _
    simp [vecA]
    rfl
  have hvk : ∀ k, vecAMap a w (EuclideanSpace.single k 1, 0) = liftι (a k) w := by
    intro k
    change liftι (vecA a (EuclideanSpace.single k 1, 0)) w = _
    simp [vecA, PiLp.single_apply]
  have hak : ∀ k, ∑ i, a k i ^ 2 = 1 := by
    intro k
    have := hQ (EuclideanSpace.single k 1, 0)
    simpa [vecA, PiLp.single_apply] using this
  have he0 : ∑ i, (standardBasisVector 0 : Fin (n + n + 1) → ℝ) i ^ 2 = 1 := by
    simp [standardBasisVector, Pi.single_apply]
  have hvp : liftι (vecA a p) V = (-ρ) • w := by
    change liftι (vecA a p) (liftι (vecA a p) w) = _
    rw [liftι_mul_self, hQ]
  have hsplit := liftι_vecA a p V
  rw [hvp] at hsplit
  have A1 : e0L (fderiv ℝ (kernelA a c w) p (0, 1)) = (-s) • w + (2 * K) • (p.2 • e0L V) := by
    rw [hfd, hv0]
    simp only [inner_zero_right, mul_zero, add_zero, mul_one]
    rw [map_add, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower]
    change s • liftι (standardBasisVector 0) (liftι (standardBasisVector 0) w) + _ = _
    rw [liftι_mul_self, he0, smul_smul, smul_smul]
    congr 1
    · rw [mul_neg_one]
    · congr 1; ring
  have A2 : ∀ k, liftι (a k) (fderiv ℝ (kernelA a c w) p (EuclideanSpace.single k 1, 0)) =
      (-s) • w + (2 * K) • (p.1 k • liftι (a k) V) := by
    intro k
    rw [hfd, hvk]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_zero, zero_add]
    rw [map_add, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      liftι_mul_self, hak, smul_smul, smul_smul]
    congr 1
    · rw [mul_neg_one]
    · congr 1; ring
  have hsum : ∑ k, ((-s) • w + (2 * K) • (p.1 k • liftι (a k) V)) =
      ((n + n : ℕ) : ℝ) • ((-s) • w) + (2 * K) • ∑ k, p.1 k • liftι (a k) V := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum, Nat.cast_smul_eq_nsmul]
  rw [diracA, A1, Finset.sum_congr rfl fun k _ => A2 k, hsum]
  have hr : ρ ^ (-N / 2 - 1) * ρ = ρ ^ (-N / 2) := by
    rw [Real.rpow_sub_one hρ.ne', div_mul_cancel₀ _ hρ.ne']
  have hNn : N = (n + n : ℕ) + 1 := by rw [hN]; push_cast; ring
  have : -s + ((n + n : ℕ) : ℝ) * -s + 2 * K * -ρ = 0 := by
    simp only [s, K]
    rw [show 2 * (c * (-N / 2 * ρ ^ (-N / 2 - 1))) * -ρ = c * N * (ρ ^ (-N / 2 - 1) * ρ) by ring,
      hr, hNn]
    ring
  calc (-s) • w + (2 * K) • (p.2 • e0L V) +
        (((n + n : ℕ) : ℝ) • ((-s) • w) + (2 * K) • ∑ k, p.1 k • liftι (a k) V)
      = ((-s) + ((n + n : ℕ) : ℝ) * (-s)) • w +
          (2 * K) • (p.2 • e0L V + ∑ k, p.1 k • liftι (a k) V) := by module
    _ = (-s + ((n + n : ℕ) : ℝ) * -s + 2 * K * -ρ) • w := by rw [← hsplit]; module
    _ = 0 := by rw [this, zero_smul]

private theorem sum_sq_e0_add_spatialVec (t : ℝ) (ξ : 𝔼) :
    ∑ i, (t • standardBasisVector 0 + spatialVec ξ : Fin (n + n + 1) → ℝ) i ^ 2 =
      t * t + ‖ξ‖ ^ 2 := by
  have h := sum_sq_spatialVec ξ
  rw [Fin.sum_univ_succ, spatialVec_zero] at h
  rw [Fin.sum_univ_succ]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, spatialVec_zero, spatialVec_succ,
    standardBasisVector, Pi.single_apply, Fin.succ_ne_zero, ite_true, ite_false, mul_one,
    mul_zero, zero_add, add_zero] at h ⊢
  linear_combination h

private theorem vecA_succ (p : 𝔼 × ℝ) :
    vecA (fun k => standardBasisVector k.succ) p = p.2 • standardBasisVector 0 + spatialVec p.1 :=
  rfl

private theorem vecA_jRot (p : 𝔼 × ℝ) :
    vecA (fun k => jRotSpatial n (standardBasisVector k.succ)) p =
      p.2 • standardBasisVector 0 + spatialVec (jRotVec p.1) := by
  rw [vecA, ← jRotSpatial_spatialVec, spatialVec, map_sum]
  simp only [map_smul]

/-- The paper's `E(x₀, X) = (1/a_{2n+1}) \overline{e₀x₀ + X}/|e₀x₀ + X|^{2n+1}`, acting on `w`. -/
abbrev fundE (w : CliffordC (n + n)) : 𝔼 × ℝ → CliffordC (n + n) :=
  kernelA (fun k => standardBasisVector k.succ) (-(sphereAreaHS (n + n))⁻¹) w

/-- The paper's `E|(y₀, X|) = (1/a_{2n+1}) \overline{e₀y₀ + X|}/|e₀y₀ + X||^{2n+1}`, acting on `w`. -/
abbrev fundEJ (w : CliffordC (n + n)) : 𝔼 × ℝ → CliffordC (n + n) :=
  kernelA (fun k => jRotSpatial n (standardBasisVector k.succ)) (-(sphereAreaHS (n + n))⁻¹) w

/-- **`E` is `∂`-monogenic off the origin** (`e₀∂_{x₀} + ∂_X`). -/
theorem diracHS_fundE (w : CliffordC (n + n)) {p : 𝔼 × ℝ} (hp : p ≠ 0) :
    diracHS (fundE w) p = 0 := by
  rw [diracHS_eq_diracA]
  exact diracA_kernelA _ (fun p => by rw [vecA_succ, sum_sq_e0_add_spatialVec]) _ w hp

/-- **`E|` is `∂|`-monogenic off the origin** (`e₀∂_{y₀} + ∂_X|`). -/
theorem diracJHS_fundEJ (w : CliffordC (n + n)) {p : 𝔼 × ℝ} (hp : p ≠ 0) :
    diracJHS n (fundEJ w) p = 0 := by
  rw [diracJHS_eq_diracA]
  exact diracA_kernelA _ (fun p => by rw [vecA_jRot, sum_sq_e0_add_spatialVec, norm_jRotVec]) _ w hp

/-- **The matrix Hermitean Cauchy kernel `𝓔 = [[𝔼, 𝔼̃], [𝔼̃, 𝔼]]` is H-monogenic** off
`{X = 0, x₀ = 0} ∪ {X = 0, y₀ = 0}` [BDKDeS09, p. 10], `𝔼 = −E − iE|`, `𝔼̃ = E − iE|`. -/
theorem isHMonogenicLiftAt_hermKernel (w : CliffordC (n + n)) {q : 𝔼 × ℝ × ℝ}
    (hx : (q.1, q.2.1) ≠ 0) (hy : (q.1, q.2.2) ≠ 0) :
    IsHMonogenicLiftAt (fun p => (-1 : ℂ) • fundE w (p.1, p.2.1) + (-I) • fundEJ w (p.1, p.2.2))
      (fun p => (1 : ℂ) • fundE w (p.1, p.2.1) + (-I) • fundEJ w (p.1, p.2.2)) q :=
  isHMonogenicLiftAt_of_dirac (hasFDerivAt_kernelA _ _ w hx).differentiableAt
    (hasFDerivAt_kernelA _ _ w hy).differentiableAt (diracHS_fundE w hx) (diracJHS_fundEJ w hy)

/-! ## Errata and nontriviality -/

/-- `L²(ℝ^{2n}; ℂ_{2n+1})` is nonzero, `n ≥ 1`. -/
private theorem nontrivial_L2 (hn : 0 < n) : Nontrivial L2 := by
  obtain ⟨f, hf⟩ := exists_schwartz_ne_zero (n := n)
  exact ⟨⟨_, 0, hilbertL2_diracS_ne_zero hn hf⟩⟩

/-- The algebra behind `not_forall_mem_euclideanHardyL2_iff`: with `T² = −1`, `HT = −TH`, `H² = 1`,
if `THg = g` forces `Hg = g`, every `g` vanishes. -/
theorem eq_zero_of_fixed_imp {E : Type*} [AddCommGroup E] [Module ℂ E] (T H : E →ₗ[ℂ] E)
    (hTT : ∀ g, T (T g) = -g) (hHT : ∀ g, H (T g) = -T (H g)) (hHH : ∀ g, H (H g) = g)
    (h : ∀ g, T (H g) = g → H g = g) (g : E) : g = 0 := by
  have hneg : ∀ x : E, x = -x → x = 0 := fun x hx => by
    have h2 : (2 : ℂ) • x = 0 := by rw [two_smul]; nth_rw 1 [hx]; exact neg_add_cancel x
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h0 : ∀ x, T (H x) = x → x = 0 := fun x hx => by
    have hH := h x hx
    rw [hH] at hx
    have := hTT x
    rw [hx, hx] at this
    exact hneg x this
  have h1 : ∀ f, T (H f) = -f := fun f => by
    refine eq_neg_of_add_eq_zero_right (h0 (f + T (H f)) ?_)
    rw [map_add, map_add, hHT, hHH, map_neg, hTT, neg_neg, add_comm]
  have e1 : H g = -T g := by
    have := h1 (T g)
    rwa [hHT, map_neg, hTT, neg_neg] at this
  have e2 := h1 g
  rw [e1, map_neg, hTT, neg_neg] at e2
  exact hneg g e2

/-- **The Hardy space as printed fails** [BDKDeS09, p. 5]: `f ∈ H²(ℝ^{2n})` iff `𝓗_X[f] = f` does
not hold (it is `ē₀𝓗_X[f] = f`, `mem_euclideanHardyL2`), `n ≥ 1`. -/
theorem not_forall_mem_euclideanHardyL2_iff (hn : 0 < n) :
    ¬ ∀ f : L2, f ∈ euclideanHardyL2 (n + n) ↔ hilbertL2 (n + n) f = f := by
  intro h
  obtain ⟨f, hf⟩ := exists_schwartz_ne_zero (n := n)
  exact hilbertL2_diracS_ne_zero hn hf (eq_zero_of_fixed_imp conjE0L2.toLinearMap
    (hilbertL2 (n + n)).toLinearMap conjGenZeroL2_conjGenZeroL2 hilbertL2_conjGenZeroL2
    (hilbertL2_hilbertL2 (by omega)) (fun g hg => (h g).1 (mem_euclideanHardyL2.2 hg)) _)

/-- **The adjoints as printed fail** [BDKDeS09, p. 8]: `𝓗_Z* = 𝓗_Z`, `𝓗_{Z†}* = 𝓗_{Z†}` do not hold
for `⟨f, g⟩ = ∫ f†g` (the scalar part, `L²`'s inner product); `𝓗_Z* = −𝓗_{Z†}`. -/
theorem not_forall_inner_hZ_eq (hn : 0 < n) :
    (¬ ∀ f g : L2, ⟪hZOp (hilbertL2 (n + n)) (hilbertJL2 n) f, g⟫ =
      ⟪f, hZOp (hilbertL2 (n + n)) (hilbertJL2 n) g⟫) ∧
    ¬ ∀ f g : L2, ⟪hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) f, g⟫ =
      ⟪f, hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) g⟫ := by
  have := nontrivial_L2 hn
  exact ⟨(anticommInvolutions_hilbert hn).not_forall_inner_hZOp_eq,
    (anticommInvolutions_hilbert hn).not_forall_inner_hZdOp_eq⟩

/-- **`𝓗* = 𝓗` as printed fails** [BDKDeS09, p. 12] for the circulant inner product. -/
theorem not_forall_circInner_matHilbert (hn : 0 < n) :
    ¬ ∀ F G : L2 × L2, circInner (matHilbert (hilbertL2 (n + n)) (hilbertJL2 n) F) G =
      circInner F (matHilbert (hilbertL2 (n + n)) (hilbertJL2 n) G) := by
  have := nontrivial_L2 hn
  exact (anticommInvolutions_hilbert hn).not_forall_circInner_matHilbert_eq

/-- **`4𝐃_{2n+2}𝐃†_{2n+2} = 4𝐃†_{2n+2}𝐃_{2n+2} = diag(Δ, Δ)`** [BDKDeS09, p. 10], in any Dirac–Weyl
system on `ℝ^{2(m)}` (for `ℝ^{2n+2}`, `m = n + 1`). -/
theorem circ_hDirac_mul_circ_hDiracDagger {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ}
    (S : DiracWeylSystem R (m + m)) :
    (4 : ℂ) • (circ S.hDirac S.hDiracDagger * circ S.hDiracDagger S.hDirac) = circ S.laplacian 0 ∧
      (4 : ℂ) • (circ S.hDiracDagger S.hDirac * circ S.hDirac S.hDiracDagger) =
        circ S.laplacian 0 := by
  rw [circ_mul_circ_swap_of_sq S.hDirac_mul_hDirac S.hDiracDagger_mul_hDiracDagger,
    circ_mul_circ_swap_of_sq S.hDiracDagger_mul_hDiracDagger S.hDirac_mul_hDirac, smul_circ,
    smul_circ, smul_zero, S.laplacian_eq, add_comm (S.hDiracDagger * S.hDirac)]
  exact ⟨rfl, rfl⟩

end CliffordAnalysis
