/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBesselOperational

/-!
# The H-representation of `Spin(m)` on `L²(ℝᵐ; ℝ_{0,m})`

[BDeSS09b, §2.2] (p. 11): "a representation of the Spin-group on `L²(ℝᵐ, dV(x))` is the
H-representation `H(s) f(x) = s f(s̄ x s) s̄`, `s ∈ Spin(m)`."

* `spinHRep` — `H(s)` on `ℝ_{0,m}`-valued functions; `spinHRep_mul`, `spinHRep_one` — it is a
  representation, `H(st) = H(s) H(t)`, `H(1) = 1`;
* `spinHRepL2` — `H(s)` on `L²(ℝᵐ; ℝ_{0,m})`, in the Euclidean coordinates of `ℝ_{0,m}`, as a linear
  isometry (`norm_spinHRepL2`: `‖H(s) f‖₂ = ‖f‖₂`): left multiplication by `s` and right
  multiplication by `s̄` are isometries of the coordinates (`cliffordMulLeftIsometry`,
  `cliffordMulRightIsometry`), and `x ↦ s̄ x s` preserves Lebesgue measure; `spinHRepL2_ae_eq` — it is
  represented by `x ↦ s f(s̄ x s) s̄`; `spinHRepL2_mul`, `spinHRepL2_one` — a representation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The H-representation** `H(s) f(x) = s f(s̄ x s) s̄` on `ℝ_{0,m}`-valued functions, with
`s̄ x s = spinSandwich s̄ x` (`euclideanVec_spinSandwich`). -/
def spinHRep (s : spinGroup (euclideanQuadraticForm m)) (f : E → EuclideanCliffordAlgebra m) :
    E → EuclideanCliffordAlgebra m :=
  fun x => (s : EuclideanCliffordAlgebra m) * f (spinSandwich (star s) x) * star (s : EuclideanCliffordAlgebra m)

/-- **`H(st) = H(s) H(t)`**. -/
theorem spinHRep_mul (s t : spinGroup (euclideanQuadraticForm m)) (f : E → EuclideanCliffordAlgebra m) :
    spinHRep (s * t) f = spinHRep s (spinHRep t f) := by
  funext x
  simp only [spinHRep, star_mul, spinSandwich_mul, Submonoid.coe_mul, star_mul,
    mul_assoc]

/-- **`H(1) = 1`**. -/
theorem spinHRep_one (f : E → EuclideanCliffordAlgebra m) :
    spinHRep (1 : spinGroup (euclideanQuadraticForm m)) f = f := by
  funext x
  simp [spinHRep, spinSandwich_one]

/-- The coordinate isometry `a ↦ s a s̄` of `ℝ_{0,m}`. -/
def spinConjIsometry (s : spinGroup (euclideanQuadraticForm m)) :
    EuclideanSpace ℝ (Finset (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin m)) :=
  (cliffordMulLeftIsometry (spinUnitary s)).trans (cliffordMulRightIsometry (spinUnitary (star s)))

/-- `spinConjIsometry s` in coordinates: the coordinates of `s a s̄`. -/
theorem spinConjIsometry_cliffordEuclideanCoord (s : spinGroup (euclideanQuadraticForm m))
    (a : EuclideanCliffordAlgebra m) :
    spinConjIsometry s (cliffordEuclideanCoord m a) =
      cliffordEuclideanCoord m ((s : EuclideanCliffordAlgebra m) * a * star (s : EuclideanCliffordAlgebra m)) := by
  rw [spinConjIsometry, LinearIsometryEquiv.trans_apply, cliffordMulLeftIsometry_cliffordEuclideanCoord,
    cliffordMulRightIsometry_cliffordEuclideanCoord]
  rfl

/-- **The H-representation on `L²(ℝᵐ; ℝ_{0,m})`**, in the Euclidean coordinates of `ℝ_{0,m}`:
`H(s) f(x) = s f(s̄ x s) s̄`, a linear isometry. -/
def spinHRepL2 (s : spinGroup (euclideanQuadraticForm m)) :
    Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (volume : Measure E) →ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (volume : Measure E) :=
  (lpCompLinearIsometry (μ := (volume : Measure E)) (spinConjIsometry s).toLinearIsometry).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (spinSandwich (star s)) (spinSandwich (star s)).measurePreserving)

/-- The class `H(s) f` is represented by `x ↦ s f(s̄ x s) s̄`, in coordinates. -/
theorem spinHRepL2_ae_eq (s : spinGroup (euclideanQuadraticForm m))
    (f : Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (volume : Measure E)) :
    spinHRepL2 s f =ᵐ[volume] fun x => spinConjIsometry s (f (spinSandwich (star s) x)) := by
  filter_upwards [lpCompLinearIsometry_ae_eq (μ := (volume : Measure E)) (spinConjIsometry s).toLinearIsometry
      (Lp.compMeasurePreserving (spinSandwich (star s)) (spinSandwich (star s)).measurePreserving f),
    Lp.coeFn_compMeasurePreserving f (spinSandwich (star s)).measurePreserving] with x h₁ h₂
  refine h₁.trans ?_
  rw [h₂]
  simp only [Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]

/-- **`H(s)` preserves the `L²` norm**: `‖H(s) f‖₂ = ‖f‖₂`. -/
theorem norm_spinHRepL2 (s : spinGroup (euclideanQuadraticForm m))
    (f : Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (volume : Measure E)) :
    ‖spinHRepL2 s f‖ = ‖f‖ :=
  (spinHRepL2 s).norm_map f

/-- **`H(st) = H(s) H(t)`** on `L²(ℝᵐ; ℝ_{0,m})`. -/
theorem spinHRepL2_mul (s t : spinGroup (euclideanQuadraticForm m))
    (f : Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (volume : Measure E)) :
    spinHRepL2 (s * t) f = spinHRepL2 s (spinHRepL2 t f) := by
  apply Lp.ext
  filter_upwards [spinHRepL2_ae_eq s (spinHRepL2 t f),
    (spinSandwich (star s)).measurePreserving.quasiMeasurePreserving.ae_eq_comp (spinHRepL2_ae_eq t f),
    spinHRepL2_ae_eq (s * t) f] with x h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃, star_mul, spinSandwich_mul]
  obtain ⟨a, ha⟩ := (cliffordEuclideanCoord m).surjective (f (spinSandwich (star t) (spinSandwich (star s) x)))
  rw [← ha, spinConjIsometry_cliffordEuclideanCoord, spinConjIsometry_cliffordEuclideanCoord,
    spinConjIsometry_cliffordEuclideanCoord]
  simp only [Submonoid.coe_mul, star_mul, mul_assoc]

/-- **`H(1) = 1`** on `L²(ℝᵐ; ℝ_{0,m})`. -/
theorem spinHRepL2_one (f : Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (volume : Measure E)) :
    spinHRepL2 (1 : spinGroup (euclideanQuadraticForm m)) f = f := by
  apply Lp.ext
  filter_upwards [spinHRepL2_ae_eq 1 f] with x h
  rw [h, star_one, spinSandwich_one]
  obtain ⟨a, ha⟩ := (cliffordEuclideanCoord m).surjective (f x)
  rw [← ha, spinConjIsometry_cliffordEuclideanCoord]
  simp

end CliffordAnalysis
