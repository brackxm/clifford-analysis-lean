/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.SmoothDomain.DefiningFunction
public import ClassicalAnalysis.Sphere.UnitSphere

/-!
# The normal collar of a smooth domain, and the unit ball

The open collar `Ñ = {∇ρ ≠ 0} ⊇ ∂Ω` of a smooth domain `Ω = {ρ < 0}` (`normalCollar`, open by
`isOpen_normalCollar`), on which the normal `∇ρ/|∇ρ|` extends, and the unit ball `{|x| < 1}` as a
smooth domain with `ρ(x) = |x|² − 1` (`unitBallDomain`, `∇ρ = 2x` by `gradient_unitBallDefining`),
whose collar is `ℝ^{n+1} ∖ {0}` (`normalCollar_unitBallDomain`).  Split out of
`CliffordAnalysis/Hardy/HypersurfaceNormalExtension.lean` on 2026-12-02 (decision D26), where the
Clifford-valued normal extension and the Szegő extension on these sets stay.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set InnerProductSpace
open scoped ContDiff

namespace ClassicalAnalysis

section NormalCollar

variable {m : ℕ} (D : SmoothDomain m)

/-- **The collar `Ñ` of `∂Ω`** on which the normal extends: the open set where `∇ρ ≠ 0`, in the
coordinates `EuclideanPoint m`. -/
def normalCollar : Set (EuclideanPoint m) :=
  (euclideanSpaceEquiv m).symm ⁻¹' {x | gradient D.ρ x ≠ 0}

variable {D}

/-- The collar is open. -/
theorem isOpen_normalCollar : IsOpen (normalCollar D) :=
  D.isOpen_gradient_ne_zero.preimage (euclideanSpaceEquiv m).symm.continuous

end NormalCollar

section UnitBall

/-- The defining function `ρ(x) = |x|² − 1` of the unit ball. -/
def unitBallDefining (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ := ‖x‖ ^ 2 - 1

/-- `∇(|x|² − 1) = 2x`. -/
theorem gradient_unitBallDefining {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    gradient (unitBallDefining m) x = (2 : ℝ) • x := by
  have h : HasFDerivAt (unitBallDefining m) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
  rw [hasFDerivAt_iff_hasGradientAt] at h
  rw [h.gradient]
  apply (toDual ℝ (EuclideanSpace ℝ (Fin m))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext y
  simp [toDual_apply_apply, two_mul]

/-- **The unit ball** `{|x| < 1}` as a smooth domain, with `ρ(x) = |x|² − 1`. -/
def unitBallDomain (m : ℕ) : SmoothDomain m where
  ρ := unitBallDefining m
  contDiff := (contDiff_norm_sq ℝ).sub contDiff_const
  isCompact_le_one := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 2).of_isClosed_subset
      (isClosed_le ((continuous_norm.pow 2).sub continuous_const) continuous_const) fun x hx => ?_
    simp only [mem_ofPred_eq, unitBallDefining] at hx
    rw [mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x]
  gradient_ne_zero x hx := by
    rw [gradient_unitBallDefining]
    intro h
    have hx0 : x = 0 := (smul_eq_zero.1 h).resolve_left two_ne_zero
    simp [unitBallDefining, hx0] at hx
  exists_neg := ⟨0, by simp [unitBallDefining]⟩

variable {n : ℕ}

/-- **The collar of the unit ball is `ℝ^{n+1} ∖ {0}`**. -/
theorem normalCollar_unitBallDomain : normalCollar (unitBallDomain (n + 1)) = {0}ᶜ := by
  ext x
  have hρ : (unitBallDomain (n + 1)).ρ = unitBallDefining (n + 1) := rfl
  simp only [normalCollar, mem_preimage, mem_ofPred_eq, hρ, gradient_unitBallDefining,
    mem_compl_iff, mem_singleton_iff, ne_eq, smul_eq_zero, two_ne_zero, false_or]
  exact (map_eq_zero_iff _ (euclideanSpaceEquiv (n + 1)).symm.injective).not

end UnitBall

end ClassicalAnalysis
