/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteWaveletProperties
public import CliffordAnalysis.Transform.FourierBesselOperational

/-!
# Rotations of Clifford wavelets by `Spin(m)`

The rotation part of the similitude group acts on Clifford-valued wavelets by
`(R_s ψ)(x) = s ψ(s̄ x s) s̄`, `s ∈ Spin(m)`.  The wavelets of radial type
`ψ(x) = A(|x|) + x B(|x|)` of [BS00, §2.2] are fixed by every rotation
(`radialType_spinSandwich`), so that their transform needs no rotation parameter; in particular the
Clifford–Hermite wavelets are (`cliffordHermiteWavelet_spinSandwich`, `cliffordHermiteWavelet_radialType`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- `|s x s̄| = |x|`. -/
theorem euclideanNormSq_spinSandwich (s : spinGroup (euclideanQuadraticForm m)) (x : E) :
    euclideanNormSq (WithLp.ofLp (spinSandwich s x)) = euclideanNormSq (WithLp.ofLp x) := by
  rw [← norm_sq_eq_euclideanNormSq_ofLp, ← norm_sq_eq_euclideanNormSq_ofLp, LinearIsometryEquiv.norm_map]

/-- **Wavelets of radial type are `Spin(m)`-invariant** [BS00, §2.2]: for
`ψ(x) = A(|x|) + x B(|x|)`, `ψ(s x s̄) = s ψ(x) s̄`, `s ∈ Spin(m)`. -/
theorem radialType_spinSandwich (A B : ℝ → ℝ) (s : spinGroup (euclideanQuadraticForm m)) (x : E) :
    A (euclideanNormSq (WithLp.ofLp (spinSandwich s x))) • (1 : EuclideanCliffordAlgebra m) +
        B (euclideanNormSq (WithLp.ofLp (spinSandwich s x))) • euclideanVec (spinSandwich s x) =
      (s : EuclideanCliffordAlgebra m) * (A (euclideanNormSq (WithLp.ofLp x)) • 1 +
        B (euclideanNormSq (WithLp.ofLp x)) • euclideanVec x) * star (s : EuclideanCliffordAlgebra m) := by
  rw [euclideanNormSq_spinSandwich, euclideanVec_spinSandwich, mul_add, add_mul, mul_smul_comm, mul_one,
    smul_mul_assoc, spinGroup.mul_star_self_of_mem s.2, mul_smul_comm, smul_mul_assoc]

/-- **The Clifford–Hermite wavelets are `Spin(m)`-invariant** [BS00, §2.4]:
`ψ_n(s x s̄) = s ψ_n(x) s̄`. -/
theorem cliffordHermiteWavelet_spinSandwich (n : ℕ) (s : spinGroup (euclideanQuadraticForm m)) (x : E) :
    cliffordHermiteWavelet m n (WithLp.ofLp (spinSandwich s x)) =
      (s : EuclideanCliffordAlgebra m) * cliffordHermiteWavelet m n (WithLp.ofLp x) *
        star (s : EuclideanCliffordAlgebra m) := by
  rw [cliffordHermiteWavelet, cliffordHermiteWavelet, euclideanNormSq_spinSandwich, cliffordHermiteRadial_eq_sum,
    cliffordHermiteRadial_eq_sum, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := star_mul_pow_mul (star s) (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x)) j
  rw [spinGroup.coe_star, star_star] at h
  rw [mul_smul_comm, smul_mul_assoc, ← h]
  congr 2
  exact euclideanVec_spinSandwich s x

/-- **The Clifford–Hermite wavelets are of radial type** [BS00, §§2.2, 2.4]:
`ψ_n(x) = A(|x|²) + x B(|x|²)`, scalar for even and vector valued for odd `n`. -/
theorem cliffordHermiteWavelet_radialType (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x =
      if Even n then (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) • 1
      else (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x := by
  rw [cliffordHermiteWavelet, cliffordHermiteRadial_eq_profile_smul, smul_smul, mul_zero, add_zero]
  split_ifs with h
  · rw [Nat.even_iff.1 h, pow_zero]
  · rw [Nat.odd_iff.1 (Nat.not_even_iff_odd.1 h), pow_one]

end CliffordAnalysis
