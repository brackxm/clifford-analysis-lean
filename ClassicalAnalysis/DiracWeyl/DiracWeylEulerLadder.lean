/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.DiracWeylLadder
public import ClassicalAnalysis.Operator.ReflectedLadderOperators

/-!
# The ladder relations of `eⱼ`, `x`, `∂`, `xⱼ`, `∂ⱼ` for `∂² + E` and `Γ`

In a Dirac–Weyl system (`ClassicalAnalysis/DiracWeyl/DiracWeylAlgebra.lean`), with `O = ∂² + E`
(`diracSqEuler`) and `Γ`, the relations [BDeSS06c, §§3–5] reads off, for the ladders (`IsLadder`)
and the reflected ladders with `c = m − 1` (`IsReflectedLadder`,
`ClassicalAnalysis/Operator/ReflectedLadderOperators.lean`):

* `diracSqEuler_commute_gamma` — **`[∂² + E, Γ] = 0`**; `isLadder_diracSqEuler`, `isLadder_gamma`
  — both are ladders of degree `(0, 0)`;
* `diracSqEuler_mul_dirac`, `diracSqEuler_mul_pos`, `diracSqEuler_mul_pos_sub_dirac` —
  `[∂² + E, ∂] = −∂`, `[∂² + E, x] = x − 2∂`, `[∂² + E, x − ∂] = x − ∂`;
  `isReflectedLadder_dirac`, `isReflectedLadder_pos_sub_dirac` — `∂` and `x − ∂` are reflected
  ladders of degrees `(−1, 0)` and `(1, 0)`;
* `G_commute_diracSqEuler` — `eⱼ` commutes with `∂² + E`; `isReflectedLadder_G_of_anticomm` —
  if `Γ eⱼ = −eⱼ Γ` (`m = 2`, `gamma_anticomm_G_two`), `eⱼ` is a reflected ladder of degree
  `(0, −1)`;
* `isLadder_tau_diracSqEuler`, `isReflectedLadder_delta`, `isLadder_gammaShift_diracSqEuler` —
  `τⱼ`, `m − 2 − 2Γ` are ladders of degree `(0, 0)`, `δⱼ` a reflected ladder of degree `(0, −1)`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] {m : ℕ} (S : DiracWeylSystem R m)

/-- `∂² + E`. -/
def diracSqEuler : R := S.dirac * S.dirac + S.euler

/-- **`[∂² + E, Γ] = 0`**: `Γ` commutes with `∂² = −Δ` and with `E`. -/
theorem diracSqEuler_commute_gamma : Commute S.diracSqEuler S.gamma := by
  have h1 : Commute S.gamma (S.dirac * S.dirac) := S.gamma_commute_dirac_sq
  have h2 : Commute S.gamma S.euler := S.gamma_commute_euler
  exact (h1.add_right h2).symm

theorem G_commute_diracSqEuler (k : Fin m) : Commute (S.G k) S.diracSqEuler := by
  have hL : Commute (S.G k) S.laplacian := S.G_commute_laplacian k
  have hE : Commute (S.G k) S.euler := S.G_commute_euler k
  rw [diracSqEuler, dirac_mul_dirac]
  exact hL.neg_right.add_right hE

/-- **`(∂² + E)∂ = ∂(∂² + E) − ∂`**. -/
theorem diracSqEuler_mul_dirac : S.diracSqEuler * S.dirac = S.dirac * S.diracSqEuler - S.dirac := by
  have h := S.dirac_mul_euler
  rw [diracSqEuler, add_mul, mul_add, h]
  noncomm_ring

/-- **`(∂² + E)x = x(∂² + E) + x − 2∂`**. -/
theorem diracSqEuler_mul_pos :
    S.diracSqEuler * S.pos = S.pos * S.diracSqEuler + S.pos - 2 * S.dirac := by
  have h1 := S.dirac_sq_mul_pos
  have h2 := S.euler_mul_pos
  rw [sub_eq_iff_eq_add] at h1
  rw [diracSqEuler, add_mul, mul_add, h1, h2]
  noncomm_ring

/-- **`(∂² + E)(x − ∂) = (x − ∂)(∂² + E) + (x − ∂)`**. -/
theorem diracSqEuler_mul_pos_sub_dirac :
    S.diracSqEuler * (S.pos - S.dirac) =
      (S.pos - S.dirac) * S.diracSqEuler + (S.pos - S.dirac) := by
  rw [mul_sub, S.diracSqEuler_mul_pos, S.diracSqEuler_mul_dirac]
  noncomm_ring

/-- **`Γ(x − ∂) = (x − ∂)(m − 1 − Γ)`**. -/
theorem gamma_mul_pos_sub_dirac :
    S.gamma * (S.pos - S.dirac) = (S.pos - S.dirac) * ((m : R) - 1 - S.gamma) := by
  rw [mul_sub, S.gamma_mul_pos, S.gamma_mul_dirac, sub_mul]

/-! ## Ladders and reflected ladders -/

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 R]

/-- An element commuting with `∂² + E` and `Γ` is a ladder of degree `(0, 0)`. -/
theorem isLadder_diracSqEuler_of_commute {T : R} (hO : Commute S.diracSqEuler T)
    (hG : Commute S.gamma T) : IsLadder S.diracSqEuler S.gamma T (0 : 𝕜) 0 :=
  isLadder_zero_iff.2 ⟨hO.eq, hG.eq⟩

/-- **`∂² + E` is a ladder of degree `(0, 0)`.** -/
theorem isLadder_diracSqEuler : IsLadder S.diracSqEuler S.gamma S.diracSqEuler (0 : 𝕜) 0 :=
  S.isLadder_diracSqEuler_of_commute (Commute.refl _) S.diracSqEuler_commute_gamma.symm

/-- **`Γ` is a ladder of degree `(0, 0)`.** -/
theorem isLadder_gamma : IsLadder S.diracSqEuler S.gamma S.gamma (0 : 𝕜) 0 :=
  S.isLadder_diracSqEuler_of_commute S.diracSqEuler_commute_gamma (Commute.refl _)

/-- An element `T` with `[∂² + E, T] = λT` and `ΓT = T(m − 1 − Γ) + κT` is a reflected ladder. -/
theorem isReflectedLadder_of {T : R} {a b : 𝕜}
    (hO : S.diracSqEuler * T = T * S.diracSqEuler + a • T)
    (hG : S.gamma * T = T * ((m : R) - 1 - S.gamma) + b • T) :
    IsReflectedLadder S.diracSqEuler S.gamma ((m : 𝕜) - 1) T a b :=
  ⟨by rw [hO]; abel, by rw [hG, map_sub, map_natCast, map_one]⟩

/-- **`∂` is a reflected ladder of degree `(−1, 0)`.** -/
theorem isReflectedLadder_dirac :
    IsReflectedLadder S.diracSqEuler S.gamma ((m : 𝕜) - 1) S.dirac (-1) 0 :=
  S.isReflectedLadder_of (by rw [diracSqEuler_mul_dirac, neg_one_smul]; abel)
    (by rw [gamma_mul_dirac, zero_smul, add_zero])

/-- **`x − ∂` is a reflected ladder of degree `(1, 0)`.** -/
theorem isReflectedLadder_pos_sub_dirac :
    IsReflectedLadder S.diracSqEuler S.gamma ((m : 𝕜) - 1) (S.pos - S.dirac) 1 0 :=
  S.isReflectedLadder_of (by rw [diracSqEuler_mul_pos_sub_dirac, one_smul])
    (by rw [gamma_mul_pos_sub_dirac, zero_smul, add_zero])

/-- **If `Γ eⱼ = −eⱼ Γ`, `eⱼ` is a reflected ladder of degree `(0, −1)`** for `m = 2`'s
`c = 1`: `Γ eⱼ = eⱼ(1 − Γ) − eⱼ`. -/
theorem isReflectedLadder_G_of_anticomm (k : Fin m) (h : S.gamma * S.G k = -(S.G k * S.gamma))
    (hm : m = 2) :
    IsReflectedLadder S.diracSqEuler S.gamma ((m : 𝕜) - 1) (S.G k) 0 (-1) := by
  subst hm
  exact S.isReflectedLadder_of (by rw [(S.G_commute_diracSqEuler k).eq, zero_smul, add_zero])
    (by rw [h, neg_one_smul]; push_cast; noncomm_ring)

/-- **`τⱼ` is a ladder of degree `(0, 0)`.** -/
theorem isLadder_tau_diracSqEuler (k : Fin m) :
    IsLadder S.diracSqEuler S.gamma (S.tau k) (0 : 𝕜) 0 :=
  S.isLadder_diracSqEuler_of_commute
    (S.commute_tau_of_commute k (S.G_commute_diracSqEuler k).symm S.diracSqEuler_commute_gamma)
    (S.gamma_commute_tau k)

/-- **`δⱼ` is a reflected ladder of degree `(0, −1)`**: `Γ δⱼ = (m − 2)δⱼ − δⱼ Γ`. -/
theorem isReflectedLadder_delta (k : Fin m) :
    IsReflectedLadder S.diracSqEuler S.gamma ((m : 𝕜) - 1) (S.delta k) 0 (-1) := by
  have hO : Commute S.diracSqEuler (S.delta k) :=
    S.commute_delta_of_commute k (S.G_commute_diracSqEuler k).symm S.diracSqEuler_commute_gamma
  refine S.isReflectedLadder_of (by rw [hO.eq, zero_smul, add_zero]) ?_
  rw [gamma_mul_delta, neg_one_smul, sub_mul, (Nat.cast_commute m (S.delta k)).eq]
  noncomm_ring

/-- **`m − 2 − 2Γ` is a ladder of degree `(0, 0)`.** -/
theorem isLadder_gammaShift_diracSqEuler :
    IsLadder S.diracSqEuler S.gamma ((m : R) - 2 - 2 * S.gamma) (0 : 𝕜) 0 :=
  S.isLadder_diracSqEuler_of_commute (S.commute_gammaShift_of_commute S.diracSqEuler_commute_gamma)
    (S.commute_gammaShift_of_commute (Commute.refl _))

end DiracWeylSystem

end ClassicalAnalysis
