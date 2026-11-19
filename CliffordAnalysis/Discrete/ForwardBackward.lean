/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Grid.GridDifference
public import CliffordAnalysis.Euclidean.FockSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Forward and backward Clifford basis vectors

The Clifford setting of discrete Clifford analysis [BDeSSV09, §2]: `2m` vectors `eⱼ⁺`, `eⱼ⁻`
in an algebra over a commutative ring `R`, with a metric scalar `g ∈ R`, subject to
`(eⱼ^±)² = 0`, `eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = −1`, `eⱼ^±eₖ^± + eₖ^±eⱼ^± = −2g` and
`eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = 2g` for `j ≠ k` (`IsForwardBackwardBasis`). Here:

* `IsForwardBackwardBasis.vec_mul_self` — **the square of a vector**
  `(∑ⱼ aⱼeⱼ⁺ + bⱼeⱼ⁻)² = −∑ⱼ aⱼbⱼ − 2g ∑_{j<k} (aⱼ − bⱼ)(aₖ − bₖ)`;
* `IsForwardBackwardBasis.sum_mul_self`, `sum_anticomm` — **`eⱼ = eⱼ⁺ + eⱼ⁻`** generate a copy of
  `ℝ_{0,m}`: `eⱼ² = −1`, `eⱼeₖ + eₖeⱼ = 0`; `curv_mul_self`, `sum_curv_anticomm`,
  `curv_anticomm` — **the curvature vectors** `Bⱼ = eⱼ⁺ − eⱼ⁻`: `Bⱼ² = 1`, `{eⱼ, Bₖ} = 0`,
  `{Bⱼ, Bₖ} = −8g` (conversely, in the curvature model `½(eⱼ ± Bⱼ)` are forward and backward
  vectors: `isForwardBackwardBasis_curv`, `CliffordAnalysis/Discrete/CurvatureModel.lean`);
* `anticomm_of_isotropy` — the relations with a general `(eⱼ^±)² = −λ` force
  `eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = 2λ − 1` and `eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = 2g`;
* `fbForm` — **the model**: the quadratic form on `Rᵐ × Rᵐ` (coordinates in `eⱼ⁺`, `eⱼ⁻`)
  `Q(a, b) = −∑ⱼ aⱼbⱼ − 2g ∑_{j<k} (aⱼ − bⱼ)(aₖ − bₖ)`, `fbPlus`, `fbMinus` — the generators
  `ι(εⱼ, 0)`, `ι(0, εⱼ)` of its Clifford algebra; `isForwardBackwardBasis_fb`;
  `linearIndependent_fb` — they are linearly independent over a field of characteristic `≠ 2`;
  `polar_fbForm` — its polar form; `fbForm_nondegenerate_iff` — **non-degenerate iff
  `g ≠ −1/4` and `g ≠ 1/(4(m − 1))`**, `m ≥ 2`;
* the curvature vectors as an umbrella, `−1/4 ≤ g ≤ 1/(4(m − 1))` (`umbrella_bounds`,
  `ClassicalAnalysis/Grid/UmbrellaVectors.lean`);
* `wittPlus`, `wittMinus` — **the Witt basis** `fⱼ = ½(eⱼ − i e_{m+j})`,
  `−fⱼ† = ½(eⱼ + i e_{m+j})` of `ℂ ⊗ Cl_{0,2m}`; `isForwardBackwardBasis_witt` — the
  case `g = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis CliffordAlgebra

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## The relations -/

section Abstract

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- **Forward and backward basis vectors** with metric scalar `g` [BDeSSV09, §2, p. 4]:
`(eⱼ^±)² = 0`, `eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = −1`, `eⱼ⁺eₖ⁺ + eₖ⁺eⱼ⁺ = eⱼ⁻eₖ⁻ + eₖ⁻eⱼ⁻ = −2g` and
`eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = 2g` for `j ≠ k`. -/
structure IsForwardBackwardBasis (g : R) (ep em : Fin m → A) : Prop where
  /-- `(eⱼ⁺)² = 0`. -/
  ep_mul_self : ∀ j, ep j * ep j = 0
  /-- `(eⱼ⁻)² = 0`. -/
  em_mul_self : ∀ j, em j * em j = 0
  /-- `eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = −1`. -/
  ep_em : ∀ j, ep j * em j + em j * ep j = -1
  /-- `eⱼ⁺eₖ⁺ + eₖ⁺eⱼ⁺ = −2g`, `j ≠ k`. -/
  ep_ep : ∀ j k, j ≠ k → ep j * ep k + ep k * ep j = algebraMap R A (-2 * g)
  /-- `eⱼ⁻eₖ⁻ + eₖ⁻eⱼ⁻ = −2g`, `j ≠ k`. -/
  em_em : ∀ j k, j ≠ k → em j * em k + em k * em j = algebraMap R A (-2 * g)
  /-- `eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = 2g`, `j ≠ k`. -/
  ep_em_ne : ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (2 * g)

namespace IsForwardBackwardBasis

variable {g : R} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em)
include h

/-- `eⱼ⁻eₖ⁺ + eₖ⁺eⱼ⁻ = 2g` for `j ≠ k`. -/
theorem em_ep_ne {j k : Fin m} (hjk : j ≠ k) :
    em j * ep k + ep k * em j = algebraMap R A (2 * g) := by
  rw [add_comm]; exact h.ep_em_ne k j hjk.symm

/-- `eⱼ⁻eⱼ⁺ + eⱼ⁺eⱼ⁻ = −1`. -/
theorem em_ep (j : Fin m) : em j * ep j + ep j * em j = -1 := by
  rw [add_comm]; exact h.ep_em j

/-- **`eⱼ = eⱼ⁺ + eⱼ⁻` squares to `−1`** [BDeSSV09, Assumption 2.1, p. 3]. -/
theorem sum_mul_self (j : Fin m) : (ep j + em j) * (ep j + em j) = -1 := by
  have := h.ep_em j
  calc (ep j + em j) * (ep j + em j) =
      ep j * ep j + em j * em j + (ep j * em j + em j * ep j) := by noncomm_ring
    _ = -1 := by rw [h.ep_mul_self, h.em_mul_self, this, zero_add, zero_add]

/-- **`eⱼ = eⱼ⁺ + eⱼ⁻` anticommute** for `j ≠ k`: the `eⱼ` generate `ℝ_{0,m}`. -/
theorem sum_anticomm {j k : Fin m} (hjk : j ≠ k) :
    (ep j + em j) * (ep k + em k) + (ep k + em k) * (ep j + em j) = 0 := by
  calc _ = (ep j * ep k + ep k * ep j) + (ep j * em k + em k * ep j) +
        (em j * ep k + ep k * em j) + (em j * em k + em k * em j) := by noncomm_ring
    _ = 0 := by
      rw [h.ep_ep j k hjk, h.ep_em_ne j k hjk, h.em_ep_ne hjk, h.em_em j k hjk, ← map_add,
        ← map_add, ← map_add, show -2 * g + 2 * g + 2 * g + -2 * g = 0 by ring, map_zero]

/-- **The curvature vector `Bⱼ = eⱼ⁺ − eⱼ⁻` squares to `1`** [BDeSSV09, §2, p. 5]. -/
theorem curv_mul_self (j : Fin m) : (ep j - em j) * (ep j - em j) = 1 := by
  have := h.ep_em j
  calc (ep j - em j) * (ep j - em j) =
      ep j * ep j + em j * em j - (ep j * em j + em j * ep j) := by noncomm_ring
    _ = 1 := by rw [h.ep_mul_self, h.em_mul_self, this, zero_add, sub_neg_eq_add, zero_add]

/-- **`{eⱼ, Bₖ} = 0`** for all `j`, `k` [BDeSSV09, §2, p. 5]. -/
theorem sum_curv_anticomm (j k : Fin m) :
    (ep j + em j) * (ep k - em k) + (ep k - em k) * (ep j + em j) = 0 := by
  by_cases hjk : j = k
  · subst hjk
    calc _ = 2 • (ep j * ep j) - 2 • (em j * em j) := by noncomm_ring
      _ = 0 := by rw [h.ep_mul_self, h.em_mul_self]; simp
  · calc _ = (ep j * ep k + ep k * ep j) - (ep j * em k + em k * ep j) +
          (em j * ep k + ep k * em j) - (em j * em k + em k * em j) := by noncomm_ring
      _ = 0 := by
        rw [h.ep_ep j k hjk, h.ep_em_ne j k hjk, h.em_ep_ne hjk, h.em_em j k hjk, ← map_sub,
          ← map_add, ← map_sub, show -2 * g - 2 * g + 2 * g - -2 * g = 0 by ring, map_zero]

/-- **`{Bⱼ, Bₖ} = −8g`** for `j ≠ k` [BDeSSV09, §2, p. 5]. -/
theorem curv_anticomm {j k : Fin m} (hjk : j ≠ k) :
    (ep j - em j) * (ep k - em k) + (ep k - em k) * (ep j - em j) =
      algebraMap R A (-8 * g) := by
  calc _ = (ep j * ep k + ep k * ep j) - (ep j * em k + em k * ep j) -
        (em j * ep k + ep k * em j) + (em j * em k + em k * em j) := by noncomm_ring
    _ = _ := by
      rw [h.ep_ep j k hjk, h.ep_em_ne j k hjk, h.em_ep_ne hjk, h.em_em j k hjk, ← map_sub,
        ← map_sub, ← map_add]
      congr 1; ring

/-- **The square of a vector** in the forward and backward basis:
`(∑ⱼ aⱼeⱼ⁺ + bⱼeⱼ⁻)² = −∑ⱼ aⱼbⱼ − 2g ∑_{j<k} (aⱼ − bⱼ)(aₖ − bₖ)`. -/
theorem vec_mul_self (a b : Fin m → R) :
    (∑ j, (a j • ep j + b j • em j)) * (∑ j, (a j • ep j + b j • em j)) =
      algebraMap R A (-∑ j, a j * b j -
        2 * g * ∑ j, ∑ k ∈ Finset.Ioi j, (a j - b j) * (a k - b k)) := by
  rw [Finset.sum_mul_sum, sum_sum_eq_diag_add_lt]
  have hdiag : ∀ j, (a j • ep j + b j • em j) * (a j • ep j + b j • em j) =
      algebraMap R A (-(a j * b j)) := by
    intro j
    calc _ = (a j * a j) • (ep j * ep j) + (b j * b j) • (em j * em j) +
          (a j * b j) • (ep j * em j + em j * ep j) := by
          simp only [add_mul, mul_add, smul_mul_smul_comm, smul_add, mul_comm (b j) (a j)]
          abel
      _ = _ := by
        rw [h.ep_mul_self, h.em_mul_self, h.ep_em, Algebra.algebraMap_eq_smul_one]
        simp
  have hoff : ∀ j, ∀ k ∈ Finset.Ioi j,
      (a j • ep j + b j • em j) * (a k • ep k + b k • em k) +
        (a k • ep k + b k • em k) * (a j • ep j + b j • em j) =
      algebraMap R A (-2 * g * ((a j - b j) * (a k - b k))) := by
    intro j k hk
    have hjk : j ≠ k := (Finset.mem_Ioi.1 hk).ne
    rw [anticomm_smul_add, h.ep_ep j k hjk, h.ep_em_ne j k hjk, h.em_ep_ne hjk,
      h.em_em j k hjk]
    simp only [Algebra.smul_def, ← map_mul, ← map_add]
    congr 1; ring
  rw [Finset.sum_congr rfl fun j _ => hdiag j,
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl (hoff j)]
  simp only [← map_sum, ← map_add]
  congr 1
  have e : ∀ j, ∑ k ∈ Finset.Ioi j, -2 * g * ((a j - b j) * (a k - b k)) =
      -(2 * g * ∑ k ∈ Finset.Ioi j, (a j - b j) * (a k - b k)) := by
    intro j; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end IsForwardBackwardBasis

/-- **Isotropy forces the remaining relations** [BDeSSV09, §2, pp. 3–4]: if `(eⱼ^±)² = −λ`,
`eⱼ^±eₖ^± + eₖ^±eⱼ^± = −2g` and `eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = eₖ⁺eⱼ⁻ + eⱼ⁻eₖ⁺` (reflection invariance) for
`j ≠ k`, and `eⱼ = eⱼ⁺ + eⱼ⁻` satisfy `eⱼ² = −1`, `eⱼeₖ + eₖeⱼ = 0` (Assumption 2.1), then
`eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = 2λ − 1` and `eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = 2g`. -/
theorem anticomm_of_isotropy [Invertible (2 : R)] {g l : R} {ep em : Fin m → A}
    (hp : ∀ j, ep j * ep j = algebraMap R A (-l)) (hm : ∀ j, em j * em j = algebraMap R A (-l))
    (hpp : ∀ j k, j ≠ k → ep j * ep k + ep k * ep j = algebraMap R A (-2 * g))
    (hmm : ∀ j k, j ≠ k → em j * em k + em k * em j = algebraMap R A (-2 * g))
    (hrefl : ∀ j k, j ≠ k → ep j * em k + em k * ep j = ep k * em j + em j * ep k)
    (he : ∀ j, (ep j + em j) * (ep j + em j) = -1)
    (hee : ∀ j k, j ≠ k → (ep j + em j) * (ep k + em k) + (ep k + em k) * (ep j + em j) = 0) :
    (∀ j, ep j * em j + em j * ep j = algebraMap R A (2 * l - 1)) ∧
      ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (2 * g) := by
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · have h1 : (ep j + em j) * (ep j + em j) =
        ep j * ep j + em j * em j + (ep j * em j + em j * ep j) := by noncomm_ring
    rw [he, hp, hm] at h1
    rw [map_sub, map_mul, map_ofNat, map_one, map_neg] at *
    linear_combination (norm := skip) -h1
    noncomm_ring
  · have h1 := hee j k hjk
    have h2 : (ep j + em j) * (ep k + em k) + (ep k + em k) * (ep j + em j) =
        (ep j * ep k + ep k * ep j) + (em j * em k + em k * em j) +
          (ep j * em k + em k * ep j) + (ep k * em j + em j * ep k) := by noncomm_ring
    rw [h1, hpp j k hjk, hmm j k hjk, ← hrefl j k hjk] at h2
    have h3 : (2 : R) • (ep j * em k + em k * ep j) = (2 : R) • algebraMap R A (2 * g) := by
      rw [two_smul, two_smul, map_mul, map_ofNat]
      rw [map_mul, map_neg, map_ofNat] at h2
      linear_combination (norm := skip) -h2
      noncomm_ring
    have := congrArg ((⅟2 : R) • ·) h3
    simpa only [smul_smul, invOf_mul_self, one_smul] using this

end Abstract

/-! ## The Clifford model -/

section Model

variable {R : Type*} [CommRing R]

/-- The (non-symmetric) bilinear form whose quadratic form is `fbForm`:
`((a, b), (a', b')) ↦ −∑ⱼ aⱼb'ⱼ − 2g ∑_{j<k} (aⱼ − bⱼ)(a'ₖ − b'ₖ)`. -/
def fbBilin (g : R) : LinearMap.BilinForm R ((Fin m → R) × (Fin m → R)) :=
  LinearMap.mk₂ R (fun v w => -∑ j, v.1 j * w.2 j -
      2 * g * ∑ j, ∑ k ∈ Finset.Ioi j, (v.1 j - v.2 j) * (w.1 k - w.2 k))
    (fun v v' w => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        add_sub_add_comm]
      ring)
    (fun c v w => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_sub,
        mul_assoc, ← Finset.mul_sum]
      ring)
    (fun v w w' => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        add_sub_add_comm]
      ring)
    (fun c v w => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_sub,
        mul_left_comm _ c, ← Finset.mul_sum]
      ring)

/-- **The quadratic form of the forward and backward vectors** [BDeSSV09, §2, p. 4]: on
`Rᵐ × Rᵐ`, the coordinates in `eⱼ⁺` and `eⱼ⁻`,
`Q(a, b) = −∑ⱼ aⱼbⱼ − 2g ∑_{j<k} (aⱼ − bⱼ)(aₖ − bₖ)`, the metric determined by the relations. -/
def fbForm (g : R) : QuadraticForm R ((Fin m → R) × (Fin m → R)) :=
  (fbBilin g).toQuadraticMap

/-- `Q(a, b) = −∑ⱼ aⱼbⱼ − 2g ∑_{j<k} (aⱼ − bⱼ)(aₖ − bₖ)`. -/
theorem fbForm_apply (g : R) (v : (Fin m → R) × (Fin m → R)) :
    fbForm g v = -∑ j, v.1 j * v.2 j -
      2 * g * ∑ j, ∑ k ∈ Finset.Ioi j, (v.1 j - v.2 j) * (v.1 k - v.2 k) := rfl

/-- The polar form of `fbForm`. -/
theorem polar_fbForm (g : R) (v w : (Fin m → R) × (Fin m → R)) :
    QuadraticMap.polar (fbForm g) v w = -∑ j, (v.1 j * w.2 j + w.1 j * v.2 j) -
      2 * g * ∑ j, ∑ k ∈ Finset.Ioi j,
        ((v.1 j - v.2 j) * (w.1 k - w.2 k) + (w.1 j - w.2 j) * (v.1 k - v.2 k)) := by
  rw [fbForm, LinearMap.BilinMap.polar_toQuadraticMap]
  simp only [fbBilin, LinearMap.mk₂_apply, Finset.sum_add_distrib]
  ring

/-- The forward vector `eⱼ⁺ = ι(εⱼ, 0)` of the model. -/
def fbPlus (g : R) (j : Fin m) : CliffordAlgebra (fbForm (m := m) g) :=
  ι (fbForm g) (Pi.single j 1, 0)

/-- The backward vector `eⱼ⁻ = ι(0, εⱼ)` of the model. -/
def fbMinus (g : R) (j : Fin m) : CliffordAlgebra (fbForm (m := m) g) :=
  ι (fbForm g) (0, Pi.single j 1)

/-- `∑_{j<k} (εₐ c)ⱼ (ε_b d)ₖ = [a < b] cd`. -/
theorem sum_Ioi_single (a b : Fin m) (c d : R) :
    ∑ j, ∑ k ∈ Finset.Ioi j, (Pi.single a c : Fin m → R) j * (Pi.single b d : Fin m → R) k =
      if a < b then c * d else 0 := by
  rw [Finset.sum_eq_single a (fun j _ hj => by simp [hj]) (by simp)]
  simp only [Pi.single_eq_same, ← Finset.mul_sum]
  rw [Finset.sum_pi_single']
  split_ifs with h1 h2 h2 <;> simp_all

/-- `(eⱼ⁺)² = Q(εⱼ, 0) = 0`. -/
theorem fbForm_single_left (g : R) (j : Fin m) : fbForm g (Pi.single j 1, 0) = 0 := by
  simp [fbForm_apply, sum_Ioi_single]

/-- `(eⱼ⁻)² = Q(0, εⱼ) = 0`. -/
theorem fbForm_single_right (g : R) (j : Fin m) : fbForm g (0, Pi.single j 1) = 0 := by
  simp [fbForm_apply, sum_Ioi_single]

/-- The polar form on two forward vectors, `−2g`. -/
theorem polar_fbForm_left_left (g : R) {j k : Fin m} (hjk : j ≠ k) :
    QuadraticMap.polar (fbForm g) (Pi.single j 1, 0) (Pi.single k 1, 0) = -2 * g := by
  rw [polar_fbForm]
  simp only [Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, neg_zero,
    sub_zero, zero_sub, Finset.sum_add_distrib, sum_Ioi_single]
  rcases lt_or_gt_of_ne hjk with h | h <;> simp [h, not_lt_of_gt h]

/-- The polar form on two backward vectors, `−2g`. -/
theorem polar_fbForm_right_right (g : R) {j k : Fin m} (hjk : j ≠ k) :
    QuadraticMap.polar (fbForm g) (0, Pi.single j 1) (0, Pi.single k 1) = -2 * g := by
  rw [polar_fbForm]
  simp only [Pi.zero_apply, zero_mul, add_zero, Finset.sum_const_zero, neg_zero,
    zero_sub, neg_mul_neg, Finset.sum_add_distrib, sum_Ioi_single]
  rcases lt_or_gt_of_ne hjk with h | h <;> simp [h, not_lt_of_gt h]

/-- The polar form on a forward and a backward vector: `−1` or `2g`. -/
theorem polar_fbForm_left_right (g : R) (j k : Fin m) :
    QuadraticMap.polar (fbForm g) (Pi.single j 1, 0) (0, Pi.single k 1) =
      if j = k then -1 else 2 * g := by
  rw [polar_fbForm]
  simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero, zero_sub, mul_neg, neg_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_Ioi_single]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases h : j = k
  · subst h; simp
  · rcases lt_or_gt_of_ne h with h' | h' <;> simp [h, h', not_lt_of_gt h']

/-- **The model realizes the relations** [BDeSSV09, §2, p. 4]. -/
theorem isForwardBackwardBasis_fb (g : R) :
    IsForwardBackwardBasis g (fbPlus (m := m) g) (fbMinus g) where
  ep_mul_self j := by rw [fbPlus, ι_sq_scalar, fbForm_single_left, map_zero]
  em_mul_self j := by rw [fbMinus, ι_sq_scalar, fbForm_single_right, map_zero]
  ep_em j := by
    rw [fbPlus, fbMinus, ι_mul_ι_add_swap, polar_fbForm_left_right, ite_eq_left rfl, map_neg,
      map_one]
  ep_ep j k hjk := by rw [fbPlus, fbPlus, ι_mul_ι_add_swap, polar_fbForm_left_left g hjk]
  em_em j k hjk := by rw [fbMinus, fbMinus, ι_mul_ι_add_swap, polar_fbForm_right_right g hjk]
  ep_em_ne j k hjk := by
    rw [fbPlus, fbMinus, ι_mul_ι_add_swap, polar_fbForm_left_right, ite_eq_right hjk]

/-- In closed form, `polar Q v w = −∑ⱼ (aⱼb'ⱼ + a'ⱼbⱼ) − 2g((∑ zⱼ)(∑ z'ₖ) − ∑ zⱼz'ⱼ)`,
`z = a − b`, `z' = a' − b'`. -/
theorem polar_fbForm_eq (g : R) (v w : (Fin m → R) × (Fin m → R)) :
    QuadraticMap.polar (fbForm g) v w = -∑ j, (v.1 j * w.2 j + w.1 j * v.2 j) -
      2 * g * ((∑ j, (v.1 j - v.2 j)) * (∑ k, (w.1 k - w.2 k)) -
        ∑ j, (v.1 j - v.2 j) * (w.1 j - w.2 j)) := by
  rw [polar_fbForm]
  have h := (Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag (α := Fin m)
    fun k j => (v.1 j - v.2 j) * (w.1 k - w.2 k)).symm
  simp only [Finset.compl_singleton] at h
  have h2 : ∀ j, ∑ k ∈ Finset.univ.erase j, (v.1 j - v.2 j) * (w.1 k - w.2 k) =
      (v.1 j - v.2 j) * ∑ k, (w.1 k - w.2 k) - (v.1 j - v.2 j) * (w.1 j - w.2 j) := by
    intro j
    rw [← Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]; ring
  simp only [h2, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  rw [show ∑ j, ∑ k ∈ Finset.Ioi j, ((v.1 j - v.2 j) * (w.1 k - w.2 k) +
      (w.1 j - w.2 j) * (v.1 k - v.2 k)) = ∑ j, ∑ k ∈ Finset.Ioi j,
        ((v.1 j - v.2 j) * (w.1 k - w.2 k) + (v.1 k - v.2 k) * (w.1 j - w.2 j)) from
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring, ← h]
  simp only [Finset.sum_sub_distrib]

end Model

/-! ## Linear independence and non-degeneracy -/

section Field

variable {F : Type*} [Field F] [Invertible (2 : F)]

/-- `ι` is injective over a field of characteristic `≠ 2`. -/
theorem ι_fbForm_injective (g : F) : Function.Injective (ι (fbForm (m := m) g)) := by
  intro v w hvw
  have h := congrArg (equivExterior (fbForm (m := m) g)) hvw
  simp only [equivExterior, changeFormEquiv_apply, changeForm_ι] at h
  exact (ExteriorAlgebra.ι_inj F v w).1 h

/-- **The forward and backward vectors of the model are linearly independent** over a field of
characteristic `≠ 2`. -/
theorem linearIndependent_fb (g : F) :
    LinearIndependent F (Sum.elim (fbPlus (m := m) g) (fbMinus g)) := by
  let b := (Pi.basisFun F (Fin m)).prod (Pi.basisFun F (Fin m))
  have hb : Sum.elim (fbPlus (m := m) g) (fbMinus g) = ι (fbForm g) ∘ b := by
    funext i; rcases i with j | j <;> simp [b, fbPlus, fbMinus, Module.Basis.prod_apply]
  rw [hb]
  exact b.linearIndependent.map' (ι (fbForm g)) (LinearMap.ker_eq_bot.2 (ι_fbForm_injective g))

end Field

/-- `polar Q (y, −y) w = (1 + 4g) ∑ⱼ yⱼz'ⱼ − 4g (∑ y)(∑ z')`. -/
theorem polar_fbForm_neg (g : ℝ) (y : Fin m → ℝ) (w : (Fin m → ℝ) × (Fin m → ℝ)) :
    QuadraticMap.polar (fbForm g) (y, -y) w = (1 + 4 * g) * ∑ j, y j * (w.1 j - w.2 j) -
      4 * g * (∑ j, y j) * ∑ k, (w.1 k - w.2 k) := by
  rw [polar_fbForm_eq]
  have h1 : ∑ j, (y j * w.2 j + w.1 j * (-y) j) = -∑ j, y j * (w.1 j - w.2 j) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by simp; ring
  have h2 : ∑ j, (y j - (-y) j) = 2 * ∑ j, y j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp; ring
  have h3 : ∑ j, (y j - (-y) j) * (w.1 j - w.2 j) = 2 * ∑ j, y j * (w.1 j - w.2 j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp; ring
  simp only [h1, h2, h3]
  ring

/-- **[BDeSSV09, §2, p. 4]**: for `m ≥ 2` the metric of the forward and backward vectors is
non-degenerate iff `g ≠ −1/4` and `g ≠ 1/(4(m − 1))`. -/
theorem fbForm_nondegenerate_iff (hm : 2 ≤ m) (g : ℝ) :
    (∀ v, (∀ w, QuadraticMap.polar (fbForm (m := m) g) v w = 0) → v = 0) ↔
      g ≠ -1 / 4 ∧ 4 * ((m : ℝ) - 1) * g ≠ 1 := by
  have h0 : 0 < m := by omega
  let i0 : Fin m := ⟨0, h0⟩
  let i1 : Fin m := ⟨1, by omega⟩
  constructor
  · intro H
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · -- `g = −1/4`: `(y, −y)`, `y = ε₀ − ε₁`, lies in the radical
      let y : Fin m → ℝ := Pi.single i0 1 - Pi.single i1 1
      have hy : (y, -y) = 0 := H _ fun w => by
        rw [polar_fbForm_neg, hg]
        have : ∑ j, y j = 0 := by
          simp only [y, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
            Finset.mem_univ, ite_true, sub_self]
        rw [this]; ring
      have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have := congrFun (congrArg Prod.fst hy) i0
      simp [y, hne] at this
    · -- `4(m − 1)g = 1`: `(1, −1)` lies in the radical
      have hy : ((1 : Fin m → ℝ), (-1 : Fin m → ℝ)) = 0 := H _ fun w => by
        have h1 := polar_fbForm_neg (m := m) g 1 w
        simp only [Pi.one_apply, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h1
        rw [h1]
        linear_combination (-∑ k, (w.1 k - w.2 k)) * hg
      have := congrArg (fun v => v.1 i0) hy
      simp at this
  · rintro ⟨hg1, hg2⟩ v hv
    have e1 : ∀ k, -v.2 k - 2 * g * ((∑ j, (v.1 j - v.2 j)) - (v.1 k - v.2 k)) = 0 := by
      intro k
      have := hv (Pi.single k 1, 0)
      rw [polar_fbForm_eq] at this
      simpa [Finset.sum_pi_single', Pi.single_apply, mul_comm] using this
    have e2 : ∀ k, -v.1 k + 2 * g * ((∑ j, (v.1 j - v.2 j)) - (v.1 k - v.2 k)) = 0 := by
      intro k
      have := hv (0, Pi.single k 1)
      rw [polar_fbForm_eq] at this
      simp [Pi.single_apply, mul_comm] at this
      rw [Finset.sum_sub_distrib]
      linear_combination this
    set S := ∑ j, (v.1 j - v.2 j)
    have e3 : ∀ k, (1 + 4 * g) * (v.1 k - v.2 k) = 4 * g * S := fun k => by
      linear_combination e1 k - e2 k
    have hS : S = 0 := by
      have := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => e3 k
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at this
      have h4 : (1 - 4 * ((m : ℝ) - 1) * g) * S = 0 := by linear_combination this
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd (by linarith) hg2
      · exact h
    have hz : ∀ k, v.1 k - v.2 k = 0 := fun k => by
      have := e3 k
      rw [hS, mul_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith) hg1
      · exact h
    have hs : ∀ k, v.1 k + v.2 k = 0 := fun k => by
      linear_combination -(e1 k) - e2 k
    ext k
    · show v.1 k = 0
      linear_combination (hz k + hs k) / 2
    · show v.2 k = 0
      linear_combination (hs k - hz k) / 2


/-- **[BDeSSV09, §2, p. 4]** in the printed form: for `m ≥ 2` the metric is non-degenerate iff
`g ≠ −1/4` and `g ≠ 1/(4(m − 1))`. -/
theorem fbForm_nondegenerate_iff' (hm : 2 ≤ m) (g : ℝ) :
    (∀ v, (∀ w, QuadraticMap.polar (fbForm (m := m) g) v w = 0) → v = 0) ↔
      g ≠ -1 / 4 ∧ g ≠ 1 / (4 * ((m : ℝ) - 1)) := by
  have hm' : (0 : ℝ) < 4 * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [fbForm_nondegenerate_iff hm]
  refine and_congr Iff.rfl (not_congr ?_)
  rw [eq_div_iff hm'.ne']
  constructor <;> intro h <;> linarith

/-! ## The Witt basis -/

section Witt

open Complex TensorProduct

/-- The generator `e_{(s, j)}` of `ℂ ⊗ Cl_{0,2m}`, `(s, j) ↦ j + m s` through `finProdFinEquiv`:
`e_{(0,j)} = eⱼ`, `e_{(1,j)} = e_{m+j}`. -/
def wittGen (s : Fin 2) (j : Fin m) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) :=
  1 ⊗ₜ ι (euclideanQuadraticForm (2 * m)) (standardBasisVector (finProdFinEquiv (s, j)))

/-- **The Witt basis vector** `fⱼ = ½(e_{(0,j)} − i e_{(1,j)})` of `ℂ_{2m}`. -/
def wittPlus (j : Fin m) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) :=
  (1 / 2 : ℂ) • wittGen 0 j - (I / 2) • wittGen 1 j

/-- **The negated dual Witt vector** `−fⱼ† = ½(e_{(0,j)} + i e_{(1,j)})` of `ℂ_{2m}`. -/
def wittMinus (j : Fin m) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) :=
  (1 / 2 : ℂ) • wittGen 0 j + (I / 2) • wittGen 1 j

/-- The generator `e_{(0,j)}` in the Fock model, `a†ⱼ − aⱼ`. -/
theorem fockPairGen_zero (j : Fin m) :
    fockPairGen (0, j) = fockCreate j + (-1 : ℂ) • fockAnnihilate j := by
  simp [fockPairGen]

/-- The generator `e_{(1,j)}` in the Fock model, `i(a†ⱼ + aⱼ)`. -/
theorem fockPairGen_one (j : Fin m) :
    fockPairGen (1, j) = I • fockCreate j + I • fockAnnihilate j := by
  simp [fockPairGen]

/-- The Fock image of a generator. -/
theorem complexFockHom_wittGen (s : Fin 2) (j : Fin m) :
    complexFockHom m (wittGen s j) = fockPairGen (s, j) := by
  rw [wittGen, complexFockHom_tmul, map_one, one_mul, cliffordFockHom_gen, fockGen,
    Equiv.symm_apply_apply]

/-- In the Fock model `fⱼ` is the creation operator. -/
theorem complexFockHom_wittPlus (j : Fin m) :
    complexFockHom m (wittPlus j) = fockCreate j := by
  rw [wittPlus, map_sub, map_smul, map_smul, complexFockHom_wittGen, complexFockHom_wittGen]
  simp only [fockPairGen_zero, fockPairGen_one, smul_add, smul_smul]
  have : I / 2 * I = -(1 / 2) := by rw [div_mul_eq_mul_div, I_mul_I]; ring
  rw [this]
  module

/-- In the Fock model `−fⱼ†` is minus the annihilation operator. -/
theorem complexFockHom_wittMinus (j : Fin m) :
    complexFockHom m (wittMinus j) = (-1 : ℂ) • fockAnnihilate j := by
  rw [wittMinus, map_add, map_smul, map_smul, complexFockHom_wittGen, complexFockHom_wittGen]
  simp only [fockPairGen_zero, fockPairGen_one, smul_add, smul_smul]
  have : I / 2 * I = -(1 / 2) := by rw [div_mul_eq_mul_div, I_mul_I]; ring
  rw [this]
  module

/-- **The Witt basis is a forward and backward basis with `g = 0`** [BDeSSV09, §2, p. 4]:
`eⱼ⁺ = fⱼ`, `eⱼ⁻ = −fⱼ†`. -/
theorem isForwardBackwardBasis_witt :
    IsForwardBackwardBasis (0 : ℂ) (wittPlus (m := m)) wittMinus := by
  have hinj := (complexFockHom_bijective m).1
  have hc := fun j k => fockAnnihilate_create_add (m := m) j k
  have hm1 : (-1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m)) =
      algebraMap ℂ _ (-1) := by rw [map_neg, map_one]
  constructor
  · intro j; apply hinj
    rw [map_mul, complexFockHom_wittPlus, fockCreate_mul_self, map_zero]
  · intro j; apply hinj
    rw [map_mul, complexFockHom_wittMinus, smul_mul_assoc, mul_smul_comm,
      fockAnnihilate_mul_self, smul_zero, smul_zero, map_zero]
  · intro j; rw [hm1]; apply hinj
    rw [map_add, map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      complexFockHom_wittPlus, complexFockHom_wittMinus, mul_smul_comm, smul_mul_assoc,
      ← smul_add, add_comm, hc j j, ite_eq_left rfl]
  · intro j k _; apply hinj
    rw [map_add, map_mul, map_mul, complexFockHom_wittPlus, complexFockHom_wittPlus,
      fockCreate_anticomm, AlgHom.commutes, mul_zero, map_zero]
  · intro j k _; apply hinj
    rw [map_add, map_mul, map_mul, complexFockHom_wittMinus, complexFockHom_wittMinus,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_add,
      fockAnnihilate_anticomm, AlgHom.commutes, mul_zero, map_zero, smul_zero, smul_zero]
  · intro j k hjk; apply hinj
    rw [map_add, map_mul, map_mul, complexFockHom_wittPlus, complexFockHom_wittMinus,
      mul_smul_comm, smul_mul_assoc, ← smul_add, add_comm, hc k j, ite_eq_right (Ne.symm hjk),
      AlgHom.commutes, mul_zero, map_zero, smul_zero]

end Witt

end CliffordAnalysis
