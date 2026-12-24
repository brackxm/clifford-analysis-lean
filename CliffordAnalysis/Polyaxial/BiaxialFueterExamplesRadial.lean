/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.BiaxialFueterHomogeneous
public import ClassicalAnalysis.Calculus.QuadrantLaurent

/-!
# The planar functions of [PSS17]'s worked examples in closed form

The planar functions of [PSS17]'s six worked examples, p. 9: for
`w = z̄⁵, z̄⁸, z̄¹⁰, i z̄⁶, z̄⁹, z̄¹¹` and the Fischer terms `(n₁, n₂)` of the homogeneous
factors, the functions

`(E₁)^{K₁} (E₂)^{K₂} Δ₂^{n₁+n₂} Re / Im (w(t₁ + i t₂) c(n₁, n₂) t₁^{n₁} t₂^{n₂})`

(`biaxialTermRe`, `biaxialTermIm`, `c = biaxialPowCoeff`, `Eⱼ` one of `invCoordDeriv j`,
`derivInvCoord j`) of the biaxial Fueter construction (`Polyaxial/BiaxialFueterHomogeneous.lean`),
evaluated in closed form on the open quadrant `t₁, t₂ > 0`: 52 explicit rational functions.

Each is computed through `Calculus/QuadrantLaurent.lean`: the real and imaginary parts of
`c t₁^{n₁} t₂^{n₂} (t₁ − i t₂)ⁿ` are Laurent polynomials (`biaxialTermRe_eqOn`,
`biaxialTermIm_eqOn`), the operators act on them by list operations, and the resulting list,
with like terms collected, is computed by `decide +kernel`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Complex ClassicalAnalysis ClassicalAnalysis.QuadrantLaurent

namespace CliffordAnalysis

/-- `Re (w(t₁ + it₂) c t₁^a t₂^b)` as a Laurent polynomial when `w(z) c = z̄ⁿ (p + iq)`. -/
private theorem biaxialTermRe_eqOn {w : ℂ → ℂ} {c : ℂ} (n : ℕ) (p q : ℤ)
    (hw : ∀ z, w z * c = starRingEnd ℂ z ^ n * ((p : ℂ) + (q : ℂ) * I)) (a b : ℕ) :
    EqOn (biaxialTermRe w c a b) (eval (mulConj^[n] ([(p, a, b)], [(q, a, b)])).1)
      quadrant := fun t ht => by
  rw [biaxialTermRe, hw, show starRingEnd ℂ (planeToC t) ^ n * ((p : ℂ) + (q : ℂ) * I) *
    ((t 0 : ℂ) ^ a * (t 1 : ℂ) ^ b) = ((p : ℂ) + (q : ℂ) * I) * ((t 0 : ℂ) ^ a * (t 1 : ℂ) ^ b) *
    starRingEnd ℂ (planeToC t) ^ n by ring]
  apply re_mul_conj_pow _ _ ht <;> simp [mono, ← ofReal_pow] <;> ring

/-- `Im (w(t₁ + it₂) c t₁^a t₂^b)` as a Laurent polynomial when `w(z) c = z̄ⁿ (p + iq)`. -/
private theorem biaxialTermIm_eqOn {w : ℂ → ℂ} {c : ℂ} (n : ℕ) (p q : ℤ)
    (hw : ∀ z, w z * c = starRingEnd ℂ z ^ n * ((p : ℂ) + (q : ℂ) * I)) (a b : ℕ) :
    EqOn (biaxialTermIm w c a b) (eval (mulConj^[n] ([(p, a, b)], [(q, a, b)])).2)
      quadrant := fun t ht => by
  rw [biaxialTermIm, hw, show starRingEnd ℂ (planeToC t) ^ n * ((p : ℂ) + (q : ℂ) * I) *
    ((t 0 : ℂ) ^ a * (t 1 : ℂ) ^ b) = ((p : ℂ) + (q : ℂ) * I) * ((t 0 : ℂ) ^ a * (t 1 : ℂ) ^ b) *
    starRingEnd ℂ (planeToC t) ^ n by ring]
  apply im_mul_conj_pow _ _ ht <;> simp [mono, ← ofReal_pow] <;> ring

/-! ### `w = z̄⁵` -/

theorem conjPow5_plus_00_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((invCoordDeriv 1)^[2] (planarLaplacian^[0]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 5) (biaxialPowCoeff 0 0) 0 0))) s =
      -40 / (s 0 ^ 3) := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermRe_eqOn 5 1 0
      (fun _ => by simp [biaxialPowCoeff]) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-40, -3, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow5_plus_00_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((derivInvCoord 1)^[2] (planarLaplacian^[0]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 5) (biaxialPowCoeff 0 0) 0 0))) s =
      -24 * s 1 / (s 0 ^ 4) := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermIm_eqOn 5 1 0
      (fun _ => by simp [biaxialPowCoeff]) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-24, -4, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow5_plus_01_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((invCoordDeriv 1)^[1] (planarLaplacian^[1]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 5) (biaxialPowCoeff 0 1) 0 1))) s =
      120 / (s 0 ^ 2) + 120 * s 1 ^ 2 / (s 0 ^ 4) := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 5 0 1
      (fun _ => by simp [biaxialPowCoeff]) 0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(120, -4, 2), (120, -2, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow5_plus_01_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((derivInvCoord 1)^[1] (planarLaplacian^[1]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 5) (biaxialPowCoeff 0 1) 0 1))) s =
      -80 * s 1 / (s 0 ^ 3) := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 5 0 1
      (fun _ => by simp [biaxialPowCoeff]) 0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-80, -3, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow5_plus_10_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((invCoordDeriv 1)^[2] (planarLaplacian^[1]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 5) (biaxialPowCoeff 1 0) 1 0))) s =
      -80 / (s 0 ^ 2) := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 5 1 0
      (fun _ => by simp [biaxialPowCoeff]) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-80, -2, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow5_plus_10_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((derivInvCoord 1)^[2] (planarLaplacian^[1]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 5) (biaxialPowCoeff 1 0) 1 0))) s =
      0 := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 5 1 0
      (fun _ => by simp [biaxialPowCoeff]) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := []) (by decide +kernel)).trans ?_)
  rfl

theorem conjPow5_plus_11_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((invCoordDeriv 1)^[1] (planarLaplacian^[2]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 5) (biaxialPowCoeff 1 1) 1 1))) s =
      -960 / (s 0) := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermRe_eqOn 5 0 1
      (fun _ => by simp [biaxialPowCoeff]) 1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-960, -1, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow5_plus_11_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((derivInvCoord 1)^[1] (planarLaplacian^[2]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 5) (biaxialPowCoeff 1 1) 1 1))) s =
      -320 * s 1 / (s 0 ^ 2) := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermIm_eqOn 5 0 1
      (fun _ => by simp [biaxialPowCoeff]) 1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-320, -2, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

/-! ### `w = z̄⁸` -/

theorem conjPow8_plus_00_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((invCoordDeriv 1)^[2] (planarLaplacian^[0]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 8) (biaxialPowCoeff 0 0) 0 0))) s =
      4480 := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermRe_eqOn 8 1 0
      (fun _ => by simp [biaxialPowCoeff]) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(4480, 0, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow8_plus_00_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((derivInvCoord 1)^[2] (planarLaplacian^[0]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 8) (biaxialPowCoeff 0 0) 0 0))) s =
      0 := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermIm_eqOn 8 1 0
      (fun _ => by simp [biaxialPowCoeff]) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := []) (by decide +kernel)).trans ?_)
  rfl

theorem conjPow8_plus_01_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((invCoordDeriv 1)^[1] (planarLaplacian^[1]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 8) (biaxialPowCoeff 0 1) 0 1))) s =
      -5376 * s 0 := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 8 0 1
      (fun _ => by simp [biaxialPowCoeff]) 0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-5376, 1, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow8_plus_01_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((derivInvCoord 1)^[1] (planarLaplacian^[1]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 8) (biaxialPowCoeff 0 1) 0 1))) s =
      8960 * s 1 := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 8 0 1
      (fun _ => by simp [biaxialPowCoeff]) 0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(8960, 0, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow8_plus_10_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((invCoordDeriv 1)^[2] (planarLaplacian^[1]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 8) (biaxialPowCoeff 1 0) 1 0))) s =
      8960 * s 0 := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 8 1 0
      (fun _ => by simp [biaxialPowCoeff]) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(8960, 1, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow8_plus_10_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((derivInvCoord 1)^[2] (planarLaplacian^[1]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 8) (biaxialPowCoeff 1 0) 1 0))) s =
      -5376 * s 1 := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 8 1 0
      (fun _ => by simp [biaxialPowCoeff]) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-5376, 0, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow8_plus_11_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((invCoordDeriv 1)^[1] (planarLaplacian^[2]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 8) (biaxialPowCoeff 1 1) 1 1))) s =
      -53760 * s 0 ^ 2 + 53760 * s 1 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermRe_eqOn 8 0 1
      (fun _ => by simp [biaxialPowCoeff]) 1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-53760, 2, 0), (53760, 0, 2)]) (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow8_plus_11_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((derivInvCoord 1)^[1] (planarLaplacian^[2]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 8) (biaxialPowCoeff 1 1) 1 1))) s =
      35840 * s 1 * s 0 := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermIm_eqOn 8 0 1
      (fun _ => by simp [biaxialPowCoeff]) 1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(35840, 1, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

/-! ### `w = z̄¹⁰` -/

theorem conjPow10_plus_00_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((invCoordDeriv 1)^[2] (planarLaplacian^[0]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 10) (biaxialPowCoeff 0 0) 0 0))) s =
      -40320 * s 1 ^ 2 + 40320 * s 0 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermRe_eqOn 10 1 0
      (fun _ => by simp [biaxialPowCoeff]) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(40320, 2, 0), (-40320, 0, 2)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow10_plus_00_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((derivInvCoord 1)^[2] (planarLaplacian^[0]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 10) (biaxialPowCoeff 0 0) 0 0))) s =
      -16128 * s 1 * s 0 := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermIm_eqOn 10 1 0
      (fun _ => by simp [biaxialPowCoeff]) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-16128, 1, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow10_plus_01_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((invCoordDeriv 1)^[1] (planarLaplacian^[1]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 10) (biaxialPowCoeff 0 1) 0 1))) s =
      -34560 * s 0 ^ 3 + 80640 * s 0 * s 1 ^ 2 := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 10 0 1
      (fun _ => by simp [biaxialPowCoeff]) 0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(80640, 1, 2), (-34560, 3, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow10_plus_01_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((derivInvCoord 1)^[1] (planarLaplacian^[1]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 10) (biaxialPowCoeff 0 1) 0 1))) s =
      -80640 * s 1 ^ 3 + 80640 * s 1 * s 0 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 10 0 1
      (fun _ => by simp [biaxialPowCoeff]) 0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(80640, 2, 1), (-80640, 0, 3)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow10_plus_10_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((invCoordDeriv 1)^[2] (planarLaplacian^[1]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 10) (biaxialPowCoeff 1 0) 1 0))) s =
      80640 * s 0 ^ 3 - 80640 * s 0 * s 1 ^ 2 := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 10 1 0
      (fun _ => by simp [biaxialPowCoeff]) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(80640, 3, 0), (-80640, 1, 2)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow10_plus_10_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((derivInvCoord 1)^[2] (planarLaplacian^[1]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 10) (biaxialPowCoeff 1 0) 1 0))) s =
      34560 * s 1 ^ 3 - 80640 * s 1 * s 0 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 10 1 0
      (fun _ => by simp [biaxialPowCoeff]) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(34560, 0, 3), (-80640, 2, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow10_plus_11_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((invCoordDeriv 1)^[1] (planarLaplacian^[2]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 10) (biaxialPowCoeff 1 1) 1 1))) s =
      -241920 * s 1 ^ 4 - 241920 * s 0 ^ 4 + 806400 * s 1 ^ 2 * s 0 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermRe_eqOn 10 0 1
      (fun _ => by simp [biaxialPowCoeff]) 1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-241920, 0, 4), (806400, 2, 2), (-241920, 4, 0)])
      (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow10_plus_11_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((derivInvCoord 1)^[1] (planarLaplacian^[2]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 10) (biaxialPowCoeff 1 1) 1 1))) s =
      -322560 * s 0 * s 1 ^ 3 + 322560 * s 1 * s 0 ^ 3 := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermIm_eqOn 10 0 1
      (fun _ => by simp [biaxialPowCoeff]) 1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(322560, 3, 1), (-322560, 1, 3)])
      (by decide +kernel)).trans ?_)
  simp [mono]
  ring

/-! ### `w = i z̄⁶` -/

theorem iConjPow6_minus_00_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((invCoordDeriv 1)^[2] (planarLaplacian^[0]
      (biaxialTermRe (fun z => I * starRingEnd ℂ z ^ 6) (biaxialPowCoeff 1 0) 0 0))) s =
      -48 * s 0 / (s 1 ^ 3) := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermRe_eqOn 6 0 1
      (fun _ => by simp [biaxialPowCoeff]; ring) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-48, 1, -3)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem iConjPow6_minus_00_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((derivInvCoord 1)^[2] (planarLaplacian^[0]
      (biaxialTermIm (fun z => I * starRingEnd ℂ z ^ 6) (biaxialPowCoeff 1 0) 0 0))) s =
      120 / (s 1 ^ 2) + 72 * s 0 ^ 2 / (s 1 ^ 4) := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermIm_eqOn 6 0 1
      (fun _ => by simp [biaxialPowCoeff]; ring) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(72, 2, -4), (120, 0, -2)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem iConjPow6_minus_01_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((invCoordDeriv 1)^[1] (planarLaplacian^[1]
      (biaxialTermRe (fun z => I * starRingEnd ℂ z ^ 6) (biaxialPowCoeff 1 1) 0 1))) s =
      480 / (s 1) := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 6 (-1) 0
      (fun z => by simp [biaxialPowCoeff]; linear_combination starRingEnd ℂ z ^ 6 * I_sq)
      0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(480, 0, -1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem iConjPow6_minus_01_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((derivInvCoord 1)^[1] (planarLaplacian^[1]
      (biaxialTermIm (fun z => I * starRingEnd ℂ z ^ 6) (biaxialPowCoeff 1 1) 0 1))) s =
      -96 * s 0 / (s 1 ^ 2) := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 6 (-1) 0
      (fun z => by simp [biaxialPowCoeff]; linear_combination starRingEnd ℂ z ^ 6 * I_sq)
      0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-96, 1, -2)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem iConjPow6_minus_10_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((invCoordDeriv 1)^[2] (planarLaplacian^[1]
      (biaxialTermRe (fun z => I * starRingEnd ℂ z ^ 6) (biaxialPowCoeff 2 0) 1 0))) s =
      720 / (s 1) + 240 * s 0 ^ 2 / (s 1 ^ 3) := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 6 0 (-1)
      (fun _ => by simp [biaxialPowCoeff]; ring) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(720, 0, -1), (240, 2, -3)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem iConjPow6_minus_10_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((derivInvCoord 1)^[2] (planarLaplacian^[1]
      (biaxialTermIm (fun z => I * starRingEnd ℂ z ^ 6) (biaxialPowCoeff 2 0) 1 0))) s =
      -240 * s 0 / (s 1 ^ 2) - 144 * s 0 ^ 3 / (s 1 ^ 4) := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 6 0 (-1)
      (fun _ => by simp [biaxialPowCoeff]; ring) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-144, 3, -4), (-240, 1, -2)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem iConjPow6_minus_11_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((invCoordDeriv 1)^[1] (planarLaplacian^[2]
      (biaxialTermRe (fun z => I * starRingEnd ℂ z ^ 6) (biaxialPowCoeff 2 1) 1 1))) s =
      -1920 * s 0 / (s 1) := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermRe_eqOn 6 1 0
      (fun z => by simp [biaxialPowCoeff]; linear_combination -starRingEnd ℂ z ^ 6 * I_sq)
      1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-1920, 1, -1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem iConjPow6_minus_11_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((derivInvCoord 1)^[1] (planarLaplacian^[2]
      (biaxialTermIm (fun z => I * starRingEnd ℂ z ^ 6) (biaxialPowCoeff 2 1) 1 1))) s =
      2880 + 960 * s 0 ^ 2 / (s 1 ^ 2) := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermIm_eqOn 6 1 0
      (fun z => by simp [biaxialPowCoeff]; linear_combination -starRingEnd ℂ z ^ 6 * I_sq)
      1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(2880, 0, 0), (960, 2, -2)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

/-! ### `w = z̄⁹` -/

theorem conjPow9_minus_00_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((invCoordDeriv 1)^[2] (planarLaplacian^[0]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 9) (biaxialPowCoeff 1 0) 0 0))) s =
      8064 * s 0 := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermRe_eqOn 9 1 0
      (fun _ => by simp [biaxialPowCoeff]) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(8064, 1, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow9_minus_00_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((derivInvCoord 1)^[2] (planarLaplacian^[0]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 9) (biaxialPowCoeff 1 0) 0 0))) s =
      -8064 * s 1 := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermIm_eqOn 9 1 0
      (fun _ => by simp [biaxialPowCoeff]) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-8064, 0, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow9_minus_01_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((invCoordDeriv 1)^[1] (planarLaplacian^[1]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 9) (biaxialPowCoeff 1 1) 0 1))) s =
      -24192 * s 0 ^ 2 + 40320 * s 1 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 9 0 1
      (fun _ => by simp [biaxialPowCoeff]) 0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(40320, 0, 2), (-24192, 2, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow9_minus_01_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((derivInvCoord 1)^[1] (planarLaplacian^[1]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 9) (biaxialPowCoeff 1 1) 0 1))) s =
      16128 * s 1 * s 0 := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 9 0 1
      (fun _ => by simp [biaxialPowCoeff]) 0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(16128, 1, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow9_minus_10_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((invCoordDeriv 1)^[2] (planarLaplacian^[1]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 9) (biaxialPowCoeff 2 0) 1 0))) s =
      -40320 * s 0 ^ 2 + 24192 * s 1 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 9 (-1) 0
      (fun _ => by simp [biaxialPowCoeff]) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-40320, 2, 0), (24192, 0, 2)]) (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow9_minus_10_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((derivInvCoord 1)^[2] (planarLaplacian^[1]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 9) (biaxialPowCoeff 2 0) 1 0))) s =
      16128 * s 1 * s 0 := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 9 (-1) 0
      (fun _ => by simp [biaxialPowCoeff]) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(16128, 1, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow9_minus_11_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((invCoordDeriv 1)^[1] (planarLaplacian^[2]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 9) (biaxialPowCoeff 2 1) 1 1))) s =
      96768 * s 0 ^ 3 - 161280 * s 0 * s 1 ^ 2 := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermRe_eqOn 9 0 (-1)
      (fun _ => by simp [biaxialPowCoeff]) 1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-161280, 1, 2), (96768, 3, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow9_minus_11_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((derivInvCoord 1)^[1] (planarLaplacian^[2]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 9) (biaxialPowCoeff 2 1) 1 1))) s =
      96768 * s 1 ^ 3 - 161280 * s 1 * s 0 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermIm_eqOn 9 0 (-1)
      (fun _ => by simp [biaxialPowCoeff]) 1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-161280, 2, 1), (96768, 0, 3)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

/-! ### `w = z̄¹¹` -/

theorem conjPow11_minus_00_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[3] ((invCoordDeriv 1)^[2] (planarLaplacian^[0]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 1 0) 0 0))) s =
      126720 * s 0 := by
  refine ((derivInvCoord_iterate_eqOn 0 3 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermRe_eqOn 11 1 0
      (fun _ => by simp [biaxialPowCoeff]) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(126720, 1, 0)]) (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow11_minus_00_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[3] ((derivInvCoord 1)^[2] (planarLaplacian^[0]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 1 0) 0 0))) s =
      -177408 * s 1 := by
  refine ((invCoordDeriv_iterate_eqOn 0 3 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 0 <| biaxialTermIm_eqOn 11 1 0
      (fun _ => by simp [biaxialPowCoeff]) 0 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-177408, 0, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow11_minus_01_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[3] ((invCoordDeriv 1)^[1] (planarLaplacian^[1]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 1 1) 0 1))) s =
      -380160 * s 0 ^ 2 + 887040 * s 1 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 3 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 11 0 1
      (fun _ => by simp [biaxialPowCoeff]) 0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(-380160, 2, 0), (887040, 0, 2)])
      (by decide +kernel)).trans ?_)
  simp [mono]

theorem conjPow11_minus_01_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[3] ((derivInvCoord 1)^[1] (planarLaplacian^[1]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 1 1) 0 1))) s =
      253440 * s 1 * s 0 := by
  refine ((derivInvCoord_iterate_eqOn 0 3 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 11 0 1
      (fun _ => by simp [biaxialPowCoeff]) 0 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(253440, 1, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow11_minus_10_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((invCoordDeriv 1)^[2] (planarLaplacian^[1]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 2 0) 1 0))) s =
      -887040 * s 0 ^ 2 + 887040 * s 1 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermRe_eqOn 11 (-1) 0
      (fun _ => by simp [biaxialPowCoeff]) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(887040, 0, 2), (-887040, 2, 0)])
      (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow11_minus_10_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((derivInvCoord 1)^[2] (planarLaplacian^[1]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 2 0) 1 0))) s =
      354816 * s 1 * s 0 := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 1 <| biaxialTermIm_eqOn 11 (-1) 0
      (fun _ => by simp [biaxialPowCoeff]) 1 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(354816, 1, 1)]) (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow11_minus_11_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[2] ((invCoordDeriv 1)^[1] (planarLaplacian^[2]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 2 1) 1 1))) s =
      1520640 * s 0 ^ 3 - 3548160 * s 0 * s 1 ^ 2 := by
  refine ((derivInvCoord_iterate_eqOn 0 2 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermRe_eqOn 11 0 (-1)
      (fun _ => by simp [biaxialPowCoeff]) 1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(1520640, 3, 0), (-3548160, 1, 2)])
      (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow11_minus_11_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[2] ((derivInvCoord 1)^[1] (planarLaplacian^[2]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 2 1) 1 1))) s =
      3548160 * s 1 ^ 3 - 3548160 * s 1 * s 0 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 2 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermIm_eqOn 11 0 (-1)
      (fun _ => by simp [biaxialPowCoeff]) 1 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(3548160, 0, 3), (-3548160, 2, 1)])
      (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow11_minus_20_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((invCoordDeriv 1)^[2] (planarLaplacian^[2]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 3 0) 2 0))) s =
      -3548160 * s 0 ^ 3 + 3548160 * s 0 * s 1 ^ 2 := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermRe_eqOn 11 (-1) 0
      (fun _ => by simp [biaxialPowCoeff]) 2 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(3548160, 1, 2), (-3548160, 3, 0)])
      (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow11_minus_20_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((derivInvCoord 1)^[2] (planarLaplacian^[2]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 3 0) 2 0))) s =
      -1520640 * s 1 ^ 3 + 3548160 * s 1 * s 0 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 2 <|
    planarLaplacian_iterate_eqOn 2 <| biaxialTermIm_eqOn 11 (-1) 0
      (fun _ => by simp [biaxialPowCoeff]) 2 0) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(3548160, 2, 1), (-1520640, 0, 3)])
      (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow11_minus_21_fst {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (invCoordDeriv 0)^[1] ((invCoordDeriv 1)^[1] (planarLaplacian^[3]
      (biaxialTermRe (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 3 1) 2 1))) s =
      15966720 * s 1 ^ 4 + 15966720 * s 0 ^ 4 - 53222400 * s 1 ^ 2 * s 0 ^ 2 := by
  refine ((invCoordDeriv_iterate_eqOn 0 1 <| invCoordDeriv_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 3 <| biaxialTermRe_eqOn 11 0 (-1)
      (fun _ => by simp [biaxialPowCoeff]) 2 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(15966720, 4, 0), (-53222400, 2, 2), (15966720, 0, 4)])
      (by decide +kernel)).trans ?_)
  simp [mono]
  ring

theorem conjPow11_minus_21_snd {s : Fin 2 → ℝ} (h0 : 0 < s 0) (h1 : 0 < s 1) :
    (derivInvCoord 0)^[1] ((derivInvCoord 1)^[1] (planarLaplacian^[3]
      (biaxialTermIm (fun z => starRingEnd ℂ z ^ 11) (biaxialPowCoeff 3 1) 2 1))) s =
      -21288960 * s 1 * s 0 ^ 3 + 21288960 * s 0 * s 1 ^ 3 := by
  refine ((derivInvCoord_iterate_eqOn 0 1 <| derivInvCoord_iterate_eqOn 1 1 <|
    planarLaplacian_iterate_eqOn 3 <| biaxialTermIm_eqOn 11 0 (-1)
      (fun _ => by simp [biaxialPowCoeff]) 2 1) ⟨h0.ne', h1.ne'⟩).trans
    ((eval_eq_of_normalize_eq (R := [(21288960, 1, 3), (-21288960, 3, 1)])
      (by decide +kernel)).trans ?_)
  simp [mono]
  ring

end CliffordAnalysis
