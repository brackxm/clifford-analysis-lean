/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsPieces

/-!
# Lemma 2.6: the components of `d` and `∂_x` on a piece `ℰ^{k,j}`

[DSS92, IV.2, Lemma 2.6, p. 371]: for `w = (dx)^{k−j} ∧ w′`, `w′ ∈ ℰ^{j,j}`, `j < k`, and
`i = j − 1, j, j + 1`,

`d^{(i)}(∂_x ⌟ w) = (−m + k + j − 1)(k − j)(−1)^{k−j−1} (dx)^{k−j−1} ∧ d^{(i)} w′`,
`∂_x ⌟ (d^{(i)} w) = (−m + k + i)(k − i + 1)(−1)^{k−j} (dx)^{k−j−1} ∧ d^{(i)} w′`,

and, adding the two through Lemma 2.3 (`∂_x = d ∂_x ⌟ + ∂_x ⌟ d`), the components of the Dirac
operator, `∂_x^{(i)} w = (−1)^{k−j} κ_i (dx)^{k−j−1} ∧ d^{(i)} w′` with
`κ_{j−1} = 2(j − 1 + k − m)`, `κ_j = 2k − m`, `κ_{j+1} = 2(k − j)`.

* `formDeriv_zsmul_dxWedge_iterate_eq_sum` — `d((dx)^s p)` as a sum of pieces.
* `formDerivComp_dxWedge_iterate` — `d^{(l)}((dx)^s p) = (−1)^s (dx)^s d^{(l)} p`.
* `formDerivComp_diracContract_dxWedge_iterate` — **Lemma 2.6, first relation**.
* `diracContract_formDerivComp_dxWedge_iterate` — **Lemma 2.6, second relation**.
* `formDiracComp_dxWedge_iterate` — **Lemma 2.6, the components `∂_x^{(i)}`**, with the coefficient
  `κ_i = dxWedgeFormDiracCoeff m j k i` of Theorem 2.7.
* `formDiracComp_dxWedge_ne_printed` — **the printed `κ_{j−1}` fails** for `k = j + 1`, `2j ≠ m`,
  whenever `(∂_x ⌟)² d p ≠ 0` (`diracContract_diracContract_formDeriv_eq_zero`); a smooth witness on
  `ℝ³` is `exists_formDiracComp_dxWedge_ne_printed` in `Smooth/SpinorForms/SpinorFormsSmooth.lean`.

## Deviations from the source

`k = j + r + 1`, so `j < k` by construction; the condition `j ≤ m − k` is not needed. The
statements hold for every `i`, both sides vanishing off `j − 1, j, j + 1`; for `j = 0` the index
`j − 1` is read in `ℕ`, as in `SpinorFormsPieces.lean`. The source prints `κ_{j−1} = j − 1 + k − m`;
the sum of the two relations gives `2(j − 1 + k − m)`, the coefficient of the source's own
Theorem 2.7 (`dxWedge_formDirac_eq_sum`), which follows from Lemma 2.6 by multiplying with `dx`.
The library had derived Theorem 2.7 without Lemma 2.6.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]
variable (D : Fin m → S →ₗ[EuclideanCliffordAlgebra m] S)

/-- The decomposition of `d ((dx)^s p)` into pieces: for `d p = ∑_{l} (dx)^{j+1−l} q_l`,
`d (z (dx)^s p) = ∑_l (dx)^{j+s+1−l} (z (−1)^s q_l)`. -/
theorem formDeriv_zsmul_dxWedge_iterate_eq_sum {j : ℕ} {L : Finset ℕ}
    {q : ℕ → Finset (Fin m) → S} {p : Finset (Fin m) → S}
    (hq : ∀ l ∈ L, l ≤ j + 1 ∧ IsPrimitiveForm l (q l))
    (hdp : formDeriv D p = ∑ l ∈ L, dxWedge^[j + 1 - l] (q l)) (z : ℤ) (s : ℕ) :
    formDeriv D (z • dxWedge^[s] p) =
      ∑ l ∈ L, dxWedge^[j + s + 1 - l] ((z * (-1) ^ s) • q l) := by
  rw [formDeriv_zsmul, formDeriv_dxWedge_iterate, hdp, dxWedge_iterate_sum, smul_sum, smul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [← Function.iterate_add_apply, show s + (j + 1 - l) = j + s + 1 - l by
    have := (hq l hl).1; omega, dxWedge_iterate_zsmul, smul_smul]

/-- **`d^{(l)}` passes `(dx)^s` with the sign `(−1)^s`**: for a primitive `j`-form `p`,
`d^{(l)}((dx)^s p) = (−1)^s (dx)^s d^{(l)} p`. -/
theorem formDerivComp_dxWedge_iterate {j : ℕ} {p : Finset (Fin m) → S} (hp : IsPrimitiveForm j p)
    (s l : ℕ) :
    formDerivComp D (j + s) l (dxWedge^[s] p) =
      ((-1 : ℤ) ^ s) • dxWedge^[s] (formDerivComp D j l p) := by
  obtain ⟨q, hq, hdp⟩ := isPieceSum_formDeriv_primitive D hp
  have h1 := formDeriv_zsmul_dxWedge_iterate_eq_sum D (fun l hl => ⟨(hq l hl).1, (hq l hl).2⟩)
    hdp 1 s
  rw [one_smul, one_mul] at h1
  rw [formDerivComp, h1, formDerivComp, hdp,
    formPieceProj_of_eq_sum (k := j + s + 1)
      (fun l hl => ⟨by have := (hq l hl).1; omega, (hq l hl).2.zsmul _⟩),
    formPieceProj_of_eq_sum (k := j + 1) (fun l hl => ⟨(hq l hl).1, (hq l hl).2⟩)]
  split_ifs with hl
  · rw [dxWedge_iterate_zsmul, ← Function.iterate_add_apply,
      show s + (j + 1 - l) = j + s + 1 - l by have := (hq l hl).1; omega]
  · rw [dxWedge_iterate_zero, smul_zero]

/-- **Lemma 2.6, first relation** ([DSS92, IV.2, Lemma 2.6, p. 371]): for `w = (dx)^{k−j} p`,
`p ∈ ℰ^{j,j}`, `k = j + r + 1`,
`d^{(i)}(∂_x ⌟ w) = (−m + k + j − 1)(k − j)(−1)^{k−j−1} (dx)^{k−j−1} ∧ d^{(i)} p`. -/
theorem formDerivComp_diracContract_dxWedge_iterate {j : ℕ} {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm j p) (r i : ℕ) :
    formDerivComp D (j + r) i (diracContract (dxWedge^[r + 1] p)) =
      (((r : ℤ) + 1) * (2 * j - m + r) * (-1) ^ r) • dxWedge^[r] (formDerivComp D j i p) := by
  obtain ⟨q, hq, hdp⟩ := isPieceSum_formDeriv_primitive D hp
  have hc : diracContract (dxWedge^[r + 1] p) =
      (((r : ℤ) + 1) * (2 * j - m + r)) • dxWedge^[r] p := by
    rw [diracContract_dxWedge_iterate hp.1 r, hp.2, dxWedge_iterate_zero, zero_add]
  rw [formDerivComp, hc, formDeriv_zsmul_dxWedge_iterate_eq_sum D
      (fun l hl => ⟨(hq l hl).1, (hq l hl).2⟩) hdp,
    formPieceProj_of_eq_sum (k := j + r + 1)
      (fun l hl => ⟨by have := (hq l hl).1; omega, (hq l hl).2.zsmul _⟩),
    formDerivComp, hdp,
    formPieceProj_of_eq_sum (k := j + 1) (fun l hl => ⟨(hq l hl).1, (hq l hl).2⟩)]
  split_ifs with hl
  · rw [dxWedge_iterate_zsmul, ← Function.iterate_add_apply,
      show r + (j + 1 - i) = j + r + 1 - i by have := (hq i hl).1; omega]
  · rw [dxWedge_iterate_zero, smul_zero]

/-- **Lemma 2.6, second relation** ([DSS92, IV.2, Lemma 2.6, p. 371]): for `w = (dx)^{k−j} p`,
`p ∈ ℰ^{j,j}`, `k = j + r + 1`,
`∂_x ⌟ (d^{(i)} w) = (−m + k + i)(k − i + 1)(−1)^{k−j} (dx)^{k−j−1} ∧ d^{(i)} p`. -/
theorem diracContract_formDerivComp_dxWedge_iterate {j : ℕ} {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm j p) (r i : ℕ) :
    diracContract (formDerivComp D (j + (r + 1)) i (dxWedge^[r + 1] p)) =
      ((-(m : ℤ) + (j + r + 1) + i) * ((j + r + 1 : ℤ) - i + 1) * (-1) ^ (r + 1)) •
        dxWedge^[r] (formDerivComp D j i p) := by
  obtain ⟨q, hq, hdp⟩ := isPieceSum_formDeriv_primitive D hp
  have hcomp : formDerivComp D j i p = if i ∈ Icc (j - 1) (j + 1) then
      dxWedge^[j + 1 - i] (q i) else 0 := by
    rw [formDerivComp, hdp,
      formPieceProj_of_eq_sum (k := j + 1) (fun l hl => ⟨(hq l hl).1, (hq l hl).2⟩)]
  rw [formDerivComp_dxWedge_iterate D hp, diracContract_zsmul, hcomp]
  split_ifs with hl
  · have hi := (hq i hl).1
    rw [← Function.iterate_add_apply, show r + 1 + (j + 1 - i) = (j + r + 1 - i) + 1 by omega,
      diracContract_dxWedge_iterate (hq i hl).2.1 (j + r + 1 - i), (hq i hl).2.2,
      dxWedge_iterate_zero, zero_add, smul_smul, ← Function.iterate_add_apply,
      show r + (j + 1 - i) = j + r + 1 - i by omega]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · simp [dxWedge_iterate_zero, diracContract_zero]

/-- **Lemma 2.6, the components of `∂_x`** ([DSS92, IV.2, Lemma 2.6, p. 371]): for
`w = (dx)^{k−j} p`, `p ∈ ℰ^{j,j}`, `k = j + r + 1`, and every `l`,
`∂_x^{(l)} w = (−1)^{k−j} κ_l (dx)^{k−j−1} ∧ d^{(l)} p` with `κ_l = dxWedgeFormDiracCoeff`, that is
`2(j − 1 + k − m)`, `2k − m`, `2(k − j)` for `l = j − 1, j, j + 1`. The source prints the first
coefficient as `j − 1 + k − m`. -/
theorem formDiracComp_dxWedge_iterate {j : ℕ} {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm j p) (r l : ℕ) :
    formDiracComp D (j + r + 1) l (dxWedge^[r + 1] p) =
      ((-1 : ℤ) ^ (r + 1) * dxWedgeFormDiracCoeff m j (j + r + 1) l) •
        dxWedge^[r] (formDerivComp D j l p) := by
  obtain ⟨q, hq, hdp⟩ := isPieceSum_formDeriv_primitive D hp
  set L := Icc (j - 1) (j + 1)
  -- `∂_x w = d(∂_x ⌟ w) + ∂_x ⌟ d w` as a sum of pieces
  have hsum : formDirac D (dxWedge^[r + 1] p) = ∑ l ∈ L, dxWedge^[j + r + 1 - l]
      (((-1 : ℤ) ^ (r + 1) * dxWedgeFormDiracCoeff m j (j + r + 1) l) • q l) := by
    have hc : diracContract (dxWedge^[r + 1] p) =
        (((r : ℤ) + 1) * (2 * j - m + r)) • dxWedge^[r] p := by
      rw [diracContract_dxWedge_iterate hp.1 r, hp.2, dxWedge_iterate_zero, zero_add]
    have hd2 : formDeriv D (dxWedge^[r + 1] p) = ∑ l ∈ L, dxWedge^[j + (r + 1) + 1 - l]
        ((1 * (-1) ^ (r + 1)) • q l) := by
      rw [← formDeriv_zsmul_dxWedge_iterate_eq_sum D (fun l hl => ⟨(hq l hl).1, (hq l hl).2⟩)
        hdp 1 (r + 1), one_smul]
    rw [formDirac_eq_formDeriv_diracContract_add, hc,
      formDeriv_zsmul_dxWedge_iterate_eq_sum D (fun l hl => ⟨(hq l hl).1, (hq l hl).2⟩) hdp,
      hd2, diracContract_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' := (hq l hl).1
    rw [show j + (r + 1) + 1 - l = (j + r + 1 - l) + 1 by omega,
      diracContract_dxWedge_iterate ((hq l hl).2.zsmul _).1 (j + r + 1 - l),
      ((hq l hl).2.zsmul _).2, dxWedge_iterate_zero, zero_add]
    simp only [dxWedge_iterate_zsmul, smul_smul, ← add_smul]
    congr 1
    unfold dxWedgeFormDiracCoeff
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [formDiracComp, hsum,
    formPieceProj_of_eq_sum (k := j + r + 1)
      (fun l hl => ⟨by have := (hq l hl).1; omega, (hq l hl).2.zsmul _⟩),
    formDerivComp, hdp,
    formPieceProj_of_eq_sum (k := j + 1) (fun l hl => ⟨(hq l hl).1, (hq l hl).2⟩)]
  split_ifs with hl
  · rw [dxWedge_iterate_zsmul, ← Function.iterate_add_apply,
      show r + (j + 1 - l) = j + r + 1 - l by have := (hq l hl).1; omega]
  · rw [dxWedge_iterate_zero, smul_zero]

/-- If `d^{(j−1)} p = 0` for a primitive `j`-form `p`, then `(∂_x ⌟)² d p = 0`: the pieces
`dx ∧ q_j` and `q_{j+1}` of `d p` are killed by two contractions. -/
theorem diracContract_diracContract_formDeriv_eq_zero {j : ℕ} (hj : 1 ≤ j)
    {p : Finset (Fin m) → S} (hp : IsPrimitiveForm j p) (h : formDerivComp D j (j - 1) p = 0) :
    diracContract (diracContract (formDeriv D p)) = 0 := by
  obtain ⟨q, hq, hdp⟩ := isPieceSum_formDeriv_primitive D hp
  have h0 : dxWedge^[j + 1 - (j - 1)] (q (j - 1)) = 0 := by
    rw [formDerivComp, hdp, formPieceProj_of_eq_sum (k := j + 1)
      (fun l hl => ⟨(hq l hl).1, (hq l hl).2⟩)] at h
    simp only [mem_Icc, le_refl, true_and] at h
    split_ifs at h with hc
    · exact h
    · omega
  rw [hdp, diracContract_sum, diracContract_sum]
  refine sum_eq_zero fun l hl => ?_
  have hl' := mem_Icc.1 hl
  obtain ⟨-, hql, hqc⟩ := (show l ≤ j + 1 ∧ IsPrimitiveForm l (q l) from hq l hl)
  rcases (show l = j - 1 ∨ l = j ∨ l = j + 1 by omega) with e | e | e <;> rw [e] at hql hqc ⊢
  · rw [h0, diracContract_zero, diracContract_zero]
  · rw [show j + 1 - j = 0 + 1 by omega, Function.iterate_one,
      show dxWedge (q j) = dxWedge (dxWedge^[0] (q j)) from rfl,
      diracContract_dxWedge_iterate_of_primitive hql hqc 0, Function.iterate_zero, id,
      diracContract_zsmul, hqc, smul_zero]
  · rw [Nat.sub_self, Function.iterate_zero, id, hqc, diracContract_zero]

/-- **The printed `∂_x^{(j−1)}` fails** [DSS92, IV.2, Lemma 2.6, p. 371]: for `k = j + 1`,
`2j ≠ m` and a primitive `j`-form `p` with `(∂_x ⌟)² d p ≠ 0`,
`∂_x^{(j−1)}(dx ∧ p) ≠ (−1)^{k−j}(j − 1 + k − m) d^{(j−1)} p`, the coefficient printed without the
factor `2` of `formDiracComp_dxWedge_iterate`. -/
theorem formDiracComp_dxWedge_ne_printed {j : ℕ} (hj : 1 ≤ j) {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm j p) (hjm : 2 * j ≠ m)
    (hd : diracContract (diracContract (formDeriv D p)) ≠ 0) :
    formDiracComp D (j + 1) (j - 1) (dxWedge^[1] p) ≠
      ((-1 : ℤ) ^ 1 * ((j : ℤ) - 1 + (j + 1 : ℕ) - m)) • dxWedge^[0] (formDerivComp D j (j - 1) p) := by
  intro h
  have hcorr := formDiracComp_dxWedge_iterate D hp 0 (j - 1)
  rw [dxWedgeFormDiracCoeff_pred hj] at hcorr
  simp only [add_zero, zero_add, Function.iterate_one, Function.iterate_zero, id] at hcorr h
  rw [hcorr, ← sub_eq_zero, ← sub_smul] at h
  have hz : ((-1 : ℤ) ^ 1 * (2 * ((j : ℤ) - 1 + (j + 1 : ℕ) - m)) -
      (-1) ^ 1 * ((j : ℤ) - 1 + (j + 1 : ℕ) - m)) = -((j : ℤ) - 1 + (j + 1 : ℕ) - m) := by ring
  rw [hz, neg_smul, neg_eq_zero] at h
  have hne : ((j : ℤ) - 1 + (j + 1 : ℕ) - m) ≠ 0 := by
    push_cast
    omega
  exact hd (diracContract_diracContract_formDeriv_eq_zero D hj hp
    (eq_zero_of_zsmul_fun_eq_zero m hne h))

end CliffordAnalysis
