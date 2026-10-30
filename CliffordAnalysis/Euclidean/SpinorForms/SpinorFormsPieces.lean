/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsDifferential

/-!
# The pieces `ℰ^{k,j}`, the operators `d^{(j)}`, `∂_x^{(j)}`, and Theorem 2.5

[DSS92, IV.1, Theorems 1.4 and 1.6, pp. 363–366; IV.2, Definition 2.1, p. 369, Theorem 2.5,
p. 371, and Theorem 2.7, p. 372]: every `k`-form, `k ≤ m`, is uniquely
`∑_{j ≤ N} (dx)^{k−j} p_j`, `N = min(k, m − k)`, with `p_j` primitive `j`-forms; the piece
`ℰ^{k,j}` is `(dx)^{k−j} ℰ^{j,j}`, and `π^{k,j}` is the projection onto it. The operators
`d^{(j)} = π^{k+1,j} ∘ d` and `∂_x^{(j)} = π^{k,j} ∘ ∂_x` are the components of the de Rham
differential and of the Dirac operator (Definition 2.1), and on `ℰ^{k,j}` only three of them
survive (Theorem 2.5):

`d w = d^{(j−1)} w + d^{(j)} w + d^{(j+1)} w`,
`∂_x w = ∂_x^{(j−1)} w + ∂_x^{(j)} w + ∂_x^{(j+1)} w`.

* `IsFormPiece`, `IsPieceSum` — `w ∈ ℰ^{k,j}`, `w ∈ ⊕_{l ∈ L} ℰ^{k,l}`, with their closure
  under sums, integer multiples and `dx ∧ ·` (`IsPieceSum.add`, `IsPieceSum.zsmul`,
  `IsPieceSum.dxWedge_iterate`), and `isPieceSum_of_sum` to change the index set past vanishing
  terms.
* `dxWedge_iterate_primitive_eq_zero` — `(dx)^{k−j} p = 0` for a primitive `j`-form and
  `k + j > m`: the pieces `ℰ^{k,j}`, `j > m − k`, are zero.
* `exists_isPieceSum_range`, `pieceSum_range_eq_zero` — **Theorem 1.4 for every degree**: existence
  and uniqueness of the decomposition of a `k`-form, `k ≤ m`, joining the cases `2k ≤ m` and
  `2k ≥ m` of `SpinorFormsDecomposition.lean` and `SpinorFormsDuality.lean`.
* `dxWedge_iterate_eq_zero_of_diracContract_iterate` — the kernel of `(∂_x ⌟)^r`: if
  `(∂_x ⌟)^r ∑_l (dx)^{k−l} q_l = 0` then the pieces with `l + r ≤ k` vanish.
* `homogeneousPart`, `pieceFamily`, `formPieceProj` — the projections `π^{k,j}`;
  `sum_formPieceProj` (`w = ∑_j π^{k,j} w`) and `formPieceProj_of_eq_sum` (`π^{k,j}` reads off the
  piece of any decomposition).
* `formDerivComp`, `formDiracComp` — **Definition 2.1**: `d^{(j)}` and `∂_x^{(j)}`;
  `formDeriv_eq_sum_formDerivComp`, `formDirac_eq_sum_formDiracComp` — `d = ∑_j d^{(j)}`,
  `∂_x = ∑_j ∂_x^{(j)}`.
* `isPieceSum_formDeriv`, `isPieceSum_formDirac` — `d ℰ^{k,j} ⊆ ⊕_{|l − j| ≤ 1} ℰ^{k+1,l}` and
  `∂_x ℰ^{k,j} ⊆ ⊕_{|l − j| ≤ 1} ℰ^{k,l}`.
* `formDeriv_eq_sum_Icc`, `formDerivComp_eq_zero`, `formDirac_eq_sum_Icc`, `formDiracComp_eq_zero`
  — **Theorem 2.5**.
* `dxWedgeFormDiracCoeff`, `dxWedgeFormDiracCoeff_pred`, `dxWedgeFormDiracCoeff_self`,
  `dxWedgeFormDiracCoeff_succ`, `diracContract_dxWedge_iterate_primitive`,
  `dxWedge_formDirac_eq_sum`, `formDirac_dxWedge_eq_sum` — **Theorem 2.7**: for `w ∈ ℰ^{k,j}`,
  `dx ∧ ∂_x w = 2(j − 1 + k − m) d^{(j−1)} w + (2k − m) d^{(j)} w + 2(k − j) d^{(j+1)} w` and
  `∂_x (dx ∧ w) = −2(j + k − m) d^{(j−1)} w − (2k − m + 2) d^{(j)} w − 2(k − j + 1) d^{(j+1)} w`.

## Deviations from the source

The source proves Theorem 2.5 for `ℰ^{j,j}` from Lemma 2.4 and transfers it along `(dx)^{k−j}`;
for the Dirac operator the transfer is not spelled out. Here the `d`-part is Lemma 2.4 read
through Lemma 2.3 (`(∂_x ⌟)^3 d p = (∂_x ⌟)^2 ∂_x p = 0` for primitive `p`) and the kernel of
`(∂_x ⌟)^3`, and the `∂_x`-part follows by induction on `k − j` from Theorem 2.7's
`∂_x (dx ∧ w) = −2 d w − dx ∧ ∂_x w`. The index `j − 1` is read in `ℕ` (`Icc (j − 1) (j + 1)`), so
for `j = 0` the sum has the two terms `d^{(0)}`, `d^{(1)}`; the index sets of a `k`-form are capped
at `k`. The projections are defined through a chosen decomposition of the degree-`k` part. The
source derives Theorem 2.7 from Lemma 2.6; here it is proved by induction on `k − j` from
`∂_x (dx ∧ w) = −2 d w − dx ∧ ∂_x w` and Lemma 1.8, the three coefficients being one
expression `dxWedgeFormDiracCoeff` in `l` (so that for `j = 0`, where `j − 1 = j` in `ℕ`, the sum
is not doubled).

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]

/-! ### Closure properties -/

theorem isPrimitiveForm_zero (j : ℕ) : IsPrimitiveForm j (0 : Finset (Fin m) → S) :=
  ⟨fun _ _ => rfl, diracContract_zero⟩

/-- `if P then p else 0` is primitive when `p` is primitive under `P`. -/
private theorem isPrimitiveForm_ite {j : ℕ} {P : Prop} [Decidable P] {p : Finset (Fin m) → S}
    (hp : P → IsPrimitiveForm j p) : IsPrimitiveForm j (if P then p else 0) := by
  split_ifs with h
  exacts [hp h, isPrimitiveForm_zero j]

theorem IsPrimitiveForm.add {j : ℕ} {p q : Finset (Fin m) → S} (hp : IsPrimitiveForm j p)
    (hq : IsPrimitiveForm j q) : IsPrimitiveForm j (p + q) :=
  ⟨isHomogeneousForm_add hp.1 hq.1, by rw [diracContract_add, hp.2, hq.2, add_zero]⟩

theorem IsPrimitiveForm.zsmul {j : ℕ} {p : Finset (Fin m) → S} (hp : IsPrimitiveForm j p)
    (n : ℤ) : IsPrimitiveForm j (n • p) :=
  ⟨fun A hA => by rw [Pi.smul_apply, hp.1 A hA, smul_zero],
    by rw [diracContract_zsmul, hp.2, smul_zero]⟩

theorem dxWedge_iterate_add (w v : Finset (Fin m) → S) (r : ℕ) :
    dxWedge^[r] (w + v) = dxWedge^[r] w + dxWedge^[r] v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, dxWedge_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem diracContract_iterate_zero (n : ℕ) :
    diracContract^[n] (0 : Finset (Fin m) → S) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, diracContract_zero]

/-- `(dx)^{k−j} p` of a primitive `j`-form is a `k`-form. -/
theorem IsPrimitiveForm.isHomogeneousForm_dxWedge_iterate {j k : ℕ} {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm j p) (hjk : j ≤ k) : IsHomogeneousForm k (dxWedge^[k - j] p) := by
  have h := CliffordAnalysis.isHomogeneousForm_dxWedge_iterate hp.1 (k - j)
  rwa [show j + (k - j) = k by omega] at h

/-- **The pieces `ℰ^{k,j}`, `j > m − k`, vanish**: `(dx)^{k−j} p = 0` for a primitive `j`-form `p`
and `k + j > m`. -/
theorem dxWedge_iterate_primitive_eq_zero {j k : ℕ} {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm j p) (hkm : m < k + j) : dxWedge^[k - j] p = 0 := by
  by_cases hj : 2 * j ≤ m
  · rw [show k - j = (k - j - (m - 2 * j + 1)) + (m - 2 * j + 1) by omega,
      Function.iterate_add_apply, dxWedge_iterate_eq_zero_of_diracContract_eq_zero hp.1 hj hp.2,
      dxWedge_iterate_zero]
  · rw [eq_zero_of_isHomogeneousForm_of_diracContract_eq_zero (by omega) hp.1 hp.2,
      dxWedge_iterate_zero]

/-! ### Sums of pieces -/

/-- **`w ∈ ℰ^{k,j}`**: `w = (dx)^{k−j} p` with `p` a primitive `j`-form, `j ≤ k`. -/
def IsFormPiece (k j : ℕ) (w : Finset (Fin m) → S) : Prop :=
  j ≤ k ∧ ∃ p, IsPrimitiveForm j p ∧ w = dxWedge^[k - j] p

/-- **`w ∈ ⊕_{l ∈ L} ℰ^{k,l}`**: `w = ∑_{l ∈ L} (dx)^{k−l} q_l` with `q_l` primitive `l`-forms,
`l ≤ k`. -/
def IsPieceSum (k : ℕ) (L : Finset ℕ) (w : Finset (Fin m) → S) : Prop :=
  ∃ q : ℕ → Finset (Fin m) → S, (∀ l ∈ L, l ≤ k ∧ IsPrimitiveForm l (q l)) ∧
    w = ∑ l ∈ L, dxWedge^[k - l] (q l)

theorem isPieceSum_singleton_iff {k j : ℕ} {w : Finset (Fin m) → S} :
    IsPieceSum k {j} w ↔ IsFormPiece k j w := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := hq j (mem_singleton_self j)
    exact ⟨h1, q j, h2, by rw [sum_singleton]⟩
  · rintro ⟨h1, p, hp, rfl⟩
    exact ⟨fun _ => p, fun l hl => by rw [mem_singleton.1 hl]; exact ⟨h1, hp⟩,
      by rw [sum_singleton]⟩

theorem IsPieceSum.isHomogeneousForm {k : ℕ} {L : Finset ℕ} {w : Finset (Fin m) → S}
    (h : IsPieceSum k L w) : IsHomogeneousForm k w := by
  obtain ⟨q, hq, rfl⟩ := h
  exact isHomogeneousForm_sum _ fun l hl => (hq l hl).2.isHomogeneousForm_dxWedge_iterate
      (hq l hl).1

theorem isPieceSum_zero {k : ℕ} {L : Finset ℕ} (hL : ∀ l ∈ L, l ≤ k) :
    IsPieceSum k L (0 : Finset (Fin m) → S) :=
  ⟨fun _ => 0, fun l hl => ⟨hL l hl, isPrimitiveForm_zero l⟩,
    by simp only [dxWedge_iterate_zero, sum_const_zero]⟩

theorem IsPieceSum.add {k : ℕ} {L : Finset ℕ} {w v : Finset (Fin m) → S} (hw : IsPieceSum k L w)
    (hv : IsPieceSum k L v) : IsPieceSum k L (w + v) := by
  obtain ⟨q, hq, rfl⟩ := hw
  obtain ⟨q', hq', rfl⟩ := hv
  refine ⟨q + q', fun l hl => ⟨(hq l hl).1, (hq l hl).2.add (hq' l hl).2⟩, ?_⟩
  rw [← sum_add_distrib]
  exact sum_congr rfl fun l _ => (dxWedge_iterate_add _ _ _).symm

theorem IsPieceSum.zsmul {k : ℕ} {L : Finset ℕ} {w : Finset (Fin m) → S} (hw : IsPieceSum k L w)
    (n : ℤ) : IsPieceSum k L (n • w) := by
  obtain ⟨q, hq, rfl⟩ := hw
  refine ⟨n • q, fun l hl => ⟨(hq l hl).1, (hq l hl).2.zsmul n⟩, ?_⟩
  rw [smul_sum]
  exact sum_congr rfl fun l _ => (dxWedge_iterate_zsmul _ _ _).symm

/-- `dx ∧ ·` shifts the pieces: `(dx)^r ℰ^{k,l} ⊆ ℰ^{k+r,l}`. -/
theorem IsPieceSum.dxWedge_iterate {k : ℕ} {L : Finset ℕ} {w : Finset (Fin m) → S}
    (hw : IsPieceSum k L w) (r : ℕ) : IsPieceSum (k + r) L (dxWedge^[r] w) := by
  obtain ⟨q, hq, rfl⟩ := hw
  refine ⟨q, fun l hl => ⟨by have := (hq l hl).1; omega, (hq l hl).2⟩, ?_⟩
  rw [dxWedge_iterate_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [← Function.iterate_add_apply, show r + (k - l) = k + r - l by have := (hq l hl).1; omega]

/-- Changing the index set of a sum of pieces past vanishing terms. -/
theorem sum_dxWedge_iterate_eq_of_zero {k : ℕ} {L L' : Finset ℕ} {q : ℕ → Finset (Fin m) → S}
    (hzero : ∀ l ∈ L, l ∉ L' → dxWedge^[k - l] (q l) = 0) :
    ∑ l ∈ L, dxWedge^[k - l] (q l) =
      ∑ l ∈ L', dxWedge^[k - l] (if l ∈ L then q l else 0) := by
  have h1 : ∑ l ∈ L ∩ L', dxWedge^[k - l] (q l) = ∑ l ∈ L, dxWedge^[k - l] (q l) :=
    sum_subset inter_subset_left fun l hl hl' => hzero l hl fun h => hl' (mem_inter.2 ⟨hl, h⟩)
  have h2 : ∑ l ∈ L ∩ L', dxWedge^[k - l] (if l ∈ L then q l else 0) =
      ∑ l ∈ L', dxWedge^[k - l] (if l ∈ L then q l else 0) :=
    sum_subset inter_subset_right fun l hl hl' => by
      have h' : l ∉ L := fun h => hl' (mem_inter.2 ⟨h, hl⟩)
      simp only [h', ↓reduceIte, dxWedge_iterate_zero]
  rw [← h1, ← h2]
  exact sum_congr rfl fun l hl => by simp only [(mem_inter.1 hl).1, ↓reduceIte]

/-- A sum of pieces over `L` whose terms off `L'` vanish is a sum of pieces over `L'`. -/
theorem isPieceSum_of_sum {k : ℕ} {L L' : Finset ℕ} {q : ℕ → Finset (Fin m) → S}
    (hq : ∀ l ∈ L, IsPrimitiveForm l (q l)) (hL' : ∀ l ∈ L', l ≤ k)
    (hzero : ∀ l ∈ L, l ∉ L' → dxWedge^[k - l] (q l) = 0) :
    IsPieceSum k L' (∑ l ∈ L, dxWedge^[k - l] (q l)) := by
  exact ⟨fun l => if l ∈ L then q l else 0,
    fun l hl => ⟨hL' l hl, isPrimitiveForm_ite (hq l)⟩, sum_dxWedge_iterate_eq_of_zero hzero⟩

theorem IsPieceSum.mono {k : ℕ} {L L' : Finset ℕ} {w : Finset (Fin m) → S}
    (hw : IsPieceSum k L w) (hLL' : L ⊆ L') (hL' : ∀ l ∈ L', l ≤ k) : IsPieceSum k L' w := by
  obtain ⟨q, hq, rfl⟩ := hw
  exact isPieceSum_of_sum (fun l hl => (hq l hl).2) hL' fun l hl h => absurd (hLL' hl) h

/-! ### Theorem 1.4 in every degree -/

/-- **Theorem 1.4, existence, every degree**: a `k`-form is `∑_{j ≤ N} (dx)^{k−j} p_j`,
`N = min(k, m − k)`, with `p_j` primitive `j`-forms. -/
theorem exists_isPieceSum_range {k : ℕ} {w : Finset (Fin m) → S} (hw : IsHomogeneousForm k w) :
    ∃ q : ℕ → Finset (Fin m) → S, (∀ l ∈ range (min k (m - k) + 1),
      l ≤ k ∧ IsPrimitiveForm l (q l)) ∧
        w = ∑ l ∈ range (min k (m - k) + 1), dxWedge^[k - l] (q l) := by
  by_cases hkm : k ≤ m
  · by_cases h2 : 2 * k ≤ m
    · rw [min_eq_left (by omega)]
      obtain ⟨p, hp, hwp⟩ := exists_lefschetz_decomposition hw h2
      exact ⟨p, fun l hl => ⟨by have := mem_range.1 hl; omega,
        hp l (by have := mem_range.1 hl; omega)⟩, hwp⟩
    · rw [min_eq_right (by omega)]
      have hw' : IsHomogeneousForm (m - (m - k)) w := by rwa [Nat.sub_sub_self hkm]
      obtain ⟨p, hp, hwp⟩ := exists_lefschetz_decomposition_compl hw' (by omega)
      refine ⟨p, fun l hl => ⟨by have := mem_range.1 hl; omega,
        hp l (by have := mem_range.1 hl; omega)⟩, ?_⟩
      rw [hwp, Nat.sub_sub_self hkm]
  · rw [isHomogeneousForm_eq_zero_of_lt (by omega) hw, show min k (m - k) = 0 by omega]
    exact ⟨fun _ => 0, fun l hl => ⟨by have := mem_range.1 hl; omega, isPrimitiveForm_zero l⟩,
      by simp only [dxWedge_iterate_zero, sum_const_zero]⟩

/-- **Theorem 1.4, uniqueness, every degree**: for `k ≤ m`, `∑_{j ≤ N} (dx)^{k−j} p_j = 0` with
`p_j` primitive `j`-forms forces every `p_j = 0`. -/
theorem pieceSum_range_eq_zero {k : ℕ} (hkm : k ≤ m) {q : ℕ → Finset (Fin m) → S}
    (hq : ∀ l ≤ min k (m - k), IsPrimitiveForm l (q l))
    (h : ∑ l ∈ range (min k (m - k) + 1), dxWedge^[k - l] (q l) = 0) :
    ∀ l ≤ min k (m - k), q l = 0 := by
  by_cases h2 : 2 * k ≤ m
  · rw [min_eq_left (by omega)] at hq h ⊢
    exact lefschetz_decomposition_unique hq h2 h
  · rw [min_eq_right (by omega)] at hq h ⊢
    have h' : ∑ j ∈ range (m - k + 1), dxWedge^[m - (m - k) - j] (q j) = 0 := by
      rwa [Nat.sub_sub_self hkm]
    exact lefschetz_decomposition_compl_unique hq (by omega) h'

/-- Uniqueness over any index set inside `{0, …, N}`. -/
theorem pieceSum_eq_zero {k : ℕ} (hkm : k ≤ m) {L : Finset ℕ} (hL : ∀ l ∈ L, l ≤ min k (m - k))
    {q : ℕ → Finset (Fin m) → S} (hq : ∀ l ∈ L, IsPrimitiveForm l (q l))
    (h : ∑ l ∈ L, dxWedge^[k - l] (q l) = 0) : ∀ l ∈ L, q l = 0 := by
  have hzero : ∀ l ∈ L, l ∉ range (min k (m - k) + 1) → dxWedge^[k - l] (q l) = 0 :=
    fun l hl h' => absurd (mem_range.2 (by have := hL l hl; omega)) h'
  rw [sum_dxWedge_iterate_eq_of_zero hzero] at h
  have := pieceSum_range_eq_zero hkm (q := fun l => if l ∈ L then q l else 0)
    (fun l _ => isPrimitiveForm_ite (hq l)) h
  intro l hl
  simpa [hl] using this l (hL l hl)

/-- **The kernel of `(∂_x ⌟)^r`**: if `(∂_x ⌟)^r ∑_{l ∈ L} (dx)^{k−l} q_l = 0`, `k ≤ m`, then the
pieces with `l + r ≤ k` vanish. -/
theorem dxWedge_iterate_eq_zero_of_diracContract_iterate {k r : ℕ} (hkm : k ≤ m)
    {L : Finset ℕ} {q : ℕ → Finset (Fin m) → S} (hq : ∀ l ∈ L, l ≤ k ∧ IsPrimitiveForm l (q l))
    (h : diracContract^[r] (∑ l ∈ L, dxWedge^[k - l] (q l)) = 0) :
    ∀ l ∈ L, l + r ≤ k → dxWedge^[k - l] (q l) = 0 := by
  obtain ⟨L₂, hL₂⟩ : ∃ L₂, L₂ = L.filter (fun l => l + r ≤ k ∧ k + l ≤ m) := ⟨_, rfl⟩
  have hsub : L₂ ⊆ L := by rw [hL₂]; exact filter_subset _ _
  have hmem : ∀ l, l ∈ L₂ ↔ l ∈ L ∧ l + r ≤ k ∧ k + l ≤ m := fun l => by
    rw [hL₂, mem_filter]
  have hterm : ∀ l ∈ L, l + r ≤ k → diracContract^[r] (dxWedge^[k - l] (q l)) =
      dxWedge^[(k - r) - l] (lefschetzCoeff m l (k - r - l) r • q l) := by
    intro l hl hlr
    rw [show k - l = (k - r - l) + r by omega,
      diracContract_iterate_dxWedge_iterate_of_primitive (hq l hl).2, dxWedge_iterate_zsmul,
      show k - r - l = k - r - l from rfl]
  have hlow : ∀ l ∈ L, k < l + r → diracContract^[r] (dxWedge^[k - l] (q l)) = 0 := by
    intro l hl hlr
    have := (hq l hl).1
    have h0 := diracContract_iterate_dxWedge_iterate_of_primitive (hq l hl).2 0 (k - l)
    rw [zero_add, Function.iterate_zero, id_eq] at h0
    rw [show r = (r - (k - l) - 1 + 1) + (k - l) by omega, Function.iterate_add_apply, h0,
      Function.iterate_succ_apply, diracContract_zsmul, (hq l hl).2.2, smul_zero,
      diracContract_iterate_zero]
  have hhigh : ∀ l ∈ L, m < k + l → diracContract^[r] (dxWedge^[k - l] (q l)) = 0 := by
    intro l hl hlm
    rw [dxWedge_iterate_primitive_eq_zero (hq l hl).2 hlm, diracContract_iterate_zero]
  rw [diracContract_iterate_sum, ← sum_subset hsub (fun l hl hl₂ => by
    rw [hmem] at hl₂
    by_cases h1 : l + r ≤ k
    · exact hhigh l hl (by by_contra hc; exact hl₂ ⟨hl, h1, by omega⟩)
    · exact hlow l hl (by omega))] at h
  rw [sum_congr rfl (fun l hl => hterm l ((hmem l).1 hl).1 ((hmem l).1 hl).2.1)] at h
  have hzero := pieceSum_eq_zero (k := k - r) (by omega) (L := L₂)
    (fun l hl => by have := ((hmem l).1 hl).2; omega)
    (fun l hl => (hq l ((hmem l).1 hl).1).2.zsmul _) h
  intro l hl hlr
  by_cases hlm : k + l ≤ m
  · have hl₂ : l ∈ L₂ := (hmem l).2 ⟨hl, hlr, hlm⟩
    rw [eq_zero_of_zsmul_fun_eq_zero m (lefschetzCoeff_ne_zero (by omega)) (hzero l hl₂),
      dxWedge_iterate_zero]
  · exact dxWedge_iterate_primitive_eq_zero (hq l hl).2 (by omega)

/-! ### The projections `π^{k,j}` -/

/-- The degree-`k` part of a form. -/
def homogeneousPart (k : ℕ) (w : Finset (Fin m) → S) : Finset (Fin m) → S :=
  fun A => if A.card = k then w A else 0

omit [Module (EuclideanCliffordAlgebra m) S] in
theorem isHomogeneousForm_homogeneousPart (k : ℕ) (w : Finset (Fin m) → S) :
    IsHomogeneousForm k (homogeneousPart k w) := fun A hA => by simp only
        [homogeneousPart, hA, ↓reduceIte]

omit [Module (EuclideanCliffordAlgebra m) S] in
theorem homogeneousPart_of_isHomogeneousForm {k : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm k w) :
    homogeneousPart k w = w := by
  funext A
  by_cases hA : A.card = k
  · simp only [homogeneousPart, hA, ↓reduceIte]
  · simp only [homogeneousPart, hA, ↓reduceIte, hw A hA]

/-- The primitive forms of the chosen decomposition of the degree-`k` part of `w`. -/
noncomputable def pieceFamily (k : ℕ) (w : Finset (Fin m) → S) : ℕ → Finset (Fin m) → S :=
  Classical.choose (exists_isPieceSum_range (isHomogeneousForm_homogeneousPart k w))

theorem pieceFamily_spec (k : ℕ) (w : Finset (Fin m) → S) :
    (∀ l ∈ range (min k (m - k) + 1), l ≤ k ∧ IsPrimitiveForm l (pieceFamily k w l)) ∧
      homogeneousPart k w =
        ∑ l ∈ range (min k (m - k) + 1), dxWedge^[k - l] (pieceFamily k w l) :=
  Classical.choose_spec (exists_isPieceSum_range (isHomogeneousForm_homogeneousPart k w))

/-- **The projection `π^{k,j}` onto `ℰ^{k,j}`**, zero for `j > min(k, m − k)`. -/
noncomputable def formPieceProj (k j : ℕ) (w : Finset (Fin m) → S) : Finset (Fin m) → S :=
  if j ≤ min k (m - k) then dxWedge^[k - j] (pieceFamily k w j) else 0

theorem isFormPiece_formPieceProj (k j : ℕ) (w : Finset (Fin m) → S) (hj : j ≤ min k (m - k)) :
    IsFormPiece k j (formPieceProj k j w) := by
  have h := (pieceFamily_spec k w).1 j (mem_range.2 (by omega))
  exact ⟨h.1, pieceFamily k w j, h.2, by simp only [formPieceProj, hj, ↓reduceIte]⟩

/-- **`w = ∑_j π^{k,j} w`** for a `k`-form. -/
theorem sum_formPieceProj {k : ℕ} {w : Finset (Fin m) → S} (hw : IsHomogeneousForm k w) :
    ∑ j ∈ range (min k (m - k) + 1), formPieceProj k j w = w := by
  conv_rhs => rw [← homogeneousPart_of_isHomogeneousForm hw, (pieceFamily_spec k w).2]
  exact sum_congr rfl fun j hj => by
    have hj' : j ≤ min k (m - k) := by have := mem_range.1 hj; omega
    simp only [formPieceProj, hj', ↓reduceIte]

/-- **`π^{k,j}` reads off the pieces of any decomposition**: if `w = ∑_{l ∈ L} (dx)^{k−l} q_l`,
then `π^{k,j} w = (dx)^{k−j} q_j` for `j ∈ L` and `0` otherwise. -/
theorem formPieceProj_of_eq_sum {k : ℕ} {L : Finset ℕ} {q : ℕ → Finset (Fin m) → S}
    (hq : ∀ l ∈ L, l ≤ k ∧ IsPrimitiveForm l (q l)) (j : ℕ) :
    formPieceProj k j (∑ l ∈ L, dxWedge^[k - l] (q l)) =
      if j ∈ L then dxWedge^[k - j] (q j) else 0 := by
  set w := ∑ l ∈ L, dxWedge^[k - l] (q l) with hw
  have hspec := pieceFamily_spec k w
  by_cases hkm : k ≤ m
  · -- both decompositions over `range (min k (m - k) + 1)`
    have hzero : ∀ l ∈ L, l ∉ range (min k (m - k) + 1) → dxWedge^[k - l] (q l) = 0 :=
      fun l hl h' =>
      dxWedge_iterate_primitive_eq_zero (hq l hl).2 (by
        have := (hq l hl).1; have := mem_range.not.1 h'; omega)
    have h1 := sum_dxWedge_iterate_eq_of_zero (L' := range (min k (m - k) + 1)) hzero
    rw [← hw] at h1
    have hhom : homogeneousPart k w = w :=
      homogeneousPart_of_isHomogeneousForm (isHomogeneousForm_sum _ fun l hl =>
        (hq l hl).2.isHomogeneousForm_dxWedge_iterate (hq l hl).1)
    have hdiff : ∑ l ∈ range (min k (m - k) + 1), dxWedge^[k - l]
        ((if l ∈ L then q l else 0) + (-1 : ℤ) • pieceFamily k w l) = 0 := by
      rw [sum_congr rfl fun l _ => by rw [dxWedge_iterate_add, dxWedge_iterate_zsmul],
        sum_add_distrib, ← smul_sum, ← h1, ← hspec.2, hhom, neg_one_zsmul, add_neg_cancel]
    have heq := pieceSum_range_eq_zero hkm (fun l hl => by
      have hp := (hspec.1 l (mem_range.2 (by omega))).2
      exact (isPrimitiveForm_ite fun h => (hq l h).2).add (hp.zsmul _)) hdiff
    by_cases hjN : j ≤ min k (m - k)
    · have := heq j hjN
      rw [neg_one_zsmul, add_neg_eq_zero] at this
      simp only [formPieceProj, hjN, ↓reduceIte]
      rw [← this]
      split_ifs <;> simp [dxWedge_iterate_zero]
    · simp only [formPieceProj, hjN, ↓reduceIte]
      split_ifs with hjL
      · exact (hzero j hjL (fun h' => hjN (by have := mem_range.1 h'; omega))).symm
      · rfl
  · -- there are no `k`-forms
    have hz : ∀ v : Finset (Fin m) → S, IsHomogeneousForm k v → v = 0 :=
      fun v hv => isHomogeneousForm_eq_zero_of_lt (by omega) hv
    rw [formPieceProj]
    split_ifs with h1 h2 h2
    · rw [hz _ ((hspec.1 j (mem_range.2 (by omega))).2.isHomogeneousForm_dxWedge_iterate
          (hspec.1 j (mem_range.2 (by omega))).1),
        hz _ ((hq j h2).2.isHomogeneousForm_dxWedge_iterate (hq j h2).1)]
    · exact hz _ ((hspec.1 j (mem_range.2 (by omega))).2.isHomogeneousForm_dxWedge_iterate
          (hspec.1 j (mem_range.2 (by omega))).1)
    · exact (hz _ ((hq j h2).2.isHomogeneousForm_dxWedge_iterate (hq j h2).1)).symm
    · rfl

/-- A sum of pieces over `L` has no component off `L`, and is the sum of its components on
`L`. -/
theorem IsPieceSum.formPieceProj_eq {k : ℕ} {L : Finset ℕ} {w : Finset (Fin m) → S}
    (hw : IsPieceSum k L w) :
    (∀ j ∉ L, formPieceProj k j w = 0) ∧ w = ∑ l ∈ L, formPieceProj k l w := by
  obtain ⟨q, hq, rfl⟩ := hw
  refine ⟨fun j hj => by simp only [formPieceProj_of_eq_sum hq, hj, ↓reduceIte], ?_⟩
  symm
  exact sum_congr rfl fun l hl => by simp only [formPieceProj_of_eq_sum hq l, hl, ↓reduceIte]

/-! ### `d^{(j)}`, `∂_x^{(j)}` and Theorem 2.5 -/

variable (D : Fin m → S →ₗ[EuclideanCliffordAlgebra m] S)

/-- **`d^{(j)}`** ([DSS92, IV.2, Definition 2.1, p. 369]): `π^{k+1,j} ∘ d` on `k`-forms. -/
noncomputable def formDerivComp (k j : ℕ) (w : Finset (Fin m) → S) : Finset (Fin m) → S :=
  formPieceProj (k + 1) j (formDeriv D w)

/-- **`∂_x^{(j)}`** ([DSS92, IV.2, Definition 2.1, p. 369]): `π^{k,j} ∘ ∂_x` on `k`-forms. -/
noncomputable def formDiracComp (k j : ℕ) (w : Finset (Fin m) → S) : Finset (Fin m) → S :=
  formPieceProj k j (formDirac D w)

/-- `d = ∑_j d^{(j)}` on `k`-forms. -/
theorem formDeriv_eq_sum_formDerivComp {k : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm k w) :
    formDeriv D w = ∑ j ∈ range (min (k + 1) (m - (k + 1)) + 1), formDerivComp D k j w :=
  (sum_formPieceProj (isHomogeneousForm_formDeriv D hw)).symm

/-- `∂_x = ∑_j ∂_x^{(j)}` on `k`-forms. -/
theorem formDirac_eq_sum_formDiracComp {k : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm k w) :
    formDirac D w = ∑ j ∈ range (min k (m - k) + 1), formDiracComp D k j w :=
  (sum_formPieceProj (isHomogeneousForm_formDirac D hw)).symm

/-- `∂_x ⌟ d p = ∂_x p` and `(∂_x ⌟)^3 d p = 0` for a primitive form `p`. -/
theorem diracContract_iterate_three_formDeriv {j : ℕ} {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm j p) : diracContract^[3] (formDeriv D p) = 0 := by
  have h := formDirac_eq_formDeriv_diracContract_add D p
  rw [hp.2, formDeriv_zero, zero_add] at h
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_add_apply, Function.iterate_one, ← h,
    show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, Function.iterate_one]
  exact diracContract_diracContract_formDirac D hp.2

/-- `d ℰ^{j,j} ⊆ ℰ^{j+1,j−1} ⊕ ℰ^{j+1,j} ⊕ ℰ^{j+1,j+1}`. -/
theorem isPieceSum_formDeriv_primitive {j : ℕ} {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm j p) : IsPieceSum (j + 1) (Icc (j - 1) (j + 1)) (formDeriv D p) := by
  have hL : ∀ l ∈ Icc (j - 1) (j + 1), l ≤ j + 1 := fun l hl => (mem_Icc.1 hl).2
  by_cases hjm : j + 1 ≤ m
  · obtain ⟨q, hq, hdp⟩ := exists_isPieceSum_range (isHomogeneousForm_formDeriv D hp.1)
    have hker := dxWedge_iterate_eq_zero_of_diracContract_iterate hjm hq
      (by rw [← hdp]; exact diracContract_iterate_three_formDeriv D hp)
    rw [hdp]
    exact isPieceSum_of_sum (fun l hl => (hq l hl).2) hL fun l hl hl' => hker l hl (by
      have := (hq l hl).1
      simp only [mem_Icc, not_and_or, not_le] at hl'
      omega)
  · rw [isHomogeneousForm_eq_zero_of_lt (by omega) (isHomogeneousForm_formDeriv D hp.1)]
    exact isPieceSum_zero hL

/-- **`d ℰ^{k,j} ⊆ ℰ^{k+1,j−1} ⊕ ℰ^{k+1,j} ⊕ ℰ^{k+1,j+1}`**. -/
theorem isPieceSum_formDeriv {k j : ℕ} {w : Finset (Fin m) → S} (hw : IsFormPiece k j w) :
    IsPieceSum (k + 1) (Icc (j - 1) (j + 1)) (formDeriv D w) := by
  obtain ⟨hjk, p, hp, rfl⟩ := hw
  rw [formDeriv_dxWedge_iterate]
  have h := (isPieceSum_formDeriv_primitive D hp).dxWedge_iterate (k - j)
  rw [show j + 1 + (k - j) = k + 1 by omega] at h
  exact h.zsmul _

/-- `∂_x (dx ∧ w) = −2 d w − dx ∧ ∂_x w` (Theorem 2.7). -/
theorem formDirac_dxWedge (w : Finset (Fin m) → S) :
    formDirac D (dxWedge w) = (-2 : ℤ) • formDeriv D w + (-1 : ℤ) • dxWedge (formDirac D w) := by
  have h := two_smul_formDeriv D w
  rw [neg_one_zsmul, show (-2 : ℤ) = -(2 : ℤ) from rfl, neg_zsmul, h]
  abel

/-- **`∂_x ℰ^{k,j} ⊆ ℰ^{k,j−1} ⊕ ℰ^{k,j} ⊕ ℰ^{k,j+1}`**. -/
theorem isPieceSum_formDirac {k j : ℕ} {w : Finset (Fin m) → S} (hw : IsFormPiece k j w) :
    IsPieceSum k (Icc (j - 1) (min (j + 1) k)) (formDirac D w) := by
  obtain ⟨hjk, p, hp, rfl⟩ := hw
  obtain ⟨r, rfl⟩ : ∃ r, k = j + r := ⟨k - j, by omega⟩
  rw [show j + r - j = r by omega]
  induction r with
  | zero =>
    have hL : ∀ l ∈ Icc (j - 1) (min (j + 1) (j + 0)), l ≤ j + 0 :=
      fun l hl => by have := (mem_Icc.1 hl).2; omega
    by_cases hjm : j ≤ m
    · obtain ⟨q, hq, hdp⟩ := exists_isPieceSum_range (isHomogeneousForm_formDirac D hp.1)
      have hker := dxWedge_iterate_eq_zero_of_diracContract_iterate hjm hq (r := 2)
        (by rw [← hdp, show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply,
          Function.iterate_one]; exact diracContract_diracContract_formDirac D hp.2)
      rw [Function.iterate_zero, id_eq, hdp]
      exact isPieceSum_of_sum (fun l hl => (hq l hl).2) hL fun l hl hl' => hker l hl (by
        have := (hq l hl).1
        simp only [mem_Icc, not_and_or, not_le] at hl'
        omega)
    · rw [Function.iterate_zero, id_eq, eq_zero_of_isHomogeneousForm_of_diracContract_eq_zero
        (by omega) hp.1 hp.2]
      have h0 : formDirac D (0 : Finset (Fin m) → S) = 0 := by
        funext A; simp [formDirac, euclideanDirac_zero]
      rw [h0]
      exact isPieceSum_zero hL
  | succ r ih =>
    have hL : ∀ l ∈ Icc (j - 1) (j + 1), l ≤ j + (r + 1) :=
      fun l hl => by have := (mem_Icc.1 hl).2; omega
    rw [Function.iterate_succ_apply', formDirac_dxWedge, show min (j + 1) (j + (r + 1)) = j + 1
      by omega]
    refine IsPieceSum.add ?_ ?_
    · have h := isPieceSum_formDeriv D (k := j + r)
        ⟨by omega, p, hp, by rw [Nat.add_sub_cancel_left]⟩
      exact h.zsmul _
    · have h := (ih (by omega)).dxWedge_iterate 1
      rw [Function.iterate_one] at h
      exact (h.mono (Icc_subset_Icc le_rfl (min_le_left _ _)) hL).zsmul _

/-- **Theorem 2.5, de Rham part** ([DSS92, IV.2, Theorem 2.5, p. 371]): for `w ∈ ℰ^{k,j}`,
`d w = d^{(j−1)} w + d^{(j)} w + d^{(j+1)} w`. -/
theorem formDeriv_eq_sum_Icc {k j : ℕ} {w : Finset (Fin m) → S} (hw : IsFormPiece k j w) :
    formDeriv D w = ∑ l ∈ Icc (j - 1) (j + 1), formDerivComp D k l w :=
  (isPieceSum_formDeriv D hw).formPieceProj_eq.2

/-- **Theorem 2.5**: the other components `d^{(l)} w`, `|l − j| > 1`, vanish. -/
theorem formDerivComp_eq_zero {k j l : ℕ} {w : Finset (Fin m) → S} (hw : IsFormPiece k j w)
    (hl : l ∉ Icc (j - 1) (j + 1)) : formDerivComp D k l w = 0 :=
  (isPieceSum_formDeriv D hw).formPieceProj_eq.1 l hl

/-- **Theorem 2.5, Dirac part** ([DSS92, IV.2, Theorem 2.5, p. 371]): for `w ∈ ℰ^{k,j}`,
`∂_x w = ∂_x^{(j−1)} w + ∂_x^{(j)} w + ∂_x^{(j+1)} w`. -/
theorem formDirac_eq_sum_Icc {k j : ℕ} {w : Finset (Fin m) → S} (hw : IsFormPiece k j w) :
    formDirac D w = ∑ l ∈ Icc (j - 1) (min (j + 1) k), formDiracComp D k l w :=
  (isPieceSum_formDirac D hw).formPieceProj_eq.2

/-- **Theorem 2.5**: the other components `∂_x^{(l)} w` vanish. -/
theorem formDiracComp_eq_zero {k j l : ℕ} {w : Finset (Fin m) → S} (hw : IsFormPiece k j w)
    (hl : l ∉ Icc (j - 1) (min (j + 1) k)) : formDiracComp D k l w = 0 :=
  (isPieceSum_formDirac D hw).formPieceProj_eq.1 l hl

/-! ### Theorem 2.7 -/

/-- The coefficient `(j + 1 − l)(l + j − m) + 2(k − j)` of `d^{(l)}` in `dx ∧ ∂_x w`,
`w ∈ ℰ^{k,j}`: `2(j − 1 + k − m)`, `2k − m`, `2(k − j)` for `l = j − 1, j, j + 1`. -/
def dxWedgeFormDiracCoeff (m j k l : ℕ) : ℤ :=
  ((j : ℤ) + 1 - l) * ((l : ℤ) + j - m) + 2 * ((k : ℤ) - j)

theorem dxWedgeFormDiracCoeff_pred {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    dxWedgeFormDiracCoeff m j k (j - 1) = 2 * ((j : ℤ) - 1 + k - m) := by
  rw [dxWedgeFormDiracCoeff, Nat.cast_sub hj]
  push_cast
  ring

theorem dxWedgeFormDiracCoeff_self (j k : ℕ) : dxWedgeFormDiracCoeff m j k j = 2 * (k : ℤ) - m := by
  rw [dxWedgeFormDiracCoeff]
  ring

theorem dxWedgeFormDiracCoeff_succ (j k : ℕ) :
    dxWedgeFormDiracCoeff m j k (j + 1) = 2 * ((k : ℤ) - j) := by
  rw [dxWedgeFormDiracCoeff]
  push_cast
  ring

/-- `∂_x ⌟ (dx)^{j+1−l} q = (j + 1 − l)(l + j − m) (dx)^{j−l} q` for a primitive `l`-form `q`,
`l ≤ j + 1`. -/
theorem diracContract_dxWedge_iterate_primitive {j l : ℕ} {q : Finset (Fin m) → S}
    (hq : IsPrimitiveForm l q) (hl : l ≤ j + 1) :
    diracContract (dxWedge^[j + 1 - l] q) =
      (((j : ℤ) + 1 - l) * ((l : ℤ) + j - m)) • dxWedge^[j - l] q := by
  rcases Nat.lt_or_ge j l with h | h
  · obtain rfl : l = j + 1 := by omega
    rw [Nat.sub_self, Function.iterate_zero, id_eq, hq.2]
    push_cast
    rw [show ((j : ℤ) + 1 - (j + 1)) = 0 by ring, zero_mul, zero_smul]
  · rw [show j + 1 - l = (j - l) + 1 by omega, diracContract_dxWedge_iterate hq.1, hq.2,
      dxWedge_iterate_zero, zero_add]
    congr 1
    rw [Nat.cast_sub h]
    ring

/-- **Theorem 2.7, first relation** ([DSS92, IV.2, Theorem 2.7, p. 372]): for `w ∈ ℰ^{k,j}`,
`dx ∧ ∂_x w = 2(j − 1 + k − m) d^{(j−1)} w + (2k − m) d^{(j)} w + 2(k − j) d^{(j+1)} w`
(`dxWedgeFormDiracCoeff`). -/
theorem dxWedge_formDirac_eq_sum {k j : ℕ} {w : Finset (Fin m) → S} (hw : IsFormPiece k j w) :
    dxWedge (formDirac D w) =
      ∑ l ∈ Icc (j - 1) (j + 1), dxWedgeFormDiracCoeff m j k l • formDerivComp D k l w := by
  obtain ⟨hjk, p, hp, rfl⟩ := hw
  obtain ⟨q, hq, hdp⟩ := isPieceSum_formDeriv_primitive D hp
  set L := Icc (j - 1) (j + 1)
  obtain ⟨r, rfl⟩ : ∃ r, k = j + r := ⟨k - j, by omega⟩
  rw [show j + r - j = r by omega]
  -- `d w = (−1)^r ∑ (dx)^{j+r+1−l} q_l`
  have hdw : ∀ r : ℕ, formDeriv D (dxWedge^[r] p) =
      ((-1 : ℤ) ^ r) • ∑ l ∈ L, dxWedge^[j + r + 1 - l] (q l) := by
    intro r
    rw [formDeriv_dxWedge_iterate, hdp, dxWedge_iterate_sum]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    rw [← Function.iterate_add_apply, show r + (j + 1 - l) = j + r + 1 - l by
      have := (hq l hl).1; omega]
  -- the components `d^{(l)} w = (−1)^r (dx)^{j+r+1−l} q_l`
  have hcomp : ∀ l ∈ L, formDerivComp D (j + r) l (dxWedge^[r] p) =
      ((-1 : ℤ) ^ r) • dxWedge^[j + r + 1 - l] (q l) := by
    intro l hl
    rw [formDerivComp, hdw r, smul_sum]
    have h := formPieceProj_of_eq_sum (k := j + r + 1) (L := L)
      (q := fun l => ((-1 : ℤ) ^ r) • q l)
      (fun l hl => ⟨by have := (hq l hl).1; omega, (hq l hl).2.zsmul _⟩) l
    simp only [dxWedge_iterate_zsmul, hl, ↓reduceIte] at h
    exact h
  -- `dx ∧ ∂_x w = (−1)^r ∑ κ_l (dx)^{j+r+1−l} q_l`, by induction on `r`
  have hX : ∀ r : ℕ, dxWedge (formDirac D (dxWedge^[r] p)) =
      ((-1 : ℤ) ^ r) •
        ∑ l ∈ L, dxWedgeFormDiracCoeff m j (j + r) l • dxWedge^[j + r + 1 - l] (q l) := by
    intro r
    induction r with
    | zero =>
      have h := formDirac_eq_formDeriv_diracContract_add D p
      rw [hp.2, formDeriv_zero, zero_add] at h
      rw [Function.iterate_zero, id_eq, h, hdp, diracContract_sum, dxWedge_sum, pow_zero,
        one_smul]
      refine sum_congr rfl fun l hl => ?_
      have hl' := (hq l hl).1
      rw [diracContract_dxWedge_iterate_primitive (hq l hl).2 hl', dxWedge_zsmul,
        dxWedgeFormDiracCoeff]
      rcases Nat.lt_or_ge j l with h' | h'
      · obtain rfl : l = j + 1 := by omega
        push_cast
        simp only [add_zero, sub_self, mul_zero, zero_mul, zero_smul]
      · rw [← Function.iterate_succ_apply' dxWedge, show (j - l).succ = j + 0 + 1 - l by omega]
        push_cast
        congr 1
        ring
    | succ r ih =>
      rw [Function.iterate_succ_apply', formDirac_dxWedge, dxWedge_add, dxWedge_zsmul,
        dxWedge_zsmul, hdw r, ih, dxWedge_zsmul, dxWedge_zsmul, dxWedge_sum, dxWedge_sum,
        smul_sum, smul_sum, smul_sum, smul_sum, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hl' := (hq l hl).1
      rw [dxWedge_zsmul, ← Function.iterate_succ_apply' dxWedge,
        show (j + r + 1 - l).succ = j + (r + 1) + 1 - l by omega]
      unfold dxWedgeFormDiracCoeff
      push_cast
      module
  rw [hX r, smul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [hcomp l hl, smul_comm]

/-- **Theorem 2.7, second relation** ([DSS92, IV.2, Theorem 2.7, p. 372]): for `w ∈ ℰ^{k,j}`,
`∂_x (dx ∧ w) = −2(j + k − m) d^{(j−1)} w − (2k − m + 2) d^{(j)} w − 2(k − j + 1) d^{(j+1)} w`,
the coefficients being `−2 − dxWedgeFormDiracCoeff`. -/
theorem formDirac_dxWedge_eq_sum {k j : ℕ} {w : Finset (Fin m) → S} (hw : IsFormPiece k j w) :
    formDirac D (dxWedge w) =
      ∑ l ∈ Icc (j - 1) (j + 1), (-2 - dxWedgeFormDiracCoeff m j k l) • formDerivComp D k l w := by
  rw [formDirac_dxWedge, dxWedge_formDirac_eq_sum D hw, formDeriv_eq_sum_Icc D hw, smul_sum,
    smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [smul_smul, ← add_smul]
  congr 1
  ring

end CliffordAnalysis
