/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Discrete.ForwardBackward

/-!
# The discrete Dirac operator on `ℤᵐ`

[BDeSSV09, §§2–3]: for vectors `eⱼ⁺`, `eⱼ⁻` of a ring `A` and `A`-valued functions on the grid
`ℤᵐ` (`Fin m → ℤ`). Here:

* `discreteDirac` — **the discrete Dirac operator** `∂ = ∂⁺ + ∂⁻`, `∂⁺ = ∑ⱼ eⱼ⁺Δⱼ⁺`,
  `∂⁻ = ∑ⱼ eⱼ⁻Δⱼ⁻` (`discreteDiracFwd`, `discreteDiracBwd`), acting from the left;
  `discreteDiracRight` — `f∂`, acting from the right; `discreteDiracCheck`,
  `discreteDiracCheckRight`
  — **`∂̌ = ∑ⱼ eⱼ⁺Δⱼ⁻ + eⱼ⁻Δⱼ⁺`** from the left and the right;
* `discreteDirac_sq_general` — `∂²` for `(eⱼ^±)² = −λ`, `eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = 2λ − 1`;
  `discreteDirac_sq_delta` — `∂²[δ](−2eⱼ) = −λ`, so a support of `∂²` inside the unit cube forces
  `λ = 0`; `discreteDirac_sq` — **the factorization (2.1)**
  `∂² = (4(m − 1)g − 1)Δ* − 2g ∑_{j<k} Δ̃ⱼₖ`, and `discreteDirac_sq_zero` — `∂² = −Δ*` for `g = 0`;
* `orientedBoundary` — **the oriented boundary** `ψ_B∂̌` of `B ⊂ ℤᵐ`, `ψ_B` the characteristic
  function; `gridInterior`, `gridExterior`; `mem_support_orientedBoundary_iff` — the support of
  `ψ_B∂̌` consists of the points whose `ℤᵐ` neighbourhood meets both `B` and `co(B)`
  (for linearly independent `eⱼ^±`); `mem_gridInterior_iff`, `gridExterior_eq_gridInterior_compl`,
  `gridPartition`, `exists_mem_support_orientedBoundary_notMem`;
* `IsDiscreteMonogenicOn` — **discrete monogenicity** on `B`, `∂[f](x) = 0` for `x ∈ B`;
  `discreteDirac_affine` — on affine functions `∂` acts as `∑ⱼ eⱼ ∂ⱼ`, `eⱼ = eⱼ⁺ + eⱼ⁻`;
  `examplePolynomial`, `isDiscreteMonogenicOn_examplePolynomial` — the polynomial `p*` of
  Example 3.2, monogenic on `ℤ²`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis Function Set

namespace CliffordAnalysis

variable {m : ℕ} {A : Type*} [Ring A]

/-! ## The operators -/

/-- **The forward Dirac operator** `∂⁺[f] = ∑ⱼ eⱼ⁺Δⱼ⁺[f]` [BDeSSV09, Definition 2.4, p. 4]. -/
def discreteDiracFwd (ep : Fin m → A) (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) : A :=
  ∑ j, ep j * gridFwd j f x

/-- **The backward Dirac operator** `∂⁻[f] = ∑ⱼ eⱼ⁻Δⱼ⁻[f]` [BDeSSV09, Definition 2.4, p. 4]. -/
def discreteDiracBwd (em : Fin m → A) (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) : A :=
  ∑ j, em j * gridBwd j f x

/-- **The discrete Dirac operator** `∂ = ∂⁺ + ∂⁻` [BDeSSV09, Definition 2.4, p. 4], acting from
the left. -/
def discreteDirac (ep em : Fin m → A) (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) : A :=
  discreteDiracFwd ep f x + discreteDiracBwd em f x

/-- `f∂ = ∑ⱼ Δⱼ⁺[f]eⱼ⁺ + Δⱼ⁻[f]eⱼ⁻`, the discrete Dirac operator acting from the right
[BDeSSV09, Lemma 4.3, p. 9]. -/
def discreteDiracRight (ep em : Fin m → A) (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) : A :=
  ∑ j, (gridFwd j f x * ep j + gridBwd j f x * em j)

/-- `∂̌[f] = ∑ⱼ eⱼ⁺Δⱼ⁻[f] + eⱼ⁻Δⱼ⁺[f]` [BDeSSV09, §3, p. 5], acting from the left. -/
def discreteDiracCheck (ep em : Fin m → A) (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) : A :=
  ∑ j, (ep j * gridBwd j f x + em j * gridFwd j f x)

/-- `f∂̌ = ∑ⱼ Δⱼ⁻[f]eⱼ⁺ + Δⱼ⁺[f]eⱼ⁻` [BDeSSV09, §4, p. 8], acting from the right. -/
def discreteDiracCheckRight (ep em : Fin m → A) (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) : A :=
  ∑ j, (gridBwd j f x * ep j + gridFwd j f x * em j)

/-- `∂ = ∑ⱼ eⱼ⁺Δⱼ⁺ + eⱼ⁻Δⱼ⁻`. -/
theorem discreteDirac_apply (ep em : Fin m → A) (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDirac ep em f x = ∑ j, (ep j * gridFwd j f x + em j * gridBwd j f x) := by
  rw [discreteDirac, discreteDiracFwd, discreteDiracBwd, Finset.sum_add_distrib]

/-- `∂̌` is `∂` with `eⱼ⁺` and `eⱼ⁻` exchanged. -/
theorem discreteDiracCheck_eq_discreteDirac (ep em : Fin m → A) (f : (Fin m → ℤ) → A) :
    discreteDiracCheck ep em f = discreteDirac em ep f := by
  funext x
  rw [discreteDirac_apply, discreteDiracCheck]
  exact Finset.sum_congr rfl fun j _ => add_comm _ _

/-- `f∂` is `f∂̌` with `eⱼ⁺` and `eⱼ⁻` exchanged. -/
theorem discreteDiracRight_eq_discreteDiracCheckRight (ep em : Fin m → A)
    (f : (Fin m → ℤ) → A) : discreteDiracRight ep em f = discreteDiracCheckRight em ep f := by
  funext x
  rw [discreteDiracRight, discreteDiracCheckRight]
  exact Finset.sum_congr rfl fun j _ => add_comm _ _

/-- The products of two differences in `∂²`, `j` the outer index. -/
theorem discreteDirac_discreteDirac (ep em : Fin m → A) (f : (Fin m → ℤ) → A)
    (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x = ∑ j, ∑ k,
      (ep j * ep k * gridFwd j (gridFwd k f) x + ep j * em k * gridFwd j (gridBwd k f) x +
        em j * ep k * gridBwd j (gridFwd k f) x + em j * em k * gridBwd j (gridBwd k f) x) := by
  have hf : discreteDirac ep em f = fun y => ∑ i ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)),
      Sum.elim ep em i * Sum.elim (fun k => gridFwd k f) (fun k => gridBwd k f) i y := by
    funext y; rw [discreteDirac_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl
  rw [discreteDirac_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hf, gridFwd_sum_mul, gridBwd_sum_mul, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_add, ← mul_assoc]
  abel

/-! ## The square of the Dirac operator -/

section Square

variable {R : Type*} [CommRing R] [Algebra R A]

/-- **`∂²` for isotropic and non-isotropic vectors** [BDeSSV09, §2, pp. 3–4]: with
`(eⱼ^±)² = −λ`, `eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = 2λ − 1` and the cross relations of `g`,
`∂² = ∑ⱼ (−λ((Δⱼ⁺)² + (Δⱼ⁻)²) + (2λ − 1)Δⱼ⁺Δⱼ⁻) − 2g ∑_{j<k} (Δⱼ⁺ − Δⱼ⁻)(Δₖ⁺ − Δₖ⁻)`. -/
theorem discreteDirac_sq_general {g l : R} {ep em : Fin m → A}
    (hp : ∀ j, ep j * ep j = algebraMap R A (-l)) (hm : ∀ j, em j * em j = algebraMap R A (-l))
    (hpm : ∀ j, ep j * em j + em j * ep j = algebraMap R A (2 * l - 1))
    (hpp : ∀ j k, j ≠ k → ep j * ep k + ep k * ep j = algebraMap R A (-2 * g))
    (hmm : ∀ j k, j ≠ k → em j * em k + em k * em j = algebraMap R A (-2 * g))
    (hpmne : ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (2 * g))
    (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x =
      ∑ j, ((-l) • (gridFwd j (gridFwd j f) x + gridBwd j (gridBwd j f) x) +
        (2 * l - 1) • gridFwd j (gridBwd j f) x) +
      ∑ j, ∑ k ∈ Finset.Ioi j, (-2 * g) •
        ((gridFwd j (gridFwd k f) x - gridFwd j (gridBwd k f) x) -
          (gridBwd j (gridFwd k f) x - gridBwd j (gridBwd k f) x)) := by
  rw [discreteDirac_discreteDirac, sum_sum_eq_diag_add_lt]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    calc _ = algebraMap R A (-l) * gridFwd j (gridFwd j f) x +
          (ep j * em j + em j * ep j) * gridFwd j (gridBwd j f) x +
          algebraMap R A (-l) * gridBwd j (gridBwd j f) x := by
          rw [← gridFwd_gridBwd_comm, hp, hm]; noncomm_ring
      _ = _ := by
        rw [hpm]
        simp only [← Algebra.smul_def]
        module
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
    have hjk : j ≠ k := (Finset.mem_Ioi.1 hk).ne
    rw [gridFwd_comm k j, gridBwd_comm k j, gridFwd_gridBwd_comm k j,
      ← gridFwd_gridBwd_comm j k]
    set X1 := gridFwd j (gridFwd k f) x
    set X2 := gridFwd j (gridBwd k f) x
    set X3 := gridBwd j (gridFwd k f) x
    set X4 := gridBwd j (gridBwd k f) x
    calc _ = (ep j * ep k + ep k * ep j) * X1 + (ep j * em k + em k * ep j) * X2 +
          (em j * ep k + ep k * em j) * X3 + (em j * em k + em k * em j) * X4 := by
          noncomm_ring
      _ = _ := by
        rw [hpp j k hjk, hpmne j k hjk, add_comm (em j * ep k), hpmne k j hjk.symm,
          hmm j k hjk]
        simp only [← Algebra.smul_def]
        module

omit [Algebra R A] in
/-- `Δᵢ⁺`, `i ≠ j`, keeps vanishing on a set of values of the `j`th coordinate. -/
theorem gridFwd_vanish {F : (Fin m → ℤ) → A} {j i : Fin m} (hij : i ≠ j) {Q : ℤ → Prop}
    (hF : ∀ z, Q (z j) → F z = 0) : ∀ z, Q (z j) → gridFwd i F z = 0 := fun z hz => by
  rw [gridFwd, hF z hz, hF _ (by simpa [Pi.single_apply, hij.symm] using hz), sub_zero]

omit [Algebra R A] in
/-- `Δᵢ⁻`, `i ≠ j`, keeps vanishing on a set of values of the `j`th coordinate. -/
theorem gridBwd_vanish {F : (Fin m → ℤ) → A} {j i : Fin m} (hij : i ≠ j) {Q : ℤ → Prop}
    (hF : ∀ z, Q (z j) → F z = 0) : ∀ z, Q (z j) → gridBwd i F z = 0 := fun z hz => by
  rw [gridBwd, hF z hz, hF _ (by simpa [Pi.single_apply, hij.symm] using hz), sub_zero]

omit [Algebra R A] in
/-- A function vanishing off `xⱼ = 0` has `Δⱼ⁺` vanishing on `xⱼ = −2`. -/
theorem gridFwd_vanish_self {F : (Fin m → ℤ) → A} {j : Fin m}
    (hF : ∀ z, z j ≠ 0 → F z = 0) : ∀ z, z j = -2 → gridFwd j F z = 0 := fun z hz => by
  rw [gridFwd, hF z (by omega), hF _ (by simp [hz]), sub_zero]

omit [Algebra R A] in
/-- A function vanishing off `xⱼ = 0` has `Δⱼ⁻` vanishing on `xⱼ = −2`. -/
theorem gridBwd_vanish_self {F : (Fin m → ℤ) → A} {j : Fin m}
    (hF : ∀ z, z j ≠ 0 → F z = 0) : ∀ z, z j = -2 → gridBwd j F z = 0 := fun z hz => by
  rw [gridBwd, hF z (by omega), hF _ (by simp [hz]), sub_zero]

/-- **The isotropy condition** [BDeSSV09, §2, p. 4]: with `(eⱼ^±)² = −λ`, the square of `∂`
applied to `δ` takes the value `−λ` at `−2eⱼ`, outside the unit cube centred at the origin;
the support of `∂²` stays inside the unit cube only if `λ = 0`. -/
theorem discreteDirac_sq_delta {g l : R} {ep em : Fin m → A}
    (hp : ∀ j, ep j * ep j = algebraMap R A (-l)) (hm : ∀ j, em j * em j = algebraMap R A (-l))
    (hpm : ∀ j, ep j * em j + em j * ep j = algebraMap R A (2 * l - 1))
    (hpp : ∀ j k, j ≠ k → ep j * ep k + ep k * ep j = algebraMap R A (-2 * g))
    (hmm : ∀ j k, j ≠ k → em j * em k + em k * em j = algebraMap R A (-2 * g))
    (hpmne : ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (2 * g)) (j : Fin m) :
    discreteDirac ep em (discreteDirac ep em (Pi.single 0 1)) (-(2 • gridUnit j)) =
      algebraMap R A (-l) := by
  set δ : (Fin m → ℤ) → A := Pi.single 0 1
  set y : Fin m → ℤ := -(2 • gridUnit j)
  have hy : y j = -2 := by simp [y]
  have hδ : ∀ z : Fin m → ℤ, z j ≠ 0 → δ z = 0 := fun z hz =>
    Pi.single_eq_of_ne (fun h => hz (by rw [h]; rfl)) _
  have hne : ∀ z : Fin m → ℤ, z j = -2 → z j ≠ 0 := fun z hz => by omega
  let Q0 : ℤ → Prop := fun t => t ≠ 0
  rw [discreteDirac_sq_general hp hm hpm hpp hmm hpmne]
  have hoff : ∑ i, ∑ k ∈ Finset.Ioi i, (-2 * g) •
      ((gridFwd i (gridFwd k δ) y - gridFwd i (gridBwd k δ) y) -
        (gridBwd i (gridFwd k δ) y - gridBwd i (gridBwd k δ) y)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k hk => ?_
    have hik : i ≠ k := (Finset.mem_Ioi.1 hk).ne
    have h4 : gridFwd i (gridFwd k δ) y = 0 ∧ gridFwd i (gridBwd k δ) y = 0 ∧
        gridBwd i (gridFwd k δ) y = 0 ∧ gridBwd i (gridBwd k δ) y = 0 := by
      have hδ' : ∀ z : Fin m → ℤ, (fun t : ℤ => t ≠ 0) (z j) → δ z = 0 := hδ
      by_cases hij : i = j
      · rw [hij]
        have hk' : k ≠ j := hij ▸ hik.symm
        exact ⟨gridFwd_vanish_self (gridFwd_vanish (Q := Q0) hk' hδ') y hy,
          gridFwd_vanish_self (gridBwd_vanish (Q := Q0) hk' hδ') y hy,
          gridBwd_vanish_self (gridFwd_vanish (Q := Q0) hk' hδ') y hy,
          gridBwd_vanish_self (gridBwd_vanish (Q := Q0) hk' hδ') y hy⟩
      · by_cases hkj : k = j
        · rw [hkj]
          exact ⟨gridFwd_vanish (Q := fun t => t = -2) hij (gridFwd_vanish_self hδ) y hy,
            gridFwd_vanish (Q := fun t => t = -2) hij (gridBwd_vanish_self hδ) y hy,
            gridBwd_vanish (Q := fun t => t = -2) hij (gridFwd_vanish_self hδ) y hy,
            gridBwd_vanish (Q := fun t => t = -2) hij (gridBwd_vanish_self hδ) y hy⟩
        · exact ⟨gridFwd_vanish (Q := Q0) hij (gridFwd_vanish (Q := Q0) hkj hδ') y (hne y hy),
            gridFwd_vanish (Q := Q0) hij (gridBwd_vanish (Q := Q0) hkj hδ') y (hne y hy),
            gridBwd_vanish (Q := Q0) hij (gridFwd_vanish (Q := Q0) hkj hδ') y (hne y hy),
            gridBwd_vanish (Q := Q0) hij (gridBwd_vanish (Q := Q0) hkj hδ') y (hne y hy)⟩
    rw [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]; simp
  rw [hoff, add_zero, Finset.sum_eq_single j]
  · have e1 : gridFwd j (gridFwd j δ) y = 1 := by
      have h0 : y + gridUnit j + gridUnit j = 0 := by
        funext i
        simp only [y, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, gridUnit, Pi.single_apply,
          Pi.zero_apply]
        split_ifs <;> simp
      simp only [gridFwd]
      rw [h0, hδ (y + gridUnit j) (by simp [hy]), hδ y (by omega)]
      simp [δ]
    have e2 : gridBwd j (gridBwd j δ) y = 0 := by
      simp only [gridBwd]
      rw [hδ y (by omega), hδ (y - gridUnit j) (by simp [hy]),
        hδ (y - gridUnit j - gridUnit j) (by simp [hy])]; simp
    have e3 : gridFwd j (gridBwd j δ) y = 0 := by
      simp only [gridFwd, gridBwd]
      rw [add_sub_cancel_right, hδ y (by omega), hδ (y + gridUnit j) (by simp [hy]),
        hδ (y - gridUnit j) (by simp [hy])]
      simp
    rw [e1, e2, e3, add_zero, smul_zero, add_zero, Algebra.algebraMap_eq_smul_one]
  · intro i _ hij
    have hz : ∀ F : (Fin m → ℤ) → A, (∀ z : Fin m → ℤ, (fun t : ℤ => t ≠ 0) (z j) → F z = 0) →
        gridFwd i (gridFwd i F) y = 0 ∧ gridBwd i (gridBwd i F) y = 0 ∧
          gridFwd i (gridBwd i F) y = 0 := fun F hF =>
      ⟨gridFwd_vanish (Q := Q0) hij (gridFwd_vanish (Q := Q0) hij hF) y (hne y hy),
        gridBwd_vanish (Q := Q0) hij (gridBwd_vanish (Q := Q0) hij hF) y (hne y hy),
        gridFwd_vanish (Q := Q0) hij (gridBwd_vanish (Q := Q0) hij hF) y (hne y hy)⟩
    obtain ⟨h1, h2, h3⟩ := hz δ hδ
    rw [h1, h2, h3]; simp
  · simp

/-- **The factorization of the discrete Laplacian** [BDeSSV09, (2.1), p. 4]:
`∂² = (4(m − 1)g − 1)Δ* − 2g ∑_{j<k} Δ̃ⱼₖ`. -/
theorem discreteDirac_sq {g : R} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em)
    (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x =
      (4 * ((m : R) - 1) * g - 1) • gridStarLaplacian f x -
        (2 * g) • ∑ j, ∑ k ∈ Finset.Ioi j, gridCrossLaplacian j k f x := by
  have hp : ∀ j, ep j * ep j = algebraMap R A (-0) := fun j => by
    rw [h.ep_mul_self, neg_zero, map_zero]
  have hm : ∀ j, em j * em j = algebraMap R A (-0) := fun j => by
    rw [h.em_mul_self, neg_zero, map_zero]
  have hpm : ∀ j, ep j * em j + em j * ep j = algebraMap R A (2 * 0 - 1) := fun j => by
    rw [h.ep_em, mul_zero, zero_sub, map_neg, map_one]
  rw [discreteDirac_sq_general hp hm hpm h.ep_ep h.em_em h.ep_em_ne]
  simp only [neg_zero, zero_smul, zero_add, mul_zero, zero_sub, neg_one_smul,
    gridSecond_gridSecond]
  rw [Finset.sum_neg_distrib, ← gridStarLaplacian_eq_sum_fwd_bwd]
  have hsum : ∑ j, ∑ k ∈ Finset.Ioi j, (-2 * g) • (gridCrossLaplacian j k f x -
      2 • (gridFwd j f x - gridBwd j f x) - 2 • (gridFwd k f x - gridBwd k f x)) =
      (-2 * g) • ∑ j, ∑ k ∈ Finset.Ioi j, gridCrossLaplacian j k f x +
        (4 * g) • ((m - 1) • gridStarLaplacian f x) := by
    rw [gridStarLaplacian_eq_sum_sub, ← sum_Ioi_add_eq, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    module
  rw [hsum]
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    simp [gridStarLaplacian]
  · rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_sub hm0, Nat.cast_one]
    module

/-- **The star Laplacian for `g = 0`** [BDeSSV09, §2, p. 4]: `∂² = −Δ*`. -/
theorem discreteDirac_sq_zero {ep em : Fin m → A} (h : IsForwardBackwardBasis (0 : R) ep em)
    (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x = -gridStarLaplacian f x := by
  rw [discreteDirac_sq h]
  simp

end Square

/-! ## The oriented boundary of a bounded set -/

/-- **The oriented boundary** `ψ_B∂̌ = ∑ⱼ eⱼ⁺Δⱼ⁻[ψ_B] + eⱼ⁻Δⱼ⁺[ψ_B]` of `B ⊂ ℤᵐ`, `ψ_B` the
characteristic function [BDeSSV09, §3, p. 5]. -/
def orientedBoundary (ep em : Fin m → A) (B : Set (Fin m → ℤ)) (x : Fin m → ℤ) : A :=
  discreteDiracCheckRight ep em (B.indicator 1) x

/-- The characteristic function is the cast of the integer one. -/
theorem indicator_eq_intCast (B : Set (Fin m → ℤ)) (z : Fin m → ℤ) :
    B.indicator (1 : (Fin m → ℤ) → A) z = ((B.indicator (1 : (Fin m → ℤ) → ℤ) z : ℤ) : A) := by
  by_cases hz : z ∈ B <;> simp [hz]

/-- `Δⱼ⁻[ψ_B]` is an integer. -/
theorem gridBwd_indicator (B : Set (Fin m → ℤ)) (j : Fin m) (x : Fin m → ℤ) :
    gridBwd j (B.indicator (1 : (Fin m → ℤ) → A)) x =
      ((gridBwd j (B.indicator (1 : (Fin m → ℤ) → ℤ)) x : ℤ) : A) := by
  simp only [gridBwd, indicator_eq_intCast (A := A), Int.cast_sub]

/-- `Δⱼ⁺[ψ_B]` is an integer. -/
theorem gridFwd_indicator (B : Set (Fin m → ℤ)) (j : Fin m) (x : Fin m → ℤ) :
    gridFwd j (B.indicator (1 : (Fin m → ℤ) → A)) x =
      ((gridFwd j (B.indicator (1 : (Fin m → ℤ) → ℤ)) x : ℤ) : A) := by
  simp only [gridFwd, indicator_eq_intCast (A := A), Int.cast_sub]

/-- `ψ_B∂̌` has integer coefficients in the `eⱼ^±`. -/
theorem orientedBoundary_eq (ep em : Fin m → A) (B : Set (Fin m → ℤ)) (x : Fin m → ℤ) :
    orientedBoundary ep em B x = ∑ j,
      (gridBwd j (B.indicator (1 : (Fin m → ℤ) → ℤ)) x • ep j +
        gridFwd j (B.indicator (1 : (Fin m → ℤ) → ℤ)) x • em j) := by
  rw [orientedBoundary, discreteDiracCheckRight]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gridBwd_indicator, gridFwd_indicator, zsmul_eq_mul, zsmul_eq_mul]

/-- The left form `ψ_B∂̌ = ∑ⱼ eⱼ⁺Δⱼ⁻[ψ_B] + eⱼ⁻Δⱼ⁺[ψ_B]` of [BDeSSV09, §3, p. 5], the
characteristic function being scalar. -/
theorem orientedBoundary_eq_check (ep em : Fin m → A) (B : Set (Fin m → ℤ)) :
    orientedBoundary ep em B = discreteDiracCheck ep em (B.indicator 1) := by
  funext x
  rw [orientedBoundary, discreteDiracCheckRight, discreteDiracCheck]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gridBwd_indicator, gridFwd_indicator, (Int.cast_commute _ (ep j)).eq,
    (Int.cast_commute _ (em j)).eq]

/-- **The support of the oriented boundary** [BDeSSV09, §3, p. 5]: for linearly independent
`eⱼ^±`, `x ∈ supp(ψ_B∂̌)` iff the `ℤᵐ` neighbourhood of `x` contains points of `B` and of
`co(B) = ℤᵐ ∖ B`. -/
theorem mem_support_orientedBoundary_iff {ep em : Fin m → A}
    (hli : LinearIndependent ℤ (Sum.elim ep em)) (B : Set (Fin m → ℤ)) (x : Fin m → ℤ) :
    x ∈ support (orientedBoundary ep em B) ↔
      (gridStar x ∩ B).Nonempty ∧ (gridStar x \ B).Nonempty := by
  rw [← gridBoundaryPoint_iff (R := ℤ), mem_support, orientedBoundary_eq,
    Finset.sum_add_distrib]
  have hsum : ∑ j, gridBwd j (B.indicator (1 : (Fin m → ℤ) → ℤ)) x • ep j +
      ∑ j, gridFwd j (B.indicator (1 : (Fin m → ℤ) → ℤ)) x • em j =
      ∑ i, Sum.elim (fun j => gridBwd j (B.indicator (1 : (Fin m → ℤ) → ℤ)) x)
        (fun j => gridFwd j (B.indicator (1 : (Fin m → ℤ) → ℤ)) x) i • Sum.elim ep em i := by
    rw [Fintype.sum_sum_type]; rfl
  rw [hsum]
  constructor
  · intro hne
    by_contra hcon
    push Not at hcon
    exact hne (Finset.sum_eq_zero fun i _ => by
      rcases i with j | j <;> simp [(hcon j).1, (hcon j).2])
  · rintro ⟨j, hj⟩ h0
    have := Fintype.linearIndependent_iff.1 hli _ h0
    rcases hj with hj | hj
    · exact hj (this (Sum.inl j))
    · exact hj (this (Sum.inr j))

/-- **The interior** of `B`: the points of `B` outside `supp(ψ_B∂̌)` [BDeSSV09, §3, p. 5]. -/
def gridInterior (ep em : Fin m → A) (B : Set (Fin m → ℤ)) : Set (Fin m → ℤ) :=
  B \ support (orientedBoundary ep em B)

/-- **The exterior** of `B`: the points of `co(B)` outside `supp(ψ_B∂̌)` [BDeSSV09, §3, p. 5]. -/
def gridExterior (ep em : Fin m → A) (B : Set (Fin m → ℤ)) : Set (Fin m → ℤ) :=
  Bᶜ \ support (orientedBoundary ep em B)

/-- **The interior** consists of the points of `B` whose `ℤᵐ` neighbourhood lies in `B`
[BDeSSV09, §3, p. 5]. -/
theorem mem_gridInterior_iff {ep em : Fin m → A} (hli : LinearIndependent ℤ (Sum.elim ep em))
    (B : Set (Fin m → ℤ)) (x : Fin m → ℤ) :
    x ∈ gridInterior ep em B ↔ x ∈ B ∧ gridStar x ⊆ B := by
  rw [gridInterior, mem_sdiff, mem_support_orientedBoundary_iff hli]
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun y hy => ?_⟩
    by_contra hyB
    exact hn ⟨⟨x, mem_gridStar.2 (Or.inl rfl), hx⟩, ⟨y, hy, hyB⟩⟩
  · rintro ⟨hx, hs⟩
    exact ⟨hx, fun ⟨_, ⟨y, hy, hyB⟩⟩ => hyB (hs hy)⟩

/-- `ψ_{co(B)}∂̌ = −ψ_B∂̌`. -/
theorem orientedBoundary_compl (ep em : Fin m → A) (B : Set (Fin m → ℤ)) :
    orientedBoundary ep em Bᶜ = -orientedBoundary ep em B := by
  funext x
  have h : ∀ z, Bᶜ.indicator (1 : (Fin m → ℤ) → A) z = 1 - B.indicator 1 z := fun z => by
    by_cases hz : z ∈ B <;> simp [hz]
  simp only [orientedBoundary, discreteDiracCheckRight, gridBwd, gridFwd, h, Pi.neg_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  noncomm_ring

/-- **The exterior of `B` is the interior of `co(B)`** [BDeSSV09, §3, p. 5]. -/
theorem gridExterior_eq_gridInterior_compl (ep em : Fin m → A) (B : Set (Fin m → ℤ)) :
    gridExterior ep em B = gridInterior ep em Bᶜ := by
  rw [gridExterior, gridInterior, orientedBoundary_compl, support_neg]

/-- **The partition** [BDeSSV09, §3, p. 6]: `ℤᵐ` is the disjoint union of the interior, the
exterior and the support of the oriented boundary of `B`. -/
theorem gridPartition (ep em : Fin m → A) (B : Set (Fin m → ℤ)) :
    gridInterior ep em B ∪ gridExterior ep em B ∪ support (orientedBoundary ep em B) = univ ∧
      Disjoint (gridInterior ep em B) (gridExterior ep em B) ∧
      Disjoint (gridInterior ep em B) (support (orientedBoundary ep em B)) ∧
      Disjoint (gridExterior ep em B) (support (orientedBoundary ep em B)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    by_cases hx : x ∈ B <;> by_cases hs : x ∈ support (orientedBoundary ep em B) <;>
      simp [gridInterior, gridExterior, hx, hs]
  · exact Set.disjoint_left.2 fun x h1 h2 => h2.1 h1.1
  · exact Set.disjoint_left.2 fun x h1 h2 => h1.2 h2
  · exact Set.disjoint_left.2 fun x h1 h2 => h1.2 h2

/-- **The oriented boundary always has points outside `B`** [BDeSSV09, §3, p. 5], for `B`
bounded and nonempty, `m ≥ 1`. -/
theorem exists_mem_support_orientedBoundary_notMem {ep em : Fin m → A}
    (hli : LinearIndependent ℤ (Sum.elim ep em)) (hm : 0 < m) {B : Set (Fin m → ℤ)}
    (hB : Bornology.IsBounded B) (hne : B.Nonempty) :
    ∃ x ∉ B, x ∈ support (orientedBoundary ep em B) := by
  obtain ⟨x, hx, h⟩ := exists_gridBoundaryPoint_notMem hm (isBounded_iff_finite.1 hB) hne
  exact ⟨x, hx, (mem_support_orientedBoundary_iff hli B x).2 h⟩

/-! ## Discrete monogenic functions -/

/-- **Discrete (left) monogenicity** on `B` [BDeSSV09, Definition 3.1, p. 6]: `∂[f](x) = 0`
for all `x ∈ B` (`f` is given on all of `ℤᵐ`; only its values on `B ∪ supp(ψ_B∂̌)` enter). -/
def IsDiscreteMonogenicOn (ep em : Fin m → A) (B : Set (Fin m → ℤ))
    (f : (Fin m → ℤ) → A) : Prop :=
  ∀ x ∈ B, discreteDirac ep em f x = 0

/-- Unfolding discrete monogenicity. -/
theorem isDiscreteMonogenicOn_iff (ep em : Fin m → A) (B : Set (Fin m → ℤ))
    (f : (Fin m → ℤ) → A) :
    IsDiscreteMonogenicOn ep em B f ↔ ∀ x ∈ B, discreteDirac ep em f x = 0 := Iff.rfl

/-- **On affine functions** `f(x) = a + ∑ⱼ xⱼbⱼ`, the discrete Dirac operator is
`∑ⱼ (eⱼ⁺ + eⱼ⁻)bⱼ = ∑ⱼ eⱼ∂ⱼf`, the continuous one [BDeSSV09, Example 3.2, p. 7]. -/
theorem discreteDirac_affine (ep em : Fin m → A) (a : A) (b : Fin m → A) (x : Fin m → ℤ) :
    discreteDirac ep em (fun y => a + ∑ k, y k • b k) x = ∑ j, (ep j + em j) * b j := by
  rw [discreteDirac_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : ∑ k, gridUnit j k • b k = b j := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have h1 : gridFwd j (fun y => a + ∑ k, y k • b k) x = b j := by
    simp only [gridFwd, Pi.add_apply, add_smul, Finset.sum_add_distrib, hs]
    abel
  have h2 : gridBwd j (fun y => a + ∑ k, y k • b k) x = b j := by
    simp only [gridBwd, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hs]
    abel
  rw [h1, h2, add_mul]

/-- **The polynomial `p*`** of [BDeSSV09, Example 3.2, p. 7] on `ℤ²`:
`p*(j, k) = e₁⁺(2j + 1) + e₂⁺(−2k − 1) + e₁⁻(2j − 1) + e₂⁻(−2k + 1)`. -/
def examplePolynomial (ep em : Fin 2 → A) (x : Fin 2 → ℤ) : A :=
  (2 * x 0 + 1) • ep 0 + (-2 * x 1 - 1) • ep 1 + (2 * x 0 - 1) • em 0 + (-2 * x 1 + 1) • em 1

section Example

variable {R : Type*} [CommRing R] [Algebra R A] {g : R} {ep em : Fin 2 → A}

/-- **[BDeSSV09, Example 3.2, p. 7]**: `∂ₓ[p] = 2e₁e₁⁺ + (−2)e₂e₂⁺ + 2e₁e₁⁻ + (−2)e₂e₂⁻ = 0`,
`eⱼ = eⱼ⁺ + eⱼ⁻`. -/
theorem example_continuous_dirac (h : IsForwardBackwardBasis g ep em) :
    (2 : ℤ) • ((ep 0 + em 0) * ep 0) + (-2 : ℤ) • ((ep 1 + em 1) * ep 1) +
      (2 : ℤ) • ((ep 0 + em 0) * em 0) + (-2 : ℤ) • ((ep 1 + em 1) * em 1) = 0 := by
  have h0 := h.sum_mul_self 0
  have h1 := h.sum_mul_self 1
  calc _ = (2 : ℤ) • ((ep 0 + em 0) * (ep 0 + em 0)) -
        (2 : ℤ) • ((ep 1 + em 1) * (ep 1 + em 1)) := by
        simp only [mul_add, smul_add, neg_smul, sub_eq_add_neg]; abel
    _ = 0 := by rw [h0, h1, sub_self]

/-- **[BDeSSV09, Example 3.2, p. 7]**: `∂[p*] = 2e₁⁻e₁⁺ + (−2)e₂⁻e₂⁺ + 2e₁⁺e₁⁻ + (−2)e₂⁺e₂⁻
= 0`. -/
theorem example_discrete_dirac (h : IsForwardBackwardBasis g ep em) :
    (2 : ℤ) • (em 0 * ep 0) + (-2 : ℤ) • (em 1 * ep 1) + (2 : ℤ) • (ep 0 * em 0) +
      (-2 : ℤ) • (ep 1 * em 1) = 0 := by
  have h0 := h.ep_em 0
  have h1 := h.ep_em 1
  calc _ = (2 : ℤ) • (ep 0 * em 0 + em 0 * ep 0) - (2 : ℤ) • (ep 1 * em 1 + em 1 * ep 1) := by
        simp only [smul_add, neg_smul, sub_eq_add_neg]; abel
    _ = 0 := by rw [h0, h1, sub_self]

/-- **[BDeSSV09, Example 3.2, p. 7]**: `p*` is discrete monogenic on all of `ℤ²`. -/
theorem isDiscreteMonogenicOn_examplePolynomial (h : IsForwardBackwardBasis g ep em) :
    IsDiscreteMonogenicOn ep em univ (examplePolynomial ep em) := by
  intro x _
  have hp : examplePolynomial ep em = fun y => ((-ep 1 + em 1) + (ep 0 - em 0)) +
      ∑ k, y k • ![(2 : ℤ) • ep 0 + (2 : ℤ) • em 0, (-2 : ℤ) • ep 1 + (-2 : ℤ) • em 1] k := by
    funext y
    simp only [examplePolynomial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  rw [hp, discreteDirac_affine, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, mul_smul_comm, add_mul]
  rw [h.ep_mul_self, h.em_mul_self, h.ep_mul_self, h.em_mul_self]
  have h0 := h.ep_em 0
  have h1 := h.ep_em 1
  calc _ = (2 : ℤ) • (ep 0 * em 0 + em 0 * ep 0) + (-2 : ℤ) • (ep 1 * em 1 + em 1 * ep 1) := by
        simp only [smul_add, smul_zero]; abel
    _ = 0 := by rw [h0, h1]; simp

end Example

end CliffordAnalysis
