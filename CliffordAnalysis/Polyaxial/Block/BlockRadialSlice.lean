/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialFactors

/-!
# Radial factors of `N + 1` blocks and their slice `x₀ = 0`

[DSS92, II.2.3.4, p. 239; II.4, (4.1)–(4.2), p. 256]: the radial factors of codegree `c` for
`M⁺_{(k)}` are the coefficient vectors `v` on the degrees `|x| = c` with `D v = 0`
(`polyRadialFactors`). For `N + 1` blocks this file compares them with those of the `N`-block
tail `m ∘ succ`, `k ∘ succ`, and shows that a radial factor is determined by its coefficients on
the slice `x₀ = 0`, which are arbitrary.

* `blockSignExponent_cons_succ`, `polyRadialIndex_cons_zero`, `polyDiracSign_cons_zero`,
  `polyDiracCoeff_cons_zero` — the sign and the coefficient of `∂_{x_{j+1}}` on a degree
  `(0, x')` are those of `∂_{x_j}` on `x'` for the tail.
* `polyRadialDirac_of_support` — **`D_{N+1}` restricted to `x₀ = 0` is `D_N`**: for `v`
  vanishing off `x₀ = 0`, `(D_{N+1} v)_y = (D_N v(0, ·))_{y'}` for `y = (0, y')` and `0` for
  `y₀ ≠ 0`.
* `polyRadialConsZero`, `polyRadialSlice`, `polyRadialConsZero_mem_iff`,
  `eq_polyRadialConsZero` — **the correspondence**: the radial factors of `N + 1` blocks
  supported on `x₀ = 0` are exactly the `(0, ·)`-extensions of the radial factors of the tail.
* `eq_zero_of_polyRadialSlice_eq_zero`, `polyRadialSliceMap`, `injective_polyRadialSliceMap` —
  **a radial factor vanishing on `x₀ = 0` vanishes**: the equation of `D v = 0` at `y` has the
  term `c₀(y + e₀) v_{y+e₀}` with `c₀ ≠ 0`, the others having the same `x₀ = y₀`, so the
  coefficients with `x₀ = a + 1` are determined by those with `x₀ = a`.
* `polyRadialSliceEquiv`, `polyRadialSliceBasis`, `polyRadialSlice_polyRadialSliceBasis` —
  **the radial factors are parametrized by their slice**: for blocks `ℝ^{a_j+1}` and
  `M⁺_{(k)} ≠ 0`, restriction to `x₀ = 0` is a linear isomorphism `R_c ≃ ℝ^{\{x' : |x'| = c\}}`,
  both of dimension `N multichoose c` (`finrank_polyRadialFactors_mul`); so `ker D` has the
  explicit basis of the radial factors whose slice is a standard basis vector.

## Deviations from the source

The source writes the radial factors through iterated Jacobi polynomials; the basis here is
parametrized by the coefficients on `x₀ = 0` instead; the basis by the iterated Jacobi factors is
`Polyaxial/Block/BlockIteratedRadialBasis.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

section Signs

variable {N : ℕ}

/-- `blockSignExponent` at `j + 1` of `(b, s)` is `b + blockSignExponent s j`. -/
theorem blockSignExponent_cons_succ (b : Bool) (s : Fin N → Bool) (j : Fin N) :
    blockSignExponent (Fin.cons b s : Fin (N + 1) → Bool) j.succ =
      b.toNat + blockSignExponent s j := by
  simp only [blockSignExponent, Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, ↓reduceIte]

/-- The sign vector of `(0, x')` is `(0, σ(x'))`. -/
theorem polyRadialIndex_cons_zero (x : Fin N → ℕ) :
    (polyRadialIndex (Fin.cons 0 x : Fin (N + 1) → ℕ)).2 =
      Fin.cons false (polyRadialIndex x).2 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [polyRadialIndex]

/-- The sign of `∂_{x_{j+1}}` on `(0, x')` is that of `∂_{x_j}` on `x'`. -/
theorem polyDiracSign_cons_zero (x : Fin N → ℕ) (j : Fin N) :
    polyDiracSign (Fin.cons 0 x : Fin (N + 1) → ℕ) j.succ = polyDiracSign x j := by
  simp only [polyDiracSign, polyRadialIndex_cons_zero, blockSignExponent_cons_succ,
    Bool.toNat_false, zero_add]

end Signs

section Tail

variable {N : ℕ} {m : Fin (N + 1) → ℕ}

/-- The coefficient of `∂_{x_{j+1}}` on `(0, x')` is that of `∂_{x_j}` on `x'` for the tail. -/
theorem polyDiracCoeff_cons_zero (k : Fin (N + 1) → ℕ) (x : Fin N → ℕ) (j : Fin N) :
    polyDiracCoeff (polyBlock m) k (Fin.cons 0 x : Fin (N + 1) → ℕ) j.succ =
      polyDiracCoeff (polyBlock fun i => m i.succ) (fun i => k i.succ) x j := by
  simp only [polyDiracCoeff, Fin.cons_succ, card_polyBlock]

/-- `update (0, x') (j + 1) a = (0, update x' j a)`. -/
theorem update_cons_zero_succ (x : Fin N → ℕ) (j : Fin N) (a : ℕ) :
    Function.update (Fin.cons 0 x : Fin (N + 1) → ℕ) j.succ a =
      Fin.cons 0 (Function.update x j a) := by
  rw [← Fin.cons_update]

/-- **`D_{N+1}` on vectors supported on `x₀ = 0` is `D_N` of the tail**: for `v` vanishing off
`x₀ = 0`, `(D_{N+1} v)_{(0, y')} = (D_N v(0, ·))_{y'}`, and `(D_{N+1} v)_y = 0` for `y₀ ≠ 0`. -/
theorem polyRadialDirac_of_support (k : Fin (N + 1) → ℕ) {v : (Fin (N + 1) → ℕ) → ℝ}
    (hv : ∀ x, x 0 ≠ 0 → v x = 0) (y : Fin (N + 1) → ℕ) :
    polyRadialDirac m k v y = if y 0 = 0 then
      polyRadialDirac (fun i => m i.succ) (fun i => k i.succ)
        (fun x => v (Fin.cons 0 x)) (Fin.tail y) else 0 := by
  rw [polyRadialDirac, Fin.sum_univ_succ, hv _ (by simp), mul_zero, zero_add]
  split_ifs with hy
  · have hy' : y = Fin.cons 0 (Fin.tail y) := by
      rw [← hy, Fin.cons_self_tail]
    rw [polyRadialDirac]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hu : Function.update y j.succ (y j.succ + 1) =
        Fin.cons 0 (Function.update (Fin.tail y) j (Fin.tail y j + 1)) := by
      conv_lhs => rw [hy']
      rw [update_cons_zero_succ, Fin.cons_succ]
    rw [hu, polyDiracSign_cons_zero, polyDiracCoeff_cons_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [hv _ (by rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; exact hy), mul_zero]

/-- `(0, x')` has total degree `c` iff `x'` has. -/
theorem cons_zero_mem_antidiagonalTuple_iff (x : Fin N → ℕ) (c : ℕ) :
    (Fin.cons 0 x : Fin (N + 1) → ℕ) ∈ Nat.antidiagonalTuple (N + 1) c ↔
      x ∈ Nat.antidiagonalTuple N c := by
  simp [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]

variable (m) in
/-- **The `(0, ·)`-extension** of a coefficient vector of the tail: `v_{(0, x')} = u_{x'}`, and
`v_x = 0` for `x₀ ≠ 0`. -/
def polyRadialConsZero {c : ℕ} (u : Nat.antidiagonalTuple N c → ℝ) :
    Nat.antidiagonalTuple (N + 1) c → ℝ :=
  fun x => if x.1 0 = 0 then polyRadialExtend u (Fin.tail x.1) else 0

omit m in
theorem polyRadialExtend_polyRadialConsZero {c : ℕ} (u : Nat.antidiagonalTuple N c → ℝ)
    (x : Fin (N + 1) → ℕ) :
    polyRadialExtend (polyRadialConsZero u) x =
      if x 0 = 0 then polyRadialExtend u (Fin.tail x) else 0 := by
  by_cases hx : x ∈ Nat.antidiagonalTuple (N + 1) c
  · simp [polyRadialExtend, polyRadialConsZero, hx]
  · have hx' : x 0 = 0 → Fin.tail x ∉ Nat.antidiagonalTuple N c := fun h0 h => by
      apply hx
      rw [← Fin.cons_self_tail x, h0]
      exact (cons_zero_mem_antidiagonalTuple_iff _ _).2 h
    simp only [polyRadialExtend, hx, ↓reduceDIte]
    split_ifs with h0 h1
    · exact absurd h1 (hx' h0)
    · rfl
    · rfl

omit m in
theorem polyRadialExtend_cons_zero {c : ℕ} (u : Nat.antidiagonalTuple N c → ℝ)
    (x : Fin N → ℕ) :
    polyRadialExtend (polyRadialConsZero u) (Fin.cons 0 x) = polyRadialExtend u x := by
  rw [polyRadialExtend_polyRadialConsZero]
  simp

/-- **The correspondence of radial factors** ([DSS92, II.4, (4.1)–(4.2), p. 256]): the
`(0, ·)`-extension of `u` is a radial factor of codegree `c` for `(m, k)` iff `u` is one for the
tail `(m ∘ succ, k ∘ succ)`. -/
theorem polyRadialConsZero_mem_iff (k : Fin (N + 1) → ℕ) {c : ℕ}
    (u : Nat.antidiagonalTuple N c → ℝ) :
    polyRadialConsZero u ∈ polyRadialFactors m k c ↔
      u ∈ polyRadialFactors (fun i => m i.succ) (fun i => k i.succ) c := by
  have hsupp : ∀ x : Fin (N + 1) → ℕ, x 0 ≠ 0 →
      polyRadialExtend (polyRadialConsZero u) x = 0 := fun x hx => by
    rw [polyRadialExtend_polyRadialConsZero]
    simp [hx]
  have hfun : (fun x => polyRadialExtend (polyRadialConsZero u) (Fin.cons 0 x)) =
      polyRadialExtend u := funext fun x => polyRadialExtend_cons_zero u x
  constructor
  · intro h y hy
    have h' := h (Fin.cons 0 y) ((cons_zero_mem_antidiagonalTuple_iff _ _).2 hy)
    rw [polyRadialDirac_of_support k hsupp, hfun, Fin.tail_cons] at h'
    simpa using h'
  · intro h y hy
    rw [polyRadialDirac_of_support k hsupp, hfun]
    split_ifs with h0
    · refine h _ ?_
      rw [← cons_zero_mem_antidiagonalTuple_iff, ← h0, Fin.cons_self_tail]
      exact hy
    · rfl

/-- The tail of a coefficient vector: `u_{x'} = v_{(0, x')}`. -/
def polyRadialSlice {c : ℕ} (v : Nat.antidiagonalTuple (N + 1) c → ℝ) :
    Nat.antidiagonalTuple N c → ℝ :=
  fun x => v ⟨Fin.cons 0 x.1, (cons_zero_mem_antidiagonalTuple_iff _ _).2 x.2⟩

omit m in
theorem polyRadialExtend_polyRadialSlice {c : ℕ} (v : Nat.antidiagonalTuple (N + 1) c → ℝ)
    (x : Fin N → ℕ) :
    polyRadialExtend (polyRadialSlice v) x = polyRadialExtend v (Fin.cons 0 x) := by
  by_cases hx : x ∈ Nat.antidiagonalTuple N c
  · simp [polyRadialExtend, polyRadialSlice, hx,
      (cons_zero_mem_antidiagonalTuple_iff x c).2 hx]
  · simp [polyRadialExtend, hx, mt (cons_zero_mem_antidiagonalTuple_iff x c).1 hx]

omit m in
/-- **Every vector supported on `x₀ = 0` is the extension of its slice**. -/
theorem eq_polyRadialConsZero {c : ℕ} {v : Nat.antidiagonalTuple (N + 1) c → ℝ}
    (hv : ∀ x : Nat.antidiagonalTuple (N + 1) c, x.1 0 ≠ 0 → v x = 0) :
    v = polyRadialConsZero (polyRadialSlice v) := by
  funext x
  simp only [polyRadialConsZero]
  split_ifs with h0
  · rw [polyRadialExtend_polyRadialSlice]
    have hx : (Fin.cons 0 (Fin.tail x.1) : Fin (N + 1) → ℕ) = x.1 := by
      rw [← h0, Fin.cons_self_tail]
    simp only [polyRadialExtend, hx, x.2, ↓reduceDIte]
  · exact hv x h0

/-- **A radial factor vanishing on `x₀ = 0` vanishes** ([DSS92, II.2.3.4, p. 239]), `m_j ≥ 1`:
the equation of `D v = 0` at `y` contains `c₀(y + e₀) v_{y + e₀}` with `c₀ ≠ 0` and otherwise
only coefficients with the same `x₀ = y₀`, so by induction on `x₀` all coefficients vanish. -/
theorem eq_zero_of_polyRadialSlice_eq_zero (hm : ∀ j, 0 < m j) (k : Fin (N + 1) → ℕ) {c : ℕ}
    {v : Nat.antidiagonalTuple (N + 1) c → ℝ} (hv : v ∈ polyRadialFactors m k c)
    (h0 : polyRadialSlice v = 0) : v = 0 := by
  have key : ∀ a, ∀ x : Fin (N + 1) → ℕ, x 0 = a → polyRadialExtend v x = 0 := by
    intro a
    induction a with
    | zero =>
      intro x hx
      rw [← Fin.cons_self_tail x, hx, ← polyRadialExtend_polyRadialSlice, h0]
      simp [polyRadialExtend]
    | succ a ih =>
      intro x hx
      by_cases hmem : x ∈ Nat.antidiagonalTuple (N + 1) c
      · obtain ⟨y, hy⟩ : ∃ y, y = Function.update x 0 a := ⟨_, rfl⟩
        have hsum := sum_update_add y 0 1
        have hxy : Function.update y 0 (y 0 + 1) = x := by
          rw [hy, Function.update_self, Function.update_idem, ← hx, Function.update_eq_self]
        have hymem : y ∈ Nat.antidiagonalTuple (N + 1) (c - 1) := by
          rw [Nat.mem_antidiagonalTuple] at hmem ⊢
          have h1 := sum_update_add x 0 a
          rw [← hy] at h1
          omega
        have hD := hv y hymem
        rw [polyRadialDirac, Fin.sum_univ_succ, hxy] at hD
        have hrest : ∑ j : Fin N, polyDiracSign (Function.update y j.succ (y j.succ + 1)) j.succ *
            polyDiracCoeff (polyBlock m) k (Function.update y j.succ (y j.succ + 1)) j.succ *
              polyRadialExtend v (Function.update y j.succ (y j.succ + 1)) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [ih _ (by rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, hy,
              Function.update_self]), mul_zero]
        rw [hrest, add_zero] at hD
        have hsign : polyDiracSign x 0 ≠ 0 := by
          simp [polyDiracSign]
        have hcoeff : polyDiracCoeff (polyBlock m) k x 0 ≠ 0 := by
          have hm0 := hm 0
          simp only [polyDiracCoeff, card_polyBlock, hx]
          split_ifs
          · have : (0 : ℝ) < 2 * k 0 + m 0 + ((a + 1 - 1 : ℕ) : ℝ) := by positivity
            linarith
          · positivity
        exact (mul_eq_zero.1 hD).resolve_left (mul_ne_zero hsign hcoeff)
      · simp [polyRadialExtend, hmem]
  funext x
  have := key _ x.1 rfl
  simpa [polyRadialExtend, x.2] using this

end Tail

section Basis

variable {N : ℕ}

/-- **The slice map** `v ↦ v(0, ·)` on the radial factors. -/
def polyRadialSliceMap (m k : Fin (N + 1) → ℕ) (c : ℕ) :
    polyRadialFactors m k c →ₗ[ℝ] (Nat.antidiagonalTuple N c → ℝ) where
  toFun v := polyRadialSlice v.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The slice map is injective** on the radial factors, `m_j ≥ 1`. -/
theorem injective_polyRadialSliceMap {m : Fin (N + 1) → ℕ} (hm : ∀ j, 0 < m j)
    (k : Fin (N + 1) → ℕ) (c : ℕ) : Function.Injective (polyRadialSliceMap m k c) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  exact Subtype.ext (eq_zero_of_polyRadialSlice_eq_zero hm k v.2 hv)

/-- The coefficient vectors on `|x'| = c` in `N` variables number `N multichoose c`. -/
theorem finrank_antidiagonalTuple_fun (c : ℕ) :
    Module.finrank ℝ (Nat.antidiagonalTuple N c → ℝ) = N.multichoose c := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_antidiagonalTuple]

/-- **The radial factors are parametrized by their slice `x₀ = 0`** ([DSS92, II.4, (4.1)–(4.2),
p. 256; Lemma 4.3, pp. 256–258]): for blocks `ℝ^{a_j+1}`, `N + 1` of them, and
`M⁺_{(k)} ≠ 0`, `v ↦ v(0, ·)` is a linear isomorphism from the radial factors of codegree `c`
onto all coefficient vectors on `|x'| = c`: both have dimension `N multichoose c`. -/
def polyRadialSliceEquiv (a k : Fin (N + 1) → ℕ) (c : ℕ)
    (hk : Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) k) ≠ 0) :
    polyRadialFactors (fun j => a j + 1) k c ≃ₗ[ℝ] (Nat.antidiagonalTuple N c → ℝ) :=
  LinearMap.linearEquivOfInjective (polyRadialSliceMap _ k c)
    (injective_polyRadialSliceMap (fun j => Nat.succ_pos _) k c)
    (by
      have h := finrank_polyRadialFactors_mul (Nat.succ_pos N) a k c
      rw [Nat.succ_sub_one] at h
      rw [finrank_antidiagonalTuple_fun]
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk) h)

theorem polyRadialSliceEquiv_apply (a k : Fin (N + 1) → ℕ) (c : ℕ)
    (hk : Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) k) ≠ 0)
    (v : polyRadialFactors (fun j => a j + 1) k c) :
    polyRadialSliceEquiv a k c hk v = polyRadialSlice v.1 := rfl

/-- **An explicit basis of `ker D`** ([DSS92, II.4, Lemma 4.3, pp. 256–258]): for blocks
`ℝ^{a_j+1}` and `M⁺_{(k)} ≠ 0`, the radial factors `v_{x'}`, `|x'| = c`, with slice
`v_{x'}(0, ·) = δ_{x'}` form a basis of the radial factors of codegree `c`. -/
def polyRadialSliceBasis (a k : Fin (N + 1) → ℕ) (c : ℕ)
    (hk : Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) k) ≠ 0) :
    Module.Basis (Nat.antidiagonalTuple N c) ℝ (polyRadialFactors (fun j => a j + 1) k c) :=
  (Pi.basisFun ℝ _).map (polyRadialSliceEquiv a k c hk).symm

/-- The basis vector `v_{x'}` has slice `δ_{x'}`. -/
theorem polyRadialSlice_polyRadialSliceBasis (a k : Fin (N + 1) → ℕ) (c : ℕ)
    (hk : Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) k) ≠ 0)
    (x : Nat.antidiagonalTuple N c) :
    polyRadialSlice (polyRadialSliceBasis a k c hk x).1 = Pi.single x 1 := by
  rw [← polyRadialSliceEquiv_apply a k c hk, polyRadialSliceBasis, Module.Basis.map_apply,
    LinearEquiv.apply_symm_apply, Pi.basisFun_apply]

end Basis

end CliffordAnalysis
