/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialOrthogonality
public import CliffordAnalysis.Polynomial.PolyaxialFischer
public import Mathlib.Algebra.MvPolynomial.Expand

/-!
# The Laurent equations are necessary

[DSS92, II.2.3.4, p. 239] computes `∂ₓ Π_{(k)} f = ∑_σ ω^σ B_σ` with `ω^σ B_σ ∈ M^σ_{(k)}` for
fixed radii, and concludes from `M^σ_{(k)} ∩ M^τ_{(k)} = {0}` for `σ ≠ τ` that a monogenic `f`
has `B_σ = 0` for every `σ ∈ {0, 1}ⁿ`: the *Laurent equations of order `(k)`* (2.9).
`Polynomial/PolyaxialLaurent.lean` proves the identity `∂ₓ ∑_σ G_σ(r²) x^σ P = ∑_τ B_τ(r²) x^τ P`
and the sufficiency of `B_τ = 0`; this file proves the necessity, for disjoint nonempty blocks
covering the coordinates and `P ≠ 0` separately monogenic of degree `(k)`.

## Main results

* `polynomialScalarMul_blockRadial_eq_zero_of_sum_eq_zero` — **the sum over `τ` is direct, with
  radial coefficients**: for `P` homogeneous of degree `k_j` in every block,
  `∑_τ g_τ(r²) x^τ P = 0` forces `g_τ(r²) x^τ P = 0` for every `τ`.
* `blockRadial_eq_zero_of_sum_eq_zero` — for nonempty blocks and `P ≠ 0`, it forces `g_τ = 0` as
  a polynomial in `N` variables (`blockPositionMonomial_eq_zero_iff`: `x^τ P = 0` only for
  `P = 0`; `blockRadial_eq_zero_iff`: the squared block radii are algebraically independent).
* `polyaxialLaurentPoly_eq_zero_of_polynomialMonogenic` — **the Laurent equations (2.9) are
  necessary** ([DSS92, II.2.3.4, p. 239]); `polynomialMonogenic_polyaxialSum_iff` — with the
  sufficiency, `∑_σ G_σ(r²) x^σ P` is monogenic iff `B_τ = 0` for every `τ`.
* `biaxialLaurent_of_polynomialMonogenic` — the biaxial system of [DSS92, II.2.4.1, p. 240]
  holds for every biaxially monogenic `∑_σ G_σ(r₁², r₂²) x^σ P`.

## Conventions and deviations

The setting and the reading `A^σ_{(k)} = r^{σ+k} G_σ(r²) P(ω)` with real polynomials `G_σ` are
those of `Polynomial/PolyaxialLaurent.lean`. The source separates the `2ⁿ` pieces at fixed radii
by `M^σ_{(k)} ∩ M^τ_{(k)} = {0}`; pairwise trivial intersections do not by themselves make a sum
of more than two subspaces direct, and the directness it needs is that of
`M_{(k)} = ∑_σ ⊕ M^σ_{(k)}` (p. 231), which the orthogonality of Remarks 2.2.2 (1) (p. 234,
printed "Remarks 1.2.2") gives (`Spherical/Polyaxial/PolyaxialOrthogonality.lean`). Here the coefficients
are radial polynomials rather than constants, and the pieces are separated instead by parity: the
reflection `x_j ↦ −x_j` of one block fixes `g(r²)` and multiplies `x^τ P` by `(−1)^{k_j + τ_j}`
(`realize_blockRadial_blockPositionMonomial_blockScale`), so the reflections, one block at a
time, isolate each `τ` (`eq_zero_of_sum_eq_zero_of_reflect`). This uses only the homogeneity of
`P`, not its monogenicity. `B_τ` is `polyaxialLaurentPoly`, the bracket of (2.9) up to the sign
and substitution recorded in `Polynomial/PolyaxialLaurent.lean`. Nonempty blocks are assumed for
the conclusion `B_τ = 0`: for an empty block `x_j = 0` and the pieces with `τ_j = 1` vanish.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ### Radial multiples on coordinates and realizations -/

/-- The coordinate polynomials of `g F` are `g` times those of `F`. -/
theorem cliffordPolynomialCoordinate_polynomialScalarMul {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (F : CliffordPolynomial n) (s : Finset (Fin n)) :
    cliffordPolynomialCoordinate n (polynomialScalarMul g F) s =
      g * cliffordPolynomialCoordinate n F s := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      have hc : ∀ q : MvPolynomial (Fin n) ℝ, cliffordPolynomialCoordinate n
          (CliffordPolynomial.tmul a q) s = euclideanCliffordCoordinateEquiv n a s • q :=
        fun q => rfl
      rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial n) = CliffordPolynomial.tmul a p from rfl,
        polynomialScalarMul_tmul, hc, hc]
      exact (mul_smul_comm _ _ _).symm
  | add F F' hF hF' => simp only [map_add, Pi.add_apply, hF, hF', mul_add]

/-- **No zero divisors**: `g F = 0` only for `g = 0` or `F = 0`. -/
theorem polynomialScalarMul_eq_zero_iff {n : ℕ} {g : MvPolynomial (Fin n) ℝ}
    {F : CliffordPolynomial n} : polynomialScalarMul g F = 0 ↔ g = 0 ∨ F = 0 := by
  refine ⟨fun h => or_iff_not_imp_left.mpr fun hg => ?_, ?_⟩
  · apply cliffordPolynomialCoordinate_injective n
    funext s
    have hs := congrFun (congrArg (cliffordPolynomialCoordinate n) h) s
    rw [cliffordPolynomialCoordinate_polynomialScalarMul, map_zero, Pi.zero_apply] at hs
    rw [map_zero, Pi.zero_apply]
    exact (mul_eq_zero.mp hs).resolve_left hg
  · rintro (rfl | rfl)
    exacts [polynomialScalarMul_zero F, map_zero _]

/-- The realization of `g F` is `g(x) F(x)`. -/
theorem cliffordPolynomialRealize_polynomialScalarMul {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (F : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialScalarMul g F) x =
      MvPolynomial.eval x g • cliffordPolynomialRealize n F x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext s
  rw [map_smul, Pi.smul_apply, euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize,
    euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize,
    cliffordPolynomialCoordinate_polynomialScalarMul, MvPolynomial.eval_mul, smul_eq_mul]

/-- A squared block radius is even in every block: `r_T²(x_S ↦ −x_S) = r_T²`. -/
theorem eval_blockScale_neg_one_blockRadiusSq {n : ℕ} (S T : Finset (Fin n))
    (x : EuclideanPoint n) :
    MvPolynomial.eval (blockScale S (-1) x) (blockRadiusSq T) =
      MvPolynomial.eval x (blockRadiusSq T) := by
  simp only [blockRadiusSq, map_sum, map_pow, MvPolynomial.eval_X, blockScale]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- A radial polynomial `G(r²)` is even in every block. -/
theorem eval_blockScale_neg_one_blockRadial {n N : ℕ} (M : Fin N → Finset (Fin n))
    (S : Finset (Fin n)) (G : MvPolynomial (Fin N) ℝ) (x : EuclideanPoint n) :
    MvPolynomial.eval (blockScale S (-1) x) (blockRadial M G) =
      MvPolynomial.eval x (blockRadial M G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [blockRadial]
  | add p q hp hq => simp only [blockRadial, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p j hp =>
      simp only [blockRadial, map_mul, MvPolynomial.aeval_X] at hp ⊢
      rw [hp, eval_blockScale_neg_one_blockRadiusSq]

/-- **Parity of a building block**: for `P` homogeneous of degree `k_i` in every block, the
reflection `x_j ↦ −x_j` multiplies the realization of `G(r²) x^τ P` by `(−1)^{k_j + τ_j}`. -/
theorem realize_blockRadial_blockPositionMonomial_blockScale {n N : ℕ}
    (M : Fin N → Finset (Fin n)) (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    (k : Fin N → ℕ) {P : CliffordPolynomial n} (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (G : MvPolynomial (Fin N) ℝ) (t : Fin N → Bool) (j : Fin N) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialScalarMul (blockRadial M G)
        (blockPositionMonomial M t P)) (blockScale (M j) (-1) x) =
      ((-1 : ℝ) ^ (k j + (t j).toNat)) • cliffordPolynomialRealize n
        (polynomialScalarMul (blockRadial M G) (blockPositionMonomial M t P)) x := by
  rw [cliffordPolynomialRealize_polynomialScalarMul, cliffordPolynomialRealize_polynomialScalarMul,
    eval_blockScale_neg_one_blockRadial,
    cliffordPolynomialRealize_blockScale_of_blockEuler (M j)
      (blockEuler_blockPositionMonomial M hdisj k hE t j), smul_comm]

/-! ### Separating the pieces by parity -/

/-- One block at a time: if `∑_{τ ∈ T} f_τ = 0` and the reflection `R_j` multiplies `f_τ` by
`(−1)^{k_j + τ_j}`, then the part of the sum with `τ_j = b` vanishes. -/
theorem sum_filter_eq_zero_of_reflect {X V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (R : Fin N → X → X) (k : Fin N → ℕ) (f : (Fin N → Bool) → X → V)
    (hf : ∀ t j x, f t (R j x) = ((-1 : ℝ) ^ (k j + (t j).toNat)) • f t x)
    {T : Finset (Fin N → Bool)} (hT : ∀ x, ∑ t ∈ T, f t x = 0) (j : Fin N) (b : Bool) (x : X) :
    ∑ t ∈ T.filter (fun t => t j = b), f t x = 0 := by
  set c : ℝ := (-1 : ℝ) ^ (k j + b.toNat) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 := hT x
  have h2 := hT (R j x)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun t => t j = b)] at h1 h2
  simp only [hf] at h2
  have hA : ∑ t ∈ T.filter (fun t => t j = b), ((-1 : ℝ) ^ (k j + (t j).toNat)) • f t x =
      c • ∑ t ∈ T.filter (fun t => t j = b), f t x := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  have hB : ∑ t ∈ T.filter (fun t => ¬t j = b), ((-1 : ℝ) ^ (k j + (t j).toNat)) • f t x =
      (-c) • ∑ t ∈ T.filter (fun t => ¬t j = b), f t x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htb : t j = !b := by cases b <;> simpa using (Finset.mem_filter.mp ht).2
    rw [htb, hc]
    cases b <;> simp [pow_succ]
  rw [hA, hB, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h2
  have hAB := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left hc0)
  rw [hAB, ← two_smul ℝ] at h1
  rw [hAB]
  exact (smul_eq_zero.mp h1).resolve_left two_ne_zero

/-- **Separation by parity**: if `∑_τ f_τ = 0` and each reflection `R_j` multiplies `f_τ` by
`(−1)^{k_j + τ_j}`, then every `f_τ` vanishes. -/
theorem eq_zero_of_sum_eq_zero_of_reflect {X V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (R : Fin N → X → X) (k : Fin N → ℕ) (f : (Fin N → Bool) → X → V)
    (hf : ∀ t j x, f t (R j x) = ((-1 : ℝ) ^ (k j + (t j).toNat)) • f t x)
    (hsum : ∀ x, ∑ t, f t x = 0) (t₀ : Fin N → Bool) (x : X) : f t₀ x = 0 := by
  classical
  have key : ∀ J : Finset (Fin N), ∀ x,
      ∑ t ∈ Finset.univ.filter (fun t : Fin N → Bool => ∀ i ∈ J, t i = t₀ i), f t x = 0 := by
    intro J
    induction J using Finset.induction_on with
    | empty => simpa using hsum
    | insert j J hj ih =>
        intro x
        have h := sum_filter_eq_zero_of_reflect R k f hf ih j (t₀ j) x
        rw [Finset.filter_filter] at h
        convert h using 2
        ext t
        simp [Finset.mem_insert, forall_eq_or_imp, and_comm]
  have h := key Finset.univ x
  have hs : Finset.univ.filter (fun t : Fin N → Bool => ∀ i ∈ Finset.univ, t i = t₀ i) =
      {t₀} := by
    ext t
    simp [funext_iff]
  rwa [hs, Finset.sum_singleton] at h

/-- **The sum over `τ` is direct, with radial coefficients** (the directness used in
[DSS92, II.2.3.4, p. 239]): for disjoint blocks and `P` homogeneous of degree `k_j` in every
block, `∑_τ g_τ(r²) x^τ P = 0` forces `g_τ(r²) x^τ P = 0` for every `τ`. -/
theorem polynomialScalarMul_blockRadial_eq_zero_of_sum_eq_zero {n N : ℕ}
    (M : Fin N → Finset (Fin n)) (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    (k : Fin N → ℕ) {P : CliffordPolynomial n} (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (g : (Fin N → Bool) → MvPolynomial (Fin N) ℝ)
    (h : ∑ t, polynomialScalarMul (blockRadial M (g t)) (blockPositionMonomial M t P) = 0)
    (t : Fin N → Bool) :
    polynomialScalarMul (blockRadial M (g t)) (blockPositionMonomial M t P) = 0 := by
  apply cliffordPolynomialRealize_injective n
  funext x
  rw [map_zero]
  refine eq_zero_of_sum_eq_zero_of_reflect (fun j => blockScale (M j) (-1)) k
    (fun t x => cliffordPolynomialRealize n
      (polynomialScalarMul (blockRadial M (g t)) (blockPositionMonomial M t P)) x)
    (fun t j x => realize_blockRadial_blockPositionMonomial_blockScale M hdisj k hE _ t j x)
    (fun x => ?_) t x
  have hx := congrFun (congrArg (cliffordPolynomialRealize n) h) x
  simpa [map_sum, Finset.sum_apply] using hx

/-! ### Nonvanishing of the pieces -/

/-- `x^τ` with all exponents zero is the identity. -/
private theorem blockPositionProd_of_eq_zero {n N : ℕ} (M : Fin N → Finset (Fin n))
    {e : Fin N → ℕ} (he : ∀ j, e j = 0) (f : CliffordPolynomial n) :
    ∀ l, blockPositionProd M e l f = f
  | [] => rfl
  | j :: l => by
      rw [blockPositionProd, he j, Function.iterate_zero, id_eq,
        blockPositionProd_of_eq_zero M he f l]

/-- **`x^τ P = 0` only for `P = 0`**, for disjoint nonempty blocks: `x_j x_j = −r_j²` and
`r_j² ≠ 0` (the source's `ω^τ` is invertible on the sphere). -/
theorem blockPositionMonomial_eq_zero_iff {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    {P : CliffordPolynomial n} (s : Fin N → Bool) :
    blockPositionMonomial M s P = 0 ↔ P = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · suffices H : ∀ m (s : Fin N → Bool), (Finset.univ.filter fun j => s j = true).card = m →
        blockPositionMonomial M s P = 0 → P = 0 from H _ s rfl h
    intro m
    induction m with
    | zero =>
        intro s hs h
        have hf : ∀ j, (s j).toNat = 0 := fun j => by
          simpa using Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hs) (Finset.mem_univ j)
        rwa [blockPositionMonomial, blockPositionProd_of_eq_zero M hf] at h
    | succ m ih =>
        intro s hs h
        obtain ⟨j, hj⟩ : ∃ j, s j = true := by
          obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hs]; exact Nat.succ_pos m)
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        refine ih (Function.update s j false) ?_ ?_
        · have he : (Finset.univ.filter fun i => Function.update s j false i = true) =
              (Finset.univ.filter fun i => s i = true).erase j := by
            ext i
            by_cases hij : i = j <;> simp [hij]
          rw [he, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), hs,
            Nat.add_sub_cancel]
        · have h1 := blockPosition_blockPositionMonomial_of_true M hdisj hj P
          rw [h, map_zero] at h1
          have h2 := (smul_eq_zero.mp h1.symm).resolve_left
            (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
          exact (polynomialScalarMul_eq_zero_iff.mp h2).resolve_left
            (blockRadiusSq_ne_zero (hne j))
  · subst h
    rw [blockPositionMonomial]
    generalize List.finRange N = l
    induction l with
    | nil => rfl
    | cons j l ih => rw [blockPositionProd, ih, iterate_map_zero]

/-- **The squared block radii are algebraically independent**: for disjoint nonempty blocks,
`G(r_1², …, r_N²) = 0` only for `G = 0`. -/
theorem blockRadial_eq_zero_iff {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    {G : MvPolynomial (Fin N) ℝ} : blockRadial M G = 0 ↔ G = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => by rw [h, blockRadial, map_zero]⟩
  choose c hc using hne
  set v : Fin n → MvPolynomial (Fin N) ℝ :=
    fun i => ∑ j, if i = c j then MvPolynomial.X j else 0 with hv
  have hvi : ∀ j, ∀ i ∈ M j, v i = if i = c j then MvPolynomial.X j else 0 := by
    intro j i hi
    rw [hv]
    refine Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right_iff.mpr fun hic => ?_) (by simp)
    exact (Finset.disjoint_left.mp (hdisj j j' hj'.symm) hi (hic ▸ hc j')).elim
  have hr : ∀ j, MvPolynomial.aeval v (blockRadiusSq (M j)) = MvPolynomial.X j ^ 2 := by
    intro j
    simp only [blockRadiusSq, map_sum, map_pow, MvPolynomial.aeval_X]
    rw [Finset.sum_congr rfl fun i hi => by rw [hvi j i hi],
      Finset.sum_eq_single_of_mem (c j) (hc j)]
    · simp
    · intro i _ hij
      simp [hij]
  have h2 := congrArg (MvPolynomial.aeval v) h
  rw [blockRadial, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_zero] at h2
  simp only [hr] at h2
  exact (MvPolynomial.expand_eq_zero two_pos).mp h2

/-- **The building blocks are determined** ([DSS92, II.2.3.4, p. 239]): for disjoint nonempty
blocks and `P ≠ 0` homogeneous of degree `k_j` in every block, `∑_τ g_τ(r²) x^τ P = 0` forces
`g_τ = 0` for every `τ`. -/
theorem blockRadial_eq_zero_of_sum_eq_zero {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) {P : CliffordPolynomial n} (hP : P ≠ 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P) (g : (Fin N → Bool) → MvPolynomial (Fin N) ℝ)
    (h : ∑ t, polynomialScalarMul (blockRadial M (g t)) (blockPositionMonomial M t P) = 0)
    (t : Fin N → Bool) : g t = 0 := by
  rcases polynomialScalarMul_eq_zero_iff.mp
      (polynomialScalarMul_blockRadial_eq_zero_of_sum_eq_zero M hdisj k hE g h t) with h1 | h1
  · exact (blockRadial_eq_zero_iff M hdisj hne).mp h1
  · exact absurd ((blockPositionMonomial_eq_zero_iff M hdisj hne t).mp h1) hP

/-! ### The Laurent equations are necessary -/

/-- **The Laurent equations of order `(k)` are necessary** ([DSS92, II.2.3.4, (2.9), p. 239]):
for a splitting of the coordinates into disjoint nonempty blocks, `P ≠ 0` separately monogenic
and homogeneous of degree `k_j` in each block, and radial factors `G_σ(r_1², …, r_N²)`, if
`∑_σ G_σ(r²) x^σ P` is monogenic then `B_τ = 0` for every `τ ∈ {0, 1}ᴺ`. -/
theorem polyaxialLaurentPoly_eq_zero_of_polynomialMonogenic {n N : ℕ}
    (M : Fin N → Finset (Fin n)) (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    (hcover : ∀ i, ∃ j, i ∈ M j) (hne : ∀ j, (M j).Nonempty) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hP : P ≠ 0) (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (G : (Fin N → Bool) → MvPolynomial (Fin N) ℝ)
    (h : PolynomialMonogenic (∑ s, polynomialScalarMul (blockRadial M (G s))
        (blockPositionMonomial M s P))) (t : Fin N → Bool) :
    polyaxialLaurentPoly M k G t = 0 := by
  rw [PolynomialMonogenic, polynomialDirac_polyaxialSum M hdisj hcover k hD hE] at h
  exact blockRadial_eq_zero_of_sum_eq_zero M hdisj hne k hP hE _ h t

/-- **Monogenic iff the Laurent equations hold** ([DSS92, II.2.3.4, (2.9), pp. 238–239]): under
the hypotheses of `polyaxialLaurentPoly_eq_zero_of_polynomialMonogenic`,
`∑_σ G_σ(r²) x^σ P` is monogenic iff `B_τ = 0` for every `τ ∈ {0, 1}ᴺ`. -/
theorem polynomialMonogenic_polyaxialSum_iff {n N : ℕ}
    (M : Fin N → Finset (Fin n)) (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    (hcover : ∀ i, ∃ j, i ∈ M j) (hne : ∀ j, (M j).Nonempty) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hP : P ≠ 0) (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (G : (Fin N → Bool) → MvPolynomial (Fin N) ℝ) :
    PolynomialMonogenic (∑ s, polynomialScalarMul (blockRadial M (G s))
        (blockPositionMonomial M s P)) ↔ ∀ t, polyaxialLaurentPoly M k G t = 0 :=
  ⟨polyaxialLaurentPoly_eq_zero_of_polynomialMonogenic M hdisj hcover hne k hP hD hE G,
    polynomialMonogenic_polyaxialSum M hdisj hcover k hD hE G⟩

/-- **The biaxial Laurent equations are necessary** ([DSS92, II.2.4.1, p. 240]): for two
disjoint nonempty blocks covering the coordinates, of sizes `m₁ = #M₁`, `m₂ = #M₂`, `P ≠ 0`
separately monogenic of degree `(k, l)`, and a biaxially monogenic
`∑_σ G_{σ₁σ₂}(s₁, s₂) x^σ P`, `sⱼ = rⱼ²`, the source's two systems hold:

* `(2k + m₁) G₁₀ + 2s₁ ∂₁G₁₀ + (2l + m₂) G₀₁ + 2s₂ ∂₂G₀₁ = 0`,
* `−2∂₁G₀₁ + 2∂₂G₁₀ = 0`,
* `(2k + m₁) G₁₁ + 2s₁ ∂₁G₁₁ − 2∂₂G₀₀ = 0`,
* `−2∂₁G₀₀ − (2l + m₂) G₁₁ − 2s₂ ∂₂G₁₁ = 0`. -/
theorem biaxialLaurent_of_polynomialMonogenic {n : ℕ} (M : Fin 2 → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hcover : ∀ i, ∃ j, i ∈ M j)
    (hne : ∀ j, (M j).Nonempty) (k : Fin 2 → ℕ) {P : CliffordPolynomial n} (hP : P ≠ 0)
    (hD : ∀ j, blockDirac (M j) P = 0) (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (G : Bool → Bool → MvPolynomial (Fin 2) ℝ)
    (h : PolynomialMonogenic (∑ s : Fin 2 → Bool, polynomialScalarMul
        (blockRadial M (G (s 0) (s 1))) (blockPositionMonomial M s P))) :
    (2 * k 0 + (M 0).card : ℝ) • G true false +
          (2 : ℝ) • (MvPolynomial.X 0 * MvPolynomial.pderiv 0 (G true false)) +
        ((2 * k 1 + (M 1).card : ℝ) • G false true +
          (2 : ℝ) • (MvPolynomial.X 1 * MvPolynomial.pderiv 1 (G false true))) = 0 ∧
      -((2 : ℝ) • MvPolynomial.pderiv 0 (G false true)) +
          (2 : ℝ) • MvPolynomial.pderiv 1 (G true false) = 0 ∧
      (2 * k 0 + (M 0).card : ℝ) • G true true +
          (2 : ℝ) • (MvPolynomial.X 0 * MvPolynomial.pderiv 0 (G true true)) -
        (2 : ℝ) • MvPolynomial.pderiv 1 (G false false) = 0 ∧
      -((2 : ℝ) • MvPolynomial.pderiv 0 (G false false)) -
        ((2 * k 1 + (M 1).card : ℝ) • G true true +
          (2 : ℝ) • (MvPolynomial.X 1 * MvPolynomial.pderiv 1 (G true true))) = 0 := by
  have hB := polyaxialLaurentPoly_eq_zero_of_polynomialMonogenic M hdisj hcover hne k hP hD hE
    (fun s => G (s 0) (s 1)) h
  obtain ⟨h1, h2, h3, h4⟩ := polyaxialLaurentPoly_biaxial M k G
  rw [hB, neg_zero] at h1 h2 h3 h4
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

end CliffordAnalysis
