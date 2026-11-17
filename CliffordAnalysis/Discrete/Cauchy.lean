/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Discrete.Dirac

/-!
# Stokes, Cauchy and Cauchy–Pompeiu on the grid `ℤᵐ`

[BDeSSV09, §4, pp. 8–12]: the integral of a finitely supported function on `ℤᵐ` is
`∫ f = ∑_{x ∈ ℤᵐ} f(x)` (`finsum`). Here:

* `discreteDiracCheckRight_mul` — **Leibniz's rule** for `∂̌` with a scalar factor,
  `[fg]∂̌ = g(f∂̌) + f(g∂̌) + ∑ⱼ (Δⱼ⁺[f]Δⱼ⁺[g]eⱼ⁻ − Δⱼ⁻[f]Δⱼ⁻[g]eⱼ⁺)`;
* `finsum_mul_discreteDirac`, `finsum_mul_discreteDiracCheck` — **Stokes' theorem**
  `∫ f(∂g) = −∫ (f∂̌)g`, `∫ f(∂̌g) = −∫ (f∂)g`;
* `finsum_orientedBoundary_mul` — **Cauchy's theorem** `∫ (ψ_B∂̌)f = 0` for `f` discrete
  monogenic in a bounded `B`; `finsum_orientedBoundary` — `∫ ψ_B∂̌ = 0`;
* `gridTension` — the grid tension term `GT(x, y)` of (4.3); `cauchyPompeiu` — **the
  Cauchy–Pompeiu formula** `−ψ_B(y)g(y) = ∫ ψ_B E(· − y)∂g + ∫ E(· − y)(ψ_B∂̌)g + ∫ GT(·, y)g`
  for a fundamental solution `E∂̌ = δ`; `cauchyIntegral` — **Cauchy's integral formula**;
* `heavisideFundamental` — for `m = 1`, `E(x) = −[x ≥ 1]e⁺ − [x ≥ 0]e⁻`, a fundamental solution
  of `∂̌`; `not_cauchyPompeiu_printed`, `not_cauchyIntegral_printed` — the printed order
  `(ψ_B∂̌)E(x − y)` of [BDeSSV09, Theorems 4.6–4.7] fails for it.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis Function Set

namespace CliffordAnalysis

variable {m : ℕ} {A : Type*} [Ring A]

/-! ## Leibniz's rule -/

/-- **Leibniz's rule** [BDeSSV09, Lemma 4.1 (ii), p. 8]: for `f` with values commuting with
everything (scalar),
`[fg]∂̌ = g(f∂̌) + f(g∂̌) + ∑ⱼ (Δⱼ⁺[f]Δⱼ⁺[g]eⱼ⁻ − Δⱼ⁻[f]Δⱼ⁻[g]eⱼ⁺)`. -/
theorem discreteDiracCheckRight_mul (ep em : Fin m → A) {f g : (Fin m → ℤ) → A}
    (hf : ∀ x a, Commute (f x) a) (x : Fin m → ℤ) :
    discreteDiracCheckRight ep em (f * g) x =
      g x * discreteDiracCheckRight ep em f x + f x * discreteDiracCheckRight ep em g x +
        ∑ j, (gridFwd j f x * gridFwd j g x * em j - gridBwd j f x * gridBwd j g x * ep j) := by
  simp only [discreteDiracCheckRight, gridFwd_mul, gridBwd_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : gridBwd j f x * g x = g x * gridBwd j f x := by
    simp only [gridBwd]; rw [(((hf x _).sub_left (hf _ _))).eq]
  have h2 : gridFwd j f x * g x = g x * gridFwd j f x := by
    simp only [gridFwd]; rw [(((hf _ _).sub_left (hf x _))).eq]
  rw [h1, h2]
  noncomm_ring

/-- **Leibniz's rule** [BDeSSV09, Lemma 4.1 (ii), p. 8] for a scalar `f = f₀ · 1`. -/
theorem discreteDiracCheckRight_algebraMap_mul {R : Type*} [CommRing R] [Algebra R A]
    (ep em : Fin m → A) (f : (Fin m → ℤ) → R) (g : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDiracCheckRight ep em ((fun y => algebraMap R A (f y)) * g) x =
      g x * discreteDiracCheckRight ep em (fun y => algebraMap R A (f y)) x +
        algebraMap R A (f x) * discreteDiracCheckRight ep em g x +
        ∑ j, (gridFwd j (fun y => algebraMap R A (f y)) x * gridFwd j g x * em j -
          gridBwd j (fun y => algebraMap R A (f y)) x * gridBwd j g x * ep j) :=
  discreteDiracCheckRight_mul ep em (fun y a => Algebra.commutes (f y) a) x

/-! ## Stokes' theorem -/

/-- **Stokes' theorem** [BDeSSV09, Lemma 4.3, p. 9]: `∫ f(∂g) = −∫ (f∂̌)g` when `f` or `g` has
finite support. -/
theorem finsum_mul_discreteDirac (ep em : Fin m → A) {f g : (Fin m → ℤ) → A}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * discreteDirac ep em g x = -∑ᶠ x, discreteDiracCheckRight ep em f x * g x := by
  have hL : ∀ j, ∑ᶠ x, (f x * ep j * gridFwd j g x + f x * em j * gridBwd j g x) =
      -∑ᶠ x, (gridBwd j f x * ep j * g x + gridFwd j f x * em j * g x) := by
    intro j
    obtain ⟨h1, -, -, h4⟩ := support_stokes_finite h (ep j) j
    obtain ⟨-, h2, h3, -⟩ := support_stokes_finite h (em j) j
    rw [finsum_add_distrib h1 h2, finsum_add_distrib h4 h3,
      finsum_mul_gridFwd j (finite_or_mul_const _ h),
      finsum_mul_gridBwd j (finite_or_mul_const _ h), neg_add]
    simp only [gridFwd_mul_const, gridBwd_mul_const]
  have e1 : ∀ x, f x * discreteDirac ep em g x =
      ∑ j, (f x * ep j * gridFwd j g x + f x * em j * gridBwd j g x) := fun x => by
    rw [discreteDirac_apply, Finset.mul_sum]
    simp only [mul_add, mul_assoc]
  have e2 : ∀ x, discreteDiracCheckRight ep em f x * g x =
      ∑ j, (gridBwd j f x * ep j * g x + gridFwd j f x * em j * g x) := fun x => by
    rw [discreteDiracCheckRight, Finset.sum_mul]
    simp only [add_mul]
  simp only [e1, e2]
  rw [finsum_sum_comm Finset.univ
      (fun x j => f x * ep j * gridFwd j g x + f x * em j * gridBwd j g x)
      fun j _ => ((support_stokes_finite h (ep j) j).1.union
        (support_stokes_finite h (em j) j).2.1).subset (support_add _ _),
    finsum_sum_comm Finset.univ
      (fun x j => gridBwd j f x * ep j * g x + gridFwd j f x * em j * g x)
      fun j _ => ((support_stokes_finite h (ep j) j).2.2.2.union
        (support_stokes_finite h (em j) j).2.2.1).subset (support_add _ _),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => hL j

/-- **Stokes' theorem** [BDeSSV09, Lemma 4.3, p. 9]: `∫ f(∂̌g) = −∫ (f∂)g` when `f` or `g` has
finite support. -/
theorem finsum_mul_discreteDiracCheck (ep em : Fin m → A) {f g : (Fin m → ℤ) → A}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * discreteDiracCheck ep em g x = -∑ᶠ x, discreteDiracRight ep em f x * g x := by
  rw [discreteDiracCheck_eq_discreteDirac, discreteDiracRight_eq_discreteDiracCheckRight]
  exact finsum_mul_discreteDirac em ep h

/-! ## Cauchy's theorem -/

/-- The oriented boundary of a finite set is finitely supported. -/
theorem support_orientedBoundary_finite (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) : (support (orientedBoundary ep em B)).Finite :=
  support_finite_of_gridDiff_indicator (R := A) hB fun x hx => by
    rw [orientedBoundary, discreteDiracCheckRight]
    exact Finset.sum_eq_zero fun j _ => by simp [(hx j).1, (hx j).2]

/-- **Cauchy's theorem** [BDeSSV09, Theorem 4.4, p. 10]: `∫ (ψ_B∂̌)f = 0` for `f` discrete
monogenic in the bounded set `B`. -/
theorem finsum_orientedBoundary_mul (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) :
    ∑ᶠ x, orientedBoundary ep em B x * f x = 0 := by
  have h := finsum_mul_discreteDirac ep em (f := B.indicator 1) (g := f)
    (.inl (support_indicator_finite hB))
  have h0 : ∑ᶠ x, B.indicator (1 : (Fin m → ℤ) → A) x * discreteDirac ep em f x = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun x => by
      by_cases hx : x ∈ B
      · rw [hf x hx, mul_zero]
      · rw [indicator_of_notMem hx, zero_mul]
  rw [h0, eq_comm, neg_eq_zero] at h
  exact h

/-- **[BDeSSV09, Corollary 4.5, p. 10]**: `∫ ψ_B∂̌ = 0` for `B` bounded. -/
theorem finsum_orientedBoundary (ep em : Fin m → A) {B : Set (Fin m → ℤ)} (hB : B.Finite) :
    ∑ᶠ x, orientedBoundary ep em B x = 0 := by
  have h := finsum_orientedBoundary_mul ep em hB (f := fun _ => 1) fun x _ => by
    simp [discreteDirac_apply, gridFwd, gridBwd]
  simpa using h

/-! ## The Cauchy–Pompeiu and Cauchy integral formulae -/

/-- **The grid tension term** [BDeSSV09, (4.3), p. 11]:
`GT(x, y) = ∑ⱼ (Δⱼ⁺[ψ_B](x)Δⱼ⁺[E(· − y)](x)eⱼ⁻ − Δⱼ⁻[ψ_B](x)Δⱼ⁻[E(· − y)](x)eⱼ⁺)`. -/
def gridTension (ep em : Fin m → A) (B : Set (Fin m → ℤ)) (E : (Fin m → ℤ) → A)
    (x y : Fin m → ℤ) : A :=
  ∑ j, (gridFwd j (B.indicator 1) x * gridFwd j (fun z => E (z - y)) x * em j -
    gridBwd j (B.indicator 1) x * gridBwd j (fun z => E (z - y)) x * ep j)

/-- `GT(x, y)` written out [BDeSSV09b, (6), p. 64]. -/
theorem gridTension_apply (ep em : Fin m → A) (B : Set (Fin m → ℤ)) (E : (Fin m → ℤ) → A)
    (x y : Fin m → ℤ) :
    gridTension ep em B E x y =
      ∑ j, (gridFwd j (B.indicator 1) x * gridFwd j (fun z => E (z - y)) x * em j -
        gridBwd j (B.indicator 1) x * gridBwd j (fun z => E (z - y)) x * ep j) :=
  rfl

/-- The grid tension term of a bounded set is finitely supported. -/
theorem support_gridTension_finite (ep em : Fin m → A) {B : Set (Fin m → ℤ)} (hB : B.Finite)
    (E : (Fin m → ℤ) → A) (y : Fin m → ℤ) (g : (Fin m → ℤ) → A) :
    (support fun x => gridTension ep em B E x y * g x).Finite :=
  support_finite_of_gridDiff_indicator (R := A) hB fun x hx => by
    rw [gridTension, Finset.sum_eq_zero fun j _ => by simp [(hx j).1, (hx j).2], zero_mul]

/-- The translate of a fundamental solution: `E(· − y)∂̌ = δ(· − y)`. -/
theorem discreteDiracCheckRight_comp_sub (ep em : Fin m → A) (E : (Fin m → ℤ) → A)
    (y x : Fin m → ℤ) :
    discreteDiracCheckRight ep em (fun z => E (z - y)) x =
      discreteDiracCheckRight ep em E (x - y) := by
  simp only [discreteDiracCheckRight, gridFwd, gridBwd, sub_right_comm _ y, sub_add_eq_add_sub]

/-- **The Cauchy–Pompeiu formula** [BDeSSV09, Theorem 4.6, p. 11], in the order of its
derivation: for a fundamental solution `E∂̌ = δ` and `B` bounded,
`−ψ_B(y)g(y) = ∫ ψ_B E(· − y)∂g + ∫ E(· − y)(ψ_B∂̌)g + ∫ GT(·, y)g`. -/
theorem cauchyPompeiu (ep em : Fin m → A) {B : Set (Fin m → ℤ)} (hB : B.Finite)
    {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    (g : (Fin m → ℤ) → A) (y : Fin m → ℤ) :
    -(B.indicator 1 y * g y) =
      ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em g x +
        ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * g x +
        ∑ᶠ x, gridTension ep em B E x y * g x := by
  set ψ : (Fin m → ℤ) → A := B.indicator 1
  have hψ : (support ψ).Finite := support_indicator_finite hB
  have hψc : ∀ x a, Commute (ψ x) a := fun x a => by
    by_cases hx : x ∈ B
    · simp [ψ, hx]
    · simp [ψ, hx]
  have hF : (support (ψ * fun z => E (z - y))).Finite :=
    hψ.subset fun x hx h0 => hx (by simp [h0])
  have hS := finsum_mul_discreteDirac ep em (f := ψ * fun z => E (z - y)) (g := g) (.inl hF)
  have hL : ∀ x, discreteDiracCheckRight ep em (ψ * fun z => E (z - y)) x * g x =
      E (x - y) * orientedBoundary ep em B x * g x +
        ψ x * (Pi.single 0 1 : (Fin m → ℤ) → A) (x - y) * g x +
        gridTension ep em B E x y * g x := fun x => by
    rw [discreteDiracCheckRight_mul ep em hψc, discreteDiracCheckRight_comp_sub, hE]
    simp only [orientedBoundary, gridTension, ψ, add_mul]
  simp only [hL] at hS
  have h1 : (support fun x => E (x - y) * orientedBoundary ep em B x * g x).Finite :=
    (support_orientedBoundary_finite ep em hB).subset fun x hx h0 => hx (by simp [h0])
  have h2 : (support fun x => ψ x * (Pi.single 0 1 : (Fin m → ℤ) → A) (x - y) * g x).Finite :=
    hψ.subset fun x hx h0 => hx (by simp [h0])
  rw [finsum_add_distrib (h1.union h2 |>.subset (support_add _ _))
    (support_gridTension_finite ep em hB E y g), finsum_add_distrib h1 h2,
    finsum_eq_single (fun x => ψ x * (Pi.single 0 1 : (Fin m → ℤ) → A) (x - y) * g x) y
      fun x hx => by simp [sub_ne_zero.2 hx]] at hS
  simp only [sub_self, Pi.single_eq_same, mul_one, Pi.mul_apply] at hS
  rw [hS]
  abel

/-- **The Cauchy–Pompeiu formula** [BDeSSV09, Theorem 4.6, p. 11] at `y ∈ B`. -/
theorem cauchyPompeiu_mem (ep em : Fin m → A) {B : Set (Fin m → ℤ)} (hB : B.Finite)
    {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    (g : (Fin m → ℤ) → A) {y : Fin m → ℤ} (hy : y ∈ B) :
    -g y = ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em g x +
        ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * g x +
        ∑ᶠ x, gridTension ep em B E x y * g x := by
  rw [← cauchyPompeiu ep em hB hE g y, indicator_of_mem hy, Pi.one_apply, one_mul]

/-- **The Cauchy–Pompeiu formula** [BDeSSV09, Theorem 4.6, p. 11] at `y ∈ co(B)`. -/
theorem cauchyPompeiu_notMem (ep em : Fin m → A) {B : Set (Fin m → ℤ)} (hB : B.Finite)
    {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    (g : (Fin m → ℤ) → A) {y : Fin m → ℤ} (hy : y ∉ B) :
    0 = ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em g x +
        ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * g x +
        ∑ᶠ x, gridTension ep em B E x y * g x := by
  rw [← cauchyPompeiu ep em hB hE g y, indicator_of_notMem hy, zero_mul, neg_zero]

/-- **Cauchy's integral formula** [BDeSSV09, Theorem 4.7, p. 12], in the order of its
derivation: for `f` discrete monogenic in the bounded `B`,
`−ψ_B(y)f(y) = ∫ E(· − y)(ψ_B∂̌)f + ∫ GT(·, y)f`. -/
theorem cauchyIntegral (ep em : Fin m → A) {B : Set (Fin m → ℤ)} (hB : B.Finite)
    {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) (y : Fin m → ℤ) :
    -(B.indicator 1 y * f y) =
      ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * f x +
        ∑ᶠ x, gridTension ep em B E x y * f x := by
  rw [cauchyPompeiu ep em hB hE f y, finsum_eq_zero_of_forall_eq_zero fun x => ?_, zero_add]
  by_cases hx : x ∈ B
  · rw [hf x hx, mul_zero]
  · rw [indicator_of_notMem hx, zero_mul, zero_mul]

/-- **Cauchy's integral formula** [BDeSSV09, Theorem 4.7, p. 12] at `y ∈ B`. -/
theorem cauchyIntegral_mem (ep em : Fin m → A) {B : Set (Fin m → ℤ)} (hB : B.Finite)
    {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) {y : Fin m → ℤ}
    (hy : y ∈ B) :
    -f y = ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * f x +
      ∑ᶠ x, gridTension ep em B E x y * f x := by
  rw [← cauchyIntegral ep em hB hE hf y, indicator_of_mem hy, Pi.one_apply, one_mul]

/-- **Cauchy's integral formula** [BDeSSV09, Theorem 4.7, p. 12] at `y ∈ co(B)`. -/
theorem cauchyIntegral_notMem (ep em : Fin m → A) {B : Set (Fin m → ℤ)} (hB : B.Finite)
    {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) {y : Fin m → ℤ}
    (hy : y ∉ B) :
    0 = ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * f x +
      ∑ᶠ x, gridTension ep em B E x y * f x := by
  rw [← cauchyIntegral ep em hB hE hf y, indicator_of_notMem hy, zero_mul, neg_zero]

/-! ## The printed order fails: a fundamental solution for `m = 1` -/

section Printed

/-- **A fundamental solution of `∂̌` for `m = 1`**: `E(x) = −[x ≥ 1]e⁺ − [x ≥ 0]e⁻`. -/
def heavisideFundamental (ep em : Fin 1 → A) (x : Fin 1 → ℤ) : A :=
  (if 1 ≤ x 0 then -1 else 0 : ℤ) • ep 0 + (if 0 ≤ x 0 then -1 else 0 : ℤ) • em 0

variable {R : Type*} [CommRing R] [Algebra R A] {g : R} {ep em : Fin 1 → A}

/-- A point of `ℤ¹` is `0` iff its coordinate is. -/
theorem fin_one_eq_zero_iff (x : Fin 1 → ℤ) : x = 0 ↔ x 0 = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => funext fun i => by fin_cases i; exact h⟩

/-- **`E(x) = −[x ≥ 1]e⁺ − [x ≥ 0]e⁻` is a fundamental solution**: `E∂̌ = δ` on `ℤ`. -/
theorem heavisideFundamental_isFundamental (h : IsForwardBackwardBasis g ep em)
    (x : Fin 1 → ℤ) :
    discreteDiracCheckRight ep em (heavisideFundamental ep em) x =
      (Pi.single 0 1 : (Fin 1 → ℤ) → A) x := by
  have h1 : (x - gridUnit (0 : Fin 1) : Fin 1 → ℤ) 0 = x 0 - 1 := by simp
  have h2 : (x + gridUnit (0 : Fin 1) : Fin 1 → ℤ) 0 = x 0 + 1 := by simp
  simp only [discreteDiracCheckRight, Fin.sum_univ_one, gridBwd, gridFwd, heavisideFundamental,
    h1, h2, add_sub_add_comm, ← sub_smul, add_mul, smul_mul_assoc, h.ep_mul_self 0,
    h.em_mul_self 0, smul_zero, zero_add, add_zero]
  have hpm := h.ep_em 0
  simp only [Pi.single_apply, fin_one_eq_zero_iff]
  have e1 : ((if 0 ≤ x 0 then -1 else 0 : ℤ) - if 0 ≤ x 0 - 1 then -1 else 0) =
      if x 0 = 0 then -1 else 0 := by split_ifs <;> omega
  have e2 : ((if 1 ≤ x 0 + 1 then -1 else 0 : ℤ) - if 1 ≤ x 0 then -1 else 0) =
      if x 0 = 0 then -1 else 0 := by split_ifs <;> omega
  rw [e1, e2]
  by_cases h0 : x 0 = 0
  · rw [ite_eq_left h0, ite_eq_left h0, neg_one_smul, neg_one_smul, ← neg_add, add_comm, hpm,
      neg_neg]
  · rw [ite_eq_right h0, ite_eq_right h0, zero_smul, zero_smul, add_zero]

/-- `e⁺e⁻e⁺ = −e⁺`. -/
theorem IsForwardBackwardBasis.ep_em_ep (h : IsForwardBackwardBasis g ep em) (j : Fin 1) :
    ep j * em j * ep j = -ep j := by
  have := congrArg (ep j * ·) (h.ep_em j)
  simp only [mul_add, ← mul_assoc, h.ep_mul_self, zero_mul, zero_add, mul_neg, mul_one] at this
  exact this

/-- `e⁺ ≠ 0` in a nontrivial ring. -/
theorem IsForwardBackwardBasis.ep_ne_zero [Nontrivial A] (h : IsForwardBackwardBasis g ep em)
    (j : Fin 1) : ep j ≠ 0 := by
  intro h0
  have := h.ep_em j
  rw [h0, zero_mul, mul_zero, add_zero, eq_comm, neg_eq_zero] at this
  exact one_ne_zero this

/-- `e⁺e⁻ − e⁻e⁺` multiplied by `e⁺` is `−e⁺`. -/
theorem IsForwardBackwardBasis.commutator_mul_ep (h : IsForwardBackwardBasis g ep em)
    (j : Fin 1) : (ep j * em j - em j * ep j) * ep j = -ep j := by
  rw [sub_mul, h.ep_em_ep, mul_assoc, h.ep_mul_self, mul_zero, sub_zero]

/-- The characteristic function of `{0} ⊂ ℤ¹`. -/
theorem indicator_singleton_zero (x : Fin 1 → ℤ) :
    ({0} : Set (Fin 1 → ℤ)).indicator (1 : (Fin 1 → ℤ) → ℤ) x = if x 0 = 0 then 1 else 0 := by
  by_cases hx : x 0 = 0 <;> simp [fin_one_eq_zero_iff, hx]

/-- The oriented boundary of `{0}` at `1` is `−e⁺`. -/
theorem orientedBoundary_singleton_one (ep em : Fin 1 → A) :
    orientedBoundary ep em {0} (gridUnit 0) = -ep 0 := by
  rw [orientedBoundary_eq, Fin.sum_univ_one]
  simp [gridBwd, gridFwd, indicator_singleton_zero]

/-- `E(1) = −e⁺ − e⁻`. -/
theorem heavisideFundamental_one (ep em : Fin 1 → A) :
    heavisideFundamental ep em (gridUnit 0) = -ep 0 - em 0 := by
  simp [heavisideFundamental, sub_eq_add_neg]

/-- `E(−1) = 0`. -/
theorem heavisideFundamental_neg_one (ep em : Fin 1 → A) {x : Fin 1 → ℤ} (hx : x 0 = -1) :
    heavisideFundamental ep em x = 0 := by
  simp [heavisideFundamental, hx]

/-- The commutator `[ψ_B∂̌(1), E(1)] = e⁺e⁻ − e⁻e⁺`. -/
theorem orientedBoundary_heaviside_commutator (ep em : Fin 1 → A) :
    orientedBoundary ep em {0} (gridUnit 0) * heavisideFundamental ep em (gridUnit 0) -
      heavisideFundamental ep em (gridUnit 0) * orientedBoundary ep em {0} (gridUnit 0) =
        ep 0 * em 0 - em 0 * ep 0 := by
  rw [orientedBoundary_singleton_one, heavisideFundamental_one]
  noncomm_ring

/-- **The printed Cauchy–Pompeiu formula fails** [BDeSSV09, Theorem 4.6, p. 11]: with
`(ψ_B∂̌)E(x − y)` in place of `E(x − y)(ψ_B∂̌)`, it is false for `m = 1`, `B = {0}`, `y = 0`,
the fundamental solution `heavisideFundamental` and `g = δ₁`. -/
theorem not_cauchyPompeiu_printed [Nontrivial A] (h : IsForwardBackwardBasis g ep em) :
    ¬ ∀ (B : Set (Fin 1 → ℤ)), B.Finite → ∀ E : (Fin 1 → ℤ) → A,
      (∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin 1 → ℤ) → A) x) →
      ∀ (g : (Fin 1 → ℤ) → A), ∀ y ∈ B,
        -g y = ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em g x +
          ∑ᶠ x, orientedBoundary ep em B x * E (x - y) * g x +
          ∑ᶠ x, gridTension ep em B E x y * g x := by
  intro H
  set e : Fin 1 → ℤ := gridUnit 0
  set G : (Fin 1 → ℤ) → A := Pi.single e 1
  have hE := heavisideFundamental_isFundamental h
  have hP := H {0} (finite_singleton 0) _ hE G 0 (mem_singleton 0)
  have hT := cauchyPompeiu_mem ep em (finite_singleton 0) hE G (mem_singleton (0 : Fin 1 → ℤ))
  rw [hT] at hP
  have hmid := add_left_cancel (add_right_cancel hP)
  simp only [sub_zero] at hmid
  rw [finsum_eq_single _ e fun x hx => by simp [G, hx],
    finsum_eq_single _ e fun x hx => by simp [G, hx]] at hmid
  simp only [G, Pi.single_eq_same, mul_one] at hmid
  have hc := orientedBoundary_heaviside_commutator ep em
  rw [hmid, sub_self] at hc
  have := congrArg (· * ep 0) hc
  simp only [zero_mul] at this
  rw [h.commutator_mul_ep, eq_comm, neg_eq_zero] at this
  exact h.ep_ne_zero 0 this

/-- The monogenic function of the counterexample: `f(1) = e⁺`, `f(−1) = −e⁻`, `0` elsewhere. -/
def counterexampleMonogenic (ep em : Fin 1 → A) (x : Fin 1 → ℤ) : A :=
  if x 0 = 1 then ep 0 else if x 0 = -1 then -em 0 else 0

/-- `counterexampleMonogenic` is discrete monogenic in `{0}`. -/
theorem isDiscreteMonogenicOn_counterexample (h : IsForwardBackwardBasis g ep em) :
    IsDiscreteMonogenicOn ep em {0} (counterexampleMonogenic ep em) := by
  intro x hx
  rw [mem_singleton_iff] at hx
  subst hx
  simp [discreteDirac_apply, gridFwd, gridBwd, counterexampleMonogenic, h.ep_mul_self,
    h.em_mul_self]

/-- **The printed Cauchy integral formula fails** [BDeSSV09, Theorem 4.7, p. 12]: with
`(ψ_B∂̌)E(x − y)` in place of `E(x − y)(ψ_B∂̌)`, it is false for `m = 1`, `B = {0}`, `y = 0`,
the fundamental solution `heavisideFundamental` and the monogenic `counterexampleMonogenic`. -/
theorem not_cauchyIntegral_printed [Nontrivial A] (h : IsForwardBackwardBasis g ep em) :
    ¬ ∀ (B : Set (Fin 1 → ℤ)), B.Finite → ∀ E : (Fin 1 → ℤ) → A,
      (∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin 1 → ℤ) → A) x) →
      ∀ (f : (Fin 1 → ℤ) → A), IsDiscreteMonogenicOn ep em B f → ∀ y ∈ B,
        -f y = ∑ᶠ x, orientedBoundary ep em B x * E (x - y) * f x +
          ∑ᶠ x, gridTension ep em B E x y * f x := by
  intro H
  set e : Fin 1 → ℤ := gridUnit 0
  have hE := heavisideFundamental_isFundamental h
  have hF := isDiscreteMonogenicOn_counterexample h
  have hP := H {0} (finite_singleton 0) _ hE _ hF 0 (mem_singleton 0)
  have hT := cauchyIntegral ep em (finite_singleton 0) hE hF 0
  rw [indicator_of_mem (mem_singleton 0), Pi.one_apply, one_mul] at hT
  rw [hT] at hP
  have hmid := add_right_cancel hP
  simp only [sub_zero] at hmid
  have hz : ∀ x, x ≠ e →
      counterexampleMonogenic ep em x = 0 ∨ heavisideFundamental ep em x = 0 := fun x hx => by
    have hx1 : x 0 ≠ 1 := fun h1 => hx (funext fun i => by fin_cases i; simp [e, h1])
    by_cases hm : x 0 = -1
    · exact .inr (heavisideFundamental_neg_one ep em hm)
    · exact .inl (by simp [counterexampleMonogenic, hx1, hm])
  have hFe : counterexampleMonogenic ep em e = ep 0 := by simp [counterexampleMonogenic, e]
  rw [finsum_eq_single _ e fun x hx => by rcases hz x hx with h0 | h0 <;> simp [h0],
    finsum_eq_single _ e fun x hx => by rcases hz x hx with h0 | h0 <;> simp [h0], hFe] at hmid
  have hc := orientedBoundary_heaviside_commutator ep em
  have := congrArg (· * ep 0) hc
  simp only [sub_mul] at this
  rw [← hmid, sub_self, h.ep_em_ep, mul_assoc (em 0), h.ep_mul_self, mul_zero, sub_zero,
    eq_comm, neg_eq_zero] at this
  exact h.ep_ne_zero 0 this

end Printed

end CliffordAnalysis
