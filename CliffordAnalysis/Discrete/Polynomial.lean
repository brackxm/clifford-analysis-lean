/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Discrete.Dirac
public import ClassicalAnalysis.Grid.AlgebraValuedPolynomial

/-!
# Discrete monogenic polynomials

[BDeSSV09b, §6]: polynomials with values in the algebra `A` of the forward and backward basis
vectors `eⱼ^±` (`AlgPoly K A m` over a field `K` of characteristic zero) under the discrete Dirac
operator `∂ = ∑ⱼ eⱼ⁺Δⱼ⁺ + eⱼ⁻Δⱼ⁻`, compared with the Dirac operator `∂ₓ = ∑ⱼ eⱼ∂ⱼ`,
`eⱼ = eⱼ⁺ + eⱼ⁻`, and the vector variable `x = ∑ⱼ eⱼxⱼ`. Here:

* `discreteDiracPoly` — `∂` on polynomials; `algPolyEval_discreteDiracPoly` — on `ℤᵐ` it is
  `discreteDirac`; `isDiscreteMonogenicPoly_iff` — a polynomial is discrete monogenic on `ℤᵐ`
  iff `∂` kills it;
* `discreteDiracRem` — `∂ − ∂ₓ = ∑ⱼ eⱼ⁺(Δⱼ⁺ − ∂ⱼ) + eⱼ⁻(Δⱼ⁻ − ∂ⱼ)`;
  `polyComp_discreteDiracRem_eq_zero` — **it lowers the degree by two** (Corollary 2);
* `vecDirac_eq_zero_iff` — **a homogeneous polynomial of degree `k` is monogenic iff `∂` turns it
  into a polynomial of degree at most `k − 2`** (Corollary 3);
* `vecDirac_polyComp_eq_zero` — **the top homogeneous part of a discrete monogenic polynomial is
  monogenic** (Proposition 1), `vecDirac_eq_zero_of_discrete` (Corollary 4);
  `exists_monogenic_not_discrete` — the converse fails;
* `exists_unique_completion` — **an inner spherical monogenic `Pₖ` has a unique `Rₖ₋₂` with
  `Pₖ − xRₖ₋₂` discrete monogenic** (Proposition 2); `IsInnerSphericalDiscrete` — the inner
  spherical discrete monogenics (Definition 4); `exists_unique_decomposition` (Theorem 4) and
  `exists_unique_sum` (Corollary 5) — **a discrete monogenic polynomial of degree `k` is uniquely
  `Qₖ + Lₖ₋₁`, and uniquely a sum of inner spherical discrete monogenics of degrees `k, …, 0`**.

The key fact is that `∂ₓx` is a bijection of the homogeneous polynomials of each degree
(`ClassicalAnalysis/Grid/AlgebraValuedPolynomial.lean`), while `∂ − ∂ₓ` lowers degrees by two.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis MvPolynomial Finset TensorProduct

namespace CliffordAnalysis

variable {m : ℕ} {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-! ## The discrete Dirac operator on polynomials -/

/-- **The discrete Dirac operator on polynomials** `∂ = ∑ⱼ eⱼ⁺Δⱼ⁺ + eⱼ⁻Δⱼ⁻`. -/
def discreteDiracPoly (ep em : Fin m → A) : AlgPoly K A m →ₗ[K] AlgPoly K A m :=
  ∑ j, (coefMul (ep j) ∘ₗ polyLift (polyFwd j) + coefMul (em j) ∘ₗ polyLift (polyBwd j))

/-- **`∂ − ∂ₓ = ∑ⱼ eⱼ⁺(Δⱼ⁺ − ∂ⱼ) + eⱼ⁻(Δⱼ⁻ − ∂ⱼ)`**. -/
def discreteDiracRem (ep em : Fin m → A) : AlgPoly K A m →ₗ[K] AlgPoly K A m :=
  ∑ j, (coefMul (ep j) ∘ₗ polyLift (polyFwd j - (pderiv j).toLinearMap) +
    coefMul (em j) ∘ₗ polyLift (polyBwd j - (pderiv j).toLinearMap))

/-- **`∂ = ∂ₓ + (∂ − ∂ₓ)`** with `eⱼ = eⱼ⁺ + eⱼ⁻`. -/
theorem discreteDiracPoly_eq (ep em : Fin m → A) (Q : AlgPoly K A m) :
    discreteDiracPoly ep em Q = vecDirac (fun j => ep j + em j) Q + discreteDiracRem ep em Q := by
  simp only [discreteDiracPoly, discreteDiracRem, vecDirac, LinearMap.sum_apply,
    LinearMap.add_apply, LinearMap.comp_apply, polyLift_sub, map_sub,
    coefMul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  abel

/-- On `ℤᵐ`, `∂` on polynomials is `discreteDirac`. -/
theorem algPolyEval_discreteDiracPoly (ep em : Fin m → A) (Q : AlgPoly K A m) :
    algPolyEval (discreteDiracPoly ep em Q) = discreteDirac ep em (algPolyEval Q) := by
  funext x
  simp only [discreteDiracPoly, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.comp_apply, map_sum, map_add, Finset.sum_apply, Pi.add_apply, algPolyEval_coefMul,
    algPolyEval_polyFwd, algPolyEval_polyBwd, discreteDirac_apply]

/-- **A discrete monogenic polynomial**: discrete monogenic in all of `ℤᵐ` [BDeSSV09b, §6]. -/
def IsDiscreteMonogenicPoly (ep em : Fin m → A) (Q : AlgPoly K A m) : Prop :=
  IsDiscreteMonogenicOn ep em Set.univ (algPolyEval Q)

/-- A polynomial is discrete monogenic iff `∂` kills it. -/
theorem isDiscreteMonogenicPoly_iff [CharZero K] (ep em : Fin m → A) (Q : AlgPoly K A m) :
    IsDiscreteMonogenicPoly ep em Q ↔ discreteDiracPoly ep em Q = 0 := by
  rw [IsDiscreteMonogenicPoly, isDiscreteMonogenicOn_iff]
  constructor
  · intro h
    apply algPolyEval_injective (K := K)
    rw [algPolyEval_discreteDiracPoly, map_zero]
    funext x
    exact h x (Set.mem_univ x)
  · intro h x _
    rw [← algPolyEval_discreteDiracPoly, h, map_zero, Pi.zero_apply]

/-! ## Degrees -/

theorem polyComp_coefMul_polyLift_eq_zero (a : A)
    {L : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K}
    (hL : ∀ n i p, i < n + 2 → homogeneousComponent n (L (homogeneousComponent i p)) = 0)
    {Q : AlgPoly K A m} {N n : ℕ} (hQ : IsAlgPolyDegLE Q N) (hn : N < n + 2) :
    polyComp n (coefMul a (polyLift L Q)) = 0 := by
  rw [polyComp_coefMul, polyComp_polyLift_eq_zero hL hQ hn, map_zero]

/-- **[BDeSSV09b, Corollary 2], p. 66**: `∂ − ∂ₓ` lowers the degree by two: the components of
degree `n` of `(∂ − ∂ₓ)Q` vanish when `Q` has degree below `n + 2`. -/
theorem polyComp_discreteDiracRem_eq_zero (ep em : Fin m → A) {Q : AlgPoly K A m} {N n : ℕ}
    (hQ : IsAlgPolyDegLE Q N) (hn : N < n + 2) : polyComp n (discreteDiracRem ep em Q) = 0 := by
  rw [discreteDiracRem, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hf : ∀ n i p, i < n + 2 → homogeneousComponent n
      ((polyFwd j - (pderiv j).toLinearMap : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
        (homogeneousComponent i p)) = 0 := by
    intro n i p hi
    rw [LinearMap.sub_apply]
    exact homogeneousComponent_polyFwd_sub_pderiv j hi p
  have hb : ∀ n i p, i < n + 2 → homogeneousComponent n
      ((polyBwd j - (pderiv j).toLinearMap : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
        (homogeneousComponent i p)) = 0 := by
    intro n i p hi
    rw [LinearMap.sub_apply]
    exact homogeneousComponent_polyBwd_sub_pderiv j hi p
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_add,
    polyComp_coefMul_polyLift_eq_zero _ hf hQ hn, polyComp_coefMul_polyLift_eq_zero _ hb hQ hn,
    add_zero]

theorem polyComp_vecDirac_of_mem (e : Fin m → A) {k n : ℕ} {Q : AlgPoly K A m}
    (hQ : Q ∈ homogSubmodule K A m k) :
    polyComp n (vecDirac e Q) = if n + 1 = k then vecDirac e Q else 0 := by
  rw [polyComp_vecDirac]
  split_ifs with h
  · rw [h, polyComp_of_mem hQ]
  · rw [hQ (n + 1) h, map_zero]

/-- `∂ₓ` kills the constants. -/
theorem vecDirac_of_mem_zero (e : Fin m → A) {Q : AlgPoly K A m}
    (hQ : Q ∈ homogSubmodule K A m 0) : vecDirac e Q = 0 :=
  eq_zero_of_polyComp fun n => by rw [polyComp_vecDirac, hQ (n + 1) (by omega), map_zero]

/-- **[BDeSSV09b, Corollary 3], p. 66**: a homogeneous polynomial of degree `k` is monogenic iff
`∂` turns it into a polynomial of degree at most `k − 2` (its components of degree `n` vanish for
`k < n + 2`). -/
theorem vecDirac_eq_zero_iff (ep em : Fin m → A) {k : ℕ} {Q : AlgPoly K A m}
    (hQ : Q ∈ homogSubmodule K A m k) :
    vecDirac (fun j => ep j + em j) Q = 0 ↔
      ∀ n, k < n + 2 → polyComp n (discreteDiracPoly ep em Q) = 0 := by
  have hrem : ∀ n, k < n + 2 → polyComp n (discreteDiracRem ep em Q) = 0 := fun n hn =>
    polyComp_discreteDiracRem_eq_zero ep em (isAlgPolyDegLE_of_mem hQ) hn
  constructor
  · intro h n hn
    rw [discreteDiracPoly_eq, map_add, hrem n hn, add_zero, polyComp_vecDirac_of_mem _ hQ, h,
      ite_self]
  · intro h
    rcases k with _ | k
    · exact vecDirac_of_mem_zero _ hQ
    · have := h k (by omega)
      rw [discreteDiracPoly_eq, map_add, hrem k (by omega), add_zero,
        polyComp_vecDirac_of_mem _ hQ] at this
      simpa using this

/-- **[BDeSSV09b, Proposition 1], pp. 66–67**: if `Lₖ = Pₖ + Rₖ₋₁` (degree at most `k`, `Pₖ` its
homogeneous part of degree `k`) is discrete monogenic, then `∂ₓPₖ = 0`. -/
theorem vecDirac_polyComp_eq_zero (ep em : Fin m → A) {k : ℕ} {L : AlgPoly K A m}
    (hL : IsAlgPolyDegLE L k) (h0 : discreteDiracPoly ep em L = 0) :
    vecDirac (fun j => ep j + em j) (polyComp k L) = 0 := by
  rcases k with _ | k
  · exact vecDirac_of_mem_zero _ (polyComp_mem_homogSubmodule 0 L)
  · have := congrArg (polyComp k) h0
    rwa [discreteDiracPoly_eq, map_add, polyComp_discreteDiracRem_eq_zero ep em hL (by omega),
      add_zero, polyComp_vecDirac, map_zero] at this

/-- **[BDeSSV09b, Corollary 4], p. 67**: a homogeneous discrete monogenic polynomial is an inner
spherical monogenic. -/
theorem vecDirac_eq_zero_of_discrete (ep em : Fin m → A) {k : ℕ} {Q : AlgPoly K A m}
    (hQ : Q ∈ homogSubmodule K A m k) (h0 : discreteDiracPoly ep em Q = 0) :
    vecDirac (fun j => ep j + em j) Q = 0 := by
  rw [← polyComp_of_mem hQ]
  exact vecDirac_polyComp_eq_zero ep em (isAlgPolyDegLE_of_mem hQ) h0

/-! ## Completing an inner spherical monogenic -/

section Completion

variable (ep em : Fin m → A)

/-- From the degree of `R` on, the components of `∂(xR)` are those of `∂ₓx` applied to `R`. -/
theorem polyComp_discreteDiracPoly_vecPos {R : AlgPoly K A m} {N n : ℕ} (hR : IsAlgPolyDegLE R N)
    (hn : N ≤ n) :
    polyComp n (discreteDiracPoly ep em (vecPos (fun j => ep j + em j) R)) =
      vecDirac (fun j => ep j + em j) (vecPos (fun j => ep j + em j) (polyComp n R)) := by
  rw [discreteDiracPoly_eq, map_add,
    polyComp_discreteDiracRem_eq_zero ep em hR.vecPos (by omega), add_zero, polyComp_vecDirac,
    polyComp_succ_vecPos]

/-- `∂(xR)` has the degree of `R`. -/
theorem isAlgPolyDegLE_discreteDiracPoly_vecPos {R : AlgPoly K A m} {N : ℕ}
    (hR : IsAlgPolyDegLE R N) :
    IsAlgPolyDegLE (discreteDiracPoly ep em (vecPos (fun j => ep j + em j) R)) N := fun n hn => by
  rw [polyComp_discreteDiracPoly_vecPos ep em hR hn.le, hR n hn, map_zero, map_zero]

/-- A polynomial of degree below `k − 1` gives `xR` of degree below `k`. -/
theorem isAlgPolyDegLT_vecPos_pred {R : AlgPoly K A m} {k : ℕ} (hR : IsAlgPolyDegLT R (k - 1)) :
    IsAlgPolyDegLT (vecPos (fun j => ep j + em j) R) k := by
  rcases k with _ | k
  · rw [isAlgPolyDegLT_zero_iff.1 hR, map_zero]; exact isAlgPolyDegLT_zero_iff.2 rfl
  · exact hR.vecPos

variable [CharZero K] {g : K} {ep em} (h : IsForwardBackwardBasis g ep em)
include h

/-- If `∂(xR) = 0`, the top component of `R` vanishes (`m ≥ 1`). -/
theorem polyComp_eq_zero_of_discreteDiracPoly_vecPos (hm : 0 < m) {R : AlgPoly K A m} {N : ℕ}
    (hR : IsAlgPolyDegLE R N) (h0 : discreteDiracPoly ep em (vecPos (fun j => ep j + em j) R) = 0) :
    polyComp N R = 0 :=
  vecDirac_vecPos_injective h.sum_mul_self (fun _ _ hjl => h.sum_anticomm hjl) hm
    (polyComp_mem_homogSubmodule N R)
    (by rw [← polyComp_discreteDiracPoly_vecPos ep em hR le_rfl, h0, map_zero])

/-- **`R ↦ ∂(xR)` is injective** (`m ≥ 1`). -/
theorem eq_zero_of_discreteDiracPoly_vecPos (hm : 0 < m) (N : ℕ) :
    ∀ R : AlgPoly K A m, IsAlgPolyDegLE R N →
      discreteDiracPoly ep em (vecPos (fun j => ep j + em j) R) = 0 → R = 0 := by
  induction N with
  | zero =>
    intro R hR h0
    exact isAlgPolyDegLT_zero_iff.1
      (hR.isAlgPolyDegLT (polyComp_eq_zero_of_discreteDiracPoly_vecPos h hm hR h0))
  | succ N ih =>
    intro R hR h0
    exact ih R (isAlgPolyDegLT_succ_iff.1
      (hR.isAlgPolyDegLT (polyComp_eq_zero_of_discreteDiracPoly_vecPos h hm hR h0))) h0

/-- **`R ↦ ∂(xR)` is injective** (`m ≥ 1`). -/
theorem eq_of_discreteDiracPoly_vecPos_eq (hm : 0 < m) {R R' : AlgPoly K A m}
    (he : discreteDiracPoly ep em (vecPos (fun j => ep j + em j) R) =
      discreteDiracPoly ep em (vecPos (fun j => ep j + em j) R')) : R = R' := by
  obtain ⟨N, hN⟩ := exists_isPolyDegLE (R - R')
  refine sub_eq_zero.1 (eq_zero_of_discreteDiracPoly_vecPos h hm N _ hN ?_)
  rw [map_sub, map_sub, he, sub_self]

/-- One step of inverting `R ↦ ∂(xR)`: for `F` of degree at most `N` there is a homogeneous `S`
of degree `N` with `F − ∂(xS)` of degree below `N` (`m ≥ 1`). -/
theorem exists_isAlgPolyDegLT_sub_discreteDiracPoly_vecPos (hm : 0 < m) {N : ℕ}
    {F : AlgPoly K A m} (hF : IsAlgPolyDegLE F N) :
    ∃ S ∈ homogSubmodule K A m N,
      IsAlgPolyDegLT (F - discreteDiracPoly ep em (vecPos (fun j => ep j + em j) S)) N := by
  obtain ⟨S, hS, hTS⟩ := exists_vecDirac_vecPos_eq h.sum_mul_self
    (fun _ _ hjl => h.sum_anticomm hjl) hm (polyComp_mem_homogSubmodule N F)
  have hSN := isAlgPolyDegLE_of_mem hS
  refine ⟨S, hS, (hF.sub (isAlgPolyDegLE_discreteDiracPoly_vecPos ep em hSN)).isAlgPolyDegLT ?_⟩
  rw [map_sub, polyComp_discreteDiracPoly_vecPos ep em hSN le_rfl, polyComp_of_mem hS, hTS,
    sub_self]

/-- **`R ↦ ∂(xR)` maps the polynomials of degree at most `N` onto themselves** (`m ≥ 1`). -/
theorem exists_discreteDiracPoly_vecPos_eq (hm : 0 < m) (N : ℕ) :
    ∀ F : AlgPoly K A m, IsAlgPolyDegLE F N → ∃ R, IsAlgPolyDegLE R N ∧
      discreteDiracPoly ep em (vecPos (fun j => ep j + em j) R) = F := by
  induction N with
  | zero =>
    intro F hF
    obtain ⟨S, hS, hFS⟩ := exists_isAlgPolyDegLT_sub_discreteDiracPoly_vecPos h hm hF
    exact ⟨S, isAlgPolyDegLE_of_mem hS, (sub_eq_zero.1 (isAlgPolyDegLT_zero_iff.1 hFS)).symm⟩
  | succ N ih =>
    intro F hF
    obtain ⟨S, hS, hFS⟩ := exists_isAlgPolyDegLT_sub_discreteDiracPoly_vecPos h hm hF
    obtain ⟨R', hR', hWR'⟩ := ih _ (isAlgPolyDegLT_succ_iff.1 hFS)
    refine ⟨S + R', (isAlgPolyDegLE_of_mem hS).add (hR'.mono (by omega)), ?_⟩
    rw [map_add, map_add, hWR']
    abel

/-- The completion of an inner spherical monogenic exists. -/
theorem exists_completion (hm : 0 < m) {k : ℕ} {P : AlgPoly K A m}
    (hP : P ∈ homogSubmodule K A m k) (hDP : vecDirac (fun j => ep j + em j) P = 0) :
    ∃ R : AlgPoly K A m, IsAlgPolyDegLT R (k - 1) ∧
      discreteDiracPoly ep em (P - vecPos (fun j => ep j + em j) R) = 0 := by
  have hdP : discreteDiracPoly ep em P = discreteDiracRem ep em P := by
    rw [discreteDiracPoly_eq, hDP, zero_add]
  by_cases hk : k < 2
  · refine ⟨0, isAlgPolyDegLT_zero_iff.2 rfl |>.mono (Nat.zero_le _), ?_⟩
    rw [map_zero, sub_zero, hdP]
    exact eq_zero_of_polyComp fun n =>
      polyComp_discreteDiracRem_eq_zero ep em (isAlgPolyDegLE_of_mem hP) (by omega)
  · obtain ⟨R, hR, hWR⟩ := exists_discreteDiracPoly_vecPos_eq h hm (k - 2)
      (discreteDiracRem ep em P) fun n hn =>
        polyComp_discreteDiracRem_eq_zero ep em (isAlgPolyDegLE_of_mem hP) (by omega)
    refine ⟨R, fun n hn => hR n (by omega), ?_⟩
    rw [map_sub, hWR, hdP, sub_self]

/-- The completion of `P` is unique among all polynomials `R` (`m ≥ 1`). -/
theorem completion_unique (hm : 0 < m) {P R R' : AlgPoly K A m}
    (hR : discreteDiracPoly ep em (P - vecPos (fun j => ep j + em j) R) = 0)
    (hR' : discreteDiracPoly ep em (P - vecPos (fun j => ep j + em j) R') = 0) : R = R' := by
  rw [map_sub, sub_eq_zero] at hR hR'
  exact eq_of_discreteDiracPoly_vecPos_eq h hm (hR.symm.trans hR')

/-- **[BDeSSV09b, Proposition 2], p. 67**: for an inner spherical monogenic `Pₖ` of degree `k`
there is a unique polynomial `Rₖ₋₂` of degree at most `k − 2` (below `k − 1`; zero for `k < 2`)
with `Qₖ = Pₖ − xRₖ₋₂` discrete monogenic (`m ≥ 1`). -/
theorem exists_unique_completion (hm : 0 < m) {k : ℕ} {P : AlgPoly K A m}
    (hP : P ∈ homogSubmodule K A m k) (hDP : vecDirac (fun j => ep j + em j) P = 0) :
    ∃! R : AlgPoly K A m, IsAlgPolyDegLT R (k - 1) ∧
      discreteDiracPoly ep em (P - vecPos (fun j => ep j + em j) R) = 0 := by
  obtain ⟨R, hR⟩ := exists_completion h hm hP hDP
  exact ⟨R, hR, fun R' hR' => completion_unique h hm hR'.2 hR.2⟩

end Completion

/-! ## Inner spherical discrete monogenics -/

/-- **[BDeSSV09b, Definition 4], p. 67**: an inner spherical discrete monogenic of degree `k` is a
discrete monogenic `Qₖ = Pₖ − xRₖ₋₂` with `Pₖ` an inner spherical monogenic of degree `k` and
`Rₖ₋₂` of degree at most `k − 2` (below `k − 1`). -/
def IsInnerSphericalDiscrete (ep em : Fin m → A) (k : ℕ) (Q : AlgPoly K A m) : Prop :=
  ∃ P R : AlgPoly K A m, P ∈ homogSubmodule K A m k ∧
    vecDirac (fun j => ep j + em j) P = 0 ∧ IsAlgPolyDegLT R (k - 1) ∧
    Q = P - vecPos (fun j => ep j + em j) R ∧ discreteDiracPoly ep em Q = 0

section InnerSpherical

theorem isInnerSphericalDiscrete_iff (ep em : Fin m → A) (k : ℕ) (Q : AlgPoly K A m) :
    IsInnerSphericalDiscrete ep em k Q ↔ ∃ P R : AlgPoly K A m, P ∈ homogSubmodule K A m k ∧
      vecDirac (fun j => ep j + em j) P = 0 ∧ IsAlgPolyDegLT R (k - 1) ∧
      Q = P - vecPos (fun j => ep j + em j) R ∧ discreteDiracPoly ep em Q = 0 :=
  Iff.rfl

variable {ep em : Fin m → A}

/-- The homogeneous part of degree `k` of `Pₖ − xRₖ₋₂` is `Pₖ`. -/
theorem polyComp_sub_vecPos {k : ℕ} {P R : AlgPoly K A m} (hP : P ∈ homogSubmodule K A m k)
    (hR : IsAlgPolyDegLT R (k - 1)) :
    polyComp k (P - vecPos (fun j => ep j + em j) R) = P := by
  rw [map_sub, polyComp_of_mem hP, isAlgPolyDegLT_vecPos_pred ep em hR k le_rfl, sub_zero]

theorem IsInnerSphericalDiscrete.isPolyDegLT {k : ℕ} {Q : AlgPoly K A m}
    (hQ : IsInnerSphericalDiscrete ep em k Q) : IsAlgPolyDegLT Q (k + 1) := by
  obtain ⟨P, R, hP, -, hR, rfl, -⟩ := hQ
  exact (isAlgPolyDegLT_succ_iff.2 (isAlgPolyDegLE_of_mem hP)).sub
    ((isAlgPolyDegLT_vecPos_pred ep em hR).mono (by omega))

theorem IsInnerSphericalDiscrete.discreteDiracPoly_eq_zero {k : ℕ} {Q : AlgPoly K A m}
    (hQ : IsInnerSphericalDiscrete ep em k Q) : discreteDiracPoly ep em Q = 0 := by
  obtain ⟨P, R, -, -, -, -, h0⟩ := hQ
  exact h0

/-- A sum of inner spherical discrete monogenics of degrees at most `k`. -/
theorem isAlgPolyDegLT_sum {k : ℕ} {Q : ℕ → AlgPoly K A m}
    (hQ : ∀ j ≤ k, IsInnerSphericalDiscrete ep em j (Q j)) :
    IsAlgPolyDegLT (∑ j ∈ Finset.range (k + 1), Q j) (k + 1) ∧
      discreteDiracPoly ep em (∑ j ∈ Finset.range (k + 1), Q j) = 0 := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun j hj =>
      (hQ j (by simp at hj; omega)).isPolyDegLT n (by simp at hj; omega)
  · rw [map_sum]
    exact Finset.sum_eq_zero fun j hj =>
      (hQ j (by simp at hj; omega)).discreteDiracPoly_eq_zero

variable [CharZero K] {g : K} (h : IsForwardBackwardBasis g ep em)
include h

/-- **[BDeSSV09b, Theorem 4], p. 67**: a discrete monogenic polynomial `Lₖ` of degree at most `k`
is uniquely `Lₖ = Qₖ + Lₖ₋₁` with `Qₖ` an inner spherical discrete monogenic of degree `k` and
`Lₖ₋₁` a discrete monogenic polynomial of degree at most `k − 1` (below `k`) (`m ≥ 1`). -/
theorem exists_unique_decomposition (hm : 0 < m) {k : ℕ} {L : AlgPoly K A m}
    (hL : IsAlgPolyDegLT L (k + 1)) (h0 : discreteDiracPoly ep em L = 0) :
    ∃! Q : AlgPoly K A m, IsInnerSphericalDiscrete ep em k Q ∧ IsAlgPolyDegLT (L - Q) k ∧
      discreteDiracPoly ep em (L - Q) = 0 := by
  have hLe : IsAlgPolyDegLE L k := isAlgPolyDegLT_succ_iff.1 hL
  have hDP := vecDirac_polyComp_eq_zero ep em hLe h0
  have hP := polyComp_mem_homogSubmodule k L
  obtain ⟨R, hR, hQ0⟩ := exists_completion h hm hP hDP
  refine ⟨polyComp k L - vecPos (fun j => ep j + em j) R,
    ⟨⟨_, R, hP, hDP, hR, rfl, hQ0⟩, fun n hn => ?_, by rw [map_sub, h0, hQ0, sub_self]⟩, ?_⟩
  · rcases Nat.lt_or_ge k n with h' | h'
    · rw [map_sub, hL n h', (IsInnerSphericalDiscrete.isPolyDegLT (ep := ep) (em := em)
        ⟨_, R, hP, hDP, hR, rfl, hQ0⟩) n h', sub_self]
    · rw [show n = k by omega, map_sub, polyComp_sub_vecPos hP hR, sub_self]
  · rintro Q ⟨⟨P', R', hP', hDP', hR', rfl, hQ'⟩, hLQ, -⟩
    have hPP : P' = polyComp k L := by
      have := hLQ k le_rfl
      rw [map_sub, polyComp_sub_vecPos hP' hR', sub_eq_zero] at this
      exact this.symm
    subst hPP
    rw [completion_unique h hm hQ' hQ0]

/-- **[BDeSSV09b, Corollary 5], p. 67**, existence: a discrete monogenic polynomial `Lₖ` of degree
at most `k` is `Qₖ + Qₖ₋₁ + ⋯ + Q₀` with `Qⱼ` inner spherical discrete monogenics of degree `j`
(`m ≥ 1`). -/
theorem exists_sum (hm : 0 < m) (k : ℕ) :
    ∀ L : AlgPoly K A m, IsAlgPolyDegLT L (k + 1) → discreteDiracPoly ep em L = 0 →
      ∃ Q : ℕ → AlgPoly K A m, (∀ j ≤ k, IsInnerSphericalDiscrete ep em j (Q j)) ∧
        L = ∑ j ∈ Finset.range (k + 1), Q j := by
  induction k with
  | zero =>
    intro L hL h0
    obtain ⟨Q, ⟨hQ, hLQ, -⟩, -⟩ := exists_unique_decomposition h hm hL h0
    refine ⟨fun _ => Q, fun j hj => by rw [show j = 0 by omega]; exact hQ, ?_⟩
    rw [Finset.sum_range_one, ← sub_eq_zero]
    exact isAlgPolyDegLT_zero_iff.1 hLQ
  | succ k ih =>
    intro L hL h0
    obtain ⟨Q, ⟨hQ, hLQ, hLQ0⟩, -⟩ := exists_unique_decomposition h hm hL h0
    obtain ⟨Q', hQ', hsum⟩ := ih (L - Q) hLQ hLQ0
    refine ⟨fun j => if j = k + 1 then Q else Q' j, fun j hj => ?_, ?_⟩
    · dsimp only
      split_ifs with hjk
      · rw [hjk]; exact hQ
      · exact hQ' j (by omega)
    · have h2 : ∀ j ∈ Finset.range (k + 1), (if j = k + 1 then Q else Q' j) = Q' j :=
        fun j hj => by simp at hj; simp [show j ≠ k + 1 by omega]
      rw [Finset.sum_range_succ, Finset.sum_congr rfl h2, ← hsum]
      simp

/-- **[BDeSSV09b, Corollary 5], p. 67**, uniqueness: the inner spherical discrete monogenics
`Qₖ, …, Q₀` summing to a polynomial are unique (`m ≥ 1`). -/
theorem sum_unique (hm : 0 < m) (k : ℕ) :
    ∀ Q Q' : ℕ → AlgPoly K A m, (∀ j ≤ k, IsInnerSphericalDiscrete ep em j (Q j)) →
      (∀ j ≤ k, IsInnerSphericalDiscrete ep em j (Q' j)) →
      ∑ j ∈ Finset.range (k + 1), Q j = ∑ j ∈ Finset.range (k + 1), Q' j →
      ∀ j ≤ k, Q j = Q' j := by
  induction k with
  | zero =>
    intro Q Q' _ _ hs j hj
    rw [show j = 0 by omega]
    simpa using hs
  | succ k ih =>
    intro Q Q' hQ hQ' hs
    obtain ⟨hL, h0⟩ := isAlgPolyDegLT_sum hQ
    have hrest : ∀ (F : ℕ → AlgPoly K A m), (∀ j ≤ k + 1, IsInnerSphericalDiscrete ep em j (F j)) →
        IsAlgPolyDegLT (∑ j ∈ Finset.range (k + 1 + 1), F j - F (k + 1)) (k + 1) ∧
          discreteDiracPoly ep em (∑ j ∈ Finset.range (k + 1 + 1), F j - F (k + 1)) = 0 := by
      intro F hF
      rw [Finset.sum_range_succ, add_sub_cancel_right]
      exact isAlgPolyDegLT_sum fun j hj => hF j (by omega)
    have htop : Q (k + 1) = Q' (k + 1) := by
      obtain ⟨_, -, huniq⟩ := exists_unique_decomposition h hm hL h0
      have e1 := huniq (Q (k + 1)) ⟨hQ (k + 1) le_rfl, (hrest Q hQ).1, (hrest Q hQ).2⟩
      have e2 := huniq (Q' (k + 1)) ⟨hQ' (k + 1) le_rfl, by rw [hs]; exact (hrest Q' hQ').1,
        by rw [hs]; exact (hrest Q' hQ').2⟩
      rw [e1, e2]
    have hs' : ∑ j ∈ Finset.range (k + 1), Q j = ∑ j ∈ Finset.range (k + 1), Q' j := by
      rw [Finset.sum_range_succ Q (k + 1), Finset.sum_range_succ Q' (k + 1), htop] at hs
      exact add_right_cancel hs
    intro j hj
    rcases Nat.lt_or_ge j (k + 1) with h' | h'
    · exact ih Q Q' (fun i hi => hQ i (by omega)) (fun i hi => hQ' i (by omega)) hs' j
        (by omega)
    · rw [show j = k + 1 by omega]; exact htop

end InnerSpherical

/-! ## The converse of Corollary 4 fails -/

section Example

/-- The inner spherical monogenic `x₁² − x₂² + 2x₁x₂ e₂e₁` of degree `2` in the Clifford model
(`m = 2`). -/
def monogenicExample (g : K) : AlgPoly K (CliffordAlgebra (fbForm (m := 2) g)) 2 :=
  (1 : CliffordAlgebra (fbForm (m := 2) g)) ⊗ₜ (X 0 ^ 2 - X 1 ^ 2) +
    ((fbPlus g 1 + fbMinus g 1) * (fbPlus g 0 + fbMinus g 0)) ⊗ₜ (2 * X 0 * X 1)

theorem monogenicExample_mem (g : K) :
    monogenicExample g ∈ homogSubmodule K (CliffordAlgebra (fbForm (m := 2) g)) 2 2 := by
  have h1 : (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) K).IsHomogeneous 2 :=
    (isHomogeneous_X_pow 0 2).sub (isHomogeneous_X_pow 1 2)
  have h2 : (2 * X 0 * X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 2 := by
    have := ((isHomogeneous_C (Fin 2) (2 : K)).mul (isHomogeneous_X K (0 : Fin 2))).mul
      (isHomogeneous_X K (1 : Fin 2))
    simpa [map_ofNat] using this
  intro n hn
  simp [monogenicExample, polyComp, homogeneousComponent_of_mem h1,
    homogeneousComponent_of_mem h2, hn]

/-- `x₁² − x₂² + 2x₁x₂ e₂e₁` is monogenic. -/
theorem vecDirac_monogenicExample (g : K) :
    vecDirac (fun j => fbPlus g j + fbMinus g j) (monogenicExample g) = 0 := by
  have h := isForwardBackwardBasis_fb (m := 2) g
  set e : Fin 2 → CliffordAlgebra (fbForm (m := 2) g) := fun j => fbPlus g j + fbMinus g j
  have h0 := h.sum_mul_self 0
  have h1 := h.sum_mul_self 1
  have h01 := h.sum_anticomm (j := 0) (k := 1) (by decide)
  have a1 : e 0 * (e 1 * e 0) = e 1 := by
    have : e 0 * e 1 = -(e 1 * e 0) := eq_neg_of_add_eq_zero_left h01
    rw [← mul_assoc, this, neg_mul, mul_assoc, h0]; simp
  have a2 : e 1 * (e 1 * e 0) = -e 0 := by rw [← mul_assoc, h1]; simp
  have hc : ∀ j, pderiv j (2 : MvPolynomial (Fin 2) K) = 0 := fun j => by
    have := (pderiv j).map_algebraMap (2 : K)
    rwa [map_ofNat] at this
  simp only [monogenicExample, map_add, vecDirac_tmul, Fin.sum_univ_two, mul_one]
  simp only [map_sub, pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), Derivation.leibniz_pow, Derivation.leibniz]
  simp only [e] at a1 a2
  rw [a1, a2]
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, nsmul_eq_mul, Nat.cast_ofNat, sub_zero,
    zero_sub, tmul_neg, neg_tmul]
  simp only [hc, mul_zero, add_zero, e, show 2 - 1 = 1 from rfl, pow_one]
  abel_nf
  rw [mul_comm (X 1 : MvPolynomial (Fin 2) K) 2, neg_one_smul, neg_add_cancel]

/-- `∂[x₁² − x₂² + 2x₁x₂ e₂e₁](0) = B₁ − B₂`. -/
theorem discreteDirac_monogenicExample (g : K) :
    discreteDirac (fbPlus g) (fbMinus g) (algPolyEval (monogenicExample g)) 0 =
      (fbPlus g 0 - fbMinus g 0) - (fbPlus g 1 - fbMinus g 1) := by
  rw [discreteDirac_apply, Fin.sum_univ_two]
  simp [monogenicExample, gridFwd_apply, gridBwd_apply, gridPolyFun, Pi.single_apply]
  abel

/-- `B₁ ≠ B₂` in the Clifford model. -/
theorem curv_sub_curv_ne_zero [CharZero K] (g : K) :
    (fbPlus (m := 2) g 0 - fbMinus g 0) - (fbPlus g 1 - fbMinus g 1) ≠ 0 := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  intro h0
  have := Fintype.linearIndependent_iff.1 (linearIndependent_fb (m := 2) g)
    (Sum.elim ![1, -1] ![-1, 1]) (by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Sum.elim_inl, Sum.elim_inr]
      simp
      rw [← h0]; abel) (Sum.inl 0)
  simp at this

/-- **[BDeSSV09b, §6], p. 67**: the converse of Corollary 4 fails: in the Clifford model with
`m = 2`, `x₁² − x₂² + 2x₁x₂ e₂e₁` is an inner spherical monogenic of degree `2` that is not
discrete monogenic. -/
theorem exists_monogenic_not_discrete [CharZero K] (g : K) :
    ∃ P ∈ homogSubmodule K (CliffordAlgebra (fbForm (m := 2) g)) 2 2,
      vecDirac (fun j => fbPlus g j + fbMinus g j) P = 0 ∧
        ¬ IsDiscreteMonogenicPoly (fbPlus g) (fbMinus g) P := by
  refine ⟨monogenicExample g, monogenicExample_mem g, vecDirac_monogenicExample g, fun h => ?_⟩
  have := h 0 (Set.mem_univ _)
  rw [discreteDirac_monogenicExample] at this
  exact curv_sub_curv_ne_zero g this

end Example

end CliffordAnalysis
