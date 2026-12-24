/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRhamAction

/-!
# A highest weight vector in `H^s_k`

[DLS11, Theorem 2] identifies `H^s_k` (the `k`-homogeneous `Cl^s_m`-valued solutions of
`d P = d* P = 0`, `hodgeDeRhamSubmodule m s k`) with the irreducible `O(m)`-module `V(λ^s_k, ±1)`,
`λ^s_k = (k + 1, 1, …, 1, 0, …, 0)` with `s` nonzero entries, `1 ≤ s ≤ ⌊m/2⌋`. The library has no
highest weight classification, so this file proves the concrete content of the statement: `H^s_k`
contains a highest weight vector of weight `λ^s_k`, namely (real indices from `0`)
`w = (x₀ + i x₁)^k (e₀ + i e₁)(e₂ + i e₃) ⋯ (e_{2s−2} + i e_{2s−1})`, given by its real and
imaginary parts `(Re w, Im w) = hodgeHighestWeight m s k`.

* `hodgeHighestWeight_mem_hodgeDeRham` — **`Re w`, `Im w ∈ H^s_k`** for `1 ≤ s`, `2s ≤ m`;
  `hodgeHighestWeight_fst_ne_zero` — `Re w ≠ 0`.
* `spinConj_spinRotor_hodgeHighestWeight` — **the torus weights**: the rotor of the plane
  `(e_{2l}, e_{2l+1})` multiplies `w` by `e^{−i λ_l t}`, `λ_l = hodgeWeight s k l`
  (`k + 1`, then `1` for `l < s`, then `0`), as two real equations.
* `hodgeRotationGenerator i j = Ω_{ij}`, `Ω_{ij} F = ½ (eᵢ eⱼ F − F eᵢ eⱼ) − L_{ij} F`, and
  `hasDerivAt_spinConj_spinRotor` — it is the derivative at `t = 0` of the conjugation action
  along the rotor.
* `complexPairApply_hodgeRaisingSum`, `complexPairApply_hodgeRaisingDiff`,
  `complexPairApply_hodgeRaisingShort` — **the positive root vectors kill `w`**:
  `E_{ε_a + ε_b} = Ω(ν_a, ν_b)`, `E_{ε_a − ε_b} = Ω(ν_a, ν̄_b)` (`a < b`) and, for `m` odd,
  `E_{ε_a} = Ω(ν_a, e_{m−1})`, with `ν_a = e_{2a} + i e_{2a+1}` and `Ω(u, v) = ∑ uᵢ vⱼ Ω_{ij}`
  extended complex-linearly; each statement is a pair of real equations
  (`complexPairApply`).

## The argument

Complex numbers enter only as pairs (`complexPairMul`, `complexPairPow`, `complexPairProd`,
`complexPairRotate` for `e^{−iθ}`, `complexPairTmul` for the tensor product). `Re w`, `Im w` are
`Cl^s_m`-valued since `ν₀ ⋯ ν_{s−1}` spans monomials of distinct generators, and `∂ w = 0` since
`∂ (z^k ν₀) = k z^{k−1} ν₀ ν₀ = 0`. The rotor conjugation is an algebra automorphism of
`Cl_{0,m}` and a substitution on the polynomial factor, both rotating `(e_{2l}, e_{2l+1})` and
`(x_{2l}, x_{2l+1})` by `e^{−it}`, so `w` picks up one factor `e^{−it}` from each of `z^k` and
`ν_l`. The `Ω_{ij}` are derivations on `Cl_{0,m}` and on `ℝ[x]`, acting on generators and
coordinates by `vₖ ↦ δ_{ki} vⱼ − δ_{kj} vᵢ`; so a root vector kills `w` as soon as it kills each
factor, except `Ω(ν_a, ν̄_b)`, which sends `ν_b` to `−2 ν_a`, where `ν_a² = 0` and `ν_a`
anticommutes with the other factors.

## What is not here

The uniqueness half of the identification `H^s_k ≅ V(λ^s_k, ±1)`: that an irreducible module is
determined up to isomorphism by its highest weight (the Cartan–Weyl theorem for `so(m)`), and that
`w` spans the highest weight space. Irreducibility and the mutual inequivalence of the `H^s_k` are
proved without it (`Spherical/HodgeDeRhamIrreducibilityLowDimension.lean`,
`Spherical/HodgeDeRhamInequivalenceLowDimension.lean`), the sign `±1` by the Hodge star
(`hodgeStarEquiv_formOrthogonalAction`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

open ClassicalAnalysis

open scoped symmDiff

namespace CliffordAnalysis

/-! ### Complex pairs over a real algebra -/

section Pair

variable {R : Type*} [Ring R]

/-- The product `(x₁ + i x₂)(y₁ + i y₂)` of complex pairs over a ring. -/
def complexPairMul (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The power `(x₁ + i x₂)^k` of a complex pair. -/
def complexPairPow (x : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | k + 1 => complexPairMul (complexPairPow x k) x

/-- The ordered product `ν_r ν_{r+1} ⋯ ν_{r+l−1}` of complex pairs. -/
def complexPairProd (ν : ℕ → R × R) : ℕ → ℕ → R × R
  | _, 0 => (1, 0)
  | r, l + 1 => complexPairMul (ν r) (complexPairProd ν (r + 1) l)

/-- `x⁰ = 1`. -/
private theorem complexPairPow_zero (x : R × R) : complexPairPow x 0 = (1, 0) := rfl

/-- `x^{k+1} = x^k x`. -/
private theorem complexPairPow_succ (x : R × R) (k : ℕ) :
    complexPairPow x (k + 1) = complexPairMul (complexPairPow x k) x := rfl

/-- The empty product is `1`. -/
private theorem complexPairProd_zero (ν : ℕ → R × R) (r : ℕ) : complexPairProd ν r 0 = (1, 0) := rfl

/-- `ν_r ⋯ ν_{r+l} = ν_r (ν_{r+1} ⋯ ν_{r+l})`. -/
private theorem complexPairProd_succ (ν : ℕ → R × R) (r l : ℕ) :
    complexPairProd ν r (l + 1) = complexPairMul (ν r) (complexPairProd ν (r + 1) l) := rfl

/-- Ring homomorphisms commute with the product of complex pairs. -/
private theorem complexPairMul_map {S F : Type*} [Ring S] [FunLike F R S]
    [RingHomClass F R S] (f : F)
    (x y : R × R) :
    Prod.map f f (complexPairMul x y) = complexPairMul (Prod.map f f x) (Prod.map f f y) := by
  simp [complexPairMul, map_sub, map_add, map_mul]

private theorem complexPairMul_add_right (x y z : R × R) :
    complexPairMul x (y + z) = complexPairMul x y + complexPairMul x z := by
  ext <;> simp [complexPairMul] <;> noncomm_ring

private theorem complexPairMul_zero_left (x : R × R) : complexPairMul 0 x = 0 := by
  ext <;> simp [complexPairMul]

private theorem complexPairMul_zero_right (x : R × R) : complexPairMul x 0 = 0 := by
  ext <;> simp [complexPairMul]

private theorem complexPairMul_neg_left (x y : R × R) :
    complexPairMul (-x) y = -complexPairMul x y := by
  ext <;> simp only [complexPairMul, Prod.fst_neg, Prod.snd_neg, neg_mul] <;> abel

private theorem complexPairMul_assoc (x y z : R × R) :
    complexPairMul (complexPairMul x y) z = complexPairMul x (complexPairMul y z) := by
  ext <;> simp [complexPairMul] <;> noncomm_ring

end Pair

section Rotate

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Multiplication by `e^{−iθ}`: `x₁ + i x₂ ↦ (cos θ − i sin θ)(x₁ + i x₂)`. -/
def complexPairRotate (θ : ℝ) (x : M × M) : M × M :=
  (Real.cos θ • x.1 + Real.sin θ • x.2, Real.cos θ • x.2 - Real.sin θ • x.1)

/-- `e^{−i0} = 1`. -/
private theorem complexPairRotate_zero (x : M × M) : complexPairRotate 0 x = x := by
  simp [complexPairRotate]

/-- `e^{−iθ} e^{−iφ} = e^{−i(θ+φ)}`. -/
private theorem complexPairRotate_rotate (θ φ : ℝ) (x : M × M) :
    complexPairRotate θ (complexPairRotate φ x) = complexPairRotate (θ + φ) x := by
  simp only [complexPairRotate, Real.cos_add, Real.sin_add, Prod.mk.injEq]
  constructor <;> module

end Rotate

section RotateMul

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- `(e^{−iθ} x) y = e^{−iθ} (x y)`. -/
private theorem complexPairMul_rotate_left (θ : ℝ) (x y : R × R) :
    complexPairMul (complexPairRotate θ x) y = complexPairRotate θ (complexPairMul x y) := by
  simp only [complexPairMul, complexPairRotate, add_mul, sub_mul, smul_mul_assoc, Prod.mk.injEq]
  constructor <;> module

/-- `x (e^{−iθ} y) = e^{−iθ} (x y)`. -/
private theorem complexPairMul_rotate_right (θ : ℝ) (x y : R × R) :
    complexPairMul x (complexPairRotate θ y) = complexPairRotate θ (complexPairMul x y) := by
  simp only [complexPairMul, complexPairRotate, mul_add, mul_sub, mul_smul_comm, Prod.mk.injEq]
  constructor <;> module

/-- `(e^{−iθ} x)^k = e^{−ikθ} x^k`. -/
private theorem complexPairPow_rotate (θ : ℝ) (x : R × R) (k : ℕ) :
    complexPairPow (complexPairRotate θ x) k = complexPairRotate (k * θ) (complexPairPow x k) := by
  induction k with
  | zero => simp [complexPairPow_zero, complexPairRotate_zero]
  | succ k ih =>
    rw [complexPairPow_succ, complexPairPow_succ, ih, complexPairMul_rotate_left,
      complexPairMul_rotate_right, complexPairRotate_rotate]
    push_cast
    ring_nf

/-- An algebra map commutes with powers of complex pairs. -/
private theorem complexPairPow_map {S : Type*} [Ring S] [Algebra ℝ S] (f : R →ₐ[ℝ] S) (x : R × R)
    (k : ℕ) : Prod.map f f (complexPairPow x k) = complexPairPow (Prod.map f f x) k := by
  induction k with
  | zero => simp [complexPairPow_zero]
  | succ k ih => rw [complexPairPow_succ, complexPairPow_succ, complexPairMul_map, ih]

/-- **The torus acts factorwise**: if an algebra map multiplies `ν_l₀` by `e^{−it}` and fixes the
other factors, it multiplies `ν_r ⋯ ν_{r+l−1}` by `e^{−it}` or fixes it, as `l₀` is a factor or
not. -/
theorem complexPairProd_map (f : R →ₐ[ℝ] R) (ν : ℕ → R × R) (l₀ : ℕ) (t : ℝ)
    (hν : ∀ c, Prod.map f f (ν c) = complexPairRotate (if c = l₀ then t else 0) (ν c))
    (r l : ℕ) :
    Prod.map f f (complexPairProd ν r l) =
      complexPairRotate (if r ≤ l₀ ∧ l₀ < r + l then t else 0) (complexPairProd ν r l) := by
  induction l generalizing r with
  | zero =>
    simp [complexPairProd_zero, show ¬(r ≤ l₀ ∧ l₀ < r) by omega, complexPairRotate_zero]
  | succ l ih =>
    rw [complexPairProd_succ, complexPairMul_map, hν, ih, complexPairMul_rotate_left,
      complexPairMul_rotate_right, complexPairRotate_rotate]
    congr 1
    split_ifs <;> first | omega | simp

end RotateMul

/-! ### The vector `w = (x₀ + i x₁)^k (e₀ + i e₁) ⋯ (e_{2s−2} + i e_{2s−1})` -/

variable {m : ℕ}

/-- The generator `e_k` for `k < m`, and `0` otherwise. -/
def cliffordGeneratorNat (m k : ℕ) : EuclideanCliffordAlgebra m :=
  if h : k < m then euclideanCliffordGenerator ⟨k, h⟩ else 0

/-- The coordinate `x_k` for `k < m`, and `0` otherwise. -/
def coordinateNat (m k : ℕ) : MvPolynomial (Fin m) ℝ :=
  if h : k < m then X ⟨k, h⟩ else 0

/-- The null vector `ν_l = e_{2l} + i e_{2l+1}` of `ℂ ⊗ ℝ^m`, as a complex pair. -/
def hodgeNullVector (m l : ℕ) : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m :=
  (cliffordGeneratorNat m (2 * l), cliffordGeneratorNat m (2 * l + 1))

/-- The variable `z = x₀ + i x₁`, as a complex pair. -/
def hodgeComplexVariable (m : ℕ) : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ :=
  (coordinateNat m 0, coordinateNat m 1)

/-- The tensor product `(a₁ + i a₂) ⊗ (p₁ + i p₂)` of a Clifford pair and a polynomial pair. -/
def complexPairTmul (a : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ) :
    CliffordPolynomial m × CliffordPolynomial m :=
  (a.1 ⊗ₜ p.1 - a.2 ⊗ₜ p.2, a.1 ⊗ₜ p.2 + a.2 ⊗ₜ p.1)

/-- **The highest weight vector**
`w = (x₀ + i x₁)^k (e₀ + i e₁)(e₂ + i e₃) ⋯ (e_{2s−2} + i e_{2s−1})` of `H^s_k`
[DLS11, Theorem 2], as the pair `(Re w, Im w)` of real `Cl^s_m`-valued polynomials. -/
def hodgeHighestWeight (m s k : ℕ) : CliffordPolynomial m × CliffordPolynomial m :=
  complexPairTmul (complexPairProd (hodgeNullVector m) 0 s)
    (complexPairPow (hodgeComplexVariable m) k)

/-! ### Membership in `H^s_k` -/

/-- The span of the monomials `e_S`, `#S = l`, `S ⊆ [2r, 2r + 2l)`. -/
private def nullSpan (m r l : ℕ) : Submodule ℝ (EuclideanCliffordAlgebra m) :=
  Submodule.span ℝ (euclideanCliffordMonomial m ''
    {S | S.card = l ∧ ∀ x ∈ S, 2 * r ≤ x.val ∧ x.val < 2 * r + 2 * l})

private theorem nullSpan_le (r l : ℕ) : nullSpan m r l ≤ euclideanGrade m l := by
  rw [nullSpan, Submodule.span_le]
  rintro _ ⟨S, ⟨hS, -⟩, rfl⟩
  exact hS ▸ euclideanCliffordMonomial_mem_euclideanGrade S

private theorem generator_mul_mem_nullSpan {r l i : ℕ} (hi : i = 2 * r ∨ i = 2 * r + 1)
    {a : EuclideanCliffordAlgebra m} (ha : a ∈ nullSpan m (r + 1) l) :
    cliffordGeneratorNat m i * a ∈ nullSpan m r (l + 1) := by
  unfold cliffordGeneratorNat
  split_ifs with h
  swap
  · rw [zero_mul]; exact zero_mem _
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨S, ⟨hS, hb⟩, rfl⟩ := hy
    have hiS : (⟨i, h⟩ : Fin m) ∉ S := fun hm => by have := hb _ hm; simp at this; omega
    rw [euclideanCliffordGenerator, gen_mul_euclideanCliffordMonomial]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨S ∆ {⟨i, h⟩}, ⟨?_, ?_⟩, rfl⟩)
    · rw [symmDiff_singleton_eq, ite_eq_right_iff.2 (fun h' => absurd h' hiS),
        card_insert_of_notMem hiS, hS]
    · rw [symmDiff_singleton_eq, ite_eq_right_iff.2 (fun h' => absurd h' hiS)]
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simp only; omega
      · have := hb x hx; omega
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

private theorem complexPairProd_mem_nullSpan (r l : ℕ) :
    (complexPairProd (hodgeNullVector m) r l).1 ∈ nullSpan m r l ∧
      (complexPairProd (hodgeNullVector m) r l).2 ∈ nullSpan m r l := by
  induction l generalizing r with
  | zero =>
    have h1 : (1 : EuclideanCliffordAlgebra m) ∈ nullSpan m r 0 :=
      Submodule.subset_span ⟨∅, ⟨rfl, by simp⟩, euclideanCliffordMonomial_empty⟩
    exact ⟨h1, zero_mem _⟩
  | succ l ih =>
    obtain ⟨h1, h2⟩ := ih (r + 1)
    have hA : ∀ {a}, a ∈ nullSpan m (r + 1) l →
        cliffordGeneratorNat m (2 * r) * a ∈ nullSpan m r (l + 1) :=
      generator_mul_mem_nullSpan (Or.inl rfl)
    have hB : ∀ {a}, a ∈ nullSpan m (r + 1) l →
        cliffordGeneratorNat m (2 * r + 1) * a ∈ nullSpan m r (l + 1) :=
      generator_mul_mem_nullSpan (Or.inr rfl)
    exact ⟨sub_mem (hA h1) (hB h2), add_mem (hA h2) (hB h1)⟩

private theorem coordinateNat_isHomogeneous (k : ℕ) : (coordinateNat m k).IsHomogeneous 1 := by
  unfold coordinateNat
  split_ifs
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _

private theorem complexPairPow_isHomogeneous (k : ℕ) :
    (complexPairPow (hodgeComplexVariable m) k).1.IsHomogeneous k ∧
      (complexPairPow (hodgeComplexVariable m) k).2.IsHomogeneous k := by
  induction k with
  | zero => exact ⟨isHomogeneous_one _ _, isHomogeneous_zero _ _ _⟩
  | succ k ih =>
    have h0 := coordinateNat_isHomogeneous (m := m) 0
    have h1 := coordinateNat_isHomogeneous (m := m) 1
    exact ⟨(ih.1.mul h0).sub (ih.2.mul h1), (ih.1.mul h1).add (ih.2.mul h0)⟩

private theorem complexPairTmul_mem_formPolynomials {s k : ℕ}
    {a : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m}
    {p : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ}
    (ha : a.1 ∈ euclideanGrade m s ∧ a.2 ∈ euclideanGrade m s)
    (hp : p.1.IsHomogeneous k ∧ p.2.IsHomogeneous k) :
    (complexPairTmul a p).1 ∈ formPolynomials m s k ∧
      (complexPairTmul a p).2 ∈ formPolynomials m s k := by
  have hmem : ∀ {c : EuclideanCliffordAlgebra m} {q : MvPolynomial (Fin m) ℝ},
      c ∈ euclideanGrade m s → q.IsHomogeneous k → c ⊗ₜ q ∈ formPolynomials m s k :=
    fun {c q} hc hq => ⟨mem_gradePolynomials_iff.2 ⟨⟨c, hc⟩ ⊗ₜ q, rfl⟩,
      CliffordPolynomial.tmul_mem_homogeneous c hq⟩
  exact ⟨sub_mem (hmem ha.1 hp.1) (hmem ha.2 hp.2), add_mem (hmem ha.1 hp.2) (hmem ha.2 hp.1)⟩

/-- `Re w` and `Im w` are `Cl^s_m`-valued and homogeneous of degree `k`. -/
private theorem hodgeHighestWeight_mem_formPolynomials (s k : ℕ) :
    (hodgeHighestWeight m s k).1 ∈ formPolynomials m s k ∧
      (hodgeHighestWeight m s k).2 ∈ formPolynomials m s k := by
  obtain ⟨h1, h2⟩ := complexPairProd_mem_nullSpan (m := m) 0 s
  exact complexPairTmul_mem_formPolynomials ⟨nullSpan_le 0 s h1, nullSpan_le 0 s h2⟩
    (complexPairPow_isHomogeneous k)

private theorem polynomialDirac_tmul' (a : EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ) :
    polynomialDirac (a ⊗ₜ[ℝ] p) = ∑ j, (euclideanCliffordGenerator j * a) ⊗ₜ[ℝ] pderiv j p := by
  rw [polynomialDirac_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show a ⊗ₜ[ℝ] p = CliffordPolynomial.tmul a p from rfl, polynomialPartialDerivative_tmul,
    CliffordPolynomial.tmul, TensorProduct.smul_tmul', smul_eq_mul]
  rfl

/-- `∂ⱼ z^{k+1} = (k + 1) z^k ∂ⱼ z` for complex pairs of polynomials. -/
private theorem pderiv_complexPairPow (j : Fin m)
    (x : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ) (k : ℕ) :
    pderiv j (complexPairPow x (k + 1)).1 = ((k : MvPolynomial (Fin m) ℝ) + 1) *
        ((complexPairPow x k).1 * pderiv j x.1 - (complexPairPow x k).2 * pderiv j x.2) ∧
      pderiv j (complexPairPow x (k + 1)).2 = ((k : MvPolynomial (Fin m) ℝ) + 1) *
        ((complexPairPow x k).1 * pderiv j x.2 + (complexPairPow x k).2 * pderiv j x.1) := by
  induction k with
  | zero =>
    simp [complexPairPow_succ, complexPairPow_zero, complexPairMul]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [complexPairPow_succ x (k + 1)]
    simp only [complexPairMul, map_sub, map_add, Derivation.leibniz, smul_eq_mul, ih1, ih2]
    rw [complexPairPow_succ x k]
    simp only [complexPairMul]
    push_cast
    constructor <;> ring

private theorem pderiv_coordinateNat (j : Fin m) (k : ℕ) :
    pderiv j (coordinateNat m k) = if j.val = k then 1 else 0 := by
  by_cases h : k < m
  · simp [coordinateNat, h, pderiv_X, Pi.single_apply, Fin.ext_iff, eq_comm]
  · have hj : j.val ≠ k := fun he => h (he ▸ j.2)
    simp [coordinateNat, h, hj]

/-- `∂ [(e₀ + i e₁) z^k] = 0`, the two real equations. -/
private theorem polynomialDirac_nullVector_pow (hm : 2 ≤ m) (k : ℕ) :
    polynomialDirac (complexPairTmul (hodgeNullVector m 0)
        (complexPairPow (hodgeComplexVariable m) k)).1 = 0 ∧
      polynomialDirac (complexPairTmul (hodgeNullVector m 0)
        (complexPairPow (hodgeComplexVariable m) k)).2 = 0 := by
  cases k with
  | zero =>
    simp [complexPairTmul, complexPairPow_zero, polynomialDirac_tmul']
  | succ k =>
    set i₀ : Fin m := ⟨0, by omega⟩
    set i₁ : Fin m := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have he0 : cliffordGeneratorNat m (2 * 0) = euclideanCliffordGenerator i₀ := by
      simp [cliffordGeneratorNat, i₀, show 0 < m by omega]
    have he1 : cliffordGeneratorNat m (2 * 0 + 1) = euclideanCliffordGenerator i₁ := by
      simp [cliffordGeneratorNat, i₁, show 1 < m by omega]
    have hd := fun j => pderiv_complexPairPow j (hodgeComplexVariable m) k
    have hx0 : ∀ j : Fin m, pderiv j (hodgeComplexVariable m).1 = if j = i₀ then 1 else 0 :=
      fun j => by rw [hodgeComplexVariable, pderiv_coordinateNat]; simp [i₀, Fin.ext_iff]
    have hx1 : ∀ j : Fin m, pderiv j (hodgeComplexVariable m).2 = if j = i₁ then 1 else 0 :=
      fun j => by rw [hodgeComplexVariable, pderiv_coordinateNat]; simp [i₁, Fin.ext_iff]
    have hji : euclideanCliffordGenerator i₁ * euclideanCliffordGenerator i₀ =
        -(euclideanCliffordGenerator i₀ * euclideanCliffordGenerator i₁) :=
      eq_neg_of_add_eq_zero_right (euclideanCliffordGenerator_anticommute h01)
    simp only [complexPairTmul, hodgeNullVector, he0, he1]
    constructor
    · rw [← diracOn_univ, map_sub, diracOn_univ, diracOn_univ, polynomialDirac_tmul',
        polynomialDirac_tmul', ← sum_sub_distrib, Fintype.sum_eq_add i₀ i₁ h01 ?_]
      · simp only [(hd _).1, (hd _).2, hx0, hx1, h01, h01.symm, ite_true, ite_false]
        simp only [mul_one, mul_zero, sub_zero, zero_add, zero_sub, add_zero,
          euclideanCliffordGenerator_sq, hji, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
          mul_neg]
        abel
      · intro j hj
        simp only [(hd _).1, (hd _).2, hx0, hx1, hj.1, hj.2]
        simp
    · rw [← diracOn_univ, map_add, diracOn_univ, diracOn_univ, polynomialDirac_tmul',
        polynomialDirac_tmul', ← sum_add_distrib, Fintype.sum_eq_add i₀ i₁ h01 ?_]
      · simp only [(hd _).1, (hd _).2, hx0, hx1, h01, h01.symm, ite_true, ite_false]
        simp only [mul_one, mul_zero, sub_zero, zero_add, zero_sub, add_zero,
          euclideanCliffordGenerator_sq, hji, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
          mul_neg]
        abel
      · intro j hj
        simp only [(hd _).1, (hd _).2, hx0, hx1, hj.1, hj.2]
        simp

private theorem polynomialRightMul_tmul' (c a : EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ) : polynomialRightMul c (a ⊗ₜ[ℝ] p) = (a * c) ⊗ₜ[ℝ] p :=
  rfl

/-- A constant right factor `y` of the Clifford pair: `(x y) ⊗ p = (x ⊗ p) y`. -/
private theorem complexPairTmul_mul_right
    (x y : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ) :
    complexPairTmul (complexPairMul x y) p =
      (polynomialRightMul y.1 (complexPairTmul x p).1 -
          polynomialRightMul y.2 (complexPairTmul x p).2,
        polynomialRightMul y.2 (complexPairTmul x p).1 +
          polynomialRightMul y.1 (complexPairTmul x p).2) := by
  simp only [complexPairTmul, complexPairMul, map_sub, map_add, polynomialRightMul_tmul',
    TensorProduct.sub_tmul, TensorProduct.add_tmul, Prod.mk.injEq]
  constructor <;> abel

/-- **`Re w`, `Im w ∈ H^s_k`** [DLS11, Theorem 2], `1 ≤ s`, `2s ≤ m`: they are `Cl^s_m`-valued,
homogeneous of degree `k`, and monogenic, i.e. closed and coclosed. -/
theorem hodgeHighestWeight_mem_hodgeDeRham {s k : ℕ} (hs : 1 ≤ s) (hsm : 2 * s ≤ m) :
    (hodgeHighestWeight m s k).1 ∈ hodgeDeRhamSubmodule m s k ∧
      (hodgeHighestWeight m s k).2 ∈ hodgeDeRhamSubmodule m s k := by
  obtain ⟨h1, h2⟩ := hodgeHighestWeight_mem_formPolynomials (m := m) s k
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨d1, d2⟩ := polynomialDirac_nullVector_pow (by omega : 2 ≤ m) k
  have hw := complexPairTmul_mul_right (hodgeNullVector m 0)
    (complexPairProd (hodgeNullVector m) 1 s) (complexPairPow (hodgeComplexVariable m) k)
  rw [← complexPairProd_succ] at hw
  have hmono : ∀ P, P ∈ formPolynomials m (s + 1) k → polynomialDirac P = 0 →
      P ∈ hodgeDeRhamSubmodule m (s + 1) k := fun P hP hD =>
    ⟨(mem_homogeneousMonogenicSubmodule P).2 ⟨hP.2, hD⟩, hP.1⟩
  refine ⟨hmono _ h1 ?_, hmono _ h2 ?_⟩
  · rw [hodgeHighestWeight, hw, ← diracOn_univ, map_sub, diracOn_univ, diracOn_univ,
      ← polynomialRightMul_polynomialDirac, ← polynomialRightMul_polynomialDirac, d1, d2,
      map_zero, map_zero, sub_zero]
  · rw [hodgeHighestWeight, hw, ← diracOn_univ, map_add, diracOn_univ, diracOn_univ,
      ← polynomialRightMul_polynomialDirac, ← polynomialRightMul_polynomialDirac, d1, d2,
      map_zero, map_zero, add_zero]

/-! ### `Re w ≠ 0` -/

/-- The even indices `{2r, 2r + 2, …, 2r + 2l − 2}`. -/
private def evenSet (m r l : ℕ) : Finset (Fin m) :=
  univ.filter fun x => 2 * r ≤ x.val ∧ x.val < 2 * r + 2 * l ∧ x.val % 2 = 0

private theorem evenSet_succ {r l : ℕ} (h : 2 * r < m) :
    evenSet m r (l + 1) = insert ⟨2 * r, h⟩ (evenSet m (r + 1) l) := by
  ext x
  simp only [evenSet, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

private theorem repr_monomial (T S : Finset (Fin m)) :
    (euclideanCliffordBasis m).repr (euclideanCliffordMonomial m T) S = if T = S then 1 else 0 := by
  rw [← euclideanCliffordBasis_eq_monomial, Module.Basis.repr_self, Finsupp.single_apply]

private theorem repr_generator_mul {r l : ℕ} (h : 2 * r + 1 < m)
    {x : EuclideanCliffordAlgebra m} (hx : x ∈ nullSpan m (r + 1) l) (S : Finset (Fin m))
    (hS : ∀ y ∈ S, 2 * r + 2 ≤ y.val) :
    (euclideanCliffordBasis m).repr (euclideanCliffordGenerator ⟨2 * r, by omega⟩ * x)
        (insert ⟨2 * r, by omega⟩ S) = (euclideanCliffordBasis m).repr x S ∧
      (euclideanCliffordBasis m).repr (euclideanCliffordGenerator ⟨2 * r + 1, h⟩ * x)
        (insert ⟨2 * r, by omega⟩ S) = 0 := by
  set i : Fin m := ⟨2 * r, by omega⟩
  set i' : Fin m := ⟨2 * r + 1, h⟩
  have hiS : i ∉ S := fun hm => by have := hS i hm; simp [i] at this
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨T, ⟨-, hT⟩, rfl⟩ := hy
    have hiT : i ∉ T := fun hm => by have := (hT i hm).1; simp [i] at this
    have hi'T : i' ∉ T := fun hm => by have := (hT i' hm).1; simp only [i'] at this; omega
    have hf : T.filter (· < i) = ∅ := filter_eq_empty_iff.2 fun y hy => by
      have := (hT y hy).1; simp only [i, not_lt, Fin.le_def]; omega
    have hf' : T.filter (· < i') = ∅ := filter_eq_empty_iff.2 fun y hy => by
      have := (hT y hy).1; simp only [i', not_lt, Fin.le_def]; omega
    have hsd : T ∆ {i} = insert i T := by rw [symmDiff_singleton_eq]; exact ite_eq_right hiT
    have hsd' : T ∆ {i'} = insert i' T := by rw [symmDiff_singleton_eq]; exact ite_eq_right hi'T
    rw [euclideanCliffordGenerator, euclideanCliffordGenerator, gen_mul_euclideanCliffordMonomial,
      gen_mul_euclideanCliffordMonomial, hf, hf', hsd, hsd', map_smul, map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, repr_monomial, repr_monomial, repr_monomial]
    refine ⟨?_, ?_⟩
    · simp only [hiT, ite_false, card_empty, add_zero, pow_zero, one_smul]
      by_cases hTS : T = S
      · simp [hTS]
      · rw [ite_eq_right_iff.2 (fun he => absurd (by
          rw [← erase_insert hiT, he, erase_insert hiS]) hTS),
          ite_eq_right_iff.2 (fun he => absurd he hTS)]
    · rw [ite_eq_right_iff.2 (fun (he : insert i' T = insert i S) => by
          have : i ∈ insert i' T := he ▸ mem_insert_self i S
          rcases mem_insert.1 this with he' | he'
          · simp [i, i', Fin.ext_iff] at he'
          · exact absurd he' hiT), smul_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [mul_add, map_add, Finsupp.add_apply, hx.1, hy.1, hx.2, hy.2, add_zero, and_self]
  | smul c x _ hx =>
    simp only [mul_smul_comm, map_smul, Finsupp.smul_apply, hx.1, hx.2, smul_zero, and_self]

/-- The coefficient of `e₀ e₂ ⋯ e_{2l−2}` (shifted by `2r`) in `Re(ν_r ⋯ ν_{r+l−1})` is `1`, in
`Im` it is `0`. -/
private theorem repr_complexPairProd (l : ℕ) :
    ∀ r, 2 * (r + l) ≤ m →
      (euclideanCliffordBasis m).repr (complexPairProd (hodgeNullVector m) r l).1
          (evenSet m r l) = 1 ∧
        (euclideanCliffordBasis m).repr (complexPairProd (hodgeNullVector m) r l).2
          (evenSet m r l) = 0 := by
  induction l with
  | zero =>
    intro r _
    have he : evenSet m r 0 = ∅ := by
      ext x; simp only [evenSet, mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
    rw [complexPairProd_zero, he, ← euclideanCliffordMonomial_empty, repr_monomial]
    simp
  | succ l ih =>
    intro r hr
    obtain ⟨h1, h2⟩ := ih (r + 1) (by omega)
    obtain ⟨m1, m2⟩ := complexPairProd_mem_nullSpan (m := m) (r + 1) l
    have hS : ∀ y ∈ evenSet m (r + 1) l, 2 * r + 2 ≤ y.val := fun y hy => by
      simp only [evenSet, mem_filter] at hy; omega
    obtain ⟨a1, a2⟩ := repr_generator_mul (by omega) m1 _ hS
    obtain ⟨b1, b2⟩ := repr_generator_mul (by omega) m2 _ hS
    have hg0 : cliffordGeneratorNat m (2 * r) = euclideanCliffordGenerator ⟨2 * r, by omega⟩ := by
      simp [cliffordGeneratorNat, show 2 * r < m by omega]
    have hg1 : cliffordGeneratorNat m (2 * r + 1) =
        euclideanCliffordGenerator ⟨2 * r + 1, by omega⟩ := by
      simp [cliffordGeneratorNat, show 2 * r + 1 < m by omega]
    rw [complexPairProd_succ, evenSet_succ (by omega)]
    simp only [complexPairMul, hodgeNullVector, hg0, hg1, map_sub, map_add, Finsupp.sub_apply,
      Finsupp.add_apply, a1, a2, b1, b2, h1, h2]
    norm_num

private theorem eval_complexPairPow (hm : 0 < m) (k : ℕ) :
    eval (standardBasisVector (⟨0, hm⟩ : Fin m)) (complexPairPow (hodgeComplexVariable m) k).1 = 1 ∧
      eval (standardBasisVector (⟨0, hm⟩ : Fin m))
        (complexPairPow (hodgeComplexVariable m) k).2 = 0 := by
  have hx0 : eval (standardBasisVector (⟨0, hm⟩ : Fin m)) (hodgeComplexVariable m).1 = 1 := by
    simp [hodgeComplexVariable, coordinateNat, hm, standardBasisVector]
  have hx1 : eval (standardBasisVector (⟨0, hm⟩ : Fin m)) (hodgeComplexVariable m).2 = 0 := by
    unfold hodgeComplexVariable coordinateNat
    split_ifs <;> simp [standardBasisVector, Fin.ext_iff]
  induction k with
  | zero => simp [complexPairPow_zero]
  | succ k ih =>
    simp only [complexPairPow_succ, complexPairMul, map_sub, map_add, map_mul, ih.1, ih.2, hx0,
      hx1]
    norm_num

/-- **`Re w ≠ 0`** for `1 ≤ s`, `2s ≤ m`: its value at `e₀` is `Re(ν₀ ⋯ ν_{s−1})`, whose
coefficient on `e₀ e₂ ⋯ e_{2s−2}` is `1`. -/
theorem hodgeHighestWeight_fst_ne_zero {s : ℕ} (hs : 1 ≤ s) (hsm : 2 * s ≤ m) (k : ℕ) :
    (hodgeHighestWeight m s k).1 ≠ 0 := by
  intro h
  have hm : 0 < m := by omega
  have hv := congrFun (congrArg (cliffordPolynomialRealize m) h)
    (standardBasisVector (⟨0, hm⟩ : Fin m))
  obtain ⟨e1, e2⟩ := eval_complexPairPow hm k
  simp only [hodgeHighestWeight, complexPairTmul, map_sub, map_zero, Pi.sub_apply,
    Pi.zero_apply] at hv
  rw [show ∀ (a : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ),
      cliffordPolynomialRealize m (a ⊗ₜ[ℝ] p) = cliffordPolynomialRealize m
        (CliffordPolynomial.tmul a p) from fun _ _ => rfl, cliffordPolynomialRealize_tmul,
    cliffordPolynomialRealize_tmul, e1, e2, one_smul, zero_smul, sub_zero] at hv
  have := (repr_complexPairProd (m := m) s 0 (by omega)).1
  rw [hv, map_zero, Finsupp.zero_apply] at this
  exact zero_ne_one this

/-! ### The torus weights -/

/-- **The weight** `λ_l` of `w` for the rotation in the plane `(e_{2l}, e_{2l+1})`: the `l`-th entry
of `λ^s_k = (k + 1, 1, …, 1, 0, …, 0)` (`s` nonzero entries) for `s ≥ 1`. -/
def hodgeWeight (s k l : ℕ) : ℕ :=
  (if l = 0 then k else 0) + (if l < s then 1 else 0)

/-- Conjugation `a ↦ s a s̄` by an element of `Spin(m)`, an algebra automorphism. -/
private def spinConjAlgHom (s : spinGroup (euclideanQuadraticForm m)) :
    EuclideanCliffordAlgebra m →ₐ[ℝ] EuclideanCliffordAlgebra m where
  toFun a := (s : EuclideanCliffordAlgebra m) * a * star (s : EuclideanCliffordAlgebra m)
  map_one' := by rw [mul_one, spinGroup.mul_star_self_of_mem s.2]
  map_mul' a b := by
    set u := (s : EuclideanCliffordAlgebra m)
    calc u * (a * b) * star u = u * a * (star u * u) * b * star u := by
          rw [spinGroup.star_mul_self_of_mem s.2]; noncomm_ring
      _ = _ := by noncomm_ring
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  commutes' r := by
    rw [← Algebra.commutes, mul_assoc, spinGroup.mul_star_self_of_mem s.2, mul_one]

private theorem spinConj_tmul (s : spinGroup (euclideanQuadraticForm m))
    (a : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    spinConj s (a ⊗ₜ[ℝ] p) = spinConjAlgHom s a ⊗ₜ[ℝ] scalarLinearSubst (spinMatrix s) p :=
  rfl

private theorem spinConj_complexPairTmul (s : spinGroup (euclideanQuadraticForm m))
    (x : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ) :
    Prod.map (spinConj s) (spinConj s) (complexPairTmul x p) =
      complexPairTmul (Prod.map (spinConjAlgHom s) (spinConjAlgHom s) x)
        (Prod.map (scalarLinearSubst (spinMatrix s)) (scalarLinearSubst (spinMatrix s)) p) := by
  simp [complexPairTmul, map_sub, map_add, spinConj_tmul]

private theorem complexPairTmul_rotate_left (θ : ℝ)
    (x : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ) :
    complexPairTmul (complexPairRotate θ x) p = complexPairRotate θ (complexPairTmul x p) := by
  simp only [complexPairTmul, complexPairRotate, TensorProduct.add_tmul, TensorProduct.sub_tmul,
    ← TensorProduct.smul_tmul', Prod.mk.injEq]
  constructor <;> module

private theorem complexPairTmul_rotate_right (θ : ℝ)
    (x : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ) :
    complexPairTmul x (complexPairRotate θ p) = complexPairRotate θ (complexPairTmul x p) := by
  simp only [complexPairTmul, complexPairRotate, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul, Prod.mk.injEq]
  constructor <;> module

private theorem spinMatrix_spinRotor_apply {i j : Fin m} (hij : i ≠ j) (t : ℝ) (a b : Fin m) :
    spinMatrix (spinRotor hij t) a b =
      if a = i then Real.cos t * (if b = i then 1 else 0) + Real.sin t * (if b = j then 1 else 0)
      else if a = j then
        Real.cos t * (if b = j then 1 else 0) - Real.sin t * (if b = i then 1 else 0)
      else if b = a then 1 else 0 := by
  have h := congrFun (linearSubstMap_spinMatrix_spinRotor hij t (standardBasisVector b)) a
  rw [linearSubstMap_apply, Fintype.sum_eq_single b (fun k hk => by
    simp [standardBasisVector, hk])] at h
  simp only [standardBasisVector, Pi.single_eq_same, mul_one] at h
  rw [h]
  simp only [planeRotation, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  clear h
  by_cases hai : a = i
  · subst hai
    by_cases hbi : b = a <;> by_cases hbj : b = j <;> simp_all [standardBasisVector, eq_comm]
  · by_cases haj : a = j
    · subst haj
      by_cases hbi : b = i <;> by_cases hbj : b = a <;> simp_all [standardBasisVector, eq_comm]
    · by_cases hba : b = a <;> by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [standardBasisVector, eq_comm]

private theorem sum_spinMatrix_spinRotor_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    {i j : Fin m} (hij : i ≠ j) (t : ℝ) (v : Fin m → M) (a : Fin m) :
    ∑ b, spinMatrix (spinRotor hij t) a b • v b =
      if a = i then Real.cos t • v i + Real.sin t • v j
      else if a = j then Real.cos t • v j - Real.sin t • v i else v a := by
  simp only [spinMatrix_spinRotor_apply]
  split_ifs <;>
    simp [add_smul, sub_smul, sum_add_distrib, sum_sub_distrib]

/-- The rotor acts on a family `g` of vectors (generators or coordinates) by the rotation. -/
private theorem rotor_nat_family {M : Type*} [AddCommGroup M] [Module ℝ M] (f : M →ₗ[ℝ] M)
    {i j : Fin m} {l : ℕ} (hi : i.val = 2 * l) (hj : j.val = 2 * l + 1) (t : ℝ) (g : Fin m → M)
    (hf : ∀ a, f (g a) = if a = i then Real.cos t • g i + Real.sin t • g j
      else if a = j then Real.cos t • g j - Real.sin t • g i else g a) (c : ℕ) :
    Prod.map f f ((if h : 2 * c < m then g ⟨2 * c, h⟩ else 0),
        (if h : 2 * c + 1 < m then g ⟨2 * c + 1, h⟩ else 0)) =
      complexPairRotate (if c = l then t else 0)
        ((if h : 2 * c < m then g ⟨2 * c, h⟩ else 0),
          (if h : 2 * c + 1 < m then g ⟨2 * c + 1, h⟩ else 0)) := by
  by_cases hc : c = l
  · subst hc
    have hi' : (⟨2 * c, by omega⟩ : Fin m) = i := Fin.ext hi.symm
    have hj' : (⟨2 * c + 1, by omega⟩ : Fin m) = j := Fin.ext hj.symm
    have hij : i ≠ j := fun h => by rw [h] at hi; omega
    simp only [show 2 * c < m by omega, show 2 * c + 1 < m by omega, dite_true, hi', hj',
      Prod.map, hf, ite_true, hij.symm, ite_false, complexPairRotate]
  · rw [ite_eq_right_iff.2 (fun h => absurd h hc), complexPairRotate_zero]
    have hne : ∀ (n : ℕ) (h : n < m), n = 2 * c ∨ n = 2 * c + 1 →
        (⟨n, h⟩ : Fin m) ≠ i ∧ (⟨n, h⟩ : Fin m) ≠ j := fun n h hn =>
      ⟨fun he => by rw [← he] at hi; simp at hi; omega,
        fun he => by rw [← he] at hj; simp at hj; omega⟩
    ext
    · simp only [Prod.map_fst]
      split_ifs with h
      · rw [hf, ite_eq_right_iff.2 (fun he => absurd he (hne _ h (Or.inl rfl)).1),
          ite_eq_right_iff.2 (fun he => absurd he (hne _ h (Or.inl rfl)).2)]
      · exact map_zero f
    · simp only [Prod.map_snd]
      split_ifs with h
      · rw [hf, ite_eq_right_iff.2 (fun he => absurd he (hne _ h (Or.inr rfl)).1),
          ite_eq_right_iff.2 (fun he => absurd he (hne _ h (Or.inr rfl)).2)]
      · exact map_zero f

private theorem spinConjAlgHom_spinRotor_generator {i j : Fin m} (hij : i ≠ j) (t : ℝ)
    (a : Fin m) :
    spinConjAlgHom (spinRotor hij t) (euclideanCliffordGenerator a) =
      if a = i then Real.cos t • euclideanCliffordGenerator i +
        Real.sin t • euclideanCliffordGenerator j
      else if a = j then Real.cos t • euclideanCliffordGenerator j -
        Real.sin t • euclideanCliffordGenerator i
      else euclideanCliffordGenerator a := by
  rw [← sum_spinMatrix_spinRotor_smul hij t]
  exact (spinMatrix_spec _ a).symm

private theorem scalarLinearSubst_spinRotor_X {i j : Fin m} (hij : i ≠ j) (t : ℝ) (a : Fin m) :
    scalarLinearSubst (spinMatrix (spinRotor hij t)) (X a) =
      if a = i then Real.cos t • (X i : MvPolynomial (Fin m) ℝ) + Real.sin t • X j
      else if a = j then Real.cos t • (X j : MvPolynomial (Fin m) ℝ) - Real.sin t • X i
      else X a := by
  rw [← sum_spinMatrix_spinRotor_smul hij t, scalarLinearSubst_X]
  simp only [smul_eq_C_mul]

/-- **The torus weights of `w`** [DLS11, Theorem 2]: the rotor `s(t)` of the plane
`(e_{2l}, e_{2l+1})` multiplies `w = Re w + i Im w` by `e^{−i λ_l t}`, with
`λ_l = hodgeWeight s k l` (`k + 1` for `l = 0 < s`, `1` for `0 < l < s`, `0` for `l ≥ s`, `l ≠ 0`).
In real form: `s(t) · Re w = cos(λ_l t) Re w + sin(λ_l t) Im w`,
`s(t) · Im w = cos(λ_l t) Im w − sin(λ_l t) Re w`, for the conjugation action
`F ↦ s F(s̄ x s) s̄` (`spinConj`). -/
theorem spinConj_spinRotor_hodgeHighestWeight {i j : Fin m} {l : ℕ} (hi : i.val = 2 * l)
    (hj : j.val = 2 * l + 1) (hij : i ≠ j) (s k : ℕ) (t : ℝ) :
    spinConj (spinRotor hij t) (hodgeHighestWeight m s k).1 =
        Real.cos (hodgeWeight s k l * t) • (hodgeHighestWeight m s k).1 +
          Real.sin (hodgeWeight s k l * t) • (hodgeHighestWeight m s k).2 ∧
      spinConj (spinRotor hij t) (hodgeHighestWeight m s k).2 =
        Real.cos (hodgeWeight s k l * t) • (hodgeHighestWeight m s k).2 -
          Real.sin (hodgeWeight s k l * t) • (hodgeHighestWeight m s k).1 := by
  have hν : ∀ c, Prod.map (spinConjAlgHom (spinRotor hij t)) (spinConjAlgHom (spinRotor hij t))
      (hodgeNullVector m c) = complexPairRotate (if c = l then t else 0) (hodgeNullVector m c) :=
    rotor_nat_family (spinConjAlgHom (spinRotor hij t)).toLinearMap hi hj t
      euclideanCliffordGenerator (spinConjAlgHom_spinRotor_generator hij t)
  have hz : Prod.map (scalarLinearSubst (spinMatrix (spinRotor hij t)))
      (scalarLinearSubst (spinMatrix (spinRotor hij t))) (hodgeComplexVariable m) =
        complexPairRotate (if 0 = l then t else 0) (hodgeComplexVariable m) :=
    rotor_nat_family (scalarLinearSubst (spinMatrix (spinRotor hij t))).toLinearMap hi hj t
      X (scalarLinearSubst_spinRotor_X hij t) 0
  have key : Prod.map (spinConj (spinRotor hij t)) (spinConj (spinRotor hij t))
      (hodgeHighestWeight m s k) =
        complexPairRotate (hodgeWeight s k l * t) (hodgeHighestWeight m s k) := by
    rw [hodgeHighestWeight, spinConj_complexPairTmul,
      complexPairProd_map (spinConjAlgHom (spinRotor hij t)) _ l t hν, complexPairPow_map, hz,
      complexPairPow_rotate, complexPairTmul_rotate_left, complexPairTmul_rotate_right,
      complexPairRotate_rotate]
    congr 1
    unfold hodgeWeight
    split_ifs <;> first | omega | (push_cast; ring)
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

/-! ### Raising operators -/

section Apply

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The complex-linear operator `D₁ + i D₂` on complex pairs:
`(D₁ + i D₂)(x₁ + i x₂) = (D₁ x₁ − D₂ x₂) + i (D₂ x₁ + D₁ x₂)`. -/
def complexPairApply (D : Module.End ℝ M × Module.End ℝ M) (x : M × M) : M × M :=
  (D.1 x.1 - D.2 x.2, D.2 x.1 + D.1 x.2)

private theorem complexPairApply_zero (D : Module.End ℝ M × Module.End ℝ M) :
    complexPairApply D 0 = 0 := by
  simp [complexPairApply]

private theorem complexPairApply_smul (D : Module.End ℝ M × Module.End ℝ M) (c : ℝ) (x : M × M) :
    complexPairApply D (c • x) = c • complexPairApply D x := by
  simp only [complexPairApply, Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk, smul_sub,
    smul_add]

end Apply

section Leibniz

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- A real-linear map `D` of a ring is a derivation: `D(xy) = D(x) y + x D(y)`. -/
private def IsLeibniz (D : Module.End ℝ R) : Prop := ∀ x y, D (x * y) = D x * y + x * D y

private theorem IsLeibniz.map_one {D : Module.End ℝ R} (hD : IsLeibniz D) : D 1 = 0 := by
  have h := hD 1 1
  rw [one_mul, mul_one] at h
  simpa using h

private theorem complexPairMul_smul_left (c : ℝ) (x y : R × R) :
    complexPairMul (c • x) y = c • complexPairMul x y := by
  ext <;> simp [complexPairMul, smul_sub, smul_add]

private theorem complexPairMul_smul_right (c : ℝ) (x y : R × R) :
    complexPairMul x (c • y) = c • complexPairMul x y := by
  ext <;> simp [complexPairMul, smul_sub, smul_add]

private theorem complexPairApply_mul {D : Module.End ℝ R × Module.End ℝ R} (h₁ : IsLeibniz D.1)
    (h₂ : IsLeibniz D.2) (x y : R × R) :
    complexPairApply D (complexPairMul x y) =
      complexPairMul (complexPairApply D x) y + complexPairMul x (complexPairApply D y) := by
  ext <;> simp [complexPairApply, complexPairMul, h₁ _ _, h₂ _ _] <;> noncomm_ring

private theorem complexPairApply_one {D : Module.End ℝ R × Module.End ℝ R} (h₁ : IsLeibniz D.1)
    (h₂ : IsLeibniz D.2) : complexPairApply D (1, 0) = 0 := by
  simp [complexPairApply, h₁.map_one, h₂.map_one]

/-- A derivation killing `x` kills its powers. -/
private theorem complexPairApply_pow {D : Module.End ℝ R × Module.End ℝ R} (h₁ : IsLeibniz D.1)
    (h₂ : IsLeibniz D.2) {x : R × R} (hx : complexPairApply D x = 0) (k : ℕ) :
    complexPairApply D (complexPairPow x k) = 0 := by
  induction k with
  | zero => exact complexPairApply_one h₁ h₂
  | succ k ih =>
    rw [complexPairPow_succ, complexPairApply_mul h₁ h₂, ih, hx, complexPairMul_zero_left,
      complexPairMul_zero_right, add_zero]

/-- A derivation killing the factors `ν_c`, `r ≤ c < r + l`, kills their product. -/
private theorem complexPairApply_prod {D : Module.End ℝ R × Module.End ℝ R} (h₁ : IsLeibniz D.1)
    (h₂ : IsLeibniz D.2) {ν : ℕ → R × R} (r l : ℕ)
    (hν : ∀ c, r ≤ c → c < r + l → complexPairApply D (ν c) = 0) :
    complexPairApply D (complexPairProd ν r l) = 0 := by
  induction l generalizing r with
  | zero => exact complexPairApply_one h₁ h₂
  | succ l ih =>
    rw [complexPairProd_succ, complexPairApply_mul h₁ h₂, hν r le_rfl (by omega),
      ih (r + 1) (fun c hc hc' => hν c (by omega) (by omega)), complexPairMul_zero_left,
      complexPairMul_zero_right, add_zero]

section Lowering

variable {D : Module.End ℝ R × Module.End ℝ R} {ν : ℕ → R × R} {a b : ℕ}

/-- `ν_a D(ν_r ⋯ ν_{r+l−1}) = 0` for `r > a`, when `D` kills every `ν_c`, `c ≠ b`, moves `ν_b`
into `ℝ ν_a`, `ν_a² = 0` and `ν_a` anticommutes with the other factors. -/
private theorem complexPairMul_apply_prod (h₁ : IsLeibniz D.1) (h₂ : IsLeibniz D.2)
    (hc : ∀ c, c ≠ b → complexPairApply D (ν c) = 0)
    (hb : complexPairApply D (ν b) = (-2 : ℝ) • ν a)
    (haa : complexPairMul (ν a) (ν a) = 0)
    (hac : ∀ c, c ≠ a → complexPairMul (ν a) (ν c) = -complexPairMul (ν c) (ν a)) (l : ℕ) :
    ∀ r, a < r → complexPairMul (ν a) (complexPairApply D (complexPairProd ν r l)) = 0 := by
  induction l with
  | zero =>
    intro r _
    rw [complexPairProd_zero, complexPairApply_one h₁ h₂, complexPairMul_zero_right]
  | succ l ih =>
    intro r hr
    rw [complexPairProd_succ, complexPairApply_mul h₁ h₂, complexPairMul_add_right,
      ← complexPairMul_assoc (ν a) (ν r), hac r (by omega), complexPairMul_neg_left,
      complexPairMul_assoc, ih (r + 1) (by omega), complexPairMul_zero_right, neg_zero, add_zero]
    by_cases hrb : r = b
    · rw [hrb, hb, complexPairMul_smul_left, complexPairMul_smul_right, ← complexPairMul_assoc,
        haa, complexPairMul_zero_left, smul_zero]
    · rw [hc r hrb, complexPairMul_zero_left, complexPairMul_zero_right]

/-- `D(ν_r ⋯ ν_{r+l−1}) = 0` when `ν_a` is a factor, `a < b`, under the hypotheses of
`complexPairMul_apply_prod`: the `ν_b` that `D` moves into `ℝ ν_a` meets the earlier `ν_a`. -/
private theorem complexPairApply_prod_of_mem (h₁ : IsLeibniz D.1) (h₂ : IsLeibniz D.2)
    (hc : ∀ c, c ≠ b → complexPairApply D (ν c) = 0)
    (hb : complexPairApply D (ν b) = (-2 : ℝ) • ν a)
    (haa : complexPairMul (ν a) (ν a) = 0)
    (hac : ∀ c, c ≠ a → complexPairMul (ν a) (ν c) = -complexPairMul (ν c) (ν a))
    (hab : a < b) (l : ℕ) :
    ∀ r, r ≤ a → a < r + l → complexPairApply D (complexPairProd ν r l) = 0 := by
  induction l with
  | zero => intro r h h'; omega
  | succ l ih =>
    intro r hr hr'
    rw [complexPairProd_succ, complexPairApply_mul h₁ h₂]
    by_cases hra : r = a
    · subst hra
      rw [hc r (by omega), complexPairMul_zero_left, zero_add]
      exact complexPairMul_apply_prod h₁ h₂ hc hb haa hac l (r + 1) (by omega)
    · rw [hc r (by omega), ih (r + 1) (by omega) (by omega), complexPairMul_zero_left,
        complexPairMul_zero_right, add_zero]

end Lowering

private theorem IsLeibniz.add {D D' : Module.End ℝ R} (hD : IsLeibniz D) (hD' : IsLeibniz D') :
    IsLeibniz (D + D') := fun x y => by
  simp only [LinearMap.add_apply, hD x y, hD' x y, add_mul, mul_add]; abel

private theorem IsLeibniz.sub {D D' : Module.End ℝ R} (hD : IsLeibniz D) (hD' : IsLeibniz D') :
    IsLeibniz (D - D') := fun x y => by
  simp only [LinearMap.sub_apply, hD x y, hD' x y, sub_mul, mul_sub]; abel

/-! #### Families of vectors rotated by `Ω_{ij}` -/

/-- The family `n ↦ g ⟨n, _⟩` for `n < m`, `0` otherwise. -/
private def natFamily (g : Fin m → R) (n : ℕ) : R := if h : n < m then g ⟨n, h⟩ else 0

/-- The complex pair `(g_{2c}, g_{2c+1})`. -/
private def natPair (g : Fin m → R) (c : ℕ) : R × R :=
  (natFamily g (2 * c), natFamily g (2 * c + 1))

/-- `G` rotates the family `g` as `Ω_{ij}` rotates vectors: `Ω_{ij} g_k = δ_{ki} g_j − δ_{kj} g_i`.
-/
private def IsRotationFamily (G : Fin m → Fin m → Module.End ℝ R) (g : Fin m → R) : Prop :=
  ∀ i j k, G i j (g k) = (if k = i then g j else 0) - (if k = j then g i else 0)

private theorem IsRotationFamily.natFamily {G : Fin m → Fin m → Module.End ℝ R} {g : Fin m → R}
    (hG : IsRotationFamily G g) (i j : Fin m) (n : ℕ) :
    G i j (natFamily g n) = (if n = i.val then g j else 0) - (if n = j.val then g i else 0) := by
  by_cases h : n < m
  · simp only [CliffordAnalysis.natFamily, h, dite_true]
    rw [hG]; simp only [Fin.ext_iff]
  · have hi : n ≠ i.val := fun he => h (he ▸ i.2)
    have hj : n ≠ j.val := fun he => h (he ▸ j.2)
    simp [CliffordAnalysis.natFamily, h, hi, hj]

omit [Algebra ℝ R] in
private theorem natFamily_eq {g : Fin m → R} {n : ℕ} {i : Fin m} (h : n = i.val) :
    natFamily g n = g i := by
  subst h; simp [CliffordAnalysis.natFamily]

section Roots

variable {G : Fin m → Fin m → Module.End ℝ R} {g : Fin m → R} {a b : ℕ} {i₀ i₁ j₀ j₁ : Fin m}

/-- `E_{ε_a + ε_b} = Ω(ν_a, ν_b)` kills every `ν_c`. -/
private theorem complexPairApply_sum_natPair (hG : IsRotationFamily G g)
    (hi₀ : i₀.val = 2 * a) (hi₁ : i₁.val = 2 * a + 1) (hj₀ : j₀.val = 2 * b)
    (hj₁ : j₁.val = 2 * b + 1) (c : ℕ) :
    complexPairApply (G i₀ j₀ - G i₁ j₁, G i₀ j₁ + G i₁ j₀) (natPair g c) = 0 := by
  simp only [complexPairApply, natPair, LinearMap.sub_apply, LinearMap.add_apply,
    hG.natFamily, hi₀, hi₁, hj₀, hj₁]
  by_cases hca : c = a <;> by_cases hcb : c = b <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
    first | omega | (ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> abel)

/-- `E_{ε_a − ε_b} = Ω(ν_a, ν̄_b)` kills `ν_c`, `c ≠ b`. -/
private theorem complexPairApply_diff_natPair (hG : IsRotationFamily G g)
    (hi₀ : i₀.val = 2 * a) (hi₁ : i₁.val = 2 * a + 1) (hj₀ : j₀.val = 2 * b)
    (hj₁ : j₁.val = 2 * b + 1) {c : ℕ} (hcb : c ≠ b) :
    complexPairApply (G i₀ j₀ + G i₁ j₁, G i₁ j₀ - G i₀ j₁) (natPair g c) = 0 := by
  simp only [complexPairApply, natPair, LinearMap.sub_apply, LinearMap.add_apply,
    hG.natFamily, hi₀, hi₁, hj₀, hj₁]
  by_cases hca : c = a <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
    first | omega | (ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> abel)

/-- `E_{ε_a − ε_b} ν_b = −2 ν_a`. -/
private theorem complexPairApply_diff_natPair_self (hG : IsRotationFamily G g) (hab : a ≠ b)
    (hi₀ : i₀.val = 2 * a) (hi₁ : i₁.val = 2 * a + 1) (hj₀ : j₀.val = 2 * b)
    (hj₁ : j₁.val = 2 * b + 1) :
    complexPairApply (G i₀ j₀ + G i₁ j₁, G i₁ j₀ - G i₀ j₁) (natPair g b) =
      (-2 : ℝ) • natPair g a := by
  simp only [complexPairApply, natPair, LinearMap.sub_apply, LinearMap.add_apply,
    hG.natFamily, hi₀, hi₁, hj₀, hj₁, natFamily_eq hi₀.symm, natFamily_eq hi₁.symm]
  simp (disch := omega) only [ite_eq_right, ite_true]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd] <;> module

/-- `E_{ε_a} = Ω(ν_a, e_e)` kills `ν_c` when `e ∉ {2c, 2c + 1}`. -/
private theorem complexPairApply_short_natPair (hG : IsRotationFamily G g) {e : Fin m}
    (hi₀ : i₀.val = 2 * a) (hi₁ : i₁.val = 2 * a + 1) {c : ℕ} (hc : e.val ≠ 2 * c)
    (hc' : e.val ≠ 2 * c + 1) :
    complexPairApply (G i₀ e, G i₁ e) (natPair g c) = 0 := by
  simp only [complexPairApply, natPair, hG.natFamily, hi₀, hi₁]
  by_cases hca : c = a <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
    first | omega | (ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> abel)

end Roots

end Leibniz

/-! ### The infinitesimal rotations `Ω_{ij}` -/

/-- **The infinitesimal rotation on `Cl_{0,m}`**: `a ↦ ½ (eᵢ eⱼ a − a eᵢ eⱼ)`, the derivative at
`t = 0` of `a ↦ s(t) a s̄(t)` along the rotor `s(t) = cos(t/2) + sin(t/2) eᵢ eⱼ`. -/
def cliffordRotationGenerator (i j : Fin m) : Module.End ℝ (EuclideanCliffordAlgebra m) :=
  (1 / 2 : ℝ) •
    (LinearMap.mulLeft ℝ (euclideanCliffordGenerator i * euclideanCliffordGenerator j) -
      LinearMap.mulRight ℝ (euclideanCliffordGenerator i * euclideanCliffordGenerator j))

/-- Unfolding `cliffordRotationGenerator`. -/
theorem cliffordRotationGenerator_apply (i j : Fin m) (a : EuclideanCliffordAlgebra m) :
    cliffordRotationGenerator i j a = (1 / 2 : ℝ) •
      (euclideanCliffordGenerator i * euclideanCliffordGenerator j * a -
        a * (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) :=
  rfl

/-- **The infinitesimal rotation `Ω_{ij}` on Clifford polynomials**:
`Ω_{ij} F = ½ (eᵢ eⱼ F − F eᵢ eⱼ) − L_{ij} F`, `L_{ij} = xᵢ ∂ⱼ − xⱼ ∂ᵢ`. It is the derivative at
`t = 0` of the conjugation action `spinConj (spinRotor hij t)`, `F ↦ s F(s̄ x s) s̄`
(`hasDerivAt_spinAction_spinRotor` and the right factor `s̄(t)`; compare
`polynomialAngularMomentum_eq_of_spinConj_spinRotor`, which is `Ω_{ij} F = 0` for invariant `F`);
here it is defined algebraically. On vectors it acts by `eₖ ↦ δ_{ki} eⱼ − δ_{kj} eᵢ`, and the same
on the coordinates `xₖ`. -/
def hodgeRotationGenerator (i j : Fin m) : Module.End ℝ (CliffordPolynomial m) :=
  polyCoeffMap (cliffordRotationGenerator i j) -
    (polynomialAngularMomentum i j).restrictScalars ℝ

/-- `−L_{ij}` on scalar polynomials. -/
private def polyRotationGenerator (i j : Fin m) : Module.End ℝ (MvPolynomial (Fin m) ℝ) :=
  -scalarAngularMomentum i j

private theorem hodgeRotationGenerator_tmul (i j : Fin m) (a : EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ) :
    hodgeRotationGenerator i j (a ⊗ₜ[ℝ] p) =
      cliffordRotationGenerator i j a ⊗ₜ[ℝ] p + a ⊗ₜ[ℝ] polyRotationGenerator i j p := by
  change cliffordRotationGenerator i j a ⊗ₜ[ℝ] p - a ⊗ₜ[ℝ] scalarAngularMomentum i j p = _
  rw [polyRotationGenerator, LinearMap.neg_apply, TensorProduct.tmul_neg, sub_eq_add_neg]

private theorem isLeibniz_cliffordRotationGenerator (i j : Fin m) :
    IsLeibniz (cliffordRotationGenerator i j) := fun x y => by
  simp only [cliffordRotationGenerator_apply, smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  noncomm_ring

private theorem isLeibniz_polyRotationGenerator (i j : Fin m) :
    IsLeibniz (polyRotationGenerator i j) := fun x y => by
  simp only [polyRotationGenerator, LinearMap.neg_apply, scalarAngularMomentum_apply,
    Derivation.leibniz, smul_eq_mul]
  ring

private theorem isRotationFamily_cliffordRotationGenerator :
    IsRotationFamily (cliffordRotationGenerator (m := m)) euclideanCliffordGenerator := by
  intro i j k
  have h := ι_mul_bivector_sub (i := i) (j := j) (standardBasisVector k)
  change euclideanCliffordGenerator k * (euclideanCliffordGenerator i *
    euclideanCliffordGenerator j) - euclideanCliffordGenerator i * euclideanCliffordGenerator j *
      euclideanCliffordGenerator k = _ at h
  rw [cliffordRotationGenerator_apply, ← neg_sub, h]
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [standardBasisVector, Pi.single_apply, hki, hkj, eq_comm]

private theorem isRotationFamily_polyRotationGenerator :
    IsRotationFamily (polyRotationGenerator (m := m)) X := by
  intro i j k
  simp only [polyRotationGenerator, LinearMap.neg_apply, scalarAngularMomentum_apply, pderiv_X,
    Pi.single_apply]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, eq_comm]

private theorem natFamily_generator_anticomm {n n' : ℕ} (h : n ≠ n') :
    natFamily (euclideanCliffordGenerator (n := m)) n *
        natFamily (euclideanCliffordGenerator (n := m)) n' =
      -(natFamily (euclideanCliffordGenerator (n := m)) n' *
        natFamily (euclideanCliffordGenerator (n := m)) n) := by
  unfold natFamily
  split_ifs with h₁ h₂
  · exact eq_neg_of_add_eq_zero_left
      (euclideanCliffordGenerator_anticommute (fun he => h (congrArg Fin.val he)))
  all_goals simp

private theorem natPair_generator_sq {a : ℕ} (ha : 2 * a + 1 < m) :
    complexPairMul (natPair euclideanCliffordGenerator a)
      (natPair euclideanCliffordGenerator a) = (0 : EuclideanCliffordAlgebra m × _) := by
  have h := natFamily_generator_anticomm (m := m) (n := 2 * a) (n' := 2 * a + 1) (by omega)
  simp only [complexPairMul, natPair, natFamily, show 2 * a < m by omega, ha, dite_true,
    euclideanCliffordGenerator_sq] at h ⊢
  rw [h]
  ext <;> simp

private theorem natPair_generator_anticomm {a c : ℕ} (hca : c ≠ a) :
    complexPairMul (natPair euclideanCliffordGenerator a) (natPair euclideanCliffordGenerator c) =
      -complexPairMul (natPair (m := m) euclideanCliffordGenerator c)
        (natPair euclideanCliffordGenerator a) := by
  simp only [complexPairMul, natPair]
  rw [natFamily_generator_anticomm (n := 2 * a) (n' := 2 * c) (by omega),
    natFamily_generator_anticomm (n := 2 * a + 1) (n' := 2 * c + 1) (by omega),
    natFamily_generator_anticomm (n := 2 * a) (n' := 2 * c + 1) (by omega),
    natFamily_generator_anticomm (n := 2 * a + 1) (n' := 2 * c) (by omega)]
  ext <;> simp; abel

private theorem hodgeNullVector_eq : hodgeNullVector m = natPair euclideanCliffordGenerator :=
  rfl

private theorem hodgeComplexVariable_eq : hodgeComplexVariable m = natPair X 0 :=
  rfl

/-- Operators splitting over `Cl_{0,m} ⊗ ℝ[x]` act on `a ⊗ p` factorwise. -/
private theorem complexPairApply_complexPairTmul
    (T : Module.End ℝ (CliffordPolynomial m) × Module.End ℝ (CliffordPolynomial m))
    (Tc : Module.End ℝ (EuclideanCliffordAlgebra m) × Module.End ℝ (EuclideanCliffordAlgebra m))
    (Tp : Module.End ℝ (MvPolynomial (Fin m) ℝ) × Module.End ℝ (MvPolynomial (Fin m) ℝ))
    (h₁ : ∀ a p, T.1 (a ⊗ₜ[ℝ] p) = Tc.1 a ⊗ₜ[ℝ] p + a ⊗ₜ[ℝ] Tp.1 p)
    (h₂ : ∀ a p, T.2 (a ⊗ₜ[ℝ] p) = Tc.2 a ⊗ₜ[ℝ] p + a ⊗ₜ[ℝ] Tp.2 p)
    (x : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m)
    (y : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ) :
    complexPairApply T (complexPairTmul x y) =
      complexPairTmul (complexPairApply Tc x) y + complexPairTmul x (complexPairApply Tp y) := by
  ext <;> simp only [complexPairApply, complexPairTmul, map_sub, map_add, h₁, h₂, Prod.fst_add,
    Prod.snd_add, TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.tmul_sub,
    TensorProduct.tmul_add] <;> abel

private theorem complexPairTmul_zero_left (y : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ) :
    complexPairTmul (0 : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m) y = 0 := by
  ext <;> simp [complexPairTmul]

private theorem complexPairTmul_zero_right
    (x : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m) :
    complexPairTmul x (0 : MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ) = 0 := by
  ext <;> simp [complexPairTmul]

/-- `Ω_{ij} = dL(½ eᵢ eⱼ) − ½ (· eᵢ eⱼ)`: the generator of `L(s)` (`polynomialSpinGenerator`)
followed by the generator of the right factor `s̄`. -/
private theorem hodgeRotationGenerator_eq (i j : Fin m) (F : CliffordPolynomial m) :
    hodgeRotationGenerator i j F = polynomialSpinGenerator i j F -
      (1 / 2 : ℝ) •
        polynomialRightMul (euclideanCliffordGenerator i * euclideanCliffordGenerator j) F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
    change cliffordRotationGenerator i j a ⊗ₜ[ℝ] p - a ⊗ₜ[ℝ] scalarAngularMomentum i j p =
      -(a ⊗ₜ[ℝ] scalarAngularMomentum i j p) +
        (1 / 2 : ℝ) • ((euclideanCliffordGenerator i * euclideanCliffordGenerator j * a) ⊗ₜ[ℝ] p) -
        (1 / 2 : ℝ) • ((a * (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) ⊗ₜ[ℝ] p)
    rw [cliffordRotationGenerator_apply, ← TensorProduct.smul_tmul', TensorProduct.sub_tmul,
      smul_sub]
    abel
  | add F G hF hG =>
    rw [map_add, hF, hG, polynomialSpinGenerator, polynomialSpinGenerator, polynomialSpinGenerator,
      map_add, map_add, smul_add, smul_add, smul_add]
    abel

/-- **`Ω_{ij}` is the infinitesimal rotation**: `d/dt (s(t) · F)(x)` at `t = 0` is `(Ω_{ij} F)(x)`
for the conjugation action `s · F = s F(s̄ x s) s̄` (`spinConj`) along the rotor
`s(t) = cos(t/2) + sin(t/2) eᵢ eⱼ`, in coordinates. -/
theorem hasDerivAt_spinConj_spinRotor {i j : Fin m} (hij : i ≠ j) (F : CliffordPolynomial m)
    (x : EuclideanPoint m) :
    HasDerivAt (fun t => cliffordCoordinates (cliffordPolynomialRealize m
        (spinConj (spinRotor hij t) F)) x)
      (cliffordCoordinates (cliffordPolynomialRealize m (hodgeRotationGenerator i j F)) x) 0 := by
  set B := euclideanCliffordGenerator i * euclideanCliffordGenerator j with hB
  set MR := cliffordCoordinateMap (LinearMap.mulRight ℝ B)
  set A : ℝ → EuclideanCliffordCoordinates m := fun t =>
    cliffordCoordinates (cliffordPolynomialRealize m (spinActionLinear (spinRotor hij t) F)) x
  have hA := hasDerivAt_spinAction_spinRotor hij F x
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) 0 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).cos.congr_deriv (by simp)
  have hS : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (1 / 2) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin.congr_deriv (by simp)
  have hf := (hc.smul hA).sub (hS.smul (MR.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA))
  have hfun : (fun t => cliffordCoordinates (cliffordPolynomialRealize m
      (spinConj (spinRotor hij t) F)) x) =
        fun t => Real.cos (t / 2) • A t - Real.sin (t / 2) • MR (A t) := by
    funext t
    simp only [A, MR, spinConj, LinearMap.comp_apply, cliffordPolynomialRealize_polynomialRightMul,
      star_coe_spinRotor, cliffordCoordinates_apply]
    rw [cliffordCoordinateMap_apply, LinearMap.mulRight_apply, mul_sub, mul_smul_comm, mul_one,
      mul_smul_comm, map_sub, map_smul, map_smul]
  rw [hfun]
  refine hf.congr_deriv ?_
  have hA0 : A 0 = cliffordCoordinates (cliffordPolynomialRealize m F) x := by
    simp only [A, spinActionLinear_apply, cliffordPolynomialRealize_clifford_smul,
      cliffordPolynomialRealize_cliffordLinearSubst, linearSubstMap_spinMatrix_spinRotor,
      planeRotation_zero, coe_spinRotor, zero_div, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, add_zero]
  have hcomp : (⇑MR ∘ fun t => cliffordCoordinates (cliffordPolynomialRealize m
      (spinActionLinear (spinRotor hij t) F)) x) 0 = MR (A 0) := rfl
  rw [hcomp, hA0]
  simp only [zero_div, Real.cos_zero, Real.sin_zero, zero_smul, one_smul, add_zero, zero_add]
  rw [hodgeRotationGenerator_eq, ← hB]
  simp only [MR, cliffordCoordinates_apply, cliffordCoordinateMap_apply, LinearMap.mulRight_apply,
    map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, cliffordPolynomialRealize_polynomialRightMul]

/-! ### The positive root vectors kill `w` -/

/-- **The root vector `E_{ε_a + ε_b} = Ω(ν_a, ν_b)`**, `ν_a = e_{2a} + i e_{2a+1}`, as the pair
(real part, imaginary part) `(Ω_{2a,2b} − Ω_{2a+1,2b+1}, Ω_{2a,2b+1} + Ω_{2a+1,2b})`, for indices
`i₀ = 2a`, `i₁ = 2a + 1`, `j₀ = 2b`, `j₁ = 2b + 1`. -/
def hodgeRaisingSum (i₀ i₁ j₀ j₁ : Fin m) :
    Module.End ℝ (CliffordPolynomial m) × Module.End ℝ (CliffordPolynomial m) :=
  (hodgeRotationGenerator i₀ j₀ - hodgeRotationGenerator i₁ j₁,
    hodgeRotationGenerator i₀ j₁ + hodgeRotationGenerator i₁ j₀)

/-- **The root vector `E_{ε_a − ε_b} = Ω(ν_a, ν̄_b)`**, `ν̄_b = e_{2b} − i e_{2b+1}`, as the pair
`(Ω_{2a,2b} + Ω_{2a+1,2b+1}, Ω_{2a+1,2b} − Ω_{2a,2b+1})`. -/
def hodgeRaisingDiff (i₀ i₁ j₀ j₁ : Fin m) :
    Module.End ℝ (CliffordPolynomial m) × Module.End ℝ (CliffordPolynomial m) :=
  (hodgeRotationGenerator i₀ j₀ + hodgeRotationGenerator i₁ j₁,
    hodgeRotationGenerator i₁ j₀ - hodgeRotationGenerator i₀ j₁)

/-- **The root vector `E_{ε_a} = Ω(ν_a, e_e)`** (`m` odd, `e = m − 1`), as the pair
`(Ω_{2a,e}, Ω_{2a+1,e})`. -/
def hodgeRaisingShort (i₀ i₁ e : Fin m) :
    Module.End ℝ (CliffordPolynomial m) × Module.End ℝ (CliffordPolynomial m) :=
  (hodgeRotationGenerator i₀ e, hodgeRotationGenerator i₁ e)

section RootVectors

variable {a b : ℕ} {i₀ i₁ j₀ j₁ : Fin m}

private theorem hodgeRotationGenerator_sub_tmul (i j i' j' : Fin m) (x : EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ) :
    (hodgeRotationGenerator i j - hodgeRotationGenerator i' j') (x ⊗ₜ[ℝ] p) =
      (cliffordRotationGenerator i j - cliffordRotationGenerator i' j') x ⊗ₜ[ℝ] p +
        x ⊗ₜ[ℝ] (polyRotationGenerator i j - polyRotationGenerator i' j') p := by
  simp only [LinearMap.sub_apply, hodgeRotationGenerator_tmul, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub]
  abel

private theorem hodgeRotationGenerator_add_tmul (i j i' j' : Fin m) (x : EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ) :
    (hodgeRotationGenerator i j + hodgeRotationGenerator i' j') (x ⊗ₜ[ℝ] p) =
      (cliffordRotationGenerator i j + cliffordRotationGenerator i' j') x ⊗ₜ[ℝ] p +
        x ⊗ₜ[ℝ] (polyRotationGenerator i j + polyRotationGenerator i' j') p := by
  simp only [LinearMap.add_apply, hodgeRotationGenerator_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add]
  abel

/-- **`E_{ε_a + ε_b} w = 0`** [DLS11, Theorem 2]: the root vector `Ω(ν_a, ν_b)` kills
`w = Re w + i Im w`, i.e. `E₁ Re w − E₂ Im w = 0` and `E₂ Re w + E₁ Im w = 0` for
`(E₁, E₂) = hodgeRaisingSum`. -/
theorem complexPairApply_hodgeRaisingSum (hi₀ : i₀.val = 2 * a) (hi₁ : i₁.val = 2 * a + 1)
    (hj₀ : j₀.val = 2 * b) (hj₁ : j₁.val = 2 * b + 1) (s k : ℕ) :
    complexPairApply (hodgeRaisingSum i₀ i₁ j₀ j₁) (hodgeHighestWeight m s k) = 0 := by
  rw [hodgeHighestWeight, hodgeRaisingSum, complexPairApply_complexPairTmul _
    (cliffordRotationGenerator i₀ j₀ - cliffordRotationGenerator i₁ j₁,
      cliffordRotationGenerator i₀ j₁ + cliffordRotationGenerator i₁ j₀)
    (polyRotationGenerator i₀ j₀ - polyRotationGenerator i₁ j₁,
      polyRotationGenerator i₀ j₁ + polyRotationGenerator i₁ j₀)
    (hodgeRotationGenerator_sub_tmul _ _ _ _) (hodgeRotationGenerator_add_tmul _ _ _ _),
    hodgeNullVector_eq, hodgeComplexVariable_eq,
    complexPairApply_prod ((isLeibniz_cliffordRotationGenerator _ _).sub
      (isLeibniz_cliffordRotationGenerator _ _)) ((isLeibniz_cliffordRotationGenerator _ _).add
      (isLeibniz_cliffordRotationGenerator _ _)) 0 s (fun c _ _ =>
        complexPairApply_sum_natPair isRotationFamily_cliffordRotationGenerator hi₀ hi₁ hj₀ hj₁ c),
    complexPairApply_pow ((isLeibniz_polyRotationGenerator _ _).sub
      (isLeibniz_polyRotationGenerator _ _)) ((isLeibniz_polyRotationGenerator _ _).add
      (isLeibniz_polyRotationGenerator _ _))
      (complexPairApply_sum_natPair isRotationFamily_polyRotationGenerator hi₀ hi₁ hj₀ hj₁ 0),
    complexPairTmul_zero_left, complexPairTmul_zero_right, add_zero]

/-- **`E_{ε_a − ε_b} w = 0`** [DLS11, Theorem 2], `a < b`: the root vector `Ω(ν_a, ν̄_b)` kills
`w`. It moves the factor `ν_b` (if present) to `−2 ν_a`, and `ν_a` is then a factor twice, while
`ν_a² = 0` and `ν_a` anticommutes with the other factors. -/
theorem complexPairApply_hodgeRaisingDiff (hab : a < b) (hi₀ : i₀.val = 2 * a)
    (hi₁ : i₁.val = 2 * a + 1) (hj₀ : j₀.val = 2 * b) (hj₁ : j₁.val = 2 * b + 1) (s k : ℕ) :
    complexPairApply (hodgeRaisingDiff i₀ i₁ j₀ j₁) (hodgeHighestWeight m s k) = 0 := by
  have hl₁ := (isLeibniz_cliffordRotationGenerator i₀ j₀).add
    (isLeibniz_cliffordRotationGenerator i₁ j₁)
  have hl₂ := (isLeibniz_cliffordRotationGenerator i₁ j₀).sub
    (isLeibniz_cliffordRotationGenerator i₀ j₁)
  have hc : ∀ c, c ≠ b → complexPairApply (cliffordRotationGenerator i₀ j₀ +
      cliffordRotationGenerator i₁ j₁, cliffordRotationGenerator i₁ j₀ -
        cliffordRotationGenerator i₀ j₁) (natPair euclideanCliffordGenerator c) = 0 :=
    fun c hcb => complexPairApply_diff_natPair isRotationFamily_cliffordRotationGenerator hi₀ hi₁
      hj₀ hj₁ hcb
  have hclif : complexPairApply (cliffordRotationGenerator i₀ j₀ +
      cliffordRotationGenerator i₁ j₁, cliffordRotationGenerator i₁ j₀ -
        cliffordRotationGenerator i₀ j₁)
      (complexPairProd (natPair euclideanCliffordGenerator) 0 s) = 0 := by
    by_cases has : a < s
    · exact complexPairApply_prod_of_mem hl₁ hl₂ hc
        (complexPairApply_diff_natPair_self isRotationFamily_cliffordRotationGenerator hab.ne hi₀
          hi₁ hj₀ hj₁)
        (natPair_generator_sq (by have := i₁.2; omega))
        (fun c hca => natPair_generator_anticomm hca) hab s 0 (Nat.zero_le a) (by omega)
    · exact complexPairApply_prod hl₁ hl₂ 0 s (fun c _ hc' => hc c (by omega))
  rw [hodgeHighestWeight, hodgeRaisingDiff, complexPairApply_complexPairTmul _
    (cliffordRotationGenerator i₀ j₀ + cliffordRotationGenerator i₁ j₁,
      cliffordRotationGenerator i₁ j₀ - cliffordRotationGenerator i₀ j₁)
    (polyRotationGenerator i₀ j₀ + polyRotationGenerator i₁ j₁,
      polyRotationGenerator i₁ j₀ - polyRotationGenerator i₀ j₁)
    (hodgeRotationGenerator_add_tmul _ _ _ _) (hodgeRotationGenerator_sub_tmul _ _ _ _),
    hodgeNullVector_eq, hodgeComplexVariable_eq, hclif,
    complexPairApply_pow ((isLeibniz_polyRotationGenerator _ _).add
      (isLeibniz_polyRotationGenerator _ _)) ((isLeibniz_polyRotationGenerator _ _).sub
      (isLeibniz_polyRotationGenerator _ _))
      (complexPairApply_diff_natPair isRotationFamily_polyRotationGenerator hi₀ hi₁ hj₀ hj₁
        (by omega)),
    complexPairTmul_zero_left, complexPairTmul_zero_right, add_zero]

/-- **`E_{ε_a} w = 0`** [DLS11, Theorem 2], for `m` odd with `e = m − 1` (any index `e ≥ 2s`,
`e ≥ 2`): the root vector `Ω(ν_a, e_e)` kills `w`. -/
theorem complexPairApply_hodgeRaisingShort {e : Fin m} (hi₀ : i₀.val = 2 * a)
    (hi₁ : i₁.val = 2 * a + 1) {s : ℕ} (he : 2 * s ≤ e.val) (he' : 2 ≤ e.val) (k : ℕ) :
    complexPairApply (hodgeRaisingShort i₀ i₁ e) (hodgeHighestWeight m s k) = 0 := by
  have hT : ∀ (i : Fin m) x p, hodgeRotationGenerator i e (x ⊗ₜ[ℝ] p) =
      cliffordRotationGenerator i e x ⊗ₜ[ℝ] p + x ⊗ₜ[ℝ] polyRotationGenerator i e p :=
    fun i => hodgeRotationGenerator_tmul i e
  rw [hodgeHighestWeight, hodgeRaisingShort, complexPairApply_complexPairTmul _
    (cliffordRotationGenerator i₀ e, cliffordRotationGenerator i₁ e)
    (polyRotationGenerator i₀ e, polyRotationGenerator i₁ e) (hT i₀) (hT i₁),
    hodgeNullVector_eq, hodgeComplexVariable_eq,
    complexPairApply_prod (isLeibniz_cliffordRotationGenerator _ _)
      (isLeibniz_cliffordRotationGenerator _ _) 0 s (fun c _ hc =>
        complexPairApply_short_natPair isRotationFamily_cliffordRotationGenerator hi₀ hi₁
          (by omega) (by omega)),
    complexPairApply_pow (isLeibniz_polyRotationGenerator _ _)
      (isLeibniz_polyRotationGenerator _ _)
      (complexPairApply_short_natPair isRotationFamily_polyRotationGenerator hi₀ hi₁
        (by omega) (by omega)),
    complexPairTmul_zero_left, complexPairTmul_zero_right, add_zero]

end RootVectors

end CliffordAnalysis
