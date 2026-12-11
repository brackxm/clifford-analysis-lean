/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianPolynomialFischer
public import CliffordAnalysis.Hermitian.WittBasis

/-!
# The Fischer inner product of `ℂ_{2n}`-valued polynomials

The polynomials in `z`, `z^c` with values in `ℂ_{2n} = ℂ ⊗ Cl_{0,2n}` (`HermPoly n`, the model of
`ClassicalAnalysis/DiracWeyl/HermitianPolynomial.lean` with `A = ℂ_{2n}` and the generators
`complexEucGens`), and [BDeSS08b, §4.2]'s Fischer inner product on them:

* `fischerDual R` — **the Fischer dual** `R†(2∂_z†, 2∂_z)`: the substitutions `zⱼ ↦ 2∂_{zⱼ}`,
  `zⱼᶜ ↦ 2∂_{zⱼᶜ}` (`x ↦ ∂_x`, `y ↦ ∂_y`), `i ↦ −i` and `a ↦ a†` on the values;
* `hermPolyFischer R S` — **the Fischer inner product** `(R; S)`; `hermPolyFischer_eq_fischerDual`
  — **`(R; S) = [R†(2∂_z†, 2∂_z) S]₀`**, `[·]₀` the scalar part of the constant term;
* `hermPolyFischer_eq_two_pow_smul` — on `P_{k,l}` it is `2^{k+l}` times the form `⟨·, ·⟩` of
  `ClassicalAnalysis/DiracWeyl/HermitianPolynomialFischer.lean`, which is Hermitian and positive
  definite (`hermPolyFischer_conj`, `hermPolyFischer_self_eq_zero`);
* `basisInner_complexEucGens` — the generators are skew for `(x, y) = [x†y]₀`, so the Hermitean
  Fischer decompositions of that file hold for `ℂ_{2n}`-valued polynomials.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis MvPolynomial TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

/-- The `ℂ_{2n}`-valued polynomials in `z`, `z^c`. -/
abbrev HermPoly (n : ℕ) := HPoly (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n

/-- The basis `e_A` of `ℂ_m` over `ℂ`. -/
def cliffordCBasis (m : ℕ) :
    Module.Basis (Finset (Fin m)) ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  Algebra.TensorProduct.basis ℂ (euclideanCliffordBasis m)

private theorem cliffordCBasis_coord {m : ℕ} (S : Finset (Fin m)) (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    (cliffordCBasis m).coord S x = complexCliffordCoord m S x := by
  rw [Module.Basis.coord_apply, complexCliffordCoord_eq_repr]; rfl

/-- `(x, y)_b = [x†y]₀`. -/
theorem basisInner_cliffordCBasis {m : ℕ} (x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    basisInner (cliffordCBasis m) x y = complexCliffordCoord m ∅ (complexCliffordConj m x * y) := by
  rw [complexCliffordCoord_empty_conj_mul, basisInner]
  simp only [cliffordCBasis_coord]

/-- **The generators are skew**: `[(eₐx)†y]₀ = −[x†(eₐy)]₀`. -/
theorem basisInner_complexEucGens (a : Fin (n + n)) (x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    basisInner (cliffordCBasis (n + n)) ((complexEucGens (n + n)).G a * x) y =
      -basisInner (cliffordCBasis (n + n)) x ((complexEucGens (n + n)).G a * y) := by
  have hc : complexCliffordConj (n + n) ((complexEucGens (n + n)).G a) =
      (-1 : ℝ) • (complexEucGens (n + n)).G a := by
    rw [neg_one_smul]; exact complexCliffordConj_one_tmul_generator a
  rw [basisInner_cliffordCBasis, basisInner_cliffordCBasis, complexCliffordConj_mul, hc,
    mul_smul_comm, smul_mul_assoc, map_smul, mul_assoc, neg_one_smul]

/-- `[e_A† y]₀ = y_A`. -/
private theorem complexCliffordCoord_conj_basis_mul {m : ℕ} (S : Finset (Fin m))
    (y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    complexCliffordCoord m ∅ (complexCliffordConj m (cliffordCBasis m S) * y) =
      complexCliffordCoord m S y := by
  rw [complexCliffordCoord_empty_conj_mul]
  simp_rw [← cliffordCBasis_coord, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp

private theorem complexCliffordCoord_smul {m : ℕ} (S : Finset (Fin m)) (c : ℂ)
    (y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    complexCliffordCoord m S (c • y) = c * complexCliffordCoord m S y := by
  rw [← cliffordCBasis_coord, ← cliffordCBasis_coord, map_smul, smul_eq_mul]

/-! ## The Fischer dual and the Fischer inner product -/

/-- The substitution `zⱼ ↦ 2zⱼ`, `zⱼᶜ ↦ 2zⱼᶜ`. -/
def scaleTwo (n : ℕ) : Module.End ℂ (HZPoly n) :=
  (aeval fun a => C (2 : ℂ) * X a : HZPoly n →ₐ[ℂ] HZPoly n).toLinearMap

private theorem scaleTwo_monomial (μ : Fin (n + n) →₀ ℕ) :
    scaleTwo n (monomial μ 1) = (2 : ℂ) ^ (degZ μ + degZc μ) • monomial μ 1 := by
  rw [scaleTwo, AlgHom.toLinearMap_apply, aeval_monomial, map_one, one_mul]
  simp_rw [mul_pow]
  rw [Finsupp.prod_mul, monomial_eq, C_1, one_mul, Finsupp.prod_pow, smul_eq_C_mul]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum, ← map_pow, Fin.sum_univ_add]
  rfl

/-- **The Fischer dual** `R†(2∂_z†, 2∂_z)` of `R = ∑_A R_A e_A`: `∑_A R̄_A(2∂) e_A†`. -/
def fischerDual (R : HermPoly n) : Module.End ℂ (HermPoly n) :=
  ∑ S, hzPolyOp _ (polyDiffOperator (map (starRingEnd ℂ)
      (scaleTwo n (polyCoord (cliffordCBasis (n + n)) S R)))) *
    coefOp (complexCliffordConj (n + n) (cliffordCBasis (n + n) S))

/-- The constant term of a polynomial. -/
def constTerm : HermPoly n →ₗ[ℂ] ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n) :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ (MvPolynomial.lcoeff ℂ (0 : Fin (n + n) →₀ ℕ)).rTensor _

private theorem constTerm_tmul (p : HZPoly n) (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    constTerm (p ⊗ₜ x) = p.coeff 0 • x := by
  simp [constTerm]

/-- **The Fischer inner product** [BDeSS08b, Definition 4]: `(R; S) = ⟨R(2z, 2z^c), S⟩`. -/
def hermPolyFischer (R S : HermPoly n) : ℂ :=
  hPolyFischerForm (cliffordCBasis (n + n)) (hzPolyOp _ (scaleTwo n) R) S

private theorem fischerDual_add (R R' : HermPoly n) : fischerDual (R + R') = fischerDual R + fischerDual R' := by
  simp only [fischerDual, ← Finset.sum_add_distrib, map_add, polyDiffOperator_add, hzPolyOp_add,
    add_mul]

private theorem fischerDual_tmul (p q : HZPoly n) (x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    fischerDual (p ⊗ₜ x) (q ⊗ₜ y) = ∑ S, (starRingEnd ℂ ((cliffordCBasis (n + n)).coord S x) •
      polyDiffOperator (map (starRingEnd ℂ) (scaleTwo n p)) q) ⊗ₜ
        (complexCliffordConj (n + n) (cliffordCBasis (n + n) S) * y) := by
  rw [fischerDual, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_apply_eq_comp, coefOp_tmul, hzPolyOp_tmul, polyCoord_tmul, map_smul, smul_eq_C_mul, map_mul,
    map_C, ← smul_eq_C_mul, polyDiffOperator_smul, LinearMap.smul_apply]

/-- **[BDeSS08b, Definition 4]**: `(R; S) = [R†(2∂_z†, 2∂_z) S]₀`, the scalar part of the
constant term. -/
theorem hermPolyFischer_eq_fischerDual (R S : HermPoly n) :
    hermPolyFischer R S = complexCliffordCoord (n + n) ∅ (constTerm (fischerDual R S)) := by
  induction R using TensorProduct.inductionOn with
  | add R R' hR hR' =>
    rw [hermPolyFischer, map_add, map_add, LinearMap.add_apply, ← hermPolyFischer, ← hermPolyFischer,
      hR, hR', fischerDual_add, LinearMap.add_apply, map_add, map_add]
  | tmul p x =>
    induction S using TensorProduct.inductionOn with
    | add S S' hS hS' =>
      rw [hermPolyFischer, map_add, ← hermPolyFischer, ← hermPolyFischer, hS, hS', map_add, map_add,
        map_add]
    | tmul q y =>
      rw [hermPolyFischer, hzPolyOp_tmul, hPolyFischerForm_tmul, fischerDual_tmul, map_sum, map_sum,
        hermFischer_eq_coeff_zero, basisInner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [constTerm_tmul, complexCliffordCoord_smul, complexCliffordCoord_conj_basis_mul,
        ← cliffordCBasis_coord, coeff_smul, smul_eq_mul]
      ring

private theorem hzPolyOp_scaleTwo_of_mem {k l : ℤ} {R : HermPoly n} (hR : R ∈ hPolyHom _ n k l) :
    hzPolyOp _ (scaleTwo n) R = ((2 : ℂ) ^ (k + l).toNat) • R := by
  induction hR using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, a, h1, h2, rfl⟩ := hx
    rw [hzPolyOp_tmul, scaleTwo_monomial, smul_tmul']
    congr 3
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

/-- On `P_{k,l}` the Fischer inner product is `2^{k+l} ⟨·, ·⟩`. -/
private theorem hermPolyFischer_eq_two_pow_smul {k l : ℤ} {R : HermPoly n} (hR : R ∈ hPolyHom _ n k l)
    (S : HermPoly n) :
    hermPolyFischer R S = (2 : ℂ) ^ (k + l).toNat * hPolyFischerForm (cliffordCBasis (n + n)) R S := by
  rw [hermPolyFischer, hzPolyOp_scaleTwo_of_mem hR, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    map_pow, map_ofNat]

/-- **[BDeSS08b, Lemma 22]**: the Fischer inner product is Hermitian on `P_{k,l}`. -/
theorem hermPolyFischer_conj {k l : ℤ} {R S : HermPoly n} (hR : R ∈ hPolyHom _ n k l)
    (hS : S ∈ hPolyHom _ n k l) : starRingEnd ℂ (hermPolyFischer R S) = hermPolyFischer S R := by
  rw [hermPolyFischer_eq_two_pow_smul hR, hermPolyFischer_eq_two_pow_smul hS, map_mul,
    hPolyFischerForm_conj, map_pow, map_ofNat]

/-- **[BDeSS08b, Lemma 22]**: the Fischer inner product is positive definite on `P_{k,l}`. -/
theorem hermPolyFischer_self {k l : ℤ} {R : HermPoly n} (hR : R ∈ hPolyHom _ n k l) :
    (∃ r : ℝ, 0 ≤ r ∧ hermPolyFischer R R = r) ∧ (hermPolyFischer R R = 0 → R = 0) := by
  obtain ⟨r, hr, h⟩ := hPolyFischerForm_self_eq_ofReal (cliffordCBasis (n + n)) R
  rw [hermPolyFischer_eq_two_pow_smul hR, h]
  refine ⟨⟨2 ^ (k + l).toNat * r, by positivity, by push_cast; ring⟩, fun h0 => ?_⟩
  refine hPolyFischerForm_self_eq_zero (cliffordCBasis (n + n)) ?_
  rw [h]
  exact (mul_eq_zero.1 h0).resolve_left (by simp)

private theorem hermPolyFischer_eq_zero_iff {k l : ℤ} {R : HermPoly n} (hR : R ∈ hPolyHom _ n k l)
    (S : HermPoly n) :
    hermPolyFischer R S = 0 ↔ hPolyFischerForm (cliffordCBasis (n + n)) R S = 0 := by
  rw [hermPolyFischer_eq_two_pow_smul hR, mul_eq_zero, or_iff_right (by simp)]

/-! ## The Hermitean Fischer decompositions of `ℂ_{2n}`-valued polynomials -/

/-- The Dirac–Weyl system of the `ℂ_{2n}`-valued polynomials in `z`, `z^c`. -/
abbrev hermPolyDW (n : ℕ) : DiracWeylSystem (Module.End ℂ (HermPoly n)) (n + n) :=
  hPolyDW (complexEucGens (n + n))

private theorem hermPolyFischer_eq_zero_of_mem {k l : ℤ} {u w : HermPoly n} (hu : u ∈ hPolyHom _ n k l)
    (h : hPolyFischerForm (cliffordCBasis (n + n)) u w = 0) : hermPolyFischer u w = 0 :=
  (hermPolyFischer_eq_zero_iff hu w).2 h

/-- **[BDeSS08b, Theorem 3]**: `P_{k,l} = M⁺_{k,l} ⊕⊥ (z P_{k−1,l} + z† P_{k,l−1})`. -/
theorem hermPoly_little (k l : ℤ) :
    hMonPoly (complexEucGens (n + n)) k l ⊔ hzRange (complexEucGens (n + n)) k l = hPolyHom _ n k l ∧
      Disjoint (hMonPoly (complexEucGens (n + n)) k l) (hzRange (complexEucGens (n + n)) k l) ∧
      ∀ u ∈ hMonPoly (complexEucGens (n + n)) k l, ∀ w ∈ hzRange (complexEucGens (n + n)) k l,
        hermPolyFischer u w = 0 := by
  obtain ⟨h1, h2, h3⟩ := hPolyFischer_little (cliffordCBasis (n + n)) (complexEucGens (n + n))
    basisInner_complexEucGens k l
  exact ⟨h1, h2, fun u hu w hw =>
    hermPolyFischer_eq_zero_of_mem (hMonPoly_le _ k l hu) (h3 u hu w hw)⟩

/-- **[BDeSS08b, Theorem 3]**: `R = P + z R⁽¹⁾ + z† R⁽²⁾` with a unique `h`-spherical monogenic
`P`. -/
theorem hermPoly_little_existsUnique {k l : ℤ} {R : HermPoly n} (hR : R ∈ hPolyHom _ n k l) :
    ∃! P, P ∈ hMonPoly (complexEucGens (n + n)) k l ∧ ∃ R₁ ∈ hPolyHom _ n (k - 1) l,
      ∃ R₂ ∈ hPolyHom _ n k (l - 1), R = P + (hermPolyDW n).hz R₁ + (hermPolyDW n).hzDagger R₂ := by
  obtain ⟨h1, h2, -⟩ := hermPoly_little (n := n) k l
  rw [← h1] at hR
  obtain ⟨P, hP, _, hw, rfl⟩ := Submodule.mem_sup.1 hR
  obtain ⟨_, ⟨R₁, hR₁, rfl⟩, _, ⟨R₂, hR₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  refine ⟨P, ⟨hP, R₁, hR₁, R₂, hR₂, by rw [add_assoc]⟩, ?_⟩
  rintro P' ⟨hP', R₁', hR₁', R₂', hR₂', h⟩
  have hmem : P' - P ∈ hzRange (complexEucGens (n + n)) k l := by
    have : P' - P = (hermPolyDW n).hz R₁ + (hermPolyDW n).hzDagger R₂ -
        ((hermPolyDW n).hz R₁' + (hermPolyDW n).hzDagger R₂') := by
      have h' : P' + ((hermPolyDW n).hz R₁' + (hermPolyDW n).hzDagger R₂') =
          P + ((hermPolyDW n).hz R₁ + (hermPolyDW n).hzDagger R₂) := by rw [h]; abel
      rw [sub_eq_sub_iff_add_eq_add, h']; abel
    rw [this]
    exact sub_mem (add_mem (Submodule.mem_sup_left ⟨R₁, hR₁, rfl⟩)
        (Submodule.mem_sup_right ⟨R₂, hR₂, rfl⟩))
      (add_mem (Submodule.mem_sup_left ⟨R₁', hR₁', rfl⟩) (Submodule.mem_sup_right ⟨R₂', hR₂', rfl⟩))
  exact sub_eq_zero.1 ((Submodule.disjoint_def.1 h2) _ (sub_mem hP' hP) hmem)

/-- **[BDeSS08b, Proposition 5]**: `z P_{k−1,l} + z† P_{k,l−1} = (z M⁺_{k−1,l} + z† M⁺_{k,l−1})
⊕⊥ (z z† P_{k−1,l−1} + z† z P_{k−1,l−1})`. -/
theorem hermPoly_split (k l : ℤ) :
    hzMonRange (complexEucGens (n + n)) k l ⊔ hzzRange (complexEucGens (n + n)) k l =
        hzRange (complexEucGens (n + n)) k l ∧
      Disjoint (hzMonRange (complexEucGens (n + n)) k l) (hzzRange (complexEucGens (n + n)) k l) ∧
      ∀ u ∈ hzMonRange (complexEucGens (n + n)) k l, ∀ w ∈ hzzRange (complexEucGens (n + n)) k l,
        hermPolyFischer u w = 0 := by
  obtain ⟨h1, h2, h3⟩ := hPolyFischer_split (cliffordCBasis (n + n)) basisInner_complexEucGens
    (𝔊 := complexEucGens (n + n)) k l
  refine ⟨h1, h2, fun u hu w hw => hermPolyFischer_eq_zero_of_mem (k := k) (l := l) ?_ (h3 u hu w hw)⟩
  exact hzRange_le _ k l (hzMonRange_sup_hzzRange_le _ k l (Submodule.mem_sup_left hu))

/-- **[BDeSS08b, Proposition 5]**: `F = z P_{k−1,l} + z† P_{k,l−1} + z z† R + z† z R̃` with
`z P_{k−1,l}` and `z† P_{k,l−1}` unique. -/
theorem hermPoly_split_unique {k l : ℤ} {P₁ P₁' P₂ P₂' R₁ R₁' R₂ R₂' : HermPoly n}
    (hP₁ : P₁ ∈ hMonPoly (complexEucGens (n + n)) (k - 1) l)
    (hP₁' : P₁' ∈ hMonPoly (complexEucGens (n + n)) (k - 1) l)
    (hP₂ : P₂ ∈ hMonPoly (complexEucGens (n + n)) k (l - 1))
    (hP₂' : P₂' ∈ hMonPoly (complexEucGens (n + n)) k (l - 1))
    (hR₁ : R₁ ∈ hPolyHom _ n (k - 1) (l - 1)) (hR₁' : R₁' ∈ hPolyHom _ n (k - 1) (l - 1))
    (hR₂ : R₂ ∈ hPolyHom _ n (k - 1) (l - 1)) (hR₂' : R₂' ∈ hPolyHom _ n (k - 1) (l - 1))
    (h : (hermPolyDW n).hz P₁ + (hermPolyDW n).hzDagger P₂ +
          ((hermPolyDW n).hz * (hermPolyDW n).hzDagger) R₁ +
          ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) R₂ =
        (hermPolyDW n).hz P₁' + (hermPolyDW n).hzDagger P₂' +
          ((hermPolyDW n).hz * (hermPolyDW n).hzDagger) R₁' +
          ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) R₂') :
    (hermPolyDW n).hz P₁ = (hermPolyDW n).hz P₁' ∧
      (hermPolyDW n).hzDagger P₂ = (hermPolyDW n).hzDagger P₂' :=
  (hPolyFischer_corollary_unique (cliffordCBasis (n + n)) basisInner_complexEucGens
    (zero_mem _) (zero_mem _) hP₁ hP₁' hP₂ hP₂' hR₁ hR₁' hR₂ hR₂'
    (by simpa only [zero_add] using h) (P := 0) (P' := 0) (k := k) (l := l)).2

/-- **[BDeSS08b, Theorem 4 (ii)]**: `P_{k,l} = ⨁ₛ (wₛ M⁺ + w'ₛ M⁺)`, the pieces mutually orthogonal. -/
theorem hermPoly_orthogonal (k l : ℤ) :
    ⨆ s, hPolyPiece (complexEucGens (n + n)) k l s = hPolyHom _ n k l ∧
      ∀ s t, s ≠ t → ∀ u ∈ hPolyPiece (complexEucGens (n + n)) k l s,
        ∀ w ∈ hPolyPiece (complexEucGens (n + n)) k l t, hermPolyFischer u w = 0 :=
  ⟨iSup_hPolyPiece (cliffordCBasis (n + n)) basisInner_complexEucGens k l,
    fun _ _ hst _ hu _ hw => hermPolyFischer_eq_zero_of_mem
      (hPolyPiece_le_hPolyHom _ k l _ hu)
      (hPolyPiece_orthogonal (cliffordCBasis (n + n)) basisInner_complexEucGens k l hst hu hw)⟩

/-- **The uniqueness in [BDeSS08b, Theorem 4 (i)]** for `ℂ_{2n}`-valued polynomials: two decompositions
of the printed form have equal summands. -/
theorem hermPolyFischer_full_printed_unique (k l : ℕ)
    {P₀ A₁ B₁ P₀' A₁' B₁' : HermPoly n} {P Q U V P' Q' U' V' : ℕ → HermPoly n}
    (h₀ : P₀ ∈ hMonPoly (complexEucGens (n + n)) k l) (h₁ : A₁ ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - 1) l) (h₂ : B₁ ∈ hMonPoly (complexEucGens (n + n)) k ((l : ℤ) - 1))
    (hp : ∀ p : ℕ, P p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p) ∧ Q p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p) ∧
      U p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p - 1) ∧ V p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p - 1) ((l : ℤ) - p))
    (h₀' : P₀' ∈ hMonPoly (complexEucGens (n + n)) k l) (h₁' : A₁' ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - 1) l) (h₂' : B₁' ∈ hMonPoly (complexEucGens (n + n)) k ((l : ℤ) - 1))
    (hp' : ∀ p : ℕ, P' p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p) ∧ Q' p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p) ∧
      U' p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p - 1) ∧ V' p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p - 1) ((l : ℤ) - p))
    (h : P₀ + (hermPolyDW n).hz A₁ + (hermPolyDW n).hzDagger B₁ +
        ∑ p ∈ Finset.Icc 1 (k + l), ((hermPolyDW n).hNormSq ^ (p - 1)) (((hermPolyDW n).hz * (hermPolyDW n).hzDagger) (P p) + ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) (Q p)) +
        ∑ p ∈ Finset.Icc 1 (k + l), ((hermPolyDW n).hNormSq ^ (p - 1)) (((hermPolyDW n).hzDagger * (hermPolyDW n).hz * (hermPolyDW n).hzDagger) (U p) + ((hermPolyDW n).hz * (hermPolyDW n).hzDagger * (hermPolyDW n).hz) (V p)) =
      P₀' + (hermPolyDW n).hz A₁' + (hermPolyDW n).hzDagger B₁' +
        ∑ p ∈ Finset.Icc 1 (k + l), ((hermPolyDW n).hNormSq ^ (p - 1)) (((hermPolyDW n).hz * (hermPolyDW n).hzDagger) (P' p) + ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) (Q' p)) +
        ∑ p ∈ Finset.Icc 1 (k + l), ((hermPolyDW n).hNormSq ^ (p - 1)) (((hermPolyDW n).hzDagger * (hermPolyDW n).hz * (hermPolyDW n).hzDagger) (U' p) + ((hermPolyDW n).hz * (hermPolyDW n).hzDagger * (hermPolyDW n).hz) (V' p))) :
    P₀ = P₀' ∧ (hermPolyDW n).hz A₁ = (hermPolyDW n).hz A₁' ∧ (hermPolyDW n).hzDagger B₁ = (hermPolyDW n).hzDagger B₁' ∧
      ∀ p ∈ Finset.Icc 1 (k + l), (hermPolyDW n).hzDagger (P p) = (hermPolyDW n).hzDagger (P' p) ∧ (hermPolyDW n).hz (Q p) = (hermPolyDW n).hz (Q' p) ∧
        (hermPolyDW n).hzDagger (U p) = (hermPolyDW n).hzDagger (U' p) ∧ (hermPolyDW n).hz (V p) = (hermPolyDW n).hz (V' p) := by
  have w := fun {a b : ℤ} {x : HermPoly n} (hx : x ∈ hMonPoly (complexEucGens (n + n)) a b) =>
    hMonPoly_le_hzWordSpace _ a b hx
  exact hPolyFischer_full_printed_unique (cliffordCBasis (n + n)) basisInner_complexEucGens (k + l)
    (w h₀) (w h₁) (w h₂) (w h₀') (w h₁') (w h₂')
    (fun p => ⟨w (hp p).1, w (hp p).2.1, w (hp p).2.2.1, w (hp p).2.2.2⟩)
    (fun p => ⟨w (hp' p).1, w (hp' p).2.1, w (hp' p).2.2.1, w (hp' p).2.2.2⟩) h

end CliffordAnalysis
