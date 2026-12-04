/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.Spin.PinSurjective
public import CliffordAnalysis.Spherical.MonogenicIrreducibility
public import CliffordAnalysis.Polynomial.SpinorFischer
public import CliffordAnalysis.Euclidean.WeylSpinor

/-!
# The `Pin(n)` action `L(s) f(x) = s f(s̄ x s)` on Clifford, complex and spinor valued polynomials

[Bra10, p. 2] calls each term `X^p M_k(ℝ^m; S)` of the Fischer decomposition an irreducible
`Pin(m)`-module.  The library's `Spin(n)` action `spinActionLinear` is `L(s) f = s · (f ∘ A_s)`
with the rows of `A_s` the vectors `s eⱼ s̄`; for `s ∈ Pin(n)` the conjugates `s eⱼ s̄` are again
vectors (`ŝ = ±s`, `pinMatrix_spec`), so the same formula defines the `Pin(n)` action:

* `pinConjMatrix`, `pinConjMatrix_spec` — the rows `s eⱼ s̄`; `pinConjMatrix_mul`,
  `pinConjMatrix_one` — the anti-homomorphism property;
* `pinActionLinear` — **`L(s) f(x) = s f(s̄ x s)`**, `s ∈ Pin(n)`; `pinActionLinear_mul`,
  `pinActionLinear_one` — an action; `pinActionLinear_toPin` — on `Spin(n)` it is
  `spinActionLinear`;
* `pinActionLinear_polynomialDirac`, `pinActionLinear_polynomialPosition`,
  `pinActionLinear_polynomialRightMul` — **it commutes with `∂`, with `X` and with right
  multiplication**, for odd `s` too (the hypotheses of `polynomialDirac_spinSubst` and
  `polynomialPosition_spinSubst` are `s̄ s = s s̄ = 1` and the rows, not the parity);
  `pinActionLinear_mem_homogeneousMonogenicSubmodule` — it keeps `M_k`;
* `pinHatActionLinear` — **the source's form `L(s) P(X) = s P(ŝ⁻¹ X s)`** [BDS10, §4]:
  `ŝ⁻¹ = s̃` (`involute_mul_reverse`) and `ŝ⁻¹ X s = ±s̄ X s` (`reverse_mul_ι_mul`), so on
  homogeneous polynomials of degree `d` it is `(±1)^d L(s)` (`pinHatActionLinear_of_mem_homogeneous`)
  and on `Spin(n)` it is `L(s)` (`pinHatActionLinear_toPin`);
* `pinActionLinear_leftMul` — `L(s)(a f) = (s a s̄) L(s) f`; for `n` even and `s = e₀`, `e_N`
  anticommutes with the action (`pinActionLinear_gen_pseudoscalar_of_even`).

The complexified action `pinActionLinear s` base-changed to `ℂ` acts on the `ℂ_n`- and spinor
valued polynomials of `Polynomial/SpinorFischer.lean` and commutes with right multiplication by
`ℂ_n` (`complexRightMul_pinActionLinear`), hence keeps the spinor values.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TensorProduct ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- For `s ∈ Pin(n)` the conjugates `s eⱼ s̄` are vectors: they are `±ŝ eⱼ s̄`. -/
theorem exists_pinConjMatrix (s : pinGroup (euclideanQuadraticForm n)) :
    ∃ A : Fin n → Fin n → ℝ, ∀ j, (∑ i, A j i • ιₙ (standardBasisVector i)) =
      (s : EuclideanCliffordAlgebra n) * ιₙ (standardBasisVector j) *
        star (s : EuclideanCliffordAlgebra n) := by
  rcases involute_eq_or_eq_neg_of_mem_pinGroup s.2 with h | h
  · exact ⟨pinMatrix s, fun j => by rw [pinMatrix_spec, h, pinGroup.coe_star]⟩
  · refine ⟨fun j i => -pinMatrix s j i, fun j => ?_⟩
    simp only [neg_smul, Finset.sum_neg_distrib, pinMatrix_spec, h, pinGroup.coe_star, neg_mul,
      neg_neg]

/-- The conjugation matrix of `s ∈ Pin(n)`: its `j`-th row is the coordinate vector of
`s eⱼ s̄`. -/
def pinConjMatrix (s : pinGroup (euclideanQuadraticForm n)) : Fin n → Fin n → ℝ :=
  Classical.choose (exists_pinConjMatrix s)

theorem pinConjMatrix_spec (s : pinGroup (euclideanQuadraticForm n)) (j : Fin n) :
    (∑ i, pinConjMatrix s j i • ιₙ (standardBasisVector i)) =
      (s : EuclideanCliffordAlgebra n) * ιₙ (standardBasisVector j) *
        star (s : EuclideanCliffordAlgebra n) :=
  Classical.choose_spec (exists_pinConjMatrix s) j

/-- On `Spin(n)` the conjugation matrix is `spinMatrix`. -/
theorem pinConjMatrix_toPin (s : spinGroup (euclideanQuadraticForm n)) :
    pinConjMatrix ⟨(s : EuclideanCliffordAlgebra n), s.2.1⟩ = spinMatrix s := by
  funext j
  refine row_eq_of_sum_eq ?_
  rw [pinConjMatrix_spec, spinMatrix_spec]
  rfl

theorem pinConjMatrix_one :
    pinConjMatrix (1 : pinGroup (euclideanQuadraticForm n)) = idMatrix n := by
  classical
  funext j
  refine row_eq_of_sum_eq (B := idMatrix n) ?_
  rw [pinConjMatrix_spec]
  simp only [show ((1 : pinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) = 1
    from rfl, star_one, one_mul, mul_one]
  rw [Finset.sum_eq_single j]
  · simp [idMatrix]
  · intro k _ hkj
    simp [idMatrix, Ne.symm hkj]
  · simp

/-- The conjugation is an anti-homomorphism: `A_{st} = A_t A_s` in the row convention. -/
theorem pinConjMatrix_mul (s t : pinGroup (euclideanQuadraticForm n)) :
    pinConjMatrix (s * t) = matrixMul (pinConjMatrix t) (pinConjMatrix s) := by
  classical
  funext j
  refine row_eq_of_sum_eq (B := matrixMul (pinConjMatrix t) (pinConjMatrix s)) ?_
  rw [pinConjMatrix_spec]
  have hexpand : (∑ i, matrixMul (pinConjMatrix t) (pinConjMatrix s) j i •
        ιₙ (standardBasisVector i)) =
      ∑ k, pinConjMatrix t j k • ∑ i, pinConjMatrix s k i • ιₙ (standardBasisVector i) := by
    simp only [matrixMul, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [hexpand]
  simp only [pinConjMatrix_spec]
  rw [show (∑ k, pinConjMatrix t j k • ((s : EuclideanCliffordAlgebra n) *
        ιₙ (standardBasisVector k) * star (s : EuclideanCliffordAlgebra n))) =
      (s : EuclideanCliffordAlgebra n) * (∑ k, pinConjMatrix t j k • ιₙ (standardBasisVector k)) *
        star (s : EuclideanCliffordAlgebra n) from by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc]]
  rw [pinConjMatrix_spec,
    show ((s * t : pinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) =
      (s : EuclideanCliffordAlgebra n) * t from rfl, star_mul]
  noncomm_ring

/-- **The `Pin(n)` action** `L(s) f(x) = s f(s̄ x s)` on Clifford polynomials, as a real-linear
endomorphism: `L(s) f = s · (f ∘ A_s)`, `A_s` with rows `s eⱼ s̄`. -/
def pinActionLinear (s : pinGroup (euclideanQuadraticForm n)) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n where
  toFun f := (s : EuclideanCliffordAlgebra n) • cliffordLinearSubst (pinConjMatrix s) f
  map_add' f g := by rw [map_add (cliffordLinearSubst (pinConjMatrix s)), smul_add]
  map_smul' r f := by
    rw [RingHom.id_apply, LinearMap.map_smul_of_tower (cliffordLinearSubst (pinConjMatrix s)) r f,
      smul_comm]

theorem pinActionLinear_apply (s : pinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    pinActionLinear s f =
      (s : EuclideanCliffordAlgebra n) • cliffordLinearSubst (pinConjMatrix s) f :=
  rfl

/-- On `Spin(n) ⊆ Pin(n)` the action is `spinActionLinear`. -/
theorem pinActionLinear_toPin (s : spinGroup (euclideanQuadraticForm n)) :
    pinActionLinear ⟨(s : EuclideanCliffordAlgebra n), s.2.1⟩ = spinActionLinear s := by
  refine LinearMap.ext fun f => ?_
  rw [pinActionLinear_apply, spinActionLinear_apply, pinConjMatrix_toPin]

theorem pinActionLinear_one (f : CliffordPolynomial n) :
    pinActionLinear (1 : pinGroup (euclideanQuadraticForm n)) f = f := by
  rw [pinActionLinear_apply, pinConjMatrix_one, cliffordLinearSubst_idMatrix,
    show ((1 : pinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) = 1 from rfl,
    one_smul]

/-- **`L(s t) = L(s) L(t)`.** -/
theorem pinActionLinear_mul (s t : pinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    pinActionLinear (s * t) f = pinActionLinear s (pinActionLinear t f) := by
  rw [pinActionLinear_apply, pinActionLinear_apply, pinActionLinear_apply, pinConjMatrix_mul,
    ← cliffordLinearSubst_comp, LinearMap.map_smul_of_tower,
    show ((s * t : pinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) =
      (s : EuclideanCliffordAlgebra n) * t from rfl, mul_smul]

/-- `L(s⁻¹) L(s) = 1`. -/
theorem pinActionLinear_inv_apply (s : pinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    pinActionLinear s⁻¹ (pinActionLinear s f) = f := by
  rw [← pinActionLinear_mul, inv_mul_cancel, pinActionLinear_one]

/-- **`[∂, L(s)] = 0` for every `s ∈ Pin(n)`.** -/
theorem pinActionLinear_polynomialDirac (s : pinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    polynomialDirac (pinActionLinear s f) = pinActionLinear s (polynomialDirac f) :=
  polynomialDirac_spinSubst (pinGroup.star_mul_self_of_mem s.2) (pinConjMatrix_spec s) f

/-- **`[X, L(s)] = 0` for every `s ∈ Pin(n)`.** -/
theorem pinActionLinear_polynomialPosition (s : pinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    polynomialPosition (pinActionLinear s f) = pinActionLinear s (polynomialPosition f) :=
  polynomialPosition_spinSubst (pinGroup.star_mul_self_of_mem s.2)
    (pinGroup.mul_star_self_of_mem s.2) (pinConjMatrix_spec s) f

/-- `[X^j, L(s)] = 0`. -/
theorem pinActionLinear_polynomialPositionPowerLinearMap (s : pinGroup (euclideanQuadraticForm n))
    (j : ℕ) (f : CliffordPolynomial n) :
    polynomialPositionPowerLinearMap j (pinActionLinear s f) =
      pinActionLinear s (polynomialPositionPowerLinearMap j f) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    change polynomialPosition (polynomialPositionPowerLinearMap j (pinActionLinear s f)) =
      pinActionLinear s (polynomialPosition (polynomialPositionPowerLinearMap j f))
    rw [ih, pinActionLinear_polynomialPosition]

/-- `L(s)` commutes with right multiplication. -/
theorem pinActionLinear_polynomialRightMul (s : pinGroup (euclideanQuadraticForm n))
    (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    pinActionLinear s (polynomialRightMul a f) = polynomialRightMul a (pinActionLinear s f) := by
  rw [pinActionLinear_apply, pinActionLinear_apply, polynomialRightMul_smul]
  congr 1
  induction f using TensorProduct.inductionOn with
  | tmul b p => rfl
  | add f g hf hg => simp only [map_add, hf, hg]

/-- **The `Pin(n)` action keeps `M_k`.** -/
theorem pinActionLinear_mem_homogeneousMonogenicSubmodule (s : pinGroup (euclideanQuadraticForm n))
    {k : ℕ} {f : CliffordPolynomial n} (hf : f ∈ homogeneousMonogenicSubmodule n k) :
    pinActionLinear s f ∈ homogeneousMonogenicSubmodule n k := by
  rw [mem_homogeneousMonogenicSubmodule] at hf ⊢
  refine ⟨(homogeneousCliffordSubmodule n k).smul_mem _
    (CliffordAnalysis.cliffordLinearSubst_mem_homogeneous _ hf.1), ?_⟩
  unfold PolynomialMonogenic at hf ⊢
  rw [pinActionLinear_polynomialDirac, hf.2, map_zero]

/-- `L(s)(a f) = (s a s̄) L(s) f`. -/
theorem pinActionLinear_leftMul (s : pinGroup (euclideanQuadraticForm n))
    (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    pinActionLinear s (a • f) =
      ((s : EuclideanCliffordAlgebra n) * a * star (s : EuclideanCliffordAlgebra n)) •
        pinActionLinear s f := by
  rw [pinActionLinear_apply, pinActionLinear_apply, map_smul, ← mul_smul, ← mul_smul,
    mul_assoc _ (star _), pinGroup.star_mul_self_of_mem s.2, mul_one]

/-- The generator `e_i ∈ Pin(n)`. -/
def pinGen (i : Fin n) : pinGroup (euclideanQuadraticForm n) :=
  ⟨ιₙ (standardBasisVector i), gen_mem_pinGroup i⟩

/-- **For `n` even, `e_N` anticommutes with `L(e_i)`**: `L(eᵢ)(e_N f) = −e_N L(eᵢ) f`. -/
theorem pinActionLinear_gen_pseudoscalar_of_even (hn : Even n) (i : Fin n)
    (f : CliffordPolynomial n) :
    pinActionLinear (pinGen i) (euclideanPseudoscalar n • f) =
      -(euclideanPseudoscalar n • pinActionLinear (pinGen i) f) := by
  rw [pinActionLinear_leftMul]
  have hstar : star (ιₙ (standardBasisVector i)) = -ιₙ (standardBasisVector i) := by
    rw [CliffordAlgebra.star_def, CliffordAlgebra.involute_ι, map_neg, CliffordAlgebra.reverse_ι]
  have hsq := euclideanCliffordGenerator_sq (n := n) i
  unfold euclideanCliffordGenerator at hsq
  have h : ιₙ (standardBasisVector i) * euclideanPseudoscalar n *
      star (ιₙ (standardBasisVector i)) = -euclideanPseudoscalar n := by
    rw [hstar, ι_mul_euclideanPseudoscalar_of_even hn, mul_neg, neg_mul, neg_neg, mul_assoc, hsq,
      mul_neg, mul_one]
  rw [show ((pinGen i : pinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) =
    ιₙ (standardBasisVector i) from rfl, h]
  exact neg_smul (euclideanPseudoscalar n) (pinActionLinear (pinGen i) f)

/-! ### The complexified action -/

/-- `L(s)` commutes with right multiplication by `ℂ_n`. -/
theorem complexRightMul_pinActionLinear (s : pinGroup (euclideanQuadraticForm n))
    (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) (f : ComplexCliffordPolynomial n) :
    complexRightMul n c ((pinActionLinear s).baseChange ℂ f) =
      (pinActionLinear s).baseChange ℂ (complexRightMul n c f) :=
  complexRightMul_baseChange (fun a g => pinActionLinear_polynomialRightMul s a g) c f

/-- The complexified `L(s)` keeps `M_k(ℂ_n)`. -/
theorem pinActionLinear_baseChange_mem_complexMonogenicSubmodule
    (s : pinGroup (euclideanQuadraticForm n)) {k : ℕ} {f : ComplexCliffordPolynomial n}
    (hf : f ∈ complexMonogenicSubmodule n k) :
    (pinActionLinear s).baseChange ℂ f ∈ complexMonogenicSubmodule n k :=
  ⟨by rw [complexifyRe_baseChange]; exact pinActionLinear_mem_homogeneousMonogenicSubmodule s hf.1,
    by rw [complexifyIm_baseChange]; exact pinActionLinear_mem_homogeneousMonogenicSubmodule s hf.2⟩

/-- The complexified `L(s)` keeps spinor values. -/
theorem pinActionLinear_baseChange_mem_spinorPolynomialSubmodule
    (s : pinGroup (euclideanQuadraticForm n)) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    {f : ComplexCliffordPolynomial n} (hf : f ∈ spinorPolynomialSubmodule I) :
    (pinActionLinear s).baseChange ℂ f ∈ spinorPolynomialSubmodule I := by
  rw [mem_spinorPolynomialSubmodule] at hf ⊢
  rw [complexRightMul_pinActionLinear, hf]

/-- **The complexified `L(s)` keeps `M_k(S)`.** -/
theorem pinActionLinear_baseChange_mem_spinorMonogenicSubmodule
    (s : pinGroup (euclideanQuadraticForm n)) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} {k : ℕ}
    {f : ComplexCliffordPolynomial n} (hf : f ∈ spinorMonogenicSubmodule I k) :
    (pinActionLinear s).baseChange ℂ f ∈ spinorMonogenicSubmodule I k :=
  ⟨pinActionLinear_baseChange_mem_complexMonogenicSubmodule s hf.1,
    pinActionLinear_baseChange_mem_spinorPolynomialSubmodule s hf.2⟩

/-- The complexified `L(s⁻¹) L(s)` is the identity. -/
theorem pinActionLinear_baseChange_inv_apply (s : pinGroup (euclideanQuadraticForm n))
    (f : ComplexCliffordPolynomial n) :
    (pinActionLinear s⁻¹).baseChange ℂ ((pinActionLinear s).baseChange ℂ f) = f := by
  refine complexify_ext ?_ ?_ <;>
    simp only [complexifyRe_baseChange, complexifyIm_baseChange, pinActionLinear_inv_apply]

/-- The complexified `L(s)` commutes with `X^j`. -/
theorem pinActionLinear_baseChange_complexPolynomialPositionPower
    (s : pinGroup (euclideanQuadraticForm n)) (j : ℕ) (f : ComplexCliffordPolynomial n) :
    complexPolynomialPositionPower n j ((pinActionLinear s).baseChange ℂ f) =
      (pinActionLinear s).baseChange ℂ (complexPolynomialPositionPower n j f) := by
  refine complexify_ext ?_ ?_ <;>
    simp only [complexPolynomialPositionPower, complexifyRe_baseChange, complexifyIm_baseChange,
      pinActionLinear_polynomialPositionPowerLinearMap]

/-! ### The source's form `L(s) P(X) = s P(ŝ⁻¹ X s)` -/

open Classical in
/-- The parity `±1` of `s ∈ Pin(n)`: `ŝ = ±s`. -/
def pinParity (s : pinGroup (euclideanQuadraticForm n)) : ℝ :=
  if involute (s : EuclideanCliffordAlgebra n) = s then 1 else -1

/-- `ŝ = ±s`, the sign `pinParity s`. -/
theorem involute_eq_pinParity_smul (s : pinGroup (euclideanQuadraticForm n)) :
    involute (s : EuclideanCliffordAlgebra n) = pinParity s • (s : EuclideanCliffordAlgebra n) := by
  unfold pinParity
  split_ifs with h
  · rw [h, one_smul]
  · rcases involute_eq_or_eq_neg_of_mem_pinGroup s.2 with h' | h'
    · exact absurd h' h
    · rw [h', neg_one_smul]

theorem pinParity_mul_self (s : pinGroup (euclideanQuadraticForm n)) :
    pinParity s * pinParity s = 1 := by
  unfold pinParity; split_ifs <;> norm_num

/-- `s̃ = ±s̄`, the sign `pinParity s`. -/
theorem reverse_eq_pinParity_smul_star (s : pinGroup (euclideanQuadraticForm n)) :
    reverse (s : EuclideanCliffordAlgebra n) = pinParity s • star (s : EuclideanCliffordAlgebra n) := by
  rw [star_def, involute_eq_pinParity_smul, map_smul, smul_smul, pinParity_mul_self, one_smul]

/-- **`ŝ⁻¹ = s̃`**: the reversion of `s ∈ Pin(n)` inverts its main involution. -/
theorem involute_mul_reverse (s : pinGroup (euclideanQuadraticForm n)) :
    involute (s : EuclideanCliffordAlgebra n) * reverse (s : EuclideanCliffordAlgebra n) = 1 := by
  rw [reverse_eq_pinParity_smul_star, involute_eq_pinParity_smul, smul_mul_smul_comm, pinParity_mul_self, one_smul,
    pinGroup.mul_star_self_of_mem s.2]

/-- **`ŝ⁻¹ X s = ±s̄ X s`**: the source's `ŝ⁻¹ X s` is the library's `s̄ X s` up to `pinParity s`. -/
theorem reverse_mul_ι_mul (s : pinGroup (euclideanQuadraticForm n)) (x : Fin n → ℝ) :
    reverse (s : EuclideanCliffordAlgebra n) * ιₙ x * s =
      pinParity s • (star (s : EuclideanCliffordAlgebra n) * ιₙ x * s) := by
  rw [reverse_eq_pinParity_smul_star, smul_mul_assoc, smul_mul_assoc]

/-- The substitution `x ↦ c x` acts on a homogeneous Clifford polynomial of degree `d` by `cᵈ`. -/
theorem cliffordLinearSubst_smul_idMatrix (c : ℝ) {d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    cliffordLinearSubst (fun j i => c * idMatrix n j i) f = c ^ d • f := by
  obtain ⟨x, rfl⟩ := hf
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul a q =>
    rw [homogeneousCliffordInclusion_tmul, cliffordLinearSubst_tmul]
    have hq : scalarLinearSubst (fun j i => c * idMatrix n j i) (q : MvPolynomial (Fin n) ℝ) =
        c ^ d • (q : MvPolynomial (Fin n) ℝ) := MvPolynomial.funext fun y => by
      have hy : linearSubstMap (fun j i => c * idMatrix n j i) y = c • y := by
        ext a
        simp [linearSubstMap_apply, idMatrix]
      rw [eval_scalarLinearSubst, hy, mvPolynomial_eval_smul_of_isHomogeneous
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp q.2), MvPolynomial.smul_eval]
    rw [hq]
    exact TensorProduct.tmul_smul _ _ _

/-- **The source's `L`-action** [BDS10, §4] `L(s) P(X) = s P(ŝ⁻¹ X s)`, `s ∈ Pin(n)`: by
`reverse_mul_ι_mul`, `L(s)` composed with `x ↦ ±x`, the sign `pinParity s`. -/
def pinHatActionLinear (s : pinGroup (euclideanQuadraticForm n)) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  pinActionLinear s ∘ₗ cliffordLinearSubst (fun j i => pinParity s * idMatrix n j i)

/-- On homogeneous polynomials of degree `d` the source's `L(s)` is `(±1)^d` times the library's. -/
theorem pinHatActionLinear_of_mem_homogeneous (s : pinGroup (euclideanQuadraticForm n)) {d : ℕ}
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousCliffordSubmodule n d) :
    pinHatActionLinear s f = pinParity s ^ d • pinActionLinear s f := by
  simp only [pinHatActionLinear, LinearMap.comp_apply, LinearMap.coe_restrictScalars]
  rw [cliffordLinearSubst_smul_idMatrix _ hf, LinearMap.map_smul_of_tower]

/-- The complexified source's `L(s)` on `ℂ_n`-valued homogeneous polynomials of degree `d`. -/
theorem pinHatActionLinear_baseChange_of_mem (s : pinGroup (euclideanQuadraticForm n)) {d : ℕ}
    {f : ComplexCliffordPolynomial n} (hf : f ∈ complexHomogeneousSubmodule n d) :
    (pinHatActionLinear s).baseChange ℂ f = pinParity s ^ d • (pinActionLinear s).baseChange ℂ f := by
  refine complexify_ext ?_ ?_
  · rw [complexifyRe_baseChange, LinearMap.map_smul_of_tower, complexifyRe_baseChange]
    exact pinHatActionLinear_of_mem_homogeneous s hf.1
  · rw [complexifyIm_baseChange, LinearMap.map_smul_of_tower, complexifyIm_baseChange]
    exact pinHatActionLinear_of_mem_homogeneous s hf.2

/-- On `Spin(n)` the source's `L(s)` is the library's. -/
theorem pinHatActionLinear_toPin (s : spinGroup (euclideanQuadraticForm n)) :
    pinHatActionLinear ⟨(s : EuclideanCliffordAlgebra n), s.2.1⟩ = spinActionLinear s := by
  have hp : pinParity ⟨(s : EuclideanCliffordAlgebra n), s.2.1⟩ = 1 := by
    unfold pinParity
    simp [involute_eq_of_mem_even (spinGroup.mem_even s.2)]
  rw [← pinActionLinear_toPin]
  refine LinearMap.ext fun f => ?_
  simp only [pinHatActionLinear, LinearMap.comp_apply, LinearMap.coe_restrictScalars, hp, one_mul]
  rw [show (fun j i => idMatrix n j i) = idMatrix n from rfl, cliffordLinearSubst_idMatrix]

end CliffordAnalysis
