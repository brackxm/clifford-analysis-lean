/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.PinMonogenicAction
public import ClassicalAnalysis.Algebra.MatrixSkolemNoether

/-!
# The spinor-valued spherical monogenics in dimensions one and two

[Bra10, p. 2] calls each term `X^p M_k(ℝ^m; S)` of the Fischer decomposition (2) an irreducible
`Pin(m)`-module for every `m`.  The commutant argument of
`Spherical/SpinorMonogenicIrreducibility.lean` needs `n ≥ 3`; here are the cases `n = 1, 2`, where
a spherical monogenic is determined by its value at `e₀`:

* `eq_zero_of_cliffordPolynomialEval_eq_zero` — **for `n ≤ 2`, `f ∈ M_k` with `f(e_{i₀}) = 0` is
  zero**: `∂_{i₀} f ∈ M_{k−1}` vanishes at `e_{i₀}` by Euler's identity, so `∂_{i₀} f = 0` by
  induction; the Dirac equation `∑ eᵢ ∂ᵢ f = 0` then kills the one remaining partial derivative, and
  Euler's identity kills `f`.
* `homogeneousMonogenicSubmodule_one_eq_bot`, `spinorMonogenicSubmodule_one_eq_bot` — **for
  `n = 1`, `M_k = 0` and `M_k(S) = 0` when `k ≥ 1`**: `e₁ ∂₁ f = 0` forces `f` constant.  The
  terms `X^p M_k(ℝ¹; S)`, `k ≥ 1`, of (2) are zero, and irreducible only in the trivial sense.
* `cliffordPolynomialEval_pinActionLinear_pinGen` — at `e_{i₀}` the reflection `L(e_m)` acts as
  `f(e_{i₀}) ↦ ±e_m f(e_{i₀})` on `P_k` (`pinConjMatrix_pinGen`: `e_m eⱼ ē_m = ±eⱼ`).
* `exists_mul_mul_ne_zero_of_mul_eq` — for `t I = t ≠ 0` in `ℂ_n` some `I c t` is nonzero
  (through `ℂ_{2m} ≅ ℂ(2^m)`, `ℂ_{2m+1} ≅ ℂ(2^m) × ℂ(2^m)`), so for a primitive `I` a nonzero
  left `ℂ_n`-submodule of `S = ℂ_n I` contains `I`.
* `spinorMonogenic_eq_bot_or_eq_of_pin_invariant_of_le_two` — **`M_k(S)` is an irreducible
  `Pin(n)`-module for `n = 1, 2`**: the values at `e₀` of a `Pin(n)`-invariant subspace `V` form a
  left `ℂ_n`-submodule of `S`, generated as it is by the `e_m`; it is `0` or contains `I`, and
  evaluation at `e₀` is injective on `M_k(ℂ_n)`.
* `spinorMonogenicSubmodule_zero_ne_bot` — `M_0(S) ≠ 0` for `I ≠ 0`, in every dimension;
  `spinorMonogenicSubmodule_ne_bot_iff`, `spinorMonogenicPositionPower_ne_bot_iff` —
  **`M_k(S) ≠ 0`, equivalently `X^p M_k(S) ≠ 0`, iff `n ≥ 2` or `k = 0`**, `0 < n`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TensorProduct ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ### Evaluation of Clifford polynomials -/

/-- `(f ∘ A)(v) = f(A v)` for Clifford polynomials. -/
theorem cliffordPolynomialEval_cliffordLinearSubst (v : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (f : CliffordPolynomial n) :
    cliffordPolynomialEval v (cliffordLinearSubst A f) =
      cliffordPolynomialEval (linearSubstMap A v) f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
    rw [show cliffordLinearSubst A (a ⊗ₜ[ℝ] p) = a ⊗ₜ[ℝ] scalarLinearSubst A p from rfl,
      cliffordPolynomialEval_tmul, cliffordPolynomialEval_tmul, eval_scalarLinearSubst]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]

/-! ### Spherical monogenics in dimensions one and two -/

/-- For a monogenic `f` whose partial derivatives other than `∂ᵢ f` vanish, `∂ᵢ f` vanishes:
`∂ f = eᵢ ∂ᵢ f` and `eᵢ` is invertible. -/
theorem polynomialPartialDerivative_eq_zero_of_monogenic {f : CliffordPolynomial n}
    (hf : PolynomialMonogenic f) (i : Fin n)
    (h : ∀ j, j ≠ i → polynomialPartialDerivative j f = 0) :
    polynomialPartialDerivative i f = 0 := by
  have h0 : ιₙ (standardBasisVector i) • polynomialPartialDerivative i f = 0 := by
    have hD : polynomialDirac f = 0 := hf
    rw [← hD, polynomialDirac_eq_sum,
      Finset.sum_eq_single i (fun j _ hj => by rw [h j hj, smul_zero])
        (fun h => absurd (Finset.mem_univ i) h)]
  have := congrArg (ιₙ (standardBasisVector i) • ·) h0
  simp only [smul_smul, smul_zero] at this
  rwa [show ιₙ (standardBasisVector i) * ιₙ (standardBasisVector i) = -1 from
    euclideanCliffordGenerator_sq i, neg_smul, one_smul, neg_eq_zero] at this

/-- **For `n ≤ 2` a spherical monogenic is determined by its value at `e_{i₀}`**: `f ∈ M_k` with
`f(e_{i₀}) = 0` is zero. -/
theorem eq_zero_of_cliffordPolynomialEval_eq_zero (hn : n ≤ 2) (i₀ : Fin n) {k : ℕ}
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousMonogenicSubmodule n k)
    (h : cliffordPolynomialEval (Pi.single i₀ 1) f = 0) : f = 0 := by
  induction k generalizing f with
  | zero =>
    rw [eq_tmul_one_of_mem_homogeneous_zero ((mem_homogeneousMonogenicSubmodule f).1 hf).1
      (Pi.single i₀ 1), h, CliffordPolynomial.tmul, TensorProduct.zero_tmul]
  | succ k ih =>
    obtain ⟨hP, hD⟩ := (mem_homogeneousMonogenicSubmodule f).1 hf
    have hg : polynomialPartialDerivative i₀ f ∈ homogeneousMonogenicSubmodule n k := by
      have hP' := polynomialPartialDerivative_mem_homogeneous i₀ hP
      rw [Nat.add_sub_cancel] at hP'
      rw [mem_homogeneousMonogenicSubmodule]
      refine ⟨hP', ?_⟩
      unfold PolynomialMonogenic at hD ⊢
      rw [polynomialDirac_polynomialPartialDerivative, hD, map_zero]
    have hg0 : polynomialPartialDerivative i₀ f = 0 := by
      refine ih hg ?_
      rw [← cliffordPolynomialEval_single_polynomialEuler,
        polynomialEuler_eq_nsmul_of_mem_homogeneous hP, map_nsmul, h, smul_zero]
    refine eq_zero_of_polynomialPartialDerivative_eq_zero (k := k + 1) (Nat.succ_ne_zero k) hP
      fun i => ?_
    by_cases hi : i = i₀
    · rw [hi, hg0]
    · refine polynomialPartialDerivative_eq_zero_of_monogenic hD i fun j hj => ?_
      have hj₀ : j = i₀ := by
        have h1 := Fin.val_ne_of_ne hi
        have h2 := Fin.val_ne_of_ne hj
        have := i.2
        have := j.2
        have := i₀.2
        exact Fin.ext (by omega)
      rw [hj₀, hg0]

/-- **For `n = 1`, `M_k = 0` when `k ≥ 1`**: `e₁ ∂₁ f = 0` forces `∂₁ f = 0`. -/
theorem homogeneousMonogenicSubmodule_one_eq_bot {k : ℕ} (hk : k ≠ 0) :
    homogeneousMonogenicSubmodule 1 k = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  obtain ⟨hP, hD⟩ := (mem_homogeneousMonogenicSubmodule f).1 hf
  exact eq_zero_of_polynomialPartialDerivative_eq_zero hk hP fun i =>
    polynomialPartialDerivative_eq_zero_of_monogenic hD i fun j hj =>
      absurd (Subsingleton.elim j i) hj

/-- **For `n = 1`, `M_k(S) = 0` when `k ≥ 1`.** -/
theorem spinorMonogenicSubmodule_one_eq_bot (I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 1) {k : ℕ}
    (hk : k ≠ 0) : spinorMonogenicSubmodule I k = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  have hre := hf.1.1
  have him := hf.1.2
  rw [homogeneousMonogenicSubmodule_one_eq_bot hk] at hre him
  exact eq_zero_of_complexifyRe_of_complexifyIm hre him

/-! ### The reflections at `e_{i₀}` -/

/-- The reflection `e_m` conjugates `eⱼ` to `eₘ eⱼ ēₘ = eₘ` for `j = m` and `−eⱼ` otherwise. -/
theorem pinConjMatrix_pinGen (m : Fin n) :
    pinConjMatrix (pinGen m) = fun j i => if j = i then (if j = m then 1 else -1) else 0 := by
  classical
  funext j
  refine row_eq_of_sum_eq (B := fun j i => if j = i then (if j = m then 1 else -1) else 0) ?_
  beta_reduce
  rw [pinConjMatrix_spec, Finset.sum_eq_single j
    (fun i _ hij => by simp [Ne.symm hij])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp only [↓reduceIte]
  have hstar : star (ιₙ (standardBasisVector m)) = -ιₙ (standardBasisVector m) := by
    rw [CliffordAlgebra.star_def, CliffordAlgebra.involute_ι, map_neg, CliffordAlgebra.reverse_ι]
  have hsq : ιₙ (standardBasisVector m) * ιₙ (standardBasisVector m) = -1 :=
    euclideanCliffordGenerator_sq m
  rw [show ((pinGen m : pinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) =
    ιₙ (standardBasisVector m) from rfl, hstar]
  split_ifs with hjm
  · subst hjm
    rw [mul_neg, hsq, neg_one_mul, neg_neg, one_smul]
  · rw [mul_neg, ι_standardBasisVector_mul_comm (Ne.symm hjm), neg_mul, mul_assoc, hsq,
      mul_neg_one, neg_neg, neg_one_smul]

/-- **The reflection `L(e_m)` at `e_{i₀}`**: `(L(e_m) f)(e_{i₀}) = (±1)^k e_m f(e_{i₀})` for
`f ∈ P_k`, the sign `+` for `m = i₀`, since `ē_m e_{i₀} e_m = ±e_{i₀}`. -/
theorem cliffordPolynomialEval_pinActionLinear_pinGen (m i₀ : Fin n) {k : ℕ}
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousCliffordSubmodule n k) :
    cliffordPolynomialEval (Pi.single i₀ 1) (pinActionLinear (pinGen m) f) =
      (if m = i₀ then (1 : ℝ) else -1) ^ k •
        (ιₙ (standardBasisVector m) * cliffordPolynomialEval (Pi.single i₀ 1) f) := by
  classical
  have hw : linearSubstMap (pinConjMatrix (pinGen m)) (Pi.single i₀ 1) =
      (if m = i₀ then (1 : ℝ) else -1) • (Pi.single i₀ 1 : Fin n → ℝ) := by
    funext j
    rw [linearSubstMap_apply, pinConjMatrix_pinGen, Finset.sum_eq_single j (fun i _ hij => by
      simp [Ne.symm hij]) (fun h => absurd (Finset.mem_univ j) h)]
    simp only [↓reduceIte]
    by_cases hj : j = i₀
    · subst hj
      by_cases hm : m = j
      · simp [hm]
      · simp [hm, Ne.symm hm]
    · simp [Pi.single_eq_of_ne hj]
  rw [pinActionLinear_apply, cliffordPolynomialEval_smul, cliffordPolynomialEval_cliffordLinearSubst,
    hw, cliffordPolynomialEval_smul_point hf]
  exact mul_smul_comm _ _ _

/-! ### The complexified evaluation -/

/-- The complexified reflection at `e_{i₀}`: `e_m f(e_{i₀}) = (±1)^k (L(e_m) f)(e_{i₀})` for
`f ∈ P_k(ℂ_n)`. -/
theorem one_tmul_mul_baseChange_cliffordPolynomialEval (m i₀ : Fin n) {k : ℕ}
    {f : ComplexCliffordPolynomial n} (hf : f ∈ complexHomogeneousSubmodule n k) :
    (1 : ℂ) ⊗ₜ[ℝ] ιₙ (standardBasisVector m) *
        (cliffordPolynomialEval (Pi.single i₀ 1)).baseChange ℂ f =
      (cliffordPolynomialEval (Pi.single i₀ 1)).baseChange ℂ
        ((if m = i₀ then (1 : ℝ) else -1) ^ k • (pinActionLinear (pinGen m)).baseChange ℂ f) := by
  have key : ∀ g ∈ homogeneousCliffordSubmodule n k,
      ιₙ (standardBasisVector m) * cliffordPolynomialEval (Pi.single i₀ 1) g =
        (if m = i₀ then (1 : ℝ) else -1) ^ k •
          cliffordPolynomialEval (Pi.single i₀ 1) (pinActionLinear (pinGen m) g) := by
    intro g hg
    rw [cliffordPolynomialEval_pinActionLinear_pinGen m i₀ hg, smul_smul, ← mul_pow,
      show (if m = i₀ then (1 : ℝ) else -1) * (if m = i₀ then (1 : ℝ) else -1) = 1 by
        split_ifs <;> norm_num, one_pow, one_smul]
  refine complexify_ext ?_ ?_
  · rw [complexifyRe_one_tmul_mul, complexifyRe_baseChange, LinearMap.map_smul_of_tower,
      map_smul, complexifyRe_baseChange, key _ hf.1, complexifyRe_baseChange]
  · rw [complexifyIm_one_tmul_mul, complexifyIm_baseChange, LinearMap.map_smul_of_tower,
      map_smul, complexifyIm_baseChange, key _ hf.2, complexifyIm_baseChange]

/-- **For `n ≤ 2` evaluation at `e_{i₀}` is injective on `M_k(ℂ_n)`.** -/
theorem eq_zero_of_baseChange_cliffordPolynomialEval_eq_zero (hn : n ≤ 2) (i₀ : Fin n) {k : ℕ}
    {f : ComplexCliffordPolynomial n} (hf : f ∈ complexMonogenicSubmodule n k)
    (h : (cliffordPolynomialEval (Pi.single i₀ 1)).baseChange ℂ f = 0) : f = 0 :=
  eq_zero_of_complexifyRe_of_complexifyIm
    (eq_zero_of_cliffordPolynomialEval_eq_zero hn i₀ hf.1
      (by rw [← complexifyRe_baseChange, h, map_zero]))
    (eq_zero_of_cliffordPolynomialEval_eq_zero hn i₀ hf.2
      (by rw [← complexifyIm_baseChange, h, map_zero]))

/-! ### Minimal left ideals -/

/-- **For `t I = t ≠ 0` in `ℂ_n`, some `I c t` is nonzero**, through `ℂ_{2m} ≅ ℂ(2^m)` and
`ℂ_{2m+1} ≅ ℂ(2^m) × ℂ(2^m)`. -/
theorem exists_mul_mul_ne_zero_of_mul_eq {I t : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (ht : t * I = t) (ht0 : t ≠ 0) : ∃ c, I * c * t ≠ 0 := by
  have hI0 : I ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ht
    exact ht0 ht.symm
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · set e := complexCliffordEquiv m
    obtain ⟨E, hE⟩ := exists_matrix_mul_mul_ne_zero ((map_ne_zero_iff e e.injective).2 hI0)
      ((map_ne_zero_iff e e.injective).2 ht0)
    refine ⟨e.symm E, fun h => hE ?_⟩
    have := congrArg e h
    rwa [map_mul, map_mul, e.apply_symm_apply, map_zero] at this
  · set e := complexCliffordOddEquiv m
    have ht' := congrArg e ht
    rw [map_mul] at ht'
    have ht1 : (e t).1 * (e I).1 = (e t).1 := congrArg Prod.fst ht'
    have ht2 : (e t).2 * (e I).2 = (e t).2 := congrArg Prod.snd ht'
    by_cases h1 : (e t).1 = 0
    · have h2 : (e t).2 ≠ 0 := fun h2 => ht0 (e.injective (by rw [map_zero]; exact Prod.ext h1 h2))
      have hI2 : (e I).2 ≠ 0 := fun h => h2 (by rw [← ht2, h, mul_zero])
      obtain ⟨E, hE⟩ := exists_matrix_mul_mul_ne_zero hI2 h2
      refine ⟨e.symm (E, E), fun h => hE ?_⟩
      have := congrArg (fun x => (e x).2) h
      simpa only [map_mul, e.apply_symm_apply, map_zero, Prod.snd_mul, Prod.snd_zero] using this
    · have hI1 : (e I).1 ≠ 0 := fun h => h1 (by rw [← ht1, h, mul_zero])
      obtain ⟨E, hE⟩ := exists_matrix_mul_mul_ne_zero hI1 h1
      refine ⟨e.symm (E, E), fun h => hE ?_⟩
      have := congrArg (fun x => (e x).1) h
      simpa only [map_mul, e.apply_symm_apply, map_zero, Prod.fst_mul, Prod.fst_zero] using this

/-! ### Irreducibility for `n = 1, 2` -/

/-- **[Bra10, p. 2]: `M_k(S)` is an irreducible `Pin(n)`-module for `n = 1, 2`**: for an
idempotent `I` with `I ℂ_n I = ℂ I`, a complex subspace of `M_k(S)` invariant under every
`L(s)`, `s ∈ Pin(n)`, is `0` or `M_k(S)`. -/
theorem spinorMonogenic_eq_bot_or_eq_of_pin_invariant_of_le_two (hn0 : 0 < n) (hn : n ≤ 2)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n, ∃ z : ℂ, I * c * I = z • I) {k : ℕ}
    {V : Submodule ℂ (ComplexCliffordPolynomial n)} (hV : V ≤ spinorMonogenicSubmodule I k)
    (hL : ∀ s : pinGroup (euclideanQuadraticForm n), ∀ f ∈ V,
      (pinActionLinear s).baseChange ℂ f ∈ V) :
    V = ⊥ ∨ V = spinorMonogenicSubmodule I k := by
  classical
  set i₀ : Fin n := ⟨0, hn0⟩
  set ev := (cliffordPolynomialEval (n := n) (Pi.single i₀ 1)).baseChange ℂ with hev
  set T := V.map ev with hT
  have hinj : ∀ f ∈ complexMonogenicSubmodule n k, ev f = 0 → f = 0 := fun f hf h =>
    eq_zero_of_baseChange_cliffordPolynomialEval_eq_zero hn i₀ hf h
  -- the values at `e₀` are a left `ℂ_n`-submodule
  have hgen : ∀ m : Fin n, ∀ t ∈ T, (1 : ℂ) ⊗ₜ[ℝ] ιₙ (standardBasisVector m) * t ∈ T := by
    rintro m _ ⟨f, hf, rfl⟩
    rw [one_tmul_mul_baseChange_cliffordPolynomialEval m i₀
      (mem_complexMonogenicSubmodule.1 (hV hf).1).1]
    exact Submodule.mem_map_of_mem (V.smul_of_tower_mem _ (hL _ f hf))
  have hreal : ∀ a : EuclideanCliffordAlgebra n, ∀ t ∈ T, (1 : ℂ) ⊗ₜ[ℝ] a * t ∈ T := by
    intro a
    induction a using CliffordAlgebra.induction with
    | algebraMap r =>
      intro t ht
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
        ← Algebra.TensorProduct.one_def, smul_mul_assoc, one_mul]
      exact T.smul_of_tower_mem r ht
    | ι v =>
      intro t ht
      rw [ι_eq_sum_smul_generator, TensorProduct.tmul_sum, Finset.sum_mul]
      refine sum_mem fun i _ => ?_
      rw [TensorProduct.tmul_smul, smul_mul_assoc]
      exact T.smul_of_tower_mem _ (hgen i t ht)
    | mul a b ha hb =>
      intro t ht
      rw [← one_mul (1 : ℂ), ← Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
      exact ha _ (hb t ht)
    | add a b ha hb =>
      intro t ht
      rw [TensorProduct.tmul_add, add_mul]
      exact add_mem (ha t ht) (hb t ht)
  have hall : ∀ c t, t ∈ T → c * t ∈ T := by
    intro c t ht
    induction c using TensorProduct.inductionOn with
    | tmul z a =>
      rw [show z ⊗ₜ[ℝ] a = z • ((1 : ℂ) ⊗ₜ[ℝ] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], smul_mul_assoc]
      exact T.smul_mem z (hreal a t ht)
    | add c d hc hd => rw [add_mul]; exact add_mem hc hd
  -- spinor values evaluate into `S`
  have hevI : ∀ f ∈ spinorMonogenicSubmodule I k, ev f * I = ev f := fun f hf => by
    rw [hev, ← baseChange_cliffordPolynomialEval_complexRightMul,
      mem_spinorPolynomialSubmodule.1 hf.2]
  by_cases hT0 : ∀ t ∈ T, t = 0
  · exact Or.inl ((Submodule.eq_bot_iff V).2 fun f hf =>
      hinj f (hV hf).1 (hT0 _ (Submodule.mem_map_of_mem hf)))
  · right
    push Not at hT0
    obtain ⟨t, ht, ht0⟩ := hT0
    obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 ht
    obtain ⟨c, hc⟩ := exists_mul_mul_ne_zero_of_mul_eq (hevI f₀ (hV hf₀)) ht0
    obtain ⟨z, hz⟩ := hprim (c * ev f₀)
    have hcz : I * c * ev f₀ = z • I := by
      conv_lhs => rw [← hevI f₀ (hV hf₀)]
      rw [← hz]
      simp only [mul_assoc]
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hcz
      exact hc hcz
    have hIT : I ∈ T := by
      have h1 : z • I ∈ T := hcz ▸ hall (I * c) _ ht
      have h2 := T.smul_mem z⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hz0, one_smul] at h2
    refine le_antisymm hV fun f hf => ?_
    have hfT : ev f ∈ T := by
      have := hall (ev f) I hIT
      rwa [hevI f hf] at this
    obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.1 hfT
    have hgf' : g - f = 0 := hinj _ (sub_mem (hV hg).1 hf.1) (by rw [map_sub, hgf, sub_self])
    rwa [sub_eq_zero.1 hgf'] at hg

/-! ### Nonvanishing -/

/-- **`M_0(S) ≠ 0`** for a nonzero idempotent `I`, in every dimension: the constant `I`. -/
theorem spinorMonogenicSubmodule_zero_ne_bot {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (hI0 : I ≠ 0) : spinorMonogenicSubmodule I 0 ≠ ⊥ := by
  have h1 : CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 1 ∈
      homogeneousMonogenicSubmodule n 0 := by
    rw [mem_homogeneousMonogenicSubmodule]
    refine ⟨CliffordPolynomial.tmul_mem_homogeneous 1 (MvPolynomial.isHomogeneous_one _ _), ?_⟩
    unfold PolynomialMonogenic
    rw [polynomialDirac_eq_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [polynomialPartialDerivative_tmul, Derivation.map_one_eq_zero, CliffordPolynomial.tmul, TensorProduct.tmul_zero,
      smul_zero]
  set x := complexRightMul n I ((1 : ℂ) ⊗ₜ[ℝ] CliffordPolynomial.tmul 1 1)
  have hx : x ∈ spinorMonogenicSubmodule I 0 :=
    ⟨complexRightMul_mem_complexMonogenicSubmodule I (tmul_mem_complexifySubmodule 1 h1),
      complexRightMul_mem_spinorPolynomialSubmodule hI _⟩
  have hval : (cliffordPolynomialEval (0 : Fin n → ℝ)).baseChange ℂ x = I := by
    rw [baseChange_cliffordPolynomialEval_complexRightMul, LinearMap.baseChange_tmul,
      CliffordPolynomial.tmul, cliffordPolynomialEval_tmul, map_one, one_smul,
      ← Algebra.TensorProduct.one_def, one_mul]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hx
  rw [hx, map_zero] at hval
  exact hI0 hval.symm

/-- **`M_k(S) ≠ 0` iff `n ≥ 2` or `k = 0`**, `0 < n`, `I` a nonzero idempotent. -/
theorem spinorMonogenicSubmodule_ne_bot_iff (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (hI0 : I ≠ 0) (k : ℕ) :
    spinorMonogenicSubmodule I k ≠ ⊥ ↔ 2 ≤ n ∨ k = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    push Not at hc
    obtain rfl : n = 1 := by omega
    exact h (spinorMonogenicSubmodule_one_eq_bot I hc.2)
  · rcases h with h | rfl
    · exact spinorMonogenicSubmodule_ne_bot h hI hI0 k
    · exact spinorMonogenicSubmodule_zero_ne_bot hI hI0

/-- **`X^p M_k(S) ≠ 0` iff `n ≥ 2` or `k = 0`**, `0 < n`, `I` a nonzero idempotent. -/
theorem spinorMonogenicPositionPower_ne_bot_iff (hn : 0 < n)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} (hI : I * I = I) (hI0 : I ≠ 0) (k p : ℕ) :
    (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower n p) ≠ ⊥ ↔
      2 ≤ n ∨ k = 0 := by
  rw [← spinorMonogenicSubmodule_ne_bot_iff hn hI hI0 k]
  refine ⟨fun h hbot => h (by rw [hbot, Submodule.map_bot]), fun h hbot => h ?_⟩
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hmem := Submodule.mem_map_of_mem (f := complexPolynomialPositionPower n p) hx
  rw [hbot, Submodule.mem_bot] at hmem
  exact eq_zero_of_complexPolynomialPositionPower_eq_zero hn hmem

end CliffordAnalysis
