/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Scalar.FischerTheorem
import Mathlib.Data.Finsupp.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Fischer's theorem for isobaric polynomials

[Fis18, §§5–6]: give the variables positive real weights `h₁, …, hₙ > 0` (Fischer's (43)), so that
`x^α` has weight `∑ hᵢ αᵢ`; a polynomial is *isobaric* of weight `s` when all its monomials have
weight `s` (mathlib's `IsWeightedHomogeneous`). Equal weights give the homogeneous case of
`Scalar/FischerTheorem.lean`.

* §5 II, p. 34: each isobaric piece is finite-dimensional
  (`finiteDimensional_weightedHomogeneousSubmodule`); a nonzero isobaric polynomial has weight
  `≥ 0`, the weight-`0` ones are the constants; `f(∂)` lowers the weight by that of `f`, so kills
  smaller weights and sends equal weights to constants
  (`MvPolynomial.IsWeightedHomogeneous.fischerOperator`, `fischerOperator_eq_zero_of_weight_lt`,
  `fischerOperator_eq_C_of_weight_eq`).
* §6 I, (44)–(45), p. 37: for `f ≠ 0` isobaric of weight `l`, `G ↦ f(∂)(f G)` is a bijection of
  each isobaric piece (`isobaricFischerGram_bijective`), so every `F` of weight `s` is `f q + Φ`,
  `q` of weight `s − l`, `f(∂) Φ = 0` (`exists_isobaric_fischer_decomposition`), and `f(∂)` is onto
  each piece (`exists_fischerOperator_eq_of_isWeightedHomogeneous`). Summing over the weights,
  `ℝ[x] = f · ℝ[x] ⊕ ker f(∂)` (`isCompl_range_mulLeft_ker_fischerOperator_of_isWeightedHomogeneous`);
  uniqueness is `fischer_decomposition_unique`, which needs no grading.

The argument is that of the homogeneous case: multiplication by `f` is adjoint to `f(∂)` for the
Fischer inner product, so `q ↦ f(∂)(f q)` is injective, hence onto the finite-dimensional piece.
Fischer reaches (44) through his theory of reciprocal pairs (Satz 19, Satz 15); the source's
complex coefficients and `f̄(∂)` lie outside the library's real coefficient model.

See the reference key in `references.md`.
-/

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ} {w : Fin n → ℝ}

/-- For positive weights only finitely many monomials have weight at most `B`. -/
theorem finite_setOf_weight_le (hw : ∀ i, 0 < w i) (B : ℝ) :
    {d : Fin n →₀ ℕ | Finsupp.weight w d ≤ B}.Finite := by
  choose b hb using fun i => exists_nat_ge (B / w i)
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm b)).subset ?_
  intro d hd
  rw [Set.mem_ofPred_eq] at hd
  rw [Set.mem_Iic]
  intro i
  show d i ≤ b i
  have hle : (d i : ℝ) * w i ≤ B := by
    refine le_trans ?_ hd
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    calc (d i : ℝ) * w i = d i • w i := by rw [nsmul_eq_mul]
      _ ≤ ∑ j, d j • w j := Finset.single_le_sum (f := fun j => d j • w j)
          (fun j _ => smul_nonneg (Nat.cast_nonneg _) (hw j).le) (Finset.mem_univ i)
  exact_mod_cast ((le_div_iff₀ (hw i)).mpr hle).trans (hb i)

/-- For positive weights only finitely many monomials have a given weight. -/
theorem finite_setOf_weight_eq (hw : ∀ i, 0 < w i) (m : ℝ) :
    {d : Fin n →₀ ℕ | Finsupp.weight w d = m}.Finite :=
  (finite_setOf_weight_le hw m).subset fun _ hd => le_of_eq hd

/-- For positive weights each isobaric piece is finite-dimensional. -/
theorem finiteDimensional_weightedHomogeneousSubmodule (hw : ∀ i, 0 < w i) (m : ℝ) :
    FiniteDimensional ℝ (weightedHomogeneousSubmodule ℝ w m) := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  have := (finite_setOf_weight_eq hw m).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport ℝ {d | Finsupp.weight w d = m})

/-- **`f(∂)` lowers the weight by that of `f`**: for `f` isobaric of weight `l` and `h` isobaric of
weight `s`, `f(∂) h` is isobaric of weight `s − l`. -/
theorem _root_.MvPolynomial.IsWeightedHomogeneous.fischerOperator {l s : ℝ}
    {f h : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l)
    (hh : h.IsWeightedHomogeneous w s) :
    (CliffordAnalysis.fischerOperator n f h).IsWeightedHomogeneous w (s - l) := by
  intro β hβ
  obtain ⟨α, hα, hβα⟩ := exists_of_coeff_fischerOperator_ne_zero hβ
  have h1 := hf hα
  have h2 := hh hβα
  rw [map_add] at h2
  linarith

/-- The endomorphism `q ↦ f(∂)(f q)` of the isobaric piece of weight `s`. -/
def isobaricFischerGram {l : ℝ} {f : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l)
    (s : ℝ) : weightedHomogeneousSubmodule ℝ w s →ₗ[ℝ] weightedHomogeneousSubmodule ℝ w s where
  toFun q := ⟨fischerOperator n f (f * q), by
    have h := hf.fischerOperator (hf.mul ((mem_weightedHomogeneousSubmodule _ _ _ _).mp q.2))
    rw [mem_weightedHomogeneousSubmodule]
    simpa using h⟩
  map_add' q q' := by ext1; simp [mul_add, map_add]
  map_smul' c q := by ext1; simp [map_smul]

/-- **`G ↦ f(∂)(f G)` is a bijection of each isobaric piece** [Fis18, §6 I, (45), p. 37], for
positive weights and `f ≠ 0` isobaric. -/
theorem isobaricFischerGram_bijective (hw : ∀ i, 0 < w i) {l : ℝ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsWeightedHomogeneous w l) (hf0 : f ≠ 0) (s : ℝ) :
    Function.Bijective (isobaricFischerGram hf s) := by
  have := finiteDimensional_weightedHomogeneousSubmodule hw s
  have hinj : Function.Injective (isobaricFischerGram hf s) := by
    refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
    have h : fischerOperator n f (f * q) = 0 := congrArg Subtype.val hq
    exact Subtype.ext ((mul_eq_zero.mp (mul_eq_zero_of_fischerOperator_mul_eq_zero h)).resolve_left
      hf0)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Fischer's isobaric Spaltungssatz** [Fis18, §6 I, (44), p. 37]: for positive weights and
`f ≠ 0` isobaric of weight `l`, every `F` isobaric of weight `s` is `f q + Φ` with `q` isobaric of
weight `s − l`, `Φ` isobaric of weight `s` and `f(∂) Φ = 0`. -/
theorem exists_isobaric_fischer_decomposition (hw : ∀ i, 0 < w i) {l s : ℝ}
    {f F : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l) (hf0 : f ≠ 0)
    (hF : F.IsWeightedHomogeneous w s) :
    ∃ q Φ, q.IsWeightedHomogeneous w (s - l) ∧ Φ.IsWeightedHomogeneous w s ∧
      fischerOperator n f Φ = 0 ∧ F = f * q + Φ := by
  have hfF : fischerOperator n f F ∈ weightedHomogeneousSubmodule ℝ w (s - l) := by
    rw [mem_weightedHomogeneousSubmodule]
    exact hf.fischerOperator hF
  obtain ⟨q, hq⟩ := (isobaricFischerGram_bijective hw hf hf0 (s - l)).2 ⟨_, hfF⟩
  have hq' : fischerOperator n f (f * q) = fischerOperator n f F := congrArg Subtype.val hq
  have hqs : (q : MvPolynomial (Fin n) ℝ).IsWeightedHomogeneous w (s - l) :=
    (mem_weightedHomogeneousSubmodule _ _ _ _).mp q.2
  refine ⟨q, F - f * q, hqs, ?_, ?_, by ring⟩
  · exact hF.sub (by simpa using hf.mul hqs)
  · rw [map_sub, hq', sub_self]

/-- **Fischer's theorem for an isobaric form**: for positive weights and `f ≠ 0` isobaric,
`ℝ[x] = f · ℝ[x] ⊕ ker f(∂)`; weight by weight from `exists_isobaric_fischer_decomposition`. -/
theorem isCompl_range_mulLeft_ker_fischerOperator_of_isWeightedHomogeneous (hw : ∀ i, 0 < w i)
    {l : ℝ} {f : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l) (hf0 : f ≠ 0) :
    IsCompl (LinearMap.range (LinearMap.mulLeft ℝ f)) (LinearMap.ker (fischerOperator n f)) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro F ⟨q, rfl⟩ hk
    exact mul_eq_zero_of_fischerOperator_mul_eq_zero (LinearMap.mem_ker.mp hk)
  · rw [codisjoint_iff, eq_top_iff]
    intro F _
    have hcomp : ∀ m, weightedHomogeneousComponent w m F ∈
        LinearMap.range (LinearMap.mulLeft ℝ f) ⊔ LinearMap.ker (fischerOperator n f) := by
      intro m
      obtain ⟨q, Φ, -, -, hker, heq⟩ := exists_isobaric_fischer_decomposition hw hf hf0
        (weightedHomogeneousComponent_isWeightedHomogeneous m F)
      rw [heq]
      exact Submodule.add_mem_sup ⟨q, rfl⟩ (LinearMap.mem_ker.mpr hker)
    rw [← sum_weightedHomogeneousComponent w F,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp F)]
    exact Submodule.sum_mem _ fun m _ => hcomp m

/-- **`f(∂)` is onto each isobaric piece** [Fis18, §6 I, p. 37]: every `G` isobaric of weight `t`
is `f(∂) F` with `F = f q` isobaric of weight `t + l`. -/
theorem exists_fischerOperator_eq_of_isWeightedHomogeneous (hw : ∀ i, 0 < w i) {l t : ℝ}
    {f G : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l) (hf0 : f ≠ 0)
    (hG : G.IsWeightedHomogeneous w t) :
    ∃ q, q.IsWeightedHomogeneous w t ∧ fischerOperator n f (f * q) = G := by
  obtain ⟨q, hq⟩ := (isobaricFischerGram_bijective hw hf hf0 t).2
    ⟨G, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr hG⟩
  exact ⟨q, (mem_weightedHomogeneousSubmodule _ _ _ _).mp q.2, congrArg Subtype.val hq⟩

/-- For positive weights a nonzero isobaric polynomial has nonnegative weight [Fis18, §5 II,
p. 34]. -/
theorem _root_.MvPolynomial.IsWeightedHomogeneous.eq_zero_of_neg (hw : ∀ i, 0 < w i) {s : ℝ}
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) (hs : s < 0) : F = 0 := by
  by_contra hne
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hne
  have h := hF hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  have : 0 ≤ ∑ j, d j • w j := Finset.sum_nonneg fun j _ => smul_nonneg (Nat.cast_nonneg _) (hw j).le
  linarith

/-- For positive weights the isobaric polynomials of weight `0` are the constants [Fis18, §5 II,
p. 34]. -/
theorem _root_.MvPolynomial.IsWeightedHomogeneous.eq_C_of_weight_zero (hw : ∀ i, 0 < w i)
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w 0) : F = C (F.coeff 0) := by
  ext d
  rw [coeff_C]
  split_ifs with hd
  · rw [hd]
  · by_contra hne
    have h := hF hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hd (Finsupp.ext fun i => by simp [hall i])
    have hle : d i • w i ≤ ∑ j, d j • w j := Finset.single_le_sum (f := fun j => d j • w j)
      (fun j _ => smul_nonneg (Nat.cast_nonneg _) (hw j).le) (Finset.mem_univ i)
    have hpos : 0 < d i • w i := by
      rw [nsmul_eq_mul]; exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) (hw i)
    linarith

/-- **`f(∂)` kills the isobaric polynomials of smaller weight** [Fis18, §5 II, p. 34]. -/
theorem fischerOperator_eq_zero_of_weight_lt (hw : ∀ i, 0 < w i) {l s : ℝ}
    {f F : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l)
    (hF : F.IsWeightedHomogeneous w s) (hsl : s < l) : fischerOperator n f F = 0 :=
  (hf.fischerOperator hF).eq_zero_of_neg hw (by linarith)

/-- **Between equal weights `f(∂) F` is a constant** [Fis18, §5 II, p. 34]. -/
theorem fischerOperator_eq_C_of_weight_eq (hw : ∀ i, 0 < w i) {l : ℝ}
    {f F : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l)
    (hF : F.IsWeightedHomogeneous w l) :
    fischerOperator n f F = C ((fischerOperator n f F).coeff 0) :=
  (by simpa using hf.fischerOperator hF : (fischerOperator n f F).IsWeightedHomogeneous w 0)
    |>.eq_C_of_weight_zero hw

end CliffordAnalysis
