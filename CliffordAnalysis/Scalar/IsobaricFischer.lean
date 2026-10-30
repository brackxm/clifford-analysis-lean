/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Scalar.FischerTheorem
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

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
* §5 III, p. 35: `f(∂)` sends isobaric functions to isobaric ones if and only if `f` is isobaric,
  for any real weights, and so does multiplication by `f`
  (`forall_isWeightedHomogeneous_fischerOperator_iff`, `forall_isWeightedHomogeneous_mul_iff`):
  for `γ` above every exponent of `f`, `f(∂) x^γ` has the monomial `x^{γ−α}` for each exponent `α`.
* §6 I, p. 37: `M ↦ f(∂) M` is a bijection of the multiples of `f` of weight `s` onto the functions
  of weight `s − l` (`existsUnique_isWeightedHomogeneous_mem_span_fischerOperator_eq`).
* §6 II, pp. 39–41, for isobaric `f₁, …, f_k`: `R = ∑ᵢ fᵢ fᵢ(∂)` is a bijection of each weight of
  the ideal (`existsUnique_fischerNormalOperator_eq_of_isWeightedHomogeneous`, from
  `existsUnique_fischerNormalOperator_eq_of_mem`), whence (46), (47), the bijection of the systems
  `Nᵢ = fᵢ(∂) F`, the unique splittings of functions `F = M + Φ` and of systems
  `Gᵢ = Nᵢ + Ψᵢ`, `∑ᵢ fᵢ Ψᵢ = 0`, and the two consequences of Satz 16, through the definiteness of
  the Fischer form (`existsUnique_isobaric_fischer_decomposition_forms`,
  `existsUnique_isobaric_system_decomposition`,
  `mem_span_of_forall_fischerOperator_eq_zero_of_isWeightedHomogeneous`,
  `exists_fischerOperator_eq_of_forall_sum_fischerOperator_eq_zero`).  The constants of §6 I and
  (48)–(49) are in `Scalar/FischerProjection.lean`.

The argument is that of the homogeneous case: multiplication by `f` is adjoint to `f(∂)` for the
Fischer inner product, so `q ↦ f(∂)(f q)` is injective, hence onto the finite-dimensional piece.
Fischer reaches (44) through his theory of reciprocal pairs (Satz 19, Satz 15); the source's
complex coefficients and `f̄(∂)` lie outside the library's real coefficient model.

See the reference key in `references.md`.
-/

@[expose] public section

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

/-! ### Isobaric special polar processes [Fis18, §5 III, p. 35] -/

/-- The coefficient of `x^{γ−α}` in `f(∂) x^γ`, for `γ` above every exponent of `f` and `α` one of
them, is `f_α · γ!/(γ−α)!`: only the monomial `α` of `f` reaches it. -/
theorem coeff_fischerOperator_monomial_tsub {f : MvPolynomial (Fin n) ℝ} {γ α : Fin n →₀ ℕ}
    (hγ : ∀ β ∈ f.support, β ≤ γ) (hα : α ∈ f.support) :
    (fischerOperator n f (monomial γ 1)).coeff (γ - α) =
      f.coeff α * derivationWeight (γ - α) α := by
  classical
  rw [coeff_fischerOperator, Finset.sum_eq_single α]
  · rw [tsub_add_cancel_of_le (hγ α hα), coeff_monomial, ite_eq_left rfl, mul_one]
  · intro β _ hne
    have hne' : γ ≠ γ - α + β := fun h =>
      hne (add_left_cancel (h.symm.trans (tsub_add_cancel_of_le (hγ α hα)).symm))
    rw [coeff_monomial, ite_eq_right hne', mul_zero, mul_zero]
  · exact fun h => absurd hα h

/-- **A special polar process sending isobaric functions to isobaric ones comes from an isobaric
function** [Fis18, §5 III, p. 35]: if `f(∂) F` is isobaric for every isobaric `F`, then `f` is
isobaric; `f(∂) x^γ`, `γ` above every exponent of `f`, has the monomial `x^{γ−α}` for each exponent
`α` of `f`. -/
theorem exists_isWeightedHomogeneous_of_fischerOperator {f : MvPolynomial (Fin n) ℝ}
    (h : ∀ (F : MvPolynomial (Fin n) ℝ) (s : ℝ), F.IsWeightedHomogeneous w s →
      ∃ t, (fischerOperator n f F).IsWeightedHomogeneous w t) :
    ∃ l, f.IsWeightedHomogeneous w l := by
  have hγ : ∀ β ∈ f.support, β ≤ ∑ α ∈ f.support, α := fun β hβ =>
    Finset.single_le_sum (f := fun α => α) (fun _ _ => zero_le) hβ
  obtain ⟨t, ht⟩ := h (monomial (∑ α ∈ f.support, α) 1) _ (isWeightedHomogeneous_monomial w _ 1 rfl)
  refine ⟨Finsupp.weight w (∑ α ∈ f.support, α) - t, fun {α} hα => ?_⟩
  have hα' : α ∈ f.support := mem_support_iff.mpr hα
  have hw0 : derivationWeight (∑ β ∈ f.support, β - α) α ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
        (by exact_mod_cast Nat.factorial_ne_zero _)
  have h1 := ht (by
    rw [coeff_fischerOperator_monomial_tsub hγ hα']
    exact mul_ne_zero hα hw0)
  have h2 : Finsupp.weight w (∑ β ∈ f.support, β - α) + Finsupp.weight w α =
      Finsupp.weight w (∑ β ∈ f.support, β) := by
    rw [← map_add, tsub_add_cancel_of_le (hγ α hα')]
  linarith

/-- **`f(∂)` is isobaric if and only if `f` is** [Fis18, §5 III, p. 35]: `f(∂)` sends isobaric
functions to isobaric functions exactly when `f` is isobaric. -/
theorem forall_isWeightedHomogeneous_fischerOperator_iff (f : MvPolynomial (Fin n) ℝ) :
    (∀ (F : MvPolynomial (Fin n) ℝ) (s : ℝ), F.IsWeightedHomogeneous w s →
        ∃ t, (fischerOperator n f F).IsWeightedHomogeneous w t) ↔
      ∃ l, f.IsWeightedHomogeneous w l :=
  ⟨exists_isWeightedHomogeneous_of_fischerOperator, fun ⟨l, hl⟩ _ s hF =>
    ⟨s - l, hl.fischerOperator hF⟩⟩

/-- **Multiplication by `f` is isobaric if and only if `f` is** [Fis18, §5 III, p. 35];
`f = f · 1`. -/
theorem forall_isWeightedHomogeneous_mul_iff (f : MvPolynomial (Fin n) ℝ) :
    (∀ (F : MvPolynomial (Fin n) ℝ) (s : ℝ), F.IsWeightedHomogeneous w s →
        ∃ t, (f * F).IsWeightedHomogeneous w t) ↔
      ∃ l, f.IsWeightedHomogeneous w l :=
  ⟨fun h => by simpa using h 1 0 (isWeightedHomogeneous_one ℝ w), fun ⟨l, hl⟩ _ s hF =>
    ⟨l + s, hl.mul hF⟩⟩

/-- **Of the transposed processes `f(∂)` and `f(x)`, if one is isobaric, so is the other**
[Fis18, §5 III, p. 35]. -/
theorem forall_isWeightedHomogeneous_fischerOperator_iff_mul (f : MvPolynomial (Fin n) ℝ) :
    (∀ (F : MvPolynomial (Fin n) ℝ) (s : ℝ), F.IsWeightedHomogeneous w s →
        ∃ t, (fischerOperator n f F).IsWeightedHomogeneous w t) ↔
      ∀ (F : MvPolynomial (Fin n) ℝ) (s : ℝ), F.IsWeightedHomogeneous w s →
        ∃ t, (f * F).IsWeightedHomogeneous w t :=
  (forall_isWeightedHomogeneous_fischerOperator_iff f).trans
    (forall_isWeightedHomogeneous_mul_iff f).symm

/-! ### One isobaric function [Fis18, §6 I, p. 37] -/

/-- **`M ↦ f(∂) M` is a bijection of the multiples of `f` of weight `s` onto the functions of
weight `s − l`** [Fis18, §6 I, p. 37], for positive weights and `f ≠ 0` isobaric of weight `l`:
onto by `exists_fischerOperator_eq_of_isWeightedHomogeneous`, one-to-one since `f(∂)(f q) = 0`
forces `f q = 0`. -/
theorem existsUnique_isWeightedHomogeneous_mem_span_fischerOperator_eq (hw : ∀ i, 0 < w i)
    {l s : ℝ} {f : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l) (hf0 : f ≠ 0)
    {G : MvPolynomial (Fin n) ℝ} (hG : G.IsWeightedHomogeneous w (s - l)) :
    ∃! M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s ∧ M ∈ Ideal.span {f} ∧
      fischerOperator n f M = G := by
  obtain ⟨q, hq, h⟩ := exists_fischerOperator_eq_of_isWeightedHomogeneous hw hf hf0 hG
  refine ⟨f * q, ⟨by simpa using hf.mul hq, Ideal.mem_span_singleton.mpr ⟨q, rfl⟩, h⟩, ?_⟩
  rintro M ⟨-, hM, hMG⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hM
  have h0 : fischerOperator n f (f * (r - q)) = 0 := by rw [mul_sub, map_sub, hMG, h, sub_self]
  have h1 := mul_eq_zero_of_fischerOperator_mul_eq_zero h0
  rwa [mul_sub, sub_eq_zero] at h1

/-! ### A Modulsystem of isobaric functions [Fis18, §6 II, pp. 39–41] -/

section Forms

variable {ι : Type*} [Fintype ι]

/-- For isobaric `fᵢ`, `R = ∑ᵢ fᵢ fᵢ(∂)` preserves each weight [Fis18, §6 II, p. 39]. -/
theorem isWeightedHomogeneous_fischerNormalOperator {f : ι → MvPolynomial (Fin n) ℝ}
    {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ}
    {h : MvPolynomial (Fin n) ℝ} (hh : h.IsWeightedHomogeneous w s) :
    (fischerNormalOperator f h).IsWeightedHomogeneous w s := by
  rw [fischerNormalOperator_apply]
  exact IsWeightedHomogeneous.sum _ _ _ fun i _ => by
    simpa using (hf i).mul ((hf i).fischerOperator hh)

/-- **`R` is a bijection of the functions of weight `s` with `M ≡ 0 mod f₁, …, f_k` onto
themselves** [Fis18, §6 II, p. 40], for positive weights and isobaric `fᵢ`:
`existsUnique_fischerNormalOperator_eq_of_mem` on the finite-dimensional piece of weight `s`. -/
theorem existsUnique_fischerNormalOperator_eq_of_isWeightedHomogeneous (hw : ∀ i, 0 < w i)
    {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i))
    {s : ℝ} {M : MvPolynomial (Fin n) ℝ} (hM : M.IsWeightedHomogeneous w s)
    (hMI : M ∈ Ideal.span (Set.range f)) :
    ∃! F : MvPolynomial (Fin n) ℝ, F.IsWeightedHomogeneous w s ∧
      F ∈ Ideal.span (Set.range f) ∧ fischerNormalOperator f F = M := by
  have := finiteDimensional_weightedHomogeneousSubmodule hw s
  obtain ⟨F, ⟨hFI, hFs, hF⟩, huniq⟩ := existsUnique_fischerNormalOperator_eq_of_mem
    (weightedHomogeneousSubmodule ℝ w s)
    (fun x hx => isWeightedHomogeneous_fischerNormalOperator hf hx) hMI hM
  exact ⟨F, ⟨hFs, hFI, hF⟩, fun G ⟨hGs, hGI, hG⟩ => huniq G ⟨hGI, hGs, hG⟩⟩

/-- **Fischer's (46), isobaric** [Fis18, §6 II, (46), p. 39]: for positive weights, every `M` of
weight `s` with `M ≡ 0 mod f₁, …, f_k` is `∑ᵢ fᵢ Nᵢ` with `Nᵢ = fᵢ(∂) F` for one `F` of weight `s`,
in only one way. -/
theorem existsUnique_isobaric_normal_representation (hw : ∀ i, 0 < w i)
    {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i))
    {s : ℝ} {M : MvPolynomial (Fin n) ℝ} (hM : M.IsWeightedHomogeneous w s)
    (hMI : M ∈ Ideal.span (Set.range f)) :
    ∃! N : ι → MvPolynomial (Fin n) ℝ,
      (∃ F : MvPolynomial (Fin n) ℝ, F.IsWeightedHomogeneous w s ∧
        ∀ i, N i = fischerOperator n (f i) F) ∧
      M = ∑ i, f i * N i := by
  obtain ⟨F, ⟨hFs, -, hF⟩, -⟩ :=
    existsUnique_fischerNormalOperator_eq_of_isWeightedHomogeneous hw hf hM hMI
  refine ⟨fun i => fischerOperator n (f i) F, ⟨⟨F, hFs, fun i => rfl⟩, by
    rw [← hF, fischerNormalOperator_apply]⟩, ?_⟩
  rintro N ⟨⟨G, -, hN⟩, hG⟩
  have hRG : fischerNormalOperator f G = fischerNormalOperator f F := by
    rw [hF, hG, fischerNormalOperator_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hN i]
  funext i
  rw [hN i]
  exact fischerOperator_eq_of_fischerNormalOperator_eq hRG i

/-- **Fischer's (47), isobaric** [Fis18, §6 II, (47), p. 40]: for positive weights, every system
`Nᵢ = fᵢ(∂) F`, `F` of weight `s`, is `Nᵢ = fᵢ(∂) M` for exactly one `M` of weight `s` with
`M ≡ 0 mod f₁, …, f_k`; `M` solves `R M = R F`. -/
theorem existsUnique_isobaric_fischerOperator_eq (hw : ∀ i, 0 < w i)
    {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i))
    {s : ℝ} {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) :
    ∃! M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s ∧
      M ∈ Ideal.span (Set.range f) ∧
        ∀ i, fischerOperator n (f i) F = fischerOperator n (f i) M := by
  obtain ⟨M, ⟨hMs, hMI, hM⟩, -⟩ := existsUnique_fischerNormalOperator_eq_of_isWeightedHomogeneous
    hw hf (isWeightedHomogeneous_fischerNormalOperator hf hF) (fischerNormalOperator_mem_span f F)
  refine ⟨M, ⟨hMs, hMI, fun i => (fischerOperator_eq_of_fischerNormalOperator_eq hM i).symm⟩, ?_⟩
  rintro M' ⟨-, hM'I, hM'⟩
  have h0 := eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero (Ideal.sub_mem _ hM'I hMI)
    fun i => by rw [map_sub, ← hM' i, fischerOperator_eq_of_fischerNormalOperator_eq hM i, sub_self]
  exact sub_eq_zero.mp h0

/-- **Fischer's isobaric Spaltung for several forms** [Fis18, §6 II, p. 41]: for positive weights,
every `F` of weight `s` is in exactly one way `M + Φ` with `M` of weight `s`,
`M ≡ 0 mod f₁, …, f_k`, and `Φ` of weight `s`, `fᵢ(∂) Φ = 0` for all `i`. -/
theorem existsUnique_isobaric_fischer_decomposition_forms (hw : ∀ i, 0 < w i)
    {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i))
    {s : ℝ} {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) :
    ∃! x : MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ,
      x.1.IsWeightedHomogeneous w s ∧ x.1 ∈ Ideal.span (Set.range f) ∧
      x.2.IsWeightedHomogeneous w s ∧ (∀ i, fischerOperator n (f i) x.2 = 0) ∧
      F = x.1 + x.2 := by
  obtain ⟨M, ⟨hMs, hMI, hM⟩, -⟩ := existsUnique_isobaric_fischerOperator_eq hw hf hF
  have hΦ : ∀ i, fischerOperator n (f i) (F - M) = 0 := fun i => by
    rw [map_sub, hM i, sub_self]
  refine ⟨(M, F - M), ⟨hMs, hMI, hF.sub hMs, hΦ, by simp⟩, ?_⟩
  rintro x ⟨-, hxI, -, hx2, hFx⟩
  obtain ⟨h1, h2⟩ := fischer_decomposition_forms_unique hxI hMI hx2 hΦ
    (by rw [add_sub_cancel]; exact hFx.symm)
  exact Prod.ext h1 h2

/-- **`Nᵢ = ∑ⱼ fᵢ(∂) fⱼ N′ⱼ` is a bijection of `((N))` onto itself** [Fis18, §6 II, p. 40], for
positive weights: for `F` of weight `s` there is exactly one system `N′ᵢ = fᵢ(∂) F′`, `F′` of
weight `s`, with `fᵢ(∂) F = ∑ⱼ fᵢ(∂)(fⱼ N′ⱼ)`, that is `fᵢ(∂) F = fᵢ(∂) R F′`. -/
theorem existsUnique_isobaric_system_fischerOperator_eq (hw : ∀ i, 0 < w i)
    {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i))
    {s : ℝ} {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) :
    ∃! N' : ι → MvPolynomial (Fin n) ℝ,
      (∃ F' : MvPolynomial (Fin n) ℝ, F'.IsWeightedHomogeneous w s ∧
        ∀ i, N' i = fischerOperator n (f i) F') ∧
      ∀ i, fischerOperator n (f i) F = ∑ j, fischerOperator n (f i) (f j * N' j) := by
  obtain ⟨M, ⟨hMs, hMI, hM⟩, -⟩ := existsUnique_isobaric_fischerOperator_eq hw hf hF
  obtain ⟨F', ⟨hF's, -, hF'⟩, -⟩ :=
    existsUnique_fischerNormalOperator_eq_of_isWeightedHomogeneous hw hf hMs hMI
  have key : ∀ (G : MvPolynomial (Fin n) ℝ) (i : ι),
      ∑ j, fischerOperator n (f i) (f j * fischerOperator n (f j) G) =
        fischerOperator n (f i) (fischerNormalOperator f G) := fun G i => by
    rw [fischerNormalOperator_apply, map_sum]
  refine ⟨fun j => fischerOperator n (f j) F', ⟨⟨F', hF's, fun i => rfl⟩, fun i => ?_⟩, ?_⟩
  · rw [key, hF', hM i]
  · rintro N ⟨⟨G, -, hN⟩, hG⟩
    simp only [hN, key] at hG
    have h0 := eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero
      (Ideal.sub_mem _ (fischerNormalOperator_mem_span f G) (fischerNormalOperator_mem_span f F'))
      fun i => by rw [map_sub, ← hG i, hF', hM i, sub_self]
    have hRG := sub_eq_zero.mp h0
    funext j
    rw [hN j]
    exact fischerOperator_eq_of_fischerNormalOperator_eq hRG j

/-- **Fischer's Spaltung of systems, isobaric** [Fis18, §6 II, p. 41]: for positive weights, every
system `G₁, …, G_k`, `Gᵢ` of weight `s − lᵢ`, is in exactly one way `Gᵢ = Nᵢ + Ψᵢ` with
`Nᵢ = fᵢ(∂) F`, `F` of weight `s`, and `Ψᵢ` of weight `s − lᵢ`, `∑ᵢ fᵢ Ψᵢ = 0`; `F` solves
`R F = ∑ᵢ fᵢ Gᵢ`. -/
theorem existsUnique_isobaric_system_decomposition (hw : ∀ i, 0 < w i)
    {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i))
    {s : ℝ} {G : ι → MvPolynomial (Fin n) ℝ}
    (hG : ∀ i, (G i).IsWeightedHomogeneous w (s - l i)) :
    ∃! x : (ι → MvPolynomial (Fin n) ℝ) × (ι → MvPolynomial (Fin n) ℝ),
      (∃ F : MvPolynomial (Fin n) ℝ, F.IsWeightedHomogeneous w s ∧
        ∀ i, x.1 i = fischerOperator n (f i) F) ∧
      (∀ i, (x.2 i).IsWeightedHomogeneous w (s - l i)) ∧ ∑ i, f i * x.2 i = 0 ∧
      ∀ i, G i = x.1 i + x.2 i := by
  have hMs : (∑ i, f i * G i).IsWeightedHomogeneous w s :=
    IsWeightedHomogeneous.sum _ _ _ fun i _ => by simpa using (hf i).mul (hG i)
  have hMI : ∑ i, f i * G i ∈ Ideal.span (Set.range f) :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨F, ⟨hFs, -, hF⟩, -⟩ :=
    existsUnique_fischerNormalOperator_eq_of_isWeightedHomogeneous hw hf hMs hMI
  refine ⟨(fun i => fischerOperator n (f i) F, fun i => G i - fischerOperator n (f i) F),
    ⟨⟨F, hFs, fun i => rfl⟩, fun i => (hG i).sub ((hf i).fischerOperator hFs), ?_,
      fun i => by simp⟩, ?_⟩
  · show ∑ i, f i * (G i - fischerOperator n (f i) F) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← fischerNormalOperator_apply, hF, sub_self]
  · rintro x ⟨⟨F', -, hN⟩, -, hΨ, hGNΨ⟩
    have hRF : fischerNormalOperator f F' = fischerNormalOperator f F := by
      have hsum : ∑ i, f i * G i = ∑ i, f i * x.1 i + ∑ i, f i * x.2 i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hGNΨ i, mul_add]
      rw [hF, hsum, hΨ, add_zero, fischerNormalOperator_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [hN i]
    have hNe : ∀ i, x.1 i = fischerOperator n (f i) F := fun i =>
      (hN i).trans (fischerOperator_eq_of_fischerNormalOperator_eq hRF i)
    refine Prod.ext (funext hNe) (funext fun i => ?_)
    show x.2 i = G i - fischerOperator n (f i) F
    rw [hGNΨ i, hNe i, add_sub_cancel_left]

/-- **Satz 16 for the ideal, isobaric** [Fis18, §6 II, p. 41]: for positive weights, a function `M`
of weight `s` with `M(∂) Φ = 0` for every `Φ` of weight `s` killed by all `fᵢ(∂)` lies in the ideal
`(f₁, …, f_k)`: in `M = M₁ + Φ`, `⟨Φ, Φ⟩ = ⟨M, Φ⟩ − ⟨M₁, Φ⟩ = 0`. -/
theorem mem_span_of_forall_fischerOperator_eq_zero_of_isWeightedHomogeneous (hw : ∀ i, 0 < w i)
    {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i))
    {s : ℝ} {M : MvPolynomial (Fin n) ℝ} (hM : M.IsWeightedHomogeneous w s)
    (h : ∀ Φ : MvPolynomial (Fin n) ℝ, Φ.IsWeightedHomogeneous w s →
      (∀ i, fischerOperator n (f i) Φ = 0) → fischerOperator n M Φ = 0) :
    M ∈ Ideal.span (Set.range f) := by
  obtain ⟨x, ⟨-, hxI, hΦs, hΦ, hMx⟩, -⟩ :=
    existsUnique_isobaric_fischer_decomposition_forms hw hf hM
  have h0 : fischerInner x.2 x.2 = 0 := by
    have h1 := fischerInner_eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero hxI hΦ
    have h2 : fischerInner M x.2 = 0 := by
      rw [← coeff_zero_fischerOperator, h _ hΦs hΦ]; rfl
    rwa [hMx, fischerInner_add_left, h1, zero_add] at h2
  rw [hMx, (fischerInner_self_eq_zero_iff _).mp h0, add_zero]
  exact hxI

/-- **Satz 16 for systems, isobaric** [Fis18, §6 II, p. 41]: for positive weights, a system
`N₁, …, N_k`, `Nᵢ` of weight `s − lᵢ`, with `∑ᵢ Ψᵢ(∂) Nᵢ = 0` for every system `Ψᵢ` of weight
`s − lᵢ` with `∑ᵢ Ψᵢ(∂) fᵢ(∂) = 0`, is `Nᵢ = fᵢ(∂) F` for one `F`: in `Nᵢ = fᵢ(∂) F + Ψᵢ`,
`∑ᵢ ⟨Ψᵢ, Ψᵢ⟩ = ∑ᵢ ⟨Ψᵢ, Nᵢ⟩ − ⟨∑ᵢ fᵢ Ψᵢ, F⟩ = 0`. -/
theorem exists_fischerOperator_eq_of_forall_sum_fischerOperator_eq_zero (hw : ∀ i, 0 < w i)
    {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i))
    {s : ℝ} {N : ι → MvPolynomial (Fin n) ℝ}
    (hN : ∀ i, (N i).IsWeightedHomogeneous w (s - l i))
    (h : ∀ Ψ : ι → MvPolynomial (Fin n) ℝ, (∀ i, (Ψ i).IsWeightedHomogeneous w (s - l i)) →
      ∑ i, fischerOperator n (Ψ i) * fischerOperator n (f i) = 0 →
      ∑ i, fischerOperator n (Ψ i) (N i) = 0) :
    ∃ F : MvPolynomial (Fin n) ℝ, ∀ i, N i = fischerOperator n (f i) F := by
  obtain ⟨x, ⟨⟨F, -, hx1⟩, hx2s, hx2, hNx⟩, -⟩ :=
    existsUnique_isobaric_system_decomposition hw hf hN
  refine ⟨F, fun i => ?_⟩
  have hop : ∑ i, fischerOperator n (x.2 i) * fischerOperator n (f i) = 0 := by
    have hsum : ∑ i, fischerOperator n (x.2 i) * fischerOperator n (f i) =
        fischerOperator n (∑ i, f i * x.2 i) := by
      refine LinearMap.ext fun g => ?_
      rw [LinearMap.sum_apply, fischerOperator_sum_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Module.End.mul_apply, mul_comm, fischerOperator_mul_apply]
    rw [hsum, hx2]
    simp [fischerOperator]
  have hA : ∑ i, fischerInner (x.2 i) (N i) = 0 := by
    have h1 := congrArg (fun p => p.coeff 0) (h x.2 hx2s hop)
    simpa [MvPolynomial.coeff_sum, coeff_zero_fischerOperator] using h1
  have hB : ∑ i, fischerInner (x.2 i) (x.1 i) = 0 := by
    simp only [hx1, ← fischerInner_mul_left_eq_fischerOperator]
    rw [← fischerInner_sum_left, hx2, fischerInner_zero_left]
  have hsplit : ∑ i, fischerInner (x.2 i) (N i) =
      ∑ i, fischerInner (x.2 i) (x.1 i) + ∑ i, fischerInner (x.2 i) (x.2 i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hNx i, fischerInner_add_right]
  rw [hA, hB, zero_add] at hsplit
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => fischerInner_self_nonneg _).mp
    hsplit.symm i (Finset.mem_univ i)
  rw [hNx i, (fischerInner_self_eq_zero_iff _).mp hi, add_zero, hx1 i]

end Forms

end CliffordAnalysis
