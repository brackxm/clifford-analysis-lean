/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsSurjective
public import CliffordAnalysis.Polynomial.CliffordFunctionals
public import CliffordAnalysis.Polynomial.CliffordRieszRepresentation

/-!
# The measure of an analytic functional and its indicatrix of Fantappiè

The measure representation of an analytic functional and its indicatrix of Fantappiè
[BDS82, 22.2–22.3, pp. 169–170, (22.1)], in the model `ℝ^{n+1}` with `Cl_{0,n+1}`, at the level
of functions, completing `AnalyticFunctional/AnalyticFunctionals.lean`, where the pairing
`T_u f = ∫ u(t) D(φ f)(t) dt` of 22.4 is built. As in the neighbouring modules, a functional on
`M_(r)(Ω; A)` is a map `T` from functions to `Cl_{0,n+1}`, additive and right `A`-linear on the
functions monogenic of class `C¹` in an open `Ω`; the source's `T ∈ M*_(r)(Ω; A)` bounded by
`p_{K_j}` is such a `T` with `|⟨T, f⟩|₀ ≤ C sup_K |f|₀` for a compact `K ⊆ Ω`.

## Main results

* `exists_cliffordMeasureIntegralRight_eq_of_le` — **the measure** [BDS82, 22.2, pp. 169–170]:
  `⟨T, f⟩ = ∫ dμ(x) f(x)` for an `A`-valued measure `μ` on `K`, for any family of functions
  closed under sums and right multiplication by constants with components continuous on `K`;
  by the Hahn–Banach theorem [BDS82, 2.10] (`exists_cliffordLinear_extension`) for the sup norm
  of `C⁰(K;A)` as a real seminorm (`cliffordSupSeminorm`) and the Riesz representation theorem
  [BDS82, 3.3] (`exists_cliffordMeasureIntegral_eq`).
* `measureIndicatrix`, `measureIndicatrix_eq_neg_cliffordMeasureIntegralRight` — **the indicatrix
  of Fantappiè** `F(t) = ∫ dμ(x) E(x − t) = −(μ ⋆ E)(t)` [BDS82, 22.2, p. 170].
* `isFantappieIndicatrix_measureIndicatrix` — **`F ∈ M̃_(1)(ℝ^{m+1} ∖ K; A)`** [BDS82, 22.2,
  p. 170], `n + 1 ≥ 2`: `F` is of class `C¹` and right monogenic off `K`, with
  `∂ᵢ F(t) = ∫ dμ(x) ∂_{tᵢ} E(x − t)` (`smoothPartial_measureIndicatrix`, differentiation under
  the integral sign for the Jordan parts of the `μ_B`), and vanishes at infinity.
* `cliffordCoordinates_cliffordMeasureIntegralRight_eq_fantappiePairing` — **the formula (22.1)**
  [BDS82, 22.2–22.3, pp. 169–170]: `∫ dμ(x) f(x) = ∫ F(t) D(φ f)(t) dt` for every `A`-valued
  measure `μ` on `K`, `φ ∈ Φ(K)` and `f` monogenic in `Ω`, by the representation formula
  [BDS82, 17.12, p. 148] and Fubini's theorem.
* `exists_measureIndicatrix_fantappiePairing_eq` — **Proposition 22.3** [BDS82, 22.3, p. 170]:
  the three combined for a functional bounded by `p_K`.

Deviations. Any compact `K ⊆ Ω` stands for the `K_j` of the exhaustion, and the bound
`|⟨T, f⟩|₀ ≤ C p_K(f)`, which the source derives from the continuity of `T`, is the hypothesis.
The measure lives on `K` (a family of signed measures on the subtype, as in
`Polynomial/CliffordRieszRepresentation.lean`), not on `ℝ^{m+1}` with support in `K`. The source
calls `M_(r)(Ω; A)` a submodule of `C⁰_(r)(K_j; A)`; the restriction to `K` need not be
injective, and `T` is passed to the restrictions, on which it is well defined by the bound. The
library's Hahn–Banach and Riesz theorems are for left `A`-linear functionals on left modules,
while `M_(r)(Ω; A)` is a right module and `T` right linear: they are applied to
`g ↦ conj ⟨T, f⟩` on the conjugates `g = f̄|_K`, which is left linear, and the measure
`∫ f̄ dμ` is conjugated back into `∫ dν f`, `ν_B = ±μ_B`
(`cliffordConj_cliffordMeasureIntegral`). Fubini's theorem is applied to the parts `μ_B^±` of the
Jordan decompositions; since `D(φ f) = 0` near `K`, the integrand `E(x − t) D(φ f)(t)` is
continuous with compact support on `K × ℝ^{n+1}`. Regularity at infinity is read as vanishing at
infinity (`IsFantappieIndicatrix`), and the pairing is stated in coordinates
(`fantappiePairing`). The properties of `F` and (22.1) are proved for every `A`-valued measure on
`K`, not only for the measure of `T`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff NNReal ENNReal

namespace CliffordAnalysis

/-! ### Conjugation and the `A`-valued integrals -/

section Conj

variable {n : ℕ}

/-- The componentwise integral against `c ν` is `c` times the integral against `ν`. -/
theorem cliffordMeasureIntegralReal_smul_measure {X : Type*} [MeasurableSpace X] (c : ℝ)
    (ν : SignedMeasure X) (f : X → EuclideanCliffordAlgebra n) :
    cliffordMeasureIntegralReal (c • ν) f = c • cliffordMeasureIntegralReal ν f := by
  rw [cliffordMeasureIntegralReal, cliffordMeasureIntegralReal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [VectorMeasure.integral_smul_vectorMeasure, smul_smul, smul_eq_mul]

/-- **`∫ dν f` through the conjugation**: `conj(∫ f̄ dμ) = ∫ dν f` for the `A`-valued measure
`ν_B = (−1)^{|B| + |B|(|B|−1)/2} μ_B`, when the components of `f̄` are `μ`-integrable. -/
theorem cliffordConj_cliffordMeasureIntegral {X : Type*} [MeasurableSpace X]
    {μ : Finset (Fin n) → SignedMeasure X} {f : X → EuclideanCliffordAlgebra n}
    (hf : CliffordIntegrable μ fun x => cliffordConj (f x)) :
    cliffordConj (cliffordMeasureIntegral μ fun x => cliffordConj (f x)) =
      cliffordMeasureIntegralRight
        (fun B => ((-1 : ℝ) ^ (B.card + B.card.choose 2)) • μ B) f := by
  rw [cliffordMeasureIntegral_eq_sum, cliffordMeasureIntegralRight_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [cliffordConj_mul,
    ← cliffordMeasureIntegralReal_comp_linearMap (fun A => hf A B) cliffordConj]
  simp only [cliffordConj_cliffordConj]
  rw [cliffordMeasureIntegralReal_smul_measure, euclideanCliffordBasis_eq_monomial,
    cliffordConj_euclideanCliffordMonomial, smul_mul_assoc, mul_smul_comm]

end Conj

/-! ### The sup norm of `C⁰(K;A)` as a real seminorm -/

section SupSeminorm

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X]

omit [CompactSpace X] in
theorem continuous_cliffordNormZero_apply (f : cliffordContinuousFunctions n X) :
    Continuous fun x => cliffordNormZero n ((f : X → EuclideanCliffordAlgebra n) x) := by
  have h : (fun x => cliffordNormZero n ((f : X → EuclideanCliffordAlgebra n) x)) = fun x =>
      Real.sqrt (2 ^ n * ∑ s, ((euclideanCliffordBasis n).repr
        ((f : X → EuclideanCliffordAlgebra n) x) s) ^ 2) := by
    funext x; rw [cliffordNormZero, cliffordInnerZero_self]
  rw [h]
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_finsetSum _ fun s _ => (f.2 s).pow 2))

theorem bddAbove_range_cliffordNormZero (f : cliffordContinuousFunctions n X) :
    BddAbove (range fun x => cliffordNormZero n ((f : X → EuclideanCliffordAlgebra n) x)) :=
  (isCompact_range (continuous_cliffordNormZero_apply f)).bddAbove

omit [CompactSpace X] in
theorem iSup_cliffordNormZero_nonneg (f : cliffordContinuousFunctions n X) :
    0 ≤ ⨆ x, cliffordNormZero n ((f : X → EuclideanCliffordAlgebra n) x) :=
  Real.iSup_nonneg fun _ => cliffordNormZero_nonneg _

/-- The value `sup_K |f(x)|₀`. -/
def cliffordSupValue (f : cliffordContinuousFunctions n X) : ℝ :=
  ⨆ x, cliffordNormZero n ((f : X → EuclideanCliffordAlgebra n) x)

theorem cliffordNormZero_le_cliffordSupValue (f : cliffordContinuousFunctions n X) (x : X) :
    cliffordNormZero n ((f : X → EuclideanCliffordAlgebra n) x) ≤ cliffordSupValue f :=
  le_ciSup (bddAbove_range_cliffordNormZero f) x

omit [CompactSpace X] in
theorem cliffordSupValue_nonneg (f : cliffordContinuousFunctions n X) :
    0 ≤ cliffordSupValue f :=
  iSup_cliffordNormZero_nonneg f

omit [CompactSpace X] in
theorem cliffordSupValue_zero : cliffordSupValue (0 : cliffordContinuousFunctions n X) = 0 := by
  refine le_antisymm (Real.iSup_le (fun x => ?_) le_rfl) (cliffordSupValue_nonneg 0)
  rw [Submodule.coe_zero, Pi.zero_apply, (cliffordNormZero_eq_zero_iff _).2 rfl]

theorem cliffordSupValue_add_le (f g : cliffordContinuousFunctions n X) :
    cliffordSupValue (f + g) ≤ cliffordSupValue f + cliffordSupValue g := by
  refine Real.iSup_le (fun x => ?_)
    (add_nonneg (cliffordSupValue_nonneg f) (cliffordSupValue_nonneg g))
  rw [Submodule.coe_add, Pi.add_apply]
  exact (cliffordNormZero_add_le _ _).trans (add_le_add
    (cliffordNormZero_le_cliffordSupValue f x) (cliffordNormZero_le_cliffordSupValue g x))

theorem cliffordSupValue_smul_le (r : ℝ) (f : cliffordContinuousFunctions n X) :
    cliffordSupValue (r • f) ≤ ‖r‖ * cliffordSupValue f := by
  refine Real.iSup_le (fun x => ?_) (mul_nonneg (norm_nonneg r) (cliffordSupValue_nonneg f))
  rw [Submodule.coe_smul_of_tower, Pi.smul_apply, cliffordNormZero_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (cliffordNormZero_le_cliffordSupValue f x) (abs_nonneg r)

variable (n X) in
/-- **The norm `‖f‖ = sup_K |f(x)|₀` of `C⁰(K;A)`** [BDS82, 3.1, p. 23], as a real seminorm. -/
def cliffordSupSeminorm : Seminorm ℝ (cliffordContinuousFunctions n X) :=
  Seminorm.ofSMulLE (𝕜 := ℝ) (E := cliffordContinuousFunctions n X) cliffordSupValue
    cliffordSupValue_zero cliffordSupValue_add_le
    cliffordSupValue_smul_le

theorem cliffordSupSeminorm_apply (f : cliffordContinuousFunctions n X) :
    cliffordSupSeminorm n X f = ⨆ x, cliffordNormZero n ((f : X → EuclideanCliffordAlgebra n) x) :=
  rfl

theorem cliffordNormZero_le_cliffordSupSeminorm (f : cliffordContinuousFunctions n X) (x : X) :
    cliffordNormZero n ((f : X → EuclideanCliffordAlgebra n) x) ≤ cliffordSupSeminorm n X f :=
  le_ciSup (bddAbove_range_cliffordNormZero f) x

/-- The real seminorm is the extended-real norm `cliffordSupNorm` of [BDS82, 3.1, p. 23]. -/
theorem ofReal_cliffordSupSeminorm_le (f : cliffordContinuousFunctions n X) :
    ENNReal.ofReal (cliffordSupSeminorm n X f) ≤
      cliffordSupNorm univ (f : X → EuclideanCliffordAlgebra n) := by
  by_cases h : cliffordSupNorm univ (f : X → EuclideanCliffordAlgebra n) = ⊤
  · rw [h]; exact le_top
  rw [← ENNReal.ofReal_toReal h]
  refine ENNReal.ofReal_le_ofReal (Real.iSup_le (fun x => ?_) ENNReal.toReal_nonneg)
  rw [← ENNReal.ofReal_le_iff_le_toReal h]
  exact le_iSup₂ (f := fun x (_ : x ∈ univ) =>
    ENNReal.ofReal (Real.sqrt (cliffordInnerZero n ((f : X → EuclideanCliffordAlgebra n) x)
      ((f : X → EuclideanCliffordAlgebra n) x)))) x (mem_univ x)

/-- `‖e_s f‖ ≤ (∑_t |e_t|₀) ‖f‖`, the hypothesis of the Hahn–Banach theorem
[BDS82, 2.10, p. 20]. -/
theorem cliffordSupSeminorm_monomial_smul_le (s : Finset (Fin n))
    (f : cliffordContinuousFunctions n X) :
    cliffordSupSeminorm n X (euclideanCliffordMonomial n s • f) ≤
      (∑ t, cliffordNormZero n (euclideanCliffordMonomial n t)) * cliffordSupSeminorm n X f := by
  refine Real.iSup_le (fun x => ?_) (mul_nonneg
    (Finset.sum_nonneg fun t _ => cliffordNormZero_nonneg _) (iSup_cliffordNormZero_nonneg f))
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine (cliffordNormZero_mul_le _ _).trans (mul_le_mul ?_
    (cliffordNormZero_le_cliffordSupSeminorm f x) (cliffordNormZero_nonneg _)
    (Finset.sum_nonneg fun t _ => cliffordNormZero_nonneg _))
  exact Finset.single_le_sum (f := fun t => cliffordNormZero n (euclideanCliffordMonomial n t))
    (fun t _ => cliffordNormZero_nonneg _) (Finset.mem_univ s)

end SupSeminorm

/-! ### The representation by an `A`-valued measure [BDS82, 22.2] -/

section Representation

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **A right `A`-linear functional bounded by `p_K` is `∫ dμ f` for an `A`-valued measure on
`K`** [BDS82, 22.2, pp. 169–170], for a family `S` of functions closed under sums and right
multiplication by constants, whose components are continuous on the compact `K`: if `T` is
additive and right `A`-linear on `S` with `|⟨T, f⟩|₀ ≤ C sup_K |f|₀`, there is an `A`-valued
measure `μ` on `K` with `⟨T, f⟩ = ∫ dμ(x) f(x)` for every `f ∈ S`. The source's Hahn–Banach and
Riesz theorems: `f ↦ conj ⟨T, f⟩` on the conjugates `f̄|_K` is left linear, extends to `C⁰(K;A)`
(`exists_cliffordLinear_extension`) and is there `∫ g dμ` (`exists_cliffordMeasureIntegral_eq`);
conjugating back turns `∫ f̄ dμ` into `∫ dν f`. -/
theorem exists_cliffordMeasureIntegralRight_eq_of_le {K : Set X} (hK : IsCompact K)
    {S : Set (X → EuclideanCliffordAlgebra n)} (hS0 : (fun _ => 0) ∈ S)
    (hSadd : ∀ f ∈ S, ∀ g ∈ S, (fun x => f x + g x) ∈ S)
    (hSmul : ∀ f ∈ S, ∀ a, (fun x => f x * a) ∈ S)
    (hScont : ∀ f ∈ S, ∀ A, ContinuousOn (fun x => (euclideanCliffordBasis n).repr (f x) A) K)
    {T : (X → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n}
    (hTadd : ∀ f ∈ S, ∀ g ∈ S, T (fun x => f x + g x) = T f + T g)
    (hTmul : ∀ f ∈ S, ∀ a, T (fun x => f x * a) = T f * a) {C : ℝ≥0}
    (hC : ∀ f ∈ S, ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f))) ≤
      C * cliffordSupNorm K f) :
    ∃ μ : Finset (Fin n) → SignedMeasure K, ∀ f ∈ S,
      T f = cliffordMeasureIntegralRight μ fun x : K => f x := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- functions of `S` which agree on `K` have the same value
  have hT0 : ∀ f ∈ S, (∀ x ∈ K, f x = 0) → T f = 0 := by
    intro f hf h0
    have h := hC f hf
    have hs : cliffordSupNorm K f = 0 :=
      le_antisymm (iSup₂_le fun x hx => by simp [h0 x hx, cliffordInnerZero]) bot_le
    rw [hs, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    exact (cliffordNormZero_eq_zero_iff _).1 (le_antisymm h (Real.sqrt_nonneg _))
  have hTeq : ∀ f ∈ S, ∀ g ∈ S, (∀ x ∈ K, f x = g x) → T f = T g := by
    intro f hf g hg hfg
    have hg' := hSmul g hg (-1)
    have h := hT0 _ (hSadd f hf _ hg') fun x hx => by
      rw [hfg x hx, mul_neg_one, add_neg_cancel]
    rwa [hTadd f hf _ hg', hTmul g hg, mul_neg_one, add_neg_eq_zero] at h
  -- the conjugates `f̄|_K`, `f ∈ S`, in `C⁰(K;A)`
  have hconj : ∀ f ∈ S, ∀ A, Continuous fun x : K =>
      (euclideanCliffordBasis n).repr (cliffordConj (f x)) A := by
    intro f hf A
    rw [show (fun x : K => (euclideanCliffordBasis n).repr (cliffordConj (f x)) A) = fun x : K =>
        ∑ D, (euclideanCliffordBasis n).repr (cliffordConj (euclideanCliffordBasis n D)) A *
          (euclideanCliffordBasis n).repr (f x) D from
      funext fun x => euclideanCliffordBasis_repr_linearMap_apply cliffordConj _ A]
    exact continuous_finsetSum _ fun D _ => continuous_const.mul
      ((hScont f hf D).comp_continuous continuous_subtype_val fun x => x.2)
  let Y : Submodule (EuclideanCliffordAlgebra n) (cliffordContinuousFunctions n K) :=
    { carrier := {g | ∃ f ∈ S, ∀ x : K,
        (g : K → EuclideanCliffordAlgebra n) x = cliffordConj (f x)}
      add_mem' := by
        rintro g h ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
        exact ⟨_, hSadd f₁ hf₁ f₂ hf₂, fun x => by
          rw [Submodule.coe_add, Pi.add_apply, h₁ x, h₂ x, map_add]⟩
      zero_mem' := ⟨_, hS0, fun x => by rw [Submodule.coe_zero, Pi.zero_apply, map_zero]⟩
      smul_mem' := by
        rintro a g ⟨f, hf, h⟩
        exact ⟨_, hSmul f hf (cliffordConj a), fun x => by
          rw [Submodule.coe_smul, Pi.smul_apply, h x, smul_eq_mul, cliffordConj_mul,
            cliffordConj_cliffordConj]⟩ }
  have hrep : ∀ (g : Y) (f : X → EuclideanCliffordAlgebra n), f ∈ S →
      (∀ x : K, ((g : cliffordContinuousFunctions n K) : K → EuclideanCliffordAlgebra n) x =
        cliffordConj (f x)) →
      T (Classical.choose g.2) = T f := by
    intro g f hf hgf
    obtain ⟨hcS, hc⟩ := Classical.choose_spec g.2
    refine hTeq _ hcS f hf fun x hx => ?_
    have h := (hc ⟨x, hx⟩).symm.trans (hgf ⟨x, hx⟩)
    rw [← cliffordConj_cliffordConj (Classical.choose g.2 x), h, cliffordConj_cliffordConj]
  let T' : Y →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n :=
    { toFun := fun g => cliffordConj (T (Classical.choose g.2))
      map_add' := fun g h => by
        obtain ⟨hgS, hg⟩ := Classical.choose_spec g.2
        obtain ⟨hhS, hh⟩ := Classical.choose_spec h.2
        rw [hrep (g + h) _ (hSadd _ hgS _ hhS) fun x => by
          rw [Submodule.coe_add, Submodule.coe_add, Pi.add_apply, hg x, hh x, map_add],
          hTadd _ hgS _ hhS, map_add]
      map_smul' := fun a g => by
        obtain ⟨hgS, hg⟩ := Classical.choose_spec g.2
        rw [hrep (a • g) _ (hSmul _ hgS (cliffordConj a)) fun x => by
          rw [Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply, hg x, smul_eq_mul,
            cliffordConj_mul, cliffordConj_cliffordConj],
          hTmul _ hgS, cliffordConj_mul, cliffordConj_cliffordConj, RingHom.id_apply,
          smul_eq_mul] }
  have hT'apply : ∀ (g : Y) (f : X → EuclideanCliffordAlgebra n), f ∈ S →
      (∀ x : K, ((g : cliffordContinuousFunctions n K) : K → EuclideanCliffordAlgebra n) x =
        cliffordConj (f x)) → T' g = cliffordConj (T f) := fun g f hf hgf =>
    congrArg cliffordConj (hrep g f hf hgf)
  -- the bound of `T'` by the sup norm
  have hT'bound : ∀ g : Y, cliffordInnerZero n (T' g) (T' g) ≤
      ((C : ℝ) * cliffordSupSeminorm n K g) ^ 2 := by
    intro g
    obtain ⟨hgS, hg⟩ := Classical.choose_spec g.2
    set f := Classical.choose g.2
    have hsup : cliffordSupNorm K f ≤ ENNReal.ofReal (cliffordSupSeminorm n K g) :=
      iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (by
        have h := cliffordNormZero_le_cliffordSupSeminorm (g : cliffordContinuousFunctions n K)
          ⟨x, hx⟩
        rwa [hg ⟨x, hx⟩, cliffordNormZero, cliffordInnerZero_cliffordConj] at h)
    have h := (hC f hgS).trans (mul_le_mul' le_rfl hsup)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (apply_nonneg _ _))] at h
    show cliffordInnerZero n (cliffordConj (T f)) (cliffordConj (T f)) ≤ _
    rw [cliffordInnerZero_cliffordConj, ← Real.sq_sqrt (cliffordInnerZero_self_nonneg (T f))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  -- the Hahn–Banach extension and its Riesz measure
  obtain ⟨T'', hT''Y, C', hC'⟩ := exists_cliffordLinear_extension Y T' (cliffordSupSeminorm n K)
    C.coe_nonneg (cliffordSupSeminorm_monomial_smul_le (n := n) (X := K)) hT'bound
  have hbdd : IsBoundedCliffordContinuousFunctional n K T'' := by
    refine ⟨(|C'|).toNNReal, fun g => ?_⟩
    have h1 : Real.sqrt (cliffordInnerZero n (T'' g) (T'' g)) ≤
        |C'| * cliffordSupSeminorm n K g := by
      refine (Real.sqrt_le_sqrt (hC' g)).trans_eq ?_
      rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (apply_nonneg _ _)]
    calc ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T'' g) (T'' g)))
        ≤ ENNReal.ofReal (|C'| * cliffordSupSeminorm n K g) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal |C'| * ENNReal.ofReal (cliffordSupSeminorm n K g) :=
          ENNReal.ofReal_mul (abs_nonneg _)
      _ ≤ _ := mul_le_mul' (le_of_eq rfl) (ofReal_cliffordSupSeminorm_le g)
  obtain ⟨μ, hμ⟩ := exists_cliffordMeasureIntegral_eq hbdd
  refine ⟨fun B => ((-1 : ℝ) ^ (B.card + B.card.choose 2)) • μ B, fun f hf => ?_⟩
  let g : cliffordContinuousFunctions n K :=
    ⟨fun x : K => cliffordConj (f x), hconj f hf⟩
  have hgY : g ∈ Y := ⟨f, hf, fun x => rfl⟩
  have h1 := hT'apply ⟨g, hgY⟩ f hf fun x => rfl
  rw [← hT''Y, (hμ g).2] at h1
  rw [← cliffordConj_cliffordConj (T f), ← h1]
  exact cliffordConj_cliffordMeasureIntegral (hμ g).1

end Representation

/-! ### Signed measures through their Jordan decomposition -/

section Jordan

variable {n : ℕ}

/-- `𝔈⁻¹ v = ∑_A v_A e_A`. -/
theorem euclideanCliffordCoordinateEquiv_symm_apply_eq_sum (v : EuclideanCliffordCoordinates n) :
    (euclideanCliffordCoordinateEquiv n).symm v = ∑ A, v A • euclideanCliffordBasis n A := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  funext D
  simp [euclideanCliffordCoordinateEquiv, Pi.single_apply]

/-- The coordinates of a Bochner integral in `EuclideanCliffordCoordinates n`. -/
theorem integral_cliffordCoordinates_apply {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {g : Y → EuclideanCliffordCoordinates n} (hg : Integrable g ν) (A : Finset (Fin n)) :
    (∫ y, g y ∂ν) A = ∫ y, g y A ∂ν :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) A).integral_comp_comm
    hg).symm

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A function with continuous coordinates on a compact space is integrable for every finite
measure. -/
theorem integrable_of_continuous_of_compactSpace {E : Type*} [NormedAddCommGroup E]
    (ν : Measure X) [IsFiniteMeasure ν] {g : X → E} (hg : Continuous g) : Integrable g ν :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The componentwise integral through the Jordan decomposition** `ν = ν⁺ − ν⁻`: for `h` with
continuous coordinates on a compact space,
`∑_A (∫ h_A dν) e_A = 𝔈⁻¹(∫ 𝔈 h dν⁺ − ∫ 𝔈 h dν⁻)`, each component being `ν`-integrable. -/
theorem cliffordMeasureIntegralReal_eq_jordan (ν : SignedMeasure X)
    {h : X → EuclideanCliffordAlgebra n}
    (hh : Continuous fun x => euclideanCliffordCoordinateEquiv n (h x)) :
    (∀ A, ν.Integrable fun x => (euclideanCliffordBasis n).repr (h x) A) ∧
    cliffordMeasureIntegralReal ν h = (euclideanCliffordCoordinateEquiv n).symm
      (∫ x, euclideanCliffordCoordinateEquiv n (h x) ∂ν.toJordanDecomposition.posPart -
        ∫ x, euclideanCliffordCoordinateEquiv n (h x) ∂ν.toJordanDecomposition.negPart) := by
  have hc : ∀ A, Continuous fun x => (euclideanCliffordBasis n).repr (h x) A :=
    fun A => (continuous_apply A).comp hh
  refine ⟨fun A => (signedMeasure_integrable_and_integral_eq ν ⟨_, hc A⟩).1, ?_⟩
  rw [euclideanCliffordCoordinateEquiv_symm_apply_eq_sum, cliffordMeasureIntegralReal]
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  have hJ := (signedMeasure_integrable_and_integral_eq ν ⟨_, hc A⟩).2
  simp only [ContinuousMap.coe_mk] at hJ
  rw [hJ, Pi.sub_apply,
    integral_cliffordCoordinates_apply (integrable_of_continuous_of_compactSpace _ hh),
    integral_cliffordCoordinates_apply (integrable_of_continuous_of_compactSpace _ hh)]
  rfl

/-- `∫ dμ h` is `μ`-integrable for `h` with continuous coordinates on a compact space. -/
theorem cliffordIntegrable_of_continuous (μ : Finset (Fin n) → SignedMeasure X)
    {h : X → EuclideanCliffordAlgebra n}
    (hh : Continuous fun x => euclideanCliffordCoordinateEquiv n (h x)) :
    CliffordIntegrable μ h :=
  fun A B => (cliffordMeasureIntegralReal_eq_jordan (μ B) hh).1 A

/-- **`∫ dμ h` in coordinates**: `𝔈(∫ dμ h) = ∑_B e_B (∫ 𝔈 h dμ_B⁺ − ∫ 𝔈 h dμ_B⁻)`, the left
multiplication by `e_B` read in coordinates. -/
theorem cliffordCoordinates_cliffordMeasureIntegralRight_eq (μ : Finset (Fin n) → SignedMeasure X)
    {h : X → EuclideanCliffordAlgebra n}
    (hh : Continuous fun x => euclideanCliffordCoordinateEquiv n (h x)) :
    euclideanCliffordCoordinateEquiv n (cliffordMeasureIntegralRight μ h) =
      ∑ B, cliffordMulCoord n (euclideanCliffordCoordinateEquiv n (euclideanCliffordBasis n B))
        (∫ x, euclideanCliffordCoordinateEquiv n (h x) ∂(μ B).toJordanDecomposition.posPart -
          ∫ x, euclideanCliffordCoordinateEquiv n (h x) ∂(μ B).toJordanDecomposition.negPart) := by
  rw [cliffordMeasureIntegralRight_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [(cliffordMeasureIntegralReal_eq_jordan (μ B) hh).2, ← cliffordMulCoord_apply,
    LinearEquiv.apply_symm_apply]

/-- `∫ dμ (h₁ + ⋯ + h_k) = ∑ᵢ ∫ dμ hᵢ` for functions with continuous coordinates. -/
theorem cliffordMeasureIntegralRight_finset_sum {ι : Type*} (s : Finset ι)
    (μ : Finset (Fin n) → SignedMeasure X) {h : ι → X → EuclideanCliffordAlgebra n}
    (hh : ∀ i, Continuous fun x => euclideanCliffordCoordinateEquiv n (h i x)) :
    cliffordMeasureIntegralRight μ (fun x => ∑ i ∈ s, h i x) =
      ∑ i ∈ s, cliffordMeasureIntegralRight μ (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [cliffordMeasureIntegralRight]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [cliffordMeasureIntegralRight_add (cliffordIntegrable_of_continuous μ (hh a))
      (cliffordIntegrable_of_continuous μ (by
        simp only [map_sum]
        exact continuous_finsetSum _ fun i _ => hh i)), ih]

end Jordan

/-! ### The Cauchy transform of a measure on a compact set [BDS82, 22.2] -/

section Indicatrix

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝒢" => cliffordCoordinates (fundamentalSolution (n + 1))

/-- **The indicatrix of Fantappiè of an `A`-valued measure** [BDS82, 22.2, p. 170]: for `μ` on
the compact `K`, `F(t) = ∫ dμ(x) E(x − t)`, which is `−μ ⋆ E`
(`measureIndicatrix_eq_neg_cliffordMeasureIntegralRight`). -/
def measureIndicatrix (K : Set 𝕏) (μ : Finset (Fin (n + 1)) → SignedMeasure K) (t : 𝕏) : 𝔸 :=
  cliffordMeasureIntegralRight μ fun x : K => fundamentalSolution (n + 1) ((x : 𝕏) - t)

/-- `∫ dμ (−h) = −∫ dμ h`. -/
theorem cliffordMeasureIntegralRight_neg {X : Type*} [MeasurableSpace X]
    (μ : Finset (Fin (n + 1)) → SignedMeasure X) (h : X → 𝔸) :
    cliffordMeasureIntegralRight μ (fun x => -h x) = -cliffordMeasureIntegralRight μ h := by
  simp only [cliffordMeasureIntegralRight, map_neg, Finsupp.coe_neg, Pi.neg_apply,
    VectorMeasure.integral_fun_neg, neg_smul, Finset.sum_neg_distrib]

/-- **`F = −μ ⋆ E`** [BDS82, 22.2, p. 170]: `∫ dμ(x) E(x − t) = −∫ dμ(x) E(t − x)`, `E` being
odd. -/
theorem measureIndicatrix_eq_neg_cliffordMeasureIntegralRight (K : Set 𝕏)
    (μ : Finset (Fin (n + 1)) → SignedMeasure K) (t : 𝕏) :
    measureIndicatrix K μ t =
      -cliffordMeasureIntegralRight μ fun x : K => fundamentalSolution (n + 1) (t - x) := by
  rw [← cliffordMeasureIntegralRight_neg, measureIndicatrix]
  simp_rw [fundamentalSolution_sub_comm _ t]

/-- `E` is continuous off the origin, in coordinates. -/
theorem continuousOn_cliffordCoordinates_fundamentalSolution : ContinuousOn 𝒢 {0}ᶜ :=
  fun _ hz => (contDiffAt_cliffordCoordinates_fundamentalSolution hz).continuousAt
    |>.continuousWithinAt

/-- A function continuous off the origin is bounded on every annulus `δ ≤ |z| ≤ R`, `δ > 0`. -/
theorem exists_bound_of_continuousOn_compl_zero {E : Type*} [NormedAddCommGroup E] {g : 𝕏 → E}
    (hg : ContinuousOn g {0}ᶜ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ M, ∀ z : 𝕏, δ ≤ ‖z‖ → ‖z‖ ≤ R → ‖g z‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : 𝕏) R).diff (isOpen_ball (x := 0) (ε := δ)))
    |>.exists_bound_of_continuousOn (hg.mono fun z hz (h0 : z = 0) => by
      subst h0; exact hz.2 (mem_ball_self hδ))
  refine ⟨M, fun z hz hzR => hM z ⟨?_, ?_⟩⟩
  · rwa [mem_closedBall, dist_zero_right]
  · rw [mem_ball, dist_zero_right, not_lt]; exact hz

/-- Points near `t₀ ∉ K` stay away from the closed `K`: `δ ≤ |x − t|` for `x ∈ K`,
`|t − t₀| < δ`. -/
theorem exists_forall_le_norm_sub {K : Set 𝕏} (hK : IsClosed K) {t₀ : 𝕏} (ht₀ : t₀ ∉ K) :
    ∃ δ > 0, ∀ x ∈ K, ∀ t ∈ ball t₀ δ, δ ≤ ‖x - t‖ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl t₀ ht₀
  refine ⟨ε / 2, half_pos hε, fun x hx t ht => ?_⟩
  have h1 : ε ≤ dist x t₀ := not_lt.1 fun h => hball (mem_ball.2 h) hx
  have h2 := mem_ball.1 ht
  rw [← dist_eq_norm]
  linarith [dist_triangle x t t₀]

/-- Near `t₀ ∉ K`, `x − t` ranges over an annulus `δ ≤ |x − t| ≤ R` for `x ∈ K`. -/
theorem exists_annulus_of_notMem {K : Set 𝕏} (hK : IsCompact K) {t₀ : 𝕏} (ht₀ : t₀ ∉ K) :
    ∃ δ > 0, ∃ R, ∀ x ∈ K, ∀ t ∈ ball t₀ δ, δ ≤ ‖x - t‖ ∧ ‖x - t‖ ≤ R := by
  obtain ⟨δ, hδ, hfar⟩ := exists_forall_le_norm_sub hK.isClosed ht₀
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨δ, hδ, R₀ + (‖t₀‖ + δ), fun x hx t ht => ⟨hfar x hx t ht, ?_⟩⟩
  have hx' : ‖x‖ ≤ R₀ := by simpa using hR₀ hx
  have ht' : ‖t‖ ≤ ‖t₀‖ + δ := by
    have := mem_ball.1 ht
    rw [dist_eq_norm] at this
    linarith [norm_le_norm_add_norm_sub' t t₀]
  exact (norm_sub_le _ _).trans (add_le_add hx' ht')

/-- The derivative of `t ↦ E(x − t)` at `t ≠ x`, in coordinates. -/
theorem hasFDerivAt_cliffordCoordinates_fundamentalSolution_sub {x t : 𝕏} (hxt : x - t ≠ 0) :
    HasFDerivAt (fun s => 𝒢 (x - s))
      ((fderiv ℝ 𝒢 (x - t)).comp (-ContinuousLinearMap.id ℝ 𝕏)) t :=
  ((contDiffAt_cliffordCoordinates_fundamentalSolution hxt).differentiableAt
    (by simp)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_sub x)

section FiniteMeasure

/-- **Differentiation under the integral**: for a finite measure `ν` on the compact `K` and
`t₀ ∉ K`, `t ↦ ∫ E(x − t) dν(x)` has the derivative `∫ dE(x − t₀) ∘ (−id) dν(x)` at `t₀`. -/
theorem hasFDerivAt_integral_fundamentalSolution_sub {K : Set 𝕏} (ν : Measure K)
    [IsFiniteMeasure ν] (hK : IsCompact K) {t₀ : 𝕏} (ht₀ : t₀ ∉ K) :
    HasFDerivAt (fun t => ∫ x, 𝒢 ((x : 𝕏) - t) ∂ν)
      (∫ x, (fderiv ℝ 𝒢 ((x : 𝕏) - t₀)).comp (-ContinuousLinearMap.id ℝ 𝕏) ∂ν) t₀ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨δ, hδ, R, hann⟩ := exists_annulus_of_notMem hK ht₀
  have hne : ∀ x : K, ∀ t ∈ ball t₀ δ, (x : 𝕏) - t ≠ 0 := fun x t ht h =>
    (hann x x.2 t ht).1.not_gt (by rwa [h, norm_zero])
  obtain ⟨M, hM⟩ := exists_bound_of_continuousOn_compl_zero
    continuousOn_fderiv_cliffordCoordinates_fundamentalSolution hδ R
  have hcont : ∀ t ∈ ball t₀ δ, Continuous fun x : K => 𝒢 ((x : 𝕏) - t) := fun t ht =>
    continuousOn_cliffordCoordinates_fundamentalSolution.comp_continuous
      (continuous_subtype_val.sub continuous_const) fun x => hne x t ht
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun t (x : K) => 𝒢 ((x : 𝕏) - t))
    (F' := fun t (x : K) => (fderiv ℝ 𝒢 ((x : 𝕏) - t)).comp (-ContinuousLinearMap.id ℝ 𝕏))
    (ball_mem_nhds t₀ hδ)
    (bound := fun _ => M * ‖-ContinuousLinearMap.id ℝ 𝕏‖) ?_ ?_ ?_ ?_
    (integrable_const (μ := ν) _) ?_
  · filter_upwards [ball_mem_nhds t₀ hδ] with t ht
    exact (hcont t ht).aestronglyMeasurable
  · exact integrable_of_continuous_of_compactSpace ν (hcont t₀ (mem_ball_self hδ))
  · exact ((continuousOn_fderiv_cliffordCoordinates_fundamentalSolution.comp_continuous
      (continuous_subtype_val.sub continuous_const) fun x => hne x t₀ (mem_ball_self hδ)).clm_comp
        continuous_const).aestronglyMeasurable
  · refine Eventually.of_forall fun x t ht => (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hM _ (hann x x.2 t ht).1 (hann x x.2 t ht).2)
      (norm_nonneg _)
  · exact Eventually.of_forall fun x t ht =>
      hasFDerivAt_cliffordCoordinates_fundamentalSolution_sub (hne x t ht)

/-- The derivative `t ↦ ∫ dE(x − t) ∘ (−id) dν(x)` is continuous off `K`. -/
theorem continuousOn_integral_fderiv_fundamentalSolution_sub {K : Set 𝕏} (ν : Measure K)
    [IsFiniteMeasure ν] (hK : IsCompact K) :
    ContinuousOn (fun t => ∫ x, (fderiv ℝ 𝒢 ((x : 𝕏) - t)).comp
      (-ContinuousLinearMap.id ℝ 𝕏) ∂ν) Kᶜ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro t₀ ht₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨δ, hδ, R, hann⟩ := exists_annulus_of_notMem hK ht₀
  have hne : ∀ x : K, ∀ t ∈ ball t₀ δ, (x : 𝕏) - t ≠ 0 := fun x t ht h =>
    (hann x x.2 t ht).1.not_gt (by rwa [h, norm_zero])
  obtain ⟨M, hM⟩ := exists_bound_of_continuousOn_compl_zero
    continuousOn_fderiv_cliffordCoordinates_fundamentalSolution hδ R
  refine continuousAt_of_dominated (bound := fun _ => M * ‖-ContinuousLinearMap.id ℝ 𝕏‖) ?_ ?_
    (integrable_const (μ := ν) _) ?_
  · filter_upwards [ball_mem_nhds t₀ hδ] with t ht
    exact ((continuousOn_fderiv_cliffordCoordinates_fundamentalSolution.comp_continuous
      (continuous_subtype_val.sub continuous_const) fun x => hne x t ht).clm_comp
        continuous_const).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds t₀ hδ] with t ht
    refine Eventually.of_forall fun x => (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hM _ (hann x x.2 t ht).1 (hann x x.2 t ht).2)
      (norm_nonneg _)
  · refine Eventually.of_forall fun x => ContinuousAt.clm_comp ?_ continuousAt_const
    exact (continuousOn_fderiv_cliffordCoordinates_fundamentalSolution.continuousAt
      (isOpen_compl_singleton.mem_nhds (hne x t₀ (mem_ball_self hδ)))).comp
        (continuousAt_const.sub continuousAt_id)

/-- `t ↦ ∫ E(x − t) dν(x)` is of class `C¹` off `K`. -/
theorem contDiffOn_integral_fundamentalSolution_sub {K : Set 𝕏} (ν : Measure K)
    [IsFiniteMeasure ν] (hK : IsCompact K) :
    ContDiffOn ℝ 1 (fun t => ∫ x, 𝒢 ((x : 𝕏) - t) ∂ν) Kᶜ := by
  have hKo := hK.isClosed.isOpen_compl
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen hKo]
  refine ⟨fun t ht => (hasFDerivAt_integral_fundamentalSolution_sub ν hK ht).differentiableAt
    |>.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_integral_fderiv_fundamentalSolution_sub ν hK).congr fun t ht =>
    (hasFDerivAt_integral_fundamentalSolution_sub ν hK ht).fderiv

/-- **`∫ E(x − t) dν(x) → 0` at infinity**, `n + 1 ≥ 2`. -/
theorem tendsto_integral_fundamentalSolution_sub_cocompact {K : Set 𝕏} (ν : Measure K)
    [IsFiniteMeasure ν] (hn : 2 ≤ n + 1) (hK : IsCompact K) :
    Tendsto (fun t => ∫ x, 𝒢 ((x : 𝕏) - t) ∂ν) (cocompact 𝕏) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : 0 ≤ ν.real univ := measureReal_nonneg
  set ε' := ε / (ν.real univ + 1) with hε'
  have hε'pos : 0 < ε' := div_pos hε (by linarith)
  obtain ⟨C, hC, hCε⟩ := mem_cocompact.1
    ((tendsto_cliffordCoordinates_fundamentalSolution_cocompact hn).eventually
      (Metric.ball_mem_nhds 0 hε'pos))
  have hC' : IsCompact ((fun p : 𝕏 × 𝕏 => p.1 - p.2) '' (K ×ˢ C)) :=
    (hK.prod hC).image (continuous_fst.sub continuous_snd)
  filter_upwards [hC'.compl_mem_cocompact] with t ht
  rw [dist_zero_right]
  have hbound : ∀ x : K, ‖𝒢 ((x : 𝕏) - t)‖ ≤ ε' := by
    intro x
    have hxC : (x : 𝕏) - t ∈ Cᶜ := fun h => ht ⟨((x : 𝕏), (x : 𝕏) - t), ⟨x.2, h⟩, by simp⟩
    have := hCε hxC
    simp only [mem_ofPred_eq, dist_zero_right] at this
    exact this.le
  calc ‖∫ x, 𝒢 ((x : 𝕏) - t) ∂ν‖ ≤ ε' * ν.real univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall hbound)
    _ < ε := by
        rw [hε', div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

end FiniteMeasure

end Indicatrix

/-! ### The indicatrix is right monogenic off `K` and vanishes at infinity [BDS82, 22.2] -/

section IndicatrixProperties

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝒢" => cliffordCoordinates (fundamentalSolution (n + 1))

/-- `x ↦ E(x − t)` has continuous coordinates on `K ∌ t`. -/
theorem continuous_fundamentalSolution_sub_of_notMem {K : Set 𝕏} {t : 𝕏} (ht : t ∉ K) :
    Continuous fun x : K => 𝔈 (fundamentalSolution (n + 1) ((x : 𝕏) - t)) :=
  continuousOn_cliffordCoordinates_fundamentalSolution.comp_continuous
    (continuous_subtype_val.sub continuous_const) fun x h =>
      ht (by rw [mem_singleton_iff, sub_eq_zero] at h; exact h ▸ x.2)

/-- **`F` in coordinates off `K`**: `𝔈 F(t) = ∑_B e_B (∫ E(x − t) dμ_B⁺ − ∫ E(x − t) dμ_B⁻)`. -/
theorem cliffordCoordinates_measureIndicatrix_eqOn {K : Set 𝕏} (hK : IsCompact K)
    (μ : Finset (Fin (n + 1)) → SignedMeasure K) :
    EqOn (cliffordCoordinates (measureIndicatrix K μ))
      (fun t => ∑ B, 𝕄 (𝔈 (euclideanCliffordBasis (n + 1) B))
        (∫ x, 𝒢 ((x : 𝕏) - t) ∂(μ B).toJordanDecomposition.posPart -
          ∫ x, 𝒢 ((x : 𝕏) - t) ∂(μ B).toJordanDecomposition.negPart)) Kᶜ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro t ht
  rw [cliffordCoordinates_apply, measureIndicatrix]
  exact cliffordCoordinates_cliffordMeasureIntegralRight_eq μ
    (continuous_fundamentalSolution_sub_of_notMem ht)

/-- **The derivatives of `F`** off `K`: `∂ᵢ F(t) = ∫ dμ(x) ∂_{tᵢ} E(x − t)`. -/
theorem smoothPartial_measureIndicatrix {K : Set 𝕏} (hK : IsCompact K)
    (μ : Finset (Fin (n + 1)) → SignedMeasure K) {t : 𝕏} (ht : t ∉ K) (i : Fin (n + 1)) :
    smoothPartial i (measureIndicatrix K μ) t = cliffordMeasureIntegralRight μ fun x : K =>
      smoothPartial i (fun s => fundamentalSolution (n + 1) ((x : 𝕏) - s)) t := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hKo := hK.isClosed.isOpen_compl
  have hxt : ∀ x : K, t ≠ (x : 𝕏) := fun x h => ht (h ▸ x.2)
  have hne : ∀ x : K, (x : 𝕏) - t ≠ 0 := fun x h => hxt x (sub_eq_zero.1 h).symm
  have hcoord : ∀ x : K, 𝔈 (smoothPartial i (fun s => fundamentalSolution (n + 1) ((x : 𝕏) - s)) t)
      = (fderiv ℝ 𝒢 ((x : 𝕏) - t)).comp (-ContinuousLinearMap.id ℝ 𝕏)
          (standardBasisVector i) := by
    intro x
    rw [← cliffordCoordinates_apply,
      cliffordCoordinates_smoothPartial_fundamentalSolution_sub (hxt x) i]
    simp
  have hcF' : Continuous fun x : K =>
      (fderiv ℝ 𝒢 ((x : 𝕏) - t)).comp (-ContinuousLinearMap.id ℝ 𝕏) :=
    (continuousOn_fderiv_cliffordCoordinates_fundamentalSolution.comp_continuous
      (continuous_subtype_val.sub continuous_const) hne).clm_comp continuous_const
  have hc : Continuous fun x : K =>
      𝔈 (smoothPartial i (fun s => fundamentalSolution (n + 1) ((x : 𝕏) - s)) t) := by
    simp_rw [hcoord]
    exact hcF'.clm_apply continuous_const
  have hΦ : HasFDerivAt (fun t => ∑ B, 𝕄 (𝔈 (euclideanCliffordBasis (n + 1) B))
      (∫ x, 𝒢 ((x : 𝕏) - t) ∂(μ B).toJordanDecomposition.posPart -
        ∫ x, 𝒢 ((x : 𝕏) - t) ∂(μ B).toJordanDecomposition.negPart)) _ t :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun B _ =>
    (𝕄 (𝔈 (euclideanCliffordBasis (n + 1) B))).hasFDerivAt.comp t
      ((hasFDerivAt_integral_fundamentalSolution_sub (μ B).toJordanDecomposition.posPart hK ht).sub
        (hasFDerivAt_integral_fundamentalSolution_sub (μ B).toJordanDecomposition.negPart hK ht))
  have hF := hΦ.congr_of_eventuallyEq
    (eventuallyEq_of_mem (hKo.mem_nhds ht) (cliffordCoordinates_measureIndicatrix_eqOn hK μ))
  apply (euclideanCliffordCoordinateEquiv (n + 1)).injective
  rw [← cliffordCoordinates_apply,
    cliffordCoordinates_smoothPartial_apply i _ t hF.differentiableAt,
    hF.fderiv, cliffordCoordinates_cliffordMeasureIntegralRight_eq μ hc]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    sub_apply]
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 1
  rw [ContinuousLinearMap.integral_apply (integrable_of_continuous_of_compactSpace _ hcF'),
    ContinuousLinearMap.integral_apply (integrable_of_continuous_of_compactSpace _ hcF')]
  simp_rw [hcoord]

/-- **`F` is right monogenic off `K`** [BDS82, 22.2, p. 170]: `(F D)(t) = ∫ dμ(x) (E(x − ·) D)(t)
= 0` for `t ∉ K`. -/
theorem smoothRightDirac_measureIndicatrix {K : Set 𝕏} (hK : IsCompact K)
    (μ : Finset (Fin (n + 1)) → SignedMeasure K) {t : 𝕏} (ht : t ∉ K) :
    smoothRightDirac (measureIndicatrix K μ) t = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hxt : ∀ x : K, t ≠ (x : 𝕏) := fun x h => ht (h ▸ x.2)
  have hc : ∀ i : Fin (n + 1), Continuous fun x : K =>
      𝔈 (smoothPartial i (fun s => fundamentalSolution (n + 1) ((x : 𝕏) - s)) t) := by
    intro i
    have h : (fun x : K =>
        𝔈 (smoothPartial i (fun s => fundamentalSolution (n + 1) ((x : 𝕏) - s)) t)) =
        fun x : K => -fderiv ℝ 𝒢 ((x : 𝕏) - t) (standardBasisVector i) := by
      funext x
      rw [← cliffordCoordinates_apply,
        cliffordCoordinates_smoothPartial_fundamentalSolution_sub (hxt x) i]
    rw [h]
    exact ((continuousOn_fderiv_cliffordCoordinates_fundamentalSolution.comp_continuous
      (continuous_subtype_val.sub continuous_const) fun x h =>
        hxt x (sub_eq_zero.1 h).symm).clm_apply continuous_const).neg
  have hci : ∀ i : Fin (n + 1), Continuous fun x : K =>
      𝔈 (smoothPartial i (fun s => fundamentalSolution (n + 1) ((x : 𝕏) - s)) t *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i)) := by
    intro i
    simp_rw [← cliffordMulCoord_apply]
    exact ((cliffordMulCoord (n + 1)).continuous.comp (hc i)).clm_apply continuous_const
  simp only [smoothRightDirac]
  simp_rw [smoothPartial_measureIndicatrix hK μ ht]
  rw [Finset.sum_congr rfl fun i _ => (cliffordMeasureIntegralRight_mul_right
      (cliffordIntegrable_of_continuous μ (hc i)) _).symm,
    ← cliffordMeasureIntegralRight_finset_sum _ μ hci]
  have h0 : (fun x : K => ∑ i : Fin (n + 1),
      smoothPartial i (fun s => fundamentalSolution (n + 1) ((x : 𝕏) - s)) t *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i)) =
      fun _ => 0 :=
    funext fun x => smoothRightDirac_fundamentalSolution_sub (hxt x)
  rw [h0]
  simp [cliffordMeasureIntegralRight]

/-- **The indicatrix of a measure is an indicatrix off `K`** [BDS82, 22.2, p. 170]:
`F = −μ ⋆ E` is of class `C¹` and right monogenic off `K` and vanishes at infinity, the source's
`F_j ∈ M̃_(1)(ℝ^{m+1} ∖ K_j; A)` with regularity at infinity read as vanishing at infinity,
`n + 1 ≥ 2`. -/
theorem isFantappieIndicatrix_measureIndicatrix (hn : 2 ≤ n + 1) {K : Set 𝕏} (hK : IsCompact K)
    (μ : Finset (Fin (n + 1)) → SignedMeasure K) :
    IsFantappieIndicatrix K (measureIndicatrix K μ) := by
  have hEq := cliffordCoordinates_measureIndicatrix_eqOn hK μ
  refine ⟨?_, fun t ht => smoothRightDirac_measureIndicatrix hK μ ht, ?_⟩
  · refine ContDiffOn.congr ?_ hEq
    exact ContDiffOn.sum fun B _ => (𝕄 (𝔈 (euclideanCliffordBasis (n + 1) B))).contDiff
      |>.comp_contDiffOn ((contDiffOn_integral_fundamentalSolution_sub _ hK).sub
        (contDiffOn_integral_fundamentalSolution_sub _ hK))
  · have hΦ := tendsto_finsetSum (Finset.univ : Finset (Finset (Fin (n + 1)))) fun B _ =>
      ((𝕄 (𝔈 (euclideanCliffordBasis (n + 1) B))).continuous.tendsto _).comp
        ((tendsto_integral_fundamentalSolution_sub_cocompact
          (μ B).toJordanDecomposition.posPart hn hK).sub
          (tendsto_integral_fundamentalSolution_sub_cocompact
            (μ B).toJordanDecomposition.negPart hn hK))
    simp only [sub_zero, map_zero, Finset.sum_const_zero] at hΦ
    exact hΦ.congr' (eventuallyEq_of_mem hK.compl_mem_cocompact hEq).symm

end IndicatrixProperties

/-! ### The formula (22.1) [BDS82, 22.2–22.3] -/

section Pairing

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝒢" => cliffordCoordinates (fundamentalSolution (n + 1))

/-- **The formula (22.1)** [BDS82, 22.2–22.3, pp. 169–170]: for an `A`-valued measure `μ` on the
compact `K`, `φ ∈ Φ(K)` and `f` monogenic of class `C¹` in `Ω`,
`∫ dμ(x) f(x) = ∫ F(t) D(φ f)(t) dt` with `F = −μ ⋆ E` the indicatrix of `μ`, in coordinates.
As in the source: the representation formula `f(x) = ∫ E(x − t) D(φ f)(t) dt` on `K`
[BDS82, 17.12, p. 148] and Fubini's theorem on `K × ℝ^{n+1}`, for each part of the Jordan
decompositions of the `μ_B`; `D(φ f) = 0` near `K`, so the integrand `E(x − t) D(φ f)(t)` is
continuous with compact support. -/
theorem cliffordCoordinates_cliffordMeasureIntegralRight_eq_fantappiePairing
    {K Ω : Set 𝕏} (hK : IsCompact K) (hΩ : IsOpen Ω) (μ : Finset (Fin (n + 1)) → SignedMeasure K)
    {f : 𝕏 → 𝔸} (hf : CliffordContDiffOn 1 f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : 𝕏 → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) :
    𝔈 (cliffordMeasureIntegralRight μ fun x : K => f x) =
      fantappiePairing (measureIndicatrix K μ) φ f := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hφ' := hφ
  obtain ⟨hφs, hφc, hφΩ, V, hV, hKV, hφV⟩ := hφ
  have hKΩ : K ⊆ Ω := fun x hx => mem_of_tsupport_subset_of_eq_one hφΩ (hφV x (hKV hx))
  obtain ⟨g, hgdef⟩ : ∃ g : 𝕏 → 𝔸, g = smoothDirac fun z => φ z • f z := ⟨_, rfl⟩
  have hg0 : ∀ t ∈ V, g t = 0 := fun t ht => by
    rw [hgdef, smoothDirac_smul_eq_of_eqOn_one hV hφV ht,
      hDf t (mem_of_tsupport_subset_of_eq_one hφΩ (hφV t ht))]
  have hgsupp : ∀ t ∉ tsupport φ, g t = 0 := fun t ht => by
    rw [hgdef]; exact smoothDirac_smul_eq_zero_of_notMem_tsupport ht
  have hgc : Continuous (cliffordCoordinates g) := by
    have hF : CliffordContDiffOn 1 (fun z => φ z • f z) univ :=
      (contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hφs hΩ hφΩ hf).contDiffOn
    rw [hgdef]
    exact continuousOn_univ.1 (continuousOn_cliffordCoordinates_smoothDirac isOpen_univ hF)
  -- the integrand `H(x, t) = E(x − t) D(φ f)(t)` on `K × ℝ^{n+1}`
  obtain ⟨H, hHdef⟩ : ∃ H : K × 𝕏 → EuclideanCliffordCoordinates (n + 1),
      H = fun p => 𝔈 (fundamentalSolution (n + 1) ((p.1 : 𝕏) - p.2) * g p.2) := ⟨_, rfl⟩
  have hH : H = fun p : K × 𝕏 => 𝕄 (𝒢 ((p.1 : 𝕏) - p.2)) (cliffordCoordinates g p.2) := by
    funext p
    rw [hHdef, cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordMulCoord_apply]
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ V
    · have hev : H =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(hV.preimage continuous_snd).mem_nhds hp] with q hq
        simp only [hHdef, hg0 q.2 hq, mul_zero, map_zero]
      exact continuousAt_const.congr_of_eventuallyEq hev
    · have hne : (p.1 : 𝕏) - p.2 ≠ 0 := fun h => hp (by
        rw [sub_eq_zero] at h
        exact h ▸ hKV p.1.2)
      rw [hH]
      have h1 : ContinuousAt (fun q : K × 𝕏 => 𝒢 ((q.1 : 𝕏) - q.2)) p :=
        ContinuousAt.comp (f := fun q : K × 𝕏 => (q.1 : 𝕏) - q.2)
          (continuousOn_cliffordCoordinates_fundamentalSolution.continuousAt
            (isOpen_compl_singleton.mem_nhds hne))
          ((continuous_subtype_val.comp continuous_fst).sub continuous_snd).continuousAt
      exact (ContinuousAt.comp (f := fun q : K × 𝕏 => 𝒢 ((q.1 : 𝕏) - q.2))
        (cliffordMulCoord (n + 1)).continuous.continuousAt h1).clm_apply
          (hgc.comp continuous_snd).continuousAt
  have hHs : HasCompactSupport H :=
    HasCompactSupport.intro (isCompact_univ.prod hφc) fun p hp => by
      simp only [hHdef, hgsupp p.2 fun h => hp ⟨mem_univ _, h⟩, mul_zero, map_zero]
  -- the representation formula on `K`, and Fubini for a finite measure on `K`
  have hrep : ∀ x : K, 𝔈 (f x) = ∫ t, H (x, t) := fun x => by
    rw [← cliffordCoordinates_apply,
      cliffordCoordinates_eq_fantappiePairing_fundamentalSolution hΩ hf hφ' x.2, hHdef, hgdef]
    rfl
  have hint : ∀ (ν : Measure K) [IsFiniteMeasure ν], Integrable H (ν.prod volume) :=
    fun ν _ => hHc.integrable_of_hasCompactSupport hHs
  have hswap : ∀ (ν : Measure K) [IsFiniteMeasure ν],
      ∫ x, 𝔈 (f x) ∂ν = ∫ t, ∫ x, H (x, t) ∂ν := fun ν _ => by
    rw [integral_congr_ae (Eventually.of_forall hrep)]
    exact integral_integral_swap (f := fun x t => H (x, t)) (hint ν)
  have hfc : Continuous fun x : K => 𝔈 (f x) :=
    hf.continuousOn.comp_continuous continuous_subtype_val fun x => hKΩ x.2
  -- the integrand of the pairing, pointwise
  have hpt : ∀ t, cliffordCoordinates (fun y => measureIndicatrix K μ y * g y) t =
      ∑ B, 𝕄 (𝔈 (euclideanCliffordBasis (n + 1) B))
        (∫ x, H (x, t) ∂(μ B).toJordanDecomposition.posPart -
          ∫ x, H (x, t) ∂(μ B).toJordanDecomposition.negPart) := by
    intro t
    rw [cliffordCoordinates_apply]
    by_cases ht : t ∈ V
    · have h0 : ∀ x : K, H (x, t) = 0 := fun x => by
        simp only [hHdef, hg0 t ht, mul_zero, map_zero]
      simp only [h0, integral_zero, sub_zero, map_zero, Finset.sum_const_zero]
      rw [hg0 t ht, mul_zero, map_zero]
    · have htK : t ∉ K := fun h => ht (hKV h)
      have hct : Continuous fun x : K =>
          𝔈 (fundamentalSolution (n + 1) ((x : 𝕏) - t) * g t) := by
        have hc := hHc.comp (continuous_id.prodMk (continuous_const (y := t)))
        rwa [hHdef] at hc
      rw [measureIndicatrix, ← cliffordMeasureIntegralRight_mul_right
        (cliffordIntegrable_of_continuous μ (continuous_fundamentalSolution_sub_of_notMem htK)),
        cliffordCoordinates_cliffordMeasureIntegralRight_eq μ hct, hHdef]
  have hI : ∀ (ν : Measure K) [IsFiniteMeasure ν], Integrable (fun t => ∫ x, H (x, t) ∂ν) :=
    fun ν _ => (hint ν).integral_prod_right
  rw [cliffordCoordinates_cliffordMeasureIntegralRight_eq μ hfc, fantappiePairing, ← hgdef,
    integral_congr_ae (Eventually.of_forall hpt)]
  have hIs : ∀ B, Integrable (fun t => ∫ x, H (x, t) ∂(μ B).toJordanDecomposition.posPart -
      ∫ x, H (x, t) ∂(μ B).toJordanDecomposition.negPart) := fun B => (hI _).sub (hI _)
  rw [integral_finsetSum _ fun B _ => (𝕄 _).integrable_comp (hIs B)]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [ContinuousLinearMap.integral_comp_comm _ (hIs B), integral_sub (hI _) (hI _), hswap, hswap]

/-- **The measure representation of a bounded analytic functional and its indicatrix of
Fantappiè** [BDS82, 22.2–22.3, pp. 169–170, (22.1)], `n + 1 ≥ 2`: let `T` be additive and right
`A`-linear on the functions monogenic of class `C¹` in an open `Ω`, with
`|⟨T, f⟩|₀ ≤ C p_K(f)` for a compact `K ⊆ Ω`. Then there is an `A`-valued measure `μ` on `K`
with `⟨T, f⟩ = ∫ dμ(x) f(x)`, its indicatrix `F = −μ ⋆ E` is right monogenic of class `C¹` off
`K` and vanishes at infinity, and `⟨T, f⟩ = ∫ F(t) D(φ f)(t) dt` for every `φ ∈ Φ(K)`, in
coordinates. -/
theorem exists_measureIndicatrix_fantappiePairing_eq (hn : 2 ≤ n + 1) {K Ω : Set 𝕏}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {T : (𝕏 → 𝔸) → 𝔸}
    (hTadd : ∀ f g : 𝕏 → 𝔸, CliffordContDiffOn 1 f Ω → (∀ t ∈ Ω, smoothDirac f t = 0) →
      CliffordContDiffOn 1 g Ω → (∀ t ∈ Ω, smoothDirac g t = 0) →
        T (fun x => f x + g x) = T f + T g)
    (hTmul : ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f Ω → (∀ t ∈ Ω, smoothDirac f t = 0) →
      ∀ a, T (fun x => f x * a) = T f * a) {C : ℝ≥0}
    (hC : ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f Ω → (∀ t ∈ Ω, smoothDirac f t = 0) →
      ENNReal.ofReal (Real.sqrt (cliffordInnerZero (n + 1) (T f) (T f))) ≤
        C * cliffordSupNorm K f) :
    ∃ μ : Finset (Fin (n + 1)) → SignedMeasure K,
      IsFantappieIndicatrix K (measureIndicatrix K μ) ∧
      ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f Ω → (∀ t ∈ Ω, smoothDirac f t = 0) →
        T f = cliffordMeasureIntegralRight μ (fun x : K => f x) ∧
        ∀ φ ∈ fantappieCutoffs K Ω, 𝔈 (T f) = fantappiePairing (measureIndicatrix K μ) φ f := by
  set S : Set (𝕏 → 𝔸) := {f | CliffordContDiffOn 1 f Ω ∧ ∀ t ∈ Ω, smoothDirac f t = 0}
  have hdiff : ∀ f ∈ S, ∀ t ∈ Ω, DifferentiableAt ℝ (cliffordCoordinates f) t := fun f hf t ht =>
    (hf.1.differentiableOn (by norm_num) t ht).differentiableAt (hΩ.mem_nhds ht)
  have hS0 : (fun _ => (0 : 𝔸)) ∈ S := by
    have h0 : cliffordCoordinates (fun _ : 𝕏 => (0 : 𝔸)) = fun _ => 0 := by
      funext y; rw [cliffordCoordinates_apply, map_zero]
    refine ⟨?_, fun t _ => smoothDirac_eq_zero_of_eventuallyEq_zero EventuallyEq.rfl⟩
    unfold CliffordContDiffOn
    rw [h0]
    exact contDiffOn_const
  have hSadd : ∀ f ∈ S, ∀ g ∈ S, (fun x => f x + g x) ∈ S := by
    intro f hf g hg
    refine ⟨?_, fun t ht => ?_⟩
    · unfold CliffordContDiffOn
      rw [cliffordCoordinates_add]
      exact hf.1.add hg.1
    · rw [smoothDirac_add_apply (hdiff f hf t ht) (hdiff g hg t ht), hf.2 t ht, hg.2 t ht,
        add_zero]
  have hSmul : ∀ f ∈ S, ∀ a, (fun x => f x * a) ∈ S := by
    intro f hf a
    refine ⟨?_, fun t ht => ?_⟩
    · unfold CliffordContDiffOn
      rw [show (fun x => f x * a) = fun x => LinearMap.mulRight ℝ a (f x) from rfl,
        cliffordCoordinates_comp_linearMap]
      exact (cliffordCoordinateMap _).contDiff.comp_contDiffOn hf.1
    · rw [smoothDirac_mul_const_apply (hdiff f hf t ht), hf.2 t ht, zero_mul]
  have hScont : ∀ f ∈ S, ∀ A,
      ContinuousOn (fun x => (euclideanCliffordBasis (n + 1)).repr (f x) A) K := fun f hf A =>
    ((continuous_apply A).comp_continuousOn hf.1.continuousOn).mono hKΩ
  obtain ⟨μ, hμ⟩ := exists_cliffordMeasureIntegralRight_eq_of_le hK hS0 hSadd hSmul hScont
    (fun f hf g hg => hTadd f g hf.1 hf.2 hg.1 hg.2) (fun f hf => hTmul f hf.1 hf.2)
    (fun f hf => hC f hf.1 hf.2)
  refine ⟨μ, isFantappieIndicatrix_measureIndicatrix hn hK μ, fun f hf hDf =>
    ⟨hμ f ⟨hf, hDf⟩, fun φ hφ => ?_⟩⟩
  rw [hμ f ⟨hf, hDf⟩]
  exact cliffordCoordinates_cliffordMeasureIntegralRight_eq_fantappiePairing hK hΩ μ hf hDf hφ

end Pairing

end CliffordAnalysis
