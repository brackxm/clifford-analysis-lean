/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordHStar
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Continuous `Cl_{0,n}`-valued functions and `Cl_{0,n}`-valued measures

[BDS82, 3.1–3.4, pp. 23–25], the elementary part of §3.

## The norm of `C⁰(K;A)` [BDS82, 3.1, p. 23]

`C⁰(K;A)` carries `‖f‖ = sup_{x ∈ K} |f(x)|₀`, and the source notes that this norm is equivalent
to the classical one of `∏_A C⁰(K;ℝ)`. With `|a|₀² = 2ⁿ ∑_A a_A²` [BDS82, 1.11, p. 9] the
constants are explicit: `2^{n/2} sup_K |f_A| ≤ sup_K |f|₀ ≤ 2^{n/2} ∑_A sup_K |f_A|`
(`ofReal_sqrt_two_pow_mul_coordSup_le`, `cliffordSupNorm_le_sum_coordSup`). The suprema are taken
in `ℝ≥0∞` (`cliffordSupNorm`, `coordSup`), so the comparison holds for every function and every
set; for continuous `f` and compact `K` they are finite. Pointwise these are
`2ⁿ a_A² ≤ (a, a)₀ ≤ 2ⁿ (∑_A |a_A|)²` (`two_pow_mul_repr_sq_le_cliffordInnerZero`,
`cliffordInnerZero_self_le_sq_sum_abs`).

## `A`-valued measures and their integrals [BDS82, 3.2, pp. 23–24]

An `A`-valued measure is a family `(μ_B)_B` of real measures, `μ(I) = ∑_B μ_B(I) e_B`
(`cliffordMeasureApply`); `f = ∑_A f_A e_A` is `μ`-integrable when every `f_A` is
`μ_B`-integrable (`CliffordIntegrable`), and

`∫ f dμ = ∑_{A,B} e_A e_B ∫ f_A dμ_B`,  `∫ dμ f = ∑_{B,A} e_B e_A ∫ f_A dμ_B`

(`cliffordMeasureIntegral`, `cliffordMeasureIntegralRight`). The real measures are mathlib's
signed measures and `∫ f_A dμ_B` is mathlib's integral against a signed measure,
`∫ᵛ x, f_A x ∂<•μ_B`, defined for functions integrable for the total variation of `μ_B`. Both
integrals are additive (`cliffordMeasureIntegral_add`, `cliffordMeasureIntegralRight_add`); the
first is left `A`-linear and the second right `A`-linear, `∫ c f dμ = c ∫ f dμ` and
`∫ dμ f c = (∫ dμ f) c` (`cliffordMeasureIntegral_mul_left`,
`cliffordMeasureIntegralRight_mul_right`): `∫ f dμ = ∑_B (∫ f dμ_B) e_B` and
`∫ dμ f = ∑_B e_B ∫ f dμ_B` with `∫ f dμ_B = ∑_A (∫ f_A dμ_B) e_A` the componentwise integral
(`cliffordMeasureIntegralReal`), which commutes with every real-linear map of `A`
(`cliffordMeasureIntegralReal_comp_linearMap`). The source's particular case, `μ₀` Lebesgue
measure in `Ω` and `μ_B = 0` for `B ≠ ∅`, gives the componentwise Bochner integral
`∫ f dμ = ∫ dμ f = ∑_A (∫ f_A) e_A` (`cliffordMeasureIntegral_single_toSignedMeasure`,
`cliffordMeasureIntegralRight_single_toSignedMeasure`), stated for a finite measure `μ₀`: a signed
measure is finite, so this covers Lebesgue measure in a bounded `Ω` only.

## The compact exhaustion of `Ω` [BDS82, 3.4, pp. 24–25]

`C⁰(Ω;A)` carries the seminorms `p_K(f) = sup_{x ∈ K} |f(x)|₀`, `K ⊂ Ω` compact, and the source
replaces them by the countable system `p_{K_s}`,
`K_s = {x ∈ Ω : |x| ≤ s, d(x, ℝ^r ∖ Ω) ≥ 1/s}` (`exhaustionSet`, the distance in `ℝ≥0∞`). Each
`K_s` is compact and contained in `Ω` (`isCompact_exhaustionSet`, `exhaustionSet_subset`), the
sets increase (`exhaustionSet_mono`), and every compact `K ⊂ Ω` of an open `Ω` lies in some `K_s`
(`exists_subset_exhaustionSet`), so the two systems are equivalent
(`exists_cliffordSupNorm_le_exhaustionSet`) and a functional bounded by `C p_K` is bounded by
`C p_{K_s}` (`exists_exhaustionSet_bound`), the first step of the source's proof that every
`T ∈ C⁰*(Ω;A)` is an `A`-valued measure. This holds in every proper normed group, `ℝ^r` among
them.

The Riesz representation theorems 3.3 and the end of 3.4, which rest on the representation of
bounded real functionals on `C⁰(K;ℝ)` by signed measures (mathlib has the Riesz–Markov–Kakutani
theorem for positive functionals), are `Polynomial/CliffordRieszRepresentation.lean`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### The norm of `C⁰(K;A)` [BDS82, 3.1] -/

/-- `2ⁿ a_A² ≤ (a, a)₀`, that is `|a_A| ≤ 2^{-n/2} |a|₀` [BDS82, 1.11, p. 9]. -/
theorem two_pow_mul_repr_sq_le_cliffordInnerZero (a : EuclideanCliffordAlgebra n)
    (s : Finset (Fin n)) :
    2 ^ n * ((euclideanCliffordBasis n).repr a s) ^ 2 ≤ cliffordInnerZero n a a := by
  rw [cliffordInnerZero_self]
  gcongr
  exact single_le_sum (f := fun t => ((euclideanCliffordBasis n).repr a t) ^ 2)
    (fun t _ => sq_nonneg _) (mem_univ s)

/-- `(a, a)₀ ≤ 2ⁿ (∑_A |a_A|)²`, that is `|a|₀ ≤ 2^{n/2} ∑_A |a_A|` [BDS82, 1.11, p. 9]. -/
theorem cliffordInnerZero_self_le_sq_sum_abs (a : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n a a ≤ 2 ^ n * (∑ s, |(euclideanCliffordBasis n).repr a s|) ^ 2 := by
  rw [cliffordInnerZero_self]
  gcongr
  calc ∑ s, ((euclideanCliffordBasis n).repr a s) ^ 2
      = ∑ s, |(euclideanCliffordBasis n).repr a s| ^ 2 := by simp_rw [sq_abs]
    _ ≤ _ := sum_sq_le_sq_sum_of_nonneg fun s _ => abs_nonneg _

section SupNorm

variable {E : Type*}

/-- The norm of [BDS82, 3.1, p. 23] and the seminorm `p_K` of [BDS82, 3.4, p. 25]:
`sup_{x ∈ K} |f(x)|₀`, `|a|₀ = √(a, a)₀`, as an extended real. -/
def cliffordSupNorm (K : Set E) (f : E → EuclideanCliffordAlgebra n) : ℝ≥0∞ :=
  ⨆ x ∈ K, ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (f x) (f x)))

/-- The classical norm `sup_{x ∈ K} |g(x)|` of a real function, as an extended real. -/
def coordSup (K : Set E) (g : E → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ K, ENNReal.ofReal |g x|

/-- **The norm of `C⁰(K;A)` dominates the classical norm of each component** [BDS82, 3.1, p. 23]:
`2^{n/2} sup_K |f_A| ≤ sup_K |f|₀`. -/
theorem ofReal_sqrt_two_pow_mul_coordSup_le (K : Set E) (f : E → EuclideanCliffordAlgebra n)
    (s : Finset (Fin n)) :
    ENNReal.ofReal (Real.sqrt (2 ^ n)) *
        coordSup K (fun x => (euclideanCliffordBasis n).repr (f x) s) ≤
      cliffordSupNorm K f := by
  rw [coordSup, ENNReal.mul_iSup]
  refine iSup_mono fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun _ => ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (two_pow_mul_repr_sq_le_cliffordInnerZero _ _)

/-- **The classical norm of `∏_A C⁰(K;ℝ)` dominates the norm of `C⁰(K;A)`** [BDS82, 3.1, p. 23]:
`sup_K |f|₀ ≤ 2^{n/2} ∑_A sup_K |f_A|`. -/
theorem cliffordSupNorm_le_sum_coordSup (K : Set E) (f : E → EuclideanCliffordAlgebra n) :
    cliffordSupNorm K f ≤ ENNReal.ofReal (Real.sqrt (2 ^ n)) *
      ∑ s, coordSup K (fun x => (euclideanCliffordBasis n).repr (f x) s) := by
  refine iSup₂_le fun x hx => ?_
  calc ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (f x) (f x)))
      ≤ ENNReal.ofReal (Real.sqrt (2 ^ n) * ∑ s, |(euclideanCliffordBasis n).repr (f x) s|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.sqrt_sq (sum_nonneg fun s _ => abs_nonneg _), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (cliffordInnerZero_self_le_sq_sum_abs _)
    _ = ENNReal.ofReal (Real.sqrt (2 ^ n)) *
          ∑ s, ENNReal.ofReal |(euclideanCliffordBasis n).repr (f x) s| := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun s _ => abs_nonneg _]
    _ ≤ _ := by
        gcongr with s
        exact le_iSup₂ (f := fun y (_ : y ∈ K) =>
          ENNReal.ofReal |(euclideanCliffordBasis n).repr (f y) s|) x hx

/-- `p_K ≤ p_L` for `K ⊂ L`. -/
theorem cliffordSupNorm_mono {K L : Set E} (h : K ⊆ L) (f : E → EuclideanCliffordAlgebra n) :
    cliffordSupNorm K f ≤ cliffordSupNorm L f :=
  biSup_mono fun _ hx => h hx

end SupNorm

/-! ### `A`-valued measures and their integrals [BDS82, 3.2] -/

section Measures

variable {X : Type*} [MeasurableSpace X]

/-- **The `A`-valued measure of a family of real measures** [BDS82, 3.2, p. 23]:
`μ(I) = ∑_B μ_B(I) e_B`. -/
def cliffordMeasureApply (μ : Finset (Fin n) → SignedMeasure X) (I : Set X) :
    EuclideanCliffordAlgebra n :=
  ∑ B, μ B I • euclideanCliffordBasis n B

/-- **`μ`-integrability** [BDS82, 3.2, p. 24]: every component `f_A` is `μ_B`-integrable, for
every `B`. -/
def CliffordIntegrable (μ : Finset (Fin n) → SignedMeasure X)
    (f : X → EuclideanCliffordAlgebra n) : Prop :=
  ∀ A B, (μ B).Integrable fun x => (euclideanCliffordBasis n).repr (f x) A

/-- **The integral `∫ f dμ`** [BDS82, 3.2, p. 24]: `∑_{A,B} e_A e_B ∫ f_A dμ_B`. -/
def cliffordMeasureIntegral (μ : Finset (Fin n) → SignedMeasure X)
    (f : X → EuclideanCliffordAlgebra n) : EuclideanCliffordAlgebra n :=
  ∑ A, ∑ B, (∫ᵛ x, (euclideanCliffordBasis n).repr (f x) A ∂<•(μ B)) •
    (euclideanCliffordBasis n A * euclideanCliffordBasis n B)

/-- **The integral `∫ dμ f`** [BDS82, 3.2, p. 24]: `∑_{B,A} e_B e_A ∫ f_A dμ_B`. -/
def cliffordMeasureIntegralRight (μ : Finset (Fin n) → SignedMeasure X)
    (f : X → EuclideanCliffordAlgebra n) : EuclideanCliffordAlgebra n :=
  ∑ B, ∑ A, (∫ᵛ x, (euclideanCliffordBasis n).repr (f x) A ∂<•(μ B)) •
    (euclideanCliffordBasis n B * euclideanCliffordBasis n A)

/-- The componentwise integral `∑_A (∫ f_A dν) e_A` of an `A`-valued function against one real
measure. -/
def cliffordMeasureIntegralReal (ν : SignedMeasure X) (f : X → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  ∑ A, (∫ᵛ x, (euclideanCliffordBasis n).repr (f x) A ∂<•ν) • euclideanCliffordBasis n A

/-- `∫ f dμ = ∑_B (∫ f dμ_B) e_B`. -/
theorem cliffordMeasureIntegral_eq_sum (μ : Finset (Fin n) → SignedMeasure X)
    (f : X → EuclideanCliffordAlgebra n) :
    cliffordMeasureIntegral μ f =
      ∑ B, cliffordMeasureIntegralReal (μ B) f * euclideanCliffordBasis n B := by
  rw [cliffordMeasureIntegral, sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [cliffordMeasureIntegralReal, sum_mul]
  exact sum_congr rfl fun A _ => (smul_mul_assoc _ _ _).symm

/-- `∫ dμ f = ∑_B e_B ∫ f dμ_B`. -/
theorem cliffordMeasureIntegralRight_eq_sum (μ : Finset (Fin n) → SignedMeasure X)
    (f : X → EuclideanCliffordAlgebra n) :
    cliffordMeasureIntegralRight μ f =
      ∑ B, euclideanCliffordBasis n B * cliffordMeasureIntegralReal (μ B) f := by
  refine sum_congr rfl fun B _ => ?_
  rw [cliffordMeasureIntegralReal, mul_sum]
  exact sum_congr rfl fun A _ => (mul_smul_comm _ _ _).symm

/-- `∫ ∑_i c_i g_i dν = ∑_i c_i ∫ g_i dν` against a signed measure. -/
theorem integral_sum_smul_signedMeasure {ν : SignedMeasure X} {ι : Type*} (t : Finset ι)
    (c : ι → ℝ) {g : ι → X → ℝ} (hg : ∀ i, ν.Integrable (g i)) :
    ∫ᵛ x, ∑ i ∈ t, c i • g i x ∂<•ν = ∑ i ∈ t, c i • ∫ᵛ x, g i x ∂<•ν := by
  have h := VectorMeasure.integral_finsetSum (μ := ν) (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
    t (f := fun i x => c i • g i x) fun i _ => (hg i).smul (c i)
  exact h.trans (sum_congr rfl fun i _ => VectorMeasure.integral_fun_smul _ _ _ _)

/-- **The componentwise integral commutes with real-linear maps**: `∫ L(f) dν = L(∫ f dν)` when
every component of `f` is `ν`-integrable. -/
theorem cliffordMeasureIntegralReal_comp_linearMap {ν : SignedMeasure X}
    {f : X → EuclideanCliffordAlgebra n}
    (hf : ∀ A, ν.Integrable fun x => (euclideanCliffordBasis n).repr (f x) A)
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    cliffordMeasureIntegralReal ν (fun x => L (f x)) = L (cliffordMeasureIntegralReal ν f) := by
  obtain ⟨b, hb⟩ : ∃ b, b = euclideanCliffordBasis n := ⟨_, rfl⟩
  rw [← hb] at hf
  simp only [cliffordMeasureIntegralReal, ← hb]
  have hcoord : ∀ x A, b.repr (L (f x)) A = ∑ D, b.repr (L (b D)) A • b.repr (f x) D := by
    intro x A
    conv_lhs => rw [← b.sum_repr (f x)]
    rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine sum_congr rfl fun D _ => ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hint : ∀ A, ∫ᵛ x, b.repr (L (f x)) A ∂<•ν =
      ∑ D, b.repr (L (b D)) A • ∫ᵛ x, b.repr (f x) D ∂<•ν := by
    intro A
    simp_rw [hcoord]
    exact integral_sum_smul_signedMeasure _ _ hf
  simp_rw [hint, sum_smul, smul_eq_mul]
  rw [sum_comm, map_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [map_smul]
  conv_rhs => rw [← b.sum_repr (L (b D)), smul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [smul_smul, mul_comm]

/-- **`∫ f dμ` is left `A`-linear** [BDS82, 3.2, p. 24]: `∫ c f dμ = c ∫ f dμ`. -/
theorem cliffordMeasureIntegral_mul_left {μ : Finset (Fin n) → SignedMeasure X}
    {f : X → EuclideanCliffordAlgebra n} (hf : CliffordIntegrable μ f)
    (c : EuclideanCliffordAlgebra n) :
    cliffordMeasureIntegral μ (fun x => c * f x) = c * cliffordMeasureIntegral μ f := by
  rw [cliffordMeasureIntegral_eq_sum, cliffordMeasureIntegral_eq_sum, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [← mul_assoc]
  congr 1
  exact cliffordMeasureIntegralReal_comp_linearMap (fun A => hf A B) (LinearMap.mulLeft ℝ c)

/-- **`∫ dμ f` is right `A`-linear** [BDS82, 3.2, p. 24]: `∫ dμ f c = (∫ dμ f) c`. -/
theorem cliffordMeasureIntegralRight_mul_right {μ : Finset (Fin n) → SignedMeasure X}
    {f : X → EuclideanCliffordAlgebra n} (hf : CliffordIntegrable μ f)
    (c : EuclideanCliffordAlgebra n) :
    cliffordMeasureIntegralRight μ (fun x => f x * c) = cliffordMeasureIntegralRight μ f * c := by
  rw [cliffordMeasureIntegralRight_eq_sum, cliffordMeasureIntegralRight_eq_sum, sum_mul]
  refine sum_congr rfl fun B _ => ?_
  rw [mul_assoc]
  congr 1
  exact cliffordMeasureIntegralReal_comp_linearMap (fun A => hf A B) (LinearMap.mulRight ℝ c)

/-- The componentwise integral is additive. -/
theorem cliffordMeasureIntegralReal_add {ν : SignedMeasure X} {f g : X → EuclideanCliffordAlgebra n}
    (hf : ∀ A, ν.Integrable fun x => (euclideanCliffordBasis n).repr (f x) A)
    (hg : ∀ A, ν.Integrable fun x => (euclideanCliffordBasis n).repr (g x) A) :
    cliffordMeasureIntegralReal ν (fun x => f x + g x) =
      cliffordMeasureIntegralReal ν f + cliffordMeasureIntegralReal ν g := by
  rw [cliffordMeasureIntegralReal, cliffordMeasureIntegralReal, cliffordMeasureIntegralReal,
    ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  simp_rw [map_add, Finsupp.add_apply]
  rw [VectorMeasure.integral_fun_add (hf A) (hg A), add_smul]

/-- `∫ (f + g) dμ = ∫ f dμ + ∫ g dμ` [BDS82, 3.2, p. 24]. -/
theorem cliffordMeasureIntegral_add {μ : Finset (Fin n) → SignedMeasure X}
    {f g : X → EuclideanCliffordAlgebra n} (hf : CliffordIntegrable μ f)
    (hg : CliffordIntegrable μ g) :
    cliffordMeasureIntegral μ (fun x => f x + g x) =
      cliffordMeasureIntegral μ f + cliffordMeasureIntegral μ g := by
  simp_rw [cliffordMeasureIntegral_eq_sum, ← sum_add_distrib, ← add_mul]
  refine sum_congr rfl fun B _ => ?_
  rw [cliffordMeasureIntegralReal_add (fun A => hf A B) (fun A => hg A B)]

/-- `∫ dμ (f + g) = ∫ dμ f + ∫ dμ g` [BDS82, 3.2, p. 24]. -/
theorem cliffordMeasureIntegralRight_add {μ : Finset (Fin n) → SignedMeasure X}
    {f g : X → EuclideanCliffordAlgebra n} (hf : CliffordIntegrable μ f)
    (hg : CliffordIntegrable μ g) :
    cliffordMeasureIntegralRight μ (fun x => f x + g x) =
      cliffordMeasureIntegralRight μ f + cliffordMeasureIntegralRight μ g := by
  simp_rw [cliffordMeasureIntegralRight_eq_sum, ← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun B _ => ?_
  rw [cliffordMeasureIntegralReal_add (fun A => hf A B) (fun A => hg A B)]

/-- **The particular case `μ₀ = ν`, `μ_B = 0` for `B ≠ ∅`** [BDS82, 3.2, p. 24], for a finite
measure `ν`: `∫ f dμ = ∑_A (∫ f_A dν) e_A`. -/
theorem cliffordMeasureIntegral_single_toSignedMeasure (ν : Measure X) [IsFiniteMeasure ν]
    (f : X → EuclideanCliffordAlgebra n) :
    cliffordMeasureIntegral (Pi.single ∅ ν.toSignedMeasure) f =
      ∑ A, (∫ x, (euclideanCliffordBasis n).repr (f x) A ∂ν) • euclideanCliffordBasis n A := by
  rw [cliffordMeasureIntegral_eq_sum, sum_eq_single (∅ : Finset (Fin n))]
  · rw [Pi.single_eq_same, euclideanCliffordBasis_empty, mul_one, cliffordMeasureIntegralReal]
    simp_rw [VectorMeasure.integral_toSignedMeasure]
  · intro B _ hB
    rw [Pi.single_eq_of_ne hB, cliffordMeasureIntegralReal]
    simp
  · simp

/-- In the same particular case, `∫ dμ f = ∑_A (∫ f_A dν) e_A = ∫ f dμ` [BDS82, 3.2, p. 24]. -/
theorem cliffordMeasureIntegralRight_single_toSignedMeasure (ν : Measure X) [IsFiniteMeasure ν]
    (f : X → EuclideanCliffordAlgebra n) :
    cliffordMeasureIntegralRight (Pi.single ∅ ν.toSignedMeasure) f =
      ∑ A, (∫ x, (euclideanCliffordBasis n).repr (f x) A ∂ν) • euclideanCliffordBasis n A := by
  rw [cliffordMeasureIntegralRight_eq_sum, sum_eq_single (∅ : Finset (Fin n))]
  · rw [Pi.single_eq_same, euclideanCliffordBasis_empty, one_mul, cliffordMeasureIntegralReal]
    simp_rw [VectorMeasure.integral_toSignedMeasure]
  · intro B _ hB
    rw [Pi.single_eq_of_ne hB, cliffordMeasureIntegralReal]
    simp
  · simp

end Measures

/-! ### The compact exhaustion of `Ω` [BDS82, 3.4] -/

section Exhaustion

variable {E : Type*} [NormedAddCommGroup E]

/-- **The compact exhaustion of [BDS82, 3.4, p. 25]**:
`K_s = {x : |x| ≤ s, d(x, ℝ^r ∖ Ω) ≥ 1/s}`, the distance to the complement in `ℝ≥0∞`. -/
def exhaustionSet (Ω : Set E) (s : ℕ) : Set E :=
  {x | ‖x‖ ≤ s ∧ (s : ℝ≥0∞)⁻¹ ≤ Metric.infEDist x Ωᶜ}

/-- `K_s ⊂ Ω` [BDS82, 3.4, p. 25]. -/
theorem exhaustionSet_subset (Ω : Set E) (s : ℕ) : exhaustionSet Ω s ⊆ Ω := by
  intro x hx
  by_contra hxΩ
  have h := hx.2
  rw [Metric.infEDist_zero_of_mem (Set.mem_compl hxΩ), nonpos_iff_eq_zero,
    ENNReal.inv_eq_zero] at h
  exact ENNReal.natCast_ne_top s h

/-- `K_s` is compact [BDS82, 3.4, p. 25]. -/
theorem isCompact_exhaustionSet [ProperSpace E] (Ω : Set E) (s : ℕ) :
    IsCompact (exhaustionSet Ω s) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Metric.continuous_infEDist)
  · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := s)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.1

/-- `K_s ⊂ K_t` for `s ≤ t`. -/
theorem exhaustionSet_mono (Ω : Set E) {s t : ℕ} (hst : s ≤ t) :
    exhaustionSet Ω s ⊆ exhaustionSet Ω t := by
  intro x hx
  refine ⟨hx.1.trans (by exact_mod_cast hst), le_trans ?_ hx.2⟩
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hst)

/-- **Every compact subset of an open `Ω` lies in some `K_s`** [BDS82, 3.4, p. 25]. -/
theorem exists_subset_exhaustionSet {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ s : ℕ, 1 ≤ s ∧ K ⊆ exhaustionSet Ω s := by
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨s, hs⟩ := exists_nat_gt (max (max R δ⁻¹) 0)
  have hs0 : (0 : ℝ) < s := lt_of_le_of_lt (le_max_right _ _) hs
  refine ⟨s, by exact_mod_cast hs0, fun x hx => ⟨?_, ?_⟩⟩
  · have hx' := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    exact hx'.trans (le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hs))
  · have hdist : ENNReal.ofReal δ ≤ Metric.infEDist x Ωᶜ := by
      by_contra hlt
      obtain ⟨y, hy, hxy⟩ := Metric.infEDist_lt_iff.mp (not_le.mp hlt)
      have hyK : y ∈ Metric.thickening δ K := by
        rw [Metric.mem_thickening_iff_exists_edist_lt]
        exact ⟨x, hx, by rwa [edist_comm]⟩
      exact hy (hthick hyK)
    refine le_trans ?_ hdist
    have hinv : ((s : ℝ))⁻¹ ≤ δ := by
      rw [inv_le_comm₀ hs0 hδ]
      exact (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hs).le
    calc ((s : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((s : ℝ))⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hs0, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hinv

/-- **The sets `K_s` exhaust an open `Ω`**: `⋃_s K_s = Ω`. -/
theorem iUnion_exhaustionSet {Ω : Set E} (hΩ : IsOpen Ω) : ⋃ s, exhaustionSet Ω s = Ω := by
  refine Set.Subset.antisymm (Set.iUnion_subset (exhaustionSet_subset Ω)) fun x hx => ?_
  obtain ⟨s, -, hs⟩ := exists_subset_exhaustionSet hΩ isCompact_singleton
    (Set.singleton_subset_iff.mpr hx)
  exact Set.mem_iUnion.mpr ⟨s, hs rfl⟩

/-- **`P ≃ P*`** [BDS82, 3.4, p. 25]: every seminorm `p_K`, `K ⊂ Ω` compact, is dominated by a
`p_{K_s}`; conversely each `p_{K_s}` is a `p_K` (`isCompact_exhaustionSet`,
`exhaustionSet_subset`). -/
theorem exists_cliffordSupNorm_le_exhaustionSet {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ f : E → EuclideanCliffordAlgebra n,
      cliffordSupNorm K f ≤ cliffordSupNorm (exhaustionSet Ω s) f := by
  obtain ⟨s, hs, hKs⟩ := exists_subset_exhaustionSet hΩ hK hKΩ
  exact ⟨s, hs, fun f => cliffordSupNorm_mono hKs f⟩

/-- **A bounded functional on `C⁰(Ω;A)` is bounded by some `p_{K_s}`** [BDS82, 3.4, p. 25]:
if `|⟨T, f⟩|₀ ≤ C p_K(f)` for a compact `K ⊂ Ω`, then `|⟨T, f⟩|₀ ≤ C p_{K_s}(f)` for some
`s ≥ 1`. -/
theorem exists_exhaustionSet_bound {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {F : Set (E → EuclideanCliffordAlgebra n)}
    (T : (E → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n) {C : ℝ≥0∞}
    (hT : ∀ f ∈ F, ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f))) ≤
      C * cliffordSupNorm K f) :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ f ∈ F,
      ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f))) ≤
        C * cliffordSupNorm (exhaustionSet Ω s) f := by
  obtain ⟨s, hs, hle⟩ := exists_cliffordSupNorm_le_exhaustionSet (n := n) hΩ hK hKΩ
  exact ⟨s, hs, fun f hf => (hT f hf).trans (mul_le_mul_right (hle f) C)⟩

end Exhaustion

end CliffordAnalysis
