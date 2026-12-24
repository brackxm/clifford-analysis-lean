/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicAnalyticFunctionals
public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsMeasure
public import CliffordAnalysis.FunctionTheory.CK.CKCauchyTransformMonogenic

/-!
# The measure and the indicatrix of a functional on `(k)`-monogenic functions

[DB80, Proposition 3.1, p. 167], in the CK model `A = Cl_{0,n}`, `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}`,
the paper's `k ≥ 1` written `k + 1` as in `AnalyticFunctional/PolymonogenicAnalyticFunctionals.lean`; the
general-`k` analogue of `AnalyticFunctional/AnalyticFunctionalsMeasure.lean` ([BDS82, 22.2–22.3],
`k = 1`, vector model). An `A`-valued measure `μ = ∑_B e_B (μ_B⁺ − μ_B⁻)` carried by a compact `K`
is given by two families of finite measures, as in [DB79, Theorem 4.3]
(`eq_iff_ae_ckCauchyTransformRight_eq_zero`).

## Main results

* `ckMeasureIntegralRightCoords` — `∫ dμ(x) f(x)`, in coordinates.
* `ckMeasureIndicatrix`, `ckMeasureIndicatrix_eq` — **the indicatrix of Fantappiè**
  `t_μ(t) = ∫ dμ(x) E_k(x − t) = (−1)^{k+1} (μ ∗ E_k)(t)` [DB80, p. 167].
* `ckMeasureIndicatrix_mem_ckRightRegularAtInfinitySet` — **`t_μ ∈ M̃^{(k)}(∁K; A)`** [DB80,
  p. 167], `n ≥ 1`: `C^∞` and right `(k+1)`-monogenic off `K`, and `rev ∘ t_μ` regular at infinity.
* `ckMeasureIntegralRightCoords_eq_ckFantappiePairing` — **the formula (3.1)** [DB80, p. 167]:
  `∫ dμ(x) f(x) = ∫ t_μ(t) D^{k+1}(φ f)(t) dt` for `f ∈ M_k(Ω; A)` and `φ ∈ Φ(K)`.
* `norm_ckMeasureIntegralRightCoords_le`, `norm_ckMeasureIndicatrix_le` — `|∫ dμ g| ≤ C₀ sup_K |g|`,
  hence `|t_μ(x)| ≤ C₀ sup_{y ∈ K} |E_k(y − x)|` (the estimate used in [DB80, Theorem 4.2]).
* `exists_ckMeasure_ckFantappiePairing_eq` — **Proposition 3.1** [DB80, p. 167]: a functional on
  `M_k(Ω; A)` bounded by `C sup_K |f|` is `f ↦ ∫ dμ f` for a measure `μ` carried by `K`, and then
  `⟨T, f⟩ = ∫ t_μ(t) D^{k+1}(φ f)(t) dt` with `t_μ ∈ M̃^{(k)}(∁K; A)`.

## The argument

* The reversion carries `t_μ` to the left Cauchy transform `E_k ∗ ν` of a measure `ν` carried by
  `K` (the parts of `μ_B` exchanged according to the signs of `ē_B` and of `(−1)^{k+1}`),
  which is `C^∞` and left `(k+1)`-monogenic off `K` (`ckCauchyTransform_monogenic_compl`) and,
  as the `A`-distribution `E_k ∗ ν`, regular at infinity
  (`isCKRegularAtInfinityDist_ckCauchyTransform`, `ckConvLeft_ckFundDist_ckOfMeasures`); it is its
  own extension at infinity.
* (3.1): Fubini's theorem for `∫ (ψ D^{k+1})(E_k c ∗ ρ)`
  (`integral_ckPointRightDirac_iterate_mul_ckCauchyTransform`), turned to the right by the
  reversion, for `ψ = φ f`; `E_k(x − t) = (−1)^{k+1} E_k(t − x)`, and `φ f = f` on `K`.
* Proposition 3.1: the Hahn–Banach and Riesz theorems as in [BDS82, 22.2]
  (`exists_cliffordMeasureIntegralRight_eq_of_le`), the bound `‖·‖ ≤ |·|₀ ≤ 2ⁿ ‖·‖` between the
  sup norm of the coordinates and the norm `|·|₀`, and the Jordan decompositions of the signed
  measures on `K`, pushed to `ℝ^{n+1}`.

Deviations. The bound `|⟨T, f⟩| ≤ C sup_K |f|`, which the source derives from the continuity of
`T` on the Fréchet module `M_k(Ω; A)`, is the hypothesis, with any compact `K ⊆ Ω` for the `K_j`
of the exhaustion. The constant `C₀` of the estimate of `t_μ` depends on the total masses of the
parts of `μ`; the Hahn–Banach extension of the library (`exists_cliffordLinear_extension`) keeps a
bound, but with a constant it does not relate to `C`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff NNReal ENNReal

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-! ## The integral against a measure and the indicatrix -/

/-- **`∫ dμ(x) f(x)`**, in coordinates, for `μ = ∑_B e_B (μ_B⁺ − μ_B⁻)`. -/
def ckMeasureIntegralRightCoords (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : EuclideanCliffordCoordinates n :=
  ∑ s, ((∫ x, 𝔈 n (euclideanCliffordMonomial n s * f x) ∂μp s) -
    ∫ x, 𝔈 n (euclideanCliffordMonomial n s * f x) ∂μm s)

/-- **The indicatrix of Fantappiè of a measure** [DB80, p. 167]: `t_μ(t) = ∫ dμ(x) E_k(x − t)`. -/
def ckMeasureIndicatrix (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    (t : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (ckMeasureIntegralRightCoords μp μm fun x => ckPolyFundamentalSolution n k (x - t))

/-- **`t_μ = (−1)^{k+1} μ ∗ E_k`** [DB80, p. 167] (the paper's `(−1)^k (μ ∗ E_k)`, its `k` being
our `k + 1`): `E_k(x − t) = (−1)^{k+1} E_k(t − x)`. -/
theorem ckMeasureIndicatrix_eq (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    (t : EuclideanPoint (n + 1)) :
    ckMeasureIndicatrix k μp μm t =
      (-1 : ℝ) ^ (k + 1) • (𝔈 n).symm (ckCauchyTransformRightCoords k μp μm t) := by
  apply (𝔈 n).injective
  have h : ∀ s x, 𝔈 n (euclideanCliffordMonomial n s * ckPolyFundamentalSolution n k (x - t)) =
      (-1 : ℝ) ^ (k + 1) • 𝔈 n (euclideanCliffordMonomial n s *
        ckPolyFundamentalSolution n k (t - x)) := fun s x => by
    rw [← neg_sub, ckPolyFundamentalSolution_neg, mul_smul_comm, map_smul]
  simp only [ckMeasureIndicatrix, ckMeasureIntegralRightCoords, ckCauchyTransformRightCoords,
    LinearEquiv.apply_symm_apply, map_smul, h, integral_smul, ← smul_sub, Finset.smul_sum]

/-! ## `t_μ ∈ M̃^{(k)}(∁K; A)` -/

section Indicatrix

variable (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
  [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)]
  {K : Set (EuclideanPoint (n + 1))}

omit [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] in
/-- `−(E_k ∗ μ) = E_k ∗ μ'` with the parts exchanged. -/
private theorem neg_ckCauchyTransformCoords (k : ℕ) (x : EuclideanPoint (n + 1)) :
    -ckCauchyTransformCoords k μp μm x = ckCauchyTransformCoords k μm μp x := by
  simp only [ckCauchyTransformCoords, ← Finset.sum_neg_distrib, neg_sub]

/-- **The reversion of `t_μ` is a left Cauchy transform** `E_k ∗ ν` of a measure carried by `K`. -/
theorem exists_reverse_ckMeasureIndicatrix_eq (k : ℕ) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ∃ νp νm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)),
      (∀ s, IsFiniteMeasure (νp s)) ∧ (∀ s, IsFiniteMeasure (νm s)) ∧
      (∀ s, νp s Kᶜ = 0 ∧ νm s Kᶜ = 0) ∧
      (fun t => rev (ckMeasureIndicatrix k μp μm t)) =
        fun t => (𝔈 n).symm (ckCauchyTransformCoords k νp νm t) := by
  set σ : Finset (Fin n) → Prop := fun s => (-1 : ℝ) ^ (s.card * (s.card - 1) / 2) = 1
  set ap : Finset (Fin n) → Measure (EuclideanPoint (n + 1)) := fun s => if σ s then μp s else μm s
  set am : Finset (Fin n) → Measure (EuclideanPoint (n + 1)) := fun s => if σ s then μm s else μp s
  have hap : ∀ s, IsFiniteMeasure (ap s) := fun s => by
    simp only [ap]; split_ifs <;> infer_instance
  have ham : ∀ s, IsFiniteMeasure (am s) := fun s => by
    simp only [am]; split_ifs <;> infer_instance
  have hKa : ∀ s, ap s Kᶜ = 0 ∧ am s Kᶜ = 0 := fun s => by
    simp only [ap, am]
    split_ifs
    · exact hKs s
    · exact ⟨(hKs s).2, (hKs s).1⟩
  have hrev : ∀ t, 𝔈 n (rev (ckMeasureIndicatrix k μp μm t)) =
      (-1 : ℝ) ^ (k + 1) • ckCauchyTransformCoords k ap am t := fun t => by
    rw [coords_reverse, ckMeasureIndicatrix_eq, map_smul, LinearEquiv.apply_symm_apply, map_smul,
      reverseCoordEquiv_ckCauchyTransformRightCoords]
  rcases neg_one_pow_eq_or ℝ (k + 1) with h | h
  · refine ⟨ap, am, hap, ham, hKa, funext fun t => (𝔈 n).injective ?_⟩
    rw [hrev, h, one_smul, LinearEquiv.apply_symm_apply]
  · refine ⟨am, ap, ham, hap, fun s => ⟨(hKa s).2, (hKa s).1⟩, funext fun t => (𝔈 n).injective ?_⟩
    rw [hrev, h, neg_one_smul, LinearEquiv.apply_symm_apply, neg_ckCauchyTransformCoords]

/-- **The indicatrix of a measure is in `M̃^{(k)}(∁K; A)`** [DB80, p. 167], `n ≥ 1`: `t_μ` is of
class `C^{k+1}` and right `(k+1)`-monogenic off `K`, and `rev ∘ t_μ` is regular at infinity. -/
theorem ckMeasureIndicatrix_mem_ckRightRegularAtInfinitySet (hn : 1 ≤ n) (k : ℕ)
    (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ckMeasureIndicatrix k μp μm ∈ ckRightRegularAtInfinitySet k Kᶜ := by
  obtain ⟨νp, νm, hνp, hνm, hKν, heq⟩ := exists_reverse_ckMeasureIndicatrix_eq μp μm k hKs
  show (fun t => rev (ckMeasureIndicatrix k μp μm t)) ∈ ckRegularAtInfinitySet k Kᶜ
  rw [heq]
  obtain ⟨hC, hD⟩ := ckCauchyTransform_monogenic_compl νp νm hn k hK hKν
  obtain ⟨hloc, hconv⟩ := ckConvLeft_ckFundDist_ckOfMeasures νp νm k hK hKν
  refine ⟨?_, hD, ?_⟩
  · simpa only [LinearEquiv.apply_symm_apply] using hC.of_le (by exact_mod_cast le_top)
  · have hreg := (isCKRegularAtInfinityDist_ckCauchyTransform k νp νm hK hKν).1.2
    rw [hconv] at hreg
    refine IsCKExtensionAtInfinity.isCKRegularAtInfinityADist
      ⟨K, hK, by rw [compl_compl], fun φ _ => ckOfFun_apply ?_ φ⟩ hreg
    simpa only [LinearEquiv.apply_symm_apply] using hloc

end Indicatrix

/-! ## The formula (3.1) -/

section Pairing

/-- **Fubini on the right**: `∫ (c E_k ∗ ρ)(y) D^{k+1}ψ(y) dy = (−1)^{k+1} ∫ c ψ dρ`, for `ψ` of
class `C^{k+1}` with compact support, by reversion of
`integral_ckPointRightDirac_iterate_mul_ckCauchyTransform`. -/
private theorem integral_ckCauchyTransformRight_mul_ckPointDirac_iterate (k : ℕ)
    {ρ : Measure (EuclideanPoint (n + 1))} [IsFiniteMeasure ρ] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hρK : ρ Kᶜ = 0)
    {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (ψ y))) (hψc : HasCompactSupport ψ)
    (c : EuclideanCliffordAlgebra n) :
    Integrable (fun y => 𝔈 n ((𝔈 n).symm
        (∫ x, 𝔈 n (c * ckPolyFundamentalSolution n k (y - x)) ∂ρ) * (ckPointDirac^[k + 1] ψ) y)) ∧
      ∫ y, 𝔈 n ((𝔈 n).symm
        (∫ x, 𝔈 n (c * ckPolyFundamentalSolution n k (y - x)) ∂ρ) * (ckPointDirac^[k + 1] ψ) y) =
      (-1 : ℝ) ^ (k + 1) • ∫ x, 𝔈 n (c * ψ x) ∂ρ := by
  have hψ' : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (rev (ψ y))) := by
    simp only [coords_reverse]
    exact (reverseCoordEquiv n).contDiff.comp hψ
  have hψc' : HasCompactSupport fun y => rev (ψ y) := hψc.comp_left (map_zero _)
  obtain ⟨hI, hE⟩ := integral_ckPointRightDirac_iterate_mul_ckCauchyTransform k hK hρK hψ' hψc'
    (rev c)
  have hpt : ∀ y, reverseCoordEquiv n (𝔈 n ((ckPointRightDirac^[k + 1] fun z => rev (ψ z)) y *
      (𝔈 n).symm (∫ x, 𝔈 n (ckPolyFundamentalSolution n k (y - x) * rev c) ∂ρ))) =
      𝔈 n ((𝔈 n).symm (∫ x, 𝔈 n (c * ckPolyFundamentalSolution n k (y - x)) ∂ρ) *
        (ckPointDirac^[k + 1] ψ) y) := fun y => by
    rw [← coords_reverse, CliffordAlgebra.reverse.map_mul, ckPointRightDirac_iterate_eq_reverse]
    simp only [CliffordAlgebra.reverse_reverse]
    congr 2
    apply (𝔈 n).injective
    rw [coords_reverse, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      ← (reverseCoordEquiv n).integral_comp_comm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [← coords_reverse, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_reverse,
      reverse_ckPolyFundamentalSolution]
  refine ⟨?_, ?_⟩
  · rw [show (fun y => 𝔈 n ((𝔈 n).symm
        (∫ x, 𝔈 n (c * ckPolyFundamentalSolution n k (y - x)) ∂ρ) * (ckPointDirac^[k + 1] ψ) y)) =
        fun y => reverseCoordEquiv n (𝔈 n ((ckPointRightDirac^[k + 1] fun z => rev (ψ z)) y *
          (𝔈 n).symm (∫ x, 𝔈 n (ckPolyFundamentalSolution n k (y - x) * rev c) ∂ρ))) from
        funext fun y => (hpt y).symm]
    exact (reverseCoordEquiv n).toContinuousLinearMap.integrable_comp hI
  · simp only [← hpt]
    rw [(reverseCoordEquiv n).integral_comp_comm, hE, map_smul,
      ← (reverseCoordEquiv n).integral_comp_comm]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [← coords_reverse, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_reverse]

variable {k : ℕ} {K Ω : Set (EuclideanPoint (n + 1))}
  {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {φ : EuclideanPoint (n + 1) → ℝ}

/-- **The formula (3.1)** [DB80, p. 167]: for a measure `μ` carried by the compact `K`, `φ ∈ Φ(K)`
and `f ∈ M_k(Ω; A)`, `∫ dμ(x) f(x) = ∫ t_μ(t) D^{k+1}(φ f)(t) dt`. -/
theorem ckMeasureIntegralRightCoords_eq_ckFantappiePairing
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) (hΩ : IsOpen Ω) (hf : f ∈ ckPolymonogenicSet k Ω)
    (hφ : φ ∈ fantappieCutoffs K Ω) :
    ckMeasureIntegralRightCoords μp μm f =
      ckFantappiePairing k (ckMeasureIndicatrix k μp μm) φ f := by
  unfold ckFantappiePairing
  obtain ⟨hF, hFc⟩ := contDiff_smul_of_mem_fantappieCutoffs hΩ hf.1 hφ
  obtain ⟨-, -, -, V, -, hKV, hφV⟩ := hφ
  set e := euclideanCliffordMonomial n
  set D := ckPointDirac^[k + 1] fun z => φ z • f z
  set A : Finset (Fin n) → Measure (EuclideanPoint (n + 1)) → EuclideanPoint (n + 1) →
      EuclideanCliffordCoordinates n :=
    fun s ρ y => 𝔈 n ((𝔈 n).symm
      (∫ x, 𝔈 n (e s * ckPolyFundamentalSolution n k (y - x)) ∂ρ) * D y)
  have hp := fun s => integral_ckCauchyTransformRight_mul_ckPointDirac_iterate k (ρ := μp s) hK
    (hKs s).1 hF hFc (e s)
  have hm := fun s => integral_ckCauchyTransformRight_mul_ckPointDirac_iterate k (ρ := μm s) hK
    (hKs s).2 hF hFc (e s)
  have hpt : ∀ y, 𝔈 n (ckMeasureIndicatrix k μp μm y * D y) =
      (-1 : ℝ) ^ (k + 1) • ∑ s, (A s (μp s) y - A s (μm s) y) := fun y => by
    simp only [A, ckMeasureIndicatrix_eq, ckCauchyTransformRightCoords, smul_mul_assoc, map_smul,
      map_sum, map_sub, Finset.sum_mul, sub_mul]
    rfl
  have hon : ∀ (ρ : Measure (EuclideanPoint (n + 1))), ρ Kᶜ = 0 → ∀ s,
      ∫ x, 𝔈 n (e s * (φ x • f x)) ∂ρ = ∫ x, 𝔈 n (e s * f x) ∂ρ := fun ρ hρ s => by
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ] with x hx
    rw [hφV x (hKV (not_not.1 hx)), one_smul]
  have hs : ∀ s, ∫ y, (A s (μp s) y - A s (μm s) y) = (-1 : ℝ) ^ (k + 1) •
      ((∫ x, 𝔈 n (e s * f x) ∂μp s) - ∫ x, 𝔈 n (e s * f x) ∂μm s) := fun s => by
    rw [integral_sub (hp s).1 (hm s).1, (hp s).2, (hm s).2, hon _ (hKs s).1, hon _ (hKs s).2,
      smul_sub]
  simp only [hpt]
  rw [integral_smul, integral_finsetSum _ fun s _ =>
      ((hp s).1.sub (hm s).1 : Integrable fun y => A s (μp s) y - A s (μm s) y),
    Finset.sum_congr rfl fun s _ => hs s, ← Finset.smul_sum, smul_smul, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_smul]
  rfl

end Pairing

/-! ## Estimates -/

section Estimates

variable (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
  [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)]
  {K : Set (EuclideanPoint (n + 1))}

/-- **`|∫ dμ g| ≤ C₀ sup_K |g|`** for a measure carried by `K`, with `C₀` depending on the total
masses of the parts of `μ`. -/
theorem norm_ckMeasureIntegralRightCoords_le (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (M : ℝ),
      0 ≤ M → (∀ y ∈ K, ‖𝔈 n (g y)‖ ≤ M) → ‖ckMeasureIntegralRightCoords μp μm g‖ ≤ C₀ * M := by
  set L : Finset (Fin n) → ℝ := fun s => ‖cliffordCoordMulLeft (euclideanCliffordMonomial n s)‖
  refine ⟨∑ s, L s * ((μp s).real univ + (μm s).real univ),
    Finset.sum_nonneg fun s _ => by positivity, fun g M hM hg => ?_⟩
  have hone : ∀ (ρ : Measure (EuclideanPoint (n + 1))) [IsFiniteMeasure ρ], ρ Kᶜ = 0 → ∀ s,
      ‖∫ x, 𝔈 n (euclideanCliffordMonomial n s * g x) ∂ρ‖ ≤ L s * M * ρ.real univ := by
    intro ρ _ hρ s
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ] with x hx
    rw [← cliffordCoordMulLeft_apply]
    exact ((cliffordCoordMulLeft _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hg x (not_not.1 hx)) (norm_nonneg _))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  refine (norm_sub_le _ _).trans ?_
  have := add_le_add (hone (μp s) (hKs s).1 s) (hone (μm s) (hKs s).2 s)
  linarith

/-- **The estimate of the indicatrix** (used in [DB80, Theorem 4.2, pp. 176–177]):
`|t_μ(x)| ≤ C₀ sup_{y ∈ K} |E_k(y − x)|`. -/
theorem norm_ckMeasureIndicatrix_le (k : ℕ) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (x : EuclideanPoint (n + 1)) (M : ℝ), 0 ≤ M →
      (∀ y ∈ K, ‖𝔈 n (ckPolyFundamentalSolution n k (y - x))‖ ≤ M) →
        ‖𝔈 n (ckMeasureIndicatrix k μp μm x)‖ ≤ C₀ * M := by
  obtain ⟨C₀, hC₀, h⟩ := norm_ckMeasureIntegralRightCoords_le μp μm hKs
  refine ⟨C₀, hC₀, fun x M hM hx => ?_⟩
  rw [ckMeasureIndicatrix, LinearEquiv.apply_symm_apply]
  exact h _ M hM hx

end Estimates

/-! ## Proposition 3.1 -/

section Proposition

/-- The sup norm of the coordinates is at most `|·|₀`. -/
private theorem norm_coords_le_cliffordNormZero (a : EuclideanCliffordAlgebra n) :
    ‖𝔈 n a‖ ≤ cliffordNormZero n a := by
  rw [show cliffordNormZero n a = Real.sqrt (cliffordInnerZero n a a) from rfl,
    cliffordInnerZero_self]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun s => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (𝔈 n a s) ^ 2 ≤ ∑ t, ((euclideanCliffordBasis n).repr a t) ^ 2 :=
    Finset.single_le_sum (f := fun t => ((euclideanCliffordBasis n).repr a t) ^ 2)
      (fun t _ => sq_nonneg _) (Finset.mem_univ s)
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  nlinarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) =>
    sq_nonneg ((euclideanCliffordBasis n).repr a t)]

/-- `|·|₀` is at most `2ⁿ` times the sup norm of the coordinates. -/
private theorem cliffordNormZero_le_norm_coords (a : EuclideanCliffordAlgebra n) :
    cliffordNormZero n a ≤ 2 ^ n * ‖𝔈 n a‖ := by
  rw [show cliffordNormZero n a = Real.sqrt (cliffordInnerZero n a a) from rfl,
    cliffordInnerZero_self]
  have hsq : ∀ t, ((euclideanCliffordBasis n).repr a t) ^ 2 ≤ ‖𝔈 n a‖ ^ 2 := fun t => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (𝔈 n a) t) 2
  have hsum : ∑ t, ((euclideanCliffordBasis n).repr a t) ^ 2 ≤ 2 ^ n * ‖𝔈 n a‖ ^ 2 := by
    refine (Finset.sum_le_sum fun t _ => hsq t).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  calc Real.sqrt (2 ^ n * ∑ t, ((euclideanCliffordBasis n).repr a t) ^ 2)
      ≤ Real.sqrt ((2 ^ n * ‖𝔈 n a‖) ^ 2) := Real.sqrt_le_sqrt (by
        have : (0 : ℝ) ≤ 2 ^ n := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsum this])
    _ = 2 ^ n * ‖𝔈 n a‖ := Real.sqrt_sq (by positivity)

/-- `𝕄(𝔈 a) v = 𝔈(a 𝔈⁻¹ v)`. -/
private theorem cliffordMulCoord_eq_cliffordCoordMulLeft (a : EuclideanCliffordAlgebra n)
    (v : EuclideanCliffordCoordinates n) :
    cliffordMulCoord n (𝔈 n a) v = cliffordCoordMulLeft a v := by
  obtain ⟨b, rfl⟩ := (𝔈 n).surjective v
  rw [cliffordMulCoord_apply, cliffordCoordMulLeft_apply]

/-- **A right `A`-linear functional bounded by `sup_K |f|` is `∫ dμ f`** for an `A`-valued
measure `μ = ∑_B e_B (μ_B⁺ − μ_B⁻)` carried by the compact `K` [DB80, Proposition 3.1, p. 167;
DB80b, §3]: `S` a family of functions with coordinates continuous on `K`, closed under sums and
right multiplication by constants, and `T` additive and right `A`-linear on `S` with
`|⟨T, f⟩| ≤ C sup_K |f|` (sup norms of the coordinates). The Hahn–Banach and Riesz theorems
(`exists_cliffordMeasureIntegralRight_eq_of_le`), the measures pushed to `ℝ^{n+1}` through their
Jordan parts. -/
theorem exists_ckMeasure_eq_of_le {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {S : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)} (hS0 : (fun _ => 0) ∈ S)
    (hSadd : ∀ f ∈ S, ∀ g ∈ S, (fun x => f x + g x) ∈ S)
    (hSmul : ∀ f ∈ S, ∀ a, (fun x => f x * a) ∈ S)
    (hScont : ∀ f ∈ S, ContinuousOn (fun x => 𝔈 n (f x)) K)
    {T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n}
    (hTadd : ∀ f ∈ S, ∀ g ∈ S, T (fun x => f x + g x) = T f + T g)
    (hTmul : ∀ f ∈ S, ∀ a, T (fun x => f x * a) = T f * a) {C : ℝ}
    (hC : ∀ f ∈ S, ∀ M : ℝ, (∀ x ∈ K, ‖𝔈 n (f x)‖ ≤ M) → ‖𝔈 n (T f)‖ ≤ C * M) :
    ∃ μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)),
      (∀ s, IsFiniteMeasure (μp s)) ∧ (∀ s, IsFiniteMeasure (μm s)) ∧
      (∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) ∧
      ∀ f ∈ S, 𝔈 n (T f) = ckMeasureIntegralRightCoords μp μm f := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- the bound of `T` by the norm `sup_K |f|₀`
  set C' : ℝ≥0 := Real.toNNReal (2 ^ n * max C 0) + 1 with hC'def
  have hC'0 : (C' : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (add_pos_of_nonneg_of_pos (zero_le) one_pos).ne'
  have hbound : ∀ f ∈ S,
      ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f))) ≤
        C' * cliffordSupNorm K f := by
    intro f hf
    by_cases htop : cliffordSupNorm K f = ⊤
    · rw [htop, ENNReal.mul_top hC'0]
      exact le_top
    set M := (cliffordSupNorm K f).toReal
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have hfM : ∀ x ∈ K, ‖𝔈 n (f x)‖ ≤ M := fun x hx =>
      (norm_coords_le_cliffordNormZero _).trans ((ENNReal.ofReal_le_iff_le_toReal htop).1
        (le_iSup₂ (f := fun x (_ : x ∈ K) =>
          ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (f x) (f x)))) x hx))
    have h2 : cliffordNormZero n (T f) ≤ (C' : ℝ) * M := calc
      _ ≤ 2 ^ n * ‖𝔈 n (T f)‖ := cliffordNormZero_le_norm_coords _
      _ ≤ 2 ^ n * (max C 0 * M) := mul_le_mul_of_nonneg_left
          ((hC f hf M hfM).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0))
          (by positivity)
      _ ≤ C' * M := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hM0
          rw [hC'def, NNReal.coe_add, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
          linarith
    calc ENNReal.ofReal (Real.sqrt (cliffordInnerZero n (T f) (T f)))
        ≤ ENNReal.ofReal (C' * M) := ENNReal.ofReal_le_ofReal h2
      _ = C' * cliffordSupNorm K f := by
          rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_toReal htop]
  -- the measure on `K`, by the Hahn–Banach and Riesz theorems
  obtain ⟨μ, hμ⟩ := exists_cliffordMeasureIntegralRight_eq_of_le hK hS0 hSadd hSmul
    (fun f hf A => (continuous_apply A).comp_continuousOn (hScont f hf)) hTadd hTmul hbound
  -- its Jordan parts, pushed to `ℝ^{n+1}`
  set μp : Finset (Fin n) → Measure (EuclideanPoint (n + 1)) :=
    fun s => Measure.map Subtype.val (μ s).toJordanDecomposition.posPart
  set μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)) :=
    fun s => Measure.map Subtype.val (μ s).toJordanDecomposition.negPart
  have hμp : ∀ s, IsFiniteMeasure (μp s) := fun s => by simp only [μp]; infer_instance
  have hμm : ∀ s, IsFiniteMeasure (μm s) := fun s => by simp only [μm]; infer_instance
  have hemb : MeasurableEmbedding (Subtype.val : K → EuclideanPoint (n + 1)) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  have hcar : ∀ ν : Measure K, Measure.map Subtype.val ν Kᶜ = 0 := fun ν => by
    rw [hemb.map_apply]
    convert measure_empty (μ := ν)
    ext x
    simp
  have hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0 := fun s => ⟨hcar _, hcar _⟩
  have hrep : ∀ f ∈ S,
      𝔈 n (T f) = ckMeasureIntegralRightCoords μp μm f := by
    intro f hf
    have hfc : Continuous fun x : K => 𝔈 n (f x) :=
      continuousOn_iff_continuous_domRestrict.1 (hScont f hf)
    rw [hμ f hf, cliffordCoordinates_cliffordMeasureIntegralRight_eq μ hfc,
      ckMeasureIntegralRightCoords]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hone : ∀ (ν : Measure K) [IsFiniteMeasure ν],
        ∫ x, 𝔈 n (euclideanCliffordMonomial n s * f x) ∂(Measure.map Subtype.val ν) =
          cliffordCoordMulLeft (euclideanCliffordMonomial n s) (∫ x, 𝔈 n (f x) ∂ν) :=
      fun ν _ => by
        rw [hemb.integral_map, ← (cliffordCoordMulLeft _).integral_comp_comm
          (integrable_of_continuous_of_compactSpace ν hfc)]
        simp only [cliffordCoordMulLeft_apply]
    rw [hone, hone, ← map_sub, euclideanCliffordBasis_eq_monomial,
      cliffordMulCoord_eq_cliffordCoordMulLeft]
  exact ⟨μp, μm, hμp, hμm, hKs, hrep⟩

/-- **[DB80, Proposition 3.1, p. 167]**: let `T` be additive and right `A`-linear on `M_k(Ω; A)`,
`Ω` open, and bounded by `|⟨T, f⟩| ≤ C sup_K |f|` for a compact `K ⊆ Ω` (sup norms of the
coordinates). Then there is an `A`-valued measure `μ = ∑_B e_B (μ_B⁺ − μ_B⁻)` carried by `K` with
`⟨T, f⟩ = ∫ dμ(x) f(x)` on `M_k(Ω; A)`; its indicatrix `t_μ(t) = ∫ dμ(x) E_k(x − t)` belongs to
`M̃^{(k)}(∁K; A)` (`n ≥ 1`), represents `T` by the pairing (3.1),
`⟨T, f⟩ = ∫ t_μ(t) D^{k+1}(φ f)(t) dt` for every `φ ∈ Φ(K)`, and satisfies
`|t_μ(x)| ≤ C₀ sup_{y ∈ K} |E_k(y − x)|`. -/
theorem exists_ckMeasure_ckFantappiePairing_eq (hn : 1 ≤ n) (k : ℕ)
    {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n}
    (hTadd : ∀ f ∈ ckPolymonogenicSet k Ω, ∀ g ∈ ckPolymonogenicSet k Ω,
      T (fun x => f x + g x) = T f + T g)
    (hTmul : ∀ f ∈ ckPolymonogenicSet k Ω, ∀ a, T (fun x => f x * a) = T f * a) {C : ℝ}
    (hC : ∀ f ∈ ckPolymonogenicSet k Ω, ∀ M : ℝ, (∀ x ∈ K, ‖𝔈 n (f x)‖ ≤ M) →
      ‖𝔈 n (T f)‖ ≤ C * M) :
    ∃ μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)),
      (∀ s, IsFiniteMeasure (μp s)) ∧ (∀ s, IsFiniteMeasure (μm s)) ∧
      (∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) ∧
      (∀ f ∈ ckPolymonogenicSet k Ω, 𝔈 n (T f) = ckMeasureIntegralRightCoords μp μm f) ∧
      ckMeasureIndicatrix k μp μm ∈ ckRightRegularAtInfinitySet k Kᶜ ∧
      (∀ φ ∈ fantappieCutoffs K Ω, ∀ f ∈ ckPolymonogenicSet k Ω,
        𝔈 n (T f) = ckFantappiePairing k (ckMeasureIndicatrix k μp μm) φ f) ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (x : EuclideanPoint (n + 1)) (M : ℝ), 0 ≤ M →
        (∀ y ∈ K, ‖𝔈 n (ckPolyFundamentalSolution n k (y - x))‖ ≤ M) →
          ‖𝔈 n (ckMeasureIndicatrix k μp μm x)‖ ≤ C₀ * M := by
  have hS0 : (fun _ => 0) ∈ ckPolymonogenicSet k Ω := by
    refine ⟨?_, fun y _ => ?_⟩
    · simp only [map_zero]
      exact contDiffOn_const
    · rw [ckPointDirac_iterate_zero_fun]
      rfl
  obtain ⟨μp, μm, hμp, hμm, hKs, hrep⟩ := exists_ckMeasure_eq_of_le hK hS0
    (fun f hf g hg => add_mem_ckPolymonogenicSet hΩ hf hg)
    (fun f hf a => mul_const_mem_ckPolymonogenicSet hΩ hf a)
    (fun f hf => hf.1.continuousOn.mono hKΩ) hTadd hTmul hC
  exact ⟨μp, μm, hμp, hμm, hKs, hrep,
    ckMeasureIndicatrix_mem_ckRightRegularAtInfinitySet μp μm hn k hK hKs,
    fun φ hφ f hf => (hrep f hf).trans
      (ckMeasureIntegralRightCoords_eq_ckFantappiePairing μp μm hK hKs hΩ hf hφ),
    norm_ckMeasureIndicatrix_le μp μm k hKs⟩

end Proposition

end CliffordAnalysis
