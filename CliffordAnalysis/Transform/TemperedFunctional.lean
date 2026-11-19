/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceDistributionUniqueness

/-!
# Tempered Clifford functionals on the rapidly decreasing functions

[BDS82, 5.2–5.4, p. 32]: the tempered left `A`-distributions are the continuous left
`A`-linear functionals on `S_(1)(ℝⁿ; A)` for its seminorms `p_k`; "if `g` is continuous and of
slow growth in `ℝⁿ` its associated `A`-distribution is tempered" (5.3), and Theorem 5.4 states the
converse, `T = ∂^α g`. Here, on the library's rapidly decreasing functions (`IsRapidlyDecreasing`)
with the seminorms `p_k` (`rapidlyDecreasingSeminorm`):

* `IsTemperedCliffordFunctional` — a functional real-linear on `S` with `‖T w‖ ≤ C p_k(w)`;
* `cliffordDerivFunctional`, `coordPartialWord_smul_add`, `integrable_inv_one_add_norm_sq_pow`,
  `isTemperedCliffordFunctional_cliffordDerivFunctional` — **the converse of Theorem 5.4**:
  `⟨∂^α g, w⟩ = (−1)^{|α|} ∫ ∂^α w(x) g(x) dx` with `g` continuous of slow growth,
  `‖g(x)‖ ≤ c (1 + |x|²)^l`, is tempered of order `|α| + l + n + 1`;
* `IsRapidlyDecreasing.rapidlyDecreasingSeminorm_mono` — `p_k ≤ p_{k'}` for `k ≤ k'` on `S`;
* `cliffordRightMulGenerator`, `rightDiracTerm`, `isSeminormBounded_rightDiracTerm`,
  `temperedDirac`, `isTemperedCliffordFunctional_temperedDirac` — **the Dirac operator on
  tempered functionals**, `⟨D T, w⟩ = −⟨T, w D⟩` [BDS82, 17.4.1, p. 145], tempered with `T`;
* `temperedDirac_cliffordDerivFunctional` — `D ∂^α g = ∑ᵢ ∂^α ∂ᵢ (eᵢ g)`.

## Deviations from the source

* Theorem 5.4 itself, every tempered `T` being `∂^α g`, is not formalized: its classical proof
  needs a Riesz representation of the dual of a weighted `C₀` space by signed measures (or a
  Sobolev embedding with Hilbert duality), which mathlib lacks; only the converse is proved.
* `T` is real-linear rather than left `A`-linear and acts on Clifford-valued `w`, with the test
  function on the left of `g` as in `isFiniteOrderFunctional_integral`; continuity on `S` is the
  single bound `‖T w‖ ≤ C p_k(w)`, the topology of `S` not being built.
* `D` on functionals is defined through the right Dirac operator on the test function,
  `⟨DT, w⟩ = −⟨T, wD⟩`, in the library's `D = ∑ eᵢ ∂ᵢ` on `ℝⁿ`; 19.5 for such `T` (solving
  `D S = ∂^α g`) is `Transform/TemperedDiracSolvability.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n

/-- **A tempered Clifford functional of order `k`** [BDS82, 5.2, p. 32]: `T` is real-linear on
the rapidly decreasing functions `S_(1)(ℝⁿ; A)` (`IsRapidlyDecreasing`) and bounded there by the
seminorm `p_k` of 5.2 (`rapidlyDecreasingSeminorm`), `‖T w‖ ≤ C p_k(w)`. -/
structure IsTemperedCliffordFunctional
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (k : ℕ) (C : ℝ) : Prop where
  map_smul_add : ∀ (c : ℝ) (w₁ w₂ : EuclideanPoint n → EuclideanCliffordCoordinates n),
    IsRapidlyDecreasing w₁ → IsRapidlyDecreasing w₂ → T (c • w₁ + w₂) = c • T w₁ + T w₂
  norm_le : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, IsRapidlyDecreasing w →
    ‖T w‖ ≤ C * rapidlyDecreasingSeminorm k w

/-! ## The distributions `∂^α g` -/

/-- **The distribution `∂^α g`** of a function `g` [BDS82, 4.4, p. 26; 5.3, p. 32]:
`⟨∂^α g, w⟩ = (−1)^{|α|} ∫ ∂^α w(x) g(x) dx`, the left `A`-distribution of `g` acting with the test
function on the left, as in `isFiniteOrderFunctional_integral`. -/
def cliffordDerivFunctional (A : List (Fin n))
    (g : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) : EuclideanCliffordCoordinates n :=
  ((-1 : ℝ) ^ A.length) • ∫ x, 𝕄 (coordPartialWord A w x) (g x)

theorem coordPartialWord_smul_add {w₁ w₂ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (h₁ : ContDiff ℝ ∞ w₁) (h₂ : ContDiff ℝ ∞ w₂) (c : ℝ) (A : List (Fin n)) :
    coordPartialWord A (c • w₁ + w₂) = c • coordPartialWord A w₁ + coordPartialWord A w₂ := by
  rw [coordPartialWord_add (f := c • w₁) (g := w₂) (h₁.const_smul c) h₂]
  congr 1
  funext x
  have h := coordPartialWord_clm_comp_of_isOpen isOpen_univ h₁.contDiffOn
    (c • ContinuousLinearMap.id ℝ (EuclideanCliffordCoordinates n)) A x (mem_univ x)
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
    id_eq] at h
  exact h

@[deprecated (since := "2026-11-18")] alias iterLineDeriv_smul_add := coordPartialWord_smul_add

/-- The weight `(1 + ‖x‖²)^{−(n+1)}` is integrable on `ℝⁿ`. -/
theorem integrable_inv_one_add_norm_sq_pow :
    Integrable fun x : EuclideanPoint n => ((1 + ‖x‖ ^ 2) ^ (n + 1))⁻¹ := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := EuclideanPoint n) (μ := volume)
    (r := 2 * ((n : ℝ) + 1)) (by rw [Module.finrank_fin_fun]; linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  have hpos : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  simp only
  rw [show -(2 * ((n : ℝ) + 1)) / 2 = -(((n + 1 : ℕ) : ℝ)) by push_cast; ring,
    Real.rpow_neg hpos, Real.rpow_natCast]

/-- **The converse of Theorem 5.4: `∂^α g` is tempered** [BDS82, 5.3–5.4, p. 32]: for `g`
continuous of slow growth, `‖g(x)‖ ≤ c (1 + ∑ xᵢ²)^l`, and `α` of length `a`, `∂^α g` is a tempered
Clifford functional of order `a + l + n + 1`: `|∂^α w(x)| ≤ p_k(w) (1 + |x|²)^{−k}` and
`(1 + |x|²)^{−(n+1)}` is integrable. -/
theorem isTemperedCliffordFunctional_cliffordDerivFunctional (A : List (Fin n))
    {g : EuclideanPoint n → EuclideanCliffordCoordinates n} (hg : Continuous g) {c : ℝ} {l : ℕ}
    (hgb : ∀ x, ‖g x‖ ≤ c * (1 + ∑ i, x i ^ 2) ^ l) :
    ∃ C, IsTemperedCliffordFunctional (cliffordDerivFunctional A g)
      (A.length + l + n + 1) C := by
  set k := A.length + l + n + 1
  set I := ∫ x : EuclideanPoint n, ((1 + ‖x‖ ^ 2) ^ (n + 1))⁻¹
  have hc : 0 ≤ c := by
    have := (norm_nonneg _).trans (hgb 0)
    have h1 : 0 < (1 + ∑ i, (0 : EuclideanPoint n) i ^ 2) ^ l := by positivity
    exact nonneg_of_mul_nonneg_left this h1
  -- the pointwise bound
  have hpt : ∀ w, IsRapidlyDecreasing w → ∀ x : EuclideanPoint n,
      ‖𝕄 (coordPartialWord A w x) (g x)‖ ≤
        ‖𝕄‖ * c * rapidlyDecreasingSeminorm k w * ((1 + ‖x‖ ^ 2) ^ (n + 1))⁻¹ := by
    intro w hw x
    have hq : 0 < 1 + ∑ i, x i ^ 2 := by positivity
    have hsq : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
      rw [← euclideanNormSq.eq_1, ← sq_euclideanNorm]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_euclideanNorm x) 2
    have hw' : ‖coordPartialWord A w x‖ ≤
        rapidlyDecreasingSeminorm k w / (1 + ∑ i, x i ^ 2) ^ k := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hw.weight_mul_norm_coordPartialWord_le (by omega) x
    have hp : 0 ≤ rapidlyDecreasingSeminorm k w := rapidlyDecreasingSeminorm_nonneg _ _
    calc ‖𝕄 (coordPartialWord A w x) (g x)‖
        ≤ ‖𝕄‖ * ‖coordPartialWord A w x‖ * ‖g x‖ := (𝕄).le_opNorm₂ _ _
      _ ≤ ‖𝕄‖ * (rapidlyDecreasingSeminorm k w / (1 + ∑ i, x i ^ 2) ^ k) *
          (c * (1 + ∑ i, x i ^ 2) ^ l) := by gcongr; exact hgb x
      _ = ‖𝕄‖ * c * rapidlyDecreasingSeminorm k w *
          ((1 + ∑ i, x i ^ 2) ^ l / (1 + ∑ i, x i ^ 2) ^ k) := by ring
      _ ≤ ‖𝕄‖ * c * rapidlyDecreasingSeminorm k w * ((1 + ‖x‖ ^ 2) ^ (n + 1))⁻¹ := by
          gcongr
          rw [show k = l + (A.length + n + 1) by omega, pow_add, div_mul_eq_div_div,
            div_self (by positivity), one_div]
          gcongr
          calc (1 + ‖x‖ ^ 2) ^ (n + 1) ≤ (1 + ∑ i, x i ^ 2) ^ (n + 1) := by gcongr
            _ ≤ (1 + ∑ i, x i ^ 2) ^ (A.length + n + 1) :=
                pow_le_pow_right₀
                  (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg (x i)))
                  (by omega)
  have hint : ∀ w, IsRapidlyDecreasing w →
      Integrable fun x => 𝕄 (coordPartialWord A w x) (g x) := fun w hw =>
    (integrable_inv_one_add_norm_sq_pow.const_mul
      (‖𝕄‖ * c * rapidlyDecreasingSeminorm k w)).mono'
      (((𝕄).continuous₂.comp ((hw.coordPartialWord A).1.continuous.prodMk hg)).aestronglyMeasurable)
      (Eventually.of_forall (hpt w hw))
  refine ⟨‖𝕄‖ * c * I, fun c' w₁ w₂ h₁ h₂ => ?_, fun w hw => ?_⟩
  · unfold cliffordDerivFunctional
    rw [coordPartialWord_smul_add h₁.1 h₂.1 c' A]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, add_apply, smul_apply]
    have h1' : Integrable fun x => c' • 𝕄 (coordPartialWord A w₁ x) (g x) := (hint w₁ h₁).smul c'
    rw [integral_add h1' (hint w₂ h₂), integral_smul, smul_add, smul_comm]
  · unfold cliffordDerivFunctional
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖∫ x, 𝕄 (coordPartialWord A w x) (g x)‖
        ≤ ∫ x, ‖𝕄‖ * c * rapidlyDecreasingSeminorm k w * ((1 + ‖x‖ ^ 2) ^ (n + 1))⁻¹ :=
          norm_integral_le_of_norm_le
            (integrable_inv_one_add_norm_sq_pow.const_mul _)
            (Eventually.of_forall (hpt w hw))
      _ = ‖𝕄‖ * c * I * rapidlyDecreasingSeminorm k w := by
          rw [integral_const_mul]; ring

/-! ## The Dirac operator on tempered functionals -/

theorem IsRapidlyDecreasing.rapidlyDecreasingSeminorm_mono
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w)
    {k k' : ℕ} (hk : k ≤ k') :
    rapidlyDecreasingSeminorm k w ≤ rapidlyDecreasingSeminorm k' w := by
  refine Real.iSup_le (fun x => Finset.sup'_le _ _ fun A hA => ?_)
    (rapidlyDecreasingSeminorm_nonneg _ _)
  have h1 : (1 : ℝ) ≤ 1 + ∑ i, x i ^ 2 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  calc (1 + ∑ i, x i ^ 2) ^ k * ‖CliffordAnalysis.coordPartialWord A w x‖
      ≤ (1 + ∑ i, x i ^ 2) ^ k' * ‖CliffordAnalysis.coordPartialWord A w x‖ := by
        gcongr
    _ ≤ _ := hw.weight_mul_norm_coordPartialWord_le ((mem_listsUpTo.1 hA).trans hk) x

/-- The right multiplication by the generator `eᵢ` in coordinates. -/
def cliffordRightMulGenerator (i : Fin n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  (𝕄).flip (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)))

/-- The term `(∂ᵢ w) eᵢ` of `w D = ∑ᵢ (∂ᵢ w) eᵢ`. -/
def rightDiracTerm (i : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun x => cliffordRightMulGenerator i (coordPartialWord [i] w x)

theorem isSeminormBounded_rightDiracTerm (i : Fin n) :
    IsSeminormBounded (rightDiracTerm (n := n) i) := by
  have h := (isSeminormBounded_clm_comp_coordReflect (cliffordRightMulGenerator i) ∅).comp
    (isSeminormBounded_coordPartialWord [i])
  simp only [coordReflect_empty] at h
  exact h

/-- **The Dirac operator on tempered functionals** [BDS82, 17.4.1, p. 145]:
`⟨D T, w⟩ = −⟨T, w D⟩ = −∑ᵢ ⟨T, (∂ᵢ w) eᵢ⟩`, `D` acting on the test function from the right. -/
def temperedDirac
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) : EuclideanCliffordCoordinates n :=
  -∑ i, T (rightDiracTerm i w)

/-- **`D T` is tempered with `T`**: if `T` is tempered of order `k`, so is `D T`, of some order
`k'`, the maps `w ↦ (∂ᵢ w) eᵢ` being continuous on `S` (`IsSeminormBounded`). -/
theorem isTemperedCliffordFunctional_temperedDirac
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedCliffordFunctional T k C) :
    ∃ (k' : ℕ) (C' : ℝ), IsTemperedCliffordFunctional (temperedDirac T) k' C' := by
  choose K D hD0 hD using fun i : Fin n =>
    (isSeminormBounded_rightDiracTerm i).exists_rapidlyDecreasingSeminorm_le k
  set K' := ∑ i, K i
  have hK : ∀ i, K i ≤ K' := fun i =>
    Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hlin : ∀ (i : Fin n) (c : ℝ) (w₁ w₂ : EuclideanPoint n → EuclideanCliffordCoordinates n),
      IsRapidlyDecreasing w₁ → IsRapidlyDecreasing w₂ →
      rightDiracTerm i (c • w₁ + w₂) = c • rightDiracTerm i w₁ + rightDiracTerm i w₂ :=
    fun i c w₁ w₂ h₁ h₂ => by
      funext x
      simp only [rightDiracTerm, coordPartialWord_smul_add h₁.1 h₂.1 c [i], Pi.add_apply,
        Pi.smul_apply, map_add, map_smul]
  refine ⟨K', ∑ i, |C| * D i, fun c w₁ w₂ h₁ h₂ => ?_, fun w hw => ?_⟩
  · unfold temperedDirac
    have h := fun i => hT.map_smul_add c _ _ ((isSeminormBounded_rightDiracTerm i).1 w₁ h₁)
      ((isSeminormBounded_rightDiracTerm i).1 w₂ h₂)
    simp_rw [hlin _ c w₁ w₂ h₁ h₂, h, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [neg_add, smul_neg]
  · unfold temperedDirac
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hri := (isSeminormBounded_rightDiracTerm i).1 w hw
    calc ‖T (rightDiracTerm i w)‖ ≤ C * rapidlyDecreasingSeminorm k (rightDiracTerm i w) :=
          hT.norm_le _ hri
      _ ≤ |C| * rapidlyDecreasingSeminorm k (rightDiracTerm i w) := by
          gcongr
          · exact rapidlyDecreasingSeminorm_nonneg _ _
          · exact le_abs_self C
      _ ≤ |C| * (D i * rapidlyDecreasingSeminorm (K i) w) := by
          gcongr; exact hD i w hw
      _ ≤ |C| * (D i * rapidlyDecreasingSeminorm K' w) := by
          gcongr
          · exact hD0 i
          · exact hw.rapidlyDecreasingSeminorm_mono (hK i)
      _ = |C| * D i * rapidlyDecreasingSeminorm K' w := by ring

/-- **`D ∂^α g = ∑ᵢ ∂^{α + εᵢ} (eᵢ g)`** on tempered functionals [BDS82, 4.4, p. 27; 17.4.1,
p. 145]: the Dirac operator of the distribution `∂^α g` is the distribution
`∑ᵢ ∂^α ∂ᵢ (eᵢ g)`, the distributional `D g = ∑ᵢ ∂ᵢ(eᵢ g)` differentiated by `∂^α`. -/
theorem temperedDirac_cliffordDerivFunctional (A : List (Fin n))
    (g : EuclideanPoint n → EuclideanCliffordCoordinates n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    temperedDirac (cliffordDerivFunctional A g) w = ∑ i, cliffordDerivFunctional (A ++ [i])
      (fun x => 𝕄 (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)))
        (g x)) w := by
  unfold temperedDirac cliffordDerivFunctional
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpt : ∀ x, 𝕄 (coordPartialWord A (rightDiracTerm i w) x) (g x) =
      𝕄 (coordPartialWord (A ++ [i]) w x)
        (𝕄 (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))) (g x)) :=
    fun x => by
      have h := coordPartialWord_clm_comp_of_isOpen isOpen_univ
        (hw.coordPartialWord [i]).1.contDiffOn (cliffordRightMulGenerator i) A x (mem_univ x)
      rw [show rightDiracTerm i w = fun y => cliffordRightMulGenerator i (coordPartialWord [i] w y)
        from rfl, h, coordPartialWord_append, cliffordRightMulGenerator,
        ContinuousLinearMap.flip_apply]
      simp only [cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply, mul_assoc]
  simp_rw [hpt]
  rw [List.length_append, List.length_singleton, pow_succ, mul_neg_one, neg_smul]

end CliffordAnalysis
