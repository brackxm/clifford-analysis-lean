/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenicCoefficients
public import ClassicalAnalysis.PDE.CauchyKowalevskiLinear
public import CliffordAnalysis.CKSmooth.NormalNeighbourhood

/-!
# A Cauchy–Kowalevski theorem for inframonogenic functions

[MPS09, Theorem 1, p. 4]: for `A₀`, `A₁` real-analytic in an open `Ω ⊆ ℝᵐ`, the series (5)

`CK[A₀, A₁](x) = A₀(x) + x₀A₁(x) − ∑_{n ≥ 2} (−x₀)ⁿ/n! (∑_{j=0}^{n−2} ∂ₓ^{n−j−1}A₀∂ₓ^{j+1} + ∑_{j=0}^{n−1} ∂ₓ^{n−j−1}A₁∂ₓ^j)`

(`inframonogenicCK`) is inframonogenic in an `x₀`-normal open neighbourhood of `Ω` in `ℝ^{m+1}`, with
`CK[A₀, A₁](0, x) = A₀(x)` and `∂₀CK[A₀, A₁](0, x) = A₁(x)` (`inframonogenicCK_theorem`); the series
converges absolutely there.

## The proof

Not the source's majorant estimate. The Cauchy problem is the first-order system
`∂₀F = G − F∂ₓ`, `∂₀G = −∂ₓG` (`G = F∂`), with data `(A₀, A₁ + A₀∂ₓ)`, solved near each `(0, y)` by
the Cauchy–Kowalevski theorem with a zeroth-order term (`cauchyKowalevski_linear_add`), the
solution analytic (`exists_local_inframonogenic_solution`). The time-Taylor coefficients of any
analytic inframonogenic `F` satisfy the recurrence of [MPS09, p. 3]
(`iterate_time_slice_recurrence`), so they are the coefficients (4) of its data
(`eqOn_of_sandwich_recurrence`), and the Taylor series in `x₀` converges to `F` on a box around
`(0, y)` (`exists_hasSum_iterate_directionalDeriv`). Hence `CK[A₀, A₁]` is near each `(0, y)` an
analytic inframonogenic function (`exists_hasSum_inframonogenicCKCoeff`), and an `x₀`-normal
neighbourhood fits inside the union of the boxes (`exists_isX0NormalNhd_subset`).

The same argument gives the monogenic special cases of p. 4: `CK[A₀, −∂ₓA₀]` is the series
`∑ₙ (−x₀)ⁿ/n! ∂ₓⁿA₀`, the left monogenic CK extension of `A₀`, and `CK[A₀, −A₀∂ₓ]` the right one
(`inframonogenicCK_neg_smoothDirac`, `inframonogenicCK_neg_smoothRightDirac`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset Metric
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "dᵢ" j:max => ((0 : ℝ), standardBasisVector (n := n) j)
local notation "𝒯" => directionalDeriv ((1 : ℝ), (0 : EuclideanPoint _))
local notation "ℒ" => ckCoordSpatialOp cliffordCoordinateMulι
local notation "ℛ" => ckCoordSpatialOp cliffordCoordinateMulιRight

/-! ## The series (5) -/

/-- **[MPS09, p. 4, (5)]**: `CK[A₀, A₁](x₀, x) = A₀(x) + x₀A₁(x) −
∑_{n ≥ 2} (−x₀)ⁿ/n! (∑_{j=0}^{n−2} ∂ₓ^{n−j−1}A₀∂ₓ^{j+1} + ∑_{j=0}^{n−1} ∂ₓ^{n−j−1}A₁∂ₓ^j)`, the sum
over `n = k + 2`, `k ≥ 0`, taken in coordinates. -/
def inframonogenicCK (A₀ A₁ : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  A₀ p.2 + p.1 • A₁ p.2 - (𝔈).symm (∑' k : ℕ, ((-p.1) ^ (k + 2) / ((k + 2)! : ℝ)) •
    𝔈 (∑ j ∈ range (k + 1), smoothDiracSandwich (k + 1 - j) (j + 1) A₀ p.2 +
      ∑ j ∈ range (k + 2), smoothDiracSandwich (k + 1 - j) j A₁ p.2))

variable {A₀ A₁ : EuclideanPoint n → EuclideanCliffordAlgebra n}

/-- **[MPS09, (1)]**: `CK[A₀, A₁](0, x) = A₀(x)`. -/
theorem inframonogenicCK_zero_fst (x : EuclideanPoint n) :
    inframonogenicCK A₀ A₁ ((0 : ℝ), x) = A₀ x := by
  simp [inframonogenicCK]

/-- The terms of (5) are the terms `x₀ⁿ Aₙ(x)`, `n ≥ 2`, of (3). -/
theorem pow_smul_inframonogenicCKCoeff_add_two (t : ℝ) (x : EuclideanPoint n) (k : ℕ) :
    t ^ (k + 2) • 𝔈 (inframonogenicCKCoeff A₀ A₁ (k + 2) x) =
      -(((-t) ^ (k + 2) / ((k + 2)! : ℝ)) •
        𝔈 (∑ j ∈ range (k + 1), smoothDiracSandwich (k + 1 - j) (j + 1) A₀ x +
          ∑ j ∈ range (k + 2), smoothDiracSandwich (k + 1 - j) j A₁ x)) := by
  simp only [inframonogenicCKCoeff, map_smul, smul_smul, ← neg_smul]
  congr 1
  rw [neg_pow t, show (k + 1 + 1 : ℕ) = k + 2 from rfl]
  ring

/-- **The series (5) is the series (3)** `∑ₙ x₀ⁿ Aₙ(x)` where the latter converges. -/
theorem inframonogenicCK_eq_of_hasSum {t : ℝ} {x : EuclideanPoint n}
    {S : EuclideanCliffordCoordinates n}
    (h : HasSum (fun k => t ^ k • 𝔈 (inframonogenicCKCoeff A₀ A₁ k x)) S) :
    inframonogenicCK A₀ A₁ (t, x) = (𝔈).symm S := by
  have h2 := (hasSum_nat_add_iff' 2).2 h
  simp only [pow_smul_inframonogenicCKCoeff_add_two] at h2
  have h3 := h2.neg
  simp only [neg_neg] at h3
  apply (𝔈).injective
  rw [inframonogenicCK, h3.tsum_eq]
  simp [Finset.sum_range_succ, map_add, map_smul]

/-! ## Analytic data -/

section Analytic

variable {Ω : Set (EuclideanPoint n)} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}

private theorem analyticAt_fderiv_apply {a : EuclideanPoint n → EuclideanCliffordCoordinates n}
    {x : EuclideanPoint n} (ha : AnalyticAt ℝ (fderiv ℝ a) x) (v : EuclideanPoint n) :
    AnalyticAt ℝ (fun y => fderiv ℝ a y v) x :=
  ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) v).analyticAt _).comp ha

/-- `∂ₓf` is real-analytic where `f` is. -/
theorem analyticOnNhd_cliffordCoordinates_smoothDirac
    (hf : AnalyticOnNhd ℝ (cliffordCoordinates f) Ω) (hΩ : IsOpen Ω) :
    AnalyticOnNhd ℝ (cliffordCoordinates (smoothDirac f)) Ω := by
  have h : AnalyticOnNhd ℝ (fun x => ∑ j, cliffordCoordinateMulι j
      (fderiv ℝ (cliffordCoordinates f) x (standardBasisVector j))) Ω := fun x hx =>
    Finset.analyticAt_fun_sum _ fun j _ => ((cliffordCoordinateMulι j).analyticAt _).comp
      (analyticAt_fderiv_apply (hf.fderiv x hx) _)
  refine fun x hx => (h x hx).congr ?_
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact (euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv
    (hf y hy).differentiableAt).symm

/-- `f∂ₓ` is real-analytic where `f` is. -/
theorem analyticOnNhd_cliffordCoordinates_smoothRightDirac
    (hf : AnalyticOnNhd ℝ (cliffordCoordinates f) Ω) (hΩ : IsOpen Ω) :
    AnalyticOnNhd ℝ (cliffordCoordinates (smoothRightDirac f)) Ω := by
  have h : AnalyticOnNhd ℝ (fun x => ∑ j, cliffordCoordinateMulιRight j
      (fderiv ℝ (cliffordCoordinates f) x (standardBasisVector j))) Ω := fun x hx =>
    Finset.analyticAt_fun_sum _ fun j _ => ((cliffordCoordinateMulιRight j).analyticAt _).comp
      (analyticAt_fderiv_apply (hf.fderiv x hx) _)
  refine fun x hx => (h x hx).congr ?_
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact (euclideanCliffordCoordinateEquiv_smoothRightDirac_eq_sum_fderiv
    (hf y hy).differentiableAt).symm

theorem cliffordSmoothOn_of_analyticOnNhd (hf : AnalyticOnNhd ℝ (cliffordCoordinates f) Ω)
    (hΩ : IsOpen Ω) : CliffordSmoothOn f Ω :=
  hf.contDiffOn hΩ.uniqueDiffOn

end Analytic

/-! ## Local solutions of the Cauchy problem -/

section Local

/-- The coordinates `V × V` of the pair `(F, G)`. -/
private abbrev ι2 (n : ℕ) := Finset (Fin n) ⊕ Finset (Fin n)

private def pairEquiv (n : ℕ) :
    (ι2 n → ℝ) ≃L[ℝ] EuclideanCliffordCoordinates n × EuclideanCliffordCoordinates n :=
  (LinearEquiv.sumArrowLequivProdArrow (Finset (Fin n)) (Finset (Fin n)) ℝ ℝ).toContinuousLinearEquiv

private def pr₁ (n : ℕ) : (ι2 n → ℝ) →L[ℝ] EuclideanCliffordCoordinates n :=
  (ContinuousLinearMap.fst ℝ _ _).comp (pairEquiv n).toContinuousLinearMap

private def pr₂ (n : ℕ) : (ι2 n → ℝ) →L[ℝ] EuclideanCliffordCoordinates n :=
  (ContinuousLinearMap.snd ℝ _ _).comp (pairEquiv n).toContinuousLinearMap

/-- `Aⱼ(Φ, Ψ) = (−NⱼΦ, −MⱼΨ)`. -/
private def sysA (j : Fin n) : (ι2 n → ℝ) →L[ℝ] (ι2 n → ℝ) :=
  (pairEquiv n).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.prodMap (-cliffordCoordinateMulιRight j) (-cliffordCoordinateMulι j)).comp
      (pairEquiv n).toContinuousLinearMap)

/-- `B(Φ, Ψ) = (Ψ, 0)`. -/
private def sysB : (ι2 n → ℝ) →L[ℝ] (ι2 n → ℝ) :=
  (pairEquiv n).symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (pairEquiv n).toContinuousLinearMap)

private theorem pr₁_sysA (j : Fin n) (w : ι2 n → ℝ) :
    pr₁ n (sysA j w) = -cliffordCoordinateMulιRight j (pr₁ n w) := by
  simp [pr₁, sysA]

private theorem pr₂_sysA (j : Fin n) (w : ι2 n → ℝ) :
    pr₂ n (sysA j w) = -cliffordCoordinateMulι j (pr₂ n w) := by
  simp [pr₂, sysA]

private theorem pr₁_sysB (w : ι2 n → ℝ) : pr₁ n (sysB w) = pr₂ n w := by
  simp [pr₁, pr₂, sysB]

private theorem pr₂_sysB (w : ι2 n → ℝ) : pr₂ n (sysB w) = 0 := by
  simp [pr₂, sysB]

/-- `(t, x) ↦ (σ⁻¹ x, t)`, the linear part of the chart. -/
private def chartL (n : ℕ) : ℝ × EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
  ((ckSpaceCoord (n := n)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
    (ContinuousLinearMap.fst ℝ ℝ _)

private theorem chartL_time : chartL n ((1 : ℝ), (0 : EuclideanPoint n)) = (0, 1) := by
  simp [chartL]

private theorem chartL_space (j : Fin n) :
    chartL n (dᵢ j) = (EuclideanSpace.single j 1, 0) := by
  have h : (ckSpaceCoord (n := n)).symm (standardBasisVector j) = EuclideanSpace.single j 1 := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    funext i
    simp [ckSpaceCoord, standardBasisVector, Pi.single_apply]
  simp [chartL, h]

/-- The derivative of `L ∘ u ∘ τ`, `τ(q) = chartL (q − (0, y))`. -/
private theorem directionalDeriv_chart {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : (ι2 n → ℝ) →L[ℝ] W) {u : EuclideanSpace ℝ (Fin n) × ℝ → (ι2 n → ℝ)}
    (y : EuclideanPoint n) {q : ℝ × EuclideanPoint n}
    (hu : DifferentiableAt ℝ u (chartL n (q - ((0 : ℝ), y)))) (v : ℝ × EuclideanPoint n) :
    directionalDeriv v (fun r => L (u (chartL n (r - ((0 : ℝ), y))))) q =
      L (fderiv ℝ u (chartL n (q - ((0 : ℝ), y))) (chartL n v)) := by
  have h := L.hasFDerivAt.comp q (hu.hasFDerivAt.comp q
    ((chartL n).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const ((0 : ℝ), y))))
  simp only [directionalDeriv]
  rw [show (fun r => L (u (chartL n (r - ((0 : ℝ), y))))) =
    (⇑L ∘ u ∘ (⇑(chartL n) ∘ fun x => id x - ((0 : ℝ), y))) from rfl, h.fderiv]
  simp

variable {A₀ A₁ : EuclideanPoint n → EuclideanCliffordAlgebra n}

/-- **Local solutions of the Cauchy problem** [MPS09, p. 2, (1)–(2)]: for `A₀`, `A₁` analytic at
`y`, some `Φ` analytic on an open `W ∋ (0, y)` has `∂Φ∂ = 0` on `W` (in coordinates) and the data
`Φ(0, x) = A₀(x)`, `∂₀Φ(0, x) = A₁(x)` where `(0, x) ∈ W`: the first-order system
`∂₀Φ = Ψ − Φ∂ₓ`, `∂₀Ψ = −∂ₓΨ` with data `(A₀, A₁ + A₀∂ₓ)`, solved by Cauchy–Kowalevski. -/
theorem exists_local_inframonogenic_solution {y : EuclideanPoint n}
    (h₀ : AnalyticAt ℝ (cliffordCoordinates A₀) y) (h₁ : AnalyticAt ℝ (cliffordCoordinates A₁) y) :
    ∃ W : Set (ℝ × EuclideanPoint n), IsOpen W ∧ ((0 : ℝ), y) ∈ W ∧
      ∃ Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n, AnalyticOnNhd ℝ Φ W ∧
        EqOn (ckCoordSandwich Φ) 0 W ∧
        ∀ x, ((0 : ℝ), x) ∈ W → Φ ((0 : ℝ), x) = 𝔈 (A₀ x) ∧ 𝒯 Φ ((0 : ℝ), x) = 𝔈 (A₁ x) := by
  -- the right Dirac operator of `A₀` is analytic at `y`
  obtain ⟨ρ, hρ, hρa⟩ := h₀.exists_ball_analyticOnNhd
  have hR₀ : AnalyticAt ℝ (cliffordCoordinates (smoothRightDirac A₀)) y :=
    analyticOnNhd_cliffordCoordinates_smoothRightDirac hρa isOpen_ball y (mem_ball_self hρ)
  set σ := ckSpaceCoord (n := n)
  set aff : EuclideanSpace ℝ (Fin n) → EuclideanPoint n := fun ξ => y + σ ξ
  have haff : ∀ {g : EuclideanPoint n → EuclideanCliffordCoordinates n}, AnalyticAt ℝ g y →
      AnalyticAt ℝ (fun ξ => g (aff ξ)) 0 := fun hg =>
    hg.comp_of_eq (analyticAt_const.add (σ.toContinuousLinearMap.analyticAt 0)) (by simp [aff])
  set u₀ : EuclideanSpace ℝ (Fin n) → (ι2 n → ℝ) := fun ξ => (pairEquiv n).symm
    (𝔈 (A₀ (aff ξ)), 𝔈 (A₁ (aff ξ)) + 𝔈 (smoothRightDirac A₀ (aff ξ)))
  have hu₀ : AnalyticAt ℝ u₀ 0 :=
    ((pairEquiv n).symm.toContinuousLinearMap.analyticAt _).comp
      ((haff h₀).prod ((haff h₁).add (haff hR₀)))
  obtain ⟨U, hUo, hU0, u, hu, huD, huP⟩ := cauchyKowalevski_linear_add
    (fun j _ => sysA j) (fun _ => sysB) u₀ (fun _ => analyticAt_const) analyticAt_const hu₀
  set τ : ℝ × EuclideanPoint n → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun r => chartL n (r - ((0 : ℝ), y))
  have hτc : Continuous τ := (chartL n).continuous.comp (continuous_id.sub continuous_const)
  set W := τ ⁻¹' U
  have hWo : IsOpen W := hUo.preimage hτc
  have hτ0 : ∀ x : EuclideanPoint n, τ ((0 : ℝ), x) = (σ.symm (x - y), 0) := fun x => by
    simp [τ, chartL, σ]
  have hτy : τ ((0 : ℝ), y) = 0 := by rw [hτ0, sub_self, map_zero]; rfl
  set Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n := fun r => pr₁ n (u (τ r))
  set Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n := fun r => pr₂ n (u (τ r))
  have hτa : ∀ r, AnalyticAt ℝ τ r := fun r =>
    ((chartL n).analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have huτ : ∀ r ∈ W, AnalyticAt ℝ (fun r => u (τ r)) r := fun r hr =>
    (hu _ hr).comp (hτa r)
  have hΦa : AnalyticOnNhd ℝ Φ W := fun r hr => ((pr₁ n).analyticAt _).comp (huτ r hr)
  have hΨa : AnalyticOnNhd ℝ Ψ W := fun r hr => ((pr₂ n).analyticAt _).comp (huτ r hr)
  have hΦs : ContDiffOn ℝ ∞ Φ W := hΦa.contDiffOn hWo.uniqueDiffOn
  have hΨs : ContDiffOn ℝ ∞ Ψ W := hΨa.contDiffOn hWo.uniqueDiffOn
  -- the system on `W`
  have hd : ∀ (L : (ι2 n → ℝ) →L[ℝ] EuclideanCliffordCoordinates n) r, r ∈ W →
      ∀ v, directionalDeriv v (fun r => L (u (τ r))) r = L (fderiv ℝ u (τ r) (chartL n v)) :=
    fun L r hr v => directionalDeriv_chart L y (hu _ hr).differentiableAt v
  have hdΦ : ∀ r ∈ W, ∀ v, directionalDeriv v Φ r = pr₁ n (fderiv ℝ u (τ r) (chartL n v)) :=
    fun r hr v => hd (pr₁ n) r hr v
  have hdΨ : ∀ r ∈ W, ∀ v, directionalDeriv v Ψ r = pr₂ n (fderiv ℝ u (τ r) (chartL n v)) :=
    fun r hr v => hd (pr₂ n) r hr v
  have hΦt : EqOn (𝒯 Φ) (fun r => Ψ r - ℛ Φ r) W := fun r hr => by
    simp only [ckCoordSpatialOp, hdΦ r hr, chartL_time, chartL_space]
    rw [huP _ hr, map_add, map_sum, pr₁_sysB]
    simp only [pr₁_sysA, Finset.sum_neg_distrib, Ψ]
    abel
  have hΨt : EqOn (𝒯 Ψ) (fun r => -ℒ Ψ r) W := fun r hr => by
    simp only [ckCoordSpatialOp, hdΨ r hr, chartL_time, chartL_space]
    rw [huP _ hr, map_add, map_sum, pr₂_sysB]
    simp only [pr₂_sysA, Finset.sum_neg_distrib, add_zero]
  have hdiff : ∀ {Θ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n},
      ContDiffOn ℝ ∞ Θ W → ∀ r ∈ W, DifferentiableAt ℝ Θ r := fun hΘ r hr =>
    (hΘ.contDiffAt (hWo.mem_nhds hr)).differentiableAt (by simp)
  have hRs : ContDiffOn ℝ ∞ (ℛ Φ) W := contDiffOn_ckCoordSpatialOp hWo hΦs
  refine ⟨W, hWo, show τ ((0 : ℝ), y) ∈ U by rw [hτy]; exact hU0, Φ, hΦa, fun r hr => ?_,
    fun x hx => ?_⟩
  · -- `∂Φ∂ = L(−Ψ + D₀Φ + RΦ) = 0`
    have h1 : 𝒯 (𝒯 Φ) r = -ℒ Ψ r - ℛ (𝒯 Φ) r := by
      rw [directionalDeriv_eqOn hWo hΦt _ hr,
        directionalDeriv_sub_apply (hdiff hΨs r hr) (hdiff hRs r hr), hΨt hr,
        directionalDeriv_ckCoordSpatialOp hWo hΦs _ hr]
    have h2 : ℒ (𝒯 Φ) r = ℒ Ψ r - ℒ (ℛ Φ) r := by
      rw [ckCoordSpatialOp_eqOn hWo hΦt hr]
      simp only [sub_eq_add_neg]
      rw [ckCoordSpatialOp_add_apply (Φ := Ψ) (Ψ := fun r => -ℛ Φ r) (hdiff hΨs r hr)
        (hdiff hRs r hr).neg, ckCoordSpatialOp_neg_apply]
    simp only [ckCoordSandwich, Pi.zero_apply]
    rw [h1, h2]
    abel
  · -- the data
    have hΦ0 : ∀ z, ((0 : ℝ), z) ∈ W → Φ ((0 : ℝ), z) = 𝔈 (A₀ z) := fun z hz => by
      have hz' : τ ((0 : ℝ), z) ∈ U := hz
      rw [hτ0] at hz'
      simp only [Φ, hτ0, huD _ hz', u₀, pr₁]
      simp [aff, σ]
    have hx' : τ ((0 : ℝ), x) ∈ U := hx
    rw [hτ0] at hx'
    have hΨ0 : Ψ ((0 : ℝ), x) = 𝔈 (A₁ x) + 𝔈 (smoothRightDirac A₀ x) := by
      simp only [Ψ, hτ0, huD _ hx', u₀, pr₂]
      simp [aff, σ]
    refine ⟨hΦ0 x hx, ?_⟩
    -- `RΦ(0, x) = A₀∂ₓ(x)`, the slice of `Φ` being `A₀` near `x`
    set B : Set (EuclideanPoint n) := {z | ((0 : ℝ), z) ∈ W}
    have hBo : IsOpen B := hWo.preimage (continuous_const.prodMk continuous_id)
    have hslice : EqOn (ckTimeZeroSlice Φ) A₀ B := fun z hz => by
      simp [ckTimeZeroSlice, hΦ0 z hz]
    have hR : ℛ Φ ((0 : ℝ), x) = 𝔈 (smoothRightDirac A₀ x) := by
      rw [ckCoordSpatialOp_zero_fst (hdiff hΦs _ hx),
        ← euclideanCliffordCoordinateEquiv_smoothRightDirac_eq_sum_fderiv
          (differentiableAt_ckTimeZeroSlice (hdiff hΦs _ hx)),
        smoothRightDirac_eqOn_of_eqOn hBo hslice hx]
    rw [hΦt hx]
    beta_reduce
    rw [hΨ0, hR, add_sub_cancel_right]

end Local

/-! ## The time-Taylor coefficients of an inframonogenic function -/

section Identification

variable {A₀ A₁ : EuclideanPoint n → EuclideanCliffordAlgebra n} {W : Set (ℝ × EuclideanPoint n)}
  {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} {Ω : Set (EuclideanPoint n)}

/-- **The time-Taylor coefficients of an inframonogenic function are the coefficients (4) of its
data**: if `Φ` is smooth on an open `W` with `∂Φ∂ = 0` there, `Φ(0, x) = A₀(x)` and
`∂₀Φ(0, x) = A₁(x)` on an open `Ω` with `{0} × Ω ⊆ W`, `A₀`, `A₁` smooth on `Ω`, then
`∂₀ᵏΦ(0, x) = k! Aₖ(x)` on `Ω`. -/
theorem iterate_directionalDeriv_zero_fst_eq (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hS : EqOn (ckCoordSandwich Φ) 0 W) (hΩ : IsOpen Ω) (hA₀ : CliffordSmoothOn A₀ Ω)
    (hA₁ : CliffordSmoothOn A₁ Ω) (hΩW : ∀ x ∈ Ω, ((0 : ℝ), x) ∈ W)
    (h₀ : ∀ x ∈ Ω, Φ ((0 : ℝ), x) = 𝔈 (A₀ x)) (h₁ : ∀ x ∈ Ω, 𝒯 Φ ((0 : ℝ), x) = 𝔈 (A₁ x))
    (k : ℕ) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    (𝒯^[k] Φ) ((0 : ℝ), x) = (k ! : ℝ) • 𝔈 (inframonogenicCKCoeff A₀ A₁ k x) := by
  have key := eqOn_factorial_smul_inframonogenicCKCoeff hΩ hA₀ hA₁
    (u := fun k => ckTimeZeroSlice (𝒯^[k] Φ))
    (fun k x hx => iterate_time_slice_recurrence hW hΦ hS k (hΩW x hx))
    (fun x hx => by simp [ckTimeZeroSlice, h₀ x hx]) (fun x hx => by simp [ckTimeZeroSlice, h₁ x hx]) k
  have h := congrArg (𝔈) (key hx)
  simpa [ckTimeZeroSlice, map_smul] using h

/-- **The series (3) converges to an analytic inframonogenic function with the data `A₀`,
`A₁`** on a box around `(0, y)`, absolutely. -/
theorem exists_hasSum_inframonogenicCKCoeff (hW : IsOpen W) (hΦ : AnalyticOnNhd ℝ Φ W)
    (hS : EqOn (ckCoordSandwich Φ) 0 W) (hΩ : IsOpen Ω) (hA₀ : CliffordSmoothOn A₀ Ω)
    (hA₁ : CliffordSmoothOn A₁ Ω) (hΩW : ∀ x ∈ Ω, ((0 : ℝ), x) ∈ W)
    (h₀ : ∀ x ∈ Ω, Φ ((0 : ℝ), x) = 𝔈 (A₀ x)) (h₁ : ∀ x ∈ Ω, 𝒯 Φ ((0 : ℝ), x) = 𝔈 (A₁ x))
    {y : EuclideanPoint n} (hy : y ∈ Ω) :
    ∃ r > 0, ball ((0 : ℝ), y) r ⊆ W ∧ ball y r ⊆ Ω ∧ ∀ p ∈ ball ((0 : ℝ), y) r,
      HasSum (fun k => p.1 ^ k • 𝔈 (inframonogenicCKCoeff A₀ A₁ k p.2)) (Φ p) ∧
        Summable fun k => ‖p.1 ^ k • 𝔈 (inframonogenicCKCoeff A₀ A₁ k p.2)‖ := by
  have hΦs : ContDiffOn ℝ ∞ Φ W := hΦ.contDiffOn hW.uniqueDiffOn
  obtain ⟨r₁, hr₁, hT⟩ := exists_hasSum_iterate_directionalDeriv (hΦ _ (hΩW y hy))
  obtain ⟨r₂, hr₂, hW₂⟩ := Metric.isOpen_iff.1 hW _ (hΩW y hy)
  obtain ⟨r₃, hr₃, hΩ₃⟩ := Metric.isOpen_iff.1 hΩ _ hy
  set r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  refine ⟨r, hr, (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hW₂,
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hΩ₃, fun p hp => ?_⟩
  have hp' : |p.1| < r ∧ ‖p.2 - y‖ < r := by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_eq_norm] at hp
    exact ⟨(le_max_left _ _).trans_lt hp, (le_max_right _ _).trans_lt hp⟩
  have hx : p.2 ∈ Ω := hΩ₃ (by
    rw [mem_ball, dist_eq_norm]
    exact hp'.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hs, hsum⟩ := hT p.2 (hp'.2.trans_le (min_le_left _ _)) p.1
    (hp'.1.trans_le (min_le_left _ _))
  have hterm : ∀ k, (p.1 ^ k / k ! : ℝ) • (𝒯^[k] Φ) ((0 : ℝ), p.2) =
      p.1 ^ k • 𝔈 (inframonogenicCKCoeff A₀ A₁ k p.2) := fun k => by
    rw [iterate_directionalDeriv_zero_fst_eq hW hΦs hS hΩ hA₀ hA₁ hΩW h₀ h₁ k hx, smul_smul]
    congr 1
    have : (k ! : ℝ) ≠ 0 := by positivity
    field_simp
  simp only [hterm] at hs hsum
  exact ⟨hs, hsum⟩

end Identification

/-! ## Theorem 1 -/

section Theorem

variable {A₀ A₁ : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}

/-- `∂Φ∂` only sees `Φ` on an open set. -/
theorem ckCoordSandwich_eqOn {W : Set (ℝ × EuclideanPoint n)} (hW : IsOpen W)
    {Φ Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (h : EqOn Φ Ψ W) :
    EqOn (ckCoordSandwich Φ) (ckCoordSandwich Ψ) W := fun q hq => by
  have hT := directionalDeriv_eqOn hW h ((1 : ℝ), (0 : EuclideanPoint n))
  simp only [ckCoordSandwich, directionalDeriv_eqOn hW hT _ hq, ckCoordSpatialOp_eqOn hW hT hq,
    ckCoordSpatialOp_eqOn hW (ckCoordSpatialOp_eqOn hW h) hq]

/-- **The local structure of `CK[A₀, A₁]`**: near each `(0, y)`, `y ∈ Ω`, the series (5) is an
analytic inframonogenic function with the data `A₀`, `A₁`, and the series (3) converges to it
absolutely. -/
theorem exists_ball_inframonogenicCK (hΩ : IsOpen Ω)
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω)
    (hA₁ : AnalyticOnNhd ℝ (cliffordCoordinates A₁) Ω) {y : EuclideanPoint n} (hy : y ∈ Ω) :
    ∃ r > 0, ball y r ⊆ Ω ∧
      AnalyticOnNhd ℝ (ckCoordinates (inframonogenicCK A₀ A₁)) (ball ((0 : ℝ), y) r) ∧
      EqOn (ckCoordSandwich (ckCoordinates (inframonogenicCK A₀ A₁))) 0 (ball ((0 : ℝ), y) r) ∧
      (∀ x, ((0 : ℝ), x) ∈ ball ((0 : ℝ), y) r →
        𝒯 (ckCoordinates (inframonogenicCK A₀ A₁)) ((0 : ℝ), x) = 𝔈 (A₁ x)) ∧
      ∀ p ∈ ball ((0 : ℝ), y) r,
        HasSum (fun k => p.1 ^ k • 𝔈 (inframonogenicCKCoeff A₀ A₁ k p.2))
          (𝔈 (inframonogenicCK A₀ A₁ p)) ∧
        Summable fun k => ‖p.1 ^ k • 𝔈 (inframonogenicCKCoeff A₀ A₁ k p.2)‖ := by
  obtain ⟨W, hWo, hyW, Φ, hΦ, hS, hD⟩ := exists_local_inframonogenic_solution (hA₀ y hy) (hA₁ y hy)
  set Ω' := Ω ∩ {x | ((0 : ℝ), x) ∈ W}
  have hΩ'o : IsOpen Ω' := hΩ.inter (hWo.preimage (continuous_const.prodMk continuous_id))
  obtain ⟨r, hr, hrW, hrΩ, hsum⟩ := exists_hasSum_inframonogenicCKCoeff hWo hΦ hS hΩ'o
    (cliffordSmoothOn_of_analyticOnNhd (hA₀.mono inter_subset_left) hΩ'o)
    (cliffordSmoothOn_of_analyticOnNhd (hA₁.mono inter_subset_left) hΩ'o) (fun x hx => hx.2)
    (fun x hx => (hD x hx.2).1) (fun x hx => (hD x hx.2).2) (y := y) ⟨hy, hyW⟩
  set B := ball ((0 : ℝ), y) r
  have hBo : IsOpen B := isOpen_ball
  have heq : EqOn (ckCoordinates (inframonogenicCK A₀ A₁)) Φ B := fun p hp => by
    have h := inframonogenicCK_eq_of_hasSum (A₀ := A₀) (A₁ := A₁) (hsum p hp).1
    simp only [ckCoordinates, Prod.mk.eta] at h ⊢
    rw [h, LinearEquiv.apply_symm_apply]
  refine ⟨r, hr, hrΩ.trans inter_subset_left, fun p hp => ?_, fun p hp => ?_, fun x hx => ?_,
    fun p hp => ?_⟩
  · exact (hΦ p (hrW hp)).congr (eventuallyEq_of_mem (hBo.mem_nhds hp) heq.symm)
  · rw [ckCoordSandwich_eqOn hBo heq hp]
    exact hS (hrW hp)
  · rw [directionalDeriv_eqOn hBo heq _ hx]
    exact (hD x (hrW hx)).2
  · refine ⟨?_, (hsum p hp).2⟩
    have h := heq hp
    simp only [ckCoordinates] at h
    rw [h]
    exact (hsum p hp).1

/-- **[MPS09, Theorem 1, p. 4]**: for `A₀`, `A₁` real-analytic in an open `Ω ⊆ ℝᵐ`, the function
`CK[A₀, A₁]` given by (5) is inframonogenic (indeed smooth) in an `x₀`-normal open neighbourhood
`U` of `Ω` in `ℝ^{m+1}` and satisfies (1)–(2); the series (3) converges absolutely on `U`. -/
theorem inframonogenicCK_theorem (hΩ : IsOpen Ω)
    (hA₀ : AnalyticOnNhd ℝ (cliffordCoordinates A₀) Ω)
    (hA₁ : AnalyticOnNhd ℝ (cliffordCoordinates A₁) Ω) :
    ∃ U, IsX0NormalNhd Ω U ∧ CKInframonogenicOn (inframonogenicCK A₀ A₁) U ∧
      ContDiffOn ℝ ∞ (ckCoordinates (inframonogenicCK A₀ A₁)) U ∧
      (∀ x ∈ Ω, inframonogenicCK A₀ A₁ ((0 : ℝ), x) = A₀ x) ∧
      (∀ x ∈ Ω, smoothCKTimeDerivative (inframonogenicCK A₀ A₁) ((0 : ℝ), x) = A₁ x) ∧
      ∀ p ∈ U, HasSum (fun k => p.1 ^ k • 𝔈 (inframonogenicCKCoeff A₀ A₁ k p.2))
          (𝔈 (inframonogenicCK A₀ A₁ p)) ∧
        Summable fun k => ‖p.1 ^ k • 𝔈 (inframonogenicCKCoeff A₀ A₁ k p.2)‖ := by
  have hloc := fun y (hy : y ∈ Ω) => exists_ball_inframonogenicCK hΩ hA₀ hA₁ hy
  choose! r hr hrΩ hra hrS hrT hrsum using hloc
  set B : EuclideanPoint n → Set (ℝ × EuclideanPoint n) := fun y => ball ((0 : ℝ), y) (r y)
  set U₀ := ⋃ y ∈ Ω, B y
  have hU₀ : IsOpen U₀ := isOpen_biUnion fun _ _ => isOpen_ball
  have hcd : ∀ y ∈ Ω, ContDiffOn ℝ ∞ (ckCoordinates (inframonogenicCK A₀ A₁)) (B y) :=
    fun y hy => (hra y hy).contDiffOn isOpen_ball.uniqueDiffOn
  have hcd₀ : ContDiffOn ℝ ∞ (ckCoordinates (inframonogenicCK A₀ A₁)) U₀ := by
    refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 hp
    exact ⟨B y, isOpen_ball, hpy, (hcd y hy).mono inter_subset_right⟩
  have hinf : ∀ y ∈ Ω, CKInframonogenicOn (inframonogenicCK A₀ A₁) (B y) := fun y hy =>
    (ckInframonogenicOn_iff isOpen_ball (hcd y hy)).2 (hrS y hy)
  obtain ⟨U, hUU, hU⟩ := exists_isX0NormalNhd_subset hΩ hU₀ fun x hx =>
    mem_biUnion hx (mem_ball_self (hr x hx))
  have hmem : ∀ p ∈ U, ∃ y ∈ Ω, p ∈ B y := fun p hp => by
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hUU hp)
    exact ⟨y, hy, h⟩
  refine ⟨U, hU, ⟨(hcd₀.mono hUU).of_le (by simp), fun p hp => ?_⟩, hcd₀.mono hUU,
    fun x _ => inframonogenicCK_zero_fst x, fun x hx => ?_, fun p hp => ?_⟩
  · obtain ⟨y, hy, hpy⟩ := hmem p hp
    exact (hinf y hy).2 p hpy
  · have hx0 : ((0 : ℝ), x) ∈ B x := mem_ball_self (hr x hx)
    apply (𝔈).injective
    rw [coord_smoothCKTimeDerivative ((hcd x hx).differentiableOn (by simp) _ hx0 |>.differentiableAt
      (isOpen_ball.mem_nhds hx0))]
    exact hrT x hx x hx0
  · obtain ⟨y, hy, hpy⟩ := hmem p hp
    exact hrsum y hy p hpy

end Theorem

end CliffordAnalysis
