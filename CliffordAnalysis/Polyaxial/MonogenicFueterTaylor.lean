/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.BlockFueterBasis
public import CliffordAnalysis.Polyaxial.SeparatelyMonogenicTaylorDerivatives

/-!
# The Taylor series of a monogenic function in the Fueter basis of one block

**Theorem 3.3.2** of [DSS92, II.3.3, p. 246] for one block (`n = 1`), with the coefficients of its
"Moreover" and its uniqueness: a function `f` monogenic in a ball `B(0, R) ⊆ ℝ^{a+1}` is
`f(x) = ∑ₖ (1/k!) ∑_{l ∈ {1,…,a}^k} V_l(x) ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} f(0)`, and these are the only
coefficients, symmetric in the word, for which such an expansion holds. Values are in a
finite-dimensional real normed space `W` on which `Cl_{0,a+1}` acts through `ρ`, as in
`Harmonic/Polyaxial/SeparatelyMonogenicCauchy.lean`; [BDS82, 11.3] is the same expansion in the model
`ℝ × ℝⁿ` (`FunctionTheory/FueterSeriesCoefficients.lean`).

* `isDiagPoly_actFlux_taylorKernel` — the terms `Q_k f(x) = ∫_{|y|=R} κₖ(x, y) dσ_y f(y)` are
  homogeneous of degree `k` and monogenic (`exists_actFlux_taylorKernel_eq_diag`).
* `exists_hasSum_isDiagPoly_monogenic` — `f = ∑ₖ Q_k f` on `B(0, R)`, from the Cauchy formula
  (`actFlux_fundamentalSolution_sub`) and the expansion of the kernel
  (`hasSum_actFlux_taylorKernel`), and `∂_l Q_k f(0) = ∂_l f(0)` by termwise differentiation
  (`iteratedFDeriv_eq_of_hasSum_isDiagPoly`) under the bound `|Q_k f(x)| ≤ K (|x|/(θR))ᵏ sup |f|`
  (`exists_norm_actFlux_taylorKernel_le`).
* `hasSum_blockFueterPolynomial_blockTaylorCoeff` — **the expansion**, each `Q_k f` written in the
  Fueter basis (`IsDiagPoly.eq_sum_blockFueterPolynomial`).
* `IsDiagPoly.apply_smul` — `P(t x) = tᵏ P(x)`.
* `eq_blockTaylorCoeff_of_hasSum_blockFueterPolynomial` — **uniqueness**: homogeneous expansions
  coincide (`eq_zero_of_hasSum_bihomogeneous` with a trivial second factor), and the coefficients
  of a homogeneous term are its derivatives
  (`eq_blockTaylorCoeff_of_eq_sum_blockFueterPolynomial`).

## Deviations from the source

One block of dimension at least `2`, `f` of class `C¹` and monogenic on an open set containing
the closed ball `B̄(0, R)`, the series converging on the open ball; combinations are read as words
with weights `1/k!` and coefficient families symmetric in the word
(`Harmonic/Polyaxial/BlockFueterBasis.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The terms `Q_k f(x) = ∫_{|y|=R} κₖ(x, y) dσ_y f(y)` of the Taylor series of `f` monogenic on
a ball: homogeneous of degree `k` and monogenic. -/
theorem isDiagPoly_actFlux_taylorKernel (ha : 2 ≤ a + 1)
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) (k : ℕ) {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (a + 1) → W}
    (hh : Continuous fun u : unitSphere (a + 1) => f (0 + R • euclideanSpaceEquiv (a + 1) u)) :
    IsDiagPoly k (fun x => actFlux ρ 0 R (fun y => taylorKernel (a + 1) k x y) f) ∧
      ∀ y, actDirac ρ (fun x => actFlux ρ 0 R (fun y => taylorKernel (a + 1) k x y) f) y = 0 := by
  obtain ⟨N, hN, hD⟩ := exists_actFlux_taylorKernel_eq_diag ha ρ k hR hh
  refine ⟨⟨N, hN⟩, fun y => ?_⟩
  rw [show (fun x => actFlux ρ 0 R (fun y => taylorKernel (a + 1) k x y) f) =
    fun x => N fun _ => x from funext hN]
  exact hD y

/-- The homogeneous terms of a monogenic function on a ball: there are `Q_k`, homogeneous of
degree `k` and monogenic, with `f = ∑ₖ Q_k` on `B(0, R)` and with the derivatives of order `k` of
`Q_k` at the origin those of `f`. -/
theorem exists_hasSum_isDiagPoly_monogenic (ha : 2 ≤ a + 1)
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (a + 1) → W} {U : Set (EuclideanPoint (a + 1))} (hU : IsOpen U)
    (hsub : euclideanClosedBall 0 R ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hD : ∀ y ∈ U, actDirac ρ f y = 0) :
    ∃ Q : ℕ → EuclideanPoint (a + 1) → W,
      (∀ k, IsDiagPoly k (Q k) ∧ ∀ y, actDirac ρ (Q k) y = 0) ∧
      (∀ z ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R, HasSum (fun k => Q k z) (f z)) ∧
      ∀ k (l : Fin k → Fin a), blockTaylorCoeff l (Q k) = blockTaylorCoeff l f := by
  have hball : ∀ z : EuclideanPoint (a + 1), euclideanNorm z < R → z ∈ euclideanBall 0 R :=
    fun z hz => show euclideanNorm (z - 0) < R by rw [sub_zero]; exact hz
  have hh : Continuous fun u : unitSphere (a + 1) => f (0 + R • euclideanSpaceEquiv (a + 1) u) :=
    (hf.continuousOn.mono hsub).comp_continuous (by fun_prop)
      fun u => sphere_point_mem_euclideanClosedBall 0 hR.le u
  -- the terms and their sums
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → EuclideanPoint (a + 1) → W,
      Q = fun k x => actFlux ρ 0 R (fun y => taylorKernel (a + 1) k x y) f := ⟨_, rfl⟩
  have hQd : ∀ k, IsDiagPoly k (Q k) ∧ ∀ y, actDirac ρ (Q k) y = 0 := fun k => by
    rw [hQ]; exact isDiagPoly_actFlux_taylorKernel ha ρ k hR hh
  have hsum : ∀ z, euclideanNorm z < R → HasSum (fun k => Q k z) (f z) := fun z hz => by
    rw [hQ, ← actFlux_fundamentalSolution_sub ρ (hball z hz) hU hsub hf hD]
    exact hasSum_actFlux_taylorKernel ha ρ hR hz hh
  -- the bounds on `‖z‖ ≤ ε`, `|z| ≤ R/4`
  obtain ⟨K, hK, hb⟩ := exists_norm_actFlux_taylorKernel_le ha ρ hR (θ := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨H, hH⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = R / 4 / (((a + 1 : ℕ) : ℝ) + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hE : ∀ z : EuclideanPoint (a + 1), ‖z‖ ≤ ε → euclideanNorm z ≤ R / 4 :=
    fun z hz => (euclideanNorm_le_mul_norm z).trans <| by
      have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) + 1)
      refine this.trans_eq ?_
      rw [hε]
      field_simp
  have hbound : ∀ j z, ‖z‖ ≤ ε → ‖Q j z‖ ≤ (K * max H 0) * (1 / 2) ^ j := fun j z hz => by
    rw [hQ]
    refine (hb j z f (max H 0) fun u => (hH u trivial).trans (le_max_left _ _)).trans ?_
    have h1 : euclideanNorm z / (1 / 2 * R) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hE z hz]
    have h0 : 0 ≤ euclideanNorm z / (1 / 2 * R) :=
      div_nonneg (euclideanNorm_nonneg z) (by positivity)
    calc K * (euclideanNorm z / (1 / 2 * R)) ^ j * max H 0
        ≤ K * (1 / 2) ^ j * max H 0 := by gcongr
      _ = _ := by ring
  have hcoeff : ∀ k (l : Fin k → Fin a), blockTaylorCoeff l (Q k) = blockTaylorCoeff l f :=
    fun k l => by
    have h := iteratedFDeriv_eq_of_hasSum_isDiagPoly (fun j => (hQd j).1) hε0 (by norm_num)
      (by positivity) hbound (fun z hz => hsum z (by linarith [hE z hz.le])) k
    simp only [blockTaylorCoeff, h]
  exact ⟨Q, hQd, fun z hz => hsum z (by simpa [euclideanBall] using hz), hcoeff⟩

/-- **The Taylor series of a monogenic function in the Fueter basis** [DSS92, II.3.3,
Theorem 3.3.2, p. 246, for one block; BDS82, 11.3]: for `f` of class `C¹` and monogenic on an
open set containing `B̄(0, R) ⊆ ℝ^{a+1}`, `a + 1 ≥ 2`, and `|x| < R`,
`f(x) = ∑ₖ (1/k!) ∑_{l ∈ {1,…,a}^k} V_l(x) ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} f(0)`. -/
theorem hasSum_blockFueterPolynomial_blockTaylorCoeff (ha : 2 ≤ a + 1)
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {R : ℝ}
    {f : EuclideanPoint (a + 1) → W} {U : Set (EuclideanPoint (a + 1))} (hU : IsOpen U)
    (hsub : euclideanClosedBall 0 R ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hD : ∀ y ∈ U, actDirac ρ f y = 0) {x : EuclideanPoint (a + 1)}
    (hx : x ∈ euclideanBall 0 R) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
      ∑ l : Fin k → Fin a, ρ (blockFueterPolynomial l x) (blockTaylorCoeff l f)) (f x) := by
  have hR : 0 < R := (euclideanNorm_nonneg x).trans_lt (by simpa [euclideanBall] using hx)
  obtain ⟨Q, hQd, hsum, hcoeff⟩ := exists_hasSum_isDiagPoly_monogenic ha ρ hR hU hsub hf hD
  refine (hsum x hx).congr_fun fun k => ?_
  rw [(hQd k).1.eq_sum_blockFueterPolynomial ρ (hQd k).2 x]
  simp only [hcoeff]

omit [FiniteDimensional ℝ W] in
/-- Homogeneous polynomials are homogeneous: `P(t x) = tᵏ P(x)`. -/
theorem IsDiagPoly.apply_smul {k : ℕ} {P : EuclideanPoint (a + 1) → W} (h : IsDiagPoly k P)
    (t : ℝ) (x : EuclideanPoint (a + 1)) : P (t • x) = t ^ k • P x := by
  obtain ⟨N, hN⟩ := h
  have := N.map_smul_univ (fun _ => t) (fun _ => x)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [hN, hN, this]

/-- **The Taylor series of a monogenic function in the Fueter basis is unique** [DSS92, II.3.3,
Theorem 3.3.2, "unique", p. 246, for one block]: if
`f(x) = ∑ₖ (1/k!) ∑_l V_l(x) c_k(l)` on `B(0, R)` with each `c_k` symmetric in the word, then
`c_k(l) = ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} f(0)`. -/
theorem eq_blockTaylorCoeff_of_hasSum_blockFueterPolynomial (ha : 2 ≤ a + 1)
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (a + 1) → W} {U : Set (EuclideanPoint (a + 1))} (hU : IsOpen U)
    (hsub : euclideanClosedBall 0 R ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hD : ∀ y ∈ U, actDirac ρ f y = 0) {c : ∀ k : ℕ, (Fin k → Fin a) → W}
    (hc : ∀ k l (σ : Equiv.Perm (Fin k)), c k (l ∘ σ) = c k l)
    (hs : ∀ x ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R, HasSum (fun k =>
      ((k.factorial : ℝ))⁻¹ • ∑ l : Fin k → Fin a, ρ (blockFueterPolynomial l x) (c k l)) (f x))
    (k : ℕ) (l : Fin k → Fin a) : c k l = blockTaylorCoeff l f := by
  obtain ⟨Q, hQd, hsum, hcoeff⟩ := exists_hasSum_isDiagPoly_monogenic ha ρ hR hU hsub hf hD
  obtain ⟨T, hT⟩ : ∃ T : ℕ → EuclideanPoint (a + 1) → W, T = fun k x =>
      ((k.factorial : ℝ))⁻¹ • ∑ l : Fin k → Fin a, ρ (blockFueterPolynomial l x) (c k l) :=
    ⟨_, rfl⟩
  have hTh : ∀ k (t : ℝ) x, T k (t • x) = t ^ k • T k x := fun k t x => by
    rw [hT]
    simp only [blockFueterPolynomial_smul, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      smul_comm (t ^ k)]
  -- `T k = Q k`, both expansions being homogeneous
  have hTQ : ∀ k x, T k x = Q k x := by
    classical
    have h0 := eq_zero_of_hasSum_bihomogeneous (E₂ := Unit)
      (P := fun k j y => if j = 0 then T k y.1 - Q k y.1 else 0)
      (fun k j t₁ t₂ y => by
        by_cases hj : j = 0
        · simp only [hj, ↓reduceIte, pow_zero, mul_one, hTh, (hQd k).1.apply_smul, smul_sub]
        · simp only [hj, ↓reduceIte, smul_zero])
      (fun y => ?_)
    · intro k x
      have := h0 k 0 (x, ())
      simpa [sub_eq_zero] using this
    · refine ⟨R / (2 * (euclideanNorm y.1 + 1)), by
        have := euclideanNorm_nonneg y.1; positivity, fun t₁ t₂ ht₁ ht₁ε _ _ => ?_⟩
      have hy0 := euclideanNorm_nonneg y.1
      have hmem : t₁ • y.1 ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R := by
        show euclideanNorm (t₁ • y.1 - 0) < R
        rw [sub_zero, euclideanNorm_smul, abs_of_pos ht₁]
        rw [le_div_iff₀ (by positivity)] at ht₁ε
        nlinarith
      have hd := (hs _ hmem).sub (hsum _ hmem)
      rw [sub_self] at hd
      have hinj : Function.Injective fun k : ℕ => (k, 0) := fun _ _ h => (Prod.mk.inj h).1
      refine (hinj.hasSum_iff fun p hp => ?_).1 ?_
      · have : p.2 ≠ 0 := fun h2 => hp ⟨p.1, by ext <;> simp [h2]⟩
        simp [this]
      · convert hd using 1
        funext k
        simp [hT]
  have hTk : T k = Q k := funext (hTQ k)
  rw [← hcoeff k l, ← hTk]
  exact eq_blockTaylorCoeff_of_eq_sum_blockFueterPolynomial ρ (hc k) (fun x => by rw [hT]) l

end CliffordAnalysis
