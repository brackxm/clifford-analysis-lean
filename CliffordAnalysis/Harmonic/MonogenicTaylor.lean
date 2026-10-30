/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Harmonic.Analyticity
public import CliffordAnalysis.Harmonic.HarmonicConvergence
public import CliffordAnalysis.Harmonic.InteriorEstimates
public import CliffordAnalysis.Spherical.Dirichlet
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# The Taylor series of a monogenic function is a series of spherical monogenics

A `C²` monogenic function is analytic in coordinates (`Harmonic/Analyticity.lean`); here its Taylor
terms `h ↦ D^k f(y₀)(h, …, h)` (`cliffordTaylorTerm`) are shown to be monogenic, and in fact the
realizations of homogeneous monogenic polynomials of degree `k` — the local form of
[DSS92, II.1.6.3, Theorem 1, p. 187] and [BDS82, 11.3, p. 71], the Taylor expansion into inner
spherical monogenics.

## Main results

* `hasFDerivAt_diagonal_of_symm` — `d/dh A(h, …, h) v = (k + 1) A(h, …, h, v)` for a symmetric
  multilinear `A`.
* `smoothDirac_cliffordTaylorTerm_succ`, `smoothDirac_cliffordTaylorTerm` — **each Taylor term is
  monogenic**: by symmetry of the iterated derivative (`ContDiffAt.iteratedFDeriv_comp_perm`, `f`
  being analytic), `D` of the `k`-th term is `k D^{k−1}(D f)(y₀)(h, …, h) = 0`.
* `cliffordTaylorTerm_smul`, `eventually_hasSum_cliffordTaylorTerm` — the terms are homogeneous of
  degree `k`, and `f(y₀ + h) = ∑ₖ D^k f(y₀)(h, …, h)/k!` near `0`, in coordinates; for any `f`
  with analytic coordinates at `y₀`, `eventually_hasSum_cliffordTaylorTerm_of_analyticAt`.
* `exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm` — **each Taylor term is the realization
  of an element of `M_k`**: a monogenic polynomial of degree `≤ k` by Liouville for polynomial growth,
  whose degree-`k` component realizes it by homogeneity
  (`cliffordPolynomialRealize_cliffordHomogeneousComponent_of_smul`).

## What is not here

The expansion is local, on the ball where the power series of `f` converges; its extension to every
ball in `Ω` is `Harmonic/SphericalExpansion.lean`; the Laurent expansion outside a ball is
`Harmonic/OuterExpansion.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The derivative of the diagonal of a symmetric multilinear map**:
`d/dh A(h, …, h) v = (k + 1) A(h, …, h, v)`. -/
theorem hasFDerivAt_diagonal_of_symm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) F)
    (hA : ∀ (v : Fin (k + 1) → E) (σ : Equiv.Perm (Fin (k + 1))), A (v ∘ σ) = A v) (h v : E) :
    fderiv ℝ (fun h => A (fun _ => h)) h v = (k + 1) • A (Function.update (fun _ => h) (Fin.last k) v) := by
  classical
  set diag : E →L[ℝ] (Fin (k + 1) → E) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
  have hd : HasFDerivAt (fun h => A (fun _ => h)) ((A.linearDeriv (diag h)).comp diag) h :=
    (A.hasFDerivAt (diag h)).comp h diag.hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  have hterm : ∀ i, A (Function.update (diag h) i (diag v i)) =
      A (Function.update (fun _ => h) (Fin.last k) v) := fun i => by
    have h1 := hA (Function.update (fun _ => h) i v) (Equiv.swap i (Fin.last k))
    rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left] at h1
    exact h1.symm
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- The `k`-th **Taylor term** of a Clifford-valued function at `y₀`, as a function of the
increment: `h ↦ D^k f(y₀)(h, …, h)`, read on `EuclideanPoint n`. -/
def cliffordTaylorTerm (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (y₀ : 𝔼) (k : ℕ) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => (euclideanCliffordCoordinateEquiv n).symm
    (iteratedFDeriv ℝ k (cliffordCoordinatesL2 f) y₀ (fun _ => (euclideanSpaceEquiv n).symm x))

/-- The coordinates of the Taylor term are the diagonal of the iterated derivative. -/
theorem cliffordCoordinatesL2_cliffordTaylorTerm (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (y₀ : 𝔼) (k : ℕ) :
    cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) =
      fun h => iteratedFDeriv ℝ k (cliffordCoordinatesL2 f) y₀ (fun _ => h) := by
  funext h
  simp [cliffordCoordinatesL2, cliffordTaylorTerm]

/-- The Taylor term is smooth (a polynomial function of the increment). -/
theorem contDiff_cliffordTaylorTerm (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (y₀ : 𝔼)
    (k : ℕ) : ContDiff ℝ ⊤ (cliffordCoordinates (cliffordTaylorTerm f y₀ k)) := by
  have h : cliffordCoordinates (cliffordTaylorTerm f y₀ k) =
      (fun h => iteratedFDeriv ℝ k (cliffordCoordinatesL2 f) y₀ (fun _ => h)) ∘
        (euclideanSpaceEquiv n).symm := by
    funext x; simp [cliffordCoordinates, cliffordTaylorTerm]
  rw [h]
  exact ((iteratedFDeriv ℝ k (cliffordCoordinatesL2 f) y₀).contDiff.comp
    (contDiff_pi.2 fun _ => contDiff_id)).comp (euclideanSpaceEquiv n).symm.contDiff

/-- **`D` of a Taylor term is the Taylor term of `D`**: for `f` with analytic coordinates at `y₀`,
`D (D^{k+1} f(y₀)(h, …, h)) = (k + 1) D^k(D f)(y₀)(h, …, h)`, by symmetry of the iterated
derivative. -/
theorem smoothDirac_cliffordTaylorTerm_succ {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {y₀ : 𝔼} (hω : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) y₀) (k : ℕ) :
    smoothDirac (cliffordTaylorTerm f y₀ (k + 1)) =
      ((k + 1 : ℕ) : ℝ) • cliffordTaylorTerm (smoothDirac f) y₀ k := by
  classical
  set e := euclideanSpaceEquiv n
  set u := cliffordCoordinatesL2 f
  funext x
  apply (euclideanCliffordCoordinateEquiv n).injective
  have hdiff : DifferentiableAt ℝ (cliffordCoordinates (cliffordTaylorTerm f y₀ (k + 1))) x :=
    (contDiff_cliffordTaylorTerm f y₀ (k + 1)).differentiable (by simp) x
  rw [euclideanCliffordCoordinateEquiv_smoothDirac hdiff, cliffordCoordinatesL2_cliffordTaylorTerm,
    Pi.smul_apply, map_smul]
  set A := iteratedFDeriv ℝ (k + 1) u y₀
  set B := iteratedFDeriv ℝ k (fun y => fderiv ℝ u y) y₀
  have hsymm : ∀ (v : Fin (k + 1) → 𝔼) (σ : Equiv.Perm (Fin (k + 1))), A (v ∘ σ) = A v :=
    fun v σ => hω.iteratedFDeriv_comp_perm v σ
  have hstep : ∀ (h v : 𝔼), fderiv ℝ (fun h => A (fun _ => h)) h v = (k + 1) • B (fun _ => h) v := by
    intro h v
    rw [hasFDerivAt_diagonal_of_symm A hsymm h v, iteratedFDeriv_succ_apply_right,
      Fin.init_update_last, Function.update_self]
    rfl
  set Λ : (𝔼 →L[ℝ] EuclideanCliffordCoordinates n) →L[ℝ] EuclideanCliffordCoordinates n :=
    ∑ i, (cliffordCoordinateMulι i).comp
      (ContinuousLinearMap.apply ℝ _ (e.symm (standardBasisVector i)))
  have hΛ : ∀ L : 𝔼 →L[ℝ] EuclideanCliffordCoordinates n,
      Λ L = ∑ i, cliffordCoordinateMulι i (L (e.symm (standardBasisVector i))) := fun L => by
    simp [Λ]
  have hcoordD : (fun y => Λ (fderiv ℝ u y)) =ᶠ[𝓝 y₀] cliffordCoordinatesL2 (smoothDirac f) := by
    filter_upwards [hω.eventually (by simp)] with y hy
    have hdy : DifferentiableAt ℝ (cliffordCoordinates f) (e y) := by
      have h1 : DifferentiableAt ℝ u y := hy.differentiableAt (by simp)
      have h2 : cliffordCoordinates f = u ∘ e.symm := by
        funext z; simp [u, cliffordCoordinatesL2, e]
      rw [h2]
      exact h1.comp _ (by simpa using e.symm.differentiableAt)
    have h := euclideanCliffordCoordinateEquiv_smoothDirac hdy
    rw [hΛ]
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply]
    exact h.symm
  have hB : ∀ w, Λ (B w) = iteratedFDeriv ℝ k (cliffordCoordinatesL2 (smoothDirac f)) y₀ w :=
      fun w => by
    have h1 := Λ.iteratedFDeriv_comp_left (hω.fderiv_right (m := ω) (by simp)) (i := k) (by simp)
    have h2 := (hcoordD.iteratedFDeriv ℝ k).eq_of_nhds
    simp only [Function.comp_def] at h1
    rw [h2] at h1
    have h3 := congrArg (fun L => L w) h1
    simpa using h3.symm
  have hterm : ∀ i, cliffordCoordinateMulι i (fderiv ℝ (fun h => A (fun _ => h)) (e.symm x)
      (e.symm (standardBasisVector i))) = (k + 1) • cliffordCoordinateMulι i
        (B (fun _ => e.symm x) (e.symm (standardBasisVector i))) := fun i => by
    rw [hstep, map_nsmul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.smul_sum, ← hΛ, hB, cliffordTaylorTerm,
    LinearEquiv.apply_symm_apply, Nat.cast_smul_eq_nsmul]

/-- **The Taylor terms of a monogenic function are monogenic**, `n ≥ 2`: for `f` `C²` with
`D f = 0` near `x₀ = y₀`, every `h ↦ D^k f(y₀)(h, …, h)` satisfies `D = 0` everywhere: `D` of the
term is `k D^{k−1}(D f)(y₀)(h, …, h) = 0` (`smoothDirac_cliffordTaylorTerm_succ`). -/
theorem smoothDirac_cliffordTaylorTerm (hn : 2 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) {y₀ : 𝔼} (hy₀ : euclideanSpaceEquiv n y₀ ∈ Ω) (k : ℕ) :
    smoothDirac (cliffordTaylorTerm f y₀ k) = 0 := by
  cases k with
  | zero =>
    funext x
    apply (euclideanCliffordCoordinateEquiv n).injective
    rw [euclideanCliffordCoordinateEquiv_smoothDirac
      ((contDiff_cliffordTaylorTerm f y₀ 0).differentiable (by simp) x),
      cliffordCoordinatesL2_cliffordTaylorTerm, Pi.zero_apply, map_zero]
    simp
  | succ k =>
    have hzero : cliffordCoordinatesL2 (smoothDirac f) =ᶠ[𝓝 y₀] fun _ => 0 := by
      filter_upwards [((hΩ.preimage (euclideanSpaceEquiv n).continuous).mem_nhds hy₀)] with y hy
      simp [cliffordCoordinatesL2, cliffordCoordinates_apply, hD hy]
    rw [smoothDirac_cliffordTaylorTerm_succ
      (analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn hΩ hf hD y₀ hy₀).contDiffAt k]
    funext x
    simp [cliffordTaylorTerm, (hzero.iteratedFDeriv ℝ k).eq_of_nhds]

/-- **The Taylor expansion of a function with analytic coordinates**, in coordinates: near `0`,
`f(y₀ + h) = ∑ₖ D^k f(y₀)(h, …, h)/k!`, the power series of `f` at `y₀`
(`HasFPowerSeriesOnBall.factorial_smul`). -/
theorem eventually_hasSum_cliffordTaylorTerm_of_analyticAt
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {y₀ : 𝔼}
    (hω : AnalyticAt ℝ (cliffordCoordinatesL2 f) y₀) :
    ∀ᶠ h in 𝓝 (0 : 𝔼), HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) h) (cliffordCoordinatesL2 f (y₀ + h)) := by
  obtain ⟨p, r, hp⟩ := hω
  filter_upwards [hp.hasFPowerSeriesAt.eventually_hasSum] with h hh
  refine hh.congr_fun fun k => ?_
  rw [cliffordCoordinatesL2_cliffordTaylorTerm]
  show ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k (cliffordCoordinatesL2 f) y₀ (fun _ => h) =
    p k (fun _ => h)
  rw [← hp.factorial_smul h k, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- **The Taylor expansion of a monogenic function into monogenic terms**, `n ≥ 2`, in
coordinates: near `0`, `f(y₀ + h) = ∑ₖ D^k f(y₀)(h, …, h)/k!`, each term monogenic
(`smoothDirac_cliffordTaylorTerm`) and homogeneous of degree `k` in `h` (`cliffordTaylorTerm_smul`). -/
theorem eventually_hasSum_cliffordTaylorTerm (hn : 2 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) {y₀ : 𝔼} (hy₀ : euclideanSpaceEquiv n y₀ ∈ Ω) :
    ∀ᶠ h in 𝓝 (0 : 𝔼), HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) h)
      (cliffordCoordinatesL2 f (y₀ + h)) :=
  eventually_hasSum_cliffordTaylorTerm_of_analyticAt
    (analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn hΩ hf hD y₀ hy₀)

/-- The `k`-th Taylor term is homogeneous of degree `k`. -/
theorem cliffordTaylorTerm_smul (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (y₀ : 𝔼) (k : ℕ)
    (t : ℝ) (x : EuclideanPoint n) :
    cliffordTaylorTerm f y₀ k (t • x) = t ^ k • cliffordTaylorTerm f y₀ k x := by
  simp only [cliffordTaylorTerm, map_smul]
  rw [show (fun _ : Fin k => t • (euclideanSpaceEquiv n).symm x) =
      fun i => (fun _ : Fin k => t) i • (fun _ : Fin k => (euclideanSpaceEquiv n).symm x) i from rfl,
    ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_smul]

/-- A Clifford polynomial whose realization is homogeneous of degree `k` realizes as its degree-`k`
component: comparing coefficients of `t` in `P(t x) = tᵏ P(x)`. -/
theorem cliffordPolynomialRealize_cliffordHomogeneousComponent_of_smul {P : CliffordPolynomial n}
    {k : ℕ} (h : ∀ (t : ℝ) x, cliffordPolynomialRealize n P (t • x) = t ^ k • cliffordPolynomialRealize n P x) :
    cliffordPolynomialRealize n (cliffordHomogeneousComponent k P) = cliffordPolynomialRealize n P := by
  classical
  obtain ⟨m, hm⟩ := exists_cliffordHomogeneousComponent_eq_zero P
  funext x
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext s
  set a : ℕ → ℝ := fun j => euclideanCliffordCoordinateEquiv n
    (cliffordPolynomialRealize n (cliffordHomogeneousComponent j P) x) s
  have hsum : ∀ t : ℝ, euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P (t • x)) s =
      ∑ j ∈ Finset.range (m + 1), t ^ j * a j := fun t => by
    conv_lhs => rw [← sum_range_cliffordHomogeneousComponent hm]
    rw [map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous (cliffordHomogeneousComponent_mem j P), map_smul]
    rfl
  have hP : euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x) s =
      ∑ j ∈ Finset.range (m + 1), a j := by
    simpa using hsum 1
  have hpoly : (∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * Polynomial.X ^ j) =
      Polynomial.C (∑ j ∈ Finset.range (m + 1), a j) * Polynomial.X ^ k := by
    apply Polynomial.funext
    intro t
    have := hsum t
    rw [h t x, map_smul, Pi.smul_apply, hP, smul_eq_mul] at this
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [mul_comm]
    simp_rw [mul_comm (a _)]
    exact this.symm
  have hcoeff := congrArg (fun q => Polynomial.coeff q k) hpoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_ite_eq] at hcoeff
  simp only [ite_true] at hcoeff
  rw [hP, ← hcoeff]
  split_ifs with hk
  · rfl
  · have : cliffordHomogeneousComponent k P = 0 := hm k (by simp at hk; omega)
    simp [this]

/-- **The Taylor terms of a monogenic function are spherical monogenics**, `n ≥ 2`: the `k`-th
Taylor term of `f` at `y₀` is the realization of a homogeneous monogenic polynomial of degree `k`,
so the Taylor series of `f` (`eventually_hasSum_cliffordTaylorTerm`) is a series of elements of
`M_k`. -/
theorem exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {y₀ : 𝔼}
    (hy₀ : euclideanSpaceEquiv n y₀ ∈ Ω) (k : ℕ) :
    ∃ Q ∈ homogeneousMonogenicSubmodule n k,
      cliffordPolynomialRealize n Q = cliffordTaylorTerm f y₀ k := by
  set A := iteratedFDeriv ℝ k (cliffordCoordinatesL2 f) y₀
  have hC : CliffordContDiff 2 (cliffordTaylorTerm f y₀ k) :=
    (contDiff_cliffordTaylorTerm f y₀ k).of_le (by simp)
  have hgrowth : ∀ y, ‖cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) y‖ ≤ ‖A‖ * (1 + ‖y‖) ^ k :=
    fun y => by
      rw [cliffordCoordinatesL2_cliffordTaylorTerm]
      refine (A.le_opNorm _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k)
        (norm_nonneg _)
  obtain ⟨Q₀, -, hQ₀, hreal⟩ := exists_polynomialMonogenic_realize_eq_of_growth hn hC
    (smoothDirac_cliffordTaylorTerm hn hΩ hf hD hy₀ k) hgrowth
  set P := ∑ s, CliffordPolynomial.tmul (euclideanCliffordBasis n s) (Q₀ s)
  refine ⟨cliffordHomogeneousComponent k P, (mem_homogeneousMonogenicSubmodule _).2
    ⟨cliffordHomogeneousComponent_mem k P, hQ₀.cliffordHomogeneousComponent k⟩, ?_⟩
  rw [cliffordPolynomialRealize_cliffordHomogeneousComponent_of_smul fun t x => by
    rw [hreal, cliffordTaylorTerm_smul], hreal]

end CliffordAnalysis
