/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CK.FueterClassical
public import CliffordAnalysis.CKSmooth.Classical
public import CliffordAnalysis.Harmonic.SphericalExpansion

/-!
# The Taylor series of a monogenic function of `(x₀, x)`

[BDS82, 11.3.4, p. 73] expands a left monogenic function of `(x₀, x) ∈ ℝ^{n+1}` near a point in
the Fueter polynomials `V_α`, the inner spherical monogenics of the `(∂₀ + D)` model. Here: the
coordinates of a smooth solution of `(∂₀ + D) F = 0` are analytic (`analyticOnNhd_ckCoordinates`),
so `F(p₀ + q) = ∑ₖ D^k F(p₀)(q, …, q)/k!`, near `0` and then on every ball in the domain, and each
Taylor term is CK-monogenic, the CK
extension of its value on `x₀ = 0`, hence `∑_{|α| = k} V_α a_α`.

## Main results

* `ckTaylorTerm`, `ckTaylorTerm_smul` — the Taylor terms, homogeneous of degree `k`.
* `smoothCKMonogenicOnNhd_ckTaylorTerm` — **each Taylor term is monogenic**: by symmetry of the
  iterated derivative, `(∂₀ + D)` of the `k`-th term is `k D^{k−1}((∂₀ + D) F)(p₀)(q, …, q) = 0`.
* `exists_ckRealize_ckExtension_eq_ckTaylorTerm` — each term is the realized CK extension of a
  homogeneous Clifford polynomial of degree `k`, its value on `x₀ = 0` (Liouville for polynomial
  growth in the `(∂₀ + D)` model, `exists_eq_ckRealize_ckExtension_of_growth`).
* `exists_ckTaylorTerm_eq_sum_ckFueterPolynomial` — **the terms in the classical Fueter
  polynomials**, `∑_{|α| = k} V_α a_α` (`ckFueter_rightExpansion_classical`).
* `eventually_hasSum_ckTaylorTerm` — the expansion `F(p₀ + q) = ∑ₖ D^k F(p₀)(q, …, q)/k!` near `0`.
* `exists_homogeneousHarmonic_eq_ckTaylorTerm`, `hasSum_ckTaylorTerm_of_closedBall_subset`,
  `hasSum_ckTaylorTerm_of_ball_subset` — **the expansion holds on every ball in the domain**,
  through the expansion of the harmonic coordinates in spherical harmonics on `ℝ^{n+1}` and
  uniqueness of power series along rays, as in `Harmonic/SphericalExpansion.lean`.
* `exists_summable_norm_ckTaylorTerm_le`, `tendstoLocallyUniformlyOn_ckTaylorTerm`,
  `tendstoLocallyUniformly_ckTaylorTerm_of_entire` — **normally on smaller balls, so locally
  uniformly** [BDS84, Theorem 1], from the bounds of the spherical-harmonic expansion.

## What is not here

The coefficients `a_α` are those of the boundary value; their identification with the spatial
derivatives, in sequence form, is `CKSmooth/TaylorSpatial.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- The `k`-th **Taylor term** of a Clifford-valued function of `(x₀, x)` at `p₀`:
`q ↦ D^k F(p₀)(q, …, q)`. -/
def ckTaylorTerm (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p₀ : ℝ × EuclideanPoint n)
    (k : ℕ) : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun q => (euclideanCliffordCoordinateEquiv n).symm
    (iteratedFDeriv ℝ k (ckCoordinates F) p₀ (fun _ => q))

theorem ckCoordinates_ckTaylorTerm (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p₀ : ℝ × EuclideanPoint n) (k : ℕ) :
    ckCoordinates (ckTaylorTerm F p₀ k) = fun q => iteratedFDeriv ℝ k (ckCoordinates F) p₀ (fun _ => q) := by
  funext q
  simp [ckCoordinates, ckTaylorTerm]

theorem contDiff_ckCoordinates_ckTaylorTerm (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p₀ : ℝ × EuclideanPoint n) (k : ℕ) : ContDiff ℝ ⊤ (ckCoordinates (ckTaylorTerm F p₀ k)) := by
  rw [ckCoordinates_ckTaylorTerm]
  exact (iteratedFDeriv ℝ k (ckCoordinates F) p₀).contDiff.comp
    (contDiff_pi.2 fun _ => contDiff_id)

/-- **The Taylor terms of a monogenic function of `(x₀, x)` are monogenic**, `n ≥ 1`: by symmetry of
the iterated derivative, `(∂₀ + D)` of the `k`-th term is `k D^{k−1}((∂₀ + D) F)(p₀)(q, …, q) = 0`. -/
theorem smoothCKMonogenicOnNhd_ckTaylorTerm (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {p₀ : ℝ × EuclideanPoint n} (hp₀ : p₀ ∈ Ω)
    (k : ℕ) : SmoothCKMonogenicOnNhd (ckTaylorTerm F p₀ k) Set.univ := by
  classical
  set G := ckCoordinates F
  have hω : ContDiffAt ℝ ω G p₀ := (analyticOnNhd_ckCoordinates hn hΩ hF p₀ hp₀).contDiffAt
  intro q _
  refine ⟨(contDiff_ckCoordinates_ckTaylorTerm F p₀ k).contDiffAt.of_le (by simp), ?_⟩
  apply (euclideanCliffordCoordinateEquiv n).injective
  have hdiff : DifferentiableAt ℝ (ckCoordinates (ckTaylorTerm F p₀ k)) q :=
    (contDiff_ckCoordinates_ckTaylorTerm F p₀ k).differentiable (by simp) q
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hdiff, ckCoordinates_ckTaylorTerm, map_zero]
  cases k with
  | zero => simp
  | succ k =>
    set A := iteratedFDeriv ℝ (k + 1) G p₀
    set B := iteratedFDeriv ℝ k (fun y => fderiv ℝ G y) p₀
    have hsymm : ∀ (v : Fin (k + 1) → ℝ × EuclideanPoint n) (σ : Equiv.Perm (Fin (k + 1))),
        A (v ∘ σ) = A v := fun v σ => hω.iteratedFDeriv_comp_perm v σ
    have hstep : ∀ (h v : ℝ × EuclideanPoint n),
        fderiv ℝ (fun h => A (fun _ => h)) h v = (k + 1) • B (fun _ => h) v := by
      intro h v
      rw [hasFDerivAt_diagonal_of_symm A hsymm h v, iteratedFDeriv_succ_apply_right,
        Fin.init_update_last, Function.update_self]
      rfl
    set Λ : ((ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n) →L[ℝ]
        EuclideanCliffordCoordinates n :=
      ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : EuclideanPoint n)) +
        ∑ j, (cliffordCoordinateMulι j).comp
          (ContinuousLinearMap.apply ℝ _ ((0 : ℝ), standardBasisVector j))
    have hΛ : ∀ L : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n,
        Λ L = L ((1 : ℝ), (0 : EuclideanPoint n)) +
          ∑ j, cliffordCoordinateMulι j (L ((0 : ℝ), standardBasisVector j)) := fun L => by
      simp [Λ]
    have hzero : (fun y => Λ (fderiv ℝ G y)) =ᶠ[𝓝 p₀] fun _ => 0 := by
      filter_upwards [hΩ.mem_nhds hp₀] with y hy
      have hdy : DifferentiableAt ℝ G y := (hF y hy).1.differentiableAt (by simp)
      have h := euclideanCliffordCoordinateEquiv_smoothCKDirac hdy
      rw [(hF y hy).2, map_zero] at h
      rw [hΛ, ← h]
    have hB : ∀ w, Λ (B w) = 0 := fun w => by
      have h1 := Λ.iteratedFDeriv_comp_left (hω.fderiv_right (m := ω) (by simp)) (i := k) (by simp)
      have h2 := (hzero.iteratedFDeriv ℝ k).eq_of_nhds
      simp only [Function.comp_def] at h1
      rw [h2, iteratedFDeriv_fun_zero] at h1
      have h3 := congrArg (fun L => L w) h1
      simpa using h3.symm
    rw [hstep, Finset.sum_congr rfl fun j _ => by rw [hstep, map_nsmul], ← Finset.smul_sum,
      ← smul_add]
    have := hΛ (B fun _ => q)
    rw [← this, hB, smul_zero]

/-- The `k`-th Taylor term is homogeneous of degree `k`. -/
theorem ckTaylorTerm_smul (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p₀ : ℝ × EuclideanPoint n) (k : ℕ) (t : ℝ) (q : ℝ × EuclideanPoint n) :
    ckTaylorTerm F p₀ k (t • q) = t ^ k • ckTaylorTerm F p₀ k q := by
  simp only [ckTaylorTerm]
  rw [show (fun _ : Fin k => t • q) = fun i => (fun _ : Fin k => t) i • (fun _ : Fin k => q) i from rfl,
    ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_smul]

/-- **Each Taylor term is the CK extension of its boundary value**, `n ≥ 1`: the `k`-th Taylor
term of a monogenic function of `(x₀, x)` is the realized CK extension of a homogeneous Clifford
polynomial `f` of degree `k`, which realizes as the term on `x₀ = 0`. -/
theorem exists_ckRealize_ckExtension_eq_ckTaylorTerm (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {p₀ : ℝ × EuclideanPoint n} (hp₀ : p₀ ∈ Ω)
    (k : ℕ) :
    ∃ f ∈ homogeneousCliffordSubmodule n k,
      (∀ x, cliffordPolynomialRealize n f x = ckTaylorTerm F p₀ k (0, x)) ∧
        ckRealize n (ckExtension f) = ckTaylorTerm F p₀ k := by
  set A := iteratedFDeriv ℝ k (ckCoordinates F) p₀
  set φ := ckSpaceEquiv n
  set L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ × EuclideanPoint n := φ.toContinuousLinearMap
  have hgrowth : ∀ y, ‖(ckCoordinates (ckTaylorTerm F p₀ k) ∘ φ) y‖ ≤ (‖A‖ * ‖L‖ ^ k) * (1 + ‖y‖) ^ k :=
    fun y => by
      rw [Function.comp_apply, ckCoordinates_ckTaylorTerm]
      refine (A.le_opNorm _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ k) (norm_nonneg _)
      have h1 : ‖y‖ ≤ 1 + ‖y‖ := le_add_of_nonneg_left zero_le_one
      exact (L.le_opNorm y).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  obtain ⟨f, hf⟩ := exists_eq_ckRealize_ckExtension_of_growth hn
    (smoothCKMonogenicOnNhd_ckTaylorTerm hn hΩ hF hp₀ k) hgrowth
  have hbd : ∀ x, cliffordPolynomialRealize n f x = ckTaylorTerm F p₀ k (0, x) := fun x => by
    rw [hf, ckRealize_zero_fst, ckBoundaryEval_ckExtension]
  have hhom : cliffordPolynomialRealize n (cliffordHomogeneousComponent k f) =
      cliffordPolynomialRealize n f :=
    cliffordPolynomialRealize_cliffordHomogeneousComponent_of_smul fun t x => by
      rw [hbd, hbd, show ((0 : ℝ), t • x) = t • ((0 : ℝ), x) by simp, ckTaylorTerm_smul]
  have hfk : cliffordHomogeneousComponent k f = f := cliffordPolynomialRealize_injective n hhom
  refine ⟨f, hfk ▸ cliffordHomogeneousComponent_mem k f, hbd, hf.symm⟩

/-- **The Taylor terms of a monogenic function of `(x₀, x)` in the classical Fueter polynomials**,
`n ≥ 1` [BDS82, 11.3.4, p. 73]: the `k`-th Taylor term is `∑_{|α| = k} V_α(x₀, x) a_α`, the
Clifford coefficients `a_α` on the right. -/
theorem exists_ckTaylorTerm_eq_sum_ckFueterPolynomial (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {p₀ : ℝ × EuclideanPoint n} (hp₀ : p₀ ∈ Ω)
    (k : ℕ) :
    ∃ a : HomogeneousExponent n k → EuclideanCliffordAlgebra n,
      ckTaylorTerm F p₀ k =
        ckRealize n (∑ α : HomogeneousExponent n k, ckRightMul (a α) (ckFueterPolynomial α.1)) := by
  obtain ⟨f, hf, -, hT⟩ := exists_ckRealize_ckExtension_eq_ckTaylorTerm hn hΩ hF hp₀ k
  have hmem : ckExtension f ∈ homogeneousCKMonogenicSubmodule n k :=
    (mem_homogeneousCKMonogenicSubmodule _).2 ⟨ckExtension_mem_homogeneous hf, ckDirac_ckExtension f⟩
  refine ⟨ckFueterCoeff ⟨_, hmem⟩, ?_⟩
  rw [← hT, ← ckFueter_rightExpansion_classical ⟨_, hmem⟩]

/-- **The Taylor expansion of a monogenic function of `(x₀, x)`**, `n ≥ 1`, in coordinates: near
`0`, `F(p₀ + q) = ∑ₖ D^k F(p₀)(q, …, q)/k!`, each term a sum of Fueter polynomials
(`exists_ckTaylorTerm_eq_sum_ckFueterPolynomial`). -/
theorem eventually_hasSum_ckTaylorTerm (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {p₀ : ℝ × EuclideanPoint n} (hp₀ : p₀ ∈ Ω) :
    ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanPoint n), HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        ckCoordinates (ckTaylorTerm F p₀ k) q) (ckCoordinates F (p₀ + q)) := by
  obtain ⟨p, r, hp⟩ := analyticOnNhd_ckCoordinates hn hΩ hF p₀ hp₀
  filter_upwards [hp.hasFPowerSeriesAt.eventually_hasSum] with q hq
  refine hq.congr_fun fun k => ?_
  rw [ckCoordinates_ckTaylorTerm]
  show ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k (ckCoordinates F) p₀ (fun _ => q) = p k (fun _ => q)
  rw [← hp.factorial_smul q k, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul]

/-- **The Taylor terms are the spherical-harmonic pieces of the coordinates**, `n ≥ 1`: with
`φ : ℝ^{n+1} ≃ ℝ × ℝⁿ`, if `B̄(y₀, R)` lies in `φ⁻¹ Ω`, the `s`-coordinate of `F ∘ φ` is
`∑ₖ pₖ(x − y₀)` on `B(y₀, R)`, `pₖ` homogeneous harmonic, normally on smaller balls, and
`pₖ(x − y₀)` is the `s`-coordinate of `D^k F(φ y₀)(φ(x − y₀), …)/k!`. Route: each coordinate, read
on `ℝ^{n+1}`, is harmonic and expands in spherical harmonics on the whole ball
(`exists_hasSum_homogeneousHarmonic_ball`); on each ray both expansions are power series in one
variable with the same sums near `0` (`eq_of_eventually_hasSum_pow_mul`). -/
theorem exists_homogeneousHarmonic_eq_ckTaylorTerm (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hR : 0 < R) (hB : closedBall y₀ R ⊆ ckSpaceEquiv n ⁻¹' Ω) (s : Finset (Fin n)) :
    ∃ p : ℕ → MvPolynomial (Fin (n + 1)) ℝ,
      (∀ x ∈ ball y₀ R, HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv (n + 1) (x - y₀))
        (p k)) (ckCoordinates F (ckSpaceEquiv n x) s)) ∧
      (∀ x ∈ ball y₀ R, ∀ k, MvPolynomial.eval (euclideanSpaceEquiv (n + 1) (x - y₀)) (p k) =
        ((k.factorial : ℝ))⁻¹ *
          ckCoordinates (ckTaylorTerm F (ckSpaceEquiv n y₀) k) (ckSpaceEquiv n (x - y₀)) s) ∧
      ∀ ρ < R, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall y₀ ρ,
        |MvPolynomial.eval (euclideanSpaceEquiv (n + 1) (x - y₀)) (p k)| ≤ C k := by
  set φ := ckSpaceEquiv n
  have hn' : 2 ≤ n + 1 := by omega
  have hH := harmonicOnNhd_ckCoordinates_comp hΩ hF
  have hT := eventually_hasSum_ckTaylorTerm hn hΩ hF (hB (mem_closedBall_self hR.le))
  set u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => ckCoordinates F (φ y) s
  have hu : InnerProductSpace.HarmonicOnNhd u (ball y₀ R) := fun y hy =>
    (hH y (hB (ball_subset_closedBall hy))).comp_CLM (ContinuousLinearMap.proj s)
  have hc : ContinuousOn u (closedBall y₀ R) := fun y hy =>
    ((continuous_apply s).continuousAt.comp (hH y (hB hy)).1.continuousAt).continuousWithinAt
  obtain ⟨p, hp, hsum, hbd, -⟩ := exists_hasSum_homogeneousHarmonic_ball hn' hR hc hu
  refine ⟨p, hsum, fun x hx => ?_, hbd⟩
  set T : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := ckTaylorTerm F (φ y₀)
  set a : ℕ → ℝ := fun k => MvPolynomial.eval (euclideanSpaceEquiv (n + 1) (x - y₀)) (p k)
  set b : ℕ → ℝ := fun k => ((k.factorial : ℝ))⁻¹ * ckCoordinates (T k) (φ (x - y₀)) s
  have hray : ∀ (t : ℝ) (k : ℕ), ckCoordinates (T k) (t • φ (x - y₀)) s =
      t ^ k * ckCoordinates (T k) (φ (x - y₀)) s := fun t k => by
    simp [ckCoordinates, T, ckTaylorTerm_smul]
  have hab : a = b := by
    refine eq_of_eventually_hasSum_pow_mul ?_
    have hcont : Tendsto (fun t : ℝ => t • φ (x - y₀)) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => t • φ (x - y₀) := continuous_id.smul continuous_const
      simpa using h.tendsto 0
    filter_upwards [hcont.eventually hT, Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht ht1
    refine ⟨u (y₀ + t • (x - y₀)), ?_, ?_⟩
    · have htx : y₀ + t • (x - y₀) ∈ ball y₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        rw [mem_ball, Real.dist_eq, sub_zero] at ht1
        rw [mem_ball, dist_eq_norm] at hx
        calc ‖t‖ * ‖x - y₀‖ ≤ 1 * ‖x - y₀‖ := by
              gcongr; rw [Real.norm_eq_abs]; exact ht1.le
          _ < R := by rw [one_mul]; exact hx
      refine (hsum _ htx).congr_fun fun k => ?_
      simp only [a, add_sub_cancel_left, map_smul, mvPolynomial_eval_smul_of_isHomogeneous
        ((mem_scalarHarmonicSubmodule _).1 (hp k)).1]
      ring
    · have h := Pi.hasSum.1 ht s
      rw [show φ y₀ + t • φ (x - y₀) = φ (y₀ + t • (x - y₀)) by rw [map_add, map_smul]] at h
      refine h.congr_fun fun k => ?_
      simp only [b, Pi.smul_apply, smul_eq_mul, hray]
      ring
  exact fun k => congrFun hab k

/-- **The Taylor series of a monogenic function of `(x₀, x)` converges on every ball in its
domain**, `n ≥ 1`: with `φ : ℝ^{n+1} ≃ ℝ × ℝⁿ`, if `B̄(y₀, R)` lies in `φ⁻¹ Ω`, then
`F(φ x) = ∑ₖ D^k F(φ y₀)(φ(x − y₀), …)/k!` for `x ∈ B(y₀, R)`, in coordinates
(`exists_homogeneousHarmonic_eq_ckTaylorTerm`). -/
theorem hasSum_ckTaylorTerm_of_closedBall_subset (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hR : 0 < R) (hB : closedBall y₀ R ⊆ ckSpaceEquiv n ⁻¹' Ω) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ ball y₀ R) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        ckCoordinates (ckTaylorTerm F (ckSpaceEquiv n y₀) k) (ckSpaceEquiv n (x - y₀)))
      (ckCoordinates F (ckSpaceEquiv n x)) := by
  refine Pi.hasSum.2 fun s => ?_
  obtain ⟨p, hsum, heq, -⟩ := exists_homogeneousHarmonic_eq_ckTaylorTerm hn hΩ hF hR hB s
  refine (hsum x hx).congr_fun fun k => ?_
  rw [heq x hx k, Pi.smul_apply, smul_eq_mul]

/-- **On the largest ball**: `B(y₀, R) ⊆ φ⁻¹ Ω` suffices, `n ≥ 1`. -/
theorem hasSum_ckTaylorTerm_of_ball_subset (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hB : ball y₀ R ⊆ ckSpaceEquiv n ⁻¹' Ω) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ ball y₀ R) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        ckCoordinates (ckTaylorTerm F (ckSpaceEquiv n y₀) k) (ckSpaceEquiv n (x - y₀)))
      (ckCoordinates F (ckSpaceEquiv n x)) := by
  have hx' : dist x y₀ < R := hx
  refine hasSum_ckTaylorTerm_of_closedBall_subset hn hΩ hF (R := (dist x y₀ + R) / 2)
    (by linarith [dist_nonneg (x := x) (y := y₀)])
    ((closedBall_subset_ball (by linarith)).trans hB) ?_
  rw [mem_ball]
  linarith

/-- **The Taylor series of a monogenic function of `(x₀, x)` converges normally on smaller balls**,
`n ≥ 1`: if `B(y₀, R) ⊆ φ⁻¹ Ω` and `ρ < R`, the terms `D^k F(φ y₀)(φ(x − y₀), …)/k!` are bounded
on `B̄(y₀, ρ)` by a summable sequence. -/
theorem exists_summable_norm_ckTaylorTerm_le (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hB : ball y₀ R ⊆ ckSpaceEquiv n ⁻¹' Ω) {ρ : ℝ} (hρ : ρ < R) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall y₀ ρ, ‖((k.factorial : ℝ))⁻¹ •
        ckCoordinates (ckTaylorTerm F (ckSpaceEquiv n y₀) k) (ckSpaceEquiv n (x - y₀))‖ ≤ C k := by
  rcases lt_or_ge ρ 0 with hρ0 | hρ0
  · refine ⟨0, summable_zero, fun k x hx => ?_⟩
    exact absurd (dist_nonneg.trans (mem_closedBall.1 hx)) (not_le.2 hρ0)
  have hR' : 0 < (ρ + R) / 2 := by linarith
  have hB' : closedBall y₀ ((ρ + R) / 2) ⊆ ckSpaceEquiv n ⁻¹' Ω :=
    (closedBall_subset_ball (by linarith)).trans hB
  choose p hsum heq hbd using fun s => exists_homogeneousHarmonic_eq_ckTaylorTerm hn hΩ hF hR' hB' s
  choose C hC hCb using fun s => hbd s ρ (by linarith)
  refine ⟨fun k => ∑ s, C s k, summable_sum fun s _ => hC s, fun k x hx => ?_⟩
  have hxR : x ∈ ball y₀ ((ρ + R) / 2) := closedBall_subset_ball (by linarith) hx
  have h0 : ∀ s, 0 ≤ C s k := fun s => (abs_nonneg _).trans (hCb s k x hx)
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun s _ => h0 s)).2 fun s => ?_
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, ← heq s x hxR k]
  exact (hCb s k x hx).trans (Finset.single_le_sum (fun s _ => h0 s) (Finset.mem_univ s))

/-- **The Taylor series of a monogenic function of `(x₀, x)` converges locally uniformly on every
ball in its domain**, `n ≥ 1` [BDS84, Theorem 1, p. 59]: its partial sums converge to `F ∘ φ`
uniformly on each compact subset of `B(y₀, R) ⊆ φ⁻¹ Ω`, in coordinates. -/
theorem tendstoLocallyUniformlyOn_ckTaylorTerm (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hB : ball y₀ R ⊆ ckSpaceEquiv n ⁻¹' Ω) :
    TendstoLocallyUniformlyOn (fun N x => ∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ •
        ckCoordinates (ckTaylorTerm F (ckSpaceEquiv n y₀) k) (ckSpaceEquiv n (x - y₀)))
      (fun x => ckCoordinates F (ckSpaceEquiv n x)) atTop (ball y₀ R) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK hKc => ?_
  obtain ⟨ρ, hρ, hKρ⟩ := exists_lt_subset_ball hKc.isClosed hK
  obtain ⟨C, hC, hCb⟩ := exists_summable_norm_ckTaylorTerm_le hn hΩ hF hB hρ
  refine ((tendstoUniformlyOn_tsum_nat hC fun k x hx =>
    hCb k x (ball_subset_closedBall hx)).congr_right fun x hx => ?_).mono hKρ
  exact (hasSum_ckTaylorTerm_of_ball_subset hn hΩ hF hB (ball_subset_ball hρ.le hx)).tsum_eq

/-- **The Taylor series of an entire monogenic function of `(x₀, x)` converges locally uniformly**,
`n ≥ 1` [BDS84, Theorem 1, p. 59]: every ball about the origin is in the domain. -/
theorem tendstoLocallyUniformly_ckTaylorTerm_of_entire (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : SmoothCKMonogenicOnNhd F Set.univ) :
    TendstoLocallyUniformly (fun N (x : EuclideanSpace ℝ (Fin (n + 1))) =>
        ∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ •
          ckCoordinates (ckTaylorTerm F 0 k) (ckSpaceEquiv n x))
      (fun x => ckCoordinates F (ckSpaceEquiv n x)) atTop := by
  rw [← tendstoLocallyUniformlyOn_univ]
  intro u hu x _
  have h := tendstoLocallyUniformlyOn_ckTaylorTerm hn isOpen_univ hF (y₀ := 0)
    (R := ‖x‖ + 1) (by simp)
  simp only [map_zero, sub_zero] at h
  obtain ⟨t, ht, hev⟩ := h u hu x (mem_ball_zero_iff.2 (by linarith))
  rw [isOpen_ball.nhdsWithin_eq (mem_ball_zero_iff.2 (by linarith))] at ht
  exact ⟨t, by rw [nhdsWithin_univ]; exact ht, hev⟩

end CliffordAnalysis
