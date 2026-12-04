/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Harmonic
public import CliffordAnalysis.Harmonic.MaximumModulus
public import CliffordAnalysis.Harmonic.MonogenicSingularity
public import CliffordAnalysis.Harmonic.LocalL1Convergence

/-!
# Classical theorems for monogenic functions of `(x₀, x)`

The sources work in `ℝ^{m+1}` with the Cauchy–Riemann operator `∂₀ + D`, the library's smooth CK
model (`Axial/Basic.lean`).  The coordinates of a smooth solution are harmonic on `ℝ^{n+1}`
(`harmonicOnNhd_ckCoordinates_comp`), so the harmonic theorems transfer:

* **Liouville's theorem** [DSS92, II.1.6.3, Theorem 2 (ii)], [BDS82, 12.3.11]: a bounded entire
  solution is constant (`eq_const_of_smoothCKMonogenicOnNhd_univ`);
* **Liouville's theorem for polynomial growth** [DSS92, II.1.6.3, Theorem 2 (i)]: an entire solution
  of growth `C (1 + |y|)^k` is, in coordinates, its Taylor polynomial of degree `k`
  (`eq_sum_iteratedFDeriv_of_smoothCKMonogenicOnNhd_univ`);
* **the maximum modulus theorem** [BDS82, 9.9]: a solution on a connected open set whose
  Euclidean norm `|F|₀² = ∑_A F_A²` attains its maximum there is constant
  (`eqOn_of_isMaxOn_sum_sq_of_smoothCKMonogenicOnNhd`);
* **the mean-value property** on spheres of `ℝ^{n+1}` (`ckCoordinates_eq_inv_smul_integral`), and
  on balls with the constant `(R^{n+1}V_{n+1})⁻¹` of [BDS82, 9.7]
  (`ckCoordinates_eq_inv_smul_setIntegral_ball`);
* **the removable singularity theorem** [BDS82, 12.3.9]: a solution bounded near an isolated
  singularity extends across it (`exists_update_smoothCKMonogenicOnNhd_of_bounded`);
* **real analyticity** of the coordinates (`analyticOnNhd_ckCoordinates`) and **the maximum modulus
  theorem on bounded sets** [BDS82, 9.10] (`sum_sq_le_of_forall_frontier_sum_sq_le_of_smoothCKMonogenicOnNhd`);
* an entire solution of polynomial growth is the CK extension of a polynomial
  (`exists_eq_ckRealize_ckExtension_of_growth`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric InnerProductSpace
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Liouville's theorem for monogenic functions of `(x₀, x)`** [DSS92, II.1.6.3, Theorem 2 (ii),
p. 187], [BDS82, 12.3.11, p. 99], `n ≥ 1`: a smooth solution of `(∂₀ + D) F = 0` on
`ℝ × ℝⁿ` with bounded coordinates is constant. -/
theorem eq_const_of_smoothCKMonogenicOnNhd_univ (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F Set.univ) {M : ℝ} (hM : ∀ p, ‖ckCoordinates F p‖ ≤ M)
    (p q : ℝ × EuclideanPoint n) : F p = F q := by
  set φ := ckSpaceEquiv n
  have hH := harmonicOnNhd_ckCoordinates_comp isOpen_univ hF
  rw [Set.preimage_univ] at hH
  have h := eq_const_of_harmonicOnNhd_univ_pi (by omega) hH (M := M) (fun y => hM _)
    (φ.symm p) (φ.symm q)
  rw [Function.comp_apply, Function.comp_apply, φ.apply_symm_apply, φ.apply_symm_apply] at h
  exact (euclideanCliffordCoordinateEquiv n).injective h

/-- **Liouville's theorem for polynomial growth for monogenic functions of `(x₀, x)`**
[DSS92, II.1.6.3, Theorem 2 (i), p. 187], `n ≥ 1`: a smooth solution of `(∂₀ + D) F = 0` on
`ℝ × ℝⁿ` whose coordinates, read on `ℝ^{n+1}`, grow like `C (1 + |y|)^k` is there its Taylor
polynomial of degree `k` at `0`. -/
theorem eq_sum_iteratedFDeriv_of_smoothCKMonogenicOnNhd_univ (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F Set.univ) {C : ℝ} {k : ℕ}
    (hC : ∀ y, ‖(ckCoordinates F ∘ ckSpaceEquiv n) y‖ ≤ C * (1 + ‖y‖) ^ k)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (ckCoordinates F ∘ ckSpaceEquiv n) y = ∑ j ∈ Finset.range (k + 1),
      (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j (ckCoordinates F ∘ ckSpaceEquiv n) 0 (fun _ => y) := by
  have hH := harmonicOnNhd_ckCoordinates_comp isOpen_univ hF
  rw [Set.preimage_univ] at hH
  exact eq_sum_iteratedFDeriv_of_growth_pi (by omega) hH hC y

/-- **The maximum modulus theorem for monogenic functions of `(x₀, x)`** [BDS82, 9.9, p. 56],
`n ≥ 1`: a smooth solution of `(∂₀ + D) F = 0` on a connected open `Ω` whose Euclidean norm
`|F|₀² = ∑_A F_A²` attains its maximum at a point of `Ω` is constant on `Ω`. -/
theorem eqOn_of_isMaxOn_sum_sq_of_smoothCKMonogenicOnNhd (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hF : SmoothCKMonogenicOnNhd F Ω)
    {a : ℝ × EuclideanPoint n} (ha : a ∈ Ω)
    (hmax : ∀ p ∈ Ω, ∑ s, ckCoordinates F p s ^ 2 ≤ ∑ s, ckCoordinates F a s ^ 2) :
    ∀ p ∈ Ω, F p = F a := by
  set φ := ckSpaceEquiv n
  have hmem : ∀ p, p ∈ Ω → φ.symm p ∈ φ ⁻¹' Ω := fun p hp => by
    rw [Set.mem_preimage, φ.apply_symm_apply]; exact hp
  have h := eqOn_of_isMaxOn_sum_sq_of_harmonicOnNhd (by omega) (hΩ.preimage φ.continuous)
    (φ.toHomeomorph.isPreconnected_preimage.2 hΩc) (harmonicOnNhd_ckCoordinates_comp hΩ hF)
    (hmem a ha) (fun y hy => by
      show ∑ i, ckCoordinates F (φ y) i ^ 2 ≤ ∑ i, ckCoordinates F (φ (φ.symm a)) i ^ 2
      rw [φ.apply_symm_apply]; exact hmax _ hy)
  intro p hp
  have hp' := h (φ.symm p) (hmem p hp)
  rw [Function.comp_apply, Function.comp_apply, φ.apply_symm_apply, φ.apply_symm_apply] at hp'
  exact (euclideanCliffordCoordinateEquiv n).injective hp'

/-- **The mean-value property for monogenic functions of `(x₀, x)`**, on spheres, `n ≥ 1`: for a
smooth solution of `(∂₀ + D) F = 0` on an open `Ω` containing the closed Euclidean ball of radius
`r` about `p` in `ℝ^{n+1}`, the coordinates at `p` are their mean over the sphere
`p + r S^n`. -/
theorem ckCoordinates_eq_inv_smul_integral (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {p : ℝ × EuclideanPoint n} {r : ℝ}
    (hr : 0 < r) (hB : closedBall ((ckSpaceEquiv n).symm p) r ⊆ ckSpaceEquiv n ⁻¹' Ω) :
    ckCoordinates F p = ((sphereMeasure (n + 1)).real Set.univ)⁻¹ •
      ∫ ζ, ckCoordinates F (p + r • ckSpaceEquiv n (ζ : EuclideanSpace ℝ (Fin (n + 1))))
        ∂sphereMeasure (n + 1) := by
  set φ := ckSpaceEquiv n
  have hH := harmonicOnNhd_ckCoordinates_comp hΩ hF
  have h := eq_inv_smul_integral_of_harmonicOnNhd (by omega) hr
    (hH.continuousOn.mono hB) (hH.mono (ball_subset_closedBall.trans hB)) (c := φ.symm p)
  simp only [Function.comp_apply, map_add, map_smul] at h
  exact h

/-- **The removable singularity theorem for monogenic functions of `(x₀, x)`** [BDS82, 12.3.9, p. 98],
`n ≥ 1`: a smooth solution of `(∂₀ + D) F = 0` on `Ω ∖ {a}`, `a ∈ Ω` open, with coordinates bounded
near `a`, becomes a smooth solution on `Ω` once its value at `a` is corrected. -/
theorem exists_update_smoothCKMonogenicOnNhd_of_bounded (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) {a : ℝ × EuclideanPoint n} (ha : a ∈ Ω)
    (hF : SmoothCKMonogenicOnNhd F (Ω \ {a})) {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ p, p ≠ a → dist p a < ε → ‖ckCoordinates F p‖ ≤ M) :
    ∃ b, SmoothCKMonogenicOnNhd (Function.update F a b) Ω := by
  set φ := ckSpaceEquiv n
  set y₀ := φ.symm a
  set U := ckCoordinates F ∘ φ
  have hΩ' : IsOpen (φ ⁻¹' Ω) := hΩ.preimage φ.continuous
  have hΩa : IsOpen (Ω \ {a}) := hΩ.sdiff isClosed_singleton
  have hH := harmonicOnNhd_ckCoordinates_comp hΩa hF
  have hne : ∀ y, y ≠ y₀ → φ y ≠ a := fun y hy h => hy (by rw [← φ.symm_apply_apply y, h])
  have hφy₀ : φ y₀ = a := by simp [y₀]
  have hnhd : φ ⁻¹' Ω ∩ φ ⁻¹' ball a ε ∈ 𝓝 y₀ :=
    Filter.inter_mem (hΩ'.mem_nhds (by simpa [y₀] using ha))
      (φ.continuous.continuousAt.preimage_mem_nhds (by rw [hφy₀]; exact ball_mem_nhds a hε))
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 hnhd
  have hU : HarmonicOnNhd U (ball y₀ ρ \ {y₀}) := fun y hy =>
    hH y ⟨(hρsub hy.1).1, hne y hy.2⟩
  have hUM : ∀ y ∈ ball y₀ ρ \ {y₀}, ‖U y‖ ≤ M := fun y hy =>
    hM (φ y) (hne y hy.2) (hρsub hy.1).2
  obtain ⟨c, hc⟩ := exists_harmonicOnNhd_update_of_bounded_at (by omega) hU hUM
  set b := (euclideanCliffordCoordinateEquiv n).symm c
  set F' := Function.update F a b
  refine ⟨b, ?_⟩
  have hU' : ckCoordinates F' ∘ φ = Function.update U y₀ c := by
    funext y
    by_cases hy : y = y₀
    · subst hy; simp [F', U, b, ckCoordinates, hφy₀]
    · simp [F', U, ckCoordinates, Function.update_of_ne hy, Function.update_of_ne (hne y hy)]
  have hH' : HarmonicOnNhd (ckCoordinates F' ∘ φ) (φ ⁻¹' Ω) := by
    rw [hU']
    intro y hy
    by_cases hy0 : y = y₀
    · exact hc y (by rw [hy0]; exact mem_ball_self hρ)
    · refine (harmonicAt_congr_nhds ?_).1 (hH y ⟨hy, hne y hy0⟩)
      filter_upwards [isOpen_ne.mem_nhds hy0] with z hz
      simp only [Function.update_of_ne hz]
      rfl
  have hcomp : ckCoordinates F' = (ckCoordinates F' ∘ φ) ∘ φ.symm := by funext p; simp
  have hmaps : Set.MapsTo φ.symm Ω (φ ⁻¹' Ω) := fun p hp => by simpa using hp
  have hsm : ContDiffOn ℝ ∞ (ckCoordinates F') Ω := by
    rw [hcomp]
    have hL : ContDiffOn ℝ ∞ (ckCoordinates F' ∘ φ) (φ ⁻¹' Ω) := fun y hy =>
      (contDiffAt_of_harmonicAt_pi (by omega) (hH' y hy)).contDiffWithinAt
    exact hL.comp φ.symm.contDiff.contDiffOn hmaps
  have hDoff : ∀ q ∈ Ω, q ≠ a → smoothCKDirac F' q = 0 := fun q hq hqa => by
    rw [smoothCKDirac_congr_of_eventuallyEq (show F' =ᶠ[𝓝 q] F from
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hqa) fun z hz => Function.update_of_ne hz _ _)]
    exact (hF q ⟨hq, hqa⟩).2
  refine (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨hsm, fun q hq => ?_⟩
  by_cases hqa : q ≠ a
  · exact hDoff q hq hqa
  push Not at hqa
  rw [hqa]
  -- at `a`: `(∂₀ + D) F'` is continuous there in coordinates and vanishes nearby
  set G := ckCoordinates F'
  set Ψ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n := fun q =>
    fderiv ℝ G q ((1 : ℝ), (0 : EuclideanPoint n)) +
      ∑ j, cliffordCoordinateMulι j (fderiv ℝ G q ((0 : ℝ), standardBasisVector j))
  have hΨ : ∀ q ∈ Ω, euclideanCliffordCoordinateEquiv n (smoothCKDirac F' q) = Ψ q := fun q hq =>
    euclideanCliffordCoordinateEquiv_smoothCKDirac
      ((hsm.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp))
  have hcont : ContinuousAt Ψ a := by
    have hfd : ContinuousAt (fderiv ℝ G) a :=
      ((hsm.contDiffAt (hΩ.mem_nhds ha)).fderiv_right (m := 1) (by norm_cast)).continuousAt
    exact (hfd.clm_apply continuousAt_const).add (tendsto_finsetSum _ fun j _ =>
      (cliffordCoordinateMulι j).continuous.continuousAt.comp (hfd.clm_apply continuousAt_const))
  have hzero : ∀ᶠ q in 𝓝[≠] a, Ψ q = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds ha), self_mem_nhdsWithin] with q hq' hqa
    rw [← hΨ q hq', hDoff q hq' hqa, map_zero]
  have hΨa : Ψ a = 0 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [hΨ a ha, hΨa, Pi.zero_apply, map_zero]

/-- **Monogenic functions of `(x₀, x)` are real analytic**, `n ≥ 1`: the coordinates of a smooth
solution of `(∂₀ + D) F = 0` on an open `Ω ⊆ ℝ × ℝⁿ` are analytic on `Ω`. -/
theorem analyticOnNhd_ckCoordinates (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) : AnalyticOnNhd ℝ (ckCoordinates F) Ω := by
  set φ := ckSpaceEquiv n
  have hA := analyticOnNhd_of_harmonicOnNhd_pi (by omega) (hΩ.preimage φ.continuous)
    (harmonicOnNhd_ckCoordinates_comp hΩ hF)
  have h := hA.comp ((φ.symm : ℝ × EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).analyticOnNhd Ω)
    (fun p hp => by simpa using hp)
  convert h using 1
  funext p
  simp [φ]

/-- **The maximum modulus theorem on bounded sets for monogenic functions of `(x₀, x)`**
[BDS82, 9.10, p. 57], `n ≥ 1`: for a smooth solution of `(∂₀ + D) F = 0` on a bounded open `Ω`
with coordinates continuous on the closure, `|F|₀² ≤ M²` on the frontier gives it on the closure. -/
theorem sum_sq_le_of_forall_frontier_sum_sq_le_of_smoothCKMonogenicOnNhd (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : ContinuousOn (ckCoordinates F) (closure Ω))
    (hF : SmoothCKMonogenicOnNhd F Ω) {M : ℝ}
    (hM : ∀ p ∈ frontier Ω, ∑ s, ckCoordinates F p s ^ 2 ≤ M ^ 2) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ closure Ω) : ∑ s, ckCoordinates F p s ^ 2 ≤ M ^ 2 := by
  set φ := ckSpaceEquiv n
  have hb' : Bornology.IsBounded (φ ⁻¹' Ω) := by
    rw [← φ.image_symm_eq_preimage]
    exact (ContinuousLinearMap.lipschitzWith
      (φ.symm : ℝ × EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))).isBounded_image hb
  have hcl : closure (φ ⁻¹' Ω) = φ ⁻¹' closure Ω := (φ.preimage_closure Ω).symm
  have hfr : frontier (φ ⁻¹' Ω) = φ ⁻¹' frontier Ω := (φ.toHomeomorph.preimage_frontier Ω).symm
  have h := sum_sq_le_of_forall_frontier_sum_sq_le (by omega) (hΩ.preimage φ.continuous) hb'
    (u := ckCoordinates F ∘ φ) (by rw [hcl]; exact hc.comp φ.continuous.continuousOn fun y hy => hy)
    (harmonicOnNhd_ckCoordinates_comp hΩ hF) (M := M) (fun y hy => by
      rw [hfr] at hy
      exact hM (φ y) hy)
    (x₀ := φ.symm p) (by rw [hcl, Set.mem_preimage, φ.apply_symm_apply]; exact hp)
  rwa [Function.comp_apply, φ.apply_symm_apply] at h

/-- **An entire monogenic function of `(x₀, x)` of polynomial growth is a CK extension**, `n ≥ 1`:
a smooth solution of `(∂₀ + D) F = 0` on `ℝ × ℝⁿ` whose coordinates on `ℝ^{n+1}` grow like
`C (1 + |y|)^k` is the realized CK extension of a Clifford polynomial, its boundary value.  Its
coordinates are polynomials (`exists_mvPolynomial_of_growth`), so `F` is a realized CK polynomial,
CK-monogenic, hence the CK extension of its boundary value. -/
theorem exists_eq_ckRealize_ckExtension_of_growth (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F Set.univ) {C : ℝ} {k : ℕ}
    (hC : ∀ y, ‖(ckCoordinates F ∘ ckSpaceEquiv n) y‖ ≤ C * (1 + ‖y‖) ^ k) :
    ∃ f : CliffordPolynomial n, F = ckRealize n (ckExtension f) := by
  set φ := ckSpaceEquiv n
  have hH := harmonicOnNhd_ckCoordinates_comp isOpen_univ hF
  rw [Set.preimage_univ] at hH
  choose Q _ hQ using fun s : Finset (Fin n) => exists_mvPolynomial_of_growth (by omega)
    (hH.comp_CLM (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ))
    (abs_apply_le_of_norm_le hC s)
  set σ : Fin (n + 1) → Option (Fin n) := Fin.cases none some
  set P : CKPolynomial n := ∑ s, CKPolynomial.tmul (euclideanCliffordBasis n s)
    (MvPolynomial.rename σ (Q s))
  have hσ : ∀ p : ℝ × EuclideanPoint n, ckEvalPoint p ∘ σ = fun i => (φ.symm p) i := by
    intro p
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [σ, ckEvalPoint, φ, ckSpaceEquiv_symm_apply]
  have hreal : ckRealize n P = F := by
    funext p
    rw [map_sum, Finset.sum_apply]
    simp only [ckRealize_tmul, MvPolynomial.eval_rename, hσ]
    have hcoord : ∀ s, MvPolynomial.eval (fun i => (φ.symm p) i) (Q s) =
        (euclideanCliffordBasis n).repr (F p) s := by
      intro s
      rw [← hQ s (φ.symm p)]
      simp [ckCoordinates]
      rfl
    simp only [hcoord]
    exact (euclideanCliffordBasis n).sum_repr (F p)
  have hP : ckDirac P = 0 :=
    (ckSmooth_and_smoothCKDirac_ckRealize_eq_zero_iff P).1
      ⟨ckRealize_ckSmooth P, by rw [hreal]; funext p; exact (hF p trivial).2⟩
  exact ⟨ckBoundaryEval P, by rw [← eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero P hP, hreal]⟩

/-- **The mean-value theorem for monogenic functions of `(x₀, x)`** [BDS82, 9.7, p. 54],
[DSS92, II.0.2.2, Theorem 3, p. 149], `n ≥ 1`: for a smooth solution of `(∂₀ + D) F = 0` on an open
`Ω` containing the closed ball `B̄(y, r)` of `ℝ^{n+1}`, the coordinates at `y` are their mean over
the ball, `vol B(y, r) · G(y) = ∫_{B(y, r)} G`. -/
theorem setIntegral_ball_ckCoordinates (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    (hr : 0 < r) (hB : closedBall y r ⊆ ckSpaceEquiv n ⁻¹' Ω) :
    ∫ z in ball y r, (ckCoordinates F ∘ ckSpaceEquiv n) z =
      MeasureTheory.volume.real (ball y r) • (ckCoordinates F ∘ ckSpaceEquiv n) y := by
  have hH := harmonicOnNhd_ckCoordinates_comp hΩ hF
  exact setIntegral_ball_eq_of_harmonicOnNhd (by omega) hr (hH.continuousOn.mono hB)
    (hH.mono (ball_subset_closedBall.trans hB))

/-- **The mean-value theorem of [BDS82, 9.7, p. 54] with the book's constant**, `n ≥ 1`: for a
smooth solution of `(∂₀ + D) F = 0` on an open `Ω` containing the closed ball `B̄(a, R)` of
`ℝ^{n+1}`, `F(a) = (R^{n+1} V_{n+1})⁻¹ ∫_{B(a, R)} F`, `V_{n+1} = σ(Sⁿ)/(n + 1)`, in coordinates. -/
theorem ckCoordinates_eq_inv_smul_setIntegral_ball (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {a : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hR : 0 < R) (hB : closedBall a R ⊆ ckSpaceEquiv n ⁻¹' Ω) :
    (ckCoordinates F ∘ ckSpaceEquiv n) a =
      (R ^ (n + 1) * ((sphereMeasure (n + 1)).real Set.univ / (n + 1 : ℕ)))⁻¹ •
        ∫ z in ball a R, (ckCoordinates F ∘ ckSpaceEquiv n) z := by
  have hV : MeasureTheory.volume.real (ball a R) =
      R ^ (n + 1) * ((sphereMeasure (n + 1)).real Set.univ / (n + 1 : ℕ)) := by
    rw [sphereMeasure_real_univ, MeasureTheory.measureReal_def, EuclideanSpace.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_ofReal (by positivity), Fintype.card_fin]
    field_simp
  have hV0 : MeasureTheory.volume.real (ball a R) ≠ 0 := by
    rw [hV]
    have := sphereMeasure_real_univ_pos (Nat.succ_pos n)
    positivity
  rw [setIntegral_ball_ckCoordinates hn hΩ hF hR hB, ← hV, smul_smul, inv_mul_cancel₀ hV0,
    one_smul]

/-- **Locally `L²`-convergent monogenic functions of `(x₀, x)` converge locally uniformly**
[DSS92, II.0.2.2, Theorem 4, p. 150], `n ≥ 1`: if smooth solutions `Fₖ` of `(∂₀ + D) Fₖ = 0` on an
open `Ω` have coordinates on `ℝ^{n+1}` converging in the square mean on each compact subset to those
of `φ`, they converge locally uniformly to a smooth solution whose coordinates agree with `φ`
almost everywhere on each compact set. -/
theorem exists_smoothCKMonogenicOnNhd_tendstoLocallyUniformlyOn_of_sq (hn : 1 ≤ n)
    {F : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordCoordinates n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : ∀ k, SmoothCKMonogenicOnNhd (F k) Ω)
    (hm : ∀ k s K, IsCompact K → K ⊆ ckSpaceEquiv n ⁻¹' Ω →
      MeasureTheory.AEStronglyMeasurable (fun y => (ckCoordinates (F k) ∘ ckSpaceEquiv n) y s - φ y s)
        (MeasureTheory.volume.restrict K))
    (hsq : ∀ k s K, IsCompact K → K ⊆ ckSpaceEquiv n ⁻¹' Ω →
      MeasureTheory.IntegrableOn (fun y => ((ckCoordinates (F k) ∘ ckSpaceEquiv n) y s - φ y s) ^ 2) K)
    (hlim : ∀ s K, IsCompact K → K ⊆ ckSpaceEquiv n ⁻¹' Ω →
      Tendsto (fun k => ∫ y in K, ((ckCoordinates (F k) ∘ ckSpaceEquiv n) y s - φ y s) ^ 2) atTop
        (𝓝 0)) :
    ∃ f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n, SmoothCKMonogenicOnNhd f Ω ∧
      TendstoLocallyUniformlyOn (fun k => ckCoordinates (F k)) (ckCoordinates f) atTop Ω ∧
      ∀ s K, IsCompact K → K ⊆ ckSpaceEquiv n ⁻¹' Ω →
        (fun y => (ckCoordinates f ∘ ckSpaceEquiv n) y s) =ᵐ[MeasureTheory.volume.restrict K]
          fun y => φ y s := by
  set e := ckSpaceEquiv n
  have hΩ' : IsOpen (e ⁻¹' Ω) := hΩ.preimage e.continuous
  have hH : ∀ k, HarmonicOnNhd (ckCoordinates (F k) ∘ e) (e ⁻¹' Ω) := fun k =>
    harmonicOnNhd_ckCoordinates_comp hΩ (hF k)
  choose G _ hG hGae using fun s : Finset (Fin n) =>
    exists_harmonicOnNhd_tendstoLocallyUniformlyOn_of_sq (by omega) hΩ'
      (fun k => (hH k).comp_CLM (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ))
      (fun k K hK hKΩ => hm k s K hK hKΩ) (fun k K hK hKΩ => hsq k s K hK hKΩ)
      (fun K hK hKΩ => hlim s K hK hKΩ)
  set f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun p =>
    (euclideanCliffordCoordinateEquiv n).symm fun s => G s (e.symm p)
  have hfc : ckCoordinates f ∘ e = fun y s => G s y := by
    funext y s
    simp [f, ckCoordinates]
  have hloc' : TendstoLocallyUniformlyOn (fun k => ckCoordinates (F k) ∘ e) (ckCoordinates f ∘ e)
      atTop (e ⁻¹' Ω) := by
    rw [hfc]
    exact tendstoLocallyUniformlyOn_pi_of_forall fun s => hG s
  have hloc : TendstoLocallyUniformlyOn (fun k => ckCoordinates (F k)) (ckCoordinates f) atTop Ω := by
    have h := hloc'.comp e.symm (fun p hp => by simpa using hp) e.symm.continuous.continuousOn
    simpa [Function.comp_def] using h
  refine ⟨f, smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn hn hΩ (Eventually.of_forall hF)
    hloc, hloc, fun s K hK hKΩ => ?_⟩
  rw [hfc]
  exact hGae s K hK hKΩ

/-- **An entire monogenic function of `(x₀, x)` with a limit at infinity is constant**
[BDS82, 12.3.12, p. 99], `n ≥ 1`: the limit bounds its coordinates off a compact set, continuity
on it. -/
theorem eq_const_of_smoothCKMonogenicOnNhd_univ_of_tendsto (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F Set.univ) {c : EuclideanCliffordCoordinates n}
    (hlim : Tendsto (ckCoordinates F) (cocompact _) (𝓝 c)) (p q : ℝ × EuclideanPoint n) :
    F p = F q := by
  have hcont : Continuous (ckCoordinates F) :=
    continuousOn_univ.1 ((smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_univ).1 hF).1.continuousOn
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 (hlim (ball_mem_nhds c one_pos))
  obtain ⟨C, hC⟩ := ht.exists_bound_of_continuousOn hcont.continuousOn
  refine eq_const_of_smoothCKMonogenicOnNhd_univ hn hF (M := max C (‖c‖ + 1)) (fun z => ?_) p q
  by_cases hz : z ∈ t
  · exact (hC z hz).trans (le_max_left _ _)
  · have hzc : dist (ckCoordinates F z) c < 1 := hts hz
    have := norm_le_norm_add_norm_sub' (ckCoordinates F z) c
    rw [← dist_eq_norm] at this
    exact le_max_of_le_right (by linarith)

/-- **Unique continuation from a point for monogenic functions of `(x₀, x)`**, `n ≥ 1`: a smooth
solution of `(∂₀ + D) F = 0` on a connected open `Ω`, all of whose coordinate derivatives vanish at
one of its points, vanishes on `Ω`. -/
theorem eqOn_zero_of_iteratedFDeriv_eq_zero_of_smoothCKMonogenicOnNhd (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hF : SmoothCKMonogenicOnNhd F Ω)
    {p₀ : ℝ × EuclideanPoint n} (hp₀ : p₀ ∈ Ω)
    (h0 : ∀ m, iteratedFDeriv ℝ m (ckCoordinates F) p₀ = 0) : Set.EqOn F 0 Ω := by
  set φ := ckSpaceEquiv n
  have hΩ' : IsOpen (φ ⁻¹' Ω) := hΩ.preimage φ.continuous
  have hH := harmonicOnNhd_ckCoordinates_comp hΩ hF
  have hq₀ : φ.symm p₀ ∈ φ ⁻¹' Ω := by rw [Set.mem_preimage, φ.apply_symm_apply]; exact hp₀
  have hsm : ContDiffAt ℝ ∞ (ckCoordinates F ∘ φ) (φ.symm p₀) :=
    contDiffAt_of_harmonicAt_pi (by omega) (hH _ hq₀)
  have h0' : ∀ m, iteratedFDeriv ℝ m (ckCoordinates F ∘ φ) (φ.symm p₀) = 0 := fun m => by
    have h := φ.iteratedFDerivWithin_comp_right (ckCoordinates F) uniqueDiffOn_univ
      (x := φ.symm p₀) (Set.mem_univ _) m
    rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
      φ.apply_symm_apply, h0 m] at h
    rw [h]
    ext
    simp
  intro p hp
  have hs : ∀ s, (ckCoordinates F ∘ φ) (φ.symm p) s = 0 := fun s => by
    set pr := (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)
    refine eqOn_zero_of_iteratedFDeriv_eq_zero (by omega) hΩ'
      (φ.toHomeomorph.isPreconnected_preimage.2 hΩc) (hH.comp_CLM pr) hq₀ (fun m => ?_)
      (show φ.symm p ∈ φ ⁻¹' Ω by rw [Set.mem_preimage, φ.apply_symm_apply]; exact hp)
    have hj := pr.iteratedFDeriv_comp_left hsm (i := m) (by exact_mod_cast le_top)
    rw [hj, h0' m]
    ext
    simp
  have h := funext hs
  rw [Function.comp_apply, φ.apply_symm_apply] at h
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [Pi.zero_apply, map_zero]
  exact h

/-- **Liouville's theorem for growth `o(|y|^{k+1})` for monogenic functions of `(x₀, x)`**, `n ≥ 1`:
an entire smooth solution of `(∂₀ + D) F = 0` whose coordinates, read on `ℝ^{n+1}`, are
`o(|y|^{k+1})` at infinity is there its Taylor polynomial of degree `k` at `0`. -/
theorem eq_sum_iteratedFDeriv_of_smoothCKMonogenicOnNhd_univ_of_isLittleO (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F Set.univ) {k : ℕ}
    (ho : (ckCoordinates F ∘ ckSpaceEquiv n) =o[cocompact _] fun y => ‖y‖ ^ (k + 1))
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (ckCoordinates F ∘ ckSpaceEquiv n) y = ∑ j ∈ Finset.range (k + 1),
      (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j (ckCoordinates F ∘ ckSpaceEquiv n) 0 (fun _ => y) := by
  have hH := harmonicOnNhd_ckCoordinates_comp isOpen_univ hF
  rw [Set.preimage_univ] at hH
  exact eq_sum_iteratedFDeriv_of_isLittleO_pi (by omega) hH ho y

/-- **A bounded monogenic function of `(x₀, x)` off a point is constant**, `n ≥ 1`: a smooth solution
of `(∂₀ + D) F = 0` on `(ℝ × ℝⁿ) ∖ {a}` with bounded coordinates is constant there. -/
theorem eq_const_of_smoothCKMonogenicOnNhd_compl_singleton (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {a : ℝ × EuclideanPoint n}
    (hF : SmoothCKMonogenicOnNhd F {a}ᶜ) {M : ℝ} (hM : ∀ p, p ≠ a → ‖ckCoordinates F p‖ ≤ M)
    {p q : ℝ × EuclideanPoint n} (hp : p ≠ a) (hq : q ≠ a) : F p = F q := by
  obtain ⟨b, hb⟩ := exists_update_smoothCKMonogenicOnNhd_of_bounded hn isOpen_univ
    (Set.mem_univ a) (by rwa [← Set.compl_eq_univ_sdiff]) one_pos (fun z hz _ => hM z hz)
  set G := Function.update F a b
  have hGM : ∀ z, ‖ckCoordinates G z‖ ≤ max M ‖ckCoordinates G a‖ := fun z => by
    by_cases hz : z = a
    · rw [hz]; exact le_max_right _ _
    · have : ckCoordinates G z = ckCoordinates F z := by
        simp [G, ckCoordinates, Function.update_of_ne hz]
      rw [this]
      exact (hM z hz).trans (le_max_left _ _)
  have h := eq_const_of_smoothCKMonogenicOnNhd_univ hn hb hGM p q
  simpa [G, Function.update_of_ne hp, Function.update_of_ne hq] using h

/-- **Interior estimates for monogenic functions of `(x₀, x)`**, `n ≥ 1`: for a smooth solution of
`(∂₀ + D) F = 0` on an open `Ω` with `B̄(y, R) ⊆ Ω` in `ℝ^{n+1}`, each coordinate `G_s`, bounded by
`M` there, has `|∂_{v₁} ⋯ ∂_{vₘ} G_s(y)| ≤ ((n + 1) m / R)^m |v₁| ⋯ |vₘ| M`. -/
theorem abs_iteratedDirDeriv_ckCoordinates_le (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) (s : Finset (Fin n))
    (vs : List (EuclideanSpace ℝ (Fin (n + 1)))) {y : EuclideanSpace ℝ (Fin (n + 1))} {R M : ℝ}
    (hR : 0 < R) (hB : closedBall y R ⊆ ckSpaceEquiv n ⁻¹' Ω)
    (hM : ∀ z ∈ closedBall y R, |(ckCoordinates F ∘ ckSpaceEquiv n) z s| ≤ M) :
    |iteratedDirDeriv vs (fun z => (ckCoordinates F ∘ ckSpaceEquiv n) z s) y| ≤
      (((n + 1 : ℕ) : ℝ) * vs.length / R) ^ vs.length * (vs.map (fun v => ‖v‖)).prod * M :=
  abs_iteratedDirDeriv_le (by omega) ((harmonicOnNhd_ckCoordinates_comp hΩ hF).comp_CLM
    (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)) vs hR hB hM

/-- **Taylor expansion of monogenic functions of `(x₀, x)`**, `n ≥ 1`: for a smooth solution of
`(∂₀ + D) F = 0` on an open `Ω` with `B̄(y, R) ⊆ Ω` in `ℝ^{n+1}` and a coordinate `G_s` bounded by
`M` there, `G_s(y + h) = ∑ₘ ∂_h^m G_s(y)/m!` when `2 (n + 1) e |h| < R`. -/
theorem hasSum_iteratedDirDeriv_ckCoordinates (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) (s : Finset (Fin n))
    {y : EuclideanSpace ℝ (Fin (n + 1))} {R M : ℝ} (hR : 0 < R)
    (hB : closedBall y R ⊆ ckSpaceEquiv n ⁻¹' Ω)
    (hM : ∀ z ∈ closedBall y R, |(ckCoordinates F ∘ ckSpaceEquiv n) z s| ≤ M)
    {h : EuclideanSpace ℝ (Fin (n + 1))} (hh : 2 * ((n + 1 : ℕ) : ℝ) * Real.exp 1 * ‖h‖ < R) :
    HasSum (fun m => iteratedDirDeriv (List.replicate m h)
        (fun z => (ckCoordinates F ∘ ckSpaceEquiv n) z s) y / m.factorial)
      ((ckCoordinates F ∘ ckSpaceEquiv n) (y + h) s) :=
  hasSum_iteratedDirDeriv_of_harmonicOnNhd (by omega) (hΩ.preimage (ckSpaceEquiv n).continuous)
    ((harmonicOnNhd_ckCoordinates_comp hΩ hF).comp_CLM
      (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)) hR hB hM hh

end CliffordAnalysis
