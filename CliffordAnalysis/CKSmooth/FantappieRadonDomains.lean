/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.FantappieRadon

/-!
# [BDS84, Theorems 5 and 6] on the three domains

[BDS84, §8, pp. 67–69]. For the polydisc `Λ(R)`, the domain `Λ̃(R) = {∑ⱼ Rⱼ |ζⱼ| < 1}` and the
ball `B*(0, R) = {∑ⱼ |ζⱼ|² < R²}` of `ℂⁿ` (`Calculus/ReinhardtDomains.lean`):

* **Theorem 5** (`fantappieRadon_polydisc`, `fantappieRadon_simplex`, `fantappieRadon_hermitian`):
  for an analytic functional `T` on the closure, `𝒫(T)` is left monogenic in `Π(R)`, `Π̃(R)`,
  `Π*(R) = {|x₀| + |x| < 1/R}` respectively, with a multiple Taylor series converging absolutely
  there; conversely (`exists_fantappieRadon_eq_polydisc`, `…_simplex`, `…_hermitian`) every left
  monogenic function there with an absolutely convergent multiple Taylor series is `𝒫(T)`, `T`
  built from its moments `T(ζ^α) = (α!/|α|!) b_{(0, α)}`, the bounds on the moments read off the
  trace `x₀ = 0` (`exists_bound_planeWaveMonomial_smul`, a compactness argument) through the
  multinomial asymptotics of `Calculus/AnalyticFunctional.lean`;
* **Theorem 6** (`fantappie_theorem_6_simplex`, `fantappie_theorem_6_hermitian`): a function
  holomorphic in `Λ̃(R)`, respectively `B*(0, R)`, has on `Π(R)`, respectively `Π*(R⁻¹)`, a
  unique left monogenic extension of its restriction to `ℝⁿ`, whose multiple Taylor series
  converges absolutely there, the region being optimal: the extension is `𝒫(T)` for the functional
  `T` on `Λ̄(R)`, respectively `B̄*(0, R⁻¹)`, with moments `(α!/|α|!) c_α(f)`;
* `not_complexCKMonogenicOn_fantappieRadon_hermitian` — as printed, Theorem 5 pairs `B*(0, R)` with
  `Π*(R⁻¹) = {|x₀| + |x| < R}`: for `R = 2` the point evaluation at `(2, 0, …, 0) ∈ B̄*(0, 2)` has a
  transform that is not monogenic there, `1/(1 − 2x₁)` on the `x₁`-axis.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Finset MvPolynomial Filter Topology Metric Set
open scoped Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ### Uniqueness and series -/

theorem ccRe_ccIm_ext {c d : ComplexCliffordCoordinates n} (h1 : ccRe c = ccRe d)
    (h2 : ccIm c = ccIm d) : c = d :=
  funext fun A => Complex.ext (congrFun h1 A) (congrFun h2 A)

/-- **Uniqueness**: two left monogenic `Aᶜ`-valued functions on an open set star-shaped about the
origin that agree on `x₀ = 0` agree. -/
theorem eqOn_of_complexCKMonogenicOn (hn : n ≠ 0) {f g : ℝ × EuclideanPoint n →
    ComplexCliffordCoordinates n} {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hΩs : StarConvex ℝ 0 Ω) (h0 : (0 : ℝ × EuclideanPoint n) ∈ Ω)
    (hf : ComplexCKMonogenicOn f Ω) (hg : ComplexCKMonogenicOn g Ω)
    (htr : ∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ Ω → f (0, x) = g (0, x)) : EqOn f g Ω := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  have hc : IsPreconnected Ω := (StarConvex.isPathConnected hΩs h0).isConnected.isPreconnected
  have h1 := eqOn_of_smoothCKMonogenicOnNhd hn1 hΩ hc hf.1 hg.1 hΩ subset_rfl h0 rfl
    fun p hp hp0 => by
      obtain ⟨t, x⟩ := p
      simp only at hp0; subst hp0
      simp [htr x hp]
  have h2 := eqOn_of_smoothCKMonogenicOnNhd hn1 hΩ hc hf.2 hg.2 hΩ subset_rfl h0 rfl
    fun p hp hp0 => by
      obtain ⟨t, x⟩ := p
      simp only at hp0; subst hp0
      simp [htr x hp]
  exact fun p hp => ccRe_ccIm_ext ((𝔈).symm.injective (h1 hp)) ((𝔈).symm.injective (h2 hp))

/-- **Grouping a multi-index series by degree**, in a finite-dimensional space. -/
theorem hasSum_sum_piAntidiag {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : (Fin m → ℕ) → E} {a : E} (h : HasSum g a) :
    HasSum (fun k => ∑ κ ∈ piAntidiag univ k, g κ) a := by
  set e := piAntidiagSigmaEquiv m
  have hs : Summable fun κ => ‖g κ‖ := summable_norm_iff.2 h.summable
  have hsig := (e.hasSum_iff.2 h).sigma fun k => hasSum_fintype _
  refine hsig.congr_fun fun k => ?_
  rw [← Finset.sum_coe_sort]
  rfl

/-- **The transform on `x₀ = 0`**, for moments with `(|α|!/α!) T(ζ^α) = b_α`: where the kernel
has the bounds of `KernelBoundsAt` at `(0, x)`, `∑_α x^α b_α = 𝒫(T)(0, x)`. -/
theorem hasSum_fantappieRadon_zero_fst {S : Set (Fin n → ℂ)}
    {T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n} (hT : IsAnalyticFunctional S T)
    {b : (Fin n →₀ ℕ) → ComplexCliffordCoordinates n}
    (hb : ∀ α : Fin n →₀ ℕ, (Nat.multinomial univ (⇑α) : ℝ) • T (cMonomial α) = b α) {x : EuclideanPoint n}
    (hx : KernelBoundsAt S (ckVec ((0 : ℝ), x))) :
    HasSum (fun k => ∑ κ ∈ piAntidiag univ k, (∏ j, x j ^ κ j) •
      b (Finsupp.equivFunOnFinite.symm κ)) (fantappieRadon T (0, x)) := by
  obtain ⟨ε, hε, ⟨q, hq, hρ⟩, -⟩ := hx
  refine (hasSum_fantappieTerm hT hε hq hρ).congr_fun fun k => ?_
  rw [fantappieTerm_zero_fst hT]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← hb, smul_smul, mul_comm]
  simp

/-! ### Bounds on compact sets from absolute convergence -/

/-- **An absolutely convergent multiple series is bounded on compact sets**: if
`∑_β |p^β b_β| < ∞` at every point of an open `Ω`, the terms are bounded uniformly on a compact
`K ⊆ Ω` — each point of `Ω` lies in a box dominated by a point of `Ω`. -/
theorem exists_bound_planeWaveMonomial_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : (Fin (n + 1) → ℕ) → E} {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hb : ∀ p ∈ Ω, Summable fun β => ‖planeWaveMonomial p β • b β‖)
    {K : Set (ℝ × EuclideanPoint n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ B, ∀ p ∈ K, ∀ β, ‖planeWaveMonomial p β • b β‖ ≤ B := by
  have hbox : ∀ p ∈ Ω, ∃ δ > 0, ∃ B : ℝ, ∀ q : ℝ × EuclideanPoint n,
      (∀ i, |ckVec q i| < |ckVec p i| + δ) → ∀ β, ‖planeWaveMonomial q β • b β‖ ≤ B := by
    intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ p hp
    set δ := r / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    let sg : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
    have habs : ∀ x : ℝ, |x + δ * sg x| = |x| + δ := fun x => by
      by_cases hx : 0 ≤ x
      · simp only [sg, hx, ↓reduceIte, mul_one]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg hx]
      · simp only [sg, hx, ↓reduceIte, mul_neg, mul_one]
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring
    have hsg : ∀ x : ℝ, |δ * sg x| = δ := fun x => by
      by_cases hx : 0 ≤ x <;> simp [sg, hx, abs_of_pos hδ0]
    set p' : ℝ × EuclideanPoint n := (p.1 + δ * sg p.1, fun j => p.2 j + δ * sg (p.2 j))
    have hp' : p' ∈ Ω := hball (by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ (lt_of_le_of_lt ((dist_pi_le_iff hδ0.le).2 fun j => ?_) (by linarith))
      · rw [Real.dist_eq]; simp only [p', add_sub_cancel_left, hsg]; linarith
      · rw [Real.dist_eq]; simp only [p', add_sub_cancel_left, hsg]; exact le_rfl)
    have hcv : ∀ i, |ckVec p' i| = |ckVec p i| + δ := fun i => by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp only [ckVec_zero, p']; exact habs _
      · simp only [ckVec_succ, p']; exact habs _
    refine ⟨δ, hδ0, ∑' β, ‖planeWaveMonomial p' β • b β‖, fun q hq β => ?_⟩
    refine le_trans ?_ ((hb p' hp').le_tsum β fun _ _ => norm_nonneg _)
    rw [norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [planeWaveMonomial_eq_prod, planeWaveMonomial_eq_prod, Real.norm_eq_abs, Real.norm_eq_abs,
      Finset.abs_prod, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
      rw [abs_pow, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hq i).le.trans (hcv i).ge) _
  choose! δ hδ B hB using hbox
  have hopen : ∀ p : K, IsOpen {q : ℝ × EuclideanPoint n | ∀ i, |ckVec q i| < |ckVec p i| + δ p} :=
    fun p => by
      have : {q : ℝ × EuclideanPoint n | ∀ i, |ckVec q i| < |ckVec p i| + δ p} =
          ⋂ i, {q | |ckVec q i| < |ckVec p i| + δ p} := by ext q; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((contDiff_ckVec_apply i).continuous.abs) continuous_const
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ hopen fun q hq =>
    mem_iUnion.2 ⟨⟨q, hq⟩, fun i => by have := hδ q (hKΩ hq); simp only; linarith⟩
  refine ⟨∑ p ∈ t, |B p|, fun q hq β => ?_⟩
  obtain ⟨p, hpt, hqp⟩ := mem_iUnion₂.1 (ht hq)
  exact (hB p (hKΩ p.2) q hqp β).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun p : K => |B p|) (fun p _ => abs_nonneg _) hpt))

/-! ### The converse from the moments -/

/-- **The converse of [BDS84, Theorem 5]**, given the functional: a left monogenic `f` on `Ω` with
`f = ∑_β u^β b_β` there is `𝒫(T)` for the functional `T` with the moments
`T(ζ^α) = (α!/|α|!) b_{(0, α)}`, when that is an analytic functional on `S`. -/
theorem fantappieRadon_eq_of_moments (hn : n ≠ 0) {S : Set (Fin n → ℂ)} (hSne : S.Nonempty)
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hΩs : StarConvex ℝ 0 Ω)
    (h0 : (0 : ℝ × EuclideanPoint n) ∈ Ω) (hkb : ∀ p ∈ Ω, KernelBoundsAt S (ckVec p))
    {f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n} (hf : ComplexCKMonogenicOn f Ω)
    {b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n}
    (hb : ∀ p ∈ Ω, HasSum (fun β => planeWaveMonomial p β • b β) (f p))
    (hT : IsAnalyticFunctional S (analyticFunctionalOfMoments
      fun α => multiFactorialRatio α • b (Fin.cons 0 ⇑α))) :
    ∀ p ∈ Ω, fantappieRadon (analyticFunctionalOfMoments
      fun α => multiFactorialRatio α • b (Fin.cons 0 ⇑α)) p = f p := by
  set c : (Fin n →₀ ℕ) → ComplexCliffordCoordinates n :=
    fun α => multiFactorialRatio α • b (Fin.cons 0 ⇑α)
  refine fun p hp => eqOn_of_complexCKMonogenicOn hn hΩ hΩs h0
    (complexCKMonogenicOn_fantappieRadon hn hT hSne hΩ hkb) hf (fun x hx => ?_) hp
  have hmom : ∀ α : Fin n →₀ ℕ, (Nat.multinomial univ (⇑α) : ℝ) •
      analyticFunctionalOfMoments c (cMonomial α) = b (Fin.cons 0 ⇑α) := fun α => by
    rw [analyticFunctionalOfMoments_cMonomial, smul_smul, multinomial_mul_multiFactorialRatio,
      one_smul]
  have h1 := hasSum_fantappieRadon_zero_fst hT hmom (hkb _ hx)
  -- the trace of `f`
  have hinj : Function.Injective fun κ : Fin n → ℕ => (Fin.cons 0 κ : Fin (n + 1) → ℕ) :=
    fun a a' h => by simpa using congrArg (fun β : Fin (n + 1) → ℕ => Fin.tail β) h
  have hzero : ∀ β ∉ Set.range fun κ : Fin n → ℕ => (Fin.cons 0 κ : Fin (n + 1) → ℕ),
      planeWaveMonomial ((0 : ℝ), x) β • b β = 0 := fun β hβ => by
    have hβ0 : β 0 ≠ 0 := fun h => hβ ⟨Fin.tail β, by
      rw [← h]; exact Fin.cons_self_tail β⟩
    simp [planeWaveMonomial, zero_pow hβ0]
  have h2 := (hinj.hasSum_iff hzero).2 (hb _ hx)
  have h3 : HasSum (fun κ : Fin n → ℕ => (∏ j, x j ^ κ j) • b (Fin.cons 0 κ)) (f (0, x)) :=
    h2.congr_fun fun κ => by simp [planeWaveMonomial]
  have h4 := hasSum_sum_piAntidiag h3
  refine h1.unique (h4.congr_fun fun k => Finset.sum_congr rfl fun κ _ => ?_)
  simp

/-- **[BDS84, Theorem 6] on `x₀ = 0`**: for the functional with moments `(α!/|α|!) c_α(g)`, the
transform restricts to `g` where `g = ∑_α ζ^α c_α(g)` at the real points. -/
theorem fantappieRadon_zero_fst_eq_of_germ {S : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → ComplexCliffordCoordinates n}
    (hT : IsAnalyticFunctional S (analyticFunctionalOfMoments
      fun α => multiFactorialRatio α • germCoeff g α)) {x : EuclideanPoint n}
    (hkb : KernelBoundsAt S (ckVec ((0 : ℝ), x)))
    (hg : HasSum (fun α => cMonomial α (fun j => (x j : ℂ)) • germCoeff g α)
      (g fun j => (x j : ℂ))) :
    fantappieRadon (analyticFunctionalOfMoments
      fun α => multiFactorialRatio α • germCoeff g α) ((0 : ℝ), x) = g fun j => (x j : ℂ) := by
  have hmom : ∀ α : Fin n →₀ ℕ, (Nat.multinomial univ (⇑α) : ℝ) •
      analyticFunctionalOfMoments (fun α => multiFactorialRatio α • germCoeff g α)
        (cMonomial α) = germCoeff g α := fun α => by
    rw [analyticFunctionalOfMoments_cMonomial, smul_smul, multinomial_mul_multiFactorialRatio,
      one_smul]
  have h1 := hasSum_fantappieRadon_zero_fst hT hmom hkb
  have h2 : HasSum (fun κ : Fin n → ℕ => (∏ j, x j ^ κ j) •
      germCoeff g (Finsupp.equivFunOnFinite.symm κ)) (g fun j => (x j : ℂ)) := by
    have := (Finsupp.equivFunOnFinite.symm.hasSum_iff).2 hg
    refine this.congr_fun fun κ => ?_
    simp only [Function.comp_apply, cMonomial, Finsupp.coe_equivFunOnFinite_symm]
    rw [← complex_ofReal_smul_cc]
    push_cast
    rfl
  exact h1.unique (hasSum_sum_piAntidiag h2)

/-! ### The three regions -/

theorem norm_eq_rNormTwo (R : 𝔼) : ‖R‖ = rNormTwo (euclideanSpaceEquiv n R) := by
  rw [rNormTwo, sum_sq_euclideanSpaceEquiv_eq_norm_sq, Real.sqrt_sq (norm_nonneg R)]

theorem starConvex_radonDomain {R : 𝔼} (hR : ∀ j, 0 ≤ euclideanSpaceEquiv n R j) :
    StarConvex ℝ 0 (radonDomain R) := by
  intro y hy a b ha hb hab
  have hy' : |y.1| * ‖R‖ + ∑ j, |y.2 j| * euclideanSpaceEquiv n R j < 1 := hy
  have hv : 0 ≤ |y.1| * ‖R‖ + ∑ j, |y.2 j| * euclideanSpaceEquiv n R j :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hR j))
  have hb1 : b ≤ 1 := by linarith
  show |(a • (0 : ℝ × EuclideanPoint n) + b • y).1| * ‖R‖ +
    ∑ j, |(a • (0 : ℝ × EuclideanPoint n) + b • y).2 j| * euclideanSpaceEquiv n R j < 1
  simp only [smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    abs_mul, abs_of_nonneg hb]
  have he : b * |y.1| * ‖R‖ + ∑ j, b * |y.2 j| * euclideanSpaceEquiv n R j =
      b * (|y.1| * ‖R‖ + ∑ j, |y.2 j| * euclideanSpaceEquiv n R j) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  nlinarith

theorem starConvex_radonDomainStar (R : ℝ) : StarConvex ℝ 0 (radonDomainStar (n := n) R) := by
  intro y hy a b ha hb hab
  have hy' : |y.1| + √(∑ j, y.2 j ^ 2) < R⁻¹ := hy
  have hb1 : b ≤ 1 := by linarith
  show |(a • (0 : ℝ × EuclideanPoint n) + b • y).1| +
    √(∑ j, (a • (0 : ℝ × EuclideanPoint n) + b • y).2 j ^ 2) < R⁻¹
  simp only [smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    abs_mul, abs_of_nonneg hb, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb, ← mul_add]
  have hv : 0 ≤ |y.1| + √(∑ j, y.2 j ^ 2) := by positivity
  nlinarith

theorem kernelBoundsAt_radonDomain {R : 𝔼} (hR : ∀ j, 0 ≤ euclideanSpaceEquiv n R j)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ radonDomain R) :
    KernelBoundsAt (closure (openPolydisc 0 (euclideanSpaceEquiv n R))) (ckVec p) := by
  refine kernelBoundsAt_polydisc hR ?_
  have hp' : |p.1| * ‖R‖ + ∑ j, |p.2 j| * euclideanSpaceEquiv n R j < 1 := hp
  simpa [ckVec_zero, ckVec_succ, ← norm_eq_rNormTwo, mul_comm] using hp'

theorem kernelBoundsAt_radonDomainTilde {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ radonDomainTilde R) :
    KernelBoundsAt (closure (reinhardtSimplex R)) (ckVec p) :=
  kernelBoundsAt_simplex hR fun j => by simpa using hp j

theorem kernelBoundsAt_radonDomainStar {R : ℝ} (hR : 0 < R) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ radonDomainStar R) :
    KernelBoundsAt (closure (hermitianBall (n := n) R)) (ckVec p) := by
  refine kernelBoundsAt_hermitian hR.le ?_
  have hp' : |p.1| + √(∑ j, p.2 j ^ 2) < R⁻¹ := hp
  have h := mul_lt_mul_of_pos_left hp' hR
  rw [mul_inv_cancel₀ hR.ne'] at h
  simpa [rNormTwo] using h

theorem closure_openPolydisc_nonempty {R : Fin n → ℝ} (hR : ∀ j, 0 < R j) :
    (closure (openPolydisc (0 : Fin n → ℂ) R)).Nonempty :=
  ⟨0, subset_closure fun j _ => mem_ball_self (hR j)⟩

theorem closure_reinhardtSimplex_nonempty (R : Fin n → ℝ) :
    (closure (reinhardtSimplex R)).Nonempty :=
  ⟨0, subset_closure (show ∑ j, R j * ‖(0 : Fin n → ℂ) j‖ < 1 by simp)⟩

theorem closure_hermitianBall_nonempty {R : ℝ} (hR : 0 < R) :
    (closure (hermitianBall (n := n) R)).Nonempty :=
  ⟨0, subset_closure (show ∑ j, ‖(0 : Fin n → ℂ) j‖ ^ 2 < R ^ 2 by simp; positivity)⟩

/-! ### Theorem 5 -/

/-- **[BDS84, Theorem 5], `Ω* = Λ(R)`**: for an analytic functional `T` on the closed polydisc
`Λ̄(R)`, `𝒫(T)` is left monogenic in `Π(R) = {|x₀| |R| + ∑ⱼ Rⱼ |xⱼ| < 1}` and its multiple Taylor
series about the origin converges absolutely there. -/
theorem fantappieRadon_polydisc (hn : n ≠ 0) {R : 𝔼} (hR : ∀ j, 0 < euclideanSpaceEquiv n R j)
    {T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n}
    (hT : IsAnalyticFunctional (closure (openPolydisc 0 (euclideanSpaceEquiv n R))) T) :
    ComplexCKMonogenicOn (fantappieRadon T) (radonDomain R) ∧
      ∀ p ∈ radonDomain R,
        Summable (fun β => ‖planeWaveMonomial p β • fantappieTaylorCoeff T β‖) ∧
        HasSum (fun β => planeWaveMonomial p β • fantappieTaylorCoeff T β) (fantappieRadon T p) :=
  ⟨complexCKMonogenicOn_fantappieRadon hn hT (closure_openPolydisc_nonempty hR)
      (isOpen_radonDomain R) fun _ hp => kernelBoundsAt_radonDomain (fun j => (hR j).le) hp,
    fun _ hp => hasSum_fantappieTaylorCoeff hT (closure_openPolydisc_nonempty hR)
      (kernelBoundsAt_radonDomain (fun j => (hR j).le) hp)⟩

/-- **[BDS84, Theorem 5], `Ω* = Λ̃(R)`**: for an analytic functional `T` on the closure of
`Λ̃(R) = {∑ⱼ Rⱼ |ζⱼ| < 1}`, `𝒫(T)` is left monogenic in `Π̃(R) = ⋂ⱼ {|x₀| + |xⱼ| < Rⱼ}` and its
multiple Taylor series about the origin converges absolutely there. -/
theorem fantappieRadon_simplex (hn : n ≠ 0) {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    {T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n}
    (hT : IsAnalyticFunctional (closure (reinhardtSimplex R)) T) :
    ComplexCKMonogenicOn (fantappieRadon T) (radonDomainTilde R) ∧
      ∀ p ∈ radonDomainTilde R,
        Summable (fun β => ‖planeWaveMonomial p β • fantappieTaylorCoeff T β‖) ∧
        HasSum (fun β => planeWaveMonomial p β • fantappieTaylorCoeff T β) (fantappieRadon T p) :=
  ⟨complexCKMonogenicOn_fantappieRadon hn hT (closure_reinhardtSimplex_nonempty R)
      (isOpen_radonDomainTilde R) fun _ hp => kernelBoundsAt_radonDomainTilde hR hp,
    fun _ hp => hasSum_fantappieTaylorCoeff hT (closure_reinhardtSimplex_nonempty R)
      (kernelBoundsAt_radonDomainTilde hR hp)⟩

/-- **[BDS84, Theorem 5], `Ω* = B*(0, R)`**, with the region `Π*(R) = {|x₀| + |x| < 1/R}` of
[BDS82, 33.12]: for an analytic functional `T` on the closed ball `B̄*(0, R)`, `𝒫(T)` is left
monogenic in `Π*(R)` and its multiple Taylor series about the origin converges absolutely there. -/
theorem fantappieRadon_hermitian (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n}
    (hT : IsAnalyticFunctional (closure (hermitianBall R)) T) :
    ComplexCKMonogenicOn (fantappieRadon T) (radonDomainStar R) ∧
      ∀ p ∈ radonDomainStar R,
        Summable (fun β => ‖planeWaveMonomial p β • fantappieTaylorCoeff T β‖) ∧
        HasSum (fun β => planeWaveMonomial p β • fantappieTaylorCoeff T β) (fantappieRadon T p) :=
  ⟨complexCKMonogenicOn_fantappieRadon hn hT (closure_hermitianBall_nonempty hR)
      (isOpen_radonDomainStar R) fun _ hp => kernelBoundsAt_radonDomainStar hR hp,
    fun _ hp => hasSum_fantappieTaylorCoeff hT (closure_hermitianBall_nonempty hR)
      (kernelBoundsAt_radonDomainStar hR hp)⟩

/-- The trace bound of the converse: a uniform bound of the terms on a compact subset of the trace
bounds the moments `(α!/|α|!) b_{(0, α)}` against `y(α)^α`. -/
theorem moments_bound_of_trace {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    {b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n}
    (hb : ∀ p ∈ Ω, Summable fun β => ‖planeWaveMonomial p β • b β‖)
    {Y : Set (EuclideanPoint n)} (hY : IsCompact Y) (hYΩ : ∀ y ∈ Y, ((0 : ℝ), y) ∈ Ω)
    {y : (Fin n →₀ ℕ) → EuclideanPoint n} (hy : ∀ α, y α ∈ Y) (hy0 : ∀ α j, 0 ≤ y α j) :
    ∃ B, ∀ α, ‖multiFactorialRatio α • b (Fin.cons 0 ⇑α)‖ * ∏ j, y α j ^ α j ≤
      B * multiFactorialRatio α := by
  obtain ⟨B, hB⟩ := exists_bound_planeWaveMonomial_smul hΩ hb
    (hY.image (continuous_const.prodMk continuous_id)) (by
      rintro _ ⟨z, hz, rfl⟩; exact hYΩ z hz)
  refine ⟨B, fun α => ?_⟩
  have h := hB _ ⟨y α, hy α, rfl⟩ (Fin.cons 0 ⇑α)
  change ‖planeWaveMonomial ((0 : ℝ), y α) (Fin.cons 0 ⇑α) • b (Fin.cons 0 ⇑α)‖ ≤ B at h
  have hpw : planeWaveMonomial ((0 : ℝ), y α) (Fin.cons 0 ⇑α) = ∏ j, y α j ^ α j := by
    simp [planeWaveMonomial]
  rw [hpw, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg fun j _ => pow_nonneg (hy0 α j) _)] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (multiFactorialRatio_nonneg α), mul_assoc,
    mul_comm B, mul_comm ‖_‖]
  exact mul_le_mul_of_nonneg_left h (multiFactorialRatio_nonneg α)

/-- **[BDS84, Theorem 5], the converse, `Ω* = Λ(R)`**: a left monogenic `f` in `Π(R)` whose
multiple Taylor series converges absolutely there is `𝒫(T)` for an analytic functional `T` on
`Λ̄(R)`. -/
theorem exists_fantappieRadon_eq_polydisc (hn : n ≠ 0) {R : 𝔼}
    (hR : ∀ j, 0 < euclideanSpaceEquiv n R j)
    {f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n}
    (hf : ComplexCKMonogenicOn f (radonDomain R))
    {b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n}
    (hb : ∀ p ∈ radonDomain R, Summable (fun β => ‖planeWaveMonomial p β • b β‖) ∧
      HasSum (fun β => planeWaveMonomial p β • b β) (f p)) :
    ∃ T, IsAnalyticFunctional (closure (openPolydisc 0 (euclideanSpaceEquiv n R))) T ∧
      ∀ p ∈ radonDomain R, fantappieRadon T p = f p := by
  set R' := euclideanSpaceEquiv n R
  have hT : IsAnalyticFunctional (closure (openPolydisc 0 R')) (analyticFunctionalOfMoments
      fun α => multiFactorialRatio α • b (Fin.cons 0 ⇑α)) := by
    refine isAnalyticFunctional_polydisc_ofMoments hR fun s hs0 hs1 => ?_
    set Y : Set (EuclideanPoint n) := {y | (∀ j, 0 ≤ y j) ∧ ∑ j, R' j * y j ≤ s}
    have hYc : IsClosed Y := by
      have : Y = (⋂ j, {y : EuclideanPoint n | 0 ≤ y j}) ∩ {y | ∑ j, R' j * y j ≤ s} := by
        ext y; simp [Y]
      rw [this]
      exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_finsetSum _ fun j _ => continuous_const.mul
          (continuous_apply j)) continuous_const)
    have hY : IsCompact Y := by
      refine (isCompact_univ_pi fun j => isCompact_Icc (a := (0 : ℝ)) (b := s / R' j)).of_isClosed_subset
        hYc fun y hy j _ => ⟨hy.1 j, ?_⟩
      rw [le_div_iff₀ (hR j), mul_comm]
      exact (Finset.single_le_sum (f := fun i => R' i * y i)
        (fun i _ => mul_nonneg (hR i).le (hy.1 i)) (mem_univ j)).trans hy.2
    refine moments_bound_of_trace (isOpen_radonDomain R) (fun p hp => (hb p hp).1) hY
      (fun y hy => ?_) (y := fun α j => s * multiWeight α j / R' j) (fun α => ⟨fun j => ?_, ?_⟩)
      (fun α j => ?_)
    · show |(0 : ℝ)| * ‖R‖ + ∑ j, |y j| * R' j < 1
      simp only [abs_zero, zero_mul, zero_add]
      calc ∑ j, |y j| * R' j = ∑ j, R' j * y j :=
            Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (hy.1 j), mul_comm]
        _ ≤ s := hy.2
        _ < 1 := hs1
    · have := multiWeight_pos α j; have := hR j; positivity
    · calc ∑ j, R' j * (s * multiWeight α j / R' j) = s * ∑ j, multiWeight α j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
              field_simp [(hR j).ne']
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left (sum_multiWeight_le α) hs0.le
        _ = s := mul_one s
    · have := multiWeight_pos α j; have := hR j; positivity
  exact ⟨_, hT, fantappieRadon_eq_of_moments hn (closure_openPolydisc_nonempty hR)
    (isOpen_radonDomain R) (starConvex_radonDomain fun j => (hR j).le) (zero_mem_radonDomain R)
    (fun p hp => kernelBoundsAt_radonDomain (fun j => (hR j).le) hp) hf (fun p hp => (hb p hp).2)
    hT⟩

/-- **[BDS84, Theorem 5], the converse, `Ω* = Λ̃(R)`**: a left monogenic `f` in `Π̃(R)` whose
multiple Taylor series converges absolutely there is `𝒫(T)` for an analytic functional `T` on the
closure of `Λ̃(R)`. -/
theorem exists_fantappieRadon_eq_simplex (hn : n ≠ 0) {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    {f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n}
    (hf : ComplexCKMonogenicOn f (radonDomainTilde R))
    {b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n}
    (hb : ∀ p ∈ radonDomainTilde R, Summable (fun β => ‖planeWaveMonomial p β • b β‖) ∧
      HasSum (fun β => planeWaveMonomial p β • b β) (f p)) :
    ∃ T, IsAnalyticFunctional (closure (reinhardtSimplex R)) T ∧
      ∀ p ∈ radonDomainTilde R, fantappieRadon T p = f p := by
  have hT : IsAnalyticFunctional (closure (reinhardtSimplex R)) (analyticFunctionalOfMoments
      fun α => multiFactorialRatio α • b (Fin.cons 0 ⇑α)) := by
    refine isAnalyticFunctional_simplex_ofMoments hR fun s hs0 hs1 => ?_
    refine moments_bound_of_trace (isOpen_radonDomainTilde R) (fun p hp => (hb p hp).1)
      (isCompact_singleton (x := fun j => s * R j)) (fun y hy => ?_)
      (y := fun _ j => s * R j) (fun _ => rfl) (fun _ j => by have := hR j; positivity)
    rw [Set.mem_singleton_iff] at hy
    subst hy
    intro j
    simp only [abs_zero, zero_add, abs_of_pos (mul_pos hs0 (hR j))]
    nlinarith [hR j]
  exact ⟨_, hT, fantappieRadon_eq_of_moments hn (closure_reinhardtSimplex_nonempty R)
    (isOpen_radonDomainTilde R) ((convex_radonDomainTilde R).starConvex
      (zero_mem_radonDomainTilde hR)) (zero_mem_radonDomainTilde hR)
    (fun p hp => kernelBoundsAt_radonDomainTilde hR hp) hf (fun p hp => (hb p hp).2) hT⟩

/-- **[BDS84, Theorem 5], the converse, `Ω* = B*(0, R)`**: a left monogenic `f` in
`Π*(R) = {|x₀| + |x| < 1/R}` whose multiple Taylor series converges absolutely there is `𝒫(T)` for
an analytic functional `T` on `B̄*(0, R)`. -/
theorem exists_fantappieRadon_eq_hermitian (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n}
    (hf : ComplexCKMonogenicOn f (radonDomainStar R))
    {b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n}
    (hb : ∀ p ∈ radonDomainStar R, Summable (fun β => ‖planeWaveMonomial p β • b β‖) ∧
      HasSum (fun β => planeWaveMonomial p β • b β) (f p)) :
    ∃ T, IsAnalyticFunctional (closure (hermitianBall R)) T ∧
      ∀ p ∈ radonDomainStar R, fantappieRadon T p = f p := by
  have hT : IsAnalyticFunctional (closure (hermitianBall R)) (analyticFunctionalOfMoments
      fun α => multiFactorialRatio α • b (Fin.cons 0 ⇑α)) := by
    refine isAnalyticFunctional_hermitian_ofMoments hR fun s hs0 hs1 => ?_
    set Y : Set (EuclideanPoint n) := {y | (∀ j, 0 ≤ y j) ∧ ∑ j, y j ^ 2 ≤ (s / R) ^ 2}
    have hYc : IsClosed Y := by
      have : Y = (⋂ j, {y : EuclideanPoint n | 0 ≤ y j}) ∩ {y | ∑ j, y j ^ 2 ≤ (s / R) ^ 2} := by
        ext y; simp [Y]
      rw [this]
      exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2)
          continuous_const)
    have hY : IsCompact Y := by
      refine (isCompact_univ_pi fun j => isCompact_Icc (a := (0 : ℝ)) (b := s / R)).of_isClosed_subset
        hYc fun y hy j _ => ⟨hy.1 j, ?_⟩
      have h := (Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _)
        (mem_univ j)).trans hy.2
      exact (pow_le_pow_iff_left₀ (hy.1 j) (by positivity) two_ne_zero).1 h
    refine moments_bound_of_trace (isOpen_radonDomainStar R) (fun p hp => (hb p hp).1) hY
      (fun y hy => ?_) (y := fun α j => s / R * √(multiWeight α j)) (fun α => ⟨fun j => ?_, ?_⟩)
      (fun α j => ?_)
    · show |(0 : ℝ)| + √(∑ j, y j ^ 2) < R⁻¹
      rw [abs_zero, zero_add]
      calc √(∑ j, y j ^ 2) ≤ √((s / R) ^ 2) := Real.sqrt_le_sqrt hy.2
        _ = s / R := Real.sqrt_sq (by positivity)
        _ < R⁻¹ := by rw [div_lt_iff₀ hR, inv_mul_cancel₀ hR.ne']; exact hs1
    · positivity
    · calc ∑ j, (s / R * √(multiWeight α j)) ^ 2 = (s / R) ^ 2 * ∑ j, multiWeight α j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
              rw [mul_pow, Real.sq_sqrt (multiWeight_pos α j).le]
        _ ≤ (s / R) ^ 2 * 1 := mul_le_mul_of_nonneg_left (sum_multiWeight_le α) (sq_nonneg _)
        _ = (s / R) ^ 2 := mul_one _
    · positivity
  exact ⟨_, hT, fantappieRadon_eq_of_moments hn (closure_hermitianBall_nonempty hR)
    (isOpen_radonDomainStar R) (starConvex_radonDomainStar R) (by
      show |(0 : ℝ)| + √(∑ j, (0 : EuclideanPoint n) j ^ 2) < R⁻¹
      simp [hR])
    (fun p hp => kernelBoundsAt_radonDomainStar hR hp) hf (fun p hp => (hb p hp).2) hT⟩

/-! ### Theorem 6 -/

/-- **[BDS84, Theorem 6], `Ω* = Λ̃(R)`**: let `f` be holomorphic in `Λ̃(R) = {∑ⱼ Rⱼ |ζⱼ| < 1}`;
its restriction to `Λ̃(R)_rest = {∑ⱼ Rⱼ |xⱼ| < 1}` has a unique left monogenic extension to
`Π(R) = {|x₀| |R| + ∑ⱼ Rⱼ |xⱼ| < 1}`, whose multiple Taylor series about the origin converges
absolutely there, a region optimal with respect to absolute convergence. -/
theorem fantappie_theorem_6_simplex (hn : n ≠ 0) {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    {g : (Fin n → ℂ) → ComplexCliffordCoordinates n}
    (hg : DifferentiableOn ℂ g (reinhardtSimplex R)) :
    ∃ f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n,
      ComplexCKMonogenicOn f (radonDomain ((euclideanSpaceEquiv n).symm R)) ∧
      (∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ radonDomain ((euclideanSpaceEquiv n).symm R) →
        f (0, x) = g fun j => (x j : ℂ)) ∧
      (∀ f' : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n,
        ComplexCKMonogenicOn f' (radonDomain ((euclideanSpaceEquiv n).symm R)) →
        (∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ radonDomain ((euclideanSpaceEquiv n).symm R) →
          f' (0, x) = g fun j => (x j : ℂ)) →
        EqOn f' f (radonDomain ((euclideanSpaceEquiv n).symm R))) ∧
      (∃ b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n,
        ∀ p ∈ radonDomain ((euclideanSpaceEquiv n).symm R),
          Summable (fun β => ‖planeWaveMonomial p β • b β‖) ∧
          HasSum (fun β => planeWaveMonomial p β • b β) (f p)) ∧
      IsAbsConvOptimal (radonDomain ((euclideanSpaceEquiv n).symm R)) := by
  set R𝔼 : 𝔼 := (euclideanSpaceEquiv n).symm R
  have hRR : euclideanSpaceEquiv n R𝔼 = R := ContinuousLinearEquiv.apply_symm_apply _ _
  have hR' : ∀ j, 0 < euclideanSpaceEquiv n R𝔼 j := fun j => by rw [hRR]; exact hR j
  set c : (Fin n →₀ ℕ) → ComplexCliffordCoordinates n :=
    fun α => multiFactorialRatio α • germCoeff g α
  have hT : IsAnalyticFunctional (closure (openPolydisc 0 (euclideanSpaceEquiv n R𝔼)))
      (analyticFunctionalOfMoments c) := by
    rw [hRR]
    refine isAnalyticFunctional_polydisc_ofMoments hR fun s hs0 hs1 => ?_
    obtain ⟨B, hB⟩ := exists_bound_germCoeff_simplex hR hg hs0 hs1
    refine ⟨B, fun α => ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (multiFactorialRatio_nonneg α), mul_assoc,
      mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB α) (multiFactorialRatio_nonneg α)
  obtain ⟨hmon, hser⟩ := fantappieRadon_polydisc hn hR' hT
  have htr : ∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ radonDomain R𝔼 →
      fantappieRadon (analyticFunctionalOfMoments c) (0, x) = g fun j => (x j : ℂ) := by
    intro x hx
    refine fantappieRadon_zero_fst_eq_of_germ hT
      (kernelBoundsAt_radonDomain (fun j => (hR' j).le) hx)
      (hasSum_germCoeff_simplex (fun j => (hR j).le) hg ?_)
    have hx' : |(0 : ℝ)| * ‖R𝔼‖ + ∑ j, |x j| * euclideanSpaceEquiv n R𝔼 j < 1 := hx
    rw [hRR] at hx'
    show ∑ j, R j * ‖(x j : ℂ)‖ < 1
    simpa [Complex.norm_real, mul_comm] using hx'
  refine ⟨_, hmon, htr, fun f' hf' htr' => ?_, ⟨_, hser⟩,
    isAbsConvOptimal_radonDomain fun j => (hR' j).le⟩
  exact eqOn_of_complexCKMonogenicOn hn (isOpen_radonDomain R𝔼)
    (starConvex_radonDomain fun j => (hR' j).le) (zero_mem_radonDomain R𝔼) hf' hmon
    fun x hx => (htr' x hx).trans (htr x hx).symm

/-- **[BDS84, Theorem 6], `Ω* = B*(0, R)`**: let `f` be holomorphic in
`B*(0, R) = {∑ⱼ |ζⱼ|² < R²}`; its restriction to `B*(0, R)_rest = {|x| < R}` has a unique left
monogenic extension to `Π*(R⁻¹) = {|x₀| + |x| < R}`, whose multiple Taylor series about the origin
converges absolutely there, a region optimal with respect to absolute convergence. -/
theorem fantappie_theorem_6_hermitian (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {g : (Fin n → ℂ) → ComplexCliffordCoordinates n}
    (hg : DifferentiableOn ℂ g (hermitianBall R)) :
    ∃ f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n,
      ComplexCKMonogenicOn f (radonDomainStar R⁻¹) ∧
      (∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ radonDomainStar (n := n) R⁻¹ →
        f (0, x) = g fun j => (x j : ℂ)) ∧
      (∀ f' : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n,
        ComplexCKMonogenicOn f' (radonDomainStar R⁻¹) →
        (∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ radonDomainStar (n := n) R⁻¹ →
          f' (0, x) = g fun j => (x j : ℂ)) → EqOn f' f (radonDomainStar R⁻¹)) ∧
      (∃ b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n,
        ∀ p ∈ radonDomainStar R⁻¹, Summable (fun β => ‖planeWaveMonomial p β • b β‖) ∧
          HasSum (fun β => planeWaveMonomial p β • b β) (f p)) ∧
      IsAbsConvOptimal (radonDomainStar (n := n) R⁻¹) := by
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  set c : (Fin n →₀ ℕ) → ComplexCliffordCoordinates n :=
    fun α => multiFactorialRatio α • germCoeff g α
  have hT : IsAnalyticFunctional (closure (hermitianBall R⁻¹)) (analyticFunctionalOfMoments c) := by
    refine isAnalyticFunctional_hermitian_ofMoments hRi fun s hs0 hs1 => ?_
    obtain ⟨B, hB⟩ := exists_bound_germCoeff_hermitian hR hg hs0 hs1
    refine ⟨B, fun α => ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (multiFactorialRatio_nonneg α), mul_assoc,
      mul_comm B, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB α) (multiFactorialRatio_nonneg α)
  obtain ⟨hmon, hser⟩ := fantappieRadon_hermitian hn hRi hT
  have htr : ∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ radonDomainStar (n := n) R⁻¹ →
      fantappieRadon (analyticFunctionalOfMoments c) (0, x) = g fun j => (x j : ℂ) := by
    intro x hx
    refine fantappieRadon_zero_fst_eq_of_germ hT (kernelBoundsAt_radonDomainStar hRi hx)
      (hasSum_germCoeff_hermitian hg ?_)
    have hx' : |(0 : ℝ)| + √(∑ j, x j ^ 2) < R⁻¹⁻¹ := hx
    rw [abs_zero, zero_add, inv_inv] at hx'
    show ∑ j, ‖(x j : ℂ)‖ ^ 2 < R ^ 2
    have h0 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have := (Real.sqrt_lt' hR).1 hx'
    simpa [Complex.norm_real, sq_abs] using this
  refine ⟨_, hmon, htr, fun f' hf' htr' => ?_, ⟨_, hser⟩,
    isAbsConvOptimal_radonDomainStar (Nat.pos_of_ne_zero hn) hRi⟩
  exact eqOn_of_complexCKMonogenicOn hn (isOpen_radonDomainStar R⁻¹)
    (starConvex_radonDomainStar R⁻¹) (by
      show |(0 : ℝ)| + √(∑ j, (0 : EuclideanPoint n) j ^ 2) < R⁻¹⁻¹
      simp [hR]) hf' hmon
    fun x hx => (htr' x hx).trans (htr x hx).symm

/-! ### The printed region of Theorem 5 for `B*(0, R)` -/

/-- **Erratum to [BDS84, Theorem 5], p. 68**: as printed, `B*(0, R)` is paired with
`Π*(R⁻¹) = {|x₀| + |x| < R}`. For `R = 2` the evaluation at `ζ₀ = (2, 0, …, 0) ∈ B̄*(0, 2)` is an
analytic functional whose transform is not left monogenic in `Π*(2⁻¹) = {|x₀| + |x| < 2}`: on the
`x₁`-axis it is `P(x, ζ₀) = 1/(1 − 2x₁)`, unbounded near `x₁ = 1/2`. The region of [BDS82, 33.12]
is `Π*(R) = {|x₀| + |x| < 1/R}` (`fantappieRadon_hermitian`). -/
theorem not_complexCKMonogenicOn_fantappieRadon_hermitian (hn : n ≠ 0) :
    ∃ T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n,
      IsAnalyticFunctional (closure (hermitianBall (n := n) 2)) T ∧
        ¬ ComplexCKMonogenicOn (fantappieRadon T) (radonDomainStar (n := n) (2 : ℝ)⁻¹) := by
  classical
  set j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  set ζ₀ : Fin n → ℂ := Pi.single j₀ 2
  have hζ₀ : ζ₀ ∈ closure (hermitianBall (n := n) 2) := by
    refine mem_closure_of_forall_smul_mem fun s hs0 hs1 => ?_
    show ∑ j, ‖((s : ℂ) • ζ₀) j‖ ^ 2 < 2 ^ 2
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [ζ₀, hj]) (by simp)]
    simp only [ζ₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hs0, Complex.norm_ofNat]
    nlinarith
  set eS : ComplexCliffordCoordinates n := Pi.single ∅ 1
  refine ⟨fun w => w ζ₀ • eS, isAnalyticFunctional_eval hζ₀ eS, fun hmon => ?_⟩
  -- on the `x₁`-axis, the scalar coordinate of the real part is `1/(1 − 2t)`
  set xt : ℝ → EuclideanPoint n := fun t => Pi.single j₀ t
  have hval : ∀ t : ℝ, t ≠ 1 / 2 →
      ccRe (fantappieRadon (fun w => w ζ₀ • eS) ((0 : ℝ), xt t)) ∅ = (1 - 2 * t)⁻¹ := by
    intro t ht
    have hinner : kernelInnerVal (ckVec ((0 : ℝ), xt t)) ζ₀ = 2 * t := by
      simp only [kernelInnerVal, ckVec_succ, xt, ζ₀]
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp)]
      simp; ring
    have hsq : ∑ j, ζ₀ j ^ 2 = 4 := by
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [ζ₀, hj]) (by simp)]
      simp [ζ₀]; norm_num
    have h1 : (1 : ℂ) - 2 * t ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      exact ht (by linarith)
    have hscal : radonKernelScalarC ((0 : ℝ), xt t) ζ₀ = ((1 - 2 * t : ℝ) : ℂ)⁻¹ := by
      rw [radonKernelScalarC, kernelDen, hinner, ckVec_zero]
      push_cast
      field_simp
      ring
    have hvec : ∀ j, radonKernelVectorC ((0 : ℝ), xt t) j ζ₀ = 0 := fun j => by
      simp [radonKernelVectorC]
    simp only [fantappieRadon, hscal, hvec, zero_smul, map_zero, Finset.sum_const_zero,
      add_zero, ccRe, Pi.smul_apply, smul_eq_mul, eS, Pi.single_eq_same, mul_one]
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  -- continuity at `(0, (1/2) e₁)` contradicts the blow-up
  have hmem : ((0 : ℝ), xt (1 / 2)) ∈ radonDomainStar (n := n) (2 : ℝ)⁻¹ := by
    show |(0 : ℝ)| + √(∑ j, xt (1 / 2) j ^ 2) < (2 : ℝ)⁻¹⁻¹
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [xt, hj]) (by simp)]
    simp only [xt, Pi.single_eq_same, abs_zero, zero_add, inv_inv]
    rw [Real.sqrt_sq (by norm_num)]
    norm_num
  have hcont : ContinuousAt (fun p => ccRe (fantappieRadon (fun w => w ζ₀ • eS) p) ∅)
      ((0 : ℝ), xt (1 / 2)) := by
    have h := (hmon.1 _ hmem).1.continuousAt
    have hc : ckCoordinates (fun p => (𝔈).symm (ccRe (fantappieRadon (fun w => w ζ₀ • eS) p))) =
        fun p => ccRe (fantappieRadon (fun w => w ζ₀ • eS) p) := by
      funext p; simp [ckCoordinates]
    rw [hc] at h
    exact (continuous_apply ∅).continuousAt.comp h
  have hpath : Tendsto (fun t : ℝ => ((0 : ℝ), xt t)) (𝓝[<] (1 / 2)) (𝓝 ((0 : ℝ), xt (1 / 2))) :=
    ((continuous_const.prodMk (continuous_pi fun j => by
      by_cases hj : j = j₀
      · subst hj; simpa [xt] using continuous_id'
      · simpa [xt, hj] using continuous_const)).tendsto _).mono_left nhdsWithin_le_nhds
  have hlim := hcont.tendsto.comp hpath
  have hblow : Tendsto (fun t : ℝ => (1 - 2 * t)⁻¹) (𝓝[<] (1 / 2)) atTop := by
    have h1 : Tendsto (fun t : ℝ => 1 - 2 * t) (𝓝[<] (1 / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous fun t : ℝ => 1 - 2 * t := by fun_prop
        have := (hc.tendsto (1 / 2 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show 0 < 1 - 2 * t
        have : t < 1 / 2 := ht
        linarith
    exact tendsto_inv_nhdsGT_zero.comp h1
  have heq : (fun t => ccRe (fantappieRadon (fun w => w ζ₀ • eS) ((0 : ℝ), xt t)) ∅) =ᶠ[𝓝[<] (1 / 2)]
      fun t => (1 - 2 * t)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hval t (ne_of_lt ht)
  exact not_tendsto_nhds_of_tendsto_atTop (hblow.congr' heq.symm) _ hlim

end CliffordAnalysis
