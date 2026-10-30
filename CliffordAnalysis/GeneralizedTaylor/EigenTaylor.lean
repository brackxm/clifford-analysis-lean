/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.EigenExpansion
public import CliffordAnalysis.Harmonic.OuterExpansion
public import CliffordAnalysis.Harmonic.InteriorEstimates
public import CliffordAnalysis.CKSmooth.GeneralizedTaylorFunction

/-!
# Analytic eigenfunctions of `∂ₓ` as series `∑ₖ Eₖ(−λx) Pₖ(x)`

[DSS92, III.2.4, p. 327] claims that every real analytic eigenfunction `∂ₓ f = λ f` has the form
`f(x) = ∑ₖ Eₖ(−λx) Pₖ(x)`; `Axial/EigenExpansion.lean` proves it degree by degree for a sequence of
homogeneous components with `∂ₓ fⱼ₊₁ = λ fⱼ`. This file supplies the passage from `f` to its
homogeneous components:

* `exists_homogeneous_realize_eq_cliffordTaylorTerm` — the `k`-th Taylor term of any `f` is the
  realization of a homogeneous Clifford polynomial of degree `k`; `taylorPolynomial` the normalized
  `fⱼ = D^j f(y₀)(x, …, x)/j!`.
* `isDiracEigenSequence_taylorPolynomial` — **for `f` with analytic coordinates at `y₀` and
  `D f = λ f` near `y₀`, `∂ₓ fⱼ₊₁ = λ fⱼ`** (`smoothDirac_cliffordTaylorTerm_succ`), so
  `existsUnique_taylorPolynomial_eq_sum_eigenSeriesTerm` gives the unique spherical monogenics
  `Pₖ`.
* `eventually_hasSum_taylorPolynomial` — `f(y₀ + h) = ∑ⱼ fⱼ(h)` near `0`.
* `eventually_hasSum_axialEigenfunction` — near `0`, `f(h) = ∑ₖ Eₖ(−λh) Pₖ(h)` wherever the double
  series `∑ₖ,ₛ aₖ,ₛ λˢ hˢ Pₖ(h)` is summable, `λ ≠ 0`.
* `exists_norm_eigenMonogenicPart_le`, `eventually_summable_eigenSeriesTerm` — **the double series is
  summable near `0`**: `‖Pⱼ(x)‖ ≤ C (q|x|)ʲ` by strong induction on the recursion for `Pⱼ`, with the
  Cauchy estimates `‖fⱼ(x)‖ ≤ C₀ (|x|/r)ʲ` (`exists_norm_taylorPolynomial_le`) and `|aₖ,ₛ| ≤ 1/s!`
  (`abs_eigenCoeff_le`), so the terms are at most `K C (|λ||h|)ˢ/s! (q|h|)ᵏ`.
* `eventually_hasSum_axialEigenfunction_of_analytic`, `exists_eventually_hasSum_axialEigenfunction` —
  **every analytic eigenfunction of `∂ₓ` is `∑ₖ Eₖ(−λh) Pₖ(h)` near `0`**, `Pₖ ∈ M⁺(k)`, `λ ≠ 0`.

## Deviations from the source

Analyticity is that of the coordinates (`ContDiffAt ℝ ω`); the expansion is proved on some ball about
`0`, not on the source's maximal one. Real `λ` and `Cl_{0,n}`-valued `f`, as in `Axial/EigenExpansion.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Taylor terms are homogeneous polynomials**: the `k`-th Taylor term of any `f` at `y₀` is the
realization of a homogeneous Clifford polynomial of degree `k`, coordinatewise by
`exists_mvPolynomial_eq_diagonal` and the degree-`k` component (`cliffordTaylorTerm_smul`). -/
theorem exists_homogeneous_realize_eq_cliffordTaylorTerm
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (y₀ : 𝔼) (k : ℕ) :
    ∃ Q ∈ homogeneousCliffordSubmodule n k,
      cliffordPolynomialRealize n Q = cliffordTaylorTerm f y₀ k := by
  set A := iteratedFDeriv ℝ k (cliffordCoordinatesL2 f) y₀
  choose P _ hP using fun s : Finset (Fin n) => exists_mvPolynomial_eq_diagonal (n := n)
    ((ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ).compContinuousMultilinearMap A)
  set R := ∑ s, CliffordPolynomial.tmul (euclideanCliffordBasis n s) (P s)
  have hreal : cliffordPolynomialRealize n R = cliffordTaylorTerm f y₀ k := funext fun x => by
    rw [map_sum, Finset.sum_apply]
    simp only [cliffordPolynomialRealize_tmul]
    have hcoord : ∀ s, MvPolynomial.eval x (P s) =
        (euclideanCliffordBasis n).repr (cliffordTaylorTerm f y₀ k x) s := fun s => by
      have h := hP s ((euclideanSpaceEquiv n).symm x)
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.proj_apply] at h
      have hrepr : ∀ v : EuclideanCliffordCoordinates n,
          (euclideanCliffordBasis n).repr ((euclideanCliffordCoordinateEquiv n).symm v) s = v s :=
        fun v => by simp [euclideanCliffordCoordinateEquiv]
      simp only [cliffordTaylorTerm, hrepr]
      exact h.symm
    simp only [hcoord]
    exact (euclideanCliffordBasis n).sum_repr _
  refine ⟨cliffordHomogeneousComponent k R, cliffordHomogeneousComponent_mem k R, ?_⟩
  rw [cliffordPolynomialRealize_cliffordHomogeneousComponent_of_smul fun t x => by
    rw [hreal, cliffordTaylorTerm_smul], hreal]

/-- The normalized Taylor polynomial `fⱼ = D^j f(y₀)(x, …, x)/j!` as a homogeneous Clifford
polynomial. -/
def taylorPolynomial (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (y₀ : 𝔼) (k : ℕ) :
    CliffordPolynomial n :=
  ((k.factorial : ℝ)⁻¹ : ℝ) •
    ((exists_homogeneous_realize_eq_cliffordTaylorTerm f y₀ k).choose : CliffordPolynomial n)

theorem taylorPolynomial_mem (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (y₀ : 𝔼) (k : ℕ) :
    taylorPolynomial f y₀ k ∈ homogeneousCliffordSubmodule n k :=
  Submodule.smul_of_tower_mem _ _ (exists_homogeneous_realize_eq_cliffordTaylorTerm f y₀ k).choose_spec.1

theorem cliffordPolynomialRealize_taylorPolynomial (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (y₀ : 𝔼) (k : ℕ) :
    cliffordPolynomialRealize n (taylorPolynomial f y₀ k) =
      ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm f y₀ k := by
  rw [taylorPolynomial, map_smul, (exists_homogeneous_realize_eq_cliffordTaylorTerm f y₀ k).choose_spec.2]

/-- The Taylor terms of `λ f` and of a function equal to it near `y₀` agree with `λ` times those of `f`. -/
theorem cliffordTaylorTerm_eq_smul_of_eventuallyEq {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {y₀ : 𝔼} (hf : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) y₀) {lam : ℝ}
    (h : cliffordCoordinatesL2 g =ᶠ[𝓝 y₀] fun y => lam • cliffordCoordinatesL2 f y) (k : ℕ) :
    cliffordTaylorTerm g y₀ k = lam • cliffordTaylorTerm f y₀ k := funext fun x => by
  simp only [cliffordTaylorTerm, Pi.smul_apply]
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h k).eq_of_nhds,
    show (fun y => lam • cliffordCoordinatesL2 f y) = lam • cliffordCoordinatesL2 f from rfl,
    iteratedFDeriv_const_smul_apply (hf.of_le le_top), smul_apply, map_smul]

/-- **The Taylor polynomials of an eigenfunction form an eigen-sequence** [DSS92, III.2.4, p. 327]:
for `f` with analytic coordinates at `y₀` and `D f = λ f` near `y₀`, the normalized Taylor
polynomials satisfy `∂ₓ fⱼ₊₁ = λ fⱼ` (`smoothDirac_cliffordTaylorTerm_succ`). -/
theorem isDiracEigenSequence_taylorPolynomial {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {y₀ : 𝔼} (hf : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) y₀) {lam : ℝ}
    (hD : cliffordCoordinatesL2 (smoothDirac f) =ᶠ[𝓝 y₀]
      fun y => lam • cliffordCoordinatesL2 f y) :
    IsDiracEigenSequence lam (taylorPolynomial f y₀) := by
  refine ⟨taylorPolynomial_mem f y₀, fun j => ?_⟩
  set Q := fun k => (exists_homogeneous_realize_eq_cliffordTaylorTerm f y₀ k).choose with hQdef
  have hQ : ∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm f y₀ k := fun k =>
    (exists_homogeneous_realize_eq_cliffordTaylorTerm f y₀ k).choose_spec.2
  have hDQ : polynomialDirac (Q (j + 1)) = (((j + 1 : ℕ) : ℝ) * lam) • Q j := by
    apply cliffordPolynomialRealize_injective n
    rw [← smoothDirac_cliffordPolynomialRealize, hQ, smoothDirac_cliffordTaylorTerm_succ hf,
      cliffordTaylorTerm_eq_smul_of_eventuallyEq hf hD, map_smul, hQ, smul_smul]
  change polynomialDirac ((((j + 1).factorial : ℝ)⁻¹ : ℝ) • Q (j + 1)) =
    lam • ((((j.factorial : ℝ)⁻¹ : ℝ)) • Q j)
  rw [polynomialDirac_real_smul, hDQ, smul_smul, smul_smul]
  congr 1
  rw [Nat.factorial_succ]; push_cast; field_simp

/-- **The spherical monogenics of an analytic eigenfunction** [DSS92, III.2.4, p. 327]: for `f`
with analytic coordinates at `y₀` and `D f = λ f` near `y₀`, there are unique `Pₖ ∈ M⁺(k)` with
`fⱼ = ∑_{k≤j} aₖ,ⱼ₋ₖ λ^{j−k} x^{j−k} Pₖ` for the homogeneous components `fⱼ` of `f` at `y₀`. -/
theorem existsUnique_taylorPolynomial_eq_sum_eigenSeriesTerm (hn : 0 < n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {y₀ : 𝔼}
    (hf : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) y₀) {lam : ℝ}
    (hD : cliffordCoordinatesL2 (smoothDirac f) =ᶠ[𝓝 y₀]
      fun y => lam • cliffordCoordinatesL2 f y) :
    ∃! P : ℕ → CliffordPolynomial n, (∀ k, P k ∈ homogeneousMonogenicSubmodule n k) ∧
      ∀ j, taylorPolynomial f y₀ j =
        ∑ k ∈ Finset.range (j + 1), eigenSeriesTerm n k lam (P k) (j - k) :=
  existsUnique_eq_sum_eigenSeriesTerm hn (isDiracEigenSequence_taylorPolynomial hf hD)

/-- **`f` is the sum of its homogeneous components near `y₀`**: for analytic coordinates,
`f(y₀ + h) = ∑ⱼ fⱼ(h)` for `h` near `0`, in coordinates. -/
theorem eventually_hasSum_taylorPolynomial {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {y₀ : 𝔼} (hf : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) y₀) :
    ∀ᶠ h in 𝓝 (0 : 𝔼), HasSum (fun j => cliffordCoordinatesL2
        (cliffordPolynomialRealize n (taylorPolynomial f y₀ j)) h)
      (cliffordCoordinatesL2 f (y₀ + h)) := by
  obtain ⟨p, hp⟩ := hf.analyticAt
  filter_upwards [hp.eventually_hasSum] with h hh
  refine hh.congr_fun fun k => ?_
  rw [cliffordPolynomialRealize_taylorPolynomial]
  obtain ⟨r, hr⟩ := hp
  calc cliffordCoordinatesL2 ((((k.factorial : ℝ))⁻¹ : ℝ) • cliffordTaylorTerm f y₀ k) h
      = (((k.factorial : ℝ))⁻¹ : ℝ) • cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) h := by
        simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, Pi.smul_apply, map_smul]
    _ = (((k.factorial : ℝ))⁻¹ : ℝ) • iteratedFDeriv ℝ k (cliffordCoordinatesL2 f) y₀ (fun _ => h) := by
        rw [cliffordCoordinatesL2_cliffordTaylorTerm]
    _ = p k (fun _ => h) := by
        rw [← hr.factorial_smul h k, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ (by positivity), one_smul]

/-- **An analytic eigenfunction is `∑ₖ Eₖ(−λx) Pₖ(x)`** [DSS92, III.2.4, p. 327], `λ ≠ 0`,
`n ≥ 1`: near `0`, `f(h) = ∑ⱼ fⱼ(h)`, and at a point `h` near `0` where the double series
`∑ₖ,ₛ aₖ,ₛ λˢ hˢ Pₖ(h)` is summable, `f(h) = ∑ₖ Eₖ(−λh) Pₖ(h)` (in coordinates), the `Pₖ` the
spherical monogenics of `existsUnique_taylorPolynomial_eq_sum_eigenSeriesTerm`. -/
theorem eventually_hasSum_axialEigenfunction (hn : 0 < n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) 0) {lam : ℝ} (hlam : lam ≠ 0) :
    ∀ᶠ h in 𝓝 (0 : 𝔼),
      Summable (fun q : ℕ × ℕ => euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n
        (eigenSeriesTerm n q.1 lam (eigenMonogenicPart lam (taylorPolynomial f 0) q.1) q.2)
          (euclideanSpaceEquiv n h))) →
      HasSum (fun k => euclideanCliffordCoordinateEquiv n (axialEigenfunction n k lam
        (cliffordPolynomialRealize n (eigenMonogenicPart lam (taylorPolynomial f 0) k))
          (euclideanSpaceEquiv n h)))
        (cliffordCoordinatesL2 f h) := by
  filter_upwards [eventually_hasSum_taylorPolynomial hf] with h hh hsum
  obtain ⟨a, ha, hb⟩ := hasSum_eigenSequence_and_hasSum_axialEigenfunction hn hlam
    (taylorPolynomial f 0) (euclideanSpaceEquiv n h) hsum
  rw [zero_add] at hh
  rwa [ha.unique hh] at hb

/-! ### Summability of the double series -/

/-- **`|aₖ,ₛ| ≤ 1/s!`**, `n ≥ 1`: `aₖ,ₛ₊₁ = −aₖ,ₛ/κₖ(s + 1)` with `κₖ(s + 1) ≥ s + 1`. -/
theorem abs_eigenCoeff_le (hn : 0 < n) (k : ℕ) : ∀ s, |eigenCoeff n k s| ≤ 1 / s.factorial
  | 0 => by simp [eigenCoeff]
  | s + 1 => by
    have ih := abs_eigenCoeff_le hn k s
    have hκ := le_positionPowerDiracConstant (n := n) (Nat.pos_iff_ne_zero.1 hn) k (s + 1)
    have hs : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    rw [eigenCoeff, abs_div, abs_neg, abs_of_pos (hs.trans_le hκ), Nat.factorial_succ, Nat.cast_mul]
    calc |eigenCoeff n k s| / positionPowerDiracConstant n k (s + 1)
        ≤ (1 / s.factorial) / ((s + 1 : ℕ) : ℝ) := div_le_div₀ (by positivity) ih hs hκ
      _ = 1 / (((s + 1 : ℕ) : ℝ) * s.factorial) := by rw [div_div, mul_comm]

/-- **Cauchy estimates for the Taylor polynomials**: for analytic coordinates at `0`,
`‖fⱼ(x)‖ ≤ C (|x|/r)ʲ`, `r` below the radius of convergence. -/
theorem exists_norm_taylorPolynomial_le {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) 0) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ j (x : EuclideanPoint n),
      ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (taylorPolynomial f 0 j) x)‖ ≤
        C * (euclideanNorm x / r) ^ j := by
  obtain ⟨p, hp⟩ := hf.analyticAt
  obtain ⟨R, hR⟩ := hp
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hR.r_pos
  have hrp : (r : ENNReal) < p.radius := hrR.trans_le hR.r_le
  obtain ⟨C, hCpos, hC⟩ := p.norm_mul_pow_le_of_lt_radius hrp
  have hr : (0 : ℝ) < r := by exact_mod_cast ENNReal.coe_pos.1 hr0
  refine ⟨C, r, hCpos.le, hr, fun j x => ?_⟩
  have hv : euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (taylorPolynomial f 0 j) x) =
      p j (fun _ => (euclideanSpaceEquiv n).symm x) := by
    rw [cliffordPolynomialRealize_taylorPolynomial, Pi.smul_apply, map_smul, cliffordTaylorTerm,
      LinearEquiv.apply_symm_apply, ← hR.factorial_smul ((euclideanSpaceEquiv n).symm x) j,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)),
      one_smul]
  rw [hv]
  calc ‖p j (fun _ => (euclideanSpaceEquiv n).symm x)‖
      ≤ ‖p j‖ * ∏ _ : Fin j, ‖(euclideanSpaceEquiv n).symm x‖ := (p j).le_opNorm _
    _ = (‖p j‖ * (r : ℝ) ^ j) * (euclideanNorm x / r) ^ j := by
        rw [Finset.prod_const, Finset.card_fin, norm_euclideanSpaceEquiv_symm, div_pow]
        field_simp
    _ ≤ C * (euclideanNorm x / r) ^ j :=
        mul_le_mul_of_nonneg_right (hC j) (pow_nonneg (div_nonneg (euclideanNorm_nonneg x) hr.le) j)

/-- `∑_{k<j} t^{j−k}/(j−k)! ≤ eᵗ − 1`. -/
theorem sum_range_pow_sub_div_factorial_le {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    ∑ k ∈ Finset.range j, t ^ (j - k) / ((j - k).factorial : ℝ) ≤ Real.exp t - 1 := by
  rw [← Finset.sum_range_reflect]
  have h : ∀ s ∈ Finset.range j, t ^ (j - (j - 1 - s)) / ((j - (j - 1 - s)).factorial : ℝ) =
      t ^ (s + 1) / ((s + 1).factorial : ℝ) := fun s hs => by
    rw [show j - (j - 1 - s) = s + 1 by have := Finset.mem_range.1 hs; omega]
  rw [Finset.sum_congr rfl h]
  have h2 := Real.sum_le_exp_of_nonneg ht (j + 1)
  rw [Finset.sum_range_succ'] at h2
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h2
  linarith

/-- **The `Pₖ` grow at most geometrically**: for analytic coordinates at `0` and any `λ`,
`‖Pⱼ(x)‖ ≤ C (q |x|)ʲ`, by strong induction on `Pⱼ = fⱼ − ∑_{k<j} aₖ,ⱼ₋ₖ λ^{j−k} x^{j−k} Pₖ` with the
Cauchy estimates for `fⱼ`, `|aₖ,ₛ| ≤ 1/s!` and `q` so large that `K (e^{|λ|/q} − 1) ≤ 1/2`. -/
theorem exists_norm_eigenMonogenicPart_le (hn : 0 < n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) 0) (lam : ℝ) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ ∀ j (x : EuclideanPoint n),
      ‖euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (eigenMonogenicPart lam (taylorPolynomial f 0) j) x)‖ ≤
        C * (q * euclideanNorm x) ^ j := by
  obtain ⟨C₀, r, hC₀, hr, hT⟩ := exists_norm_taylorPolynomial_le hf
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  set t₀ := Real.log (1 + 1 / (2 * K)) with ht₀def
  have hKpos : (0 : ℝ) < 1 / (2 * K) := by positivity
  have ht₀ : 0 < t₀ := Real.log_pos (by linarith)
  set q := max (1 / r) (|lam| / t₀) with hqdef
  have hq : 0 < q := lt_max_of_lt_left (by positivity)
  have hqr : 1 / r ≤ q := le_max_left _ _
  have hlq : |lam| / q ≤ t₀ := by
    rw [div_le_iff₀ hq]
    have := le_max_right (1 / r) (|lam| / t₀)
    rw [div_le_iff₀ ht₀] at this
    linarith [mul_comm t₀ q]
  have hexp : K * (Real.exp (|lam| / q) - 1) ≤ 1 / 2 := by
    have h1 : Real.exp (|lam| / q) ≤ 1 + 1 / (2 * K) :=
      (Real.exp_le_exp.2 hlq).trans_eq (Real.exp_log (by positivity))
    have hK0 : 0 < K := by linarith
    exact (mul_le_mul_of_nonneg_left (b := _ - 1) (c := 1 / (2 * K)) (by linarith)
      hK0.le).trans_eq (by field_simp)
  refine ⟨2 * C₀, q, by positivity, hq, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro x
  set u := q * euclideanNorm x with hu
  have hx0 := euclideanNorm_nonneg x
  have hu0 : 0 ≤ u := by positivity
  set t := |lam| / q with htdef
  have ht0 : 0 ≤ t := by positivity
  rw [eigenMonogenicPart_eq, map_sub, Pi.sub_apply, map_sub, map_sum, Finset.sum_apply, map_sum]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖euclideanCliffordCoordinateEquiv n
      (cliffordPolynomialRealize n (taylorPolynomial f 0 j) x)‖ ≤ C₀ * u ^ j := by
    refine (hT j x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) hC₀)
    rw [hu, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hqr hx0
  have h2 : ∀ k ∈ Finset.range j, ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n
      (eigenSeriesTerm n k lam (eigenMonogenicPart lam (taylorPolynomial f 0) k) (j - k)) x)‖ ≤
        2 * C₀ * K * u ^ j * (t ^ (j - k) / ((j - k).factorial : ℝ)) := fun k hk => by
    have hkj := Finset.mem_range.1 hk
    rw [eigenSeriesTerm, map_smul, Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs,
      cliffordPolynomialRealize_polynomialPositionPower, abs_mul, abs_pow]
    have ha := abs_eigenCoeff_le hn k (j - k)
    have hι := norm_ι_pow_mul_le hK hKx x
      (cliffordPolynomialRealize n (eigenMonogenicPart lam (taylorPolynomial f 0) k) x) (j - k)
    have hP := ih k hkj x
    have hsplit : |lam| ^ (j - k) * euclideanNorm x ^ (j - k) * (q * euclideanNorm x) ^ k = t ^ (j - k) * u ^ j := by
      rw [htdef, hu, show (q * euclideanNorm x) ^ j = (q * euclideanNorm x) ^ (j - k) * (q * euclideanNorm x) ^ k by
        rw [← pow_add, Nat.sub_add_cancel hkj.le], div_pow, mul_pow q]
      field_simp
      ring
    calc |eigenCoeff n k (j - k)| * |lam| ^ (j - k) * ‖euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ (j - k) *
            cliffordPolynomialRealize n (eigenMonogenicPart lam (taylorPolynomial f 0) k) x)‖
        ≤ (1 / ((j - k).factorial : ℝ)) * |lam| ^ (j - k) *
            (K * euclideanNorm x ^ (j - k) * (2 * C₀ * (q * euclideanNorm x) ^ k)) := by
          gcongr
          exact hι.trans (mul_le_mul_of_nonneg_left hP (by positivity))
      _ = 2 * C₀ * K * (|lam| ^ (j - k) * euclideanNorm x ^ (j - k) * (q * euclideanNorm x) ^ k) *
            (1 / ((j - k).factorial : ℝ)) := by ring
      _ = _ := by rw [hsplit]; ring
  have hsum := sum_range_pow_sub_div_factorial_le ht0 j
  calc ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (taylorPolynomial f 0 j) x)‖ +
        ‖∑ k ∈ Finset.range j, euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n
          (eigenSeriesTerm n k lam (eigenMonogenicPart lam (taylorPolynomial f 0) k) (j - k)) x)‖
      ≤ C₀ * u ^ j + ∑ k ∈ Finset.range j, 2 * C₀ * K * u ^ j * (t ^ (j - k) / ((j - k).factorial : ℝ)) :=
        add_le_add h1 ((norm_sum_le _ _).trans (Finset.sum_le_sum h2))
    _ = C₀ * u ^ j + 2 * C₀ * u ^ j * (K * ∑ k ∈ Finset.range j, t ^ (j - k) / ((j - k).factorial : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ C₀ * u ^ j + 2 * C₀ * u ^ j * (1 / 2) := by
        gcongr
        exact (mul_le_mul_of_nonneg_left hsum (by linarith)).trans hexp
    _ = 2 * C₀ * u ^ j := by ring

/-- **The double series converges near `0`**: for analytic coordinates at `0`, `n ≥ 1`, the series
`∑ₖ,ₛ aₖ,ₛ λˢ hˢ Pₖ(h)` is summable for `h` near `0`: its terms are at most `K C (|λ||h|)ˢ/s! (q|h|)ᵏ`. -/
theorem eventually_summable_eigenSeriesTerm (hn : 0 < n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) 0) (lam : ℝ) :
    ∀ᶠ h in 𝓝 (0 : 𝔼),
      Summable (fun q : ℕ × ℕ => euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n
        (eigenSeriesTerm n q.1 lam (eigenMonogenicPart lam (taylorPolynomial f 0) q.1) q.2)
          (euclideanSpaceEquiv n h))) := by
  obtain ⟨C, q, hC, hq, hP⟩ := exists_norm_eigenMonogenicPart_le hn hf lam
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  filter_upwards [Metric.ball_mem_nhds (0 : 𝔼) (inv_pos.2 hq)] with h hh
  set x := euclideanSpaceEquiv n h with hxdef
  have hxn : euclideanNorm x = ‖h‖ := by
    rw [hxdef, ← norm_euclideanSpaceEquiv_symm, ContinuousLinearEquiv.symm_apply_apply]
  have hx0 := euclideanNorm_nonneg x
  have hu : q * euclideanNorm x < 1 := by
    rw [hxn]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hh) hq).trans_eq (mul_inv_cancel₀ hq.ne')
  have hg : Summable fun k : ℕ => (q * euclideanNorm x) ^ k :=
    summable_geometric_of_lt_one (by positivity) hu
  have he : Summable fun s : ℕ => (|lam| * euclideanNorm x) ^ s / (s.factorial : ℝ) :=
    Real.summable_pow_div_factorial _
  have hprod := (hg.mul_of_nonneg he (fun k => by positivity) (fun s => by positivity)).mul_left (K * C)
  refine Summable.of_norm_bounded hprod fun p => ?_
  obtain ⟨k, s⟩ := p
  simp only
  rw [eigenSeriesTerm, map_smul, Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs,
    cliffordPolynomialRealize_polynomialPositionPower, abs_mul, abs_pow]
  have ha := abs_eigenCoeff_le hn k s
  have hι := norm_ι_pow_mul_le hK hKx x
    (cliffordPolynomialRealize n (eigenMonogenicPart lam (taylorPolynomial f 0) k) x) s
  calc |eigenCoeff n k s| * |lam| ^ s * ‖euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ s *
          cliffordPolynomialRealize n (eigenMonogenicPart lam (taylorPolynomial f 0) k) x)‖
      ≤ (1 / (s.factorial : ℝ)) * |lam| ^ s * (K * euclideanNorm x ^ s * (C * (q * euclideanNorm x) ^ k)) := by
        gcongr
        exact hι.trans (mul_le_mul_of_nonneg_left (hP k x) (by positivity))
    _ = K * C * ((q * euclideanNorm x) ^ k * ((|lam| * euclideanNorm x) ^ s / (s.factorial : ℝ))) := by
        rw [mul_pow]; ring

/-- **An analytic function is `∑ₖ Eₖ(−λh) Pₖ(h)` near `0`** [DSS92, III.2.4, p. 327], `λ ≠ 0`, `n ≥ 1`: the
summability hypothesis of `eventually_hasSum_axialEigenfunction` holds near `0`. -/
theorem eventually_hasSum_axialEigenfunction_of_analytic (hn : 0 < n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) 0) {lam : ℝ} (hlam : lam ≠ 0) :
    ∀ᶠ h in 𝓝 (0 : 𝔼),
      HasSum (fun k => euclideanCliffordCoordinateEquiv n (axialEigenfunction n k lam
        (cliffordPolynomialRealize n (eigenMonogenicPart lam (taylorPolynomial f 0) k))
          (euclideanSpaceEquiv n h)))
        (cliffordCoordinatesL2 f h) := by
  filter_upwards [eventually_hasSum_axialEigenfunction hn hf hlam,
    eventually_summable_eigenSeriesTerm hn hf lam] with h h1 h2
  exact h1 h2

/-- **Every analytic eigenfunction of `∂ₓ` is `∑ₖ Eₖ(−λx) Pₖ(x)` near `0`** [DSS92, III.2.4, p. 327], `λ ≠ 0`,
`n ≥ 1`: for `f` with analytic coordinates at `0` and `D f = λ f` near `0`, there are spherical monogenics
`Pₖ ∈ M⁺(k)` with `f(h) = ∑ₖ Eₖ(−λh) Pₖ(h)` for `h` near `0`, in coordinates. -/
theorem exists_eventually_hasSum_axialEigenfunction (hn : 0 < n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) 0) {lam : ℝ} (hlam : lam ≠ 0)
    (hD : cliffordCoordinatesL2 (smoothDirac f) =ᶠ[𝓝 0] fun y => lam • cliffordCoordinatesL2 f y) :
    ∃ P : ℕ → CliffordPolynomial n, (∀ k, P k ∈ homogeneousMonogenicSubmodule n k) ∧
      ∀ᶠ h in 𝓝 (0 : 𝔼),
        HasSum (fun k => euclideanCliffordCoordinateEquiv n (axialEigenfunction n k lam
          (cliffordPolynomialRealize n (P k)) (euclideanSpaceEquiv n h)))
          (cliffordCoordinatesL2 f h) :=
  ⟨eigenMonogenicPart lam (taylorPolynomial f 0),
    eigenMonogenicPart_mem hn (isDiracEigenSequence_taylorPolynomial hf hD),
    eventually_hasSum_axialEigenfunction_of_analytic hn hf hlam⟩

end CliffordAnalysis
