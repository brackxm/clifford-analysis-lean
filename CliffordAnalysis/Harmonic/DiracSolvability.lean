/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyTransform

/-!
# `D f = g` and Poisson's equation

[BDS82, 19.6, 21.3], `n + 1 ≥ 2`.

* `exists_smoothDirac_eq` — for every `g` of class `C¹` on `ℝ^{n+1}` some `f` of class `C¹` has `D f = g`, without any
  condition on `g` at infinity; one `f` serves for every regularity (`exists_smoothDirac_eq_regular`,
  `exists_smoothDirac_eq_of_cliffordContDiffOn`, `exists_smoothDirac_eq_of_cliffordSmoothOn`), and so on the right
  (`exists_smoothRightDirac_eq`, `exists_smoothRightDirac_eq_regular`, `exists_smoothRightDirac_eq_of_cliffordSmoothOn`).
* `exists_smoothLaplacian_eq`, `exists_smoothLaplacian_eq_of_cliffordSmoothOn` — Poisson's equation `Δ u = h` on the whole
  space by `D² = −Δ`, its solution vanishing at infinity unique (`eq_of_smoothLaplacian_eq_of_tendsto`); on a bounded
  domain for bounded data, by the Teodorescu transform over the domain twice (`exists_smoothLaplacian_eqOn_of_isBounded`,
  `…_of_cliffordSmoothOn`), unique for given values on the frontier (`eqOn_closure_of_smoothLaplacian_eqOn`).
* `exists_add_eq_of_union_eq_univ` — the additive Cousin problem for two open sets covering
  `ℝ^{n+1}` [BDS82, 21.3], from `exists_add_eq_of_cutoff`, the problem for any two open sets
  given a cutoff and a solver for `D`.
* `exists_euclideanNorm_cutoffs`, `exists_teodorescu_pieces` — the cutoffs `χ_k`, the pieces
  `G_k` of `g` and their Teodorescu transforms, shared with `D f = g` with slow growth
  [BDS82, 19.4] (`Harmonic/DiracSolvabilityGrowth.lean`).

## The argument on the whole space

Mittag-Leffler's: cutoffs `χ_k`, `1` on `|x| ≤ k`, cut `g` into the pieces `G_k = (χ_{k+1} − χ_k) g` of compact
support, vanishing on `|x| ≤ k` (`k ≥ 1`), with `∑_{k<N} G_k = χ_N g`. The Teodorescu transform `T_k` of `G_k`
(`smoothDirac_teodorescu`) solves `D T_k = G_k`, so is monogenic on `|x| < k`, where a monogenic polynomial
`Z_k` is within `2^{−k}` of it on `|x| ≤ k/2` (`exists_polynomialMonogenic_norm_sub_lt`). On `|x| < N` the series
`f = ∑_k (T_k − Z_k)` is the finite sum over `k < 2N`, with `D = χ_{2N} g = g`, plus a uniformly convergent series
of monogenic functions, monogenic by `monogenicOn_tsum`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Convolution

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **Cutoffs exhausting the space**: smooth `χₖ` of compact support with values in `[0, 1]`,
`χ₀ = 0`, `χₖ = 1` on `|x| ≤ k` for `k ≥ 1` and `χₖ = 0` on `|x| ≥ k + 1`. -/
theorem exists_euclideanNorm_cutoffs :
    ∃ χ : ℕ → EuclideanPoint (n + 1) → ℝ, χ 0 = 0 ∧ (∀ k, ContDiff ℝ ∞ (χ k)) ∧
      (∀ k, HasCompactSupport (χ k)) ∧ (∀ k x, χ k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ (k : ℕ) x, 1 ≤ k → euclideanNorm x ≤ k → χ k x = 1) ∧
      ∀ (k : ℕ) x, (k : ℝ) + 1 ≤ euclideanNorm x → χ k x = 0 := by
  classical
  have hcut : ∀ k : ℕ, ∃ φ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, euclideanNorm x ≤ k + 1 → φ x = 1) ∧
      ∀ x, k + 2 ≤ euclideanNorm x → φ x = 0 := by
    intro k
    have hK : IsCompact {x : EuclideanPoint (n + 1) | euclideanNorm x ≤ k + 1} := by
      simpa using isCompact_euclideanNorm_sub_le (0 : EuclideanPoint (n + 1)) (k + 1)
    obtain ⟨δ, hδ, -, φ, hφc, hφs, hφU, hφr, hφ1⟩ := exists_contDiff_cutoff hK
      (isOpen_lt continuous_euclideanNorm continuous_const) (fun x (hx : euclideanNorm x ≤ k + 1) =>
        show euclideanNorm x < k + 2 by linarith)
    refine ⟨φ, hφc, hφs, hφr, fun x hx => hφ1 x (self_subset_thickening hδ _ hx), fun x hx => ?_⟩
    by_contra h
    exact absurd hx (not_le.2 (hφU (subset_tsupport φ h)))
  choose φ hφc hφs hφr hφ1 hφ0 using hcut
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℕ → EuclideanPoint (n + 1) → ℝ,
      χ = fun k => if k = 0 then 0 else φ (k - 1) := ⟨_, rfl⟩
  have hχ0 : χ 0 = 0 := by rw [hχdef]; simp
  have hχs : ∀ k, χ (k + 1) = φ k := fun k => by rw [hχdef]; simp
  refine ⟨χ, hχ0, fun k => ?_, fun k => ?_, fun k x => ?_, fun k x hk hx => ?_, fun k x hx => ?_⟩
  · cases k with
    | zero => rw [hχ0]; exact contDiff_const
    | succ k => rw [hχs]; exact hφc k
  · cases k with
    | zero => rw [hχ0]; exact HasCompactSupport.zero
    | succ k => rw [hχs]; exact hφs k
  · cases k with
    | zero => rw [hχ0]; simp
    | succ k => rw [hχs]; exact hφr k x
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hχs]; exact hφ1 j x (by push_cast at hx; linarith)
  · cases k with
    | zero => rw [hχ0]; rfl
    | succ k => rw [hχs]; exact hφ0 k x (by push_cast at hx; linarith)

/-- **The pieces of `g` and their Teodorescu transforms** (the first steps of [BDS82, 19.6,
p. 165] and [BDS82, 19.4, p. 162]), `n + 1 ≥ 2`: for `g` of class `C¹` on `ℝ^{n+1}`, the pieces
`G_k = (χ_{k+1} − χ_k) g` (`exists_euclideanNorm_cutoffs`) have compact support, vanish on
`|x| ≤ k` (`k ≥ 1`) and on `|x| > k + 2`, are bounded by `g` and sum to `g` on `|x| ≤ N`; their
Teodorescu transforms `T_k` are as regular as `g`, solve `D T_k = G_k`, and are monogenic of
class `C²` on `|x| < k` (`k ≥ 1`). -/
theorem exists_teodorescu_pieces (hn : 2 ≤ n + 1)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g univ) :
    ∃ G T : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ k, CliffordContDiffOn 1 (G k) univ) ∧
      (∀ m : ℕ, CliffordContDiffOn m g univ → ∀ k, CliffordContDiffOn m (T k) univ) ∧
      (∀ k, CliffordContDiffOn 1 (T k) univ) ∧ (∀ k x, smoothDirac (T k) x = G k x) ∧
      (∀ k x, cliffordCoordinates (T k) x =
        ∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * G k (x - t)) t) ∧
      (∀ (k : ℕ) x, 1 ≤ k → euclideanNorm x ≤ k → G k x = 0) ∧
      (∀ (k : ℕ) y, (k : ℝ) + 2 < euclideanNorm y → G k y = 0) ∧
      (∀ k y, ‖cliffordCoordinates (G k) y‖ ≤ ‖cliffordCoordinates g y‖) ∧
      (∀ (N : ℕ) x, 1 ≤ N → euclideanNorm x ≤ N → ∑ k ∈ Finset.range N, G k x = g x) ∧
      ∀ k : ℕ, 1 ≤ k → CliffordContDiffOn 2 (T k) {x | euclideanNorm x < k} ∧
        EqOn (smoothDirac (T k)) 0 {x | euclideanNorm x < k} := by
  classical
  obtain ⟨χ, hχ0, hχc, hχcs, hχr, hχ1, hχz⟩ := exists_euclideanNorm_cutoffs (n := n)
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      G = fun k x => (χ (k + 1) x - χ k x) • g x := ⟨_, rfl⟩
  have hGcoord : ∀ k, cliffordCoordinates (G k) =
      fun x => (χ (k + 1) x - χ k x) • cliffordCoordinates g x :=
    fun k => by funext x; rw [hGdef, cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
  have hGc : ∀ m : ℕ, CliffordContDiffOn m g univ → ∀ k, CliffordContDiffOn m (G k) univ :=
    fun m hgm k => by
    unfold CliffordContDiffOn; rw [hGcoord]
    exact ((((hχc (k + 1)).sub (hχc k)).of_le (by exact_mod_cast le_top)).smul
      (contDiffOn_univ.1 (show ContDiffOn ℝ m _ univ from hgm))).contDiffOn
  have hGc1 : ∀ k, CliffordContDiffOn 1 (G k) univ := hGc 1 hg
  have hGs : ∀ k, HasCompactSupport (G k) := fun k => by
    refine ((hχcs (k + 1)).sub (hχcs k)).mono fun x hx => ?_
    simp only [Function.mem_support, hGdef, Pi.sub_apply] at hx ⊢
    exact fun h => hx (by rw [h, zero_smul])
  have hGD0 : ∀ (k : ℕ) x, 1 ≤ k → euclideanNorm x ≤ k → G k x = 0 := fun k x hk hx => by
    rw [hGdef]
    simp only
    rw [hχ1 (k + 1) x (by omega) (by push_cast; linarith), hχ1 k x hk hx, sub_self, zero_smul]
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      T = fun k x => (𝔈).symm
        (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * G k (x - t)) t) :=
    ⟨_, rfl⟩
  have hTc1 : ∀ k, CliffordContDiffOn 1 (T k) univ := fun k => by
    rw [hTdef]; exact (smoothDirac_teodorescu (hGc1 k) (hGs k)).1
  have hTD : ∀ k x, smoothDirac (T k) x = G k x := fun k => by
    rw [hTdef]; exact (smoothDirac_teodorescu (hGc1 k) (hGs k)).2
  refine ⟨G, T, hGc1, fun m hgm k => ?_, hTc1, hTD, fun k x => ?_, hGD0, fun k y hy => ?_,
    fun k y => ?_, fun N x hN hx => ?_, fun k hk => ?_⟩
  · rw [hTdef]; exact cliffordContDiffOn_teodorescu (hGc m hgm k) (hGs k)
  · rw [hTdef]; simp only [cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]
  · rw [hGdef]
    simp only
    rw [hχz (k + 1) y (by push_cast; linarith), hχz k y (by linarith), sub_self, zero_smul]
  · rw [hGcoord, norm_smul, Real.norm_eq_abs]
    have h1 : |χ (k + 1) y - χ k y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hχr (k + 1) y).1, (hχr (k + 1) y).2, (hχr k y).1, (hχr k y).2]
    simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (cliffordCoordinates g y))
  · rw [hGdef]
    simp only
    rw [← Finset.sum_smul, Finset.sum_range_sub (fun k => χ k x), hχ0, Pi.zero_apply, sub_zero,
      hχ1 N x hN hx, one_smul]
  · have hopen : IsOpen {x : EuclideanPoint (n + 1) | euclideanNorm x < k} :=
      isOpen_lt continuous_euclideanNorm continuous_const
    have hD0 : EqOn (smoothDirac (T k)) 0 {x | euclideanNorm x < k} := fun x hx => by
      rw [hTD, hGD0 k x hk (le_of_lt hx)]; rfl
    have hsm := smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn hopen
      ((hTc1 k).mono (subset_univ _)) hD0
    exact ⟨((smoothMonogenicOnNhd_iff_of_isOpen hopen).1 hsm).1.cliffordContDiffOn 2, hD0⟩

/-- **`D f = g` is solvable on the whole space, with `f` as regular as `g`** [BDS82, 19.6, p. 165], `n + 1 ≥ 2`: for
`g` of class `C¹` on `ℝ^{n+1}` there is `f` with `D f = g` which is of class `C^m` whenever `g` is, as
`∑_k (T_k − Z_k)` for the Teodorescu transforms `T_k` of the pieces of `g` cut off by annuli and monogenic polynomials
`Z_k` within `2^{−k}` of them on `|x| ≤ k/2`. -/
theorem exists_smoothDirac_eq_regular (hn : 2 ≤ n + 1)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordContDiffOn 1 g univ) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ m : ℕ, CliffordContDiffOn m g univ → CliffordContDiffOn m f univ) ∧ ∀ x, smoothDirac f x = g x := by
  classical
  -- the pieces and their Teodorescu transforms
  obtain ⟨G, T, -, hTc, hTc1, hTD, -, hGD0, -, -, hGsum, hTm⟩ := exists_teodorescu_pieces hn hg
  have hopen : ∀ r : ℝ, IsOpen {x : EuclideanPoint (n + 1) | euclideanNorm x < r} := fun r =>
    isOpen_lt continuous_euclideanNorm continuous_const
  have hdiff : ∀ {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)},
      CliffordContDiffOn 1 u univ → ∀ y, DifferentiableAt ℝ (cliffordCoordinates u) y :=
    fun hu y => CliffordContDiffOn.differentiableAt hu isOpen_univ (mem_univ y)
  -- the polynomial corrections
  have happrox : ∀ k : ℕ, ∃ Z : CliffordPolynomial (n + 1), PolynomialMonogenic Z ∧ (1 ≤ k → ∀ x,
      euclideanNorm x ≤ k / 2 →
      ‖cliffordCoordinates (T k) x - cliffordCoordinates (cliffordPolynomialRealize (n + 1) Z) x‖ ≤
        (1 / 2) ^ k) := by
    intro k
    by_cases hk : 1 ≤ k
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hB : ball (0 : 𝔼) k ⊆ 𝔢 ⁻¹' {x | euclideanNorm x < k} := fun y hy => by
        rw [mem_ball_zero_iff] at hy
        show euclideanNorm (𝔢 y) < k
        rwa [euclideanNorm_euclideanSpaceEquiv]
      obtain ⟨Z, hZ, hZb⟩ := exists_polynomialMonogenic_norm_sub_lt hn (hopen k) (hTm k hk).1 (hTm k hk).2 hB
        (isCompact_closedBall (0 : 𝔼) (k / 2)) (closedBall_subset_ball (by linarith)) (ε := (1 / 2) ^ k)
        (by positivity)
      refine ⟨Z, hZ, fun _ x hxn => ?_⟩
      have := hZb ((𝔢).symm x) (by rw [mem_closedBall_zero_iff, norm_euclideanSpaceEquiv_symm]; exact hxn)
      simp only [cliffordCoordinatesL2, ContinuousLinearEquiv.apply_symm_apply] at this
      exact this.le
    · exact ⟨0, by unfold PolynomialMonogenic; rw [← polynomialDiracLinearMap_apply, map_zero],
        fun h => absurd h hk⟩
  choose Z hZ hZb using happrox
  have hZm : ∀ k, SmoothMonogenic (cliffordPolynomialRealize (n + 1) (-Z k)) := fun k => by
    refine polynomialMonogenic_realize_smoothMonogenic ?_
    unfold PolynomialMonogenic
    rw [← polynomialDiracLinearMap_apply, map_neg, polynomialDiracLinearMap_apply, hZ k, neg_zero]
  have hZc : ∀ k (m : ℕ), CliffordContDiffOn m (cliffordPolynomialRealize (n + 1) (-Z k)) univ := fun k m =>
    ((hZm k).1.cliffordContDiff m).contDiffOn
  -- the corrected transforms
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      H = fun k x => T k x + cliffordPolynomialRealize (n + 1) (-Z k) x := ⟨_, rfl⟩
  have hHc : ∀ m : ℕ, CliffordContDiffOn m g univ → ∀ k, CliffordContDiffOn m (H k) univ := fun m hgm k => by
    unfold CliffordContDiffOn
    rw [hHdef, cliffordCoordinates_add]
    exact (show ContDiffOn ℝ m _ univ from hTc m hgm k).add (hZc k m)
  have hHc1 : ∀ k, CliffordContDiffOn 1 (H k) univ := hHc 1 hg
  have hHD : ∀ k x, smoothDirac (H k) x = G k x := fun k x => by
    rw [hHdef]
    simp only
    rw [smoothDirac_add_apply (hdiff (hTc1 k) x) (hdiff (hZc k 1) x), hTD, (hZm k).2]
    simp
  have hHm : ∀ k : ℕ, 1 ≤ k → CliffordContDiffOn 2 (H k) {x | euclideanNorm x < k} ∧
      EqOn (smoothDirac (H k)) 0 {x | euclideanNorm x < k} := fun k hk => by
    refine ⟨?_, fun x hx => ?_⟩
    · unfold CliffordContDiffOn
      rw [hHdef, cliffordCoordinates_add]
      exact (show ContDiffOn ℝ 2 _ _ from (hTm k hk).1).add ((hZc k 2).mono (subset_univ _))
    · rw [hHD, hGD0 k x hk (le_of_lt hx)]; rfl
  have hHb : ∀ k : ℕ, 1 ≤ k → ∀ x, euclideanNorm x ≤ k / 2 → ‖cliffordCoordinates (H k) x‖ ≤ (1 / 2) ^ k :=
    fun k hk x hxn => by
      have := hZb k hk x hxn
      rw [hHdef]
      simp only [cliffordCoordinates_apply, map_add, map_neg, Pi.neg_apply] at this ⊢
      rwa [← sub_eq_add_neg]
  -- the solution
  obtain ⟨f, hfdef⟩ : ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      f = fun x => (𝔈).symm (∑' k, cliffordCoordinates (H k) x) := ⟨_, rfl⟩
  -- on `|x| < N`, a finite sum plus a monogenic tail
  have hloc : ∀ N : ℕ, 1 ≤ N → ∃ A B : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ m : ℕ, CliffordContDiffOn m g univ → CliffordContDiffOn m A univ) ∧
      (∀ x, euclideanNorm x < N → smoothDirac A x = g x) ∧
      CliffordSmoothOn B {x | euclideanNorm x < N} ∧ EqOn (smoothDirac B) 0 {x | euclideanNorm x < N} ∧
      ∀ x, euclideanNorm x < N → f x = A x + B x := by
    intro N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨F, hFdef⟩ : ∃ F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        F = fun k x => if 2 * N ≤ k then H k x else 0 := ⟨_, rfl⟩
    have hFcoord : ∀ k x, cliffordCoordinates (F k) x =
        if 2 * N ≤ k then cliffordCoordinates (H k) x else 0 := fun k x => by
      by_cases hk : 2 * N ≤ k <;> simp [hFdef, hk, cliffordCoordinates_apply]
    have hFb : ∀ k, ∀ x ∈ {x : EuclideanPoint (n + 1) | euclideanNorm x < N},
        ‖cliffordCoordinates (F k) x‖ ≤ (1 / 2) ^ k := fun k x hx => by
      rw [hFcoord]
      by_cases hk : 2 * N ≤ k
      · simp only [hk, ↓reduceIte]
        have hk' : (2 * N : ℝ) ≤ k := by exact_mod_cast hk
        exact hHb k (by omega) x (by have := (show euclideanNorm x < N from hx); linarith)
      · simp only [hk, ↓reduceIte, norm_zero]; positivity
    have hFm : ∀ k, CliffordContDiffOn 2 (F k) {x | euclideanNorm x < N} ∧
        EqOn (smoothDirac (F k)) 0 {x | euclideanNorm x < N} := fun k => by
      by_cases hk : 2 * N ≤ k
      · have hsub : {x : EuclideanPoint (n + 1) | euclideanNorm x < N} ⊆ {x | euclideanNorm x < k} :=
          fun x hx => by
            have hk' : (2 * N : ℝ) ≤ k := by exact_mod_cast hk
            have := (show euclideanNorm x < N from hx); show euclideanNorm x < k; linarith
        simp only [hFdef, hk, ↓reduceIte]
        exact ⟨(hHm k (by omega)).1.mono hsub, (hHm k (by omega)).2.mono hsub⟩
      · simp only [hFdef, hk, ↓reduceIte]
        refine ⟨(contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr fun x _ => by
          simp [cliffordCoordinates_apply], fun x _ => ?_⟩
        simp [smoothDirac, smoothPartial_const]
    obtain ⟨hBc2, hBD⟩ := monogenicOn_tsum hn (hopen N) hFm
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hFb
    have hBc := ((smoothMonogenicOnNhd_iff_of_isOpen (hopen N)).1
      (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn (hopen N)
        ((show ContDiffOn ℝ 2 _ _ from hBc2).of_le (by norm_num)) hBD)).1
    refine ⟨fun x => ∑ k ∈ Finset.range (2 * N), H k x, fun x => (𝔈).symm (∑' k, cliffordCoordinates (F k) x),
      fun m hgm => ?_, fun x hx => ?_, hBc, hBD, fun x hx => ?_⟩
    · unfold CliffordContDiffOn
      rw [cliffordCoordinates_finset_sum]
      have := ContDiffOn.sum (s := Finset.range (2 * N)) fun k _ => (show ContDiffOn ℝ m _ univ from hHc m hgm k)
      convert this using 1
      funext y
      simp only [Finset.sum_apply]
    · rw [smoothDirac_finset_sum_apply _ isOpen_univ (fun k _ => hHc1 k) (mem_univ x)]
      simp only [hHD]
      rw [hGsum (2 * N) x (by omega) (by push_cast; linarith)]
    · have hsum : Summable fun k => cliffordCoordinates (F k) x :=
        Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun k => hFb k x hx
      have hsplit : ∀ k, cliffordCoordinates (H k) x =
          (if k < 2 * N then cliffordCoordinates (H k) x else 0) + cliffordCoordinates (F k) x := fun k => by
        rw [hFcoord]
        by_cases hk : k < 2 * N
        · simp [hk, show ¬ 2 * N ≤ k by omega]
        · simp [hk, show 2 * N ≤ k by omega]
      apply (𝔈).injective
      rw [hfdef]
      simp only [LinearEquiv.apply_symm_apply, map_add]
      have hfin : Summable fun k => if k < 2 * N then cliffordCoordinates (H k) x else 0 :=
        summable_of_ne_finset_zero (s := Finset.range (2 * N)) fun k hk => by
          rw [Finset.mem_range] at hk; simp [hk]
      rw [tsum_congr hsplit, hfin.tsum_add hsum, tsum_eq_sum (s := Finset.range (2 * N)) fun k hk => by
        rw [Finset.mem_range] at hk; simp [hk]]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp [hk, cliffordCoordinates_apply]
  have hfloc : ∀ x : EuclideanPoint (n + 1), ∃ N : ℕ, 1 ≤ N ∧ euclideanNorm x < N := fun x =>
    ⟨⌈euclideanNorm x⌉₊ + 1, by omega, by have := Nat.le_ceil (euclideanNorm x); push_cast; linarith⟩
  refine ⟨f, fun m hgm => ?_, fun x => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun x _ => ?_
    obtain ⟨N, hN, hxN⟩ := hfloc x
    obtain ⟨A, B, hAc, -, hBc, -, hfAB⟩ := hloc N hN
    refine ⟨_, hopen N, hxN, ?_⟩
    have hAB : ContDiffOn ℝ m (cliffordCoordinates fun y => A y + B y) {y | euclideanNorm y < N} := by
      rw [cliffordCoordinates_add]
      exact ((show ContDiffOn ℝ m _ univ from hAc m hgm).mono (subset_univ _)).add
        (show ContDiffOn ℝ m _ _ from hBc.cliffordContDiffOn m)
    refine (hAB.mono inter_subset_right).congr fun y hy => ?_
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hfAB y hy.2]
  · obtain ⟨N, hN, hxN⟩ := hfloc x
    obtain ⟨A, B, hAc, hAD, hBc, hBD, hfAB⟩ := hloc N hN
    have hev : f =ᶠ[𝓝 x] fun y => A y + B y :=
      Filter.eventually_of_mem ((hopen N).mem_nhds hxN) fun y hy => hfAB y hy
    have hdB : DifferentiableAt ℝ (cliffordCoordinates B) x :=
      hBc.differentiableAt (hopen N) hxN
    rw [smoothDirac_congr_of_eventuallyEq hev, smoothDirac_add_apply (hdiff (hAc 1 hg) x) hdB, hAD x hxN, hBD hxN]
    simp

/-- **`D f = g` is solvable on the whole space, in `C^m`** [BDS82, 19.6, p. 165], `n + 1 ≥ 2`, `m ≥ 1`: for `g` of
class `C^m` on `ℝ^{n+1}` there is `f` of class `C^m` with `D f = g` (`exists_smoothDirac_eq_regular`). -/
theorem exists_smoothDirac_eq_of_cliffordContDiffOn (hn : 2 ≤ n + 1) {m : ℕ} (hm : 1 ≤ m)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordContDiffOn m g univ) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordContDiffOn m f univ ∧
      ∀ x, smoothDirac f x = g x := by
  obtain ⟨f, hf, hfD⟩ := exists_smoothDirac_eq_regular hn
    ((show ContDiffOn ℝ m _ univ from hg).of_le (by exact_mod_cast hm))
  exact ⟨f, hf m hg, hfD⟩

/-- **`D f = g` is solvable in smooth functions on the whole space** [BDS82, 19.6, p. 165], `n + 1 ≥ 2`: for `g`
smooth on `ℝ^{n+1}` there is `f` smooth with `D f = g`: `D` maps the smooth functions onto themselves. -/
theorem exists_smoothDirac_eq_of_cliffordSmoothOn (hn : 2 ≤ n + 1)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordSmoothOn g univ) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordSmoothOn f univ ∧
      ∀ x, smoothDirac f x = g x := by
  obtain ⟨f, hf, hfD⟩ := exists_smoothDirac_eq_regular hn (hg.cliffordContDiffOn 1)
  exact ⟨f, contDiffOn_infty.2 fun m => hf m (hg.cliffordContDiffOn m), hfD⟩

/-- **`D f = g` is solvable on the whole space** [BDS82, 19.6, p. 165], `n + 1 ≥ 2`: for `g` of class `C¹` on
`ℝ^{n+1}` there is `f` of class `C¹` on `ℝ^{n+1}` with `D f = g`; the case `m = 1` of
`exists_smoothDirac_eq_of_cliffordContDiffOn`. -/
theorem exists_smoothDirac_eq (hn : 2 ≤ n + 1) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g univ) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordContDiffOn 1 f univ ∧
      ∀ x, smoothDirac f x = g x :=
  exists_smoothDirac_eq_of_cliffordContDiffOn hn le_rfl hg

/-- **`f D = g` is solvable on the whole space** [BDS82, 19.6, p. 165], `n + 1 ≥ 2`: for `g` of class `C¹` on
`ℝ^{n+1}` there is `f` of class `C¹` with right Dirac derivative `g`; by reversion from `exists_smoothDirac_eq`,
`f D = (D f̃)~`. -/
theorem exists_smoothRightDirac_eq (hn : 2 ≤ n + 1) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g univ) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordContDiffOn 1 f univ ∧
      ∀ x, smoothRightDirac f x = g x := by
  have hrg : CliffordContDiffOn 1 (smoothReverse g) univ :=
    CliffordContDiffOn.smoothReverse hg
  obtain ⟨f, hfc, hfD⟩ := exists_smoothDirac_eq hn hrg
  have hrf : CliffordContDiffOn 1 (smoothReverse f) univ :=
    CliffordContDiffOn.smoothReverse hfc
  refine ⟨smoothReverse f, hrf, fun x => ?_⟩
  have hd : DifferentiableAt ℝ (cliffordCoordinates (smoothReverse f)) x :=
    CliffordContDiffOn.differentiableAt hrf isOpen_univ (mem_univ x)
  rw [smoothRightDirac_apply_eq_reverse hd, smoothReverse_smoothReverse, hfD x]
  exact CliffordAlgebra.reverse_reverse _

/-- **`f D = g` on the whole space, with `f` as regular as `g`** [BDS82, 19.6, p. 165], `n + 1 ≥ 2`: for `g` of
class `C¹` on `ℝ^{n+1}`, some `f` with `f D = g` is of class `C^m` whenever `g` is; by reversion from
`exists_smoothDirac_eq_regular`, reversion preserving `C^m`. -/
theorem exists_smoothRightDirac_eq_regular (hn : 2 ≤ n + 1)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordContDiffOn 1 g univ) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ m : ℕ, CliffordContDiffOn m g univ → CliffordContDiffOn m f univ) ∧ ∀ x, smoothRightDirac f x = g x := by
  have hrev : ∀ {m : ℕ} {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)},
      CliffordContDiffOn m h univ → CliffordContDiffOn m (smoothReverse h) univ := fun hh =>
    hh.smoothReverse
  obtain ⟨f, hfreg, hfD⟩ := exists_smoothDirac_eq_regular hn (hrev hg)
  refine ⟨smoothReverse f, fun m hgm => ?_, fun x => ?_⟩
  · exact hrev (hfreg m (hrev hgm))
  have hd : DifferentiableAt ℝ (cliffordCoordinates (smoothReverse f)) x :=
    CliffordContDiffOn.differentiableAt (hrev (hfreg 1 (hrev hg))) isOpen_univ (mem_univ x)
  rw [smoothRightDirac_apply_eq_reverse hd, smoothReverse_smoothReverse, hfD x]
  exact CliffordAlgebra.reverse_reverse _

/-- **`f D = g` is solvable in smooth functions on the whole space**, `n + 1 ≥ 2`: the right Dirac operator maps the
smooth functions on `ℝ^{n+1}` onto themselves (`exists_smoothRightDirac_eq_regular`). -/
theorem exists_smoothRightDirac_eq_of_cliffordSmoothOn (hn : 2 ≤ n + 1)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordSmoothOn g univ) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordSmoothOn f univ ∧
      ∀ x, smoothRightDirac f x = g x := by
  obtain ⟨f, hf, hfD⟩ := exists_smoothRightDirac_eq_regular hn (hg.cliffordContDiffOn 1)
  exact ⟨f, contDiffOn_infty.2 fun m => hf m (hg.cliffordContDiffOn m), hfD⟩

/-! ## Poisson's equation -/

/-- **Poisson's equation is solvable on the whole space**, `n + 1 ≥ 2`: for `h` of class `C²` on `ℝ^{n+1}` there is
`u` of class `C²` with `Δ u = h`: `D f = −h` and `D u = f` (`exists_smoothDirac_eq_of_cliffordContDiffOn`), and
`D² = −Δ` (`smoothDirac_sq_of_cliffordContDiff`). -/
theorem exists_smoothLaplacian_eq (hn : 2 ≤ n + 1)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hh : CliffordContDiffOn 2 h univ) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordContDiffOn 2 u univ ∧
      smoothLaplacian u = h := by
  have hnh : CliffordContDiffOn 2 (fun x => -h x) univ := by
    unfold CliffordContDiffOn
    have : cliffordCoordinates (fun x => -h x) = -cliffordCoordinates h := by
      funext x; simp [cliffordCoordinates_apply]
    rw [this]; exact (show ContDiffOn ℝ 2 _ univ from hh).neg
  obtain ⟨f, hfc, hfD⟩ := exists_smoothDirac_eq_of_cliffordContDiffOn hn (by norm_num) hnh
  obtain ⟨u, huc, huD⟩ := exists_smoothDirac_eq_of_cliffordContDiffOn hn (by norm_num) hfc
  refine ⟨u, huc, ?_⟩
  have hsq := smoothDirac_sq_of_cliffordContDiff (cliffordContDiffOn_univ.1 huc)
  rw [show smoothDirac u = f from funext huD] at hsq
  funext x
  have := congrFun hsq x
  rw [hfD x, Pi.neg_apply] at this
  exact neg_inj.1 this.symm

/-- **Poisson's equation is solvable in smooth functions on the whole space**, `n + 1 ≥ 2`: for `h` smooth on
`ℝ^{n+1}` there is `u` smooth with `Δ u = h`, as in `exists_smoothLaplacian_eq` with smooth solutions
(`exists_smoothDirac_eq_of_cliffordSmoothOn`). -/
theorem exists_smoothLaplacian_eq_of_cliffordSmoothOn (hn : 2 ≤ n + 1)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hh : CliffordSmoothOn h univ) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordSmoothOn u univ ∧
      smoothLaplacian u = h := by
  have hnh : CliffordSmoothOn (fun x => -h x) univ := by
    unfold CliffordSmoothOn
    have : cliffordCoordinates (fun x => -h x) = -cliffordCoordinates h := by
      funext x; simp [cliffordCoordinates_apply]
    rw [this]; exact (show ContDiffOn ℝ ∞ _ univ from hh).neg
  obtain ⟨f, hfc, hfD⟩ := exists_smoothDirac_eq_of_cliffordSmoothOn hn hnh
  obtain ⟨u, huc, huD⟩ := exists_smoothDirac_eq_of_cliffordSmoothOn hn hfc
  refine ⟨u, huc, ?_⟩
  have hsq := smoothDirac_sq_of_cliffordContDiff (cliffordContDiffOn_univ.1 (huc.cliffordContDiffOn 2))
  rw [show smoothDirac u = f from funext huD] at hsq
  funext x
  have := congrFun hsq x
  rw [hfD x, Pi.neg_apply] at this
  exact neg_inj.1 this.symm

/-- **The solution of Poisson's equation vanishing at infinity is unique**, `n + 1 ≥ 2`: two functions of class `C²`
on `ℝ^{n+1}` with the same Laplacian, both tending to `0` at infinity, are equal — their difference is harmonic and
bounded, hence constant by Liouville's theorem (`eq_const_of_harmonicOnNhd_univ_pi`), hence `0`. -/
theorem eq_of_smoothLaplacian_eq_of_tendsto (hn : 2 ≤ n + 1)
    {u v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hu : CliffordContDiffOn 2 u univ)
    (hv : CliffordContDiffOn 2 v univ) (hΔ : smoothLaplacian u = smoothLaplacian v)
    (hul : Tendsto (cliffordCoordinates u) (cocompact _) (𝓝 0))
    (hvl : Tendsto (cliffordCoordinates v) (cocompact _) (𝓝 0)) : u = v := by
  obtain ⟨w, hwdef⟩ : ∃ w : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      w = fun x => u x - v x := ⟨_, rfl⟩
  have hwcoord : cliffordCoordinates w = cliffordCoordinates u - cliffordCoordinates v := by
    funext x; simp [hwdef, cliffordCoordinates_apply, map_sub]
  have hwc : CliffordContDiffOn 2 w univ := by
    unfold CliffordContDiffOn; rw [hwcoord]
    exact (show ContDiffOn ℝ 2 _ univ from hu).sub (show ContDiffOn ℝ 2 _ univ from hv)
  have hcd : ∀ {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}, CliffordContDiffOn 2 f univ →
      ∀ y, ContDiffAt ℝ 2 (cliffordCoordinatesL2 f) y := fun hf y =>
    ContDiffAt.comp y ((show ContDiffOn ℝ 2 _ univ from hf).contDiffAt (isOpen_univ.mem_nhds (mem_univ _)))
      ((𝔢 : 𝔼 →L[ℝ] EuclideanPoint (n + 1)).contDiff.contDiffAt)
  have hwL2 : cliffordCoordinatesL2 w = cliffordCoordinatesL2 u - cliffordCoordinatesL2 v := by
    funext y; simp [cliffordCoordinatesL2, hwdef, cliffordCoordinates_apply, map_sub]
  have hlap : EqOn (smoothLaplacian w) 0 univ := fun x _ => by
    have hx := congrFun hΔ x
    simp only [smoothLaplacian] at hx ⊢
    rw [hwL2, (hcd hu _).laplacian_sub (hcd hv _), (𝔈).symm.injective hx, sub_self, map_zero]
    rfl
  have hH : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 w) univ := fun y _ =>
    harmonicAt_of_smoothLaplacian_eqOn_zero hwc isOpen_univ hlap (mem_univ _)
  have hwl : Tendsto (cliffordCoordinates w) (cocompact _) (𝓝 0) := by
    have := hul.sub hvl
    rw [sub_zero] at this
    rw [hwcoord]; exact this
  have hcont : Continuous (cliffordCoordinates w) :=
    continuousOn_univ.1 (show ContDiffOn ℝ 2 _ univ from hwc).continuousOn
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 (hwl (ball_mem_nhds 0 one_pos))
  obtain ⟨C, hC⟩ := ht.exists_bound_of_continuousOn hcont.continuousOn
  have hconst : ∀ x y, cliffordCoordinates w x = cliffordCoordinates w y := fun x y => by
    have h := eq_const_of_harmonicOnNhd_univ_pi hn hH (M := max C 1) (fun z => ?_) ((𝔢).symm x) ((𝔢).symm y)
    · simpa [cliffordCoordinatesL2] using h
    show ‖cliffordCoordinates w (𝔢 z)‖ ≤ max C 1
    by_cases hz : 𝔢 z ∈ t
    · exact (hC _ hz).trans (le_max_left _ _)
    · have := hts hz
      rw [mem_preimage, mem_ball, dist_zero_right] at this
      exact this.le.trans (le_max_right _ _)
  funext x
  have hlimx : Tendsto (cliffordCoordinates w) (cocompact _) (𝓝 (cliffordCoordinates w x)) := by
    rw [show cliffordCoordinates w = fun _ => cliffordCoordinates w x from funext fun y => hconst y x]
    exact tendsto_const_nhds
  have h0 := tendsto_nhds_unique hlimx hwl
  rw [cliffordCoordinates_apply, hwdef] at h0
  exact sub_eq_zero.1 ((𝔈).map_eq_zero_iff.1 h0)

/-- **Poisson's equation is solvable on a bounded domain**, `n + 1 ≥ 2`: for `h` of class `C²` and bounded on a
bounded open `Ω`, there is `u` of class `C²` on `Ω` with `Δ u = h` there: `u = T_Ω T_Ω(−h)`, the Teodorescu transform
over `Ω` (`smoothDirac_integral_fundamentalSolution_mul_indicator_regular`) applied twice, the inner transform being
bounded on `Ω` by `M ‖𝕄‖ ∫_{|z| < 2R} |E(z)| dz` for `Ω ⊆ B(0, R)`, and `D² = −Δ`; `u` is of class `C^m` on `Ω`
whenever `h` is, both transforms being so (`smoothDirac_integral_fundamentalSolution_mul_indicator_regular`). -/
theorem exists_smoothLaplacian_eqOn_of_isBounded (hn : 2 ≤ n + 1) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hh : CliffordContDiffOn 2 h Ω) {M : ℝ} (hM : ∀ y ∈ Ω, ‖cliffordCoordinates h y‖ ≤ M) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordContDiffOn 2 u Ω ∧
      (∀ m : ℕ, CliffordContDiffOn m h Ω → CliffordContDiffOn m u Ω) ∧ EqOn (smoothLaplacian u) h Ω := by
  -- the kernel
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEkli : MeasureTheory.LocallyIntegrable Ek := hEkdef ▸ locallyIntegrable_cliffordCoordinates_fundamentalSolution
  have hb : ∀ a b, ‖𝕄 a b‖ ≤ ‖𝕄‖ * ‖a‖ * ‖b‖ := fun a b => (𝕄).le_opNorm₂ a b
  obtain ⟨R, hR⟩ := hΩb.subset_ball 0
  have hEki : MeasureTheory.Integrable ((ball (0 : EuclideanPoint (n + 1)) (2 * R)).indicator fun z => ‖Ek z‖) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_ball]
    exact ((hEkli.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall).norm
  obtain ⟨B, hBdef⟩ : ∃ B, B = ‖𝕄‖ * ∫ z, (ball (0 : EuclideanPoint (n + 1)) (2 * R)).indicator (fun z => ‖Ek z‖) z :=
    ⟨_, rfl⟩
  -- the transform over `Ω` in coordinates, and its bound
  have hcF : ∀ (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) x,
      cliffordCoordinates (fun x => (𝔈).symm
        (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator g y) y)) x =
      ∫ y, 𝕄 (Ek (x - y)) (Ω.indicator (cliffordCoordinates g) y) := fun g x => by
    rw [cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hind : 𝔈 (Ω.indicator g y) = Ω.indicator (cliffordCoordinates g) y := by
      by_cases hy : y ∈ Ω <;> simp [hy, cliffordCoordinates_apply]
    dsimp only
    rw [hEkdef, ← hind]
    simp only [cliffordCoordinates_apply]
    rw [cliffordMulCoord_apply]
  have hbound : ∀ (G : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)) (M' : ℝ), 0 ≤ M' →
      (∀ y ∈ Ω, ‖G y‖ ≤ M') → ∀ x ∈ Ω, ‖∫ y, 𝕄 (Ek (x - y)) (Ω.indicator G y)‖ ≤ M' * B := by
    intro G M' hM' hG x hx
    have hint : MeasureTheory.Integrable fun y =>
        ‖𝕄‖ * M' * (ball (0 : EuclideanPoint (n + 1)) (2 * R)).indicator (fun z => ‖Ek z‖) (x - y) :=
      (hEki.comp_sub_left x).const_mul _
    calc ‖∫ y, 𝕄 (Ek (x - y)) (Ω.indicator G y)‖
        ≤ ∫ y, ‖𝕄‖ * M' * (ball (0 : EuclideanPoint (n + 1)) (2 * R)).indicator (fun z => ‖Ek z‖) (x - y) :=
          MeasureTheory.norm_integral_le_of_norm_le hint (Eventually.of_forall fun y => ?_)
      _ = M' * B := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_left_eq_self
            (f := (ball (0 : EuclideanPoint (n + 1)) (2 * R)).indicator fun z => ‖Ek z‖), hBdef]
          ring
    by_cases hy : y ∈ Ω
    · have hxy : x - y ∈ ball (0 : EuclideanPoint (n + 1)) (2 * R) := by
        rw [mem_ball_zero_iff]
        have h1 := mem_ball_zero_iff.1 (hR hx)
        have h2 := mem_ball_zero_iff.1 (hR hy)
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ < 2 * R := by linarith
      rw [indicator_of_mem hy, indicator_of_mem hxy]
      calc ‖𝕄 (Ek (x - y)) (G y)‖ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * ‖G y‖ := hb _ _
        _ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * M' := by gcongr; exact hG y hy
        _ = ‖𝕄‖ * M' * ‖Ek (x - y)‖ := by ring
    · rw [indicator_of_notMem hy, map_zero, norm_zero]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  -- bounded continuous data on `Ω` are integrable there
  have hintΩ : ∀ (G : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)) (M' : ℝ),
      ContinuousOn G Ω → (∀ y ∈ Ω, ‖G y‖ ≤ M') → MeasureTheory.Integrable (Ω.indicator G) := by
    intro G M' hG hGM
    rw [MeasureTheory.integrable_indicator_iff hΩ.measurableSet]
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict Ω) :=
      ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
    exact MeasureTheory.Integrable.of_bound (hG.aestronglyMeasurable hΩ.measurableSet) M'
      ((MeasureTheory.ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall hGM))
  -- the inner transform `F₁ = T_Ω(−h)`
  obtain ⟨g₁, hg₁def⟩ : ∃ g₁ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), g₁ = fun x => -h x :=
    ⟨_, rfl⟩
  have hg₁c : cliffordCoordinates g₁ = -cliffordCoordinates h := by
    funext y; simp [hg₁def, cliffordCoordinates_apply]
  have hg₁2 : CliffordContDiffOn 2 g₁ Ω := by
    unfold CliffordContDiffOn; rw [hg₁c]; exact (show ContDiffOn ℝ 2 _ _ from hh).neg
  have hg₁1 : CliffordContDiffOn 1 g₁ Ω := (show ContDiffOn ℝ 2 _ _ from hg₁2).of_le (by norm_num)
  have hg₁i : MeasureTheory.Integrable (Ω.indicator (cliffordCoordinates g₁)) :=
    hintΩ _ M (show ContDiffOn ℝ 1 _ _ from hg₁1).continuousOn fun y hy => by
      rw [hg₁c, Pi.neg_apply, norm_neg]; exact hM y hy
  obtain ⟨hreg₁, hD₁⟩ := smoothDirac_integral_fundamentalSolution_mul_indicator_regular hn hΩ hg₁1 hg₁i
  obtain ⟨F₁, hF₁def⟩ : ∃ F₁ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), F₁ = fun x => (𝔈).symm
      (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator g₁ y) y) := ⟨_, rfl⟩
  rw [← hF₁def] at hreg₁ hD₁
  have hF₁2 : CliffordContDiffOn 2 F₁ Ω := hreg₁ 2 hg₁2
  have hF₁1 : CliffordContDiffOn 1 F₁ Ω := (show ContDiffOn ℝ 2 _ _ from hF₁2).of_le (by norm_num)
  have hF₁i : MeasureTheory.Integrable (Ω.indicator (cliffordCoordinates F₁)) := by
    refine hintΩ _ (max M 0 * B) (show ContDiffOn ℝ 1 _ _ from hF₁1).continuousOn fun x hx => ?_
    rw [hF₁def, hcF]
    exact hbound _ _ (le_max_right _ _) (fun y hy => by
      rw [hg₁c, Pi.neg_apply, norm_neg]; exact (hM y hy).trans (le_max_left _ _)) x hx
  -- the outer transform `u = T_Ω F₁`
  obtain ⟨hreg₂, hD₂⟩ := smoothDirac_integral_fundamentalSolution_mul_indicator_regular hn hΩ hF₁1 hF₁i
  have hg₁m : ∀ m : ℕ, CliffordContDiffOn m h Ω → CliffordContDiffOn m g₁ Ω := fun m hhm => by
    unfold CliffordContDiffOn; rw [hg₁c]; exact (show ContDiffOn ℝ m _ _ from hhm).neg
  refine ⟨_, hreg₂ 2 hF₁2, fun m hhm => hreg₂ m (hreg₁ m (hg₁m m hhm)), fun x hx => ?_⟩
  have hsq := (hreg₂ 2 hF₁2).smoothDirac_smoothDirac_eqOn hΩ hx
  rw [smoothDirac_congr_of_eventuallyEq (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => hD₂ y hy),
    hD₁ x hx, hg₁def, Pi.neg_apply] at hsq
  exact (neg_inj.1 hsq).symm

/-- **Poisson's equation in smooth functions on a bounded domain**: for `h` smooth and bounded on a bounded open `Ω`,
some `u` smooth on `Ω` has `Δ u = h` there (`exists_smoothLaplacian_eqOn_of_isBounded`, `u` of class `C^m` for every
`m`). -/
theorem exists_smoothLaplacian_eqOn_of_isBounded_of_cliffordSmoothOn (hn : 2 ≤ n + 1)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hh : CliffordSmoothOn h Ω) {M : ℝ}
    (hM : ∀ y ∈ Ω, ‖cliffordCoordinates h y‖ ≤ M) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordSmoothOn u Ω ∧
      EqOn (smoothLaplacian u) h Ω := by
  obtain ⟨u, -, hureg, hΔ⟩ := exists_smoothLaplacian_eqOn_of_isBounded hn hΩ hΩb (hh.cliffordContDiffOn 2) hM
  exact ⟨u, contDiffOn_infty.2 fun m => hureg m (hh.cliffordContDiffOn m), hΔ⟩

/-- **The Dirichlet problem for Poisson's equation has at most one solution**, on a bounded open `Ω`: two functions
of class `C²` on `Ω`, continuous on `Ω̄`, with the same Laplacian in `Ω` and equal on the frontier, are equal on `Ω̄`:
each coordinate of the difference is harmonic (`harmonicAt_of_smoothLaplacian_eqOn_zero`) and vanishes on the
frontier, so vanishes by the weak maximum principle (`abs_le_of_forall_frontier_abs_le`). -/
theorem eqOn_closure_of_smoothLaplacian_eqOn {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : CliffordContDiffOn 2 u Ω) (hv : CliffordContDiffOn 2 v Ω)
    (huc : ContinuousOn (cliffordCoordinates u) (closure Ω)) (hvc : ContinuousOn (cliffordCoordinates v) (closure Ω))
    (hΔ : EqOn (smoothLaplacian u) (smoothLaplacian v) Ω) (hfr : EqOn u v (frontier Ω)) :
    EqOn u v (closure Ω) := by
  obtain ⟨w, hwdef⟩ : ∃ w : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), w = fun x => u x - v x :=
    ⟨_, rfl⟩
  have hwc : cliffordCoordinates w = cliffordCoordinates u - cliffordCoordinates v := by
    funext x; simp [hwdef, cliffordCoordinates_apply, map_sub]
  have hw2 : CliffordContDiffOn 2 w Ω := by
    unfold CliffordContDiffOn; rw [hwc]
    exact (show ContDiffOn ℝ 2 _ _ from hu).sub (show ContDiffOn ℝ 2 _ _ from hv)
  have hcd : ∀ {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}, CliffordContDiffOn 2 g Ω →
      ∀ y, 𝔢 y ∈ Ω → ContDiffAt ℝ 2 (cliffordCoordinatesL2 g) y := fun hg y hy =>
    ContDiffAt.comp y ((show ContDiffOn ℝ 2 _ _ from hg).contDiffAt (hΩ.mem_nhds hy))
      ((𝔢 : 𝔼 →L[ℝ] EuclideanPoint (n + 1)).contDiff.contDiffAt)
  have hwL2 : cliffordCoordinatesL2 w = cliffordCoordinatesL2 u - cliffordCoordinatesL2 v := by
    funext y; simp [cliffordCoordinatesL2, hwdef, cliffordCoordinates_apply, map_sub]
  have hlap : EqOn (smoothLaplacian w) 0 Ω := fun x hx => by
    have hx' := hΔ hx
    simp only [smoothLaplacian] at hx' ⊢
    have hy : 𝔢 ((𝔢).symm x) ∈ Ω := by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hx
    rw [hwL2, (hcd hu _ hy).laplacian_sub (hcd hv _ hy), (𝔈).symm.injective hx', sub_self, map_zero]
    rfl
  have hH : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 w) (𝔢 ⁻¹' Ω) := fun y hy =>
    harmonicAt_of_smoothLaplacian_eqOn_zero hw2 hΩ hlap hy
  -- the preimage of `Ω` in `ℝ^{n+1}`
  have hVo : IsOpen (𝔢 ⁻¹' Ω) := hΩ.preimage (𝔢).continuous
  have hVb : Bornology.IsBounded (𝔢 ⁻¹' Ω) := by
    rw [← ContinuousLinearEquiv.image_symm_eq_preimage]
    exact ((𝔢).symm : EuclideanPoint (n + 1) →L[ℝ] 𝔼).lipschitzWith.isBounded_image hb
  have hcl : closure (𝔢 ⁻¹' Ω) = 𝔢 ⁻¹' closure Ω := ((𝔢).toHomeomorph.preimage_closure Ω).symm
  have hfrV : frontier (𝔢 ⁻¹' Ω) = 𝔢 ⁻¹' frontier Ω := ((𝔢).toHomeomorph.preimage_frontier Ω).symm
  intro x hx
  have hzero : ∀ s, cliffordCoordinatesL2 w ((𝔢).symm x) s = 0 := fun s => by
    have hHs := hH.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) s)
    have hcont : ContinuousOn (fun y => cliffordCoordinatesL2 w y s) (closure (𝔢 ⁻¹' Ω)) := by
      rw [hcl]
      have hwcc : ContinuousOn (cliffordCoordinates w) (closure Ω) := by rw [hwc]; exact huc.sub hvc
      exact (continuous_apply s).comp_continuousOn
        (hwcc.comp (𝔢).continuous.continuousOn fun _ hy => hy)
    have hx' : (𝔢).symm x ∈ closure (𝔢 ⁻¹' Ω) := by
      rw [hcl]; show 𝔢 ((𝔢).symm x) ∈ closure Ω; rw [ContinuousLinearEquiv.apply_symm_apply]; exact hx
    have := abs_le_of_forall_frontier_abs_le hVo hVb hcont hHs (M := 0) (fun y hy => by
      rw [hfrV] at hy
      show |cliffordCoordinates w (𝔢 y) s| ≤ 0
      rw [cliffordCoordinates_apply, hwdef]
      simp only
      rw [hfr hy, sub_self, map_zero, Pi.zero_apply, abs_zero]) hx'
    exact abs_nonpos_iff.1 this
  have hw0 : w x = 0 := by
    have : cliffordCoordinates w x = 0 := funext fun s => by
      have := hzero s
      simpa [cliffordCoordinatesL2] using this
    rw [cliffordCoordinates_apply] at this
    exact (𝔈).map_eq_zero_iff.1 this
  rw [hwdef] at hw0
  exact sub_eq_zero.1 hw0

/-! ## The additive Cousin problem for a cover of the whole space -/

/-- A split `f = h₁ + h₂` of a monogenic `f` on `Ω₁ ∩ Ω₂`, with `hᵢ` smooth on `Ωᵢ`, has
`D h₁ = −D h₂` there. -/
theorem smoothDirac_eq_neg_of_add_eq {Ω₁ Ω₂ : Set (EuclideanPoint (n + 1))} (hΩ₁ : IsOpen Ω₁)
    (hΩ₂ : IsOpen Ω₂) {f h₁ h₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hs₁ : CliffordSmoothOn h₁ Ω₁) (hs₂ : CliffordSmoothOn h₂ Ω₂)
    (hsum : ∀ y ∈ Ω₁ ∩ Ω₂, h₁ y + h₂ y = f y) (hfD : EqOn (smoothDirac f) 0 (Ω₁ ∩ Ω₂)) :
    ∀ x ∈ Ω₁ ∩ Ω₂, smoothDirac h₁ x = -smoothDirac h₂ x := by
  intro x hx
  have hev : (fun y => h₁ y + h₂ y) =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem ((hΩ₁.inter hΩ₂).mem_nhds hx) hsum
  have h0 := smoothDirac_add_apply (hs₁.differentiableAt hΩ₁ hx.1) (hs₂.differentiableAt hΩ₂ hx.2)
  rw [smoothDirac_congr_of_eventuallyEq hev, hfD hx, Pi.zero_apply] at h0
  exact eq_neg_of_add_eq_zero_left h0.symm

/-- **The additive Cousin problem for two open sets, given a cutoff and a solver for `D`**:
for `f` monogenic on `Ω₁ ∩ Ω₂`, `φ` smooth on `Ω₁ ∩ Ω₂`, `0` near each point of `Ω₁ ∖ Ω₂`
and `1` near each point of `Ω₂ ∖ Ω₁`, and `D u = H` solvable in smooth functions on
`Ω₁ ∪ Ω₂`, `f = f₁ + f₂` on `Ω₁ ∩ Ω₂` with `fᵢ` monogenic on `Ωᵢ`. `h₁ = φ f` on `Ω₁` and
`h₂ = (1 − φ) f` on `Ω₂` are smooth with `h₁ + h₂ = f`, so `D h₁ = −D h₂` on the overlap;
with `D u` equal to `D h₁` on `Ω₁` and to `−D h₂` on `Ω₂`, `f₁ = h₁ − u` and `f₂ = h₂ + u`. -/
theorem exists_add_eq_of_cutoff {Ω₁ Ω₂ : Set (EuclideanPoint (n + 1))} (hΩ₁ : IsOpen Ω₁)
    (hΩ₂ : IsOpen Ω₂) {φ : EuclideanPoint (n + 1) → ℝ} (hφ : ContDiffOn ℝ ∞ φ (Ω₁ ∩ Ω₂))
    (hφ0 : ∀ x ∈ Ω₁, x ∉ Ω₂ → ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, φ y = 0)
    (hφ1 : ∀ x ∈ Ω₂, x ∉ Ω₁ → ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, φ y = 1)
    (hsolve : ∀ H : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordSmoothOn H (Ω₁ ∪ Ω₂) →
        ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          CliffordSmoothOn u (Ω₁ ∪ Ω₂) ∧ ∀ x ∈ Ω₁ ∪ Ω₂, smoothDirac u x = H x)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f (Ω₁ ∩ Ω₂)) :
    ∃ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), SmoothMonogenicOnNhd f₁ Ω₁ ∧
      SmoothMonogenicOnNhd f₂ Ω₂ ∧ ∀ x ∈ Ω₁ ∩ Ω₂, f x = f₁ x + f₂ x := by
  classical
  have hO : IsOpen (Ω₁ ∩ Ω₂) := hΩ₁.inter hΩ₂
  have hΩ : IsOpen (Ω₁ ∪ Ω₂) := hΩ₁.union hΩ₂
  obtain ⟨hfs, hfD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hO).1 hf
  -- the two pieces
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      h₁ = fun x => φ x • f x := ⟨_, rfl⟩
  obtain ⟨h₂, hh₂⟩ : ∃ h₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      h₂ = fun x => (1 - φ x) • f x := ⟨_, rfl⟩
  have hc₁ : cliffordCoordinates h₁ = fun x => φ x • cliffordCoordinates f x := by
    funext x; rw [hh₁, cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
  have hc₂ : cliffordCoordinates h₂ = fun x => (1 - φ x) • cliffordCoordinates f x := by
    funext x; rw [hh₂, cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
  have hfs' : ContDiffOn ℝ ∞ (cliffordCoordinates f) (Ω₁ ∩ Ω₂) := hfs
  have hs₁ : CliffordSmoothOn h₁ Ω₁ := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hx₂ : x ∈ Ω₂
    · refine ⟨Ω₁ ∩ Ω₂, hO, ⟨hx, hx₂⟩, ?_⟩
      rw [hc₁]
      exact (hφ.smul hfs').mono inter_subset_right
    · obtain ⟨V, hVo, hxV, hV⟩ := hφ0 x hx hx₂
      refine ⟨V, hVo, hxV,
        (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr fun y hy => ?_⟩
      rw [hc₁]; simp [hV y hy.2]
  have hs₂ : CliffordSmoothOn h₂ Ω₂ := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hx₁ : x ∈ Ω₁
    · refine ⟨Ω₁ ∩ Ω₂, hO, ⟨hx₁, hx⟩, ?_⟩
      rw [hc₂]
      exact (((contDiffOn_const (c := (1 : ℝ))).sub hφ).smul hfs').mono inter_subset_right
    · obtain ⟨V, hVo, hxV, hV⟩ := hφ1 x hx hx₁
      refine ⟨V, hVo, hxV,
        (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr fun y hy => ?_⟩
      rw [hc₂]; simp [hV y hy.2]
  -- `D h₁ = −D h₂` on the overlap
  have hDeq :=
    smoothDirac_eq_neg_of_add_eq hΩ₁ hΩ₂ hs₁ hs₂ (fun y _ => by rw [hh₁, hh₂]; module) hfD
  -- the right-hand side on `Ω₁ ∪ Ω₂`
  obtain ⟨H, hHdef⟩ : ∃ H : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      H = fun x => if x ∈ Ω₁ then CliffordAnalysis.smoothDirac h₁ x
        else -CliffordAnalysis.smoothDirac h₂ x := ⟨_, rfl⟩
  have hH₁ : EqOn H (CliffordAnalysis.smoothDirac h₁) Ω₁ := fun x hx => by
    rw [hHdef]; simp only [hx, ↓reduceIte]
  have hH₂ : EqOn H (fun x => -CliffordAnalysis.smoothDirac h₂ x) Ω₂ := fun x hx => by
    rw [hHdef]
    by_cases h : x ∈ Ω₁
    · simp only [h, ↓reduceIte]; exact hDeq x ⟨h, hx⟩
    · simp only [h, ↓reduceIte]
  have hHs : CliffordSmoothOn H (Ω₁ ∪ Ω₂) := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hx₁ : x ∈ Ω₁
    · refine ⟨Ω₁, hΩ₁, hx₁, ?_⟩
      exact ((show ContDiffOn ℝ ∞ _ _ from
        (hs₁.smoothDirac hΩ₁).congr fun y hy => (hH₁ hy).symm)).mono inter_subset_right
    · refine ⟨Ω₂, hΩ₂, hx.resolve_left hx₁, ?_⟩
      exact ((show ContDiffOn ℝ ∞ _ _ from
        (hs₂.smoothDirac hΩ₂).neg.congr fun y hy => (hH₂ hy).symm)).mono inter_subset_right
  obtain ⟨u, hus, huD⟩ := hsolve H hHs
  -- the decomposition `f₁ = h₁ − u`, `f₂ = h₂ + u`
  refine ⟨fun x => h₁ x + -u x, fun x => h₂ x + u x, ?_, ?_, fun x hx => ?_⟩
  · refine (smoothMonogenicOnNhd_iff_of_isOpen hΩ₁).2
      ⟨hs₁.add (hus.neg.mono subset_union_left), fun x hx => ?_⟩
    rw [smoothDirac_add_apply (hs₁.differentiableAt hΩ₁ hx)
      (hus.neg.differentiableAt hΩ (Or.inl hx)),
      smoothDirac_neg_apply (hus.differentiableAt hΩ (Or.inl hx)),
      huD x (Or.inl hx), hH₁ hx, Pi.zero_apply, add_neg_cancel]
  · refine (smoothMonogenicOnNhd_iff_of_isOpen hΩ₂).2
      ⟨hs₂.add (hus.mono subset_union_right), fun x hx => ?_⟩
    rw [smoothDirac_add_apply (hs₂.differentiableAt hΩ₂ hx)
      (hus.differentiableAt hΩ (Or.inr hx)), huD x (Or.inr hx), hH₂ hx, Pi.zero_apply,
      add_neg_cancel]
  · rw [hh₁, hh₂]; simp only; module

/-- **The additive Cousin problem for two open sets covering the whole space** [BDS82, 21.3,
p. 168], `n + 1 ≥ 2`: for `Ω₁ ∪ Ω₂ = ℝ^{n+1}` and `f` monogenic on `Ω₁ ∩ Ω₂`, `f = f₁ + f₂`
there with `fᵢ` monogenic on `Ωᵢ` (`exists_add_eq_of_cutoff`): a smooth `φ`, `0` near `Ω₂ᶜ`
and `1` near `Ω₁ᶜ`, by normality, and `D u = H` solved on the whole space
(`exists_smoothDirac_eq_of_cliffordSmoothOn`). -/
theorem exists_add_eq_of_union_eq_univ (hn : 2 ≤ n + 1) {Ω₁ Ω₂ : Set (EuclideanPoint (n + 1))}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hU : Ω₁ ∪ Ω₂ = univ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f (Ω₁ ∩ Ω₂)) :
    ∃ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd f₁ Ω₁ ∧ SmoothMonogenicOnNhd f₂ Ω₂ ∧
        ∀ x ∈ Ω₁ ∩ Ω₂, f x = f₁ x + f₂ x := by
  have hmem : ∀ x, x ∉ Ω₂ → x ∈ Ω₁ := fun x hx => by
    have := hU ▸ mem_univ x
    rcases this with h | h
    · exact h
    · exact absurd h hx
  -- the cutoff
  obtain ⟨U₀, hU₀o, hAU₀, hcU₀⟩ :=
    normal_exists_closure_subset hΩ₂.isClosed_compl hΩ₁ fun x hx => hmem x hx
  obtain ⟨V₀, hV₀o, hBV₀, hcV₀⟩ := normal_exists_closure_subset hΩ₁.isClosed_compl
    isClosed_closure.isOpen_compl fun x hx hxc => hx (hcU₀ hxc)
  obtain ⟨φ, hφc, -, hφs, hφ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isClosed_closure.isOpen_compl isClosed_closure hcV₀
  have hφ0 : ∀ x ∈ U₀, φ x = 0 := fun x hx =>
    Function.notMem_support.1 (by rw [hφs]; exact fun h => h (subset_closure hx))
  have hφ1' : ∀ x ∈ V₀, φ x = 1 := fun x hx => (hφ1 x).1 (subset_closure hx)
  refine exists_add_eq_of_cutoff hΩ₁ hΩ₂ hφc.contDiffOn
    (fun x _ hx₂ => ⟨U₀, hU₀o, hAU₀ hx₂, hφ0⟩) (fun x _ hx₁ => ⟨V₀, hV₀o, hBV₀ hx₁, hφ1'⟩)
    (fun H hH => ?_) hf
  rw [hU] at hH ⊢
  obtain ⟨u, hus, huD⟩ := exists_smoothDirac_eq_of_cliffordSmoothOn hn hH
  exact ⟨u, hus, fun x _ => huD x⟩

end CliffordAnalysis
