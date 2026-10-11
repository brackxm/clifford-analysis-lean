/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.Runge
import CliffordAnalysis.Harmonic.DiracSolvability

/-!
# `D f = g` on an open set

For `g` of class `C¹` on an open `Ω ⊆ ℝ^{n+1}`, `n + 1 ≥ 2`, there is `f` with `D f = g` on `Ω`, of class `C^m` on `Ω`
whenever `g` is [BDS82, 19.2, p. 161]; hence the additive Cousin problem for any two open sets [BDS82, 21.3].

* `exists_mem_compl_of_isBounded_connectedComponentIn` — the bounded holes of `{|y| ≤ R, d(y, Ωᶜ) ≥ r}` meet `Ωᶜ`.
* `exists_smoothDirac_eqOn_regular` — **`D f = g` on an open set** [BDS82, 19.2], with `f` as regular as `g`;
  `exists_smoothDirac_eqOn_of_cliffordSmoothOn` in smooth functions.
* `exists_smoothRightDirac_eqOn_regular`, `…_of_cliffordSmoothOn` — `f D = g` on an open set, by reversion;
  `exists_smoothLaplacian_eqOn_regular`, `…_of_cliffordSmoothOn` — **Poisson's equation on an open set**, `Δ` mapping the
  smooth functions on `Ω` onto themselves.
* `exists_add_eq_of_isOpen` — **the additive Cousin problem for two open sets** [BDS82, 21.3]: a function monogenic on
  `Ω₁ ∩ Ω₂` is the sum of functions monogenic on `Ω₁` and on `Ω₂`; `exists_add_eq_of_isClosed` — Poincaré's theorem
  [BDS82, 21.4].
* `exists_sub_eq_of_cocycle` — **Mittag-Leffler's theorem for an open cover** [BDS82, 21.2]: a cocycle `gᵢₖ` of
  monogenic functions is a coboundary `Gₖ − Gᵢ`, through a smooth partition of unity on `⋃ Uᵢ`;
  `exists_smoothMonogenicOnNhd_eq_add_of_discrete` — prescribed singular parts at a set without accumulation point in
  an open `Ω` [BDS82, 21.5].

## The argument

As [BDS82, 19.2] and the whole-space case (`exists_smoothDirac_eq_regular`): with the exhaustion
`Lₖ = {|y| ≤ k, d(y, Ωᶜ) ≥ 1/(k+1)}` and cutoffs `χₖ`, `1` on `Lₖ` and supported in `Ω`, the pieces
`Gₖ = (χₖ₊₁ − χₖ) g` have compact support, vanish on `Lₖ`, and sum to `g` on `Ω`. Their Teodorescu transforms `Tₖ`
solve `D Tₖ = Gₖ` and are monogenic inside `Lₖ`, so within `2^{−k}` on `Lₖ₋₁` of a function `Zₖ` monogenic off finitely
many points of `Ωᶜ`, by Runge's theorem with poles (`exists_norm_sub_lt_of_mem_connectedComponentIn`), the holes of
`Lₖ₋₁` meeting `Ωᶜ`. Then `f = ∑ₖ (Tₖ − Zₖ)` converges, on each `Lₙ` a finite sum plus a monogenic tail.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Manifold

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The bounded holes of `{|y| ≤ R, d(y, Ωᶜ) ≥ r}` meet `Ωᶜ`**, for `Ωᶜ` closed and nonempty, `R ≥ 0`, `r > 0`: a point
of a hole beyond `|y| = R` lies on an unbounded ray in the hole; otherwise it is within `r` of its nearest point of
`Ωᶜ`, and the ball of radius `r` about that point lies in the hole. -/
theorem exists_mem_compl_of_isBounded_connectedComponentIn {Ω : Set 𝔼} (hΩ : IsClosed Ωᶜ) (hne : Ωᶜ.Nonempty)
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) {a : 𝔼} (ha : a ∉ {y : 𝔼 | ‖y‖ ≤ R ∧ r ≤ infDist y Ωᶜ})
    (hb : Bornology.IsBounded (connectedComponentIn {y : 𝔼 | ‖y‖ ≤ R ∧ r ≤ infDist y Ωᶜ}ᶜ a)) :
    ∃ s ∈ Ωᶜ, s ∈ connectedComponentIn {y : 𝔼 | ‖y‖ ≤ R ∧ r ≤ infDist y Ωᶜ}ᶜ a := by
  by_cases haR : R < ‖a‖
  · exact absurd hb (not_isBounded_connectedComponentIn_of_lt_norm hR
      (fun y hy (hyL : y ∈ {y : 𝔼 | ‖y‖ ≤ R ∧ r ≤ infDist y Ωᶜ}) => (not_lt.2 hyL.1) hy) haR)
  have hd : infDist a Ωᶜ < r := by
    by_contra h
    exact ha ⟨not_lt.1 haR, not_lt.1 h⟩
  obtain ⟨q, hq, hqd⟩ := hΩ.exists_infDist_eq_dist hne a
  refine ⟨q, hq, (convex_ball q r).isPreconnected.subset_connectedComponentIn
    (F := {y : 𝔼 | ‖y‖ ≤ R ∧ r ≤ infDist y Ωᶜ}ᶜ) (mem_ball.2 (hqd ▸ hd))
    (fun y hy (hyL : y ∈ {y : 𝔼 | ‖y‖ ≤ R ∧ r ≤ infDist y Ωᶜ}) =>
      (not_le.2 ((infDist_le_dist_of_mem hq).trans_lt (mem_ball.1 hy))) hyL.2) (mem_ball_self hr)⟩

/-- **`D f = g` is solvable on an open set, with `f` as regular as `g`** [BDS82, 19.2, p. 161], `n + 1 ≥ 2`: for `g` of
class `C¹` on an open `Ω` there is `f` with `D f = g` on `Ω`, of class `C^m` on `Ω` whenever `g` is, as `∑ₖ (Tₖ − Zₖ)`
for the Teodorescu transforms `Tₖ` of the pieces of `g` cut off along an exhaustion `Lₖ` of `Ω` and functions `Zₖ`
monogenic on `Ω` within `2^{−k}` of them on `Lₖ₋₁` (`exists_norm_sub_lt_of_mem_connectedComponentIn`). -/
theorem exists_smoothDirac_eqOn_regular (hn : 2 ≤ n + 1) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordContDiffOn 1 g Ω) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ m : ℕ, CliffordContDiffOn m g Ω → CliffordContDiffOn m f Ω) ∧ ∀ x ∈ Ω, smoothDirac f x = g x := by
  classical
  have hn2 : 2 ≤ n + 1 := by omega
  rcases (Ωᶜ).eq_empty_or_nonempty with hc | hne
  · have hΩu : Ω = univ := compl_empty_iff.1 hc
    subst hΩu
    obtain ⟨f, hf, hfD⟩ := exists_smoothDirac_eq_regular hn2 hg
    exact ⟨f, hf, fun x _ => hfD x⟩
  -- the exhaustion, in `𝔼`
  obtain ⟨Ω', hΩ'def⟩ : ∃ Ω' : Set 𝔼, Ω' = 𝔢 ⁻¹' Ω := ⟨_, rfl⟩
  have hΩ'o : IsOpen Ω' := hΩ'def ▸ hΩ.preimage (𝔢).continuous
  have hne' : Ω'ᶜ.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨(𝔢).symm p, by rw [hΩ'def]; simpa using hp⟩
  have hcl : IsClosed Ω'ᶜ := hΩ'o.isClosed_compl
  obtain ⟨L', hL'def⟩ : ∃ L' : ℕ → Set 𝔼, L' = fun k : ℕ => {y : 𝔼 | ‖y‖ ≤ (k : ℝ) ∧ 1 / ((k : ℝ) + 1) ≤ infDist y Ω'ᶜ} :=
    ⟨_, rfl⟩
  obtain ⟨W', hW'def⟩ : ∃ W' : ℕ → Set 𝔼, W' = fun k : ℕ => {y : 𝔼 | ‖y‖ < (k : ℝ) ∧ 1 / ((k : ℝ) + 1) < infDist y Ω'ᶜ} :=
    ⟨_, rfl⟩
  have hL'c : ∀ k, IsCompact (L' k) := fun k => by
    rw [hL'def]
    exact Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const (continuous_infDist_pt _)))
      ((Metric.isBounded_closedBall (x := (0 : 𝔼)) (r := k)).subset fun y hy => mem_closedBall_zero_iff.2 hy.1)
  have hL'Ω : ∀ k, L' k ⊆ Ω' := fun k y hy => by
    by_contra h
    rw [hL'def] at hy
    have := hy.2
    rw [infDist_zero_of_mem h] at this
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hW'o : ∀ k, IsOpen (W' k) := fun k => by
    rw [hW'def]
    exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (continuous_infDist_pt _))
  have hW'L : ∀ k, W' k ⊆ L' k := fun k y hy => by
    rw [hW'def] at hy; rw [hL'def]; exact ⟨hy.1.le, hy.2.le⟩
  have hdiv : ∀ {i j : ℕ}, i ≤ j → 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := fun hij =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hL'W : ∀ k, L' k ⊆ W' (k + 1) := fun k y hy => by
    rw [hL'def] at hy; rw [hW'def]
    refine ⟨by push_cast; linarith [hy.1], lt_of_lt_of_le ?_ hy.2⟩
    push_cast
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hW'mono : ∀ {i j : ℕ}, i ≤ j → W' i ⊆ W' j := fun hij y hy => by
    rw [hW'def] at hy ⊢
    exact ⟨hy.1.trans_le (by exact_mod_cast hij), (hdiv hij).trans_lt hy.2⟩
  have hL'mono : ∀ {i j : ℕ}, i ≤ j → L' i ⊆ L' j := fun hij y hy => by
    rw [hL'def] at hy ⊢
    exact ⟨hy.1.trans (by exact_mod_cast hij), (hdiv hij).trans hy.2⟩
  -- in the coordinate model
  obtain ⟨Wp, hWpdef⟩ : ∃ Wp : ℕ → Set (EuclideanPoint (n + 1)), Wp = fun k => (𝔢).symm ⁻¹' W' k := ⟨_, rfl⟩
  have hWpo : ∀ k, IsOpen (Wp k) := fun k => hWpdef ▸ (hW'o k).preimage (𝔢).symm.continuous
  have hWpΩ : ∀ k, Wp k ⊆ Ω := fun k x hx => by
    rw [hWpdef] at hx
    have := hL'Ω k (hW'L k hx)
    rw [hΩ'def] at this
    simpa using this
  have hexh : ∀ x ∈ Ω, ∃ N : ℕ, 1 ≤ N ∧ x ∈ Wp N := by
    intro x hx
    have hd : 0 < infDist ((𝔢).symm x) Ω'ᶜ :=
      (hcl.notMem_iff_infDist_pos hne').1 (by rw [hΩ'def]; simpa using hx)
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hd
    refine ⟨max N₀ (⌈‖(𝔢).symm x‖⌉₊ + 1), le_max_of_le_right (by omega), ?_⟩
    rw [hWpdef, hW'def]
    refine ⟨?_, (hdiv (le_max_left _ _)).trans_lt hN₀⟩
    show ‖(𝔢).symm x‖ < ((max N₀ (⌈‖(𝔢).symm x‖⌉₊ + 1) : ℕ) : ℝ)
    have h1 := Nat.le_ceil ‖(𝔢).symm x‖
    have h2 : ((⌈‖(𝔢).symm x‖⌉₊ + 1 : ℕ) : ℝ) ≤ (max N₀ (⌈‖(𝔢).symm x‖⌉₊ + 1) : ℕ) := by
      exact_mod_cast le_max_right _ _
    push_cast at h2 ⊢
    linarith
  -- the cutoffs
  have hcut : ∀ k : ℕ, ∃ φ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Ω ∧ ∀ y ∈ L' (k + 1), φ (𝔢 y) = 1 := by
    intro k
    obtain ⟨δ, hδ, -, φ, hφc, hφcpt, hφU, -, hφK⟩ := exists_contDiff_cutoff ((hL'c (k + 1)).image (𝔢).continuous)
      hΩ (image_subset_iff.2 fun y hy => by have := hL'Ω (k + 1) hy; rw [hΩ'def] at this; exact this)
    exact ⟨φ, hφc, hφcpt, hφU, fun y hy => hφK _ (self_subset_thickening hδ _ ⟨y, hy, rfl⟩)⟩
  choose φ hφc hφs hφU hφ1 using hcut
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℕ → EuclideanPoint (n + 1) → ℝ, χ = fun k => if k = 0 then 0 else φ (k - 1) :=
    ⟨_, rfl⟩
  have hχ0 : χ 0 = 0 := by rw [hχdef]; simp
  have hχs : ∀ k, χ (k + 1) = φ k := fun k => by rw [hχdef]; simp
  have hχc : ∀ k, ContDiff ℝ ∞ (χ k) := fun k => by
    cases k with
    | zero => rw [hχ0]; exact contDiff_const
    | succ k => rw [hχs]; exact hφc k
  have hχcs : ∀ k, HasCompactSupport (χ k) := fun k => by
    cases k with
    | zero => rw [hχ0]; exact HasCompactSupport.zero
    | succ k => rw [hχs]; exact hφs k
  have hχU : ∀ k, tsupport (χ k) ⊆ Ω := fun k => by
    cases k with
    | zero => rw [hχ0, tsupport_zero]; exact empty_subset _
    | succ k => rw [hχs]; exact hφU k
  have hχ1 : ∀ (k : ℕ), 1 ≤ k → ∀ y ∈ L' k, χ k (𝔢 y) = 1 := fun k hk y hy => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hχs]; exact hφ1 j y hy
  -- the pieces
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      G = fun k x => (χ (k + 1) x - χ k x) • g x := ⟨_, rfl⟩
  have hGc : ∀ m : ℕ, CliffordContDiffOn m g Ω → ∀ k, CliffordContDiffOn m (G k) univ := fun m hgm k => by
    rw [hGdef]
    exact (contDiff_cliffordCoordinates_smul_of_tsupport_subset ((hχc (k + 1)).sub (hχc k)) hΩ
      ((tsupport_sub _ _).trans (union_subset (hχU (k + 1)) (hχU k))) hgm).contDiffOn
  have hGc1 : ∀ k, CliffordContDiffOn 1 (G k) univ := hGc 1 hg
  have hGs : ∀ k, HasCompactSupport (G k) := fun k => by
    refine ((hχcs (k + 1)).sub (hχcs k)).mono fun x hx => ?_
    simp only [Function.mem_support, hGdef, Pi.sub_apply] at hx ⊢
    exact fun h => hx (by rw [h, zero_smul])
  have hGD0 : ∀ (k : ℕ), 1 ≤ k → ∀ y ∈ L' k, G k (𝔢 y) = 0 := fun k hk y hy => by
    rw [hGdef]
    simp only
    rw [hχ1 (k + 1) (by omega) y (hL'mono (Nat.le_succ k) hy), hχ1 k hk y hy, sub_self, zero_smul]
  have hGsum : ∀ N x, ∑ k ∈ Finset.range N, G k x = χ N x • g x := fun N x => by
    rw [hGdef]
    simp only
    rw [← Finset.sum_smul, Finset.sum_range_sub (fun k => χ k x), hχ0, Pi.zero_apply, sub_zero]
  -- their Teodorescu transforms
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      T = fun k x => (𝔈).symm (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * G k (x - t)) t) :=
    ⟨_, rfl⟩
  have hTc : ∀ m : ℕ, CliffordContDiffOn m g Ω → ∀ k, CliffordContDiffOn m (T k) univ := fun m hgm k => by
    rw [hTdef]; exact cliffordContDiffOn_teodorescu (hGc m hgm k) (hGs k)
  have hTc1 : ∀ k, CliffordContDiffOn 1 (T k) univ := fun k => by
    rw [hTdef]; exact (smoothDirac_teodorescu (hGc1 k) (hGs k)).1
  have hTD : ∀ k x, smoothDirac (T k) x = G k x := fun k => by
    rw [hTdef]; exact (smoothDirac_teodorescu (hGc1 k) (hGs k)).2
  have hTW : ∀ k : ℕ, 1 ≤ k → EqOn (smoothDirac (T k)) 0 (Wp k) := fun k hk x hx => by
    rw [hTD]
    have hx' : (𝔢).symm x ∈ L' k := hW'L k (by rw [hWpdef] at hx; exact hx)
    have := hGD0 k hk _ hx'
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    exact this
  have hTm : ∀ k : ℕ, 1 ≤ k → CliffordSmoothOn (T k) (Wp k) := fun k hk =>
    ((smoothMonogenicOnNhd_iff_of_isOpen (hWpo k)).1 (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn2 (hWpo k)
      ((hTc1 k).mono (subset_univ _)) (hTW k hk))).1
  -- the corrections, monogenic on `Ω`
  have happrox : ∀ k : ℕ, ∃ Z : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordSmoothOn Z Ω ∧ EqOn (smoothDirac Z) 0 Ω ∧ (2 ≤ k → ∀ y ∈ L' (k - 1),
        ‖cliffordCoordinatesL2 (T k) y - cliffordCoordinatesL2 Z y‖ ≤ (1 / 2) ^ k) := by
    intro k
    by_cases hk : 2 ≤ k
    · have hKU : L' (k - 1) ⊆ 𝔢 ⁻¹' Wp k := fun y hy => by
        have := hL'W (k - 1) hy
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
        rw [mem_preimage, hWpdef]
        simpa using this
      have hS : ∀ a ∉ L' (k - 1), Bornology.IsBounded (connectedComponentIn (L' (k - 1))ᶜ a) →
          ∃ s ∈ Ω'ᶜ, s ∈ connectedComponentIn (L' (k - 1))ᶜ a := fun a ha hb => by
        rw [hL'def] at ha hb ⊢
        exact exists_mem_compl_of_isBounded_connectedComponentIn hcl hne' (Nat.cast_nonneg _) (by positivity) ha hb
      obtain ⟨Tset, hTS, Z, hZ1, hZD, hZb⟩ := exists_norm_sub_lt_of_mem_connectedComponentIn hn (hL'c (k - 1)) hS
        (hWpo k) hKU ((hTc1 k).mono (subset_univ _)) (hTW k (by omega)) (ε := (1 / 2) ^ k) (by positivity)
      have hUo : IsOpen (𝔢 '' (Tset : Set 𝔼))ᶜ := ((Tset.finite_toSet.image _).isClosed).isOpen_compl
      have hΩU : Ω ⊆ (𝔢 '' (Tset : Set 𝔼))ᶜ := by
        rintro x hx ⟨t, ht, rfl⟩
        have := hTS ht
        rw [hΩ'def] at this
        exact this hx
      obtain ⟨hZs, hZD'⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hUo).1
        (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn2 hUo hZ1 hZD)
      exact ⟨Z, hZs.mono hΩU, hZD'.mono hΩU, fun _ y hy => (hZb y hy).le⟩
    · refine ⟨fun _ => 0, ?_, fun x _ => by simp [show (fun _ : EuclideanPoint (n + 1) =>
        (0 : EuclideanCliffordAlgebra (n + 1))) = 0 from rfl], fun h => absurd h hk⟩
      unfold CliffordSmoothOn
      have : cliffordCoordinates (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra (n + 1))) = 0 := by
        funext x; simp [cliffordCoordinates_apply]
      rw [this]
      exact contDiffOn_const
  choose Z hZs hZD hZb using happrox
  -- the corrected transforms
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      H = fun k x => T k x + -Z k x := ⟨_, rfl⟩
  have hHcoord : ∀ k x, cliffordCoordinates (H k) x = cliffordCoordinates (T k) x - cliffordCoordinates (Z k) x :=
    fun k x => by rw [hHdef]; simp [cliffordCoordinates_apply, sub_eq_add_neg]
  have hZneg : ∀ k (m : ℕ), CliffordContDiffOn m (fun x => -Z k x) Ω := fun k m => by
    unfold CliffordContDiffOn
    rw [show cliffordCoordinates (fun x => -Z k x) = -cliffordCoordinates (Z k) by
      funext y; simp [cliffordCoordinates_apply]]
    exact (show ContDiffOn ℝ m _ _ from (hZs k).cliffordContDiffOn m).neg
  have hHc : ∀ m : ℕ, CliffordContDiffOn m g Ω → ∀ k, CliffordContDiffOn m (H k) Ω := fun m hgm k => by
    unfold CliffordContDiffOn
    rw [hHdef, cliffordCoordinates_add]
    exact ((show ContDiffOn ℝ m _ univ from hTc m hgm k).mono (subset_univ _)).add (hZneg k m)
  have hHc1 : ∀ k, CliffordContDiffOn 1 (H k) Ω := hHc 1 hg
  have hHD : ∀ k, ∀ x ∈ Ω, smoothDirac (H k) x = G k x := fun k x hx => by
    rw [hHdef]
    simp only
    rw [smoothDirac_add_apply
      (CliffordContDiffOn.differentiableAt (hTc1 k) isOpen_univ (mem_univ x))
      (CliffordContDiffOn.differentiableAt (hZneg k 1) hΩ hx), hTD,
      smoothDirac_neg_apply ((hZs k).differentiableAt hΩ hx), hZD k hx]
    simp
  have hHm : ∀ k : ℕ, 1 ≤ k → CliffordContDiffOn 2 (H k) (Wp k) ∧ EqOn (smoothDirac (H k)) 0 (Wp k) :=
    fun k hk => by
      refine ⟨?_, fun x hx => ?_⟩
      · unfold CliffordContDiffOn
        rw [hHdef, cliffordCoordinates_add]
        exact (show ContDiffOn ℝ 2 _ _ from (hTm k hk).cliffordContDiffOn 2).add ((hZneg k 2).mono (hWpΩ k))
      · rw [hHD k x (hWpΩ k hx)]
        have hx' : (𝔢).symm x ∈ L' k := hW'L k (by rw [hWpdef] at hx; exact hx)
        have := hGD0 k hk _ hx'
        rw [ContinuousLinearEquiv.apply_symm_apply] at this
        exact this
  have hHb : ∀ k : ℕ, 2 ≤ k → ∀ x, (𝔢).symm x ∈ L' (k - 1) → ‖cliffordCoordinates (H k) x‖ ≤ (1 / 2) ^ k :=
    fun k hk x hx => by
      have := hZb k hk _ hx
      simp only [cliffordCoordinatesL2, ContinuousLinearEquiv.apply_symm_apply] at this
      rw [hHcoord]
      exact this
  -- the solution
  obtain ⟨f, hfdef⟩ : ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      f = fun x => (𝔈).symm (∑' k, cliffordCoordinates (H k) x) := ⟨_, rfl⟩
  -- on `Wp N`, a finite sum plus a monogenic tail
  have hloc : ∀ N : ℕ, 1 ≤ N → ∃ A B : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ m : ℕ, CliffordContDiffOn m g Ω → CliffordContDiffOn m A Ω) ∧
      (∀ x ∈ Wp N, smoothDirac A x = g x) ∧
      CliffordSmoothOn B (Wp N) ∧ EqOn (smoothDirac B) 0 (Wp N) ∧ ∀ x ∈ Wp N, f x = A x + B x := by
    intro N hN
    obtain ⟨F, hFdef⟩ : ∃ F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        F = fun k x => if N + 2 ≤ k then H k x else 0 := ⟨_, rfl⟩
    have hFcoord : ∀ k x, cliffordCoordinates (F k) x =
        if N + 2 ≤ k then cliffordCoordinates (H k) x else 0 := fun k x => by
      by_cases hk : N + 2 ≤ k <;> simp [hFdef, hk, cliffordCoordinates_apply]
    have hFb : ∀ k, ∀ x ∈ Wp N, ‖cliffordCoordinates (F k) x‖ ≤ (1 / 2) ^ k := fun k x hx => by
      rw [hFcoord]
      by_cases hk : N + 2 ≤ k
      · simp only [hk, ↓reduceIte]
        refine hHb k (by omega) x (hW'L (k - 1) (hW'mono (by omega : N ≤ k - 1) ?_))
        rw [hWpdef] at hx; exact hx
      · simp only [hk, ↓reduceIte, norm_zero]; positivity
    have hFm : ∀ k, CliffordContDiffOn 2 (F k) (Wp N) ∧ EqOn (smoothDirac (F k)) 0 (Wp N) := fun k => by
      by_cases hk : N + 2 ≤ k
      · have hsub : Wp N ⊆ Wp k := fun x hx => by
          rw [hWpdef] at hx ⊢; exact hW'mono (by omega) hx
        simp only [hFdef, hk, ↓reduceIte]
        exact ⟨(hHm k (by omega)).1.mono hsub, (hHm k (by omega)).2.mono hsub⟩
      · simp only [hFdef, hk, ↓reduceIte]
        refine ⟨(contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr fun x _ => by
          simp [cliffordCoordinates_apply], fun x _ => ?_⟩
        simp [smoothDirac, smoothPartial_const]
    obtain ⟨hBc2, hBD⟩ := monogenicOn_tsum hn2 (hWpo N) hFm
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hFb
    have hBc := ((smoothMonogenicOnNhd_iff_of_isOpen (hWpo N)).1
      (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn2 (hWpo N)
        ((show ContDiffOn ℝ 2 _ _ from hBc2).of_le (by norm_num)) hBD)).1
    refine ⟨fun x => ∑ k ∈ Finset.range (N + 2), H k x, fun x => (𝔈).symm (∑' k, cliffordCoordinates (F k) x),
      fun m hgm => ?_, fun x hx => ?_, hBc, hBD, fun x hx => ?_⟩
    · unfold CliffordContDiffOn
      rw [cliffordCoordinates_finset_sum]
      have := ContDiffOn.sum (s := Finset.range (N + 2)) fun k _ => (show ContDiffOn ℝ m _ Ω from hHc m hgm k)
      convert this using 1
      funext y
      simp only [Finset.sum_apply]
    · rw [smoothDirac_finset_sum_apply _ hΩ (fun k _ => hHc1 k) (hWpΩ N hx)]
      rw [Finset.sum_congr rfl fun k _ => hHD k x (hWpΩ N hx), hGsum]
      have hx' : (𝔢).symm x ∈ L' (N + 2) := hW'L (N + 2) (hW'mono (i := N) (j := N + 2) (by omega) (by rw [hWpdef] at hx; exact hx))
      have := hχ1 (N + 2) (by omega) _ hx'
      rw [ContinuousLinearEquiv.apply_symm_apply] at this
      rw [this, one_smul]
    · have hsum : Summable fun k => cliffordCoordinates (F k) x :=
        Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun k => hFb k x hx
      have hsplit : ∀ k, cliffordCoordinates (H k) x =
          (if k < N + 2 then cliffordCoordinates (H k) x else 0) + cliffordCoordinates (F k) x := fun k => by
        rw [hFcoord]
        by_cases hk : k < N + 2
        · simp [hk, show ¬ N + 2 ≤ k by omega]
        · simp [hk, show N + 2 ≤ k by omega]
      apply (𝔈).injective
      rw [hfdef]
      simp only [LinearEquiv.apply_symm_apply, map_add]
      have hfin : Summable fun k => if k < N + 2 then cliffordCoordinates (H k) x else 0 :=
        summable_of_ne_finset_zero (s := Finset.range (N + 2)) fun k hk => by
          rw [Finset.mem_range] at hk; simp [hk]
      rw [tsum_congr hsplit, hfin.tsum_add hsum, tsum_eq_sum (s := Finset.range (N + 2)) fun k hk => by
        rw [Finset.mem_range] at hk; simp [hk]]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp [hk, cliffordCoordinates_apply]
  refine ⟨f, fun m hgm => ?_, fun x hx => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    obtain ⟨N, hN, hxN⟩ := hexh x hx
    obtain ⟨A, B, hAc, -, hBc, -, hfAB⟩ := hloc N hN
    refine ⟨_, hWpo N, hxN, ?_⟩
    have hAB : ContDiffOn ℝ m (cliffordCoordinates fun y => A y + B y) (Wp N) := by
      rw [cliffordCoordinates_add]
      exact ((show ContDiffOn ℝ m _ Ω from hAc m hgm).mono (hWpΩ N)).add
        (show ContDiffOn ℝ m _ _ from hBc.cliffordContDiffOn m)
    refine (hAB.mono inter_subset_right).congr fun y hy => ?_
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hfAB y hy.2]
  · obtain ⟨N, hN, hxN⟩ := hexh x hx
    obtain ⟨A, B, hAc, hAD, hBc, hBD, hfAB⟩ := hloc N hN
    have hev : f =ᶠ[𝓝 x] fun y => A y + B y :=
      Filter.eventually_of_mem ((hWpo N).mem_nhds hxN) fun y hy => hfAB y hy
    have hdB : DifferentiableAt ℝ (cliffordCoordinates B) x :=
      hBc.differentiableAt (hWpo N) hxN
    rw [smoothDirac_congr_of_eventuallyEq hev,
      smoothDirac_add_apply (CliffordContDiffOn.differentiableAt (hAc 1 hg) hΩ hx) hdB, hAD x hxN,
      hBD hxN]
    simp

/-- **`D f = g` is solvable in smooth functions on an open set** [BDS82, 19.2, p. 161], `n + 1 ≥ 2`: `D` maps the
smooth functions on `Ω` onto themselves (`exists_smoothDirac_eqOn_regular`). -/
theorem exists_smoothDirac_eqOn_of_cliffordSmoothOn (hn : 2 ≤ n + 1) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordSmoothOn g Ω) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordSmoothOn f Ω ∧
      ∀ x ∈ Ω, smoothDirac f x = g x := by
  obtain ⟨f, hf, hfD⟩ := exists_smoothDirac_eqOn_regular hn hΩ (hg.cliffordContDiffOn 1)
  exact ⟨f, contDiffOn_infty.2 fun m => hf m (hg.cliffordContDiffOn m), hfD⟩

/-- **`f D = g` is solvable on an open set, with `f` as regular as `g`** [BDS82, 19.2], `n + 1 ≥ 2`: by reversion from
`exists_smoothDirac_eqOn_regular`, `f D = (D f̃)~`. -/
theorem exists_smoothRightDirac_eqOn_regular (hn : 2 ≤ n + 1) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordContDiffOn 1 g Ω) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ m : ℕ, CliffordContDiffOn m g Ω → CliffordContDiffOn m f Ω) ∧ ∀ x ∈ Ω, smoothRightDirac f x = g x := by
  have hrev : ∀ {m : ℕ} {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)},
      CliffordContDiffOn m h Ω → CliffordContDiffOn m (smoothReverse h) Ω := fun {m} {h} hh => by
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv (n + 1)).contDiff.comp_contDiffOn hh
  obtain ⟨f, hfreg, hfD⟩ := exists_smoothDirac_eqOn_regular hn hΩ (hrev hg)
  refine ⟨smoothReverse f, fun m hgm => ?_, fun x hx => ?_⟩
  · exact hrev (hfreg m (hrev hgm))
  have hd : DifferentiableAt ℝ (cliffordCoordinates (smoothReverse f)) x :=
    CliffordContDiffOn.differentiableAt (hrev (hfreg 1 (hrev hg))) hΩ hx
  rw [smoothRightDirac_apply_eq_reverse hd, smoothReverse_smoothReverse, hfD x hx]
  exact CliffordAlgebra.reverse_reverse _

/-- **`f D = g` is solvable in smooth functions on an open set** [BDS82, 19.2], `n + 1 ≥ 2`: the right Dirac operator
maps the smooth functions on `Ω` onto themselves (`exists_smoothRightDirac_eqOn_regular`). -/
theorem exists_smoothRightDirac_eqOn_of_cliffordSmoothOn (hn : 2 ≤ n + 1) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordSmoothOn g Ω) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordSmoothOn f Ω ∧
      ∀ x ∈ Ω, smoothRightDirac f x = g x := by
  obtain ⟨f, hf, hfD⟩ := exists_smoothRightDirac_eqOn_regular hn hΩ (hg.cliffordContDiffOn 1)
  exact ⟨f, contDiffOn_infty.2 fun m => hf m (hg.cliffordContDiffOn m), hfD⟩

/-- **Poisson's equation is solvable on an open set**, `n + 1 ≥ 2`: for `h` of class `C²` on an open `Ω` there is `u`
with `Δ u = h` on `Ω`, of class `C^m` on `Ω` whenever `h` is, `m ≥ 2`: `D f = −h` and `D u = f` on `Ω`
(`exists_smoothDirac_eqOn_regular`), and `D² = −Δ` on `Ω` (`CliffordContDiffOn.smoothDirac_smoothDirac_eqOn`). -/
theorem exists_smoothLaplacian_eqOn_regular (hn : 2 ≤ n + 1) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hh : CliffordContDiffOn 2 h Ω) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ m : ℕ, CliffordContDiffOn m h Ω → CliffordContDiffOn m u Ω) ∧ CliffordContDiffOn 2 u Ω ∧
        EqOn (smoothLaplacian u) h Ω := by
  have hneg : ∀ {m : ℕ}, CliffordContDiffOn m h Ω → CliffordContDiffOn m (fun x => -h x) Ω := fun {m} hm => by
    unfold CliffordContDiffOn
    have : cliffordCoordinates (fun x => -h x) = -cliffordCoordinates h := by
      funext x; simp [cliffordCoordinates_apply]
    rw [this]; exact (show ContDiffOn ℝ m _ Ω from hm).neg
  have hh1 : CliffordContDiffOn 1 h Ω := (show ContDiffOn ℝ 2 _ Ω from hh).of_le (by norm_num)
  obtain ⟨f, hfreg, hfD⟩ := exists_smoothDirac_eqOn_regular hn hΩ (hneg hh1)
  obtain ⟨u, hureg, huD⟩ := exists_smoothDirac_eqOn_regular hn hΩ (hfreg 1 (hneg hh1))
  have hu2 : CliffordContDiffOn 2 u Ω := hureg 2 (hfreg 2 (hneg hh))
  refine ⟨u, fun m hm => hureg m (hfreg m (hneg hm)), hu2, fun x hx => ?_⟩
  have hsq := hu2.smoothDirac_smoothDirac_eqOn hΩ hx
  have hev : smoothDirac u =ᶠ[𝓝 x] f := Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => huD y hy
  rw [smoothDirac_congr_of_eventuallyEq hev, hfD x hx, Pi.neg_apply] at hsq
  exact neg_inj.1 hsq.symm

/-- **Poisson's equation is solvable in smooth functions on an open set**, `n + 1 ≥ 2`: `Δ` maps the smooth functions
on `Ω` onto themselves (`exists_smoothLaplacian_eqOn_regular`). -/
theorem exists_smoothLaplacian_eqOn_of_cliffordSmoothOn (hn : 2 ≤ n + 1) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hh : CliffordSmoothOn h Ω) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordSmoothOn u Ω ∧
      EqOn (smoothLaplacian u) h Ω := by
  obtain ⟨u, hu, -, huD⟩ := exists_smoothLaplacian_eqOn_regular hn hΩ (hh.cliffordContDiffOn 2)
  exact ⟨u, contDiffOn_infty.2 fun m => hu m (hh.cliffordContDiffOn m), huD⟩

/-! ## The additive Cousin problem for two open sets -/

/-- **The additive Cousin problem for two open sets** [BDS82, 21.3, p. 168], `n + 1 ≥ 2`: for `Ω₁`, `Ω₂` open and `f`
monogenic on `Ω₁ ∩ Ω₂`, `f = f₁ + f₂` there with `fᵢ` monogenic on `Ωᵢ`. As for `Ω₁ ∪ Ω₂ = ℝ^{n+1}`
(`exists_add_eq_of_union_eq_univ`), with `D u = g` solved on `Ω₁ ∪ Ω₂` (`exists_smoothDirac_eqOn_of_cliffordSmoothOn`)
and the cutoff `φ = u₁/(u₁ + u₂)`, `uᵢ` smooth with supports `{θ > 1/3}` and `{θ < 2/3}` in `Ω₁ ∪ Ω₂`,
`θ = d(·, Ω₁ ∖ Ω₂)/(d(·, Ω₁ ∖ Ω₂) + d(·, Ω₂ ∖ Ω₁))`: `φ` is `0` near `Ω₁ ∖ Ω₂` and `1` near `Ω₂ ∖ Ω₁`. -/
theorem exists_add_eq_of_isOpen (hn : 2 ≤ n + 1) {Ω₁ Ω₂ : Set (EuclideanPoint (n + 1))} (hΩ₁ : IsOpen Ω₁)
    (hΩ₂ : IsOpen Ω₂) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f (Ω₁ ∩ Ω₂)) :
    ∃ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), SmoothMonogenicOnNhd f₁ Ω₁ ∧
      SmoothMonogenicOnNhd f₂ Ω₂ ∧ ∀ x ∈ Ω₁ ∩ Ω₂, f x = f₁ x + f₂ x := by
  classical
  have hzero : ∀ {U : Set (EuclideanPoint (n + 1))}, IsOpen U →
      SmoothMonogenicOnNhd (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra (n + 1))) U :=
    fun hU => (smoothMonogenicOnNhd_iff_of_isOpen hU).2 ⟨by
      rw [cliffordSmoothOn_iff, show cliffordCoordinates (fun _ : EuclideanPoint (n + 1) =>
        (0 : EuclideanCliffordAlgebra (n + 1))) = fun _ => 0 by funext x; simp [cliffordCoordinates_apply]]
      exact contDiffOn_const, fun x _ => by simp [show (fun _ : EuclideanPoint (n + 1) =>
        (0 : EuclideanCliffordAlgebra (n + 1))) = 0 from rfl]⟩
  by_cases h₁₂ : Ω₁ ⊆ Ω₂
  · exact ⟨f, fun _ => 0, by rwa [inter_eq_left.2 h₁₂] at hf, hzero hΩ₂, fun x _ => by simp⟩
  by_cases h₂₁ : Ω₂ ⊆ Ω₁
  · exact ⟨fun _ => 0, f, hzero hΩ₁, by rwa [inter_eq_right.2 h₂₁] at hf, fun x _ => by simp⟩
  have hO : IsOpen (Ω₁ ∩ Ω₂) := hΩ₁.inter hΩ₂
  have hΩ : IsOpen (Ω₁ ∪ Ω₂) := hΩ₁.union hΩ₂
  obtain ⟨hfs, hfD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hO).1 hf
  -- the separating function `θ`
  obtain ⟨A, hAdef⟩ : ∃ A : Set (EuclideanPoint (n + 1)), A = Ω₁ \ Ω₂ := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Set (EuclideanPoint (n + 1)), B = Ω₂ \ Ω₁ := ⟨_, rfl⟩
  have hAne : A.Nonempty := by
    rw [hAdef]; exact (not_subset.1 h₁₂).imp fun x hx => ⟨hx.1, hx.2⟩
  have hBne : B.Nonempty := by
    rw [hBdef]; exact (not_subset.1 h₂₁).imp fun x hx => ⟨hx.1, hx.2⟩
  have hAc : closure A ⊆ Ω₂ᶜ := closure_minimal (fun y hy => by rw [hAdef] at hy; exact hy.2) hΩ₂.isClosed_compl
  have hBc : closure B ⊆ Ω₁ᶜ := closure_minimal (fun y hy => by rw [hBdef] at hy; exact hy.2) hΩ₁.isClosed_compl
  have hdA : ∀ x ∈ Ω₂, 0 < infDist x A := fun x hx => (infDist_pos_iff_notMem_closure hAne).1 fun h => hAc h hx
  have hdB : ∀ x ∈ Ω₁, 0 < infDist x B := fun x hx => (infDist_pos_iff_notMem_closure hBne).1 fun h => hBc h hx
  have hden : ∀ x ∈ Ω₁ ∪ Ω₂, infDist x A + infDist x B ≠ 0 := fun x hx => by
    rcases hx with hx | hx
    · exact (add_pos_of_nonneg_of_pos infDist_nonneg (hdB x hx)).ne'
    · exact (add_pos_of_pos_of_nonneg (hdA x hx) infDist_nonneg).ne'
  obtain ⟨θ, hθdef⟩ : ∃ θ : EuclideanPoint (n + 1) → ℝ, θ = fun x => infDist x A / (infDist x A + infDist x B) :=
    ⟨_, rfl⟩
  have hθc : ContinuousOn θ (Ω₁ ∪ Ω₂) := by
    rw [hθdef]
    exact (continuous_infDist_pt A).continuousOn.div
      ((continuous_infDist_pt A).add (continuous_infDist_pt B)).continuousOn hden
  have hθA : ∀ x ∈ A, θ x = 0 := fun x hx => by rw [hθdef]; simp [infDist_zero_of_mem hx]
  have hθB : ∀ x ∈ B, θ x = 1 := fun x hx => by
    have hxΩ : x ∈ Ω₂ := by rw [hBdef] at hx; exact hx.1
    rw [hθdef]; simp only [infDist_zero_of_mem hx, add_zero]
    exact div_self (hdA x hxΩ).ne'
  -- the cutoff
  obtain ⟨U₁, hU₁def⟩ : ∃ U₁ : Set (EuclideanPoint (n + 1)), U₁ = (Ω₁ ∪ Ω₂) ∩ θ ⁻¹' Ioi (1 / 3) := ⟨_, rfl⟩
  obtain ⟨U₂, hU₂def⟩ : ∃ U₂ : Set (EuclideanPoint (n + 1)), U₂ = (Ω₁ ∪ Ω₂) ∩ θ ⁻¹' Iio (2 / 3) := ⟨_, rfl⟩
  have hU₁o : IsOpen U₁ := hU₁def ▸ hθc.isOpen_inter_preimage hΩ isOpen_Ioi
  have hU₂o : IsOpen U₂ := hU₂def ▸ hθc.isOpen_inter_preimage hΩ isOpen_Iio
  obtain ⟨u₁, hu₁s, hu₁c, hu₁r⟩ := hU₁o.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  obtain ⟨u₂, hu₂s, hu₂c, hu₂r⟩ := hU₂o.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hu₁0 : ∀ x, 0 ≤ u₁ x := fun x => (hu₁r ⟨x, rfl⟩).1
  have hu₂0 : ∀ x, 0 ≤ u₂ x := fun x => (hu₂r ⟨x, rfl⟩).1
  have hpos : ∀ x ∈ Ω₁ ∪ Ω₂, 0 < u₁ x + u₂ x := fun x hx => by
    by_cases h : 1 / 3 < θ x
    · have : u₁ x ≠ 0 := by
        rw [← Function.mem_support, hu₁s, hU₁def]; exact ⟨hx, h⟩
      exact add_pos_of_pos_of_nonneg ((hu₁0 x).lt_of_ne' this) (hu₂0 x)
    · have : u₂ x ≠ 0 := by
        rw [← Function.mem_support, hu₂s, hU₂def]; exact ⟨hx, show θ x < 2 / 3 by linarith [not_lt.1 h]⟩
      exact add_pos_of_nonneg_of_pos (hu₁0 x) ((hu₂0 x).lt_of_ne' this)
  obtain ⟨φ, hφdef⟩ : ∃ φ : EuclideanPoint (n + 1) → ℝ, φ = fun x => u₁ x / (u₁ x + u₂ x) := ⟨_, rfl⟩
  have hφc : ContDiffOn ℝ ∞ φ (Ω₁ ∪ Ω₂) := by
    rw [hφdef]
    exact hu₁c.contDiffOn.div (hu₁c.add hu₂c).contDiffOn fun x hx => (hpos x hx).ne'
  have hφ0 : ∀ x ∈ (Ω₁ ∪ Ω₂) ∩ θ ⁻¹' Iio (1 / 3), φ x = 0 := fun x hx => by
    have : u₁ x = 0 := Function.notMem_support.1 (by
      rw [hu₁s, hU₁def]
      exact fun h => (not_lt.2 (le_of_lt (show θ x < 1 / 3 from hx.2))) (show 1 / 3 < θ x from h.2))
    rw [hφdef]; simp [this]
  have hφ1 : ∀ x ∈ (Ω₁ ∪ Ω₂) ∩ θ ⁻¹' Ioi (2 / 3), φ x = 1 := fun x hx => by
    have : u₂ x = 0 := Function.notMem_support.1 (by
      rw [hu₂s, hU₂def]
      exact fun h => (not_lt.2 (le_of_lt (show 2 / 3 < θ x from hx.2))) (show θ x < 2 / 3 from h.2))
    have h := hpos x hx.1
    rw [this, add_zero] at h
    rw [hφdef]; simp only [this, add_zero]
    exact div_self h.ne'
  have hV₁ : IsOpen ((Ω₁ ∪ Ω₂) ∩ θ ⁻¹' Iio (1 / 3)) := hθc.isOpen_inter_preimage hΩ isOpen_Iio
  have hV₂ : IsOpen ((Ω₁ ∪ Ω₂) ∩ θ ⁻¹' Ioi (2 / 3)) := hθc.isOpen_inter_preimage hΩ isOpen_Ioi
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
      exact ((hφc.mono fun y hy => Or.inl hy.1).smul hfs').mono inter_subset_right
    · refine ⟨_, hV₁, ⟨Or.inl hx, show θ x < 1 / 3 by
        rw [hθA x (by rw [hAdef]; exact ⟨hx, hx₂⟩)]; norm_num⟩,
        (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr fun y hy => ?_⟩
      rw [hc₁]; simp [hφ0 y hy.2]
  have hs₂ : CliffordSmoothOn h₂ Ω₂ := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hx₁ : x ∈ Ω₁
    · refine ⟨Ω₁ ∩ Ω₂, hO, ⟨hx₁, hx⟩, ?_⟩
      rw [hc₂]
      exact ((((contDiffOn_const (c := (1 : ℝ))).sub (hφc.mono fun y hy => Or.inl hy.1)).smul hfs')).mono
        inter_subset_right
    · refine ⟨_, hV₂, ⟨Or.inr hx, show 2 / 3 < θ x by
        rw [hθB x (by rw [hBdef]; exact ⟨hx, hx₁⟩)]; norm_num⟩,
        (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr fun y hy => ?_⟩
      rw [hc₂]; simp [hφ1 y hy.2]
  -- `D h₁ = −D h₂` on the overlap
  have hDeq :=
    smoothDirac_eq_neg_of_add_eq hΩ₁ hΩ₂ hs₁ hs₂ (fun y _ => by rw [hh₁, hh₂]; module) hfD
  -- the right-hand side on `Ω₁ ∪ Ω₂`
  obtain ⟨H, hHdef⟩ : ∃ H : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      H = fun x => if x ∈ Ω₁ then CliffordAnalysis.smoothDirac h₁ x else -CliffordAnalysis.smoothDirac h₂ x :=
    ⟨_, rfl⟩
  have hH₁ : EqOn H (CliffordAnalysis.smoothDirac h₁) Ω₁ := fun x hx => by rw [hHdef]; simp only [hx, ↓reduceIte]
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
      exact ((show ContDiffOn ℝ ∞ _ _ from (hs₁.smoothDirac hΩ₁).congr fun y hy => (hH₁ hy).symm)).mono
        inter_subset_right
    · refine ⟨Ω₂, hΩ₂, hx.resolve_left hx₁, ?_⟩
      exact ((show ContDiffOn ℝ ∞ _ _ from (hs₂.smoothDirac hΩ₂).neg.congr fun y hy => (hH₂ hy).symm)).mono
        inter_subset_right
  obtain ⟨u, hus, huD⟩ := exists_smoothDirac_eqOn_of_cliffordSmoothOn hn hΩ hHs
  -- the decomposition `f₁ = h₁ − u`, `f₂ = h₂ + u`
  refine ⟨fun x => h₁ x + -u x, fun x => h₂ x + u x, ?_, ?_, fun x hx => ?_⟩
  · refine (smoothMonogenicOnNhd_iff_of_isOpen hΩ₁).2
      ⟨hs₁.add (hus.neg.mono subset_union_left), fun x hx => ?_⟩
    rw [smoothDirac_add_apply (hs₁.differentiableAt hΩ₁ hx)
      (hus.neg.differentiableAt hΩ (Or.inl hx)),
      smoothDirac_neg_apply (hus.differentiableAt hΩ (Or.inl hx)),
      huD x (Or.inl hx), hH₁ hx, Pi.zero_apply, add_neg_cancel]
  · refine (smoothMonogenicOnNhd_iff_of_isOpen hΩ₂).2 ⟨hs₂.add (hus.mono subset_union_right), fun x hx => ?_⟩
    rw [smoothDirac_add_apply (hs₂.differentiableAt hΩ₂ hx) (hus.differentiableAt hΩ (Or.inr hx)),
      huD x (Or.inr hx), hH₂ hx,
      Pi.zero_apply, add_neg_cancel]
  · rw [hh₁, hh₂]; simp only; module

/-- **Poincaré's theorem** [BDS82, 21.4, p. 168], `n + 1 ≥ 2`: for `Ω` open, `F₁`, `F₂` closed and `f` monogenic on
`Ω ∖ (F₁ ∪ F₂)`, `f = f₁ + f₂` there with `fᵢ` monogenic on `Ω ∖ Fᵢ` (`exists_add_eq_of_isOpen`). The source takes
`Fᵢ` closed `C¹` hypersurfaces; any closed sets will do. -/
theorem exists_add_eq_of_isClosed (hn : 2 ≤ n + 1) {Ω F₁ F₂ : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f (Ω \ (F₁ ∪ F₂))) :
    ∃ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), SmoothMonogenicOnNhd f₁ (Ω \ F₁) ∧
      SmoothMonogenicOnNhd f₂ (Ω \ F₂) ∧ ∀ x ∈ Ω \ (F₁ ∪ F₂), f x = f₁ x + f₂ x := by
  have h : Ω \ F₁ ∩ (Ω \ F₂) = Ω \ (F₁ ∪ F₂) := by
    ext x; simp only [mem_inter_iff, Set.mem_sdiff, mem_union, not_or]; tauto
  rw [← h] at hf ⊢
  exact exists_add_eq_of_isOpen hn (hΩ.sdiff hF₁) (hΩ.sdiff hF₂) hf

/-! ## Mittag-Leffler's theorem for an open cover -/

/-- **Mittag-Leffler's theorem** [BDS82, 21.2, p. 167], `n + 1 ≥ 2`: for open sets `Uᵢ` and `gᵢₖ` monogenic on
`Uᵢ ∩ Uₖ` with `gᵢₖ + gₖₗ + gₗᵢ = 0` on `Uᵢ ∩ Uₖ ∩ Uₗ`, there are `Gᵢ` monogenic on `Uᵢ` with `gᵢₖ = Gₖ − Gᵢ` on
`Uᵢ ∩ Uₖ`. With a smooth partition of unity `ρᵢ` on `Ω = ⋃ Uᵢ` subordinate to the cover (mathlib's
`SmoothPartitionOfUnity.exists_isSubordinate` on the manifold `Ω`), `hₖ = ∑ᵢ ρᵢ gᵢₖ` is smooth on `Uₖ` with
`hₖ − hₗ = gₗₖ`, so `D hₖ = D hₗ` on overlaps; with `D u` equal to all of them on `Ω`
(`exists_smoothDirac_eqOn_of_cliffordSmoothOn`), `Gₖ = hₖ − u`. -/
theorem exists_sub_eq_of_cocycle (hn : 2 ≤ n + 1) {ι : Type*} {U : ι → Set (EuclideanPoint (n + 1))}
    (hU : ∀ i, IsOpen (U i)) {g : ι → ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : ∀ i k, SmoothMonogenicOnNhd (g i k) (U i ∩ U k))
    (hcoc : ∀ i k l, ∀ x ∈ U i ∩ U k ∩ U l, g i k x + g k l x + g l i x = 0) :
    ∃ G : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ i, SmoothMonogenicOnNhd (G i) (U i)) ∧ ∀ i k, ∀ x ∈ U i ∩ U k, g i k x = G k x - G i x := by
  classical
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : TopologicalSpace.Opens (EuclideanPoint (n + 1)), Ω = ⟨⋃ i, U i, isOpen_iUnion hU⟩ :=
    ⟨_, rfl⟩
  have hUΩ : ∀ i, U i ⊆ Ω := fun i y hy => by rw [hΩdef]; exact mem_iUnion.2 ⟨i, hy⟩
  have hΩU : ∀ y ∈ (Ω : Set (EuclideanPoint (n + 1))), ∃ i, y ∈ U i := fun y hy => by
    rw [hΩdef] at hy; exact mem_iUnion.1 hy
  have hΩo : IsOpen (Ω : Set (EuclideanPoint (n + 1))) := Ω.2
  have : LocallyCompactSpace Ω := hΩo.locallyCompactSpace
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, EuclideanPoint (n + 1))) (M := Ω)
    isClosed_univ (fun i => ((↑) : Ω → EuclideanPoint (n + 1)) ⁻¹' U i)
    (fun i => (hU i).preimage continuous_subtype_val)
    (fun x _ => by obtain ⟨i, hi⟩ := hΩU x x.2; exact mem_iUnion.2 ⟨i, hi⟩)
  have hρU : ∀ i (x : Ω), ρ i x ≠ 0 → (x : EuclideanPoint (n + 1)) ∈ U i := fun i x hx =>
    hρ i (subset_tsupport _ hx)
  -- the cocycle relations
  have hgs : ∀ i k, CliffordSmoothOn (g i k) (U i ∩ U k) ∧ EqOn (smoothDirac (g i k)) 0 (U i ∩ U k) := fun i k =>
    (smoothMonogenicOnNhd_iff_of_isOpen ((hU i).inter (hU k))).1 (hg i k)
  have hg0 : ∀ i, ∀ x ∈ U i, g i i x = 0 := fun i x hx => by
    have h := hcoc i i i x ⟨⟨hx, hx⟩, hx⟩
    have h3 : (3 : ℝ) • g i i x = 0 := by rw [← h]; module
    exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
  have hanti : ∀ i k, ∀ x ∈ U i ∩ U k, g k i x = -g i k x := fun i k x hx => by
    have h := hcoc i k i x ⟨hx, hx.1⟩
    rw [hg0 i x hx.1, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hsub : ∀ i k l, ∀ x ∈ U i ∩ U k ∩ U l, g i k x - g i l x = g l k x := fun i k l x hx => by
    have h := hcoc i k l x hx
    rw [hanti l k x ⟨hx.2, hx.1.2⟩, hanti i l x ⟨hx.1.1, hx.2⟩] at h
    linear_combination (norm := module) h
  -- `hₖ = ∑ᵢ ρᵢ gᵢₖ`, in coordinates on `Ω`
  obtain ⟨hk, hhkdef⟩ : ∃ hk : ι → Ω → EuclideanCliffordCoordinates (n + 1),
      hk = fun k x => ∑ᶠ i, ρ i x • cliffordCoordinates (g i k) x := ⟨_, rfl⟩
  obtain ⟨Hc, hHcdef⟩ : ∃ Hc : ι → EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Hc = fun k y => if h : y ∈ (Ω : Set (EuclideanPoint (n + 1))) then hk k ⟨y, h⟩ else 0 := ⟨_, rfl⟩
  have hHcΩ : ∀ k (x : Ω), Hc k x = hk k x := fun k x => by rw [hHcdef]; simp
  have hHcs : ∀ k, ContDiffOn ℝ ∞ (Hc k) (U k) := by
    intro k y hy
    have hyΩ := hUΩ k hy
    have hm : ContMDiffAt 𝓘(ℝ, EuclideanPoint (n + 1)) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ∞ (hk k)
        ⟨y, hyΩ⟩ := by
      rw [hhkdef]
      refine ρ.contMDiffAt_finsum fun i hi => ?_
      have hyi : y ∈ U i := hρ i hi
      have hc : ContDiffAt ℝ ∞ (cliffordCoordinates (g i k)) y :=
        (show ContDiffOn ℝ ∞ _ _ from (hgs i k).1).contDiffAt (((hU i).inter (hU k)).mem_nhds ⟨hyi, hy⟩)
      exact contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2 hc)
    have hm' : ContMDiffAt 𝓘(ℝ, EuclideanPoint (n + 1)) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ∞
        (fun x : Ω => Hc k x) ⟨y, hyΩ⟩ := by
      simpa only [hHcΩ] using hm
    exact (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 hm')).contDiffWithinAt
  -- in the Clifford algebra
  obtain ⟨H, hHdef⟩ : ∃ H : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      H = fun k y => (𝔈).symm (Hc k y) := ⟨_, rfl⟩
  have hHcoord : ∀ k, cliffordCoordinates (H k) = Hc k := fun k => by
    funext y; rw [hHdef]; simp [cliffordCoordinates_apply]
  have hHs : ∀ k, CliffordSmoothOn (H k) (U k) := fun k => by
    rw [cliffordSmoothOn_iff, hHcoord]; exact hHcs k
  -- `hₖ − hₗ = gₗₖ`
  have hdiff : ∀ k l, ∀ y ∈ U k ∩ U l, H k y = H l y + g l k y := by
    intro k l y hy
    apply (𝔈).injective
    rw [map_add, ← cliffordCoordinates_apply, ← cliffordCoordinates_apply, ← cliffordCoordinates_apply,
      hHcoord, hHcoord]
    have hyΩ := hUΩ k hy.1
    rw [show y = ((⟨y, hyΩ⟩ : Ω) : EuclideanPoint (n + 1)) from rfl, hHcΩ, hHcΩ, hhkdef]
    simp only
    have hfin : (Function.support fun i => ρ i ⟨y, hyΩ⟩).Finite := ρ.locallyFinite.point_finite _
    have hfin' : ∀ m, (Function.support fun i => ρ i ⟨y, hyΩ⟩ • cliffordCoordinates (g i m) y).Finite :=
      fun m => hfin.subset fun i hi h0 => hi (by simp [h0])
    rw [← sub_eq_iff_eq_add', ← finsum_sub_distrib (hfin' k) (hfin' l)]
    have hterm : ∀ i, ρ i ⟨y, hyΩ⟩ • cliffordCoordinates (g i k) y - ρ i ⟨y, hyΩ⟩ • cliffordCoordinates (g i l) y =
        ρ i ⟨y, hyΩ⟩ • cliffordCoordinates (g l k) y := fun i => by
      by_cases h0 : ρ i ⟨y, hyΩ⟩ = 0
      · simp [h0]
      · rw [← smul_sub]
        congr 1
        rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinates_apply, ← map_sub,
          hsub i k l y ⟨⟨hρU i _ h0, hy.1⟩, hy.2⟩]
    rw [finsum_congr hterm, ← finsum_smul, ρ.sum_eq_one (mem_univ _), one_smul]
  -- `D hₖ = D hₗ` on overlaps
  have hdiffH : ∀ {k : ι} {y}, y ∈ U k → DifferentiableAt ℝ (cliffordCoordinates (H k)) y := fun {k} {y} hy =>
    (hHs k).differentiableAt (hU k) hy
  have hD : ∀ k l, ∀ y ∈ U k ∩ U l, smoothDirac (H k) y = smoothDirac (H l) y := by
    intro k l y hy
    have hev : H k =ᶠ[𝓝 y] fun z => H l z + g l k z :=
      Filter.eventually_of_mem (((hU k).inter (hU l)).mem_nhds hy) fun z hz => hdiff k l z hz
    have hdg : DifferentiableAt ℝ (cliffordCoordinates (g l k)) y :=
      (hgs l k).1.differentiableAt ((hU l).inter (hU k)) ⟨hy.2, hy.1⟩
    rw [smoothDirac_congr_of_eventuallyEq hev, smoothDirac_add_apply (hdiffH hy.2) hdg,
      (hgs l k).2 ⟨hy.2, hy.1⟩, Pi.zero_apply, add_zero]
  -- the right-hand side on `Ω`
  have hΩU' := hΩU
  choose idx hidx using hΩU'
  obtain ⟨F, hFdef⟩ : ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      F = fun y => if h : y ∈ (Ω : Set (EuclideanPoint (n + 1))) then smoothDirac (H (idx y h)) y else 0 :=
    ⟨_, rfl⟩
  have hF : ∀ k, ∀ y ∈ U k, F y = smoothDirac (H k) y := fun k y hy => by
    have hyΩ := hUΩ k hy
    rw [hFdef]; simp only [hyΩ, ↓reduceDIte]
    exact hD _ k y ⟨hidx y hyΩ, hy⟩
  have hFs : CliffordSmoothOn F Ω := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    obtain ⟨k, hk⟩ := hΩU y hy
    refine ⟨U k, hU k, hk, ?_⟩
    exact ((show ContDiffOn ℝ ∞ _ _ from (hHs k).smoothDirac (hU k)).congr fun z hz =>
      by rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hF k z hz]).mono inter_subset_right
  obtain ⟨u, hus, huD⟩ := exists_smoothDirac_eqOn_of_cliffordSmoothOn hn hΩo hFs
  have hdu : ∀ y ∈ (Ω : Set (EuclideanPoint (n + 1))), DifferentiableAt ℝ (cliffordCoordinates fun z => -u z) y :=
    fun y hy => ((show ContDiffOn ℝ 1 _ _ from hus.neg.cliffordContDiffOn 1).differentiableOn
      one_ne_zero).differentiableAt (hΩo.mem_nhds hy)
  have hdu' : ∀ y ∈ (Ω : Set (EuclideanPoint (n + 1))), DifferentiableAt ℝ (cliffordCoordinates u) y :=
    fun y hy => ((show ContDiffOn ℝ 1 _ _ from hus.cliffordContDiffOn 1).differentiableOn
      one_ne_zero).differentiableAt (hΩo.mem_nhds hy)
  refine ⟨fun k y => H k y + -u y, fun k => ?_, fun i k x hx => ?_⟩
  · refine (smoothMonogenicOnNhd_iff_of_isOpen (hU k)).2 ⟨(hHs k).add (hus.neg.mono (hUΩ k)), fun y hy => ?_⟩
    rw [smoothDirac_add_apply (hdiffH hy) (hdu y (hUΩ k hy)), smoothDirac_neg_apply (hdu' y (hUΩ k hy)),
      huD y (hUΩ k hy), hF k y hy, Pi.zero_apply, add_neg_cancel]
  · show g i k x = (H k x + -u x) - (H i x + -u x)
    rw [hdiff k i x ⟨hx.2, hx.1⟩]
    abel


/-- **Mittag-Leffler's theorem on an open set** [BDS82, 21.5, p. 168], `n + 1 ≥ 2`: for `S ⊆ Ω` without accumulation
point in the open `Ω` and `Gₐ` monogenic off `a ∈ S`, some `f` monogenic on `Ω ∖ S` has `f = Gₐ + hₐ` near each `a`,
`hₐ` monogenic on a ball about `a`: the cocycle `g₀ₐ = −Gₐ` on the cover of `Ω` by `Ω ∖ S` and disjoint balls about the
points of `S` (`exists_sub_eq_of_cocycle`). The source takes `Ω = ℝ^{n+1}`, done as
`exists_smoothMonogenicOnNhd_eq_add_of_forall_not_accPt`. -/
theorem exists_smoothMonogenicOnNhd_eq_add_of_discrete (hn : 2 ≤ n + 1) {Ω S : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hSΩ : S ⊆ Ω) (hS : ∀ x ∈ Ω, ∃ r > 0, ball x r ∩ S ⊆ {x})
    {G : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : ∀ a ∈ S, SmoothMonogenicOnNhd (G a) {a}ᶜ) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), SmoothMonogenicOnNhd f (Ω \ S) ∧
      ∀ a ∈ S, ∃ r > 0, ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd h (ball a r) ∧ ∀ x ∈ ball a r \ {a}, f x = G a x + h x := by
  classical
  -- disjoint balls about the points of `S`
  choose r hr using fun a : EuclideanPoint (n + 1) => show ∃ r : ℝ, a ∈ S → 0 < r ∧ ball a r ⊆ Ω ∧
      ball a r ∩ S ⊆ {a} from by
    by_cases ha : a ∈ S
    · obtain ⟨r₁, hr₁, hr₁S⟩ := hS a (hSΩ ha)
      obtain ⟨r₂, hr₂, hr₂Ω⟩ := Metric.isOpen_iff.1 hΩ a (hSΩ ha)
      exact ⟨min r₁ r₂, fun _ => ⟨lt_min hr₁ hr₂, (ball_subset_ball (min_le_right _ _)).trans hr₂Ω,
        (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))).trans hr₁S⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  have hdisj : ∀ a ∈ S, ∀ b ∈ S, ∀ x, x ∈ ball a (r a / 2) → x ∈ ball b (r b / 2) → a = b := by
    intro a ha b hb x hxa hxb
    rw [mem_ball] at hxa hxb
    have hab : dist a b < max (r a) (r b) := by
      have := dist_triangle a x b
      rw [dist_comm a x] at this
      linarith [le_max_left (r a) (r b), le_max_right (r a) (r b)]
    rcases le_total (r b) (r a) with h | h
    · have : b ∈ ball a (r a) ∩ S := ⟨by rw [mem_ball, dist_comm]; linarith [max_eq_left h], hb⟩
      exact ((hr a ha).2.2 this).symm
    · have : a ∈ ball b (r b) ∩ S := ⟨by rw [mem_ball]; linarith [max_eq_right h], ha⟩
      exact (hr b hb).2.2 this
  -- the open set `Ω ∖ S`
  have hΩS : IsOpen (Ω \ S) := by
    refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨r₁, hr₁, hr₁S⟩ := hS x hx.1
    obtain ⟨r₂, hr₂, hr₂Ω⟩ := Metric.isOpen_iff.1 hΩ x hx.1
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy => ⟨hr₂Ω (ball_subset_ball (min_le_right _ _) hy), fun hyS => ?_⟩⟩
    have := hr₁S ⟨ball_subset_ball (min_le_left _ _) hy, hyS⟩
    rw [mem_singleton_iff] at this
    exact hx.2 (this ▸ hyS)
  -- the cover and the cocycle
  obtain ⟨U, hUdef⟩ : ∃ U : Option S → Set (EuclideanPoint (n + 1)),
      U = fun i => match i with
        | none => Ω \ S
        | some a => ball (a : EuclideanPoint (n + 1)) (r a / 2) := ⟨_, rfl⟩
  have hUo : ∀ i, IsOpen (U i) := fun i => by
    rw [hUdef]; cases i with
    | none => exact hΩS
    | some a => exact isOpen_ball
  obtain ⟨g, hgdef⟩ : ∃ g : Option S → Option S → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      g = fun i k => match i, k with
        | some a, none => G a
        | none, some a => fun x => -G a x
        | _, _ => fun _ => 0 := ⟨_, rfl⟩
  have hzero : ∀ {V : Set (EuclideanPoint (n + 1))}, IsOpen V →
      SmoothMonogenicOnNhd (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra (n + 1))) V :=
    fun hV => (smoothMonogenicOnNhd_iff_of_isOpen hV).2 ⟨by
      rw [cliffordSmoothOn_iff, show cliffordCoordinates (fun _ : EuclideanPoint (n + 1) =>
        (0 : EuclideanCliffordAlgebra (n + 1))) = fun _ => 0 by funext x; simp [cliffordCoordinates_apply]]
      exact contDiffOn_const, fun x _ => by simp [show (fun _ : EuclideanPoint (n + 1) =>
        (0 : EuclideanCliffordAlgebra (n + 1))) = 0 from rfl]⟩
  have hball : ∀ a : S, ball (a : EuclideanPoint (n + 1)) (r a / 2) ∩ (Ω \ S) ⊆ {(a : EuclideanPoint (n + 1))}ᶜ :=
    fun a x hx h => hx.2.2 (by rw [mem_singleton_iff] at h; exact h ▸ a.2)
  have hGm : ∀ a : S, ∀ {V : Set (EuclideanPoint (n + 1))}, IsOpen V → V ⊆ {(a : EuclideanPoint (n + 1))}ᶜ →
      CliffordSmoothOn (G a) V ∧ EqOn (smoothDirac (G a)) 0 V := fun a V hV hVa =>
    let h := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1 (hG a a.2)
    ⟨h.1.mono hVa, h.2.mono hVa⟩
  have hg : ∀ i k, SmoothMonogenicOnNhd (g i k) (U i ∩ U k) := by
    intro i k
    have ho := (hUo i).inter (hUo k)
    rcases i with _ | a <;> rcases k with _ | b <;> rw [hgdef] <;> simp only
    · exact hzero ho
    · have hsub : U none ∩ U (some b) ⊆ {(b : EuclideanPoint (n + 1))}ᶜ := by
        rw [hUdef]; exact fun x hx => hball b ⟨hx.2, hx.1⟩
      obtain ⟨hs, hD⟩ := hGm b ho hsub
      refine (smoothMonogenicOnNhd_iff_of_isOpen ho).2 ⟨hs.neg, fun x hx => ?_⟩
      rw [smoothDirac_neg_apply (((show ContDiffOn ℝ 1 _ _ from hs.cliffordContDiffOn 1).differentiableOn
        one_ne_zero).differentiableAt (ho.mem_nhds hx)), hD hx]
      simp
    · have hsub : U (some a) ∩ U none ⊆ {(a : EuclideanPoint (n + 1))}ᶜ := by
        rw [hUdef]; exact fun x hx => hball a hx
      obtain ⟨hs, hD⟩ := hGm a ho hsub
      exact (smoothMonogenicOnNhd_iff_of_isOpen ho).2 ⟨hs, hD⟩
    · exact hzero ho
  have hcoc : ∀ i k l, ∀ x ∈ U i ∩ U k ∩ U l, g i k x + g k l x + g l i x = 0 := by
    intro i k l x hx
    have heq : ∀ a b : S, x ∈ U (some a) → x ∈ U (some b) → a = b := fun a b ha hb => by
      rw [hUdef] at ha hb
      exact Subtype.ext (hdisj a a.2 b b.2 x ha hb)
    rcases i with _ | a <;> rcases k with _ | b <;> rcases l with _ | c <;> rw [hgdef] <;> simp only
    all_goals first
      | (simp; done)
      | (obtain rfl := heq _ _ hx.1.2 hx.2; simp)
      | (obtain rfl := heq _ _ hx.1.1 hx.2; simp)
      | (obtain rfl := heq _ _ hx.1.1 hx.1.2; simp)
  obtain ⟨G', hG'm, hG'⟩ := exists_sub_eq_of_cocycle hn hUo hg hcoc
  refine ⟨G' none, by simpa [hUdef] using hG'm none, fun a ha => ⟨r a / 2, by linarith [(hr a ha).1],
    G' (some ⟨a, ha⟩), by simpa [hUdef] using hG'm (some ⟨a, ha⟩), fun x hx => ?_⟩⟩
  have hxS : x ∈ Ω \ S := by
    refine ⟨(hr a ha).2.1 (ball_subset_ball (by linarith [(hr a ha).1]) hx.1), fun hxS => hx.2 ?_⟩
    exact (hr a ha).2.2 ⟨ball_subset_ball (by linarith [(hr a ha).1]) hx.1, hxS⟩
  have h := hG' (some ⟨a, ha⟩) none x ⟨by rw [hUdef]; exact hx.1, by rw [hUdef]; exact hxS⟩
  rw [hgdef] at h
  simp only at h
  rw [h]
  abel

end CliffordAnalysis
