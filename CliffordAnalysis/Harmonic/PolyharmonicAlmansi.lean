/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.StarLikeAlmansi
public import CliffordAnalysis.Harmonic.DerivativeConvergence

/-!
# Almansi's theorem for polyharmonic functions on star-like domains

[MR02, p. 1542 and (7), p. 1545]: on a domain `Ω` star-like with centre `0`, a function with
`Δᵐ f = 0` is `f = ∑_{i<m} |x|^{2i} uᵢ` with `uᵢ` harmonic, uniquely. MR02 derives it from its
Theorem 2.1, the Almansi theorem for `Dᵏ` (`Harmonic/StarLikeAlmansi.lean`), through `D² = −Δ` and
`x² = −|x|²`; so here, for smooth Clifford-valued `f`:

* `smoothLaplacian_iterate_eqOn`, `smoothLaplacian_iterate_eqOn_zero_iff` — `Δᵐ = (−1)ᵐ D^{2m}` on
  an open set, so `Δᵐ f = 0` iff `D^{2m} f = 0`.
* `exists_eq_add_posPow_one` — a harmonic `u` is `g + x h`, `g`, `h` monogenic ([MR02, (6)]);
  `smoothLaplacian_add_posPow_one_eqOn_zero` the converse, and together
  `smoothLaplacian_eqOn_zero_iff_exists_add_posPow_one`, `G₁ = H₁ ⊕ xH₁`.
* `sum_posPow_two_mul` — `∑_{j<2m} xʲ gⱼ = ∑_{i<m} (−|x|²)ⁱ (g₂ᵢ + x g₂ᵢ₊₁)`.
* `exists_eq_almansiSum`, `eqOn_zero_of_almansiSum`, `smoothLaplacian_iterate_almansiSum`,
  `smoothLaplacian_iterate_eqOn_zero_iff_exists_almansiSum` — **Almansi's theorem**: `Δᵐ f = 0` iff
  `f = ∑_{i<m} (−|x|²)ⁱ uᵢ` with `uᵢ` harmonic, the `uᵢ` unique.

## Deviations from the source

The sum is written with `(−|x|²)ⁱ = x^{2i}`, the sign `(−1)ⁱ` absorbed in `uᵢ`; values in `Cl_{0,n}`,
real-valued `f` being the scalar parts. For polynomials the decomposition is
`Scalar/Almansi.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ} {Ω : Set (EuclideanPoint n)}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ### `D^{2m} = (−Δ)^m` on an open set -/

/-- `D^k(−F) = −D^k F` on `Ω` for `F` smooth on `Ω` open. -/
theorem smoothDirac_iterate_neg (hΩo : IsOpen Ω) {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : CliffordSmoothOn F Ω) (k : ℕ) :
    EqOn (smoothDirac^[k] fun y => -F y) (fun y => -(smoothDirac^[k] F) y) Ω := by
  induction k with
  | zero => intro y _; rfl
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      smoothDirac_congr_of_eventuallyEq (Filter.eventually_of_mem (hΩo.mem_nhds hy) fun z hz => ih hz)]
    exact smoothDirac_neg_apply (((hF.smoothDirac_iterate hΩo k).contDiffAt
      (hΩo.mem_nhds hy)).differentiableAt (by simp))

/-- **`Δᵐ = (−1)ᵐ D^{2m}`** on `Ω` open, for `F` smooth on `Ω`, from `D² = −Δ`. -/
theorem smoothLaplacian_iterate_eqOn (hΩo : IsOpen Ω) {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : CliffordSmoothOn F Ω) (m : ℕ) :
    EqOn (smoothLaplacian^[m] F) (fun y => ((-1 : ℝ) ^ m) • (smoothDirac^[2 * m] F) y) Ω := by
  induction m generalizing F with
  | zero => intro y _; simp
  | succ m ih =>
    have hDD := (hF.cliffordContDiffOn 2).smoothDirac_smoothDirac_eqOn hΩo
    have hΔ : EqOn (smoothLaplacian F) (fun y => -(smoothDirac (smoothDirac F)) y) Ω := fun y hy => by
      show smoothLaplacian F y = -smoothDirac (smoothDirac F) y
      rw [hDD hy, Pi.neg_apply, neg_neg]
    have hDDs : CliffordSmoothOn (smoothDirac (smoothDirac F)) Ω :=
      (hF.smoothDirac hΩo).smoothDirac hΩo
    have hΔs : CliffordSmoothOn (smoothLaplacian F) Ω := by
      have h := hDDs.neg
      unfold CliffordSmoothOn at h ⊢
      exact h.congr fun y hy => by simp only [cliffordCoordinates_apply, hΔ hy]
    intro y hy
    rw [Function.iterate_succ_apply, ih hΔs hy]
    dsimp only
    rw [smoothDirac_iterate_eqOn hΩo hΔ (2 * m) hy, smoothDirac_iterate_neg hΩo hDDs (2 * m) hy,
      show 2 * (m + 1) = 2 * m + 2 by ring, Function.iterate_add_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- **`Δᵐ f = 0` iff `D^{2m} f = 0`** on `Ω` open, for `f` smooth on `Ω`. -/
theorem smoothLaplacian_iterate_eqOn_zero_iff (hΩo : IsOpen Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω) (m : ℕ) :
    (∀ y ∈ Ω, (smoothLaplacian^[m] f) y = 0) ↔ ∀ y ∈ Ω, (smoothDirac^[2 * m] f) y = 0 := by
  refine forall₂_congr fun y hy => ?_
  rw [smoothLaplacian_iterate_eqOn hΩo hf m hy, smul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))]

/-! ### Harmonic functions as `g + x h` -/

/-- `x² = −|x|²`. -/
theorem ι_mul_ι_eq (y : EuclideanPoint n) :
    ιₙ y * ιₙ y = algebraMap ℝ _ (-euclideanNormSq y) := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply,
    euclideanNormSq, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_eq_mul, sq]

theorem ι_pow_two_mul_eq_algebraMap (y : EuclideanPoint n) (i : ℕ) :
    ιₙ y ^ (2 * i) = algebraMap ℝ _ ((-euclideanNormSq y) ^ i) := by
  rw [pow_mul, sq, ι_mul_ι_eq, ← map_pow]

/-- `x^{2i} g + x^{2i+1} h = (−|x|²)ⁱ (g + x h)`. -/
theorem posPow_two_mul_add (i : ℕ) (g h : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (y : EuclideanPoint n) :
    posPow (2 * i) g y + posPow (2 * i + 1) h y = (-euclideanNormSq y) ^ i • (g y + ιₙ y * h y) := by
  simp only [posPow, pow_succ, ι_pow_two_mul_eq_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_add]

/-- `∑_{j<2m} xʲ gⱼ = ∑_{i<m} (−|x|²)ⁱ (g₂ᵢ + x g₂ᵢ₊₁)`. -/
theorem sum_posPow_two_mul (m : ℕ) (g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n)
    (y : EuclideanPoint n) :
    ∑ j ∈ Finset.range (2 * m), posPow j (g j) y =
      ∑ i ∈ Finset.range m, (-euclideanNormSq y) ^ i • (g (2 * i) y + ιₙ y * g (2 * i + 1) y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc, posPow_two_mul_add]

/-- `g + x h`, `g`, `h` monogenic, is harmonic. -/
theorem smoothLaplacian_add_posPow_one_eqOn_zero (hΩo : IsOpen Ω)
    {g h : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmoothOn g Ω)
    (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) (hh : CliffordSmoothOn h Ω)
    (hhD : ∀ y ∈ Ω, smoothDirac h y = 0) :
    ∀ y ∈ Ω, smoothLaplacian (fun z => g z + posPow 1 h z) y = 0 := by
  have hs : CliffordSmoothOn (fun z => g z + posPow 1 h z) Ω := by
    have := hg.add (hh.posPow 1)
    unfold CliffordSmoothOn at this ⊢
    exact this.congr fun y _ => by simp [cliffordCoordinates_apply]
  have h2 := (smoothLaplacian_iterate_eqOn_zero_iff hΩo hs 1).2
  intro y hy
  have := h2 ?_ y hy
  · simpa using this
  intro z hz
  simp only [mul_one, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hDF : EqOn (smoothDirac fun z => g z + posPow 1 h z) (smoothDirac (posPow 1 h)) Ω :=
    fun w hw => by
      rw [smoothDirac_add_apply ((hg.contDiffAt (hΩo.mem_nhds hw)).differentiableAt (by simp))
        (((hh.posPow 1).contDiffAt (hΩo.mem_nhds hw)).differentiableAt (by simp)), hgD w hw, zero_add]
  rw [smoothDirac_congr_of_eventuallyEq (Filter.eventually_of_mem (hΩo.mem_nhds hz) hDF)]
  simpa using smoothDirac_iterate_posPow hΩo 1 hh hhD z hz

theorem cliffordSmoothOn_add_posPow_one {g h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordSmoothOn g Ω) (hh : CliffordSmoothOn h Ω) :
    CliffordSmoothOn (fun z => g z + posPow 1 h z) Ω := by
  have := hg.add (hh.posPow 1)
  unfold CliffordSmoothOn at this ⊢
  exact this.congr fun y _ => by simp [cliffordCoordinates_apply]

/-- A harmonic `u` on a star-like `Ω` is `g + x h` with `g`, `h` monogenic ([MR02, (6), p. 1545]). -/
theorem exists_eq_add_posPow_one (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n} (hu : CliffordSmoothOn u Ω)
    (hΔ : ∀ y ∈ Ω, smoothLaplacian u y = 0) :
    ∃ g h : EuclideanPoint n → EuclideanCliffordAlgebra n,
      (CliffordSmoothOn g Ω ∧ ∀ y ∈ Ω, smoothDirac g y = 0) ∧
      (CliffordSmoothOn h Ω ∧ ∀ y ∈ Ω, smoothDirac h y = 0) ∧
      ∀ y ∈ Ω, u y = g y + posPow 1 h y := by
  have h2 := (smoothLaplacian_iterate_eqOn_zero_iff hΩo hu 1).1 (by simpa using hΔ)
  obtain ⟨G, hG, hu'⟩ := exists_eq_sum_posPow hn hΩo hΩ (2 * 1) hu h2
  refine ⟨G 0, G 1, hG 0 (by norm_num), hG 1 (by norm_num), fun y hy => ?_⟩
  rw [hu' y hy]
  simp [Finset.sum_range_succ, posPow_zero]

/-- **[MR02, (6), p. 1545]**, `G₁ = H₁ ⊕ xH₁`: on a star-like open `Ω`, `n ≥ 1`, a smooth `f` is
harmonic iff `f = g + x h` with `g`, `h` monogenic (`exists_eq_add_posPow_one`,
`smoothLaplacian_add_posPow_one_eqOn_zero`). -/
theorem smoothLaplacian_eqOn_zero_iff_exists_add_posPow_one (hn : 0 < n) (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) :
    (∀ y ∈ Ω, smoothLaplacian f y = 0) ↔
      ∃ g h : EuclideanPoint n → EuclideanCliffordAlgebra n,
        (CliffordSmoothOn g Ω ∧ ∀ y ∈ Ω, smoothDirac g y = 0) ∧
        (CliffordSmoothOn h Ω ∧ ∀ y ∈ Ω, smoothDirac h y = 0) ∧
        ∀ y ∈ Ω, f y = g y + posPow 1 h y := by
  refine ⟨exists_eq_add_posPow_one hn hΩo hΩ hf, ?_⟩
  rintro ⟨g, h, ⟨hg, hgD⟩, ⟨hh, hhD⟩, hfgh⟩ y hy
  rw [smoothLaplacian_congr_of_eventuallyEq (Filter.eventually_of_mem (hΩo.mem_nhds hy) hfgh)]
  exact smoothLaplacian_add_posPow_one_eqOn_zero hΩo hg hgD hh hhD y hy

/-- The polyharmonic sum `∑_{i<m} (−|x|²)ⁱ uᵢ`. -/
def almansiSum (m : ℕ) (u : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => ∑ i ∈ Finset.range m, (-euclideanNormSq y) ^ i • u i y

/-- **Almansi's theorem for polyharmonic functions, existence** ([MR02, (7), p. 1545], on a
star-like domain): a smooth `f` with `Δᵐ f = 0` on `Ω` is `∑_{i<m} (−|x|²)ⁱ uᵢ` with `uᵢ` harmonic:
`D^{2m} f = 0`, so `f = ∑_{j<2m} xʲ gⱼ` (`exists_eq_sum_posPow`), and
`x^{2i} g₂ᵢ + x^{2i+1} g₂ᵢ₊₁ = (−|x|²)ⁱ (g₂ᵢ + x g₂ᵢ₊₁)`. -/
theorem exists_eq_almansiSum (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω) (m : ℕ)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω)
    (hm : ∀ y ∈ Ω, (smoothLaplacian^[m] f) y = 0) :
    ∃ u : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ i < m, CliffordSmoothOn (u i) Ω ∧ ∀ y ∈ Ω, smoothLaplacian (u i) y = 0) ∧
      ∀ y ∈ Ω, f y = almansiSum m u y := by
  obtain ⟨g, hg, hfg⟩ := exists_eq_sum_posPow hn hΩo hΩ (2 * m) hf
    ((smoothLaplacian_iterate_eqOn_zero_iff hΩo hf m).1 hm)
  refine ⟨fun i z => g (2 * i) z + posPow 1 (g (2 * i + 1)) z, fun i hi => ?_, fun y hy => ?_⟩
  · have h1 := hg (2 * i) (by omega)
    have h2 := hg (2 * i + 1) (by omega)
    exact ⟨cliffordSmoothOn_add_posPow_one h1.1 h2.1,
      smoothLaplacian_add_posPow_one_eqOn_zero hΩo h1.1 h1.2 h2.1 h2.2⟩
  · rw [hfg y hy, sum_posPow_two_mul, almansiSum]
    simp [posPow]

/-- **Uniqueness** ([MR02, (7), p. 1545]): if `∑_{i<m} (−|x|²)ⁱ uᵢ = 0` on `Ω` with `uᵢ` harmonic,
every `uᵢ = 0`: writing `uᵢ = gᵢ + x hᵢ` the sum is `∑_{j<2m} xʲ Gⱼ`, unique
(`eqOn_zero_of_sum_posPow`). -/
theorem eqOn_zero_of_almansiSum (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω) (m : ℕ)
    {u : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : ∀ i < m, CliffordSmoothOn (u i) Ω ∧ ∀ y ∈ Ω, smoothLaplacian (u i) y = 0)
    (h0 : ∀ y ∈ Ω, almansiSum m u y = 0) : ∀ i < m, ∀ y ∈ Ω, u i y = 0 := by
  choose! g h hg hh hgh using fun i (hi : i < m) =>
    exists_eq_add_posPow_one hn hΩo hΩ (hu i hi).1 (hu i hi).2
  set G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n := fun j =>
    if j % 2 = 0 then g (j / 2) else h (j / 2) with hGdef
  have hG2 : ∀ i, G (2 * i) = g i := fun i => by simp [hGdef]
  have hG2' : ∀ i, G (2 * i + 1) = h i := fun i => by
    simp [hGdef, Nat.add_mod, Nat.mul_mod_right, show (2 * i + 1) / 2 = i by omega]
  have hGm : ∀ j < 2 * m, CliffordSmoothOn (G j) Ω ∧ ∀ y ∈ Ω, smoothDirac (G j) y = 0 := by
    intro j hj
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [hG2]; exact hg i (by omega)
    · rw [hG2']; exact hh i (by omega)
  have hsum : ∀ y ∈ Ω, ∑ j ∈ Finset.range (2 * m), posPow j (G j) y = 0 := fun y hy => by
    rw [sum_posPow_two_mul, ← h0 y hy, almansiSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hG2, hG2', hgh i (Finset.mem_range.1 hi) y hy]
    simp [posPow]
  have hz := eqOn_zero_of_sum_posPow hn hΩo hΩ (2 * m) hGm hsum
  intro i hi y hy
  rw [hgh i hi y hy, ← hG2, ← hG2', hz (2 * i) (by omega) y hy, zero_add]
  simp only [posPow, pow_one]
  rw [hz (2 * i + 1) (by omega) y hy, mul_zero]

/-- **The converse** ([MR02, (7), p. 1545]): `∑_{i<m} (−|x|²)ⁱ uᵢ` with `uᵢ` harmonic satisfies
`Δᵐ = 0` on `Ω`. -/
theorem smoothLaplacian_iterate_almansiSum (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (m : ℕ) {u : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : ∀ i < m, CliffordSmoothOn (u i) Ω ∧ ∀ y ∈ Ω, smoothLaplacian (u i) y = 0) :
    ∀ y ∈ Ω, (smoothLaplacian^[m] (almansiSum m u)) y = 0 := by
  choose! g h hg hh hgh using fun i (hi : i < m) =>
    exists_eq_add_posPow_one hn hΩo hΩ (hu i hi).1 (hu i hi).2
  set G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n := fun j =>
    if j % 2 = 0 then g (j / 2) else h (j / 2) with hGdef
  have hG2 : ∀ i, G (2 * i) = g i := fun i => by simp [hGdef]
  have hG2' : ∀ i, G (2 * i + 1) = h i := fun i => by
    simp [hGdef, Nat.add_mod, Nat.mul_mod_right, show (2 * i + 1) / 2 = i by omega]
  have hGm : ∀ j < 2 * m, CliffordSmoothOn (G j) Ω ∧ ∀ y ∈ Ω, smoothDirac (G j) y = 0 := by
    intro j hj
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [hG2]; exact hg i (by omega)
    · rw [hG2']; exact hh i (by omega)
  set F : EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun y => ∑ j ∈ Finset.range (2 * m), posPow j (G j) y with hFdef
  have hFeq : EqOn (almansiSum m u) F Ω := fun y hy => by
    show almansiSum m u y = ∑ j ∈ Finset.range (2 * m), posPow j (G j) y
    rw [sum_posPow_two_mul, almansiSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hG2, hG2', hgh i (Finset.mem_range.1 hi) y hy]
    simp [posPow]
  have hFs : CliffordSmoothOn F Ω := by
    have : ContDiffOn ℝ ∞ (fun y => ∑ j ∈ Finset.range (2 * m),
        cliffordCoordinates (posPow j (G j)) y) Ω :=
      ContDiffOn.sum fun j hj => CliffordSmoothOn.posPow (hGm j (Finset.mem_range.1 hj)).1 j
    unfold CliffordSmoothOn
    exact this.congr fun y _ => by simp [hFdef, cliffordCoordinates_apply, map_sum]
  have hAs : CliffordSmoothOn (almansiSum m u) Ω := by
    unfold CliffordSmoothOn at hFs ⊢
    exact hFs.congr fun y hy => by simp only [cliffordCoordinates_apply, hFeq hy]
  have hD : ∀ y ∈ Ω, (smoothDirac^[2 * m] F) y = 0 :=
    (smoothDirac_iterate_eqOn_zero_iff hn hΩo hΩ (2 * m) hFs).2 ⟨G, hGm, fun y _ => rfl⟩
  refine (smoothLaplacian_iterate_eqOn_zero_iff hΩo hAs m).2 fun y hy => ?_
  rw [smoothDirac_iterate_eqOn hΩo hFeq (2 * m) hy]
  exact hD y hy

/-- **Almansi's theorem for polyharmonic functions** ([MR02, (7), p. 1545]; [MR02, p. 1542]): on an
open `Ω` star-like with centre `0`, `n ≥ 1`, a smooth `f` satisfies `Δᵐ f = 0` iff
`f = ∑_{i<m} (−|x|²)ⁱ uᵢ` with every `uᵢ` harmonic, the `uᵢ` being unique
(`eqOn_zero_of_almansiSum`). -/
theorem smoothLaplacian_iterate_eqOn_zero_iff_exists_almansiSum (hn : 0 < n) (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) (m : ℕ) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) :
    (∀ y ∈ Ω, (smoothLaplacian^[m] f) y = 0) ↔
      ∃ u : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ i < m, CliffordSmoothOn (u i) Ω ∧ ∀ y ∈ Ω, smoothLaplacian (u i) y = 0) ∧
        ∀ y ∈ Ω, f y = almansiSum m u y := by
  refine ⟨exists_eq_almansiSum hn hΩo hΩ m hf, ?_⟩
  rintro ⟨u, hu, hfu⟩ y hy
  have hfeq : EqOn f (almansiSum m u) Ω := hfu
  rw [smoothLaplacian_iterate_eqOn hΩo hf m hy]
  have hAs : CliffordSmoothOn (almansiSum m u) Ω := by
    unfold CliffordSmoothOn at hf ⊢
    exact hf.congr fun z hz => by simp only [cliffordCoordinates_apply, hfeq hz]
  have h := (smoothLaplacian_iterate_eqOn_zero_iff hΩo hAs m).1
    (smoothLaplacian_iterate_almansiSum hn hΩo hΩ m hu) y hy
  dsimp only
  rw [smoothDirac_iterate_eqOn hΩo hfeq (2 * m) hy, h, smul_zero]

end CliffordAnalysis
