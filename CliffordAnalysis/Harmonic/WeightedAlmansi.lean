/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Kelvin
public import CliffordAnalysis.Harmonic.MonogenicSpace

/-!
# Almansi's theorem for the weighted Dirac operator `|x|^{−α} x D`

[MR02, §4, Theorem 4.1 and Lemma 4.1, pp. 1550–1551]: for `α ≠ 0` and `W f = |x|^{−α} x D f`
(`weightedDirac`), on any open `Ω` not containing the origin — no star-likeness —

`W^k f = 0  ⇔  f = g₀ + |x|^α g₁ + ⋯ + |x|^{(k−1)α} g_{k−1}`, `g_j` monogenic,

for `f` smooth on `Ω` (`weightedDirac_iterate_eqOn_zero_iff`), and the decomposition is unique
(`eqOn_zero_of_sum_rpow_smul_eqOn_zero`).

With `ρ = |x|²`: `D(ρ^b h) = 2b ρ^{b−1} x h + ρ^b D h` at `x ≠ 0` (`smoothDirac_rpow_smul_apply`), so
for `g` monogenic `W(ρ^b g) = −2b ρ^{b−α/2} g` (`weightedDirac_rpow_smul_apply`, through `x² = −|x|²`),
that is `W(|x|^{jα} g) = −jα |x|^{(j−1)α} g`; iterating,
`W^i(|x|^{jα} g) = ∏_{t<i}(−(j − t)α) |x|^{(j−i)α} g` (`weightedDirac_iterate_rpow_smul`), which vanishes
for `i > j` and is `(−α)ʲ j! g` for `i = j` (`weightedDirac_iterate_rpow_smul_self`). The theorem
follows as in the source: for `W^{k+1} f = 0`, `h = W^k f` is monogenic and
`f − |x|^{kα} h/((−α)ᵏ k!)` is killed by `W^k`.

As printed, Lemma 4.1 has `C_k = (−α)ᵏ k!` for the constant `((−α)ᵏ k!)⁻¹`, its proof writes
`D(|x|^{kα} f) = −kα |x|^{kα−2} x f` for `+kα |x|^{kα−2} x f` and `W(|x|^{kα} f) = −kα |x|^{(k−1)α} x f`
with a stray factor `x`, and `Ω` must miss the origin for `|x|^{−α}` to be defined; the statements
here are the corrected ones.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- `∂ᵢ (ρ^b h) = 2 b xᵢ ρ^{b−1} h + ρ^b ∂ᵢ h` at `x ≠ 0`, `ρ = |x|²`. -/
theorem smoothPartial_rpow_smul_apply {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hx : x ≠ 0) (hh : DifferentiableAt ℝ (cliffordCoordinates h) x)
    (b : ℝ) (i : Fin n) :
    smoothPartial i (fun y => euclideanNormSq y ^ b • h y) x =
      (2 * x i * b * euclideanNormSq x ^ (b - 1)) • h x +
        euclideanNormSq x ^ b • smoothPartial i h x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext s
  obtain ⟨C, hC⟩ : ∃ C, C = euclideanNormSq x - x i ^ 2 := ⟨_, rfl⟩
  have hCρ : C + x i ^ 2 = euclideanNormSq x := by rw [hC]; ring
  have hρ : euclideanNormSq x ≠ 0 := euclideanNormSq_ne_zero hx
  have hline : (fun t : ℝ => euclideanCliffordCoordinateEquiv n
      (euclideanNormSq (Function.update x i t) ^ b • h (Function.update x i t)) s) =
      fun t => (C + t ^ 2) ^ b *
        euclideanCliffordCoordinateEquiv n (h (Function.update x i t)) s := by
    funext t
    rw [map_smul, Pi.smul_apply, smul_eq_mul, euclideanNormSq_update, hC]
  have hd : HasDerivAt (fun t : ℝ => (C + t ^ 2) ^ b *
      euclideanCliffordCoordinateEquiv n (h (Function.update x i t)) s) _ (x i) :=
    (hasDerivAt_rpow_quadratic (C := C) (b := b) (t := x i) (by rw [hCρ]; exact hρ)).mul
      (hasDerivAt_coord_update hh i s)
  simp only [smoothPartial, LinearEquiv.apply_symm_apply]
  rw [hline, hd.deriv, hCρ, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [smoothPartial, LinearEquiv.apply_symm_apply, Function.update_eq_self]

/-- **`D(ρ^b h) = 2b ρ^{b−1} x h + ρ^b D h`** at `x ≠ 0`, `ρ = |x|²`. -/
theorem smoothDirac_rpow_smul_apply {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hx : x ≠ 0) (hh : DifferentiableAt ℝ (cliffordCoordinates h) x)
    (b : ℝ) :
    smoothDirac (fun y => euclideanNormSq y ^ b • h y) x =
      (2 * b * euclideanNormSq x ^ (b - 1)) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x * h x) +
        euclideanNormSq x ^ b • smoothDirac h x := by
  simp only [smoothDirac, smoothPartial_rpow_smul_apply hx hh, smul_add, Finset.sum_add_distrib]
  congr 1
  · rw [ι_eq_sum_smul_generator, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    ring
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, mul_smul_comm]

/-- `ρ^b f` is smooth on an open set missing the origin where `f` is. -/
theorem CliffordSmoothOn.rpow_smul {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hf : CliffordSmoothOn f Ω) (hΩ0 : ∀ x ∈ Ω, x ≠ 0) (b : ℝ) :
    CliffordSmoothOn (fun y => euclideanNormSq y ^ b • f y) Ω := by
  rw [cliffordSmoothOn_iff] at hf ⊢
  have hc : cliffordCoordinates (fun y => euclideanNormSq y ^ b • f y) =
      fun y => euclideanNormSq y ^ b • cliffordCoordinates f y := by
    funext y; simp [cliffordCoordinates_apply, map_smul]
  rw [hc]
  have hφ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : EuclideanPoint n => euclideanNormSq y ^ b) Ω := fun x hx =>
    ((contDiff_euclideanNormSq.contDiffAt).rpow_const_of_ne
      (euclideanNormSq_ne_zero (hΩ0 x hx))).contDiffWithinAt
  exact hφ.smul hf

/-- **The weighted Dirac operator** `W f = |x|^{−α} x D f` of [MR02, §4, p. 1550]. -/
def weightedDirac (α : ℝ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => euclideanNormSq x ^ (-α / 2) • smoothPosition (smoothDirac f) x

/-- `W f` is smooth on an open set missing the origin where `f` is. -/
theorem CliffordSmoothOn.weightedDirac {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    (hΩ0 : ∀ x ∈ Ω, x ≠ 0) (α : ℝ) : CliffordSmoothOn (weightedDirac α f) Ω :=
  (cliffordSmoothOn_smoothPosition (hf.smoothDirac hΩ)).rpow_smul hΩ0 _

/-- `x x = −|x|²`. -/
theorem ι_mul_ι_eq_neg_euclideanNormSq (x : EuclideanPoint n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x * CliffordAlgebra.ι (euclideanQuadraticForm n) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra n) := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum,
      Algebra.algebraMap_eq_smul_one]
  rfl

/-- **[MR02, Lemma 4.1, corrected step]**: for `g` monogenic at `x ≠ 0`,
`W(ρ^b g)(x) = −2b ρ^{b − α/2} g(x)`; with `ρ^b = |x|^{jα}`, `W(|x|^{jα} g) = −jα |x|^{(j−1)α} g`. -/
theorem weightedDirac_rpow_smul_apply {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hx : x ≠ 0) (hg : DifferentiableAt ℝ (cliffordCoordinates g) x)
    (hD : smoothDirac g x = 0) (α b : ℝ) :
    weightedDirac α (fun y => euclideanNormSq y ^ b • g y) x =
      (-2 * b) • (euclideanNormSq x ^ (b - α / 2) • g x) := by
  have hρ : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm (euclideanNormSq_ne_zero hx))
  rw [weightedDirac, smoothPosition, smoothDirac_rpow_smul_apply hx hg, hD, smul_zero, add_zero,
    mul_smul_comm, ← mul_assoc, ι_mul_ι_eq_neg_euclideanNormSq, smul_mul_assoc, one_mul,
    smul_smul, smul_smul, smul_smul]
  congr 1
  rw [show b - α / 2 = -α / 2 + (b - 1) + 1 by ring, Real.rpow_add hρ, Real.rpow_add hρ,
    Real.rpow_one]
  ring

/-- `W` is local. -/
theorem weightedDirac_congr_of_eventuallyEq {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (h : f =ᶠ[𝓝 x] g) (α : ℝ) : weightedDirac α f x = weightedDirac α g x := by
  simp only [weightedDirac, smoothPosition, smoothDirac_congr_of_eventuallyEq h]

/-- `W` is additive at points of differentiability. -/
theorem weightedDirac_add_apply {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) (α : ℝ) :
    weightedDirac α (fun y => f y + g y) x = weightedDirac α f x + weightedDirac α g x := by
  simp only [weightedDirac, smoothPosition, smoothDirac_add_apply hf hg, mul_add, smul_add]

/-- `W` commutes with real scalars at points of differentiability. -/
theorem weightedDirac_const_smul_apply {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) (α c : ℝ) :
    weightedDirac α (fun y => c • f y) x = c • weightedDirac α f x := by
  simp only [weightedDirac, smoothPosition, smoothDirac_const_smul_apply hf, mul_smul_comm,
    smul_comm c]

/-- `W` respects equality on an open set. -/
theorem weightedDirac_iterate_eqOn {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (h : EqOn f g Ω) (α : ℝ) (i : ℕ) :
    EqOn ((weightedDirac α)^[i] f) ((weightedDirac α)^[i] g) Ω := by
  induction i with
  | zero => exact h
  | succ i ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact weightedDirac_congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) ih) α

/-- Iterates of `W` keep smoothness. -/
theorem CliffordSmoothOn.weightedDirac_iterate {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    (hΩ0 : ∀ x ∈ Ω, x ≠ 0) (α : ℝ) (i : ℕ) :
    CliffordSmoothOn ((CliffordAnalysis.weightedDirac α)^[i] f) Ω := by
  induction i with
  | zero => exact hf
  | succ i ih =>
      rw [Function.iterate_succ']
      exact ih.weightedDirac hΩ hΩ0 α

/-- `W^i` is additive on smooth functions. -/
theorem weightedDirac_iterate_add {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hΩ0 : ∀ x ∈ Ω, x ≠ 0)
    (hf : CliffordSmoothOn f Ω) (hg : CliffordSmoothOn g Ω) (α : ℝ) (i : ℕ) :
    EqOn ((weightedDirac α)^[i] (fun y => f y + g y))
      (fun y => (weightedDirac α)^[i] f y + (weightedDirac α)^[i] g y) Ω := by
  induction i with
  | zero => intro x _; rfl
  | succ i ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        weightedDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) ih) α,
        weightedDirac_add_apply ((hf.weightedDirac_iterate hΩ hΩ0 α i).differentiableAt hΩ hx)
          ((hg.weightedDirac_iterate hΩ hΩ0 α i).differentiableAt hΩ hx)]

/-- `W^i` commutes with real scalars on smooth functions. -/
theorem weightedDirac_iterate_const_smul {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hΩ0 : ∀ x ∈ Ω, x ≠ 0)
    (hf : CliffordSmoothOn f Ω) (α c : ℝ) (i : ℕ) :
    EqOn ((weightedDirac α)^[i] (fun y => c • f y)) (fun y => c • (weightedDirac α)^[i] f y) Ω := by
  induction i with
  | zero => intro x _; rfl
  | succ i ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        weightedDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) ih) α,
        weightedDirac_const_smul_apply ((hf.weightedDirac_iterate hΩ hΩ0 α i).differentiableAt hΩ hx)]

/-- The coefficients `∏_{t<i} (−(j − t) α)` of `W^i (|x|^{jα} g)`. -/
def weightedDiracCoeff (α : ℝ) (j i : ℕ) : ℝ :=
  ∏ t ∈ Finset.range i, (-((j : ℝ) - t) * α)

/-- **[MR02, Lemma 4.1, iterated]**: for `g` monogenic on an open `Ω ∌ 0`,
`W^i (|x|^{jα} g) = ∏_{t<i} (−(j − t) α) · |x|^{(j−i)α} g` on `Ω`. -/
theorem weightedDirac_iterate_rpow_smul {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hΩ0 : ∀ x ∈ Ω, x ≠ 0)
    (hg : SmoothMonogenicOnNhd g Ω) (α : ℝ) (j i : ℕ) :
    EqOn ((weightedDirac α)^[i] (fun y => euclideanNormSq y ^ ((j : ℝ) * α / 2) • g y))
      (fun y => weightedDiracCoeff α j i • (euclideanNormSq y ^ (((j : ℝ) - i) * α / 2) • g y)) Ω := by
  obtain ⟨hgs, hgD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hg
  induction i with
  | zero =>
      intro x _
      simp [weightedDiracCoeff]
  | succ i ih =>
      intro x hx
      have hrs := (hgs.rpow_smul hΩ0 (((j : ℝ) - i) * α / 2)).differentiableAt hΩ hx
      rw [Function.iterate_succ_apply',
        weightedDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) ih) α,
        weightedDirac_const_smul_apply hrs,
        weightedDirac_rpow_smul_apply (hΩ0 x hx) (hgs.differentiableAt hΩ hx) (hgD hx), smul_smul]
      simp only [weightedDiracCoeff, Finset.prod_range_succ]
      push_cast
      congr 2
      · ring
      · congr 1; ring

/-- The coefficient vanishes once `i > j`. -/
theorem weightedDiracCoeff_eq_zero_of_lt (α : ℝ) {j i : ℕ} (h : j < i) :
    weightedDiracCoeff α j i = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

/-- The diagonal coefficient is nonzero for `α ≠ 0`. -/
theorem weightedDiracCoeff_self_ne_zero {α : ℝ} (hα : α ≠ 0) (j : ℕ) :
    weightedDiracCoeff α j j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun t ht => by
    have := Finset.mem_range.mp ht
    have : (j : ℝ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt this))
    exact mul_ne_zero (neg_ne_zero.mpr this) hα

/-- `W^i 0 = 0`. -/
theorem weightedDirac_iterate_zero (α : ℝ) (i : ℕ) :
    (weightedDirac α)^[i] (fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) =
      fun _ => 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      have h : smoothDirac (fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) x = 0 := by
        have := smoothDirac_const_smul_apply (f := fun _ : EuclideanPoint n =>
          (0 : EuclideanCliffordAlgebra n)) (x := x) (differentiableAt_const _) 0
        simpa using this
      simp [weightedDirac, smoothPosition, h]

/-- `W^i` of a finite sum of smooth functions. -/
theorem weightedDirac_iterate_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩ0 : ∀ x ∈ Ω, x ≠ 0) (hF : ∀ j ∈ s, CliffordSmoothOn (F j) Ω) (α : ℝ)
    (i : ℕ) :
    EqOn ((weightedDirac α)^[i] (fun y => ∑ j ∈ s, F j y))
      (fun y => ∑ j ∈ s, (weightedDirac α)^[i] (F j) y) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro x _
      simp only [Finset.sum_empty]
      rw [weightedDirac_iterate_zero]
  | insert a s ha ih =>
      have hsm : CliffordSmoothOn (fun y => ∑ j ∈ s, F j y) Ω := by
        have h : ∀ t ⊆ insert a s, CliffordSmoothOn (fun y => ∑ j ∈ t, F j y) Ω := by
          intro t ht
          induction t using Finset.induction_on with
          | empty => simpa using cliffordSmoothOn_const (0 : EuclideanCliffordAlgebra n) Ω
          | insert b t hb iht =>
              simp only [Finset.sum_insert hb]
              exact (hF b (ht (Finset.mem_insert_self b t))).add
                (iht ((Finset.subset_insert b t).trans ht))
        exact h s (Finset.subset_insert a s)
      intro x hx
      simp only [Finset.sum_insert ha]
      rw [weightedDirac_iterate_add hΩ hΩ0 (hF a (Finset.mem_insert_self a s)) hsm α i hx]
      dsimp only
      rw [ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)) hx]

/-- **[MR02, Theorem 4.1], corrected**: on an open set `Ω ∌ 0`, `α ≠ 0`, a smooth `f` satisfies
`W^k f = 0`, `W = |x|^{−α} x D`, exactly when `f = ∑_{j<k} |x|^{jα} g_j` with `g_j` monogenic. -/
theorem weightedDirac_iterate_eqOn_zero_iff {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hΩ0 : ∀ x ∈ Ω, x ≠ 0) {α : ℝ} (hα : α ≠ 0) (k : ℕ) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) :
    EqOn ((weightedDirac α)^[k] f) 0 Ω ↔
      ∃ g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ j < k, SmoothMonogenicOnNhd (g j) Ω) ∧
        EqOn f (fun y => ∑ j ∈ Finset.range k, euclideanNormSq y ^ ((j : ℝ) * α / 2) • g j y) Ω := by
  constructor
  · induction k generalizing f with
    | zero =>
        intro h
        exact ⟨fun _ _ => 0, fun j hj => absurd hj (Nat.not_lt_zero j), fun x hx => by
          simpa using h hx⟩
    | succ k ih =>
        intro h
        obtain ⟨h', hh'⟩ : ∃ h', h' = (weightedDirac α)^[k] f := ⟨_, rfl⟩
        have hs : CliffordSmoothOn h' Ω := by
          rw [hh']; exact hf.weightedDirac_iterate hΩ hΩ0 α k
        have hW : ∀ x ∈ Ω, weightedDirac α h' x = 0 := fun x hx => by
          have := h hx
          rwa [Function.iterate_succ_apply', ← hh'] at this
        have hD : EqOn (smoothDirac h') 0 Ω := fun x hx => by
          have h1 := hW x hx
          have hρ : euclideanNormSq x ^ (-α / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos (lt_of_le_of_ne (euclideanNormSq_nonneg x)
              (Ne.symm (euclideanNormSq_ne_zero (hΩ0 x hx)))) _).ne'
          rw [weightedDirac, smoothPosition, smul_eq_zero] at h1
          have h2 := h1.resolve_left hρ
          have h3 := congrArg (CliffordAlgebra.ι (euclideanQuadraticForm n) x * ·) h2
          simp only [mul_zero, ← mul_assoc, ι_mul_ι_eq_neg_euclideanNormSq, smul_mul_assoc,
            one_mul] at h3
          have h4 := (smul_eq_zero.mp h3).resolve_left
            (neg_ne_zero.mpr (euclideanNormSq_ne_zero (hΩ0 x hx)))
          simpa using h4
        obtain ⟨c, hc⟩ : ∃ c, c = (weightedDiracCoeff α k k)⁻¹ := ⟨_, rfl⟩
        obtain ⟨G, hG⟩ : ∃ G : EuclideanPoint n → EuclideanCliffordAlgebra n,
            G = fun y => c • h' y := ⟨_, rfl⟩
        have hGs : CliffordSmoothOn G Ω := by
          rw [hG]; exact hs.real_smul c
        have hGm : SmoothMonogenicOnNhd G Ω := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).2
          ⟨hGs, fun x hx => by
            rw [hG, smoothDirac_const_smul_apply (hs.differentiableAt hΩ hx), hD hx]
            simp⟩
        have hRs : CliffordSmoothOn (fun y => euclideanNormSq y ^ ((k : ℝ) * α / 2) • G y) Ω :=
          hGs.rpow_smul hΩ0 _
        have hf's : CliffordSmoothOn (fun y => f y +
            (-1 : ℝ) • (euclideanNormSq y ^ ((k : ℝ) * α / 2) • G y)) Ω :=
          hf.add (hRs.real_smul (-1))
        have hW' : EqOn ((weightedDirac α)^[k] (fun y => f y +
            (-1 : ℝ) • (euclideanNormSq y ^ ((k : ℝ) * α / 2) • G y))) 0 Ω := fun x hx => by
          rw [weightedDirac_iterate_add hΩ hΩ0 hf (hRs.real_smul (-1)) α k hx]
          dsimp only
          rw [weightedDirac_iterate_const_smul hΩ hΩ0 hRs α (-1) k hx]
          dsimp only
          rw [weightedDirac_iterate_rpow_smul hΩ hΩ0 hGm α k k hx]
          dsimp only
          rw [sub_self, zero_mul, zero_div, Real.rpow_zero, one_smul, hG]
          dsimp only
          rw [smul_smul, hc, smul_smul, mul_assoc, mul_inv_cancel₀ (weightedDiracCoeff_self_ne_zero hα k),
            mul_one, neg_one_smul, ← hh', Pi.zero_apply, add_neg_cancel]
        obtain ⟨g, hgm, hgf⟩ := ih hf's hW'
        refine ⟨fun j => if j = k then G else g j, fun j hj => ?_, fun x hx => ?_⟩
        · by_cases hjk : j = k
          · simp only [hjk, ite_true]; exact hGm
          · simp only [hjk, ite_false]; exact hgm j (by omega)
        · dsimp only
          rw [Finset.sum_range_succ, ite_eq_left rfl]
          rw [Finset.sum_congr rfl fun j hj => by
            rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hj))]]
          have := hgf hx
          dsimp only at this ⊢
          rw [← this]
          module
  · rintro ⟨g, hg, hfe⟩ x hx
    have hgs : ∀ j ∈ Finset.range k, CliffordSmoothOn
        (fun y => euclideanNormSq y ^ ((j : ℝ) * α / 2) • g j y) Ω := fun j hj =>
      ((smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 (hg j (Finset.mem_range.mp hj))).1.rpow_smul hΩ0 _
    rw [weightedDirac_iterate_eqOn hΩ hfe α k hx,
      weightedDirac_iterate_sum (Finset.range k) hΩ hΩ0 hgs α k hx]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [weightedDirac_iterate_rpow_smul hΩ hΩ0 (hg j (Finset.mem_range.mp hj)) α j k hx]
    dsimp only
    rw [weightedDiracCoeff_eq_zero_of_lt α (Finset.mem_range.mp hj), zero_smul]

/-- **The decomposition is unique** [MR02, Theorem 4.1, `⊕`]: if `∑_{j<k} |x|^{jα} g_j = 0` on `Ω`
with `g_j` monogenic, then every `g_j = 0` on `Ω`. -/
theorem eqOn_zero_of_sum_rpow_smul_eqOn_zero {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hΩ0 : ∀ x ∈ Ω, x ≠ 0) {α : ℝ} (hα : α ≠ 0) (k : ℕ)
    {g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : ∀ j < k, SmoothMonogenicOnNhd (g j) Ω)
    (h : EqOn (fun y => ∑ j ∈ Finset.range k, euclideanNormSq y ^ ((j : ℝ) * α / 2) • g j y) 0 Ω) :
    ∀ j < k, EqOn (g j) 0 Ω := by
  induction k with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      have hgs : ∀ j ∈ Finset.range (k + 1), CliffordSmoothOn
          (fun y => euclideanNormSq y ^ ((j : ℝ) * α / 2) • g j y) Ω := fun j hj =>
        ((smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 (hg j (Finset.mem_range.mp hj))).1.rpow_smul hΩ0 _
      have hk : EqOn (g k) 0 Ω := fun x hx => by
        have h1 := weightedDirac_iterate_eqOn hΩ h α k hx
        rw [weightedDirac_iterate_sum (Finset.range (k + 1)) hΩ hΩ0 hgs α k hx,
          show (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = fun _ => 0 from rfl,
          weightedDirac_iterate_zero] at h1
        dsimp only at h1
        rw [Finset.sum_range_succ] at h1
        rw [Finset.sum_eq_zero fun j hj => by
          rw [weightedDirac_iterate_rpow_smul hΩ hΩ0 (hg j (by
            have := Finset.mem_range.mp hj; omega)) α j k hx]
          dsimp only
          rw [weightedDiracCoeff_eq_zero_of_lt α (Finset.mem_range.mp hj), zero_smul],
          zero_add, weightedDirac_iterate_rpow_smul hΩ hΩ0 (hg k (by omega)) α k k hx] at h1
        dsimp only at h1
        rw [sub_self, zero_mul, zero_div, Real.rpow_zero, one_smul] at h1
        exact (smul_eq_zero.mp h1).resolve_left (weightedDiracCoeff_self_ne_zero hα k)
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · refine ih (fun i hi => hg i (by omega)) (fun x hx => ?_) j hj
        have h1 := h hx
        dsimp only at h1 ⊢
        rw [Finset.sum_range_succ, hk hx, Pi.zero_apply, smul_zero, add_zero] at h1
        exact h1
      · exact hk

/-- `∏_{t<k} (−(k − t) α) = (−α)ᵏ k!`. -/
theorem weightedDiracCoeff_self (α : ℝ) (k : ℕ) : weightedDiracCoeff α k k = (-α) ^ k * k.factorial := by
  rw [weightedDiracCoeff, ← Finset.prod_range_reflect]
  have h : ∀ t ∈ Finset.range k, (-((k : ℝ) - ((k - 1 - t : ℕ) : ℝ)) * α) = (-α) * ((t : ℝ) + 1) :=
    fun t ht => by
      have := Finset.mem_range.mp ht
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast
  rfl

/-- **[MR02, Lemma 4.1], corrected**: for `g` monogenic on an open `Ω ∌ 0`,
`C_k W^k (|x|^{kα} g) = g` with `C_k = ((−α)ᵏ k!)⁻¹`; the source prints `C_k = (−α)ᵏ k!`. -/
theorem weightedDirac_iterate_rpow_smul_self {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hΩ0 : ∀ x ∈ Ω, x ≠ 0)
    (hg : SmoothMonogenicOnNhd g Ω) (α : ℝ) (k : ℕ) :
    EqOn ((weightedDirac α)^[k] (fun y => euclideanNormSq y ^ ((k : ℝ) * α / 2) • g y))
      (fun y => ((-α) ^ k * k.factorial) • g y) Ω := fun x hx => by
  rw [weightedDirac_iterate_rpow_smul hΩ hΩ0 hg α k k hx]
  dsimp only
  rw [sub_self, zero_mul, zero_div, Real.rpow_zero, one_smul, weightedDiracCoeff_self]

/-- **The printed `C_k` of Lemma 4.1 fails** [MR02, Lemma 4.1, p. 1550]: at `k = 1`, `f = 1` on
`Ω = ℝⁿ ∖ {0}`, `n ≥ 1`, the printed `C₁ = −α` gives `C₁ W(|x|^α f) = α² f`, not `f`, unless
`α² = 1`. -/
theorem weightedDirac_rpow_smul_one_ne_printed (hn : 0 < n) {α : ℝ} (hα : α ^ 2 ≠ 1) :
    ¬ EqOn (fun y => ((-α) ^ 1 * (1 : ℕ).factorial) • (weightedDirac α)^[1]
        (fun y => euclideanNormSq y ^ (((1 : ℕ) : ℝ) * α / 2) • (1 : EuclideanCliffordAlgebra n)) y)
      (fun _ => (1 : EuclideanCliffordAlgebra n)) {x | x ≠ 0} := by
  intro h
  have hg : SmoothMonogenicOnNhd (fun _ => (1 : EuclideanCliffordAlgebra n)) {x | x ≠ 0} :=
    fun x _ => ⟨contDiffAt_const, by simp [smoothDirac, smoothPartial_const]⟩
  have hx : (fun _ => 1 : EuclideanPoint n) ≠ 0 := fun h0 => by simpa using congrFun h0 ⟨0, hn⟩
  have h1 := h hx
  simp only at h1
  rw [weightedDirac_iterate_rpow_smul_self isOpen_ne (fun x hx => hx) hg α 1 hx] at h1
  beta_reduce at h1
  have h2 : (α ^ 2 - 1) • (1 : EuclideanCliffordAlgebra n) = 0 := by
    linear_combination (norm := module) h1
  exact (smul_eq_zero.1 h2).elim (sub_ne_zero.2 hα) one_ne_zero

end CliffordAnalysis
