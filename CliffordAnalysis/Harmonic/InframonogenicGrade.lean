/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.InframonogenicBasic
public import CliffordAnalysis.Smooth.MultivectorDirac

/-!
# Inframonogenic `k`-vector valued functions

[MPS10, pp. 4 and 6]: the sandwich `∂ₓ F ∂ₓ` of a `k`-vector valued `F` split into its
homogeneous parts, and the generator sandwich `∑ⱼ eⱼ a eⱼ` on monomials and on `k`-vectors.

* `inframonogenicOn_iff_of_mem_euclideanGrade` — **the system of p. 4**: a `C²` `k`-vector
  valued `F` is inframonogenic in the open `Ω` iff `∂ₓ • (∂ₓ • F) = 0`,
  `∂ₓ ∧ (∂ₓ • F) − ∂ₓ • (∂ₓ ∧ F) = 0` and `∂ₓ ∧ (∂ₓ ∧ F) = 0` in `Ω`;
* `gen_mul_monomial_mul_gen_of_mem`, `gen_mul_monomial_mul_gen_of_notMem`,
  `sum_gen_mul_monomial_mul_gen` — **the first display of p. 6**:
  `eⱼ e_A eⱼ = (−1)^{|A|} e_A` for `j ∈ A`, `(−1)^{|A|+1} e_A` for `j ∉ A`, and
  `∑ⱼ eⱼ e_A eⱼ = (−1)^{|A|}(2|A| − m) e_A`;
* `sum_gen_mul_mul_gen_eq_of_mem_euclideanGrade` — **the second display of p. 6**:
  `∑ⱼ eⱼ a eⱼ = (−1)^k(2k − m) a` for a `k`-vector `a`.

## The argument

For a `k`-vector valued `F`, `F∂ₓ = (−1)^k(∂ₓ ∧ F − ∂ₓ • F)`, so
`∂ₓ F ∂ₓ = (−1)^k((∂ₓ • (∂ₓ ∧ F) − ∂ₓ ∧ (∂ₓ • F)) + ∂ₓ ∧ (∂ₓ ∧ F) − ∂ₓ • (∂ₓ • F))`, a sum of
a `k`-, a `(k + 2)`- and a `(k − 2)`-vector (the last one vanishing for `k < 2`); it vanishes iff
each part does. The identity is proved for a globally `C²` `k`-vector valued function and moved
to `Ω` by locality (`IsGermLocal`), the local `C²` extension being projected back to grade `k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Set ClassicalAnalysis

open scoped Topology

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝐞" j:max => CliffordAlgebra.ι (euclideanQuadraticForm _) (standardBasisVector j)

/-! ### The generator sandwich on monomials and on `k`-vectors -/

/-- **[MPS10, p. 6]**: `eⱼ e_A eⱼ = (−1)^{|A|} e_A` for `j ∈ A`. -/
theorem gen_mul_monomial_mul_gen_of_mem {j : Fin m} {A : Finset (Fin m)} (hj : j ∈ A) :
    𝐞 j * euclideanCliffordMonomial m A * 𝐞 j =
      ((-1 : ℝ) ^ A.card) • euclideanCliffordMonomial m A := by
  simp only [gen_mul_monomial_mul_gen, hj, ↓reduceIte]

/-- **[MPS10, p. 6]**: `eⱼ e_A eⱼ = (−1)^{|A|+1} e_A` for `j ∉ A`. -/
theorem gen_mul_monomial_mul_gen_of_notMem {j : Fin m} {A : Finset (Fin m)} (hj : j ∉ A) :
    𝐞 j * euclideanCliffordMonomial m A * 𝐞 j =
      ((-1 : ℝ) ^ (A.card + 1)) • euclideanCliffordMonomial m A := by
  simp only [gen_mul_monomial_mul_gen, hj, ↓reduceIte]

/-- **[MPS10, p. 6]**: `∑ⱼ eⱼ a eⱼ = (−1)^k(2k − m) a` for every `k`-vector `a`; the sign form
of the paper for `sum_gen_mul_mul_gen_of_mem_euclideanGrade`. -/
theorem sum_gen_mul_mul_gen_eq_of_mem_euclideanGrade {k : ℕ} {a : EuclideanCliffordAlgebra m}
    (ha : a ∈ euclideanGrade m k) :
    ∑ j, 𝐞 j * a * 𝐞 j = ((-1 : ℝ) ^ k * (2 * k - m)) • a := by
  rw [sum_gen_mul_mul_gen_of_mem_euclideanGrade ha, pow_succ]
  congr 1
  ring

/-- **[MPS10, p. 6]**: `∑ⱼ eⱼ e_A eⱼ = (−1)^{|A|}(2|A| − m) e_A`. -/
theorem sum_gen_mul_monomial_mul_gen (A : Finset (Fin m)) :
    ∑ j, 𝐞 j * euclideanCliffordMonomial m A * 𝐞 j =
      ((-1 : ℝ) ^ A.card * (2 * A.card - m)) • euclideanCliffordMonomial m A :=
  sum_gen_mul_mul_gen_eq_of_mem_euclideanGrade (euclideanCliffordMonomial_mem_euclideanGrade A)

/-! ### The sandwich of a `k`-vector valued function -/

section Sandwich

variable {k : ℕ} {F : EuclideanPoint m → EuclideanCliffordAlgebra m}

private theorem isGermLocal_smoothDiracInner : IsGermLocal (m := m) smoothDiracInner :=
  fun _ _ _ h => Finset.sum_congr rfl fun j _ => by rw [smoothPartial_congr_of_eventuallyEq j h]

private theorem isGermLocal_smoothDiracOuter : IsGermLocal (m := m) smoothDiracOuter :=
  fun _ _ _ h => Finset.sum_congr rfl fun j _ => by rw [smoothPartial_congr_of_eventuallyEq j h]

/-- `F∂ₓ = (−1)^k(∂ₓ ∧ F − ∂ₓ • F)` for a `k`-vector valued `F`, at every point. -/
private theorem smoothRightDirac_eq_of_grade (hF : ∀ y, F y ∈ euclideanGrade m k)
    (y : EuclideanPoint m) :
    smoothRightDirac F y = ((-1 : ℝ) ^ k) • (smoothDiracOuter F y - smoothDiracInner F y) := by
  rw [← smoothRightDiracInner_add_smoothRightDiracOuter,
    smoothDiracInner_eq_smoothRightDiracInner hF y, smoothDiracOuter_eq_smoothRightDiracOuter hF y,
    pow_succ]
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> module

private theorem cliffordContDiff_smoothDiracInner
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordContDiff 2 g) : CliffordContDiff 1 (smoothDiracInner g) :=
  CliffordContDiff.sum Finset.univ fun j _ =>
    (hg.smoothPartial (k := 1) j).comp_linearMap (vectorInnerL (standardBasisVector j))

private theorem cliffordContDiff_smoothDiracOuter
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordContDiff 2 g) : CliffordContDiff 1 (smoothDiracOuter g) :=
  CliffordContDiff.sum Finset.univ fun j _ =>
    (hg.smoothPartial (k := 1) j).comp_linearMap (vectorOuterL (standardBasisVector j))

/-- The sandwich of a globally `C²` `k`-vector valued function, split by grades. -/
private theorem smoothDirac_smoothRightDirac_of_grade
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hgk : ∀ y, g y ∈ euclideanGrade m k)
    (hg : CliffordContDiff 2 g) (x : EuclideanPoint m) :
    smoothDirac (smoothRightDirac g) x = ((-1 : ℝ) ^ k) •
      (smoothDiracInner (smoothDiracOuter g) x - smoothDiracOuter (smoothDiracInner g) x +
        smoothDiracOuter (smoothDiracOuter g) x - smoothDiracInner (smoothDiracInner g) x) := by
  have hR : smoothRightDirac g = fun y => ((-1 : ℝ) ^ k) •
      (smoothDiracOuter g y + -smoothDiracInner g y) :=
    funext fun y => by rw [smoothRightDirac_eq_of_grade hgk y, sub_eq_add_neg]
  have hG := (cliffordContDiff_smoothDiracOuter hg).differentiable_cliffordCoordinates x
  have hH := (cliffordContDiff_smoothDiracInner hg).differentiable_cliffordCoordinates x
  have hH' : DifferentiableAt ℝ (cliffordCoordinates fun y => -smoothDiracInner g y) x :=
    ((cliffordContDiff_smoothDiracInner hg).comp_linearMap
      (-LinearMap.id)).differentiable_cliffordCoordinates x
  have hGH : DifferentiableAt ℝ
      (cliffordCoordinates fun y => smoothDiracOuter g y + -smoothDiracInner g y) x := by
    rw [cliffordCoordinates_add]
    exact hG.add hH'
  rw [hR, smoothDirac_const_smul_apply hGH, smoothDirac_add_apply hG hH',
    smoothDirac_neg_apply hH, ← smoothDiracInner_add_smoothDiracOuter,
    ← smoothDiracInner_add_smoothDiracOuter]
  congr 1
  abel

/-- The sandwich of a `C²` `k`-vector valued function on an open set, split by grades. -/
private theorem smoothDirac_smoothRightDirac_of_grade_of_mem
    (hF : ∀ y, F y ∈ euclideanGrade m k) {Ω : Set (EuclideanPoint m)}
    (hC : CliffordContDiffOn 2 F Ω) (hΩ : IsOpen Ω) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    smoothDirac (smoothRightDirac F) x = ((-1 : ℝ) ^ k) •
      (smoothDiracInner (smoothDiracOuter F) x - smoothDiracOuter (smoothDiracInner F) x +
        smoothDiracOuter (smoothDiracOuter F) x - smoothDiracInner (smoothDiracInner F) x) := by
  obtain ⟨g, hg, hFg⟩ := hC.exists_cliffordContDiff_eventuallyEq hΩ hx
  set g' : EuclideanPoint m → EuclideanCliffordAlgebra m := fun y => gradeProj m k (g y)
  have hg' : CliffordContDiff 2 g' := hg.comp_linearMap _
  have hFg' : F =ᶠ[𝓝 x] g' := hFg.mono fun y hy => by
    simp only [g', ← hy, gradeProj_of_mem (hF y)]
  have e1 : smoothDirac (smoothRightDirac F) x = smoothDirac (smoothRightDirac g') x :=
    (IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac) hFg'
  have e2 : smoothDiracInner (smoothDiracOuter F) x = smoothDiracInner (smoothDiracOuter g') x :=
    (isGermLocal_smoothDiracInner.comp isGermLocal_smoothDiracOuter) hFg'
  have e3 : smoothDiracOuter (smoothDiracInner F) x = smoothDiracOuter (smoothDiracInner g') x :=
    (isGermLocal_smoothDiracOuter.comp isGermLocal_smoothDiracInner) hFg'
  have e4 : smoothDiracOuter (smoothDiracOuter F) x = smoothDiracOuter (smoothDiracOuter g') x :=
    (isGermLocal_smoothDiracOuter.comp isGermLocal_smoothDiracOuter) hFg'
  have e5 : smoothDiracInner (smoothDiracInner F) x = smoothDiracInner (smoothDiracInner g') x :=
    (isGermLocal_smoothDiracInner.comp isGermLocal_smoothDiracInner) hFg'
  rw [e1, e2, e3, e4, e5]
  exact smoothDirac_smoothRightDirac_of_grade (fun y => gradeProj_mem k (g y)) hg' x

/-- A `k`-vector plus a `(k + 2)`-vector minus a `(k − 2)`-vector (zero if `k < 2`) vanishes
only if all three do. -/
private theorem eq_zero_of_add_sub_eq_zero {a b c : EuclideanCliffordAlgebra m}
    (ha : a ∈ euclideanGrade m k) (hb : b ∈ euclideanGrade m (k + 2))
    (hc : c ∈ euclideanGrade m (k - 2)) (hc0 : k < 2 → c = 0) (h : a + b - c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc' : gradeProj m k c = 0 ∧ gradeProj m (k + 2) c = 0 := by
    rcases lt_or_ge k 2 with hk | hk
    · simp [hc0 hk]
    · exact ⟨gradeProj_of_mem_of_ne hc (by omega), gradeProj_of_mem_of_ne hc (by omega)⟩
  have h1 := congrArg (gradeProj m k) h
  have h2 := congrArg (gradeProj m (k + 2)) h
  rw [map_sub, map_add, map_zero, gradeProj_of_mem ha, gradeProj_of_mem_of_ne hb (by omega),
    hc'.1, add_zero, sub_zero] at h1
  rw [map_sub, map_add, map_zero, gradeProj_of_mem hb, gradeProj_of_mem_of_ne ha (by omega),
    hc'.2, zero_add, sub_zero] at h2
  rw [h1, h2, zero_add, zero_sub, neg_eq_zero] at h
  exact ⟨h1, h2, h⟩

/-- **[MPS10, p. 4]**: a `C²` `k`-vector valued `F` is inframonogenic in the open `Ω` iff it
satisfies the system `∂ₓ • (∂ₓ • F) = 0`, `∂ₓ ∧ (∂ₓ • F) − ∂ₓ • (∂ₓ ∧ F) = 0`,
`∂ₓ ∧ (∂ₓ ∧ F) = 0` in `Ω`. These are the `(k − 2)`-, `k`- and `(k + 2)`-vector parts of
`(−1)^k ∂ₓ F ∂ₓ`. -/
theorem inframonogenicOn_iff_of_mem_euclideanGrade {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    (hF : ∀ y, F y ∈ euclideanGrade m k) (hC : CliffordContDiffOn 2 F Ω) :
    InframonogenicOn F Ω ↔ ∀ y ∈ Ω, smoothDiracInner (smoothDiracInner F) y = 0 ∧
      smoothDiracOuter (smoothDiracInner F) y - smoothDiracInner (smoothDiracOuter F) y = 0 ∧
      smoothDiracOuter (smoothDiracOuter F) y = 0 := by
  unfold InframonogenicOn
  simp only [hC, true_and]
  refine forall₂_congr fun y hy => ?_
  rw [smoothDirac_smoothRightDirac_of_grade_of_mem hF hC hΩ hy, smul_eq_zero,
    or_iff_right (pow_ne_zero _ (by norm_num))]
  have hIF := smoothDiracInner_mem_euclideanGrade hF
  have hOF := smoothDiracOuter_mem_euclideanGrade hF
  have hIO : smoothDiracInner (smoothDiracOuter F) y ∈ euclideanGrade m k := by
    simpa using smoothDiracInner_mem_euclideanGrade hOF y
  have hOI : smoothDiracOuter (smoothDiracInner F) y ∈ euclideanGrade m k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : smoothDiracInner F = fun _ => 0 := funext (smoothDiracInner_of_grade_zero hF)
      simp [h0, smoothDiracOuter, smoothPartial_const, vectorOuter]
    · have := smoothDiracOuter_mem_euclideanGrade hIF y
      rwa [Nat.sub_add_cancel hk] at this
  have hOO : smoothDiracOuter (smoothDiracOuter F) y ∈ euclideanGrade m (k + 2) :=
    smoothDiracOuter_mem_euclideanGrade hOF y
  have hII : smoothDiracInner (smoothDiracInner F) y ∈ euclideanGrade m (k - 2) := by
    have := smoothDiracInner_mem_euclideanGrade hIF y
    rwa [Nat.sub_sub] at this
  have hII0 : k < 2 → smoothDiracInner (smoothDiracInner F) y = 0 := fun hk =>
    smoothDiracInner_of_grade_zero (fun z => (show k - 1 = 0 by omega) ▸ hIF z) y
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ :=
      eq_zero_of_add_sub_eq_zero (Submodule.sub_mem _ hIO hOI) hOO hII hII0 h
    exact ⟨h3, by rw [← neg_sub, h1, neg_zero], h2⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h3, sub_eq_zero.mp h2]
    simp

end Sandwich

end CliffordAnalysis
