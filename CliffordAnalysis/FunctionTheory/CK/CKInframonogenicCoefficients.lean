/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenic

/-!
# The coefficients of the inframonogenic Cauchy–Kowalevski series

[MPS09, §2, pp. 3–4]. For `Cl_{0,m}`-valued `A₀`, `A₁` on `ℝᵐ` the formal series
`F(x) = ∑ₙ x₀ⁿ Aₙ(x)` is inframonogenic iff
`Aₙ₊₂ = −1/((n + 2)(n + 1)) ((n + 1)(∂ₓAₙ₊₁ + Aₙ₊₁∂ₓ) + ∂ₓAₙ∂ₓ)`, whose solution is (4):

`Aₙ = (−1)ⁿ⁺¹/n! (∑_{j=0}^{n−2} ∂ₓ^{n−j−1} A₀ ∂ₓ^{j+1} + ∑_{j=0}^{n−1} ∂ₓ^{n−j−1} A₁ ∂ₓ^j)`, `n ≥ 2`.

Here `∂ₓⁱ f ∂ₓʲ` is `smoothDiracSandwich i j f = ∂ₓⁱ(f∂ₓʲ)`, the coefficients are
`inframonogenicCKCoeff A₀ A₁ n` (`A₀` for `n = 0`, formula (4) for `n ≥ 1`, which gives `A₁` for
`n = 1`), and the series (5) is `inframonogenicCK A₀ A₁`.

## Main results

* `inframonogenicCKCoeff_recurrence` — on an open `Ω` where `A₀`, `A₁` are smooth, the
  coefficients (4) satisfy the recurrence;
* `eqOn_inframonogenicCKCoeff_of_recurrence` — **[MPS09, p. 3, (4)]**: every solution of the
  recurrence with the data `A₀`, `A₁` is given by (4) ("easily proved by induction");
* `inframonogenicCK_eq_of_hasSum` — the series (5) is `∑ₙ x₀ⁿ Aₙ` where the latter converges;
* `inframonogenicCKCoeff_neg_smoothDirac` — for `A₁ = −∂ₓA₀`, `Aₙ = (−1)ⁿ/n! ∂ₓⁿA₀`, and for
  `A₁ = −A₀∂ₓ`, `Aₙ = (−1)ⁿ/n! A₀∂ₓⁿ` (`inframonogenicCKCoeff_neg_smoothRightDirac`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## `∂ₓⁱ f ∂ₓʲ` -/

/-- `∂ₓⁱ f ∂ₓʲ = ∂ₓⁱ (f ∂ₓʲ)`. -/
def smoothDiracSandwich (i j : ℕ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  smoothDirac^[i] (smoothRightDirac^[j] f)

section Local

variable {Ω : Set (EuclideanPoint n)} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}

theorem cliffordSmoothOn_iterate_smoothDirac (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) (i : ℕ) :
    CliffordSmoothOn (smoothDirac^[i] f) Ω := by
  induction i with
  | zero => exact hf
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.smoothDirac hΩ

theorem cliffordSmoothOn_iterate_smoothRightDirac (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    (j : ℕ) : CliffordSmoothOn (smoothRightDirac^[j] f) Ω := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.smoothRightDirac hΩ

theorem cliffordSmoothOn_smoothDiracSandwich (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    (i j : ℕ) : CliffordSmoothOn (smoothDiracSandwich i j f) Ω :=
  cliffordSmoothOn_iterate_smoothDirac (cliffordSmoothOn_iterate_smoothRightDirac hf hΩ j) hΩ i

/-- `∂ₓ(f∂ₓ) = (∂ₓf)∂ₓ` on an open set where `f` is smooth. -/
theorem smoothDirac_smoothRightDirac_eqOn (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    EqOn (smoothDirac (smoothRightDirac f)) (smoothRightDirac (smoothDirac f)) Ω :=
  IsGermLocal.eqOn (T := fun g => smoothDirac (smoothRightDirac g))
    (U := fun g => smoothRightDirac (smoothDirac g))
    (IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac)
    (IsGermLocal.smoothRightDirac.comp IsGermLocal.smoothDirac)
    (fun _ hg => smoothDirac_smoothRightDirac_comm hg) hf hΩ

/-- `(∂ₓⁱ f)∂ₓ = ∂ₓⁱ(f∂ₓ)` on an open set where `f` is smooth. -/
theorem smoothRightDirac_iterate_smoothDirac_eqOn (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    (i : ℕ) :
    EqOn (smoothRightDirac (smoothDirac^[i] f)) (smoothDirac^[i] (smoothRightDirac f)) Ω := by
  induction i with
  | zero => exact fun _ _ => rfl
  | succ i ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← smoothDirac_smoothRightDirac_eqOn (cliffordSmoothOn_iterate_smoothDirac hf hΩ i) hΩ hx]
    exact smoothDirac_eqOn_of_eqOn hΩ ih hx

/-- `(∂ₓⁱ f ∂ₓʲ)∂ₓ = ∂ₓⁱ f ∂ₓʲ⁺¹` on an open set where `f` is smooth. -/
theorem smoothRightDirac_smoothDiracSandwich_eqOn (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    (i j : ℕ) :
    EqOn (smoothRightDirac (smoothDiracSandwich i j f)) (smoothDiracSandwich i (j + 1) f) Ω :=
  fun x hx => by
    rw [smoothDiracSandwich, smoothRightDirac_iterate_smoothDirac_eqOn
      (cliffordSmoothOn_iterate_smoothRightDirac hf hΩ j) hΩ i hx, smoothDiracSandwich,
      Function.iterate_succ_apply']

/-- `∂ₓ(∂ₓⁱ f ∂ₓʲ) = ∂ₓⁱ⁺¹ f ∂ₓʲ`; true by definition. -/
theorem smoothDirac_smoothDiracSandwich (i j : ℕ) :
    smoothDirac (smoothDiracSandwich i j f) = smoothDiracSandwich (i + 1) j f := by
  rw [smoothDiracSandwich, smoothDiracSandwich, Function.iterate_succ_apply']

end Local

/-! ## Linearity at a point -/

section Linear

variable {x : EuclideanPoint n}

private theorem rd_add {u v : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hv : DifferentiableAt ℝ (cliffordCoordinates v) x) :
    smoothRightDirac (fun y => u y + v y) x = smoothRightDirac u x + smoothRightDirac v x := by
  simp only [smoothRightDirac, smoothPartial_add_apply _ hu hv, add_mul, Finset.sum_add_distrib]

private theorem rd_smul {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : DifferentiableAt ℝ (cliffordCoordinates u) x) (c : ℝ) :
    smoothRightDirac (fun y => c • u y) x = c • smoothRightDirac u x := by
  simp only [smoothRightDirac, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => c • u y) = fun y =>
      (c • LinearMap.id : EuclideanCliffordAlgebra n →ₗ[ℝ] _) (u y) from rfl,
    smoothPartial_comp_linearMap_apply i _ hu]
  simp

private theorem diff_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (cliffordCoordinates (f i)) x) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => ∑ i ∈ s, f i y) x := by
  rw [cliffordCoordinates_finset_sum]
  exact DifferentiableAt.sum fun i hi => hf i hi

private theorem rd_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (cliffordCoordinates (f i)) x) :
    smoothRightDirac (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, smoothRightDirac (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [smoothRightDirac, smoothPartial_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [rd_add (hf a (Finset.mem_insert_self a s))
      (diff_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem ld_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (cliffordCoordinates (f i)) x) :
    smoothDirac (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, smoothDirac (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [smoothDirac, smoothPartial_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [smoothDirac_add_apply (hf a (Finset.mem_insert_self a s))
      (diff_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end Linear

/-! ## The coefficients (4) -/

/-- **[MPS09, p. 3, (4)]**: `A₀` for `n = 0`, and for `n ≥ 1`
`Aₙ = (−1)ⁿ⁺¹/n! (∑_{j=0}^{n−2} ∂ₓ^{n−j−1} A₀ ∂ₓ^{j+1} + ∑_{j=0}^{n−1} ∂ₓ^{n−j−1} A₁ ∂ₓ^j)`,
which is `A₁` for `n = 1` (`inframonogenicCKCoeff_one`). -/
def inframonogenicCKCoeff (A₀ A₁ : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n
  | 0 => A₀
  | k + 1 => fun x => ((-1 : ℝ) ^ (k + 2) / ((k + 1)! : ℝ)) •
      (∑ j ∈ range k, smoothDiracSandwich (k - j) (j + 1) A₀ x +
        ∑ j ∈ range (k + 1), smoothDiracSandwich (k - j) j A₁ x)

variable {A₀ A₁ : EuclideanPoint n → EuclideanCliffordAlgebra n}

@[simp]
theorem inframonogenicCKCoeff_zero : inframonogenicCKCoeff A₀ A₁ 0 = A₀ := rfl

@[simp]
theorem inframonogenicCKCoeff_one : inframonogenicCKCoeff A₀ A₁ 1 = A₁ := by
  funext x
  simp [inframonogenicCKCoeff, smoothDiracSandwich]

/-- The `n!`-multiple `n! Aₙ` of the coefficients. -/
private def scaled (A₀ A₁ : EuclideanPoint n → EuclideanCliffordAlgebra n) (k : ℕ) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => ((k ! : ℕ) : ℝ) • inframonogenicCKCoeff A₀ A₁ k x

private theorem scaled_zero : scaled A₀ A₁ 0 = A₀ := by
  funext x; simp [scaled]

private theorem scaled_one : scaled A₀ A₁ 1 = A₁ := by
  funext x; simp [scaled]

private theorem scaled_succ (k : ℕ) (x : EuclideanPoint n) :
    scaled A₀ A₁ (k + 1) x = ((-1 : ℝ) ^ (k + 2)) •
      (∑ j ∈ range k, smoothDiracSandwich (k - j) (j + 1) A₀ x +
        ∑ j ∈ range (k + 1), smoothDiracSandwich (k - j) j A₁ x) := by
  simp only [scaled, inframonogenicCKCoeff, smul_smul]
  congr 1
  have : ((k + 1)! : ℝ) ≠ 0 := by positivity
  field_simp

section Recurrence

variable {Ω : Set (EuclideanPoint n)}

private theorem dAt {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω)
    (hΩ : IsOpen Ω) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (cliffordCoordinates f) x :=
  (hf.cliffordSmoothAt hΩ hx).differentiableAt (by simp)

/-- `∂ₓ` of a signed combination `σ (∑ fⱼ + ∑ gⱼ)` of smooth functions. -/
private theorem ld_comb {f g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n} (a b : ℕ) (σ : ℝ)
    {x : EuclideanPoint n} (hf : ∀ j, DifferentiableAt ℝ (cliffordCoordinates (f j)) x)
    (hg : ∀ j, DifferentiableAt ℝ (cliffordCoordinates (g j)) x) :
    smoothDirac (fun y => σ • (∑ j ∈ range a, f j y + ∑ j ∈ range b, g j y)) x =
      σ • (∑ j ∈ range a, smoothDirac (f j) x + ∑ j ∈ range b, smoothDirac (g j) x) := by
  have h1 := diff_sum (range a) fun j _ => hf j
  have h2 := diff_sum (range b) fun j _ => hg j
  rw [smoothDirac_const_smul_apply (by rw [cliffordCoordinates_add]; exact h1.add h2),
    smoothDirac_add_apply h1 h2, ld_sum _ fun j _ => hf j, ld_sum _ fun j _ => hg j]

private theorem rd_comb {f g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n} (a b : ℕ) (σ : ℝ)
    {x : EuclideanPoint n} (hf : ∀ j, DifferentiableAt ℝ (cliffordCoordinates (f j)) x)
    (hg : ∀ j, DifferentiableAt ℝ (cliffordCoordinates (g j)) x) :
    smoothRightDirac (fun y => σ • (∑ j ∈ range a, f j y + ∑ j ∈ range b, g j y)) x =
      σ • (∑ j ∈ range a, smoothRightDirac (f j) x + ∑ j ∈ range b, smoothRightDirac (g j) x) := by
  have h1 := diff_sum (range a) fun j _ => hf j
  have h2 := diff_sum (range b) fun j _ => hg j
  rw [rd_smul (by rw [cliffordCoordinates_add]; exact h1.add h2),
    rd_add h1 h2, rd_sum _ fun j _ => hf j, rd_sum _ fun j _ => hg j]

/-- **The coefficients (4) satisfy the recurrence**, in the form `n! Aₙ`: on an open `Ω` where
`A₀`, `A₁` are smooth, `φₖ₊₂ = −(∂ₓφₖ₊₁ + φₖ₊₁∂ₓ) − ∂ₓ(φₖ∂ₓ)` for `φₖ = k! Aₖ`. -/
private theorem scaled_recurrence (hΩ : IsOpen Ω) (hA₀ : CliffordSmoothOn A₀ Ω)
    (hA₁ : CliffordSmoothOn A₁ Ω) (k : ℕ) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    scaled A₀ A₁ (k + 2) x =
      -(smoothDirac (scaled A₀ A₁ (k + 1)) x + smoothRightDirac (scaled A₀ A₁ (k + 1)) x) -
        smoothDirac (smoothRightDirac (scaled A₀ A₁ k)) x := by
  have hS₀ : ∀ i j, CliffordSmoothOn (smoothDiracSandwich i j A₀) Ω := fun i j =>
    cliffordSmoothOn_smoothDiracSandwich hA₀ hΩ i j
  have hS₁ : ∀ i j, CliffordSmoothOn (smoothDiracSandwich i j A₁) Ω := fun i j =>
    cliffordSmoothOn_smoothDiracSandwich hA₁ hΩ i j
  have hfun : ∀ k, scaled A₀ A₁ (k + 1) = fun y => ((-1 : ℝ) ^ (k + 2)) •
      (∑ j ∈ range k, smoothDiracSandwich (k - j) (j + 1) A₀ y +
        ∑ j ∈ range (k + 1), smoothDiracSandwich (k - j) j A₁ y) := fun k =>
    funext (scaled_succ k)
  -- the right operator of `φₖ₊₁` on `Ω`
  have hR : ∀ k, EqOn (smoothRightDirac (scaled A₀ A₁ (k + 1))) (fun y => ((-1 : ℝ) ^ (k + 2)) •
      (∑ j ∈ range k, smoothDiracSandwich (k - j) (j + 2) A₀ y +
        ∑ j ∈ range (k + 1), smoothDiracSandwich (k - j) (j + 1) A₁ y)) Ω := fun k y hy => by
    rw [hfun k, rd_comb _ _ _ (fun j => dAt (hS₀ _ _) hΩ hy) (fun j => dAt (hS₁ _ _) hΩ hy)]
    simp only [smoothRightDirac_smoothDiracSandwich_eqOn hA₀ hΩ _ _ hy,
      smoothRightDirac_smoothDiracSandwich_eqOn hA₁ hΩ _ _ hy]
  cases k with
  | zero =>
    rw [scaled_succ, scaled_one, scaled_zero]
    simp only [zero_add, range_one, sum_singleton, Finset.sum_range_succ]
    simp only [smoothDiracSandwich, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id]
    norm_num
    abel
  | succ k =>
    rw [scaled_succ, hR (k + 1) hx, smoothDirac_eqOn_of_eqOn hΩ (hR k) hx, hfun (k + 1),
      ld_comb _ _ _ (fun j => dAt (hS₀ _ _) hΩ hx) (fun j => dAt (hS₁ _ _) hΩ hx),
      ld_comb _ _ _ (fun j => dAt (hS₀ _ _) hΩ hx) (fun j => dAt (hS₁ _ _) hΩ hx)]
    simp only [smoothDirac_smoothDiracSandwich]
    -- split off the last terms and normalize the indices
    rw [Finset.sum_range_succ (fun j => smoothDiracSandwich (k + 2 - j) (j + 1) A₀ x) (k + 1),
      Finset.sum_range_succ (fun j => smoothDiracSandwich (k + 2 - j) j A₁ x) (k + 2),
      Finset.sum_range_succ (fun j => smoothDiracSandwich (k + 1 - j) (j + 2) A₀ x) k,
      Finset.sum_range_succ (fun j => smoothDiracSandwich (k + 1 - j) (j + 1) A₁ x) (k + 1)]
    have e1 : ∑ j ∈ range (k + 1), smoothDiracSandwich (k + 1 - j + 1) (j + 1) A₀ x =
        ∑ j ∈ range (k + 1), smoothDiracSandwich (k + 2 - j) (j + 1) A₀ x :=
      Finset.sum_congr rfl fun j hj => by
        rw [show k + 1 - j + 1 = k + 2 - j by have := Finset.mem_range.1 hj; omega]
    have e2 : ∑ j ∈ range (k + 1 + 1), smoothDiracSandwich (k + 1 - j + 1) j A₁ x =
        ∑ j ∈ range (k + 2), smoothDiracSandwich (k + 2 - j) j A₁ x :=
      Finset.sum_congr rfl fun j hj => by
        rw [show k + 1 - j + 1 = k + 2 - j by have := Finset.mem_range.1 hj; omega]
    have e3 : ∑ j ∈ range k, smoothDiracSandwich (k - j + 1) (j + 2) A₀ x =
        ∑ j ∈ range k, smoothDiracSandwich (k + 1 - j) (j + 2) A₀ x :=
      Finset.sum_congr rfl fun j hj => by
        rw [show k - j + 1 = k + 1 - j by have := Finset.mem_range.1 hj; omega]
    have e4 : ∑ j ∈ range (k + 1), smoothDiracSandwich (k - j + 1) (j + 1) A₁ x =
        ∑ j ∈ range (k + 1), smoothDiracSandwich (k + 1 - j) (j + 1) A₁ x :=
      Finset.sum_congr rfl fun j hj => by
        rw [show k - j + 1 = k + 1 - j by have := Finset.mem_range.1 hj; omega]
    rw [e1, e2, e3, e4]
    simp only [show k + 2 - (k + 1) = 1 by omega, show k + 2 - (k + 2) = 0 by omega,
      show k + 1 - k = 1 by omega, show k + 1 - (k + 1) = 0 by omega,
      show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, pow_succ]
    module

/-- **Uniqueness for the recurrence**: two families satisfying
`φₖ₊₂ = −(∂ₓφₖ₊₁ + φₖ₊₁∂ₓ) − ∂ₓ(φₖ∂ₓ)` on an open `O` with the same `φ₀`, `φ₁` on `O` agree on
`O`. -/
theorem eqOn_of_sandwich_recurrence {O : Set (EuclideanPoint n)} (hO : IsOpen O)
    {u v : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : ∀ k, ∀ x ∈ O, u (k + 2) x =
      -(smoothDirac (u (k + 1)) x + smoothRightDirac (u (k + 1)) x) -
        smoothDirac (smoothRightDirac (u k)) x)
    (hv : ∀ k, ∀ x ∈ O, v (k + 2) x =
      -(smoothDirac (v (k + 1)) x + smoothRightDirac (v (k + 1)) x) -
        smoothDirac (smoothRightDirac (v k)) x)
    (h₀ : EqOn (u 0) (v 0) O) (h₁ : EqOn (u 1) (v 1) O) (k : ℕ) : EqOn (u k) (v k) O := by
  have key : ∀ k, EqOn (u k) (v k) O ∧ EqOn (u (k + 1)) (v (k + 1)) O := by
    intro k
    induction k with
    | zero => exact ⟨h₀, h₁⟩
    | succ k ih =>
      refine ⟨ih.2, fun x hx => ?_⟩
      rw [hu k x hx, hv k x hx, smoothDirac_eqOn_of_eqOn hO ih.2 hx,
        smoothRightDirac_eqOn_of_eqOn hO ih.2 hx,
        smoothDirac_eqOn_of_eqOn hO (smoothRightDirac_eqOn_of_eqOn hO ih.1) hx]
  exact (key k).1

/-- **The coefficients (4) satisfy the recurrence**, in the form `n! Aₙ`, on an open `Ω` where
`A₀`, `A₁` are smooth. -/
theorem factorial_smul_inframonogenicCKCoeff_recurrence (hΩ : IsOpen Ω)
    (hA₀ : CliffordSmoothOn A₀ Ω) (hA₁ : CliffordSmoothOn A₁ Ω) (k : ℕ) {x : EuclideanPoint n}
    (hx : x ∈ Ω) :
    ((k + 2)! : ℝ) • inframonogenicCKCoeff A₀ A₁ (k + 2) x =
      -(smoothDirac (fun y => ((k + 1)! : ℝ) • inframonogenicCKCoeff A₀ A₁ (k + 1) y) x +
        smoothRightDirac (fun y => ((k + 1)! : ℝ) • inframonogenicCKCoeff A₀ A₁ (k + 1) y) x) -
        smoothDirac (smoothRightDirac fun y => (k ! : ℝ) • inframonogenicCKCoeff A₀ A₁ k y) x :=
  scaled_recurrence hΩ hA₀ hA₁ k hx

/-- **Every solution of the recurrence, in the form `n! Aₙ`, is given by (4)**: a family `u` with
`u₀ = A₀`, `u₁ = A₁` and `uₖ₊₂ = −(∂ₓuₖ₊₁ + uₖ₊₁∂ₓ) − ∂ₓ(uₖ∂ₓ)` on `Ω` is `k! Aₖ` there. -/
theorem eqOn_factorial_smul_inframonogenicCKCoeff (hΩ : IsOpen Ω) (hA₀ : CliffordSmoothOn A₀ Ω)
    (hA₁ : CliffordSmoothOn A₁ Ω) {u : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : ∀ k, ∀ x ∈ Ω, u (k + 2) x =
      -(smoothDirac (u (k + 1)) x + smoothRightDirac (u (k + 1)) x) -
        smoothDirac (smoothRightDirac (u k)) x)
    (h₀ : EqOn (u 0) A₀ Ω) (h₁ : EqOn (u 1) A₁ Ω) (k : ℕ) :
    EqOn (u k) (fun x => (k ! : ℝ) • inframonogenicCKCoeff A₀ A₁ k x) Ω :=
  eqOn_of_sandwich_recurrence hΩ hu (fun k x hx => scaled_recurrence hΩ hA₀ hA₁ k hx)
    (fun x hx => by rw [h₀ hx, scaled_zero]) (fun x hx => by rw [h₁ hx, scaled_one]) k

private theorem dAt' {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (cliffordCoordinates f) x :=
  dAt hf hΩ hx

/-- `∂ₓ((c f)∂ₓ) = c ∂ₓ(f∂ₓ)` on an open set where `f` is smooth. -/
private theorem ldrd_smul {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) (c : ℝ) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    smoothDirac (smoothRightDirac fun y => c • f y) x =
      c • smoothDirac (smoothRightDirac f) x := by
  have h : EqOn (smoothRightDirac fun y => c • f y) (fun y => c • smoothRightDirac f y) Ω :=
    fun y hy => rd_smul (dAt hf hΩ hy) c
  rw [smoothDirac_eqOn_of_eqOn hΩ h hx,
    smoothDirac_const_smul_apply (dAt (hf.smoothRightDirac hΩ) hΩ hx)]

/-- **[MPS09, p. 3, (4)]**: if `Aₙ₊₂ = −1/((n + 2)(n + 1)) ((n + 1)(∂ₓAₙ₊₁ + Aₙ₊₁∂ₓ) + ∂ₓAₙ∂ₓ)`
on `Ω`, with `A₀`, `A₁` the data, then `Aₙ` is given by (4). -/
theorem eqOn_inframonogenicCKCoeff_of_recurrence (hΩ : IsOpen Ω) (hA₀ : CliffordSmoothOn A₀ Ω)
    (hA₁ : CliffordSmoothOn A₁ Ω) {A : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hA : ∀ k, CliffordSmoothOn (A k) Ω) (h₀ : EqOn (A 0) A₀ Ω) (h₁ : EqOn (A 1) A₁ Ω)
    (hrec : ∀ k, ∀ x ∈ Ω, A (k + 2) x =
      -(1 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) • (((k : ℝ) + 1) •
        (smoothDirac (A (k + 1)) x + smoothRightDirac (A (k + 1)) x) +
          smoothDirac (smoothRightDirac (A k)) x)) (k : ℕ) :
    EqOn (A k) (inframonogenicCKCoeff A₀ A₁ k) Ω := by
  set u : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n := fun k x => (k ! : ℝ) • A k x
  have hu : ∀ k, ∀ x ∈ Ω, u (k + 2) x =
      -(smoothDirac (u (k + 1)) x + smoothRightDirac (u (k + 1)) x) -
        smoothDirac (smoothRightDirac (u k)) x := fun k x hx => by
    simp only [u]
    rw [smoothDirac_const_smul_apply (dAt (hA _) hΩ hx), rd_smul (dAt (hA _) hΩ hx),
      ldrd_smul (hA k) hΩ _ hx, hrec k x hx, smul_smul, Nat.factorial_succ (k + 1),
      Nat.factorial_succ k]
    push_cast
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hc : ((k : ℝ) + 1 + 1) * (((k : ℝ) + 1) * (k ! : ℝ)) *
        -(1 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) = -(k ! : ℝ) := by
      field_simp
      ring
    rw [hc]
    simp only [smul_add, neg_smul, smul_smul]
    abel_nf
    module
  have key := eqOn_factorial_smul_inframonogenicCKCoeff hΩ hA₀ hA₁ hu
    (fun x hx => by simp [u, h₀ hx]) (fun x hx => by simp [u, h₁ hx]) k
  intro x hx
  have h := key hx
  simp only [u] at h
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  exact (smul_right_injective _ hk) h

/-- **[MPS09, p. 4]**: for `A₁ = −∂ₓA₀`, `Aₙ = (−1)ⁿ/n! ∂ₓⁿA₀` on an open set where `A₀` is
smooth. -/
theorem eqOn_inframonogenicCKCoeff_neg_smoothDirac (hΩ : IsOpen Ω) (hA₀ : CliffordSmoothOn A₀ Ω)
    (k : ℕ) :
    EqOn (inframonogenicCKCoeff A₀ (fun x => -smoothDirac A₀ x) k)
      (fun x => ((-1 : ℝ) ^ k / k !) • (smoothDirac^[k] A₀) x) Ω := by
  have hA₁ : CliffordSmoothOn (fun x => -smoothDirac A₀ x) Ω := (hA₀.smoothDirac hΩ).neg
  set u : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun k x => ((-1 : ℝ) ^ k) • (smoothDirac^[k] A₀) x
  have hD : ∀ k, CliffordSmoothOn (smoothDirac^[k] A₀) Ω :=
    cliffordSmoothOn_iterate_smoothDirac hA₀ hΩ
  have hu : ∀ k, ∀ x ∈ Ω, u (k + 2) x =
      -(smoothDirac (u (k + 1)) x + smoothRightDirac (u (k + 1)) x) -
        smoothDirac (smoothRightDirac (u k)) x := fun k x hx => by
    simp only [u]
    have hc : smoothRightDirac (smoothDirac^[k + 1] A₀) x =
        smoothDirac (smoothRightDirac (smoothDirac^[k] A₀)) x := by
      rw [Function.iterate_succ_apply']
      exact (smoothDirac_smoothRightDirac_eqOn (hD k) hΩ hx).symm
    rw [smoothDirac_const_smul_apply (dAt (hD _) hΩ hx), rd_smul (dAt (hD _) hΩ hx),
      ldrd_smul (hD k) hΩ _ hx, hc, Function.iterate_succ_apply' _ (k + 1), pow_succ, pow_succ]
    module
  have key := eqOn_factorial_smul_inframonogenicCKCoeff hΩ hA₀ hA₁ hu
    (fun x _ => by simp [u]) (fun x _ => by simp [u]) k
  intro x hx
  have h := key hx
  simp only [u] at h
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  beta_reduce
  rw [div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ hk, one_smul]

/-- **[MPS09, p. 4]**: for `A₁ = −A₀∂ₓ`, `Aₙ = (−1)ⁿ/n! A₀∂ₓⁿ` on an open set where `A₀` is
smooth. -/
theorem eqOn_inframonogenicCKCoeff_neg_smoothRightDirac (hΩ : IsOpen Ω)
    (hA₀ : CliffordSmoothOn A₀ Ω) (k : ℕ) :
    EqOn (inframonogenicCKCoeff A₀ (fun x => -smoothRightDirac A₀ x) k)
      (fun x => ((-1 : ℝ) ^ k / k !) • (smoothRightDirac^[k] A₀) x) Ω := by
  have hA₁ : CliffordSmoothOn (fun x => -smoothRightDirac A₀ x) Ω :=
    (hA₀.smoothRightDirac hΩ).neg
  set u : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun k x => ((-1 : ℝ) ^ k) • (smoothRightDirac^[k] A₀) x
  have hD : ∀ k, CliffordSmoothOn (smoothRightDirac^[k] A₀) Ω :=
    cliffordSmoothOn_iterate_smoothRightDirac hA₀ hΩ
  have hu : ∀ k, ∀ x ∈ Ω, u (k + 2) x =
      -(smoothDirac (u (k + 1)) x + smoothRightDirac (u (k + 1)) x) -
        smoothDirac (smoothRightDirac (u k)) x := fun k x hx => by
    simp only [u]
    rw [smoothDirac_const_smul_apply (dAt (hD _) hΩ hx), rd_smul (dAt (hD _) hΩ hx),
      ldrd_smul (hD k) hΩ _ hx, pow_succ, pow_succ]
    simp only [Function.iterate_succ_apply']
    module
  have key := eqOn_factorial_smul_inframonogenicCKCoeff hΩ hA₀ hA₁ hu
    (fun x _ => by simp [u]) (fun x _ => by simp [u]) k
  intro x hx
  have h := key hx
  simp only [u] at h
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  beta_reduce
  rw [div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ hk, one_smul]

end Recurrence

end CliffordAnalysis
