/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.InvariantPolynomial
import CliffordAnalysis.Polynomial.SpinAction
import CliffordAnalysis.Euclidean.Centre
import CliffordAnalysis.Euclidean.VectorAlgebraThree
import CliffordAnalysis.Smooth.LinearSubstitution
import CliffordAnalysis.Smooth.Rodrigues

/-!
# The `Spin(n)`-invariant Clifford polynomials are `∑_p xᵖ (a_p + b_p e_N)`

The Clifford half of [BDS10, §4], for `Spin(n)` and `Cl_{0,n}`: under the `H`-representation
`H(s) f(x) = s f(s̄ x s) s̄` of [BDS10, §2] (`SpinInvariantFun`), a `Cl_{0,n}`-valued polynomial is
invariant exactly when it is `∑_p xᵖ (a_p + b_p e_N)` with real `a_p`, `b_p`
(`spinInvariantFun_iff`, `n ≥ 2`). The source states the analogue for `Pin(m)` acting on
`End(S)`-valued polynomials by `s f(ŝ⁻¹ X s) ŝ⁻¹`, with basis `1, X, X², …`; for `Spin` the
pseudoscalar `e_N` is invariant too, since it commutes with the even subalgebra
(`commute_euclideanPseudoscalar_of_mem_even'`).

The proof:

* on the axis, `F(t e₁)` commutes with every `eᵢ eⱼ`, `i, j ≠ 1`, since `s = eᵢ eⱼ ∈ Spin(n)` fixes
  `e₁` (`SpinInvariantFun.commute_gen_mul_gen`), so it is `a + b e₁ + c e₂⋯eₙ + d e_N`
  (`eq_of_forall_commute_gen_mul_gen_ne`, the commutant argument of `Euclidean/Centre.lean`);
* `Spin(n)` moves `e₁` to every unit `w`, by `s = e₁ b` with `b` the normal of the reflection taking
  `e₁` to `−w` (`exists_spinGroup_star_mul_ι_mul`, through `a y a = y − 2⟨a, y⟩ a`), and `e_N` is
  fixed, so `F(t w) = a + b w − c w e_N + d e_N` (`SpinInvariantFun.apply_smul_unit`);
* `w = −e₁` makes `a`, `d` even and `b`, `c` odd polynomials of `t`, and `wᵖ = (−1)^{⌊p/2⌋}(1 or w)`
  reassembles `F(r w)` as `∑_p (r w)ᵖ (a_p + b_p e_N)` (`exists_eq_sum_of_spinInvariantFun`);
* conversely `(s̄ x s)ᵖ = s̄ xᵖ s` and `a_p + b_p e_N` commutes with `s` (`spinInvariantFun_sum`).
-/

noncomputable section

open CliffordAlgebra
open scoped symmDiff Matrix

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => ι (euclideanQuadraticForm n)

/-- The polar form of `Q = −|·|²`: `ι a ι y + ι y ι a = −2⟨a, y⟩`. -/
theorem ι_mul_ι_add_ι_mul_ι (a y : Fin n → ℝ) :
    ιₙ a * ιₙ y + ιₙ y * ιₙ a = algebraMap ℝ _ (-2 * ∑ k, a k * y k) :=
  ι_mul_ι_add_ι_mul_ι_euclidean a y

/-- **A unit vector reflects**: `a y a = y − 2⟨a, y⟩ a` for `|a| = 1`. -/
theorem ι_mul_ι_mul_ι_of_unit {a : Fin n → ℝ} (ha : ∑ k, a k ^ 2 = 1) (y : Fin n → ℝ) :
    ιₙ a * ιₙ y * ιₙ a = ιₙ (y - (2 * ∑ k, a k * y k) • a) := by
  have h := ι_mul_ι_add_ι_mul_ι a y
  rw [← sub_eq_iff_eq_add.mpr h.symm, sub_mul, mul_assoc, ι_mul_ι_self_of_unit ha, mul_neg_one,
    map_sub, map_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [sub_neg_eq_add, neg_mul, neg_smul, add_comm, ← sub_eq_add_neg]

/-- **`Spin(n)` moves `e₁` to every unit vector**, `n ≥ 2`: `s = e₁ b` with `b` the unit normal of
the reflection taking `e₁` to `−w`. -/
theorem exists_spinGroup_star_mul_ι_mul (hn : 2 ≤ n) {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    ∃ s ∈ spinGroup (euclideanQuadraticForm n),
      star s * ιₙ (standardBasisVector ⟨0, by omega⟩) * s = ιₙ w := by
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e = standardBasisVector ⟨0, by omega⟩ := ⟨_, rfl⟩
  rw [← he]
  have he1 : ∑ k, e k ^ 2 = 1 := by
    rw [he, Fintype.sum_eq_single ⟨0, by omega⟩ fun k hk => by simp [standardBasisVector, hk]]
    simp [standardBasisVector]
  -- the unit `b` with `b e b = −w`
  obtain ⟨b, hb, hbe⟩ : ∃ b : Fin n → ℝ, ∑ k, b k ^ 2 = 1 ∧ e - (2 * ∑ k, b k * e k) • b = -w := by
    have hew : ∑ k, w k * e k = w ⟨0, by omega⟩ := by
      rw [he, Fintype.sum_eq_single ⟨0, by omega⟩ fun k hk => by simp [standardBasisVector, hk]]
      simp [standardBasisVector]
    have hw0 : w ⟨0, by omega⟩ ^ 2 ≤ 1 := by
      rw [← hw]
      exact Finset.single_le_sum (f := fun k => w k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ _)
    by_cases hm : w ⟨0, by omega⟩ = -1
    · refine ⟨standardBasisVector ⟨1, by omega⟩, ?_, ?_⟩
      · rw [Fintype.sum_eq_single ⟨1, by omega⟩ fun k hk => by simp [standardBasisVector, hk]]
        simp [standardBasisVector]
      · have hrest : ∀ k, k ≠ (⟨0, by omega⟩ : Fin n) → w k = 0 := fun k hk => by
          have h1 := Finset.add_sum_erase Finset.univ (fun k => w k ^ 2)
            (Finset.mem_univ ⟨0, by omega⟩)
          rw [hw, hm] at h1
          have h2 : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), w j ^ 2 = 0 := by
            have : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
            linarith
          have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j))).mp h2 k
            (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
        have hz : ∑ k, standardBasisVector (n := n) ⟨1, by omega⟩ k * e k = 0 := by
          rw [he]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp only [standardBasisVector, Pi.single_apply]
          split_ifs with h1 h2 <;> simp_all
        rw [hz, mul_zero, zero_smul, sub_zero]
        funext k
        by_cases hk : k = ⟨0, by omega⟩
        · subst hk; simp [he, standardBasisVector, hm]
        · simp [he, standardBasisVector, hk, hrest k hk]
    · obtain ⟨d, hd⟩ : ∃ d, d = e + w := ⟨_, rfl⟩
      have hw0' : -1 < w ⟨0, by omega⟩ := by
        rcases lt_or_eq_of_le (show -1 ≤ w ⟨0, by omega⟩ by nlinarith) with h | h
        · exact h
        · exact absurd h.symm hm
      have hN : ∑ k, d k ^ 2 = 2 + 2 * w ⟨0, by omega⟩ := by
        simp only [hd, Pi.add_apply, add_sq, Finset.sum_add_distrib, he1, hw]
        rw [show ∑ x, 2 * e x * w x = 2 * ∑ k, w k * e k by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, hew]
        ring
      have hNpos : 0 < ∑ k, d k ^ 2 := by rw [hN]; linarith
      obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (∑ k, d k ^ 2) := ⟨_, rfl⟩
      have hr0 : 0 < r := hr ▸ Real.sqrt_pos.mpr hNpos
      have hrr : r ^ 2 = ∑ k, d k ^ 2 := hr ▸ Real.sq_sqrt hNpos.le
      refine ⟨r⁻¹ • d, ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hrr]
        field_simp
      · have hde : ∑ k, d k * e k = 1 + w ⟨0, by omega⟩ := by
          simp only [hd, Pi.add_apply, add_mul, Finset.sum_add_distrib, hew]
          rw [show ∑ k, e k * e k = 1 by
            rw [← he1]; exact Finset.sum_congr rfl fun k _ => by ring]
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hde, smul_smul]
        have hcoef : 2 * (r⁻¹ * ((1 + w ⟨0, by omega⟩) * r⁻¹)) = 1 := by
          rw [show 2 * (r⁻¹ * ((1 + w ⟨0, by omega⟩) * r⁻¹)) = (2 + 2 * w ⟨0, by omega⟩) / r ^ 2 by
            field_simp, hrr, hN, div_self (by linarith)]
        rw [hcoef, one_smul, hd]
        abel
  refine ⟨ιₙ e * ιₙ b, ι_mul_ι_mem_spinGroup he1 hb, ?_⟩
  rw [star_mul, star_ι, star_ι, neg_mul_neg]
  calc ιₙ b * ιₙ e * ιₙ e * (ιₙ e * ιₙ b)
      = ιₙ b * (ιₙ e * ιₙ e) * ιₙ e * ιₙ b := by simp only [mul_assoc]
    _ = -(ιₙ b * ιₙ e * ιₙ b) := by
        rw [ι_mul_ι_self_of_unit he1]; simp only [mul_neg, mul_one, neg_mul]
    _ = ιₙ w := by rw [ι_mul_ι_mul_ι_of_unit hb, hbe, map_neg, neg_neg]

/-- A function is `Spin(n)`-invariant under `H(s) F(x) = s F(s̄ x s) s̄` [BDS10, §2]. -/
def SpinInvariantFun (F : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ∀ (s : spinGroup (euclideanQuadraticForm n)) (x : EuclideanPoint n),
    (s : EuclideanCliffordAlgebra n) * F (linearSubstMap (spinMatrix s) x) *
      star (s : EuclideanCliffordAlgebra n) =
      F x

theorem linearSubstMap_spinMatrix_eq {s : spinGroup (euclideanQuadraticForm n)} {y z : Fin n → ℝ}
    (h : star (s : EuclideanCliffordAlgebra n) * ιₙ y * s = ιₙ z) :
    linearSubstMap (spinMatrix s) y = z :=
  ι_euclidean_injective (by rw [ι_linearSubstMap_spinMatrix, h])

/-- An invariant `F` transports along `s`: if `s̄ y s = z` then `F(z) = s̄ F(y) s`. -/
theorem SpinInvariantFun.apply_eq {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SpinInvariantFun F) {s : spinGroup (euclideanQuadraticForm n)} {y z : Fin n → ℝ}
    (h : star (s : EuclideanCliffordAlgebra n) * ιₙ y * s = ιₙ z) :
    F z = star (s : EuclideanCliffordAlgebra n) * F y * s := by
  have h1 := hF s y
  rw [linearSubstMap_spinMatrix_eq h] at h1
  rw [← h1]
  have hss : star (s : EuclideanCliffordAlgebra n) * s = 1 := spinGroup.coe_star_mul_self s
  calc F z = (star (s : EuclideanCliffordAlgebra n) * s) * F z *
        (star (s : EuclideanCliffordAlgebra n) * s) := by
        rw [hss, one_mul, mul_one]
    _ = _ := by simp only [mul_assoc]

/-- **On the axis an invariant `F` commutes with the bivectors orthogonal to `e₁`.** -/
theorem SpinInvariantFun.commute_gen_mul_gen {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SpinInvariantFun F) (hn : 2 ≤ n) (t : ℝ) {i j : Fin n} (hi : i ≠ ⟨0, by omega⟩)
    (hj : j ≠ ⟨0, by omega⟩) :
    Commute (ιₙ (standardBasisVector i) * ιₙ (standardBasisVector j))
      (F (t • standardBasisVector ⟨0, by omega⟩)) := by
  have hu : ∀ k : Fin n, ∑ l, standardBasisVector (n := n) k l ^ 2 = 1 := fun k => by
    rw [Fintype.sum_eq_single k fun l hl => by simp [standardBasisVector, hl]]
    simp [standardBasisVector]
  obtain ⟨s, hs⟩ : ∃ s : spinGroup (euclideanQuadraticForm n),
      (s : EuclideanCliffordAlgebra n) = ιₙ (standardBasisVector i) * ιₙ (standardBasisVector j) :=
    ⟨⟨_, ι_mul_ι_mem_spinGroup (hu i) (hu j)⟩, rfl⟩
  have hanti : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ →
      ιₙ (standardBasisVector k) * ιₙ (t • standardBasisVector ⟨0, by omega⟩) =
        -(ιₙ (t • standardBasisVector ⟨0, by omega⟩) * ιₙ (standardBasisVector k)) := fun k hk => by
    have h := ι_mul_ι_add_ι_mul_ι (standardBasisVector (n := n) k)
      (t • standardBasisVector ⟨0, by omega⟩)
    rw [Finset.sum_eq_zero fun l _ => by
      simp only [standardBasisVector, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp_all, mul_zero, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hfix : star (s : EuclideanCliffordAlgebra n) *
      ιₙ (t • standardBasisVector ⟨0, by omega⟩) * s =
      ιₙ (t • standardBasisVector ⟨0, by omega⟩) := by
    rw [hs, star_mul, star_ι, star_ι, neg_mul_neg]
    calc ιₙ (standardBasisVector j) * ιₙ (standardBasisVector i) *
          ιₙ (t • standardBasisVector ⟨0, by omega⟩) *
          (ιₙ (standardBasisVector i) * ιₙ (standardBasisVector j))
        = ιₙ (standardBasisVector j) * (ιₙ (standardBasisVector i) *
            ιₙ (t • standardBasisVector ⟨0, by omega⟩)) *
            ιₙ (standardBasisVector i) * ιₙ (standardBasisVector j) := by simp only [mul_assoc]
      _ = ιₙ (standardBasisVector j) * ιₙ (t • standardBasisVector ⟨0, by omega⟩) *
            ιₙ (standardBasisVector j) := by
          rw [hanti i hi]
          simp only [mul_neg, neg_mul, mul_assoc]
          rw [← mul_assoc (ιₙ (standardBasisVector i)) (ιₙ (standardBasisVector i)),
            ι_mul_ι_self_of_unit (hu i)]
          simp only [neg_mul, one_mul, mul_neg, neg_neg]
      _ = _ := by
          rw [hanti j hj, neg_mul, mul_assoc, ι_mul_ι_self_of_unit (hu j), mul_neg_one, neg_neg]
  have h := hF.apply_eq hfix
  have hss : (s : EuclideanCliffordAlgebra n) * star (s : EuclideanCliffordAlgebra n) = 1 :=
    spinGroup.coe_mul_star_self s
  rw [← hs]
  show _ * _ = _ * _
  conv_lhs => rw [h]
  rw [← mul_assoc, ← mul_assoc, hss, one_mul]

/-- A coordinate `x_S` vanishes once `x` commutes with some `eᵢ eⱼ`, `i ∈ S`, `j ∉ S`. -/
theorem repr_eq_zero_of_commute_gen_mul_gen {x : EuclideanCliffordAlgebra n} {S : Finset (Fin n)}
    {i j : Fin n} (hi : i ∈ S) (hj : j ∉ S)
    (hx : Commute (ιₙ (standardBasisVector i) * ιₙ (standardBasisVector j)) x) :
    (euclideanCliffordBasis n).repr x S = 0 := by
  have hbiv : (ιₙ (standardBasisVector i) * ιₙ (standardBasisVector j)) *
      (ιₙ (standardBasisVector j) * ιₙ (standardBasisVector i)) = 1 := by
    rw [mul_assoc, ← mul_assoc (ιₙ (standardBasisVector j)) (ιₙ (standardBasisVector j)),
      gen_mul_gen_self, neg_one_mul, mul_neg, gen_mul_gen_self, neg_neg]
  have hc : ιₙ (standardBasisVector i) * (ιₙ (standardBasisVector j) * x *
      ιₙ (standardBasisVector j)) * ιₙ (standardBasisVector i) = x := by
    calc _ = (ιₙ (standardBasisVector i) * ιₙ (standardBasisVector j)) * x *
          (ιₙ (standardBasisVector j) * ιₙ (standardBasisVector i)) := by simp only [mul_assoc]
      _ = x := by rw [hx.eq, mul_assoc, hbiv, mul_one]
  have h := congrArg (fun y => (euclideanCliffordBasis n).repr y S) hc
  rw [repr_gen_mul_mul_gen, repr_gen_mul_mul_gen, Finset.card_erase_of_mem hi,
    Finset.erase_eq_of_notMem hj] at h
  obtain ⟨c, hc'⟩ : ∃ c, S.card = c + 1 := ⟨S.card - 1, by
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega⟩
  rw [hc', Nat.add_sub_cancel, pow_succ] at h
  have hsq : ((-1 : ℝ) ^ c) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 / 2 : ℝ) * h - ((euclideanCliffordBasis n).repr x S / 2) * hsq

/-- **The commutant of the bivectors orthogonal to `e₁`**, `n ≥ 2`: such an `x` is
`a + b e₁ + c e₂⋯eₙ + d e_N`. -/
theorem eq_of_forall_commute_gen_mul_gen_ne (hn : 2 ≤ n) {x : EuclideanCliffordAlgebra n}
    (hx : ∀ i j : Fin n, i ≠ ⟨0, by omega⟩ → j ≠ ⟨0, by omega⟩ →
      Commute (ιₙ (standardBasisVector i) * ιₙ (standardBasisVector j)) x) :
    x = (euclideanCliffordBasis n).repr x ∅ • euclideanCliffordBasis n ∅ +
      (euclideanCliffordBasis n).repr x {⟨0, by omega⟩} • euclideanCliffordBasis n {⟨0, by omega⟩} +
      (euclideanCliffordBasis n).repr x (Finset.univ.erase ⟨0, by omega⟩) •
        euclideanCliffordBasis n (Finset.univ.erase ⟨0, by omega⟩) +
      (euclideanCliffordBasis n).repr x Finset.univ • euclideanCliffordBasis n Finset.univ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ = ⟨0, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin n, i₁ = ⟨1, by omega⟩ := ⟨_, rfl⟩
  have h01 : i₁ ≠ i₀ := by rw [hi₀, hi₁]; exact fun h => by simp [Fin.ext_iff] at h
  rw [← hi₀] at hx ⊢
  have hsupp : ∀ S : Finset (Fin n), (euclideanCliffordBasis n).repr x S ≠ 0 →
      S = ∅ ∨ S = {i₀} ∨ S = Finset.univ.erase i₀ ∨ S = Finset.univ := by
    intro S hS
    by_cases h1 : ∃ i ∈ S, i ≠ i₀
    · by_cases h2 : ∃ j ∉ S, j ≠ i₀
      · obtain ⟨i, hi, hi'⟩ := h1
        obtain ⟨j, hj, hj'⟩ := h2
        exact absurd (repr_eq_zero_of_commute_gen_mul_gen hi hj (hx i j hi' hj')) hS
      · push Not at h2
        by_cases hi0 : i₀ ∈ S
        · right; right; right
          exact Finset.eq_univ_of_forall fun k => by
            by_contra hk; exact hk (by rw [h2 k hk]; exact hi0)
        · right; right; left
          ext k
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro hk rfl; exact hi0 hk
          · intro hk; by_contra hk'; exact hk (h2 k hk')
    · push Not at h1
      have hsub : S ⊆ {i₀} := fun k hk => Finset.mem_singleton.mpr (h1 k hk)
      rcases Finset.subset_singleton_iff.mp hsub with h | h
      · left; exact h
      · right; left; exact h
  have hne1 : (∅ : Finset (Fin n)) ∉ ({{i₀}, Finset.univ.erase i₀, Finset.univ} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(Finset.singleton_ne_empty _).symm, fun h => ?_, fun h => ?_⟩
    · have : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨h01, Finset.mem_univ _⟩
      rw [← h] at this; simp at this
    · have : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← h] at this; simp at this
  have hne2 : ({i₀} : Finset (Fin n)) ∉ ({Finset.univ.erase i₀, Finset.univ} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : i₀ ∈ ({i₀} : Finset (Fin n)) := Finset.mem_singleton_self _
      rw [h] at this; simp at this
    · have : i₁ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← h] at this; simp at this; exact h01 this
  have hne3 : Finset.univ.erase i₀ ≠ (Finset.univ : Finset (Fin n)) := fun h => by
    have : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← h] at this; simp at this
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr x]
  rw [← Finset.sum_subset (Finset.subset_univ
      ({∅, {i₀}, Finset.univ.erase i₀, Finset.univ} : Finset (Finset (Fin n))))
    fun S _ hS => by
      by_contra h
      rcases hsupp S (fun h0 => h (by rw [h0, zero_smul])) with h' | h' | h' | h' <;>
        simp [h'] at hS,
    Finset.sum_insert hne1, Finset.sum_insert hne2,
    Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
  abel

/-- `e_N` commutes with the even subalgebra, for every `n`. -/
theorem commute_euclideanPseudoscalar_of_mem_even' {x : EuclideanCliffordAlgebra n}
    (hx : x ∈ CliffordAlgebra.even (euclideanQuadraticForm n)) :
    Commute (euclideanPseudoscalar n) x := by
  rcases Nat.even_or_odd n with hn | hn
  · exact commute_euclideanPseudoscalar_of_mem_even hn hx
  · exact ((Subalgebra.mem_center_iff.mp (euclideanPseudoscalar_mem_center hn)) x).symm

/-- `e₂ ⋯ eₙ = −e₁ e_N`. -/
theorem euclideanCliffordBasis_univ_erase_zero (hn : 1 ≤ n) :
    euclideanCliffordBasis n (Finset.univ.erase ⟨0, by omega⟩) =
      -(ιₙ (standardBasisVector ⟨0, by omega⟩) * euclideanPseudoscalar n) := by
  rw [euclideanPseudoscalar, gen_mul_euclideanCliffordMonomial, euclideanCliffordBasis_eq_monomial]
  have hf : (Finset.univ.filter (· < (⟨0, by omega⟩ : Fin n))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    exact absurd hk (by simp [Fin.lt_def])
  have hs : (Finset.univ : Finset (Fin n)) ∆ {⟨0, by omega⟩} = Finset.univ.erase ⟨0, by omega⟩ := by
    ext k; simp [Finset.mem_symmDiff]
  rw [hf, ite_eq_left (Finset.mem_univ _), hs]
  simp

/-- **The transport formula**, `n ≥ 2`: for an invariant `F`, a unit `w` and `t ∈ ℝ`,
`F(t w) = c_∅ + c₁ w − c_T w e_N + c_N e_N` with `c_S` the coordinates of `F(t e₁)`. -/
theorem SpinInvariantFun.apply_smul_unit {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SpinInvariantFun F) (hn : 2 ≤ n) (t : ℝ) {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    F (t • w) =
      (euclideanCliffordBasis n).repr (F (t • standardBasisVector ⟨0, by omega⟩)) ∅ • 1 +
      (euclideanCliffordBasis n).repr (F (t • standardBasisVector ⟨0, by omega⟩))
        {⟨0, by omega⟩} • ιₙ w -
      (euclideanCliffordBasis n).repr (F (t • standardBasisVector ⟨0, by omega⟩))
        (Finset.univ.erase ⟨0, by omega⟩) • (ιₙ w * euclideanPseudoscalar n) +
      (euclideanCliffordBasis n).repr (F (t • standardBasisVector ⟨0, by omega⟩)) Finset.univ •
        euclideanPseudoscalar n := by
  obtain ⟨s, hs, hsw⟩ := exists_spinGroup_star_mul_ι_mul hn hw
  have hsw' : star (⟨s, hs⟩ : spinGroup (euclideanQuadraticForm n)).1 *
      ιₙ (t • standardBasisVector ⟨0, by omega⟩) * s = ιₙ (t • w) := by
    rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, hsw]
  have hdec := eq_of_forall_commute_gen_mul_gen_ne hn fun i j hi hj =>
    hF.commute_gen_mul_gen hn t hi hj
  rw [hF.apply_eq hsw']
  conv_lhs => rw [hdec]
  have hss : star s * s = 1 := spinGroup.star_mul_self_of_mem hs
  have hN : star s * euclideanPseudoscalar n * s = euclideanPseudoscalar n := by
    rw [(commute_euclideanPseudoscalar_of_mem_even'
      (spinGroup.mem_even (spinGroup.star_mem hs))).eq.symm,
      mul_assoc, hss, mul_one]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [euclideanCliffordBasis_empty, mul_one, hss, euclideanCliffordBasis_singleton, hsw,
    euclideanCliffordBasis_univ_erase_zero (by omega), euclideanCliffordBasis_eq_monomial,
    ← euclideanPseudoscalar, hN]
  have hT : star s * -(ιₙ (standardBasisVector ⟨0, by omega⟩) * euclideanPseudoscalar n) * s =
      -(ιₙ w * euclideanPseudoscalar n) := by
    rw [mul_neg, neg_mul]
    congr 1
    calc star s * (ιₙ (standardBasisVector ⟨0, by omega⟩) * euclideanPseudoscalar n) * s
        = star s * ιₙ (standardBasisVector ⟨0, by omega⟩) * (s * star s) *
            euclideanPseudoscalar n * s := by
          rw [spinGroup.mul_star_self_of_mem hs, mul_one]; simp only [mul_assoc]
      _ = (star s * ιₙ (standardBasisVector ⟨0, by omega⟩) * s) *
            (star s * euclideanPseudoscalar n * s) := by simp only [mul_assoc]
      _ = _ := by rw [hsw, hN]
  rw [hT, smul_neg, ← sub_eq_add_neg]

/-- `x^p c` realized: `x ↦ xᵖ c`. -/
theorem cliffordPolynomialRealize_polynomialPositionPower_ofClifford (p : ℕ)
    (c : EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialPositionPower p (CliffordPolynomial.ofClifford c)) x =
      ιₙ x ^ p * c := by
  induction p with
  | zero =>
      rw [polynomialPositionPower_zero, CliffordPolynomial.ofClifford,
        cliffordPolynomialRealize_tmul]
      simp
  | succ p ih =>
      rw [polynomialPositionPower_succ, cliffordPolynomialRealize_polynomialPosition,
        smoothPosition,
        ih, pow_succ', mul_assoc]

/-- The coordinates of `a + b e₁ − c e₁ e_N + d e_N` at `∅`, `{1}`, `{2, …, n}`, `N`, `n ≥ 2`. -/
theorem repr_add_smul_gen_sub_smul_gen_mul_pseudoscalar (hn : 2 ≤ n) (a b c d : ℝ) :
    let y := a • (1 : EuclideanCliffordAlgebra n) + b • ιₙ (standardBasisVector ⟨0, by omega⟩) -
      c • (ιₙ (standardBasisVector ⟨0, by omega⟩) * euclideanPseudoscalar n) +
        d • euclideanPseudoscalar n
    (euclideanCliffordBasis n).repr y ∅ = a ∧
      (euclideanCliffordBasis n).repr y {⟨0, by omega⟩} = b ∧
      (euclideanCliffordBasis n).repr y (Finset.univ.erase ⟨0, by omega⟩) = c ∧
      (euclideanCliffordBasis n).repr y Finset.univ = d := by
  intro y
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ = ⟨0, by omega⟩ := ⟨_, rfl⟩
  have hy : y = a • euclideanCliffordBasis n ∅ + b • euclideanCliffordBasis n {i₀} +
      c • euclideanCliffordBasis n (Finset.univ.erase i₀) +
        d • euclideanCliffordBasis n Finset.univ := by
    rw [euclideanCliffordBasis_empty, euclideanCliffordBasis_singleton, hi₀,
      euclideanCliffordBasis_univ_erase_zero (by omega), euclideanCliffordBasis_eq_monomial]
    simp only [y, smul_neg, ← sub_eq_add_neg]
  have h1 : (Finset.univ.erase i₀) ≠ ∅ := fun h => by
    have : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨by rw [hi₀]; simp [Fin.ext_iff], Finset.mem_univ _⟩
    rw [h] at this; simp at this
  have h2 : (Finset.univ.erase i₀) ≠ {i₀} := fun h => by
    have : i₀ ∈ ({i₀} : Finset (Fin n)) := Finset.mem_singleton_self _
    rw [← h] at this; simp at this
  have h3 : (Finset.univ : Finset (Fin n)) ≠ ∅ := Finset.univ_nonempty_iff.mpr ⟨i₀⟩ |>.ne_empty
  have h4 : (Finset.univ : Finset (Fin n)) ≠ {i₀} := fun h => by
    have : (⟨1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [h, Finset.mem_singleton, hi₀] at this; simp [Fin.ext_iff] at this
  have h5 : (Finset.univ : Finset (Fin n)) ≠ Finset.univ.erase i₀ := fun h => by
    have : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [h] at this; simp at this
  have h6 : ({i₀} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty _
  rw [hy, ← hi₀]
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]

/-- **The `Spin(n)`-invariant Clifford polynomials** are `∑_p xᵖ (a_p + b_p e_N)`, `n ≥ 2`. -/
theorem exists_eq_sum_of_spinInvariantFun (hn : 2 ≤ n) {f : CliffordPolynomial n}
    (hf : SpinInvariantFun (cliffordPolynomialRealize n f)) :
    ∃ (N : ℕ) (a b : ℕ → ℝ), f = ∑ p ∈ Finset.range N, polynomialPositionPower p
      (CliffordPolynomial.ofClifford (algebraMap ℝ _ (a p) + b p • euclideanPseudoscalar n)) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ = ⟨0, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e = standardBasisVector i₀ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = cliffordPolynomialRealize n f := ⟨_, rfl⟩
  rw [← hF] at hf
  have he1 : ∑ k, e k ^ 2 = 1 := by
    rw [he, Fintype.sum_eq_single i₀ fun k hk => by simp [standardBasisVector, hk]]
    simp [standardBasisVector]
  have hc : ∀ S, ∃ q : Polynomial ℝ, ∀ t,
      q.eval t = (euclideanCliffordBasis n).repr (F (t • e)) S := fun S => by
    obtain ⟨q, hq⟩ := exists_polynomial_eval_single i₀ (cliffordPolynomialCoordinate n f S)
    refine ⟨q, fun t => ?_⟩
    rw [hq, show t • e = Pi.single i₀ t by
      rw [he, standardBasisVector, ← Pi.single_smul, smul_eq_mul, mul_one],
      ← euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, ← hF]
    rfl
  obtain ⟨q₀, hq₀⟩ := hc ∅
  obtain ⟨q₁, hq₁⟩ := hc {i₀}
  obtain ⟨qT, hqT⟩ := hc (Finset.univ.erase i₀)
  obtain ⟨qN, hqN⟩ := hc Finset.univ
  have htr : ∀ (t : ℝ) {w : Fin n → ℝ}, ∑ k, w k ^ 2 = 1 → F (t • w) =
      q₀.eval t • 1 + q₁.eval t • ιₙ w - qT.eval t • (ιₙ w * euclideanPseudoscalar n) +
        qN.eval t • euclideanPseudoscalar n := fun t w hw => by
    rw [hf.apply_smul_unit hn t hw, hq₀, hq₁, hqT, hqN, ← hi₀, ← he]
  -- parity, from `w = −e₁`
  have hpar : ∀ t : ℝ, q₀.eval (-t) = q₀.eval t ∧ q₁.eval (-t) = -q₁.eval t ∧
      qT.eval (-t) = -qT.eval t ∧ qN.eval (-t) = qN.eval t := fun t => by
    have h1 := htr (-t) he1
    have h2 := htr t (w := -e) (by simpa using he1)
    rw [show t • -e = (-t) • e by rw [smul_neg, neg_smul], h1, map_neg, neg_mul] at h2
    have hrep := repr_add_smul_gen_sub_smul_gen_mul_pseudoscalar hn (q₀.eval (-t))
      (q₁.eval (-t)) (qT.eval (-t)) (qN.eval (-t))
    have hrep' := repr_add_smul_gen_sub_smul_gen_mul_pseudoscalar hn (q₀.eval t)
      (-q₁.eval t) (-qT.eval t) (qN.eval t)
    simp only at hrep hrep'
    rw [← hi₀, ← he] at hrep hrep'
    have h2' : q₀.eval (-t) • (1 : EuclideanCliffordAlgebra n) + q₁.eval (-t) • ιₙ e -
        qT.eval (-t) • (ιₙ e * euclideanPseudoscalar n) + qN.eval (-t) • euclideanPseudoscalar n =
        q₀.eval t • 1 + (-q₁.eval t) • ιₙ e - (-qT.eval t) • (ιₙ e * euclideanPseudoscalar n) +
          qN.eval t • euclideanPseudoscalar n := by
      rw [h2]; simp only [smul_neg, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [h2'] at hrep
    exact ⟨hrep.1.symm.trans hrep'.1, hrep.2.1.symm.trans hrep'.2.1,
      hrep.2.2.1.symm.trans hrep'.2.2.1, hrep.2.2.2.symm.trans hrep'.2.2.2⟩
  have hz₀ : ∀ m, Odd m → q₀.coeff m = 0 := fun m hm =>
    coeff_eq_zero_of_eval_neg (ε := 1) (fun t => by rw [(hpar t).1, one_mul])
      (by rw [hm.neg_one_pow]; norm_num)
  have hz₁ : ∀ m, Even m → q₁.coeff m = 0 := fun m hm =>
    coeff_eq_zero_of_eval_neg (ε := -1) (fun t => by rw [(hpar t).2.1]; ring)
      (by rw [hm.neg_one_pow]; norm_num)
  have hzT : ∀ m, Even m → qT.coeff m = 0 := fun m hm =>
    coeff_eq_zero_of_eval_neg (ε := -1) (fun t => by rw [(hpar t).2.2.1]; ring)
      (by rw [hm.neg_one_pow]; norm_num)
  have hzN : ∀ m, Odd m → qN.coeff m = 0 := fun m hm =>
    coeff_eq_zero_of_eval_neg (ε := 1) (fun t => by rw [(hpar t).2.2.2, one_mul])
      (by rw [hm.neg_one_pow]; norm_num)
  obtain ⟨M, hM⟩ : ∃ M, M = q₀.natDegree + q₁.natDegree + qT.natDegree + qN.natDegree + 1 :=
    ⟨_, rfl⟩
  refine ⟨M, fun p => (-1) ^ (p / 2) * (if Even p then q₀.coeff p else q₁.coeff p),
    fun p => (-1) ^ (p / 2) * (if Even p then qN.coeff p else -qT.coeff p), ?_⟩
  apply cliffordPolynomialRealize_injective
  funext x
  rw [map_sum, Finset.sum_apply]
  simp_rw [cliffordPolynomialRealize_polynomialPositionPower_ofClifford]
  rw [← hF]
  obtain ⟨r, w, hw, rfl⟩ : ∃ (r : ℝ) (w : Fin n → ℝ), ∑ k, w k ^ 2 = 1 ∧ x = r • w := by
    by_cases hx0 : x = 0
    · exact ⟨0, e, he1, by simp [hx0]⟩
    · have hpos : 0 < ∑ k, x k ^ 2 := by
        rcases (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (x k)).lt_or_eq with
          h | h
        · exact h
        · exfalso; apply hx0; funext k
          have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).mp h.symm k
            (Finset.mem_univ k)
          simpa using this
      obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (∑ k, x k ^ 2) := ⟨_, rfl⟩
      have hr0 : 0 < r := hr ▸ Real.sqrt_pos.mpr hpos
      have hrr : r ^ 2 = ∑ k, x k ^ 2 := hr ▸ Real.sq_sqrt hpos.le
      refine ⟨r, r⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hrr]
      field_simp
  have hww : w ⬝ᵥ w = 1 := by rw [← hw]; simp [dotProduct, sq]
  rw [htr r hw, Polynomial.eval_eq_sum_range' (n := M) (by omega),
    Polynomial.eval_eq_sum_range' (n := M) (by omega),
    Polynomial.eval_eq_sum_range' (n := M) (by omega),
    Polynomial.eval_eq_sum_range' (n := M) (by omega)]
  simp only [Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, smul_pow, ι_pow_eq_parity, hww]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (-1) ^ (p / 2) := ⟨_, rfl⟩
  have hσσ : σ ^ 2 = 1 := by rw [hσ, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [show (-1 : ℝ) ^ (p / 2) = σ from hσ.symm]
  by_cases hp : Even p
  · rw [hz₁ p hp, hzT p hp]
    simp only [hp, ite_true, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_add,
      smul_smul, zero_mul, zero_smul, add_zero, sub_zero]
    match_scalars <;> (ring_nf; rw [hσσ]; ring)
  · rw [hz₀ p (Nat.not_even_iff_odd.mp hp), hzN p (Nat.not_even_iff_odd.mp hp)]
    simp only [hp, ite_false, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_add,
      mul_smul_comm, mul_one, smul_smul, zero_mul, zero_smul, zero_add, add_zero]
    match_scalars <;> (ring_nf; rw [hσσ]; ring)

/-- **Conversely, `∑_p xᵖ (a_p + b_p e_N)` is `Spin(n)`-invariant.** -/
theorem spinInvariantFun_sum (N : ℕ) (a b : ℕ → ℝ) :
    SpinInvariantFun (cliffordPolynomialRealize n (∑ p ∈ Finset.range N, polynomialPositionPower p
      (CliffordPolynomial.ofClifford (algebraMap ℝ _ (a p) + b p • euclideanPseudoscalar n)))) := by
  intro s x
  have hss : (s : EuclideanCliffordAlgebra n) * star (s : EuclideanCliffordAlgebra n) = 1 :=
    spinGroup.coe_mul_star_self s
  have hpow : ∀ p : ℕ, (star (s : EuclideanCliffordAlgebra n) * ιₙ x * s) ^ p =
      star (s : EuclideanCliffordAlgebra n) * ιₙ x ^ p * s := fun p => by
    induction p with
    | zero => rw [pow_zero, pow_zero, mul_one, spinGroup.coe_star_mul_self]
    | succ p ih =>
        rw [pow_succ, ih, pow_succ]
        calc star (s : EuclideanCliffordAlgebra n) * ιₙ x ^ p * s *
              (star (s : EuclideanCliffordAlgebra n) * ιₙ x * s)
            = star (s : EuclideanCliffordAlgebra n) * ιₙ x ^ p *
                ((s : EuclideanCliffordAlgebra n) * star (s : EuclideanCliffordAlgebra n)) *
                ιₙ x * s := by simp only [mul_assoc]
          _ = _ := by rw [hss, mul_one]; simp only [mul_assoc]
  have hcomm : ∀ p : ℕ, Commute (s : EuclideanCliffordAlgebra n)
      (algebraMap ℝ _ (a p) + b p • euclideanPseudoscalar n) := fun p =>
    (Algebra.commute_algebraMap_right (a p) _).add_right
      ((commute_euclideanPseudoscalar_of_mem_even' (spinGroup.mem_even s.2)).symm.smul_right _)
  simp only [map_sum, Finset.sum_apply,
    cliffordPolynomialRealize_polynomialPositionPower_ofClifford,
    ι_linearSubstMap_spinMatrix, hpow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  calc (s : EuclideanCliffordAlgebra n) *
        (star (s : EuclideanCliffordAlgebra n) * ιₙ x ^ p * s *
          (algebraMap ℝ _ (a p) + b p • euclideanPseudoscalar n)) *
        star (s : EuclideanCliffordAlgebra n)
      = ((s : EuclideanCliffordAlgebra n) * star (s : EuclideanCliffordAlgebra n)) * ιₙ x ^ p *
          ((s : EuclideanCliffordAlgebra n) *
            (algebraMap ℝ _ (a p) + b p • euclideanPseudoscalar n)) *
          star (s : EuclideanCliffordAlgebra n) := by simp only [mul_assoc]
    _ = _ := by
        rw [(hcomm p).eq, hss, one_mul, mul_assoc, mul_assoc, hss, mul_one]

/-- **[BDS10, §4], for `Spin(n)` and `Cl_{0,n}`**, `n ≥ 2`: a Clifford polynomial is invariant under
`H(s) f(x) = s f(s̄ x s) s̄` exactly when it is `∑_p xᵖ (a_p + b_p e_N)`. -/
theorem spinInvariantFun_iff (hn : 2 ≤ n) (f : CliffordPolynomial n) :
    SpinInvariantFun (cliffordPolynomialRealize n f) ↔
      ∃ (N : ℕ) (a b : ℕ → ℝ), f = ∑ p ∈ Finset.range N, polynomialPositionPower p
        (CliffordPolynomial.ofClifford (algebraMap ℝ _ (a p) + b p • euclideanPseudoscalar n)) :=
  ⟨exists_eq_sum_of_spinInvariantFun hn, fun ⟨N, a, b, h⟩ => h ▸ spinInvariantFun_sum N a b⟩

end CliffordAnalysis
