/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.SpinFour
import CliffordAnalysis.Polynomial.FischerScalarPart

/-!
# `Spin(5) ≅ Sp(2)`

The last of the low-dimensional identifications after `Spin(3) ≅ Sp(1)` (`Spherical/SpinThree.lean`)
and `Spin(4) ≅ Sp(1) × Sp(1)` (`Spherical/SpinFour.lean`), classical, not in the sources read:

* **`Spin(5)` is the unit sphere `{s ∈ Cl⁺_{0,5} : s̄ s = 1}`** (`mem_spinGroup_five_iff`). For such
  `s` and a vector `v`, `y = s v s̄` is odd with `ȳ = −y`, so it has no 3-vector part; its 5-vector
  part is `−[y e_N]₀ e_N`, and `[y e_N]₀ = [s v e_N s̄]₀ = [v e_N]₀ = 0` because `e_N` is central and the
  scalar part is a trace; so `y` is a vector (`mem_range_ι_of_odd_of_star_eq_neg_five`). The rest is as
  for `n = 4`, the centre `ℝ ⊕ ℝ e_N` of `Cl_{0,5}` meeting the even part in `ℝ`.
* **`Spin(5) ≅ Sp(2) = U(2, ℍ)`** (`spinFiveEquiv`): `Cl⁺_{0,5} ≅ Cl_{0,4}` (`euclideanEvenEquiv`)
  intertwines the conjugations (`euclideanEvenEquiv_star`), and `Cl_{0,4} ≅ ℍ(2)` carries the
  conjugation to the conjugate transpose (`Euclidean/QuaternionMatrix.lean`), so the unit sphere goes
  onto the unitary group of `ℍ(2)`.

See the reference key in `references.md`.
-/

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

local notation "ι₅" => ι (euclideanQuadraticForm 5)
local notation "𝔢" i:max => ι (euclideanQuadraticForm 5) (standardBasisVector (n := 5) i)

/-- `ē_N = −e_N` in `Cl_{0,5}`. -/
theorem cliffordConj_euclideanPseudoscalar_five :
    cliffordConj (euclideanPseudoscalar 5) = -euclideanPseudoscalar 5 := by
  rw [euclideanPseudoscalar, cliffordConj_euclideanCliffordMonomial, Finset.card_univ,
    Fintype.card_fin, show 5 + Nat.choose 5 2 = 15 by decide]
  norm_num

/-- **In `Cl_{0,5}` an odd `y` with `ȳ = −y` and no `e_N`-part is a vector**: the odd monomials have
one, three or five factors, `ē_A = e_A` for three, and the coefficient of `e_N` is `−[y e_N]₀`. -/
theorem mem_range_ι_of_odd_of_star_eq_neg_five {y : EuclideanCliffordAlgebra 5}
    (hy : y ∈ evenOdd (euclideanQuadraticForm 5) 1) (hs : star y = -y)
    (hN : cliffordScalarCoord 5 (y * euclideanPseudoscalar 5) = 0) :
    y ∈ LinearMap.range (ι (euclideanQuadraticForm 5)) := by
  rw [range_ι_eq_euclideanGrade_one, mem_euclideanGrade_iff]
  intro s hys
  have hodd := (mem_evenOdd_iff y 1).mp hy s hys
  have hcard : s.card ≤ 5 := by simpa using s.card_le_univ
  have hconj := euclideanCliffordBasis_repr_cliffordConj y s
  have hcs : cliffordConj y = star y := by rw [cliffordConj_apply, CliffordAlgebra.star_def]
  rw [hcs, hs, map_neg, Finsupp.neg_apply] at hconj
  obtain h | h | h | h | h | h :
      s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 5 := by omega
  · rw [h] at hodd; exact absurd hodd (by decide)
  · exact h
  · rw [h] at hodd; exact absurd hodd (by decide)
  · rw [h] at hconj
    norm_num at hconj
    exact absurd (by linarith : (euclideanCliffordBasis 5).repr y s = 0) hys
  · rw [h] at hodd; exact absurd hodd (by decide)
  · exfalso
    have hsu : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using h)
    subst hsu
    apply hys
    rw [euclideanCliffordBasis_repr_eq_cliffordScalarCoord, ← euclideanPseudoscalar,
      cliffordConj_euclideanPseudoscalar_five, neg_mul, map_neg, cliffordScalarCoord_mul_comm, hN,
      neg_zero]

/-- **`Spin(5)` is the unit sphere of `Cl⁺_{0,5}`**: for even `x` with `x̄ x = 1`, `x v x̄` is odd with
conjugate its negative and no `e_N`-part, since `[x v x̄ e_N]₀ = [v e_N]₀ = 0` with `e_N` central, so
a vector; then as for `n = 4` (`mem_spinGroup_four_iff`), the centre `ℝ ⊕ ℝ e_N` meeting the even part
in `ℝ`. -/
theorem mem_spinGroup_five_iff (x : EuclideanCliffordAlgebra 5) :
    x ∈ spinGroup (euclideanQuadraticForm 5) ↔
      x ∈ evenOdd (euclideanQuadraticForm 5) 0 ∧ star x * x = 1 := by
  have hev : ∀ y, y ∈ CliffordAlgebra.even (euclideanQuadraticForm 5) ↔
      y ∈ evenOdd (euclideanQuadraticForm 5) 0 := fun y => by
    rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule, SetLike.mem_coe]
  refine ⟨fun h => ⟨(hev x).mp (spinGroup.mem_even h), spinGroup.star_mul_self_of_mem h⟩,
    fun ⟨heven, hss⟩ => ?_⟩
  have : Module.Finite ℝ (EuclideanCliffordAlgebra 5) :=
    Module.Finite.of_basis (euclideanCliffordBasis 5)
  have : IsArtinianRing (EuclideanCliffordAlgebra 5) :=
    IsArtinianRing.of_finite ℝ (EuclideanCliffordAlgebra 5)
  have hss' : x * star x = 1 := mul_eq_one_comm.mp hss
  have hstar_even : star x ∈ evenOdd (euclideanQuadraticForm 5) 0 := by
    rw [CliffordAlgebra.star_def, reverse_mem_evenOdd_iff, involute_mem_evenOdd_iff]
    exact heven
  -- the rows of `y ↦ x y x̄`
  have hrow : ∀ j : Fin 5, ∃ v : Fin 5 → ℝ, ι₅ v = x * 𝔢 j * star x := fun j => by
    refine mem_range_ι_of_odd_of_star_eq_neg_five ?_ ?_ ?_
    · have h1 := evenOdd_mul_le (euclideanQuadraticForm 5) 0 1
        (Submodule.mul_mem_mul heven (ι_mem_evenOdd_one _ (standardBasisVector (n := 5) j)))
      have h2 := evenOdd_mul_le (euclideanQuadraticForm 5) _ 0 (Submodule.mul_mem_mul h1 hstar_even)
      simpa using h2
    · rw [star_mul, star_mul, star_star, CliffordAlgebra.star_def, involute_ι, map_neg,
        reverse_ι, neg_mul, mul_neg, ← mul_assoc]
    · have hc : Commute (euclideanPseudoscalar 5) (star x) :=
        Subalgebra.mem_center_iff.mp (euclideanPseudoscalar_mem_center (by decide)) (star x) |>.symm
      rw [mul_assoc, ← hc.eq, ← mul_assoc, cliffordScalarCoord_mul_comm, ← mul_assoc, ← mul_assoc,
        hss, one_mul]
      have hj : cliffordConj (𝔢 j) = -𝔢 j := by
        rw [cliffordConj_apply, involute_ι, map_neg, reverse_ι]
      have h0 := euclideanCliffordBasis_repr_eq_cliffordScalarCoord (euclideanPseudoscalar 5) {j}
      rw [euclideanCliffordMonomial_singleton] at h0
      rw [hj, neg_mul, map_neg, euclideanPseudoscalar, ← euclideanCliffordBasis_eq_monomial,
        Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right (by
          intro h; have := congrArg Finset.card h; simp at this)] at h0
      rw [euclideanCliffordBasis_eq_monomial] at h0
      change (0 : ℝ) = -(cliffordScalarCoord 5) (_ * euclideanPseudoscalar 5) at h0
      linarith
  choose A hA using hrow
  have hA' : ∀ j, (∑ i, A j i • 𝔢 i) = x * 𝔢 j * star x := fun j => by
    rw [← ι_eq_sum_smul_generator]; exact hA j
  have horth : Matrix.of A ∈ Matrix.orthogonalGroup (Fin 5) ℝ :=
    of_mem_orthogonalGroup_iff.2 (spinRow_orthonormal hss hss' hA')
  set B : Matrix.orthogonalGroup (Fin 5) ℝ := ⟨Matrix.of A, horth⟩ with hBdef
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hss
    exact zero_ne_one hss
  rcases det_orthogonalGroup_eq_one_or B with hdet | hdet
  · -- a rotation: `x = ±t`, `t ∈ Spin(5)`
    obtain ⟨t, ht⟩ := exists_spinOrthogonal_eq B hdet
    have hrowt : ∀ j, (t : EuclideanCliffordAlgebra 5) * 𝔢 j * star (t : EuclideanCliffordAlgebra 5) =
        x * 𝔢 j * star x := fun j => by
      have hji : ∀ i, spinMatrix t j i = A j i := fun i =>
        congrArg (fun C : Matrix.orthogonalGroup (Fin 5) ℝ => (C : Matrix (Fin 5) (Fin 5) ℝ) j i) ht
      have h1 := spinMatrix_spec t j
      rw [spinGroup.coe_star] at h1
      rw [← h1, ← hA' j]
      exact Finset.sum_congr rfl fun i _ => by rw [hji i]
    have hts : star (t : EuclideanCliffordAlgebra 5) * t = 1 := spinGroup.coe_star_mul_self t
    have htt : (t : EuclideanCliffordAlgebra 5) * star (t : EuclideanCliffordAlgebra 5) = 1 :=
      spinGroup.mul_star_self_of_mem t.2
    set u := star (t : EuclideanCliffordAlgebra 5) * x with hudef
    have hcomm : ∀ j, Commute (𝔢 j) u := fun j => by
      have hxe : x * 𝔢 j =
          (t : EuclideanCliffordAlgebra 5) * 𝔢 j * star (t : EuclideanCliffordAlgebra 5) * x := by
        rw [hrowt j, mul_assoc _ (star x), hss, mul_one]
      refine (?_ : u * 𝔢 j = 𝔢 j * u).symm
      calc u * 𝔢 j = star (t : EuclideanCliffordAlgebra 5) * (x * 𝔢 j) := by rw [hudef, mul_assoc]
        _ = star (t : EuclideanCliffordAlgebra 5) *
            ((t : EuclideanCliffordAlgebra 5) * 𝔢 j * star (t : EuclideanCliffordAlgebra 5) * x) := by
          rw [hxe]
        _ = (star (t : EuclideanCliffordAlgebra 5) * t) * 𝔢 j * u := by rw [hudef]; noncomm_ring
        _ = 𝔢 j * u := by rw [hts, one_mul]
    obtain ⟨a, b, hab⟩ := (mem_center_iff_of_odd (by decide : Odd 5) u).mp
      (mem_center_of_forall_commute_gen hcomm)
    have hb : b • euclideanPseudoscalar 5 = 0 := by
      have hts_even : star (t : EuclideanCliffordAlgebra 5) ∈ evenOdd (euclideanQuadraticForm 5) 0 := by
        rw [CliffordAlgebra.star_def, reverse_mem_evenOdd_iff, involute_mem_evenOdd_iff]
        have := spinGroup.mem_even t.2
        rwa [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule,
          SetLike.mem_coe] at this
      have hu_even : u ∈ evenOdd (euclideanQuadraticForm 5) 0 := by
        have := evenOdd_mul_le (euclideanQuadraticForm 5) 0 0
          (Submodule.mul_mem_mul hts_even heven)
        simpa using this
      have hbe : b • euclideanPseudoscalar 5 ∈ evenOdd (euclideanQuadraticForm 5) 0 := by
        rw [show b • euclideanPseudoscalar 5 = u - algebraMap ℝ _ a by rw [hab]; abel]
        exact Submodule.sub_mem _ hu_even
          (one_le_evenOdd_zero _ (Submodule.mem_one.mpr ⟨a, rfl⟩))
      have hbo : b • euclideanPseudoscalar 5 ∈ evenOdd (euclideanQuadraticForm 5) 1 := by
        have := euclideanPseudoscalar_mem_evenOdd (n := 5)
        rw [show ((5 : ℕ) : ZMod 2) = 1 by decide] at this
        exact Submodule.smul_mem _ _ this
      exact Submodule.disjoint_def.mp (evenOdd_isCompl (euclideanQuadraticForm 5)).disjoint _ hbe hbo
    have ha : algebraMap ℝ (EuclideanCliffordAlgebra 5) a = u := by rw [hab, hb, add_zero]
    have hxu : x = (t : EuclideanCliffordAlgebra 5) * u := by
      rw [hudef, ← mul_assoc, htt, one_mul]
    have ha2 : a * a = 1 := by
      have h := hss
      rw [hxu, star_mul, ← ha, CliffordAlgebra.star_algebraMap, mul_assoc, ← mul_assoc (star _),
        hts, one_mul, ← map_mul] at h
      exact (algebraMap ℝ (EuclideanCliffordAlgebra 5)).injective (by rw [h, map_one])
    rcases mul_self_eq_one_iff.mp ha2 with rfl | rfl
    · rw [hxu, ← ha, map_one, mul_one]
      exact t.2
    · rw [hxu, ← ha, map_neg, map_one, mul_neg_one]
      have hm : (-1 : EuclideanCliffordAlgebra 5) ∈ spinGroup (euclideanQuadraticForm 5) := by
        have := ι_mul_ι_mem_spinGroup (n := 5) (v := standardBasisVector 0)
          (w := standardBasisVector 0) (by simp [standardBasisVector, Fin.sum_univ_five])
          (by simp [standardBasisVector, Fin.sum_univ_five])
        rwa [gen_mul_gen_self] at this
      simpa using Submonoid.mul_mem _ hm t.2
  · -- an antirotation is impossible
    exfalso
    obtain ⟨p, m, hpar, hdetm, hp, -⟩ := exists_pinOrthogonal_eq B
    rw [hdet] at hdetm
    have hm : Odd m := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℝ) ≠ 1)).1 hdetm.symm
    rw [(ZMod.natCast_eq_one_iff_odd).mpr hm] at hpar
    have hrowp : ∀ j, x * 𝔢 j * star x =
        -((p : EuclideanCliffordAlgebra 5) * 𝔢 j * star (p : EuclideanCliffordAlgebra 5)) := fun j => by
      have hji : ∀ i, pinMatrix p j i = A j i := fun i =>
        congrArg (fun C : Matrix.orthogonalGroup (Fin 5) ℝ => (C : Matrix (Fin 5) (Fin 5) ℝ) j i) hp
      have h2 := pinMatrix_spec p j
      rw [pinGroup.coe_star, involute_eq_of_mem_odd hpar, neg_mul, neg_mul] at h2
      rw [← hA' j, ← h2]
      exact Finset.sum_congr rfl fun i _ => by rw [hji i]
    have hps : star (p : EuclideanCliffordAlgebra 5) * p = 1 := pinGroup.star_mul_self_of_mem p.2
    have hpp : (p : EuclideanCliffordAlgebra 5) * star (p : EuclideanCliffordAlgebra 5) = 1 :=
      pinGroup.mul_star_self_of_mem p.2
    set u := star (p : EuclideanCliffordAlgebra 5) * x with hudef
    have hpstar_odd : star (p : EuclideanCliffordAlgebra 5) ∈ evenOdd (euclideanQuadraticForm 5) 1 := by
      rw [CliffordAlgebra.star_def, reverse_mem_evenOdd_iff, involute_mem_evenOdd_iff]
      exact hpar
    have hinv : involute u = -u := by
      have hu : u ∈ evenOdd (euclideanQuadraticForm 5) 1 := by
        have := evenOdd_mul_le (euclideanQuadraticForm 5) 1 0 (Submodule.mul_mem_mul hpstar_odd heven)
        simpa using this
      exact involute_eq_of_mem_odd hu
    have hanti : ∀ j, u * 𝔢 j = -(𝔢 j * u) := fun j => by
      have hxe : x * 𝔢 j =
          -((p : EuclideanCliffordAlgebra 5) * 𝔢 j * star (p : EuclideanCliffordAlgebra 5) * x) := by
        rw [← neg_mul, ← hrowp j, mul_assoc _ (star x), hss, mul_one]
      calc u * 𝔢 j = star (p : EuclideanCliffordAlgebra 5) * (x * 𝔢 j) := by rw [hudef, mul_assoc]
        _ = star (p : EuclideanCliffordAlgebra 5) *
            -((p : EuclideanCliffordAlgebra 5) * 𝔢 j * star (p : EuclideanCliffordAlgebra 5) * x) := by
          rw [hxe]
        _ = -((star (p : EuclideanCliffordAlgebra 5) * p) * 𝔢 j * u) := by rw [hudef]; noncomm_ring
        _ = -(𝔢 j * u) := by rw [hps, one_mul]
    have hu0 := eq_zero_of_involute_eq_neg_of_anticommute (by norm_num) hinv hanti
    apply hx0
    rw [← one_mul x, ← hpp, mul_assoc, ← hudef, hu0, mul_zero]


/-- **`Cl_{0,4} ≅ Cl⁺_{0,5}` intertwines the conjugations**: both sides are anti-automorphisms, and
on a vector `ē₀ = −e₀ ↦ −e₀e′ = e′e₀ = (e₀e′)‾`. -/
theorem euclideanEvenEquiv_star (a : EuclideanCliffordAlgebra 4) :
    (euclideanEvenEquiv 4 (star a) : EuclideanCliffordAlgebra 5) =
      star (euclideanEvenEquiv 4 a : EuclideanCliffordAlgebra 5) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [CliffordAlgebra.star_algebraMap, AlgEquiv.commutes, Subalgebra.coe_algebraMap,
      CliffordAlgebra.star_algebraMap]
  | ι v =>
    have hs : ∀ w : Fin 5 → ℝ, star (ι₅ w) = -ι₅ w := fun w => by
      rw [CliffordAlgebra.star_def, involute_ι, map_neg, reverse_ι]
    have hanti : ι₅ (Fin.cons 0 v) * ι₅ (Fin.cons 1 0) = -(ι₅ (Fin.cons 1 0) * ι₅ (Fin.cons 0 v)) := by
      rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap]
      rw [QuadraticMap.polar, euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply,
        QuadraticMap.weightedSumSquares_apply, QuadraticMap.weightedSumSquares_apply]
      simp [Fin.sum_univ_succ]
    rw [CliffordAlgebra.star_def, involute_ι, map_neg, reverse_ι, map_neg, Subalgebra.coe_neg,
      euclideanEvenEquiv_ι, star_mul, hs, hs, neg_mul_neg, hanti]
  | mul a b ha hb =>
    rw [star_mul, map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, ha, hb, star_mul]
  | add a b ha hb =>
    rw [star_add, map_add, map_add, Subalgebra.coe_add, Subalgebra.coe_add, ha, hb, star_add]

/-- `Cl⁺_{0,5} ≅ Cl_{0,4} ≅ ℍ(2)`. -/
def evenFiveQuaternionMatrixEquiv :
    CliffordAlgebra.even (euclideanQuadraticForm 5) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  (euclideanEvenEquiv 4).symm.trans cliffordQuaternionMatrixEquiv

theorem spinGroup_five_mem_even (s : spinGroup (euclideanQuadraticForm 5)) :
    (s : EuclideanCliffordAlgebra 5) ∈ CliffordAlgebra.even (euclideanQuadraticForm 5) :=
  spinGroup.mem_even s.2

/-- The image of `s ∈ Spin(5)` in `ℍ(2)` is unitary. -/
theorem evenFiveQuaternionMatrixEquiv_mem_unitary (s : spinGroup (euclideanQuadraticForm 5)) :
    evenFiveQuaternionMatrixEquiv ⟨s, spinGroup_five_mem_even s⟩ ∈
      unitary (Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) := by
  set a := (euclideanEvenEquiv 4).symm ⟨s, spinGroup_five_mem_even s⟩ with hadef
  have hEa : (euclideanEvenEquiv 4 a : EuclideanCliffordAlgebra 5) = s := by
    rw [hadef, AlgEquiv.apply_symm_apply]
  have key : ∀ b c : EuclideanCliffordAlgebra 4,
      (euclideanEvenEquiv 4 b : EuclideanCliffordAlgebra 5) = euclideanEvenEquiv 4 c → b = c :=
    fun b c h => (euclideanEvenEquiv 4).injective (Subtype.ext h)
  have h1 : star a * a = 1 := key _ _ (by
    rw [map_mul, Subalgebra.coe_mul, euclideanEvenEquiv_star, hEa, map_one, Subalgebra.coe_one]
    exact spinGroup.star_mul_self_of_mem s.2)
  have h2 : a * star a = 1 := key _ _ (by
    rw [map_mul, Subalgebra.coe_mul, euclideanEvenEquiv_star, hEa, map_one, Subalgebra.coe_one]
    exact spinGroup.mul_star_self_of_mem s.2)
  change cliffordQuaternionMatrixEquiv a ∈ _
  rw [Unitary.mem_iff, ← cliffordQuaternionMatrixEquiv_star, ← map_mul, ← map_mul, h1, h2, map_one]
  exact ⟨rfl, rfl⟩

/-- `s ∈ Spin(5)` as an element of the even subalgebra. -/
def spinFiveToEven (s : spinGroup (euclideanQuadraticForm 5)) :
    CliffordAlgebra.even (euclideanQuadraticForm 5) :=
  ⟨s, spinGroup_five_mem_even s⟩

theorem spinFiveToEven_one : spinFiveToEven 1 = 1 := Subtype.ext rfl

theorem spinFiveToEven_mul (s t : spinGroup (euclideanQuadraticForm 5)) :
    spinFiveToEven (s * t) = spinFiveToEven s * spinFiveToEven t := Subtype.ext rfl

/-- `Spin(5) → U(2, ℍ)`. -/
def spinFiveHom : spinGroup (euclideanQuadraticForm 5) →* unitary (Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) where
  toFun s := ⟨evenFiveQuaternionMatrixEquiv (spinFiveToEven s), evenFiveQuaternionMatrixEquiv_mem_unitary s⟩
  map_one' := Subtype.ext (by
    simp only [spinFiveToEven_one, map_one, OneMemClass.coe_one])
  map_mul' s t := Subtype.ext (by
    simp only [spinFiveToEven_mul, map_mul, Submonoid.coe_mul])

theorem spinFiveHom_apply (s : spinGroup (euclideanQuadraticForm 5)) :
    (spinFiveHom s).1 = evenFiveQuaternionMatrixEquiv (spinFiveToEven s) := rfl

theorem spinFiveHom_bijective : Function.Bijective spinFiveHom := by
  refine ⟨fun s t h => ?_, fun M => ?_⟩
  · have h1 := congrArg Subtype.val h
    rw [spinFiveHom_apply, spinFiveHom_apply] at h1
    have h2 := evenFiveQuaternionMatrixEquiv.injective h1
    exact Subtype.ext (congrArg (fun z : CliffordAlgebra.even (euclideanQuadraticForm 5) =>
      (z : EuclideanCliffordAlgebra 5)) h2)
  · obtain ⟨a, ha⟩ : ∃ a, a = cliffordQuaternionMatrixEquiv.symm M.1 := ⟨_, rfl⟩
    have hstar : star a * a = 1 := by
      apply cliffordQuaternionMatrixEquiv.injective
      rw [map_mul, cliffordQuaternionMatrixEquiv_star, ha, AlgEquiv.apply_symm_apply, map_one]
      exact Unitary.star_mul_self_of_mem M.2
    obtain ⟨y, hy⟩ : ∃ y : CliffordAlgebra.even (euclideanQuadraticForm 5), y = euclideanEvenEquiv 4 a :=
      ⟨_, rfl⟩
    have hmem : (y : EuclideanCliffordAlgebra 5) ∈ spinGroup (euclideanQuadraticForm 5) := by
      rw [mem_spinGroup_five_iff]
      refine ⟨?_, ?_⟩
      · have := y.2
        rwa [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule,
          SetLike.mem_coe] at this
      · rw [hy, ← euclideanEvenEquiv_star, ← Subalgebra.coe_mul, ← map_mul, hstar, map_one,
          Subalgebra.coe_one]
    refine ⟨⟨y, hmem⟩, Subtype.ext ?_⟩
    rw [spinFiveHom_apply, show spinFiveToEven ⟨y, hmem⟩ = y from Subtype.ext rfl, hy,
      evenFiveQuaternionMatrixEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, ha,
      AlgEquiv.apply_symm_apply]

/-- **`Spin(5) ≅ Sp(2)`**: through `Cl⁺_{0,5} ≅ Cl_{0,4} ≅ ℍ(2)`, conjugation becoming the conjugate
transpose, `Spin(5)`, the unit sphere of `Cl⁺_{0,5}`, goes onto the unitary group `U(2, ℍ) = Sp(2)`
of the quaternionic `2 × 2` matrices. -/
def spinFiveEquiv :
    spinGroup (euclideanQuadraticForm 5) ≃* unitary (Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) :=
  MulEquiv.ofBijective spinFiveHom spinFiveHom_bijective

end CliffordAnalysis
