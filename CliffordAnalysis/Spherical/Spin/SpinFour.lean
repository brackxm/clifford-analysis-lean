/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Spin.PinSurjective
public import CliffordAnalysis.Spherical.Spin.SpinThree
public import CliffordAnalysis.Euclidean.QuaternionMatrix
public import Mathlib.RingTheory.Artinian.Module

/-!
# `Spin(4) ≅ Sp(1) × Sp(1) ≅ Spin(3) × Spin(3)`

[DSS92, 0.5.3, p. 41]: `Spin(4)` is the unit sphere `{s ∈ Cl⁺_{0,4} : s̄ s = 1}`
(`mem_spinGroup_four_iff`), it embeds in `Sp(1) × Sp(1)` through `Cl⁺_{0,4} ≅ ℍ × ℍ`, and in fact
`Spin(4) ≅ Sp(1) × Sp(1) ≅ Spin(3) × Spin(3)` (`spinFourEquiv`, `spinFourEquivSpinThreeProd`), the
last of which the source states with "the proof of which is omitted here".

## The argument

* **The unit sphere.** For even `s` with `s̄ s = 1`, `y = s v s̄` is odd with `ȳ = −y`; in `Cl_{0,4}`
  the odd monomials have one or three factors and `ē_A = e_A` for three, so `y` is a vector
  (`mem_range_ι_of_odd_of_star_eq_neg_four`). Thus `v ↦ s v s̄` is orthogonal; were it an
  antirotation, `p̄ s` for an odd `p ∈ Pin(4)` acting alike would anticommute with every generator
  (`eq_zero_of_involute_eq_neg_of_anticommute`); being a rotation `x ↦ t x t̄`, `t ∈ Spin(4)`, the even
  `t̄ s` commutes with every generator, so is a real scalar of square `1`; this last part holds
  in every dimension where the even central elements are real (`mem_spinGroup_of_sum_smul_eq`).
* **The block form.** Under `Φ : Cl_{0,4} ≅ ℍ(2)` (`Euclidean/QuaternionMatrix.lean`),
  `Φ(e_N) = [[0, −1], [−1, 0]]`, and `x ↦ P Φ(x) P / 2`, `P = [[1, 1], [1, −1]]`, sends it to
  `diag(−1, 1)` (`spinFourBlock_euclideanPseudoscalar`). Even elements commute with `e_N` and odd ones
  anticommute, so `x` is even exactly when its block is diagonal
  (`mem_evenOdd_zero_iff_spinFourBlock`). `P` being real and symmetric, the conjugation is still the
  conjugate transpose (`spinFourBlock_star`), componentwise on diagonal blocks.
* **The isomorphism.** `s ↦` the diagonal of its block is a homomorphism into `Sp(1) × Sp(1)`,
  injective, and onto: a pair of unit quaternions is the block of an even `x` with `x̄ x = 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

variable {n : ℕ}

/-- The coordinates of the conjugate: `[x̄]_S = (−1)^{|S| + C(|S|, 2)} [x]_S`. -/
theorem euclideanCliffordBasis_repr_cliffordConj (x : EuclideanCliffordAlgebra n)
    (s : Finset (Fin n)) :
    (euclideanCliffordBasis n).repr (cliffordConj x) s =
      (-1 : ℝ) ^ (s.card + s.card.choose 2) * (euclideanCliffordBasis n).repr x s := by
  have hc : cliffordConj x = ∑ t, ((-1 : ℝ) ^ (t.card + t.card.choose 2) *
      (euclideanCliffordBasis n).repr x t) • euclideanCliffordBasis n t := by
    conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, euclideanCliffordBasis_eq_monomial, cliffordConj_euclideanCliffordMonomial,
      smul_smul, mul_comm]
  rw [hc, (euclideanCliffordBasis n).repr_sum_self]

/-- **In `Cl_{0,4}` an odd `x` with `x̄ = −x` is a vector**: the odd monomials have one or three
factors, and `ē_A = e_A` for `#A = 3`. -/
theorem mem_range_ι_of_odd_of_star_eq_neg_four {x : EuclideanCliffordAlgebra 4}
    (hx : x ∈ evenOdd (euclideanQuadraticForm 4) 1) (hs : star x = -x) :
    x ∈ LinearMap.range (ι (euclideanQuadraticForm 4)) := by
  rw [range_ι_eq_euclideanGrade_one, mem_euclideanGrade_iff]
  intro s hxs
  have hodd := (mem_evenOdd_iff x 1).mp hx s hxs
  have hcard : s.card ≤ 4 := by simpa using s.card_le_univ
  have hconj := euclideanCliffordBasis_repr_cliffordConj x s
  have hcs : cliffordConj x = star x := by rw [cliffordConj_apply, CliffordAlgebra.star_def]
  rw [hcs, hs, map_neg, Finsupp.neg_apply] at hconj
  obtain h | h | h | h | h : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by
    omega
  · rw [h] at hodd; exact absurd hodd (by decide)
  · exact h
  · rw [h] at hodd; exact absurd hodd (by decide)
  · rw [h] at hconj
    norm_num at hconj
    exact absurd (by linarith : (euclideanCliffordBasis 4).repr x s = 0) hxs
  · rw [h] at hodd; exact absurd hodd (by decide)

local notation "𝔸ₙ" => EuclideanCliffordAlgebra n
local notation "𝔢ₙ" i:max => ι (euclideanQuadraticForm n) (standardBasisVector (n := n) i)

/-- **An even unit acting on vectors is in `Spin(n)`** when the even central elements are real,
the common core of `mem_spinGroup_four_iff` and `mem_spinGroup_five_iff`: for `x` even with
`x̄ x = 1` and `x eⱼ x̄ = ∑ᵢ Aⱼᵢ eᵢ`, `y ↦ x y x̄` is orthogonal; an antirotation is excluded by
parity, and for a rotation `x ↦ t x t̄`, `t ∈ Spin(n)`, the even `t̄ x` commutes with every `eⱼ`,
hence is `±1`. -/
theorem mem_spinGroup_of_sum_smul_eq (hn : 0 < n) {x : 𝔸ₙ}
    (heven : x ∈ evenOdd (euclideanQuadraticForm n) 0) (hss : star x * x = 1)
    {A : Fin n → Fin n → ℝ} (hA' : ∀ j, (∑ i, A j i • 𝔢ₙ i) = x * 𝔢ₙ j * star x)
    (hcen : ∀ u ∈ evenOdd (euclideanQuadraticForm n) 0, (∀ j, Commute (𝔢ₙ j) u) →
      ∃ a : ℝ, algebraMap ℝ 𝔸ₙ a = u) :
    x ∈ spinGroup (euclideanQuadraticForm n) := by
  have : Module.Finite ℝ 𝔸ₙ := Module.Finite.of_basis (euclideanCliffordBasis n)
  have : IsArtinianRing 𝔸ₙ := IsArtinianRing.of_finite ℝ 𝔸ₙ
  have hss' : x * star x = 1 := mul_eq_one_comm.mp hss
  have horth : Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    of_mem_orthogonalGroup_iff.2 (spinRow_orthonormal hss hss' hA')
  set B : Matrix.orthogonalGroup (Fin n) ℝ := ⟨Matrix.of A, horth⟩ with hBdef
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hss
    exact zero_ne_one hss
  rcases det_orthogonalGroup_eq_one_or B with hdet | hdet
  · -- a rotation: `x = ±t`, `t ∈ Spin(n)`
    obtain ⟨t, ht⟩ := exists_spinOrthogonal_eq B hdet
    have hrowt : ∀ j, (t : 𝔸ₙ) * 𝔢ₙ j * star (t : 𝔸ₙ) =
        x * 𝔢ₙ j * star x := fun j => by
      have hji : ∀ i, spinMatrix t j i = A j i := fun i =>
        congrArg (fun C : Matrix.orthogonalGroup (Fin n) ℝ => (C : Matrix (Fin n) (Fin n) ℝ) j i)
          ht
      have h1 := spinMatrix_spec t j
      rw [spinGroup.coe_star] at h1
      rw [← h1, ← hA' j]
      exact Finset.sum_congr rfl fun i _ => by rw [hji i]
    have hts : star (t : 𝔸ₙ) * t = 1 := spinGroup.coe_star_mul_self t
    have htt : (t : 𝔸ₙ) * star (t : 𝔸ₙ) = 1 :=
      spinGroup.mul_star_self_of_mem t.2
    set u := star (t : 𝔸ₙ) * x with hudef
    have hcomm : ∀ j, Commute (𝔢ₙ j) u := fun j => by
      have hxe : x * 𝔢ₙ j =
          (t : 𝔸ₙ) * 𝔢ₙ j * star (t : 𝔸ₙ) * x := by
        rw [hrowt j, mul_assoc _ (star x), hss, mul_one]
      refine (?_ : u * 𝔢ₙ j = 𝔢ₙ j * u).symm
      calc u * 𝔢ₙ j = star (t : 𝔸ₙ) * (x * 𝔢ₙ j) := by rw [hudef, mul_assoc]
        _ = star (t : 𝔸ₙ) *
            ((t : 𝔸ₙ) * 𝔢ₙ j * star (t : 𝔸ₙ) * x) := by
          rw [hxe]
        _ = (star (t : 𝔸ₙ) * t) * 𝔢ₙ j * u := by rw [hudef]; noncomm_ring
        _ = 𝔢ₙ j * u := by rw [hts, one_mul]
    have hts_even : star (t : 𝔸ₙ) ∈ evenOdd (euclideanQuadraticForm n) 0 := by
      rw [CliffordAlgebra.star_def, reverse_mem_evenOdd_iff, involute_mem_evenOdd_iff]
      have := spinGroup.mem_even t.2
      rwa [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule,
        SetLike.mem_coe] at this
    have hu_even : u ∈ evenOdd (euclideanQuadraticForm n) 0 := by
      simpa using evenOdd_mul_le (euclideanQuadraticForm n) 0 0
        (Submodule.mul_mem_mul hts_even heven)
    obtain ⟨a, ha⟩ := hcen u hu_even hcomm
    have hxu : x = (t : 𝔸ₙ) * u := by
      rw [hudef, ← mul_assoc, htt, one_mul]
    have ha2 : a * a = 1 := by
      have h := hss
      rw [hxu, star_mul, ← ha, CliffordAlgebra.star_algebraMap, mul_assoc, ← mul_assoc (star _),
        hts, one_mul, ← map_mul] at h
      exact (algebraMap ℝ (𝔸ₙ)).injective (by rw [h, map_one])
    rcases mul_self_eq_one_iff.mp ha2 with rfl | rfl
    · rw [hxu, ← ha, map_one, mul_one]
      exact t.2
    · rw [hxu, ← ha, map_neg, map_one, mul_neg_one]
      have hm : (-1 : 𝔸ₙ) ∈ spinGroup (euclideanQuadraticForm n) := by
        have h1 : ∑ k, standardBasisVector (⟨0, hn⟩ : Fin n) k ^ 2 = 1 := by
          simp [standardBasisVector, Pi.single_apply, ite_pow]
        have := ι_mul_ι_mem_spinGroup h1 h1
        rwa [gen_mul_gen_self] at this
      simpa using Submonoid.mul_mem _ hm t.2
  · -- an antirotation is impossible
    exfalso
    obtain ⟨p, m, hpar, hdetm, hp, -⟩ := exists_pinOrthogonal_eq B
    rw [hdet] at hdetm
    have hm : Odd m := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℝ) ≠ 1)).1 hdetm.symm
    rw [(ZMod.natCast_eq_one_iff_odd).mpr hm] at hpar
    have hrowp : ∀ j, x * 𝔢ₙ j * star x =
        -((p : 𝔸ₙ) * 𝔢ₙ j * star (p : 𝔸ₙ)) := fun j => by
      have hji : ∀ i, pinMatrix p j i = A j i := fun i =>
        congrArg (fun C : Matrix.orthogonalGroup (Fin n) ℝ => (C : Matrix (Fin n) (Fin n) ℝ) j i)
          hp
      have h2 := pinMatrix_spec p j
      rw [pinGroup.coe_star, involute_eq_of_mem_odd hpar, neg_mul, neg_mul] at h2
      rw [← hA' j, ← h2]
      exact Finset.sum_congr rfl fun i _ => by rw [hji i]
    have hps : star (p : 𝔸ₙ) * p = 1 := pinGroup.star_mul_self_of_mem p.2
    have hpp : (p : 𝔸ₙ) * star (p : 𝔸ₙ) = 1 :=
      pinGroup.mul_star_self_of_mem p.2
    set u := star (p : 𝔸ₙ) * x with hudef
    have hpstar_odd : star (p : 𝔸ₙ) ∈ evenOdd (euclideanQuadraticForm n) 1 := by
      rw [CliffordAlgebra.star_def, reverse_mem_evenOdd_iff, involute_mem_evenOdd_iff]
      exact hpar
    have hinv : involute u = -u := by
      have hu : u ∈ evenOdd (euclideanQuadraticForm n) 1 := by
        have := evenOdd_mul_le (euclideanQuadraticForm n) 1 0
          (Submodule.mul_mem_mul hpstar_odd heven)
        simpa using this
      exact involute_eq_of_mem_odd hu
    have hanti : ∀ j, u * 𝔢ₙ j = -(𝔢ₙ j * u) := fun j => by
      have hxe : x * 𝔢ₙ j =
          -((p : 𝔸ₙ) * 𝔢ₙ j * star (p : 𝔸ₙ) * x) := by
        rw [← neg_mul, ← hrowp j, mul_assoc _ (star x), hss, mul_one]
      calc u * 𝔢ₙ j = star (p : 𝔸ₙ) * (x * 𝔢ₙ j) := by rw [hudef, mul_assoc]
        _ = star (p : 𝔸ₙ) *
            -((p : 𝔸ₙ) * 𝔢ₙ j * star (p : 𝔸ₙ) * x) := by
          rw [hxe]
        _ = -((star (p : 𝔸ₙ) * p) * 𝔢ₙ j * u) := by rw [hudef]; noncomm_ring
        _ = -(𝔢ₙ j * u) := by rw [hps, one_mul]
    have hu0 := eq_zero_of_involute_eq_neg_of_anticommute hinv hanti
    apply hx0
    rw [← one_mul x, ← hpp, mul_assoc, ← hudef, hu0, mul_zero]

local notation "ι₄" => ι (euclideanQuadraticForm 4)
local notation "𝔢" i:max => ι (euclideanQuadraticForm 4) (standardBasisVector (n := 4) i)

/-- **`Spin(4)` is the unit sphere of `Cl⁺_{0,4}`** [DSS92, 0.5.3, p. 41]: an even `s` with `s̄ s = 1`
keeps vectors as vectors (`mem_range_ι_of_odd_of_star_eq_neg_four`), so `y ↦ s y s̄` is orthogonal;
an antirotation is excluded by parity, and for a rotation `x ↦ t x t̄`, `t ∈ Spin(4)`, the even
`t̄ s` is central, hence `±1`. -/
theorem mem_spinGroup_four_iff (x : EuclideanCliffordAlgebra 4) :
    x ∈ spinGroup (euclideanQuadraticForm 4) ↔
      x ∈ evenOdd (euclideanQuadraticForm 4) 0 ∧ star x * x = 1 := by
  have hev : ∀ y, y ∈ CliffordAlgebra.even (euclideanQuadraticForm 4) ↔
      y ∈ evenOdd (euclideanQuadraticForm 4) 0 := fun y => by
    rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule, SetLike.mem_coe]
  refine ⟨fun h => ⟨(hev x).mp (spinGroup.mem_even h), spinGroup.star_mul_self_of_mem h⟩,
    fun ⟨heven, hss⟩ => ?_⟩
  have hstar_even : star x ∈ evenOdd (euclideanQuadraticForm 4) 0 := by
    rw [CliffordAlgebra.star_def, reverse_mem_evenOdd_iff, involute_mem_evenOdd_iff]
    exact heven
  -- the rows of `y ↦ x y x̄`
  have hrow : ∀ j : Fin 4, ∃ v : Fin 4 → ℝ, ι₄ v = x * 𝔢 j * star x := fun j => by
    refine mem_range_ι_of_odd_of_star_eq_neg_four ?_ ?_
    · have h1 := evenOdd_mul_le (euclideanQuadraticForm 4) 0 1
        (Submodule.mul_mem_mul heven (ι_mem_evenOdd_one _ (standardBasisVector (n := 4) j)))
      have h2 := evenOdd_mul_le (euclideanQuadraticForm 4) _ 0 (Submodule.mul_mem_mul h1 hstar_even)
      simpa using h2
    · rw [star_mul, star_mul, star_star, CliffordAlgebra.star_def, involute_ι, map_neg,
        reverse_ι, neg_mul, mul_neg, ← mul_assoc]
  choose A hA using hrow
  exact mem_spinGroup_of_sum_smul_eq (by norm_num) heven hss
    (fun j => by rw [← ι_eq_sum_smul_generator]; exact hA j) fun u _ hcomm =>
    Algebra.mem_bot.mp ((center_eq_bot_of_even (by decide : Even 4)) ▸
      mem_center_of_forall_commute_gen hcomm)

/-! ### `Cl⁺_{0,4}` inside `ℍ(2)` -/

/-- `P = [[1, 1], [1, −1]]`, with `P² = 2`. -/
def blockP : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) := !![1, 1; 1, -1]

theorem blockP_mul_self : blockP * blockP = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;> simp [blockP, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem star_blockP : star blockP = blockP := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;> simp [blockP, Matrix.star_apply]

/-- `a ↦ P Φ(a) P / 2`, `Φ : Cl_{0,4} ≅ ℍ(2)`: it diagonalizes the pseudoscalar. -/
def spinFourBlock (a : EuclideanCliffordAlgebra 4) : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  (2⁻¹ : ℝ) • (blockP * cliffordQuaternionMatrixHom a * blockP)

theorem spinFourBlock_mul (a b : EuclideanCliffordAlgebra 4) :
    spinFourBlock (a * b) = spinFourBlock a * spinFourBlock b := by
  simp only [spinFourBlock, map_mul]
  rw [smul_mul_smul_comm]
  have key : blockP * cliffordQuaternionMatrixHom a * blockP *
      (blockP * cliffordQuaternionMatrixHom b * blockP) =
      (2 : ℝ) • (blockP * (cliffordQuaternionMatrixHom a * cliffordQuaternionMatrixHom b) * blockP) := by
    calc _ = blockP * cliffordQuaternionMatrixHom a * (blockP * blockP) *
          cliffordQuaternionMatrixHom b * blockP := by noncomm_ring
      _ = _ := by rw [blockP_mul_self]; simp only [mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
  rw [key, smul_smul]
  norm_num

theorem spinFourBlock_one : spinFourBlock 1 = 1 := by
  rw [spinFourBlock, map_one, Matrix.mul_one, blockP_mul_self, smul_smul]
  norm_num

theorem spinFourBlock_star (a : EuclideanCliffordAlgebra 4) :
    spinFourBlock (star a) = star (spinFourBlock a) := by
  have hsm : ∀ (r : ℝ) (M : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)), star (r • M) = r • star M :=
    fun r M => Matrix.ext fun i j => by simp [Matrix.star_apply]
  rw [spinFourBlock, spinFourBlock, show cliffordQuaternionMatrixHom (star a) =
      cliffordQuaternionMatrixEquiv (star a) from rfl, cliffordQuaternionMatrixEquiv_star, hsm,
    star_mul, star_mul, star_blockP, mul_assoc]
  rfl

theorem euclideanPseudoscalar_four : euclideanPseudoscalar 4 = 𝔢 0 * 𝔢 1 * 𝔢 2 * 𝔢 3 := by
  rw [euclideanPseudoscalar, euclideanCliffordMonomial, Fin.sort_univ]
  simp [List.finRange_succ, mul_assoc]

/-- `P Φ(e_N) P / 2 = diag(−1, 1)`. -/
theorem spinFourBlock_euclideanPseudoscalar :
    spinFourBlock (euclideanPseudoscalar 4) = !![-1, 0; 0, 1] := by
  rw [euclideanPseudoscalar_four, spinFourBlock]
  simp only [map_mul, cliffordQuaternionMatrixHom_ι, quaternionMatrixVector,
    Fintype.linearCombination_apply, Fin.sum_univ_four, quaternionMatrixGen]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [blockP, standardBasisVector] <;> norm_num

/-- **The even part goes to the diagonal**: an even `x` commutes with `e_N`, so `P Φ(x) P / 2`
commutes with `diag(−1, 1)`. -/
theorem spinFourBlock_offDiag_of_even {x : EuclideanCliffordAlgebra 4}
    (hx : x ∈ evenOdd (euclideanQuadraticForm 4) 0) :
    spinFourBlock x 0 1 = 0 ∧ spinFourBlock x 1 0 = 0 := by
  have hx' : x ∈ CliffordAlgebra.even (euclideanQuadraticForm 4) := by
    rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule, SetLike.mem_coe]
    exact hx
  have hc := (commute_euclideanPseudoscalar_of_mem_even hx').eq
  have hb := congrArg spinFourBlock hc
  rw [spinFourBlock_mul, spinFourBlock_mul, spinFourBlock_euclideanPseudoscalar] at hb
  have h01 := congrFun (congrFun hb 0) 1
  have h10 := congrFun (congrFun hb 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  constructor
  · have : (2 : ℝ) • spinFourBlock x 0 1 = 0 := by rw [two_smul]; nth_rewrite 2 [← h01]; abel
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  · have : (2 : ℝ) • spinFourBlock x 1 0 = 0 := by rw [two_smul]; nth_rewrite 1 [h10]; abel
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-- For even `n`, odd elements anticommute with `e_N`. -/
theorem euclideanPseudoscalar_mul_of_odd {x : EuclideanCliffordAlgebra 4}
    (hx : x ∈ evenOdd (euclideanQuadraticForm 4) 1) :
    euclideanPseudoscalar 4 * x = -(x * euclideanPseudoscalar 4) := by
  induction x, hx using odd_induction with
  | ι v => rw [ι_mul_euclideanPseudoscalar_of_even (by decide) v, neg_neg]
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_mul, neg_add]
  | ι_mul_ι_mul a b x _ hx =>
    have hab : Commute (euclideanPseudoscalar 4) (ι₄ a * ι₄ b) :=
      commute_euclideanPseudoscalar_of_mem_even (by
        rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule, SetLike.mem_coe]
        exact ι_mul_ι_mem_evenOdd_zero _ _ _)
    rw [← mul_assoc, hab.eq, mul_assoc, hx, mul_neg, ← mul_assoc]

theorem spinFourBlock_neg (y : EuclideanCliffordAlgebra 4) : spinFourBlock (-y) = -spinFourBlock y := by
  simp [spinFourBlock]

/-- **The odd part goes to the anti-diagonal.** -/
theorem spinFourBlock_diag_of_odd {x : EuclideanCliffordAlgebra 4}
    (hx : x ∈ evenOdd (euclideanQuadraticForm 4) 1) :
    spinFourBlock x 0 0 = 0 ∧ spinFourBlock x 1 1 = 0 := by
  have hb := congrArg spinFourBlock (euclideanPseudoscalar_mul_of_odd hx)
  rw [spinFourBlock_neg, spinFourBlock_mul, spinFourBlock_mul,
    spinFourBlock_euclideanPseudoscalar] at hb
  have h00 := congrFun (congrFun hb 0) 0
  have h11 := congrFun (congrFun hb 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  constructor
  · have : (2 : ℝ) • spinFourBlock x 0 0 = 0 := by rw [two_smul]; nth_rewrite 1 [← neg_neg (spinFourBlock x 0 0)]; rw [h00]; abel
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  · have : (2 : ℝ) • spinFourBlock x 1 1 = 0 := by rw [two_smul]; nth_rewrite 1 [h11]; abel
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-- The inverse of `x ↦ P Φ(x) P / 2`. -/
def spinFourBlockInv (M : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) : EuclideanCliffordAlgebra 4 :=
  cliffordQuaternionMatrixEquiv.symm ((2⁻¹ : ℝ) • (blockP * M * blockP))

theorem spinFourBlock_spinFourBlockInv (M : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) :
    spinFourBlock (spinFourBlockInv M) = M := by
  rw [spinFourBlock, spinFourBlockInv, show ∀ y, cliffordQuaternionMatrixHom y =
    cliffordQuaternionMatrixEquiv y from fun _ => rfl, AlgEquiv.apply_symm_apply, mul_smul_comm,
    smul_mul_assoc, smul_smul]
  calc ((2⁻¹ : ℝ) * 2⁻¹) • (blockP * (blockP * M * blockP) * blockP)
      = ((2⁻¹ : ℝ) * 2⁻¹) • ((blockP * blockP) * M * (blockP * blockP)) := by noncomm_ring
    _ = M := by
      rw [blockP_mul_self, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, smul_smul]
      norm_num

theorem spinFourBlock_injective : Function.Injective spinFourBlock := fun x y h => by
  have hx : spinFourBlockInv (spinFourBlock x) = x := by
    rw [spinFourBlockInv, spinFourBlock, mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [show blockP * (blockP * cliffordQuaternionMatrixHom x * blockP) * blockP =
      (blockP * blockP) * cliffordQuaternionMatrixHom x * (blockP * blockP) by noncomm_ring,
      blockP_mul_self, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, smul_smul,
      show (2⁻¹ : ℝ) * 2⁻¹ * 2 * 2 = 1 by norm_num, one_smul]
    exact cliffordQuaternionMatrixEquiv.symm_apply_apply x
  have hy : spinFourBlockInv (spinFourBlock y) = y := by
    rw [spinFourBlockInv, spinFourBlock, mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [show blockP * (blockP * cliffordQuaternionMatrixHom y * blockP) * blockP =
      (blockP * blockP) * cliffordQuaternionMatrixHom y * (blockP * blockP) by noncomm_ring,
      blockP_mul_self, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, smul_smul,
      show (2⁻¹ : ℝ) * 2⁻¹ * 2 * 2 = 1 by norm_num, one_smul]
    exact cliffordQuaternionMatrixEquiv.symm_apply_apply y
  rw [← hx, ← hy, h]

/-- **`x` is even exactly when `P Φ(x) P / 2` is diagonal.** -/
theorem mem_evenOdd_zero_iff_spinFourBlock (x : EuclideanCliffordAlgebra 4) :
    x ∈ evenOdd (euclideanQuadraticForm 4) 0 ↔ spinFourBlock x 0 1 = 0 ∧ spinFourBlock x 1 0 = 0 := by
  refine ⟨spinFourBlock_offDiag_of_even, fun ⟨h01, h10⟩ => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    ((evenOdd_isCompl (euclideanQuadraticForm 4)).codisjoint.eq_top ▸ Submodule.mem_top (x := x))
  have hab : spinFourBlock (a + b) = spinFourBlock a + spinFourBlock b := by
    simp [spinFourBlock, mul_add, add_mul, smul_add]
  obtain ⟨ha01, ha10⟩ := spinFourBlock_offDiag_of_even ha
  obtain ⟨hb00, hb11⟩ := spinFourBlock_diag_of_odd hb
  rw [hab] at h01 h10
  simp only [Matrix.add_apply, ha01, ha10, zero_add] at h01 h10
  have hb0 : spinFourBlock b = spinFourBlock 0 := by
    rw [show spinFourBlock 0 = 0 by simp [spinFourBlock]]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [hb00, hb11, h01, h10]
  rw [spinFourBlock_injective hb0, add_zero]
  exact ha

theorem spinFourBlock_mem_even (s : spinGroup (euclideanQuadraticForm 4)) :
    (s : EuclideanCliffordAlgebra 4) ∈ evenOdd (euclideanQuadraticForm 4) 0 :=
  ((mem_spinGroup_four_iff s).mp s.2).1

/-- A diagonal unit `diag(a, b)`, `M* M = 1`, has unit entries. -/
theorem unitary_of_diag {M : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)} (h01 : M 0 1 = 0)
    (h10 : M 1 0 = 0) (h1 : star M * M = 1) (h2 : M * star M = 1) :
    M 0 0 ∈ unitary (Quaternion ℝ) ∧ M 1 1 ∈ unitary (Quaternion ℝ) := by
  have e1 := congrFun (congrFun h1 0) 0
  have e2 := congrFun (congrFun h1 1) 1
  have e3 := congrFun (congrFun h2 0) 0
  have e4 := congrFun (congrFun h2 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h01, h10] at e1 e2 e3 e4
  exact ⟨Unitary.mem_iff.mpr ⟨e1, e3⟩, Unitary.mem_iff.mpr ⟨e2, e4⟩⟩

/-- The homomorphism `Spin(4) → Sp(1) × Sp(1)`, `s ↦` the diagonal of `P Φ(s) P / 2`. -/
def spinFourHom : spinGroup (euclideanQuadraticForm 4) →* unitary (Quaternion ℝ) × unitary (Quaternion ℝ) where
  toFun s :=
    have hd := spinFourBlock_offDiag_of_even (spinFourBlock_mem_even s)
    have hu := unitary_of_diag hd.1 hd.2
      (by rw [← spinFourBlock_star, ← spinFourBlock_mul, spinGroup.coe_star_mul_self, spinFourBlock_one])
      (by rw [← spinFourBlock_star, ← spinFourBlock_mul, spinGroup.mul_star_self_of_mem s.2,
        spinFourBlock_one])
    (⟨_, hu.1⟩, ⟨_, hu.2⟩)
  map_one' := by
    ext <;> simp [spinFourBlock_one]
  map_mul' s t := by
    have hs := spinFourBlock_offDiag_of_even (spinFourBlock_mem_even s)
    have ht := spinFourBlock_offDiag_of_even (spinFourBlock_mem_even t)
    ext <;> simp [spinFourBlock_mul, Matrix.mul_apply, Fin.sum_univ_two, hs.1, hs.2, ht.1, ht.2]

theorem spinFourHom_bijective : Function.Bijective spinFourHom := by
  refine ⟨fun s t h => ?_, fun ⟨a, b⟩ => ?_⟩
  · have h1 := congrArg (fun p => (p.1 : Quaternion ℝ)) h
    have h2 := congrArg (fun p => (p.2 : Quaternion ℝ)) h
    simp only [spinFourHom, MonoidHom.coe_mk, OneHom.coe_mk] at h1 h2
    have hs := spinFourBlock_offDiag_of_even (spinFourBlock_mem_even s)
    have ht := spinFourBlock_offDiag_of_even (spinFourBlock_mem_even t)
    refine Subtype.ext (spinFourBlock_injective (Matrix.ext fun i j => ?_))
    fin_cases i <;> fin_cases j <;> simp [h1, h2, hs.1, hs.2, ht.1, ht.2]
  · set M : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) := !![(a : Quaternion ℝ), 0; 0, (b : Quaternion ℝ)]
      with hM
    set x := spinFourBlockInv M with hx
    have hxM : spinFourBlock x = M := spinFourBlock_spinFourBlockInv M
    have heven : x ∈ evenOdd (euclideanQuadraticForm 4) 0 := by
      rw [mem_evenOdd_zero_iff_spinFourBlock, hxM]
      simp [hM]
    have hunit : star x * x = 1 := by
      refine spinFourBlock_injective ?_
      rw [spinFourBlock_mul, spinFourBlock_star, hxM, spinFourBlock_one]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [hM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Unitary.star_mul_self_of_mem a.2,
          Unitary.star_mul_self_of_mem b.2]
    refine ⟨⟨x, (mem_spinGroup_four_iff x).mpr ⟨heven, hunit⟩⟩, ?_⟩
    ext <;> simp [spinFourHom, hxM, hM]

/-- **`Spin(4) ≅ Sp(1) × Sp(1)`** [DSS92, 0.5.3, p. 41]: under `Cl_{0,4} ≅ ℍ(2)`, conjugated by
`[[1, 1], [1, −1]]`, the even part is the diagonal `ℍ × ℍ`, the conjugation is componentwise, and
`Spin(4)`, the unit sphere of `Cl⁺_{0,4}`, goes onto the pairs of unit quaternions. -/
def spinFourEquiv :
    spinGroup (euclideanQuadraticForm 4) ≃* unitary (Quaternion ℝ) × unitary (Quaternion ℝ) :=
  MulEquiv.ofBijective spinFourHom spinFourHom_bijective

/-- **`Spin(4) ≅ Spin(3) × Spin(3)`** [DSS92, 0.5.3, p. 41], with `Spin(3) ≅ Sp(1)`
(`spinThreeEquiv`). -/
def spinFourEquivSpinThreeProd :
    spinGroup (euclideanQuadraticForm 4) ≃*
      spinGroup (euclideanQuadraticForm 3) × spinGroup (euclideanQuadraticForm 3) :=
  spinFourEquiv.trans (MulEquiv.prodCongr spinThreeEquiv.symm spinThreeEquiv.symm)

end CliffordAnalysis
