/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Almansi

/-!
# The polymonogenic Fischer decomposition

For `0 < n` and `0 < l`, the degree-`d` homogeneous Clifford polynomials split as

`P_d = ⨁_{0 ≤ j ≤ d / l} x^{l j} · (ker Dˡ ∩ P_{d - l j})`

(`polymonogenicFischer_isInternal`).  This is [BCRS89, §3, eq. (4), p. 300]: grouping the terms
of the Fischer decomposition `P_d = ⨁_{s ≤ d} x^s M_{d-s}` "`l` by `l`" gives a unique
decomposition `f = v_d + x^l v_{d-l} + x^{2l} v_{d-2l} + ⋯` with `Dˡ v = 0`.  The case `l = 1` is
the Fischer decomposition itself.

## The argument

The block `j` collects the Fischer exponents `s` with `⌊s / l⌋ = j`, i.e. `l j ≤ s < l j + l`
(`fischerBlock`).  By homogeneous Almansi (`ker_polynomialDiracLinearMap_pow_inf_homogeneous`),
`ker Dˡ ∩ P_{d - l j} = ⨆_{t < l} x^t M_{d - l j - t}`, and multiplying by `x^{l j}` turns the
piece `x^t M_{d-lj-t}` into the Fischer piece `x^{lj+t} M_{d-lj-t}`
(`map_positionMonogenicPiece`).  So each polymonogenic piece is the supremum of the Fischer pieces
of its block (`polymonogenicPiece_eq_iSup`).  Independence of the blocks follows from independence
of the Fischer pieces in the modular lattice of submodules (`iSupIndep.iSup_fiber`, in
`ClassicalAnalysis/Algebra/InternalDirectSum.lean`), and the blocks
together exhaust the Fischer pieces.

## The polyharmonic case

The source notes that `2m`-monogenicity is `m`-harmonicity: `D^{2m} = (−1)^m Δ^m`
(`polynomialDiracIterate_two_mul`, `polynomialDiracIterate_two_mul_eq_zero_iff`).  For even `l`
its REDUCE procedure regroups the harmonic decomposition (1) instead; that regrouping is proved
here for real polynomials, `P_d = ⨁_{i ≤ d / 2m} |x|^{2 m i} (ker Δᵐ ∩ P_{d - 2 m i})`
(`polyharmonicFischer_isInternal`), by the same argument from the scalar Fischer pieces
`|x|^{2j} H_{d-2j}` and scalar Almansi (`ker_scalarLaplacian_pow_inf_homogeneous`).  For `m = 2`
it is the biharmonic decomposition.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

/-- `x^{a+b}` is `x^a ∘ x^b`, as real-linear maps (`polynomialPositionPower_add`). -/
theorem polynomialPositionPowerLinearMap_add {n : ℕ} (a b : ℕ) :
    (polynomialPositionPowerLinearMap (a + b) : CliffordPolynomial n →ₗ[ℝ] _) =
      (polynomialPositionPowerLinearMap a).comp (polynomialPositionPowerLinearMap b) :=
  LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, polynomialPositionPowerLinearMap_apply,
      polynomialPositionPower_add]

/-- Multiplying a Fischer piece by `x^a` gives the Fischer piece `a` steps further, in degree
raised by `a`. -/
theorem map_positionMonogenicPiece {n d d' a : ℕ} (t : Fin (d' + 1)) (s : Fin (d + 1))
    (hs : (s : ℕ) = a + t) (hd : d' - t = d - s) :
    (positionMonogenicPiece n d' t).map (polynomialPositionPowerLinearMap a) =
      positionMonogenicPiece n d s := by
  rw [positionMonogenicPiece, positionMonogenicPiece, ← Submodule.map_comp,
    ← polynomialPositionPowerLinearMap_add, hd, hs]

/-- `⌊s / l⌋ = j` exactly when `s` lies in the block `[l j, l j + l)`. -/
theorem div_eq_iff_mul_le_and_lt {l s j : ℕ} (hl : 0 < l) :
    s / l = j ↔ l * j ≤ s ∧ s < l * j + l := by
  constructor
  · rintro rfl
    exact ⟨Nat.mul_div_le s l, by simpa [Nat.mul_succ] using Nat.lt_mul_div_succ s hl⟩
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le (by rwa [Nat.mul_comm]) (by rw [Nat.succ_mul, Nat.mul_comm]; omega)

/-- The block `⌊s / l⌋` of a Fischer exponent `s ≤ d`. -/
def fischerBlock (l d : ℕ) (s : Fin (d + 1)) : Fin (d / l + 1) :=
  ⟨s / l, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp s.2))⟩

/-- The `j`-th polymonogenic Fischer piece `x^{l j} · (ker Dˡ ∩ P_{d - l j})`. -/
def polymonogenicPiece (n l d : ℕ) (j : Fin (d / l + 1)) : Submodule ℝ (CliffordPolynomial n) :=
  (LinearMap.ker (polynomialDiracLinearMap ^ l) ⊓
      (homogeneousCliffordSubmodule n (d - l * j)).restrictScalars ℝ).map
    (polynomialPositionPowerLinearMap (l * j))

/-- Each polymonogenic piece is the supremum of the Fischer pieces `x^s M_{d-s}` of its block
`l j ≤ s < l j + l`. -/
theorem polymonogenicPiece_eq_iSup {n l : ℕ} (hn : 0 < n) (hl : 0 < l) (d : ℕ)
    (j : Fin (d / l + 1)) :
    polymonogenicPiece n l d j =
      ⨆ (s : Fin (d + 1)) (_ : fischerBlock l d s = j), positionMonogenicPiece n d s := by
  have hj : l * (j : ℕ) ≤ d := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hl).mp (Nat.lt_succ_iff.mp j.2)
  rw [polymonogenicPiece, ker_polynomialDiracLinearMap_pow_inf_homogeneous hn]
  simp only [Submodule.map_iSup]
  apply le_antisymm
  · refine iSup₂_le fun t ht => ?_
    have hs : l * (j : ℕ) + t < d + 1 := by omega
    rw [map_positionMonogenicPiece t ⟨l * j + t, hs⟩ rfl (by simp only; omega)]
    refine le_iSup₂_of_le (f := fun (s : Fin (d + 1)) (_ : fischerBlock l d s = j) =>
      positionMonogenicPiece n d s) ⟨l * j + t, hs⟩ ?_ le_rfl
    rw [Fin.ext_iff]
    change (l * (j : ℕ) + t) / l = j
    exact (div_eq_iff_mul_le_and_lt hl).mpr ⟨by omega, by omega⟩
  · refine iSup₂_le fun s hs => ?_
    have hs' := (div_eq_iff_mul_le_and_lt hl).mp (congrArg Fin.val hs)
    have ht : (s : ℕ) - l * j < d - l * j + 1 := by omega
    refine le_iSup₂_of_le (f := fun (t : Fin (d - l * j + 1)) (_ : (t : ℕ) < l) =>
      (positionMonogenicPiece n (d - l * j) t).map (polynomialPositionPowerLinearMap (l * j)))
      ⟨(s : ℕ) - l * j, ht⟩ (by simp only; omega) ?_
    rw [map_positionMonogenicPiece _ s (by simp only; omega) (by simp only; omega)]

/-- The polymonogenic Fischer pieces are independent. -/
theorem polymonogenicPiece_iSupIndep {n l : ℕ} (hn : 0 < n) (hl : 0 < l) (d : ℕ) :
    iSupIndep (polymonogenicPiece n l d) := by
  rw [show polymonogenicPiece n l d = fun j =>
      ⨆ (s : Fin (d + 1)) (_ : fischerBlock l d s = j), positionMonogenicPiece n d s from
    funext (polymonogenicPiece_eq_iSup hn hl d)]
  exact iSupIndep.iSup_fiber (positionMonogenicPiece_iSupIndep hn d) _

/-- The polymonogenic Fischer pieces span the degree-`d` homogeneous polynomials. -/
theorem iSup_polymonogenicPiece {n l : ℕ} (hn : 0 < n) (hl : 0 < l) (d : ℕ) :
    ⨆ j, polymonogenicPiece n l d j = (homogeneousCliffordSubmodule n d).restrictScalars ℝ := by
  rw [← iSup_positionMonogenicPiece hn d]
  simp_rw [polymonogenicPiece_eq_iSup hn hl d]
  apply le_antisymm
  · exact iSup_le fun _ => iSup₂_le fun s _ => le_iSup (positionMonogenicPiece n d) s
  · exact iSup_le fun s => le_iSup_of_le (fischerBlock l d s)
      (le_iSup₂_of_le (f := fun (s' : Fin (d + 1)) (_ : fischerBlock l d s' = fischerBlock l d s) =>
        positionMonogenicPiece n d s') s rfl le_rfl)

/-- **The polymonogenic Fischer decomposition** [BCRS89, §3, eq. (4), p. 300]: for `0 < n` and
`0 < l`, `P_d = ⨁_{j ≤ d / l} x^{l j} (ker Dˡ ∩ P_{d - l j})`, as an internal direct sum. -/
theorem polymonogenicFischer_isInternal {n l : ℕ} (hn : 0 < n) (hl : 0 < l) (d : ℕ) :
    DirectSum.IsInternal fun j : Fin (d / l + 1) =>
      (polymonogenicPiece n l d j).comap
        ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).subtype :=
  directSum_isInternal_comap_subtype
    (polymonogenicPiece_iSupIndep hn hl d) (iSup_polymonogenicPiece hn hl d)

/-! ### The polyharmonic case -/

/-- `D^{2m} = (−1)^m Δ^m` on Clifford polynomials. -/
theorem polynomialDiracIterate_two_mul {n : ℕ} (m : ℕ) (f : CliffordPolynomial n) :
    polynomialDiracIterate (2 * m) f = ((-1 : ℝ) ^ m) • polynomialLaplacian^[m] f := by
  induction m with
  | zero => simp [polynomialDiracIterate]
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, polynomialDiracIterate,
        polynomialDiracIterate, polynomialDirac_sq, ih, polynomialLaplacian_real_smul,
        Function.iterate_succ_apply', pow_succ, mul_neg_one]
      exact (neg_smul _ _).symm

/-- **`2m`-monogenic is `m`-harmonic** [BCRS89, §3, p. 300]: `D^{2m} f = 0 ↔ Δ^m f = 0`. -/
theorem polynomialDiracIterate_two_mul_eq_zero_iff {n : ℕ} (m : ℕ) (f : CliffordPolynomial n) :
    polynomialDiracIterate (2 * m) f = 0 ↔ polynomialLaplacian^[m] f = 0 := by
  rw [polynomialDiracIterate_two_mul, smul_eq_zero]
  exact or_iff_right (pow_ne_zero m (by norm_num))

open MvPolynomial

/-- Multiplying a scalar Fischer piece by `|x|^{2a}` gives the piece `a` steps further, in degree
raised by `2a`. -/
theorem map_radialHarmonicPiece {n d d' a : ℕ} (t : Fin (d' / 2 + 1)) (s : Fin (d / 2 + 1))
    (hs : (s : ℕ) = a + t) (hd : d' - 2 * (t : ℕ) = d - 2 * (s : ℕ)) :
    (radialHarmonicPiece n d' t).map (LinearMap.mulLeft ℝ (scalarRadiusSq n ^ a)) =
      radialHarmonicPiece n d s := by
  rw [radialHarmonicPiece, radialHarmonicPiece, ← Submodule.map_comp, hd]
  refine congrArg (fun g => Submodule.map g _) (LinearMap.ext fun p => ?_)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hs, pow_add, mul_assoc]

/-- The block `⌊j / m⌋` of a scalar Fischer index `j ≤ d / 2`. -/
def harmonicFischerBlock (m d : ℕ) (j : Fin (d / 2 + 1)) : Fin (d / 2 / m + 1) :=
  ⟨j / m, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp j.2))⟩

/-- The `i`-th polyharmonic Fischer piece `|x|^{2 m i} · (ker Δᵐ ∩ P_{d - 2 m i})`. -/
def polyharmonicPiece (n m d : ℕ) (i : Fin (d / 2 / m + 1)) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  (LinearMap.ker (scalarLaplacian ^ m) ⊓ homogeneousSubmodule (Fin n) ℝ (d - 2 * (m * i))).map
    (LinearMap.mulLeft ℝ (scalarRadiusSq n ^ (m * (i : ℕ))))

/-- Each polyharmonic piece is the supremum of the scalar Fischer pieces `|x|^{2j} H_{d-2j}` of
its block `m i ≤ j < m i + m`. -/
theorem polyharmonicPiece_eq_iSup {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (d : ℕ)
    (i : Fin (d / 2 / m + 1)) :
    polyharmonicPiece n m d i =
      ⨆ (j : Fin (d / 2 + 1)) (_ : harmonicFischerBlock m d j = i), radialHarmonicPiece n d j := by
  have hi : m * (i : ℕ) ≤ d / 2 := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hm).mp (Nat.lt_succ_iff.mp i.2)
  rw [polyharmonicPiece, ker_scalarLaplacian_pow_inf_homogeneous hn]
  simp only [Submodule.map_iSup]
  apply le_antisymm
  · refine iSup₂_le fun t ht => ?_
    have ht' := t.2
    have hs : m * (i : ℕ) + t < d / 2 + 1 := by omega
    rw [map_radialHarmonicPiece t ⟨m * i + t, hs⟩ rfl (by simp only; omega)]
    refine le_iSup₂_of_le (f := fun (j : Fin (d / 2 + 1)) (_ : harmonicFischerBlock m d j = i) =>
      radialHarmonicPiece n d j) ⟨m * i + t, hs⟩ ?_ le_rfl
    rw [Fin.ext_iff]
    change (m * (i : ℕ) + t) / m = i
    exact (div_eq_iff_mul_le_and_lt hm).mpr ⟨by omega, by omega⟩
  · refine iSup₂_le fun j hj => ?_
    have hj' := (div_eq_iff_mul_le_and_lt hm).mp (congrArg Fin.val hj)
    have hj2 := j.2
    have ht : (j : ℕ) - m * i < (d - 2 * (m * i)) / 2 + 1 := by omega
    refine le_iSup₂_of_le (f := fun (t : Fin ((d - 2 * (m * i)) / 2 + 1)) (_ : (t : ℕ) < m) =>
      (radialHarmonicPiece n (d - 2 * (m * i)) t).map
        (LinearMap.mulLeft ℝ (scalarRadiusSq n ^ (m * (i : ℕ)))))
      ⟨(j : ℕ) - m * i, ht⟩ (by simp only; omega) ?_
    rw [map_radialHarmonicPiece _ j (by simp only; omega) (by simp only; omega)]

/-- The polyharmonic Fischer pieces are independent. -/
theorem polyharmonicPiece_iSupIndep {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (d : ℕ) :
    iSupIndep (polyharmonicPiece n m d) := by
  rw [show polyharmonicPiece n m d = fun i =>
      ⨆ (j : Fin (d / 2 + 1)) (_ : harmonicFischerBlock m d j = i), radialHarmonicPiece n d j from
    funext (polyharmonicPiece_eq_iSup hn hm d)]
  exact iSupIndep.iSup_fiber (radialHarmonicPiece_iSupIndep hn d) _

/-- The polyharmonic Fischer pieces span the degree-`d` homogeneous polynomials. -/
theorem iSup_polyharmonicPiece {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (d : ℕ) :
    ⨆ i, polyharmonicPiece n m d i = homogeneousSubmodule (Fin n) ℝ d := by
  rw [← iSup_radialHarmonicPiece hn d]
  simp_rw [polyharmonicPiece_eq_iSup hn hm d]
  apply le_antisymm
  · exact iSup_le fun _ => iSup₂_le fun j _ => le_iSup (radialHarmonicPiece n d) j
  · exact iSup_le fun j => le_iSup_of_le (harmonicFischerBlock m d j)
      (le_iSup₂_of_le (f := fun (j' : Fin (d / 2 + 1))
        (_ : harmonicFischerBlock m d j' = harmonicFischerBlock m d j) =>
          radialHarmonicPiece n d j') j rfl le_rfl)

/-- **The polyharmonic Fischer decomposition** [BCRS89, §3, p. 300], the even case `l = 2m` of
eq. (4) read for real polynomials: for `0 < n` and `0 < m`,
`P_d = ⨁_{i ≤ d / 2m} |x|^{2 m i} (ker Δᵐ ∩ P_{d - 2 m i})`.  For `m = 2` it is the biharmonic
decomposition. -/
theorem polyharmonicFischer_isInternal {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (d : ℕ) :
    DirectSum.IsInternal fun i : Fin (d / 2 / m + 1) =>
      (polyharmonicPiece n m d i).comap (homogeneousSubmodule (Fin n) ℝ d).subtype :=
  directSum_isInternal_comap_subtype
    (polyharmonicPiece_iSupIndep hn hm d) (iSup_polyharmonicPiece hn hm d)

/-! ### The printed indices -/

/-- **[BCRS89, §3, (4), p. 300], as printed, fails**: the decomposition
`f_k = v_k + x^l v_{k−1} + ⋯`, the coefficient of `x^{lj}` homogeneous of degree `k − j` with
`Dˡ v = 0`, does not exist for `l = 2`, `k = 2`, `f = x²`, `n ≥ 1`: the degree-`2` part of the sum
is `v_2`, so `x² = v_2`, while `D² x² = 2n ≠ 0`.  The degrees force `v_{k−lj}`
(`polymonogenicFischer_isInternal`). -/
theorem not_forall_polymonogenic_decomposition_printed {n : ℕ} (hn : 0 < n) :
    ¬ ∀ (l k : ℕ) (f : CliffordPolynomial n), 0 < l → f ∈ homogeneousCliffordSubmodule n k →
      ∃ v : ℕ → CliffordPolynomial n,
        (∀ j, v j ∈ homogeneousCliffordSubmodule n j ∧ polynomialDiracIterate l (v j) = 0) ∧
          f = ∑ j ∈ Finset.range (k + 1), polynomialPositionPower (l * j) (v (k - j)) := by
  intro H
  set one := CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n)
  have h1 : one ∈ homogeneousCliffordSubmodule n 0 :=
    CliffordPolynomial.ofClifford_mem_degree_zero 1
  have hx2 : polynomialPositionPower 2 one ∈ homogeneousCliffordSubmodule n 2 := by
    simpa using polynomialPositionPower_mem_homogeneous 2 h1
  obtain ⟨v, hv, heq⟩ := H 2 2 _ two_pos hx2
  have hc := congrArg (cliffordHomogeneousComponent 2) heq
  simp only [cliffordHomogeneousComponent_of_mem hx2, ↓reduceIte, map_sum] at hc
  have h0 : ∀ j ∈ Finset.range (2 + 1), cliffordHomogeneousComponent 2
      (polynomialPositionPower (2 * j) (v (2 - j))) = if j = 0 then v 2 else 0 := by
    intro j hj
    rw [cliffordHomogeneousComponent_polynomialPositionPower]
    rcases j with _ | _ | _ | j
    · simp [cliffordHomogeneousComponent_of_mem (hv 2).1, polynomialPositionPower_zero]
    · simp [cliffordHomogeneousComponent_of_mem (hv 1).1]
      show polynomialPositionLinearMap (polynomialPositionLinearMap 0) = 0
      simp
    · simp
    · simp at hj; omega
  rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq'] at hc
  simp only [Finset.mem_range, show 0 < 2 + 1 by omega, ↓reduceIte] at hc
  have hm : PolynomialMonogenic one := polynomialDirac_ofClifford 1
  have hD1 := polynomialDirac_polynomialPositionPower_odd h1 hm 0
  have hD2 := polynomialDirac_polynomialPositionPower_even h1 hm 0
  simp only [mul_zero, zero_add, add_zero] at hD1 hD2
  have hD := (hv 2).2
  rw [← hc, show polynomialDiracIterate 2 (polynomialPositionPower 2 one) =
    polynomialDirac (polynomialDirac (polynomialPositionPower 2 one)) from rfl, hD2,
    ← polynomialDiracLinearMap_apply, map_neg, map_smul, polynomialDiracLinearMap_apply, hD1,
    polynomialPositionPower_zero] at hD
  have h2 : ((2 : ℝ) * n) • one = 0 := by
    rw [← hD]; push_cast; module
  rcases smul_eq_zero.1 h2 with h | h
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  · have h3 := congrArg (fun P => TensorProduct.rid ℝ (EuclideanCliffordAlgebra n)
      (LinearMap.lTensor (EuclideanCliffordAlgebra n)
        (MvPolynomial.aeval (fun _ : Fin n => (0 : ℝ))).toLinearMap P)) h
    simp [one, CliffordPolynomial.ofClifford] at h3

end CliffordAnalysis
