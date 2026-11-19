/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Scalar.FischerOrthogonal

/-!
# The Almansi decomposition of `ker Δᵐ`

Almansi's theorem for the Laplacian: for `0 < n`, a real polynomial `p` is polyharmonic of
order `m`, `Δᵐ p = 0`, exactly when

`p = h₀ + |x|² h₁ + ⋯ + |x|^{2(m-1)} h_{m-1}`,   every `hⱼ` harmonic,

and the `hⱼ` are unique (`scalarLaplacian_iterate_eq_zero_iff_exists_almansi`,
`scalarAlmansi_unique`).  This is Almansi's classical decomposition of polyharmonic
functions, as [MR02, p. 1542] states it and eq. (7), p. 1545, derives it from the Clifford
form (it prints the exponent `|x|^{2(k−1)}` for `|x|^{2(m−1)}`), here on polynomials; the
Clifford counterpart for `Dᵐ` is
`CliffordAnalysis.Polynomial.Almansi`.

## The argument

The same as for `Dᵐ`, with the scalar Fischer decomposition `P_d = ⨁_{2j ≤ d} |x|^{2j} H_{d-2j}`
(`scalarFischer_isInternal`) and the radial identity
`Δ(|x|^{2(t+1)} H) = 2(t+1)(2k+n+2t) · |x|^{2t} H` (`scalarLaplacian_scalarRadiusSq_pow_succ_mul`).
Iterated, it gives `Δᵐ(|x|^{2(t+m)} H) = C · |x|^{2t} H` with the explicit constant
`radialLaplacianIterateConstant`, nonzero for `0 < n`
(`scalarLaplacian_iterate_scalarRadiusSq_pow_add_mul`), while `Δᵐ` kills `|x|^{2j} H` for
`j < m`.  Fischer uniqueness in degree `d − 2m` then gives the homogeneous statement
`ker Δᵐ ∩ P_d = ⨆_{j<m} |x|^{2j} H_{d-2j}` (`ker_scalarLaplacian_pow_inf_homogeneous`), and
mathlib's `MvPolynomial.homogeneousComponent`, which commutes with `Δ` up to the shift by two
(`homogeneousComponent_scalarLaplacian`), carries it to arbitrary polynomials.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

open MvPolynomial

/-! ### The iterated radial constants -/

/-- The constant of `Δᵐ(|x|^{2(t+m)} H) = C · |x|^{2t} H` for `H` harmonic of degree `k`: the
product of the one-step constants `2(t+i+1)(2k+n+2(t+i))`, `i < m`. -/
def radialLaplacianIterateConstant (n k t m : ℕ) : ℕ :=
  ∏ i ∈ Finset.range m, 2 * (t + i + 1) * (2 * k + n + 2 * (t + i))

/-- The iterated radial constant is nonzero. -/
theorem radialLaplacianIterateConstant_ne_zero {n : ℕ} (hn : 0 < n) (k t m : ℕ) :
    radialLaplacianIterateConstant n k t m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => by positivity

/-- `Δᵐ(|x|^{2(t+m)} H) = C · |x|^{2t} H` for `H` harmonic of degree `k`, with the explicit
constant `radialLaplacianIterateConstant`. -/
theorem scalarLaplacian_iterate_scalarRadiusSq_pow_add_mul
    {n k : ℕ} {H : MvPolynomial (Fin n) ℝ} (hH : H ∈ scalarHarmonicSubmodule n k) (t m : ℕ) :
    scalarLaplacian^[m] (scalarRadiusSq n ^ (t + m) * H) =
      radialLaplacianIterateConstant n k t m • (scalarRadiusSq n ^ t * H) := by
  induction m generalizing t with
  | zero => simp [radialLaplacianIterateConstant]
  | succ m ih =>
      rw [Function.iterate_succ_apply', show t + (m + 1) = (t + 1) + m by ring, ih (t + 1),
        map_nsmul, scalarLaplacian_scalarRadiusSq_pow_succ_mul t hH, smul_smul]
      congr 1
      rw [radialLaplacianIterateConstant, radialLaplacianIterateConstant,
        Finset.prod_range_succ']
      simp only [add_zero, show ∀ i, t + 1 + i = t + (i + 1) from fun i => by ring]

@[deprecated (since := "2026-11-18")]
alias scalarLaplacian_iterate_scalarRadiusSquared_pow_add_mul :=
  scalarLaplacian_iterate_scalarRadiusSq_pow_add_mul

/-- `Δᵐ` kills `|x|^{2j} H` for `j < m`, `H` harmonic. -/
theorem scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero
    {n k : ℕ} {H : MvPolynomial (Fin n) ℝ} (hH : H ∈ scalarHarmonicSubmodule n k)
    {j m : ℕ} (hjm : j < m) :
    scalarLaplacian^[m] (scalarRadiusSq n ^ j * H) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hjm
  have h := scalarLaplacian_iterate_scalarRadiusSq_pow_add_mul hH 0 j
  rw [zero_add, pow_zero, one_mul] at h
  rw [show j + r + 1 = r + (j + 1) by ring, Function.iterate_add_apply,
    Function.iterate_succ_apply', h, map_nsmul,
    show scalarLaplacian H = 0 from ((mem_scalarHarmonicSubmodule H).mp hH).2, smul_zero]
  exact iterate_map_zero scalarLaplacian r

@[deprecated (since := "2026-11-18")]
alias scalarLaplacian_iterate_scalarRadiusSquared_pow_mul_eq_zero :=
  scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero

/-- The `m`-th power of the Laplacian, as an endomorphism, is its `m`-th iterate. -/
theorem scalarLaplacian_pow_apply {n : ℕ} (m : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (scalarLaplacian ^ m) p = scalarLaplacian^[m] p :=
  pow_apply_eq_iterate _ m p

/-! ### The homogeneous Almansi decomposition -/

/-- **The radial-harmonic coefficients from `m` on vanish** for a degree-`d` polynomial killed
by `Δᵐ`. -/
theorem scalarHarmonicFischer_coeff_eq_zero_of_scalarLaplacian_iterate
    {n d m : ℕ} (hn : 0 < n) {H : ℕ → MvPolynomial (Fin n) ℝ}
    (hH : ∀ j ∈ Finset.range (d / 2 + 1),
      (H j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H j))
    (hD : scalarLaplacian^[m]
      (∑ j ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ j * H j) = 0)
    {j : ℕ} (hj : j ≤ d / 2) (hmj : m ≤ j) : H j = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmj
  set r := d / 2 - m with hr
  have hsplit : d / 2 + 1 = m + (r + 1) := by omega
  have hmem : ∀ u, u ≤ d / 2 → H u ∈ scalarHarmonicSubmodule n (d - 2 * u) := fun u hu =>
    (mem_scalarHarmonicSubmodule _).mpr (hH u (Finset.mem_range.mpr (by omega)))
  rw [← scalarLaplacian_pow_apply, map_sum, hsplit, Finset.sum_range_add, Finset.sum_eq_zero,
    zero_add] at hD
  swap
  · intro u hu
    rw [scalarLaplacian_pow_apply]
    exact scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero
      (hmem u (by have := Finset.mem_range.mp hu; omega)) (Finset.mem_range.mp hu)
  have hterm : ∀ u ∈ Finset.range (r + 1),
      (scalarLaplacian ^ m) (scalarRadiusSq n ^ (m + u) * H (m + u)) =
        scalarRadiusSq n ^ u *
          (radialLaplacianIterateConstant n (d - 2 * (m + u)) u m • H (m + u)) := by
    intro u hu
    have h := scalarLaplacian_iterate_scalarRadiusSq_pow_add_mul
      (hmem (m + u) (by have := Finset.mem_range.mp hu; omega)) u m
    rw [add_comm u m] at h
    rw [scalarLaplacian_pow_apply, h, mul_smul_comm]
  rw [Finset.sum_congr rfl hterm] at hD
  have huniq := scalarHarmonicFischer_expansion_unique (d := d - 2 * m) hn
    (H := fun u => radialLaplacianIterateConstant n (d - 2 * (m + u)) u m • H (m + u))
    (H' := fun _ => 0)
    (fun u hu => by
      have hu' := Finset.mem_range.mp hu
      obtain ⟨h1, h2⟩ := hH (m + u) (Finset.mem_range.mpr (by omega))
      refine ⟨?_, ?_⟩
      · rw [show d - 2 * m - 2 * u = d - 2 * (m + u) by omega]
        exact (mem_homogeneousSubmodule _ _).mp
          (nsmul_mem ((mem_homogeneousSubmodule _ _).mpr h1) _)
      · unfold ScalarHarmonic at h2 ⊢
        rw [map_nsmul, h2, smul_zero])
    (fun u _ => ⟨isHomogeneous_zero _ _ _, map_zero _⟩)
    (by rw [show (d - 2 * m) / 2 + 1 = r + 1 by omega, hD]; simp)
    t (Finset.mem_range.mpr (by omega))
  exact (smul_eq_zero.mp huniq).resolve_left (radialLaplacianIterateConstant_ne_zero hn _ _ _)

/-- **Homogeneous Almansi for the Laplacian, as membership.**  For `0 < n`, a degree-`d`
homogeneous polynomial is killed by `Δᵐ` exactly when it lies in the span of the radial-harmonic
pieces `|x|^{2j} H_{d-2j}` with `j < m`. -/
theorem scalarLaplacian_iterate_eq_zero_iff_mem_iSup_radialHarmonicPiece
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) (m : ℕ) :
    scalarLaplacian^[m] p = 0 ↔
      p ∈ ⨆ (j : Fin (d / 2 + 1)) (_ : (j : ℕ) < m), radialHarmonicPiece n d j := by
  constructor
  · intro hD
    obtain ⟨H, hH, hsum⟩ := exists_scalarHarmonicFischer_decomposition hn hp
    rw [hsum] at hD ⊢
    rw [← Fin.sum_univ_eq_sum_range (fun j => scalarRadiusSq n ^ j * H j) (d / 2 + 1)]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hjm : (j : ℕ) < m
    · exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjm
        (mem_radialHarmonicPiece.mpr
          ⟨H j, (mem_scalarHarmonicSubmodule _).mpr (hH j (Finset.mem_range.mpr j.2)), rfl⟩))
    · rw [scalarHarmonicFischer_coeff_eq_zero_of_scalarLaplacian_iterate hn hH hD
        (Nat.lt_succ_iff.mp j.2) (not_lt.mp hjm), mul_zero]
      exact Submodule.zero_mem _
  · intro hmem
    have hle : (⨆ (j : Fin (d / 2 + 1)) (_ : (j : ℕ) < m), radialHarmonicPiece n d j) ≤
        LinearMap.ker (scalarLaplacian ^ m) := by
      refine iSup₂_le fun j hj q hq => ?_
      obtain ⟨H, hH, rfl⟩ := mem_radialHarmonicPiece.mp hq
      rw [LinearMap.mem_ker, scalarLaplacian_pow_apply]
      exact scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero hH hj
    have := hle hmem
    rwa [LinearMap.mem_ker, scalarLaplacian_pow_apply] at this

/-- **Homogeneous Almansi for the Laplacian, as submodules**:
`ker Δᵐ ∩ P_d = ⨆_{j < m} |x|^{2j} H_{d-2j}`. -/
theorem ker_scalarLaplacian_pow_inf_homogeneous {n : ℕ} (hn : 0 < n) (d m : ℕ) :
    LinearMap.ker (scalarLaplacian ^ m) ⊓ homogeneousSubmodule (Fin n) ℝ d =
      ⨆ (j : Fin (d / 2 + 1)) (_ : (j : ℕ) < m), radialHarmonicPiece n d j := by
  apply le_antisymm
  · rintro p ⟨hker, hp⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, scalarLaplacian_pow_apply] at hker
    exact (scalarLaplacian_iterate_eq_zero_iff_mem_iSup_radialHarmonicPiece hn hp m).mp hker
  · refine iSup₂_le fun j hj p hp => Submodule.mem_inf.mpr ⟨?_, radialHarmonicPiece_le n d j hp⟩
    have hpd : p.IsHomogeneous d := radialHarmonicPiece_le n d j hp
    rw [LinearMap.mem_ker, scalarLaplacian_pow_apply]
    exact (scalarLaplacian_iterate_eq_zero_iff_mem_iSup_radialHarmonicPiece hn hpd m).mpr
      (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hp))

/-- The pieces `|x|^{2j} H_{d-2j}`, `j < m`, are independent: a subfamily of the Fischer
pieces. -/
theorem radialHarmonicPiece_lt_iSupIndep {n : ℕ} (hn : 0 < n) (d m : ℕ) :
    iSupIndep fun j : {j : Fin (d / 2 + 1) // (j : ℕ) < m} => radialHarmonicPiece n d j :=
  (radialHarmonicPiece_iSupIndep hn d).comp Subtype.val_injective

/-- **Homogeneous Almansi for the Laplacian, with coefficients.** -/
theorem exists_scalarAlmansi_of_isHomogeneous
    {n d m : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    (hD : scalarLaplacian^[m] p = 0) :
    ∃ H : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ j, H j ∈ scalarHarmonicSubmodule n (d - 2 * j)) ∧
        p = ∑ j ∈ Finset.range m, scalarRadiusSq n ^ j * H j := by
  classical
  obtain ⟨H, hH, hsum⟩ := exists_scalarHarmonicFischer_decomposition hn hp
  refine ⟨fun j => if j < d / 2 + 1 then H j else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact (mem_scalarHarmonicSubmodule _).mpr (hH j (Finset.mem_range.mpr h))
    · exact Submodule.zero_mem _
  have hzero : ∀ j, m ≤ j → j < d / 2 + 1 → H j = 0 := fun j hmj hjd =>
    scalarHarmonicFischer_coeff_eq_zero_of_scalarLaplacian_iterate hn hH
      (hsum ▸ hD) (Nat.lt_succ_iff.mp hjd) hmj
  have hL : ∑ j ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ j * H j =
      ∑ j ∈ Finset.range (d / 2 + 1 + m),
        scalarRadiusSq n ^ j * (if j < d / 2 + 1 then H j else 0) := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_right (d / 2 + 1) m))
      fun j _ hj => by rw [ite_eq_right (by simpa using hj), mul_zero]]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (Finset.mem_range.mp hj)]
  have hR : ∑ j ∈ Finset.range m,
        scalarRadiusSq n ^ j * (if j < d / 2 + 1 then H j else 0) =
      ∑ j ∈ Finset.range (d / 2 + 1 + m),
        scalarRadiusSq n ^ j * (if j < d / 2 + 1 then H j else 0) := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_left _ _)) ?_
    intro j _ hj
    have hmj : m ≤ j := by simpa using hj
    split_ifs with h
    · rw [hzero j hmj h, mul_zero]
    · exact mul_zero _
  rw [hR, ← hL, ← hsum]

/-! ### Homogeneous components against `Δ` and `|x|²` -/

/-- The Laplacian kills homogeneous polynomials of degree below two. -/
theorem scalarLaplacian_eq_zero_of_isHomogeneous_lt_two
    {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) (hd : d < 2) :
    scalarLaplacian p = 0 := by
  apply ofMvPolynomial_injective n
  rw [← polynomialLaplacian_ofMvPolynomial, CliffordPolynomial.ofMvPolynomial_zero]
  exact polynomialLaplacian_eq_zero_of_mem_degree_lt_two hd
    (CliffordPolynomial.ofMvPolynomial_mem_homogeneous hp)

/-- The Laplacian lowers homogeneous degree by two. -/
theorem _root_.MvPolynomial.IsHomogeneous.scalarLaplacian
    {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    (CliffordAnalysis.scalarLaplacian p).IsHomogeneous (d - 2) := by
  rw [scalarLaplacian_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ => by simpa [Nat.sub_sub] using hp.pderiv.pderiv

/-- `Δᵃ` lowers homogeneous degree by `2a`. -/
theorem _root_.MvPolynomial.IsHomogeneous.scalarLaplacian_iterate
    {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) (a : ℕ) :
    (CliffordAnalysis.scalarLaplacian^[a] p).IsHomogeneous (d - 2 * a) := by
  induction a with
  | zero => simpa using hp
  | succ a ih =>
      rw [Function.iterate_succ_apply']
      simpa [Nat.sub_sub, mul_add] using ih.scalarLaplacian

/-- **Components commute with `Δ`**: `(Δ p)_k = Δ(p_{k+2})`. -/
theorem homogeneousComponent_scalarLaplacian {n : ℕ} (k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    homogeneousComponent k (scalarLaplacian p) =
      scalarLaplacian (homogeneousComponent (k + 2) p) := by
  classical
  have hsum : ∀ D, p.totalDegree ≤ D →
      ∑ i ∈ Finset.range (D + 1), homogeneousComponent i p = p := fun D hD => by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hD), sum_homogeneousComponent,
      Finset.sum_eq_zero, add_zero]
    intro i hi
    exact homogeneousComponent_eq_zero i p (by simp at hi; omega)
  conv_lhs => rw [← hsum (p.totalDegree + k + 2) (by omega)]
  rw [map_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (p.totalDegree + k + 2 + 1),
      homogeneousComponent k (scalarLaplacian (homogeneousComponent i p)) =
        if k + 2 = i then scalarLaplacian (homogeneousComponent i p) else 0 := by
    intro i _
    have hi := homogeneousComponent_isHomogeneous i p
    rw [homogeneousComponent_of_mem (hi.scalarLaplacian : _ ∈ homogeneousSubmodule _ _ _)]
    by_cases h2 : i < 2
    · rw [scalarLaplacian_eq_zero_of_isHomogeneous_lt_two hi h2]
      simp
    · by_cases h : k + 2 = i
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]

/-- Every homogeneous component of a harmonic polynomial is harmonic. -/
theorem ScalarHarmonic.homogeneousComponent {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : ScalarHarmonic p) (k : ℕ) : ScalarHarmonic (homogeneousComponent k p) := by
  unfold ScalarHarmonic
  by_cases hk : k < 2
  · exact scalarLaplacian_eq_zero_of_isHomogeneous_lt_two
      (homogeneousComponent_isHomogeneous k p) hk
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [← homogeneousComponent_scalarLaplacian, show scalarLaplacian p = 0 from hp, map_zero]

/-- **Components against `|x|^{2j}`**: `(|x|^{2j} p)_k = |x|^{2j} p_{k-2j}` for `2j ≤ k`, and
`0` otherwise. -/
theorem homogeneousComponent_scalarRadiusSq_pow_mul {n : ℕ} (k j : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    homogeneousComponent k (scalarRadiusSq n ^ j * p) =
      if 2 * j ≤ k then scalarRadiusSq n ^ j * homogeneousComponent (k - 2 * j) p
      else 0 := by
  classical
  have hR : (scalarRadiusSq n ^ j).IsHomogeneous (2 * j) := by
    simpa [mul_comm] using (ClassicalAnalysis.isHomogeneous_polyRadiusSq (𝕜 := ℝ) (n := n)).pow j
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (p.totalDegree + 1),
      homogeneousComponent k (scalarRadiusSq n ^ j * homogeneousComponent i p) =
        if k - 2 * j = i ∧ 2 * j ≤ k then
          scalarRadiusSq n ^ j * homogeneousComponent i p else 0 := by
    intro i _
    have hprod := hR.mul (homogeneousComponent_isHomogeneous i p)
    rw [homogeneousComponent_of_mem (hprod : _ ∈ homogeneousSubmodule _ _ _)]
    by_cases h : k = 2 * j + i
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hjk
  · simp only [hjk, and_true]
    rw [Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · rw [homogeneousComponent_eq_zero _ p (by simp at hmem; omega), mul_zero]
  · simp [hjk]

@[deprecated (since := "2026-11-18")]
alias homogeneousComponent_scalarRadiusSquared_pow_mul :=
  homogeneousComponent_scalarRadiusSq_pow_mul

/-! ### The Almansi decomposition of `ker Δᵐ` -/

/-- `Δᵐ` kills `|x|^{2j} h` for `h` harmonic and `j < m`, homogeneous or not. -/
theorem scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero_of_harmonic
    {n : ℕ} {h : MvPolynomial (Fin n) ℝ} (hh : ScalarHarmonic h) {j m : ℕ} (hjm : j < m) :
    scalarLaplacian^[m] (scalarRadiusSq n ^ j * h) = 0 := by
  rw [← sum_homogeneousComponent h, Finset.mul_sum, ← scalarLaplacian_pow_apply, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [scalarLaplacian_pow_apply]
  exact scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero
    ((mem_scalarHarmonicSubmodule _).mpr
      ⟨homogeneousComponent_isHomogeneous d h, hh.homogeneousComponent d⟩) hjm

@[deprecated (since := "2026-11-18")]
alias scalarLaplacian_iterate_scalarRadiusSquared_pow_mul_eq_zero_of_harmonic :=
  scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero_of_harmonic

/-- **Almansi's theorem for the Laplacian** [MR02].  For `0 < n`, a real polynomial satisfies
`Δᵐ p = 0` exactly when `p = h₀ + |x|² h₁ + ⋯ + |x|^{2(m-1)} h_{m-1}` with every `hⱼ`
harmonic. -/
theorem scalarLaplacian_iterate_eq_zero_iff_exists_almansi
    {n : ℕ} (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) (m : ℕ) :
    scalarLaplacian^[m] p = 0 ↔
      ∃ h : ℕ → MvPolynomial (Fin n) ℝ, (∀ j, ScalarHarmonic (h j)) ∧
        p = ∑ j ∈ Finset.range m, scalarRadiusSq n ^ j * h j := by
  constructor
  · intro hD
    have hcomp : ∀ d, scalarLaplacian^[m] (homogeneousComponent d p) = 0 := by
      intro d
      have hc : ∀ k m, homogeneousComponent k (scalarLaplacian^[m] p) =
          scalarLaplacian^[m] (homogeneousComponent (k + 2 * m) p) := by
        intro k m
        induction m generalizing k with
        | zero => rfl
        | succ m ih =>
            rw [Function.iterate_succ_apply', homogeneousComponent_scalarLaplacian, ih,
              Function.iterate_succ_apply', show k + 2 + 2 * m = k + 2 * (m + 1) by ring]
      by_cases hdm : d < 2 * m
      · -- `Δᵐ` lowers the degree past zero: split off `Δ` at the step where the degree is `< 2`.
        obtain ⟨a, b, hab, hlt⟩ : ∃ a b, m = b + (a + 1) ∧ d - 2 * a < 2 :=
          ⟨d / 2, m - d / 2 - 1, by omega, by omega⟩
        rw [hab, Function.iterate_add_apply, Function.iterate_succ_apply',
          scalarLaplacian_eq_zero_of_isHomogeneous_lt_two
            ((homogeneousComponent_isHomogeneous d p).scalarLaplacian_iterate a) hlt]
        exact iterate_map_zero scalarLaplacian b
      · rw [show d = (d - 2 * m) + 2 * m by omega, ← hc, hD, map_zero]
    choose H hH hsum using fun d =>
      exists_scalarAlmansi_of_isHomogeneous hn (homogeneousComponent_isHomogeneous d p) (hcomp d)
    refine ⟨fun j => ∑ d ∈ Finset.range (p.totalDegree + 1), H d j, fun j => ?_, ?_⟩
    · have hmem : ∑ d ∈ Finset.range (p.totalDegree + 1), H d j ∈
          LinearMap.ker (scalarLaplacian (n := n)) :=
        Submodule.sum_mem _ fun d _ => LinearMap.mem_ker.mpr
          ((mem_scalarHarmonicSubmodule _).mp (hH d j)).2
      exact LinearMap.mem_ker.mp hmem
    · conv_lhs => rw [← sum_homogeneousComponent p]
      rw [Finset.sum_congr rfl fun d _ => hsum d, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  · rintro ⟨h, hh, rfl⟩
    rw [← scalarLaplacian_pow_apply, map_sum]
    exact Finset.sum_eq_zero fun j hj => by
      rw [scalarLaplacian_pow_apply]
      exact scalarLaplacian_iterate_scalarRadiusSq_pow_mul_eq_zero_of_harmonic (hh j)
        (Finset.mem_range.mp hj)

/-- **The printed (7) fails** [MR02, (7), p. 1545]: with `k = 2m`, as the line before it takes,
`G_m = G₁ ⊕ |x|² G₁ ⊕ ⋯ ⊕ |x|^{2(k−1)} G₁` would make every `∑_{j<2m} |x|^{2j} hⱼ`, `hⱼ` harmonic,
polyharmonic of degree `m`; at `m = 1` already on polynomials, `|x|²` is not harmonic,
`Δ|x|² = 2n ≠ 0`. -/
theorem not_forall_scalarLaplacian_iterate_eq_zero_iff_printed {n : ℕ} (hn : 0 < n) :
    ¬ ∀ (m : ℕ) (p : MvPolynomial (Fin n) ℝ), scalarLaplacian^[m] p = 0 ↔
      ∃ h : ℕ → MvPolynomial (Fin n) ℝ, (∀ j, ScalarHarmonic (h j)) ∧
        p = ∑ j ∈ Finset.range (2 * m), scalarRadiusSq n ^ j * h j := by
  intro H
  have h1 : ScalarHarmonic (1 : MvPolynomial (Fin n) ℝ) :=
    scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (isHomogeneous_one _ _) (by norm_num)
  have hΔ := (H 1 (scalarRadiusSq n)).2 ⟨fun j => if j = 1 then 1 else 0,
    fun j => by dsimp only; split_ifs; exacts [h1, map_zero _], by simp⟩
  have hC := scalarLaplacian_iterate_scalarRadiusSq_pow_add_mul
    ((mem_scalarHarmonicSubmodule 1).2 ⟨isHomogeneous_one _ _, h1⟩) 0 1
  rw [zero_add, pow_one, mul_one, hΔ, pow_zero, mul_one, eq_comm, smul_eq_zero] at hC
  exact hC.elim (radialLaplacianIterateConstant_ne_zero hn 0 0 1) one_ne_zero

/-- **Uniqueness in Almansi's theorem for the Laplacian**: if `∑_{j<m} |x|^{2j} hⱼ = 0` with
every `hⱼ` harmonic, then every `hⱼ` vanishes. -/
theorem scalarAlmansi_eq_zero
    {n : ℕ} (hn : 0 < n) {m : ℕ} {h : ℕ → MvPolynomial (Fin n) ℝ}
    (hh : ∀ j, ScalarHarmonic (h j))
    (hsum : ∑ j ∈ Finset.range m, scalarRadiusSq n ^ j * h j = 0) :
    ∀ j < m, h j = 0 := by
  classical
  intro j hj
  refine (sum_homogeneousComponent (h j)).symm.trans (Finset.sum_eq_zero fun i _ => ?_)
  set d := i + 2 * j with hd
  have hcomp := congrArg (homogeneousComponent d) hsum
  rw [map_zero, map_sum] at hcomp
  simp only [homogeneousComponent_scalarRadiusSq_pow_mul] at hcomp
  let c : ℕ → MvPolynomial (Fin n) ℝ := fun s =>
    if s < m then homogeneousComponent (d - 2 * s) (h s) else 0
  have hsame : ∑ s ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ s * c s =
      ∑ l ∈ Finset.range m, if 2 * l ≤ d then
        scalarRadiusSq n ^ l * homogeneousComponent (d - 2 * l) (h l) else 0 := by
    have hL : ∑ s ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ s * c s =
        ∑ s ∈ Finset.range (d / 2 + 1), if s < m then
          scalarRadiusSq n ^ s * homogeneousComponent (d - 2 * s) (h s) else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [c]
      split_ifs <;> simp
    rw [hL, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have huniq := scalarHarmonicFischer_expansion_unique (d := d) hn (H := c) (H' := fun _ => 0)
    (fun s _ => by
      simp only [c]
      split_ifs
      · exact ⟨homogeneousComponent_isHomogeneous _ _, (hh s).homogeneousComponent _⟩
      · exact ⟨isHomogeneous_zero _ _ _, map_zero _⟩)
    (fun _ _ => ⟨isHomogeneous_zero _ _ _, map_zero _⟩)
    (by rw [hsame, hcomp]; simp)
    j (Finset.mem_range.mpr (by omega))
  simpa [c, hj, show d - 2 * j = i by omega] using huniq

/-- **Uniqueness in Almansi's theorem for the Laplacian**, comparing two expansions. -/
theorem scalarAlmansi_unique
    {n : ℕ} (hn : 0 < n) {m : ℕ} {h h' : ℕ → MvPolynomial (Fin n) ℝ}
    (hh : ∀ j, ScalarHarmonic (h j)) (hh' : ∀ j, ScalarHarmonic (h' j))
    (heq : ∑ j ∈ Finset.range m, scalarRadiusSq n ^ j * h j =
      ∑ j ∈ Finset.range m, scalarRadiusSq n ^ j * h' j) :
    ∀ j < m, h j = h' j := by
  intro j hj
  have hdiff : ∀ j, ScalarHarmonic (h j - h' j) := fun j => by
    unfold ScalarHarmonic at *
    rw [map_sub, hh j, hh' j, sub_zero]
  have hsum : ∑ j ∈ Finset.range m, scalarRadiusSq n ^ j * (h j - h' j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, heq, sub_self]
  exact sub_eq_zero.mp (scalarAlmansi_eq_zero hn hdiff hsum j hj)

end CliffordAnalysis
