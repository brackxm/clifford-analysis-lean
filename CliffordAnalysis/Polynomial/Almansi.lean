/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Algebra.InternalDirectSum
public import CliffordAnalysis.Polynomial.DiracTermination
public import CliffordAnalysis.Polynomial.FischerDirectSum
public import CliffordAnalysis.Polynomial.HomogeneousComponent
public import CliffordAnalysis.Polynomial.PositionPowerDirac
public import CliffordAnalysis.Scalar.Almansi

/-!
# The Almansi decomposition of `ker Dᵐ`

Almansi's theorem for the Dirac operator: for `0 < n`, a Clifford polynomial `f` satisfies
`Dᵐ f = 0` exactly when

`f = g₀ + x g₁ + ⋯ + x^{m-1} g_{m-1}`,   every `gⱼ` monogenic,

and the `gⱼ` are unique (`polynomialDiracIterate_eq_zero_iff_exists_almansi`, `almansi_unique`).
As submodules, `ker Dᵐ = ⨁_{j<m} xʲ · ker D` (`iSup_almansiPiece`, `almansiPiece_iSupIndep`,
`almansi_isInternal`), and `P_k = H(k) ⊕ xH(k − 1) ⊕ ⋯ ⊕ xᵏH(0)` [MR02, (8)]
(`positionMonogenicPiece_iSupIndep_and_iSup`).  This is [MR02, Theorem 2.1 and eq. (5), p. 1544] for polynomials; the
source proves it for smooth functions on a star-like domain (`Harmonic/StarLikeAlmansi.lean`), with
explicit formulas (4) for the `gⱼ` through radial integral operators (`Harmonic/AlmansiFormulas.lean`).  The proof below goes
through the Fischer decomposition instead.

## The argument

On homogeneous polynomials it is the Fischer decomposition `P_d = ⨁_{s ≤ d} x^s M_{d-s}`
(`cliffordFischer_isInternal`) read through `D(x^{t+1} M) = −κ(t+1) x^t M`
(`polynomialDirac_polynomialPositionPower_succ`).  For `0 < n` every `κ(t+1)` is positive, so
`Dᵐ(x^{t+m} M) = C · x^t M` with the explicit nonzero constant
`positionPowerDiracIterateConstant` (`polynomialDiracIterate_polynomialPositionPower_add`), while
`Dᵐ` kills `x^s M` for `s < m`.  Hence `Dᵐ` maps the Fischer expansion of `f` to a Fischer
expansion in degree `d − m` whose coefficients are nonzero multiples of `M_s`, `s ≥ m`; by
uniqueness these vanish.  This is the homogeneous theorem
`ker Dᵐ ∩ P_d = ⨆_{s<m} x^s M_{d-s}` (`ker_polynomialDiracLinearMap_pow_inf_homogeneous`).

The general case sums over homogeneous components.  `cliffordHomogeneousComponent` commutes with
`D` up to the degree shift, `(D f)_k = D(f_{k+1})`, and `(xʲ f)_k = xʲ f_{k-j}`
(`cliffordHomogeneousComponent_polynomialDirac`,
`cliffordHomogeneousComponent_polynomialPositionPower`), so `Dᵐ f = 0` holds componentwise, the
components of a monogenic polynomial are monogenic, and uniqueness is again Fischer uniqueness,
one degree at a time.

## Scope

`n = 0` is excluded: there `D = 0` and `x = 0`, so `ker Dᵐ` is everything while the right-hand
side is the constants.  The scalar half, `ker Δᵐ = ⨁_{j<m} |x|^{2j} · ker Δ`, is
`CliffordAnalysis.Scalar.Almansi`.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-! ### Iterated Dirac operator as a linear map -/

/-- The `m`-th power of the real-linear Dirac operator is the iterated Dirac operator. -/
theorem polynomialDiracLinearMap_pow_apply {n : ℕ} (m : ℕ) (f : CliffordPolynomial n) :
    (polynomialDiracLinearMap ^ m) f = polynomialDiracIterate m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, polynomialDiracLinearMap_apply,
        polynomialDiracIterate_succ]

/-! ### The iterated constants -/

/-- The constant of `Dᵐ(x^{t+m} M) = C · x^t M` for `M` homogeneous monogenic of degree `k`:
the product `∏_{i<m} (−κ(t+i+1))` of the one-step constants. -/
def positionPowerDiracIterateConstant (n k t m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, -positionPowerDiracConstant n k (t + i + 1)

/-- The one-step constant `κ(t+1)` is positive for `0 < n`.  (For `n = 0` it vanishes at
`k = t = 0`.) -/
theorem positionPowerDiracConstant_succ_pos {n : ℕ} (hn : 0 < n) (k t : ℕ) :
    0 < positionPowerDiracConstant n k (t + 1) := by
  unfold positionPowerDiracConstant
  split_ifs
  · positivity
  · push_cast
    have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- The iterated constant is nonzero. -/
theorem positionPowerDiracIterateConstant_ne_zero {n : ℕ} (hn : 0 < n) (k t m : ℕ) :
    positionPowerDiracIterateConstant n k t m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ =>
    neg_ne_zero.mpr (positionPowerDiracConstant_succ_pos hn k (t + i)).ne'

/-- `Dᵐ(x^{t+m} M) = C · x^t M` for `M` homogeneous monogenic of degree `k`, with the explicit
nonzero constant `positionPowerDiracIterateConstant`. -/
theorem polynomialDiracIterate_polynomialPositionPower_add
    {n k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (t m : ℕ) :
    polynomialDiracIterate m (polynomialPositionPower (t + m) M) =
      positionPowerDiracIterateConstant n k t m • polynomialPositionPower t M := by
  induction m generalizing t with
  | zero => simp [positionPowerDiracIterateConstant]
  | succ m ih =>
      rw [polynomialDiracIterate_succ, show t + (m + 1) = (t + 1) + m by ring, ih (t + 1),
        ← polynomialDiracLinearMap_apply, map_smul, polynomialDiracLinearMap_apply,
        polynomialDirac_polynomialPositionPower_succ hM hmono, smul_neg, smul_smul,
        ← neg_smul]
      congr 1
      rw [positionPowerDiracIterateConstant, positionPowerDiracIterateConstant,
        Finset.prod_range_succ', mul_comm]
      simp only [add_zero, show ∀ i, t + 1 + i + 1 = t + (i + 1) + 1 from fun i => by ring]
      ring

/-- `Dᵐ` kills `x^s M` for `s < m`, `M` homogeneous monogenic. -/
theorem polynomialDiracIterate_polynomialPositionPower_eq_zero
    {n k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) {s m : ℕ} (hsm : s < m) :
    polynomialDiracIterate m (polynomialPositionPower s M) = 0 := by
  refine polynomialDiracIterate_eq_zero_of_le ?_ (Nat.succ_le_of_lt hsm)
  have h := polynomialDiracIterate_polynomialPositionPower_add hM hmono 0 s
  rw [zero_add] at h
  rw [polynomialDiracIterate_succ, h, polynomialPositionPower_zero,
    ← polynomialDiracLinearMap_apply, map_smul, polynomialDiracLinearMap_apply, hmono,
    smul_zero]

/-- `Dᵐ` kills every degree-`d` homogeneous polynomial when `d < m`. -/
theorem polynomialDiracIterate_eq_zero_of_mem_homogeneous_of_lt
    {n d m : ℕ} {f : CliffordPolynomial n} (hf : f ∈ homogeneousCliffordSubmodule n d)
    (hdm : d < m) : polynomialDiracIterate m f = 0 :=
  polynomialDiracIterate_eq_zero_of_le (polynomialDiracIterate_succ_degree_eq_zero hf) hdm

/-! ### The homogeneous Almansi decomposition -/

/-- **The Fischer coefficients from `m` on vanish** for a degree-`d` polynomial killed by `Dᵐ`:
`Dᵐ` sends `x^{t+m} M_{d-t-m}` to a nonzero multiple of `x^t M_{d-t-m}` and kills the lower
pieces, so the uniqueness of the Fischer expansion in degree `d - m` applies. -/
theorem homogeneousCliffordFischer_coeff_eq_zero_of_polynomialDiracIterate
    {n d m : ℕ} (hn : 0 < n) {M : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - s))
    (hD : polynomialDiracIterate m
      (∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (M s)) = 0)
    {s : ℕ} (hs : s ≤ d) (hms : m ≤ s) : M s = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hms
  set r := d - m with hr
  have hmd : m ≤ d := le_trans (Nat.le_add_right m t) hs
  have hsplit : d + 1 = m + (r + 1) := by omega
  have hmem : ∀ u, m + u ≤ d →
      M (m + u) ∈ homogeneousCliffordSubmodule n (d - (m + u)) ∧
        PolynomialMonogenic (M (m + u)) := fun u hu =>
    (mem_homogeneousMonogenicSubmodule _).mp (hM _ (Finset.mem_range.mpr (by omega)))
  rw [polynomialDiracIterate_sum, hsplit, Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
    at hD
  swap
  · intro u hu
    have hu' := Finset.mem_range.mp hu
    obtain ⟨h1, h2⟩ := (mem_homogeneousMonogenicSubmodule _).mp
      (hM u (Finset.mem_range.mpr (by omega)))
    exact polynomialDiracIterate_polynomialPositionPower_eq_zero h1 h2 hu'
  have hterm : ∀ u ∈ Finset.range (r + 1),
      polynomialDiracIterate m (polynomialPositionPower (m + u) (M (m + u))) =
        polynomialPositionPower u
          (positionPowerDiracIterateConstant n (d - (m + u)) u m • M (m + u)) := by
    intro u hu
    obtain ⟨h1, h2⟩ := hmem u (by have := Finset.mem_range.mp hu; omega)
    have h := polynomialDiracIterate_polynomialPositionPower_add h1 h2 u m
    rw [add_comm u m] at h
    rw [h, ← polynomialPositionPowerLinearMap_apply, ← polynomialPositionPowerLinearMap_apply,
      map_smul]
  rw [Finset.sum_congr rfl hterm] at hD
  have huniq := homogeneousCliffordFischer_classical_unique (d := r) hn
    (M := fun u => positionPowerDiracIterateConstant n (d - (m + u)) u m • M (m + u))
    (M' := fun _ => 0)
    (fun u hu => by
      have hu' := Finset.mem_range.mp hu
      refine (homogeneousMonogenicSubmodule n (r - u)).smul_mem _ ?_
      rw [show r - u = d - (m + u) by omega]
      exact hM _ (Finset.mem_range.mpr (by omega)))
    (fun u _ => Submodule.zero_mem _)
    (by rw [hD]; simp)
    t (Finset.mem_range.mpr (by omega))
  exact (smul_eq_zero.mp huniq).resolve_left (positionPowerDiracIterateConstant_ne_zero hn _ _ _)

/-- **Homogeneous Almansi, as membership.**  For `0 < n`, a degree-`d` homogeneous Clifford
polynomial is killed by `Dᵐ` exactly when it lies in the span of the Fischer pieces
`x^s M_{d-s}` with `s < m`. -/
theorem polynomialDiracIterate_eq_zero_iff_mem_iSup_positionMonogenicPiece
    {n d : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) (m : ℕ) :
    polynomialDiracIterate m f = 0 ↔
      f ∈ ⨆ (s : Fin (d + 1)) (_ : (s : ℕ) < m), positionMonogenicPiece n d s := by
  constructor
  · intro hD
    obtain ⟨M, hM, hsum⟩ := homogeneousCliffordFischer_classical_exists hn ⟨f, hf⟩
    change f = _ at hsum
    rw [hsum] at hD ⊢
    rw [← Fin.sum_univ_eq_sum_range (fun s => polynomialPositionPower s (M s)) (d + 1)]
    refine Submodule.sum_mem _ fun s _ => ?_
    by_cases hsm : (s : ℕ) < m
    · exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hsm
        (mem_positionMonogenicPiece.mpr
          ⟨M s, hM s (Finset.mem_range.mpr s.2), rfl⟩))
    · rw [homogeneousCliffordFischer_coeff_eq_zero_of_polynomialDiracIterate hn hM hD
        (Nat.lt_succ_iff.mp s.2) (not_lt.mp hsm), polynomialPositionPower_zero_value]
      exact Submodule.zero_mem _
  · intro hmem
    have hle : (⨆ (s : Fin (d + 1)) (_ : (s : ℕ) < m), positionMonogenicPiece n d s) ≤
        LinearMap.ker (polynomialDiracLinearMap ^ m) := by
      refine iSup₂_le fun s hs g hg => ?_
      obtain ⟨M, hM, rfl⟩ := mem_positionMonogenicPiece.mp hg
      obtain ⟨h1, h2⟩ := (mem_homogeneousMonogenicSubmodule M).mp hM
      rw [LinearMap.mem_ker, polynomialDiracLinearMap_pow_apply]
      exact polynomialDiracIterate_polynomialPositionPower_eq_zero h1 h2 hs
    have := hle hmem
    rwa [LinearMap.mem_ker, polynomialDiracLinearMap_pow_apply] at this

/-- **Homogeneous Almansi, as submodules**: `ker Dᵐ ∩ P_d = ⨆_{s < m} x^s M_{d-s}`. -/
theorem ker_polynomialDiracLinearMap_pow_inf_homogeneous
    {n : ℕ} (hn : 0 < n) (d m : ℕ) :
    LinearMap.ker (polynomialDiracLinearMap ^ m) ⊓
        (homogeneousCliffordSubmodule n d).restrictScalars ℝ =
      ⨆ (s : Fin (d + 1)) (_ : (s : ℕ) < m), positionMonogenicPiece n d s := by
  apply le_antisymm
  · rintro f ⟨hker, hf⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, polynomialDiracLinearMap_pow_apply] at hker
    exact (polynomialDiracIterate_eq_zero_iff_mem_iSup_positionMonogenicPiece hn hf m).mp hker
  · refine iSup₂_le fun s hs f hf => Submodule.mem_inf.mpr ⟨?_, positionMonogenicPiece_le n d s hf⟩
    have hfd : f ∈ homogeneousCliffordSubmodule n d := positionMonogenicPiece_le n d s hf
    rw [LinearMap.mem_ker, polynomialDiracLinearMap_pow_apply]
    exact (polynomialDiracIterate_eq_zero_iff_mem_iSup_positionMonogenicPiece hn hfd m).mpr
      (Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs hf))

/-- The Almansi pieces `x^s M_{d-s}`, `s < m`, are independent: a subfamily of the Fischer
pieces. -/
theorem positionMonogenicPiece_lt_iSupIndep {n : ℕ} (hn : 0 < n) (d m : ℕ) :
    iSupIndep fun s : {s : Fin (d + 1) // (s : ℕ) < m} => positionMonogenicPiece n d s :=
  (positionMonogenicPiece_iSupIndep hn d).comp Subtype.val_injective

/-- **Homogeneous Almansi, with coefficients.**  A degree-`d` homogeneous polynomial killed by
`Dᵐ` is `∑_{s<m} x^s M_s` with `M_s` homogeneous monogenic of degree `d - s`. -/
theorem exists_almansi_of_mem_homogeneous
    {n d m : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) (hD : polynomialDiracIterate m f = 0) :
    ∃ M : ℕ → CliffordPolynomial n,
      (∀ s, M s ∈ homogeneousMonogenicSubmodule n (d - s)) ∧
        f = ∑ s ∈ Finset.range m, polynomialPositionPower s (M s) := by
  classical
  obtain ⟨M, hM, hsum⟩ := homogeneousCliffordFischer_classical_exists hn ⟨f, hf⟩
  change f = _ at hsum
  refine ⟨fun s => if s < d + 1 then M s else 0, fun s => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hM s (Finset.mem_range.mpr h)
    · exact Submodule.zero_mem _
  have hzero : ∀ s, m ≤ s → s < d + 1 → M s = 0 := fun s hms hsd =>
    homogeneousCliffordFischer_coeff_eq_zero_of_polynomialDiracIterate hn hM
      (hsum ▸ hD) (Nat.lt_succ_iff.mp hsd) hms
  have hL : ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (M s) =
      ∑ s ∈ Finset.range (d + 1 + m),
        polynomialPositionPower s (if s < d + 1 then M s else 0) := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_right (d + 1) m))
      fun s _ hs => by rw [ite_eq_right (by simpa using hs), polynomialPositionPower_zero_value]]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [ite_eq_left (Finset.mem_range.mp hs)]
  have hR : ∑ s ∈ Finset.range m,
        polynomialPositionPower s (if s < d + 1 then M s else 0) =
      ∑ s ∈ Finset.range (d + 1 + m),
        polynomialPositionPower s (if s < d + 1 then M s else 0) := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_left _ _)) ?_
    intro s _ hs
    have hms : m ≤ s := by simpa using hs
    split_ifs with h
    · rw [hzero s hms h, polynomialPositionPower_zero_value]
    · exact polynomialPositionPower_zero_value s
  rw [hR, ← hL, ← hsum]

/-! ### Homogeneous components against `D` and `x` -/

/-- The degree-`k` component of a degree-`j` homogeneous polynomial. -/
theorem cliffordHomogeneousComponent_of_mem {n j : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n j) (k : ℕ) :
    cliffordHomogeneousComponent k f = if k = j then f else 0 := by
  obtain ⟨z, rfl⟩ := hf
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul, cliffordHomogeneousComponent_tmul,
        MvPolynomial.homogeneousComponent_of_mem p.2]
      split_ifs <;> simp
  | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
      split_ifs <;> simp

/-- **Components commute with `D`**: `(D f)_k = D(f_{k+1})`. -/
theorem cliffordHomogeneousComponent_polynomialDirac {n : ℕ} (k : ℕ) (f : CliffordPolynomial n) :
    cliffordHomogeneousComponent k (polynomialDirac f) =
      polynomialDirac (cliffordHomogeneousComponent (k + 1) f) := by
  classical
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent f
  conv_lhs => rw [← hN (N + k + 1) (by omega)]
  rw [← polynomialDiracLinearMap_apply, map_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (N + k + 1 + 1),
      cliffordHomogeneousComponent k
          (polynomialDiracLinearMap (cliffordHomogeneousComponent i f)) =
        if k + 1 = i then polynomialDirac (cliffordHomogeneousComponent i f) else 0 := by
    intro i _
    rw [polynomialDiracLinearMap_apply,
      cliffordHomogeneousComponent_of_mem
        (polynomialDirac_mem_homogeneous (cliffordHomogeneousComponent_mem i f)) k]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [polynomialDirac_eq_zero_of_mem_homogeneous_zero (cliffordHomogeneousComponent_mem 0 f)]
      simp
    · by_cases h : k + 1 = i
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]

/-- **Components commute with `Dᵐ`**: `(Dᵐ f)_k = Dᵐ(f_{k+m})`. -/
theorem cliffordHomogeneousComponent_polynomialDiracIterate {n : ℕ} (k m : ℕ)
    (f : CliffordPolynomial n) :
    cliffordHomogeneousComponent k (polynomialDiracIterate m f) =
      polynomialDiracIterate m (cliffordHomogeneousComponent (k + m) f) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
      rw [polynomialDiracIterate_succ, cliffordHomogeneousComponent_polynomialDirac, ih,
        polynomialDiracIterate_succ, show k + 1 + m = k + (m + 1) by ring]

/-- **Components against `xʲ`**: `(xʲ f)_k = xʲ f_{k-j}` for `j ≤ k`, and `0` otherwise. -/
theorem cliffordHomogeneousComponent_polynomialPositionPower {n : ℕ} (k j : ℕ)
    (f : CliffordPolynomial n) :
    cliffordHomogeneousComponent k (polynomialPositionPower j f) =
      if j ≤ k then polynomialPositionPower j (cliffordHomogeneousComponent (k - j) f)
      else 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent f
  conv_lhs => rw [← hN (N + k) (by omega)]
  rw [← polynomialPositionPowerLinearMap_apply, map_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (N + k + 1),
      cliffordHomogeneousComponent k
          (polynomialPositionPowerLinearMap j (cliffordHomogeneousComponent i f)) =
        if k - j = i ∧ j ≤ k then
          polynomialPositionPower j (cliffordHomogeneousComponent i f) else 0 := by
    intro i _
    rw [polynomialPositionPowerLinearMap_apply,
      cliffordHomogeneousComponent_of_mem
        (polynomialPositionPower_mem_homogeneous j (cliffordHomogeneousComponent_mem i f)) k]
    by_cases h : k = i + j
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hjk
  · simp only [hjk, and_true]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
  · simp [hjk]

/-- The Laplacian acts on the scalar factor of a pure tensor: `Δ (a ⊗ p) = a ⊗ Δp`. -/
theorem polynomialLaplacian_tmul {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacian (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul a (scalarLaplacian p) := by
  rw [polynomialLaplacian_eq_sum, scalarLaplacian_apply]
  simp only [polynomialPartialDerivative_tmul]
  exact (TensorProduct.tmul_sum _ _ _).symm

/-- The components of degree `0` and `1` are harmonic. -/
theorem polynomialLaplacian_cliffordHomogeneousComponent_eq_zero_of_lt_two {n k : ℕ}
    (hk : k < 2) (P : CliffordPolynomial n) : polynomialLaplacian (cliffordHomogeneousComponent k P) = 0 := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      change polynomialLaplacian (cliffordHomogeneousComponent k (CliffordPolynomial.tmul a p)) = 0
      rw [cliffordHomogeneousComponent_tmul, polynomialLaplacian_tmul,
        scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (MvPolynomial.homogeneousComponent_isHomogeneous k p) hk,
        CliffordPolynomial.tmul_zero]
  | add P Q hP hQ => rw [map_add, polynomialLaplacian_add, hP, hQ, add_zero]

/-- Every homogeneous component of a monogenic polynomial is monogenic. -/
theorem PolynomialMonogenic.cliffordHomogeneousComponent {n : ℕ} {f : CliffordPolynomial n}
    (hf : PolynomialMonogenic f) (k : ℕ) :
    PolynomialMonogenic (cliffordHomogeneousComponent k f) := by
  rcases k with _ | k
  · exact polynomialDirac_eq_zero_of_mem_homogeneous_zero (cliffordHomogeneousComponent_mem 0 f)
  · unfold PolynomialMonogenic
    rw [← cliffordHomogeneousComponent_polynomialDirac, hf, map_zero]

/-- A polynomial all of whose homogeneous components vanish is zero. -/
theorem eq_zero_of_cliffordHomogeneousComponent_eq_zero {n : ℕ} {f : CliffordPolynomial n}
    (h : ∀ k, cliffordHomogeneousComponent k f = 0) : f = 0 := by
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent f
  rw [← hN N le_rfl]
  exact Finset.sum_eq_zero fun k _ => h k

/-! ### The Almansi decomposition of `ker Dᵐ` -/

/-- `Dᵐ` kills `xʲ g` for `g` monogenic and `j < m`, homogeneous or not. -/
theorem polynomialDiracIterate_polynomialPositionPower_eq_zero_of_monogenic
    {n : ℕ} {g : CliffordPolynomial n} (hg : PolynomialMonogenic g) {j m : ℕ} (hjm : j < m) :
    polynomialDiracIterate m (polynomialPositionPower j g) = 0 := by
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent g
  rw [← hN N le_rfl, ← polynomialPositionPowerLinearMap_apply, map_sum,
    polynomialDiracIterate_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [polynomialPositionPowerLinearMap_apply]
  exact polynomialDiracIterate_polynomialPositionPower_eq_zero
    (cliffordHomogeneousComponent_mem d g) (hg.cliffordHomogeneousComponent d) hjm

/-- **Almansi's theorem for the Dirac operator** [MR02].  For `0 < n`, a Clifford polynomial
satisfies `Dᵐ f = 0` exactly when `f = g₀ + x g₁ + ⋯ + x^{m-1} g_{m-1}` with every `gⱼ`
monogenic. -/
theorem polynomialDiracIterate_eq_zero_iff_exists_almansi
    {n : ℕ} (hn : 0 < n) (f : CliffordPolynomial n) (m : ℕ) :
    polynomialDiracIterate m f = 0 ↔
      ∃ g : ℕ → CliffordPolynomial n, (∀ j, PolynomialMonogenic (g j)) ∧
        f = ∑ j ∈ Finset.range m, polynomialPositionPower j (g j) := by
  constructor
  · intro hD
    obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent f
    have hcomp : ∀ d, polynomialDiracIterate m (cliffordHomogeneousComponent d f) = 0 := by
      intro d
      by_cases hdm : d < m
      · exact polynomialDiracIterate_eq_zero_of_mem_homogeneous_of_lt
          (cliffordHomogeneousComponent_mem d f) hdm
      · rw [show d = (d - m) + m by omega, ← cliffordHomogeneousComponent_polynomialDiracIterate,
          hD, map_zero]
    choose M hM hsum using fun d =>
      exists_almansi_of_mem_homogeneous hn (cliffordHomogeneousComponent_mem d f) (hcomp d)
    refine ⟨fun j => ∑ d ∈ Finset.range (N + 1), M d j, fun j => ?_, ?_⟩
    · have hmem : ∑ d ∈ Finset.range (N + 1), M d j ∈
          LinearMap.ker (polynomialDiracLinearMap (n := n)) :=
        Submodule.sum_mem _ fun d _ => LinearMap.mem_ker.mpr (by
          rw [polynomialDiracLinearMap_apply]
          exact ((mem_homogeneousMonogenicSubmodule _).mp (hM d j)).2)
      rwa [LinearMap.mem_ker, polynomialDiracLinearMap_apply] at hmem
    · conv_lhs => rw [← hN N le_rfl]
      rw [Finset.sum_congr rfl fun d _ => hsum d, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← polynomialPositionPowerLinearMap_apply, map_sum]
      simp only [polynomialPositionPowerLinearMap_apply]
  · rintro ⟨g, hg, rfl⟩
    rw [polynomialDiracIterate_sum]
    exact Finset.sum_eq_zero fun j hj =>
      polynomialDiracIterate_polynomialPositionPower_eq_zero_of_monogenic (hg j)
        (Finset.mem_range.mp hj)

/-- **Uniqueness in Almansi's theorem**: if `∑_{j<m} xʲ gⱼ = 0` with every `gⱼ` monogenic,
then every `gⱼ` vanishes.  Degree by degree this is the uniqueness of the Fischer
expansion. -/
theorem almansi_eq_zero
    {n : ℕ} (hn : 0 < n) {m : ℕ} {g : ℕ → CliffordPolynomial n}
    (hg : ∀ j, PolynomialMonogenic (g j))
    (hsum : ∑ j ∈ Finset.range m, polynomialPositionPower j (g j) = 0) :
    ∀ j < m, g j = 0 := by
  classical
  intro j hj
  refine eq_zero_of_cliffordHomogeneousComponent_eq_zero fun i => ?_
  set d := i + j with hd
  have hcomp := congrArg (cliffordHomogeneousComponent d) hsum
  rw [map_zero, map_sum] at hcomp
  simp only [cliffordHomogeneousComponent_polynomialPositionPower] at hcomp
  let c : ℕ → CliffordPolynomial n := fun s =>
    if s < m then cliffordHomogeneousComponent (d - s) (g s) else 0
  have hsame : ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (c s) =
      ∑ l ∈ Finset.range m, if l ≤ d then
        polynomialPositionPower l (cliffordHomogeneousComponent (d - l) (g l)) else 0 := by
    have hL : ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (c s) =
        ∑ s ∈ Finset.range (d + 1), if s < m then
          polynomialPositionPower s (cliffordHomogeneousComponent (d - s) (g s)) else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [c]
      split_ifs <;> simp
    rw [hL, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have huniq := homogeneousCliffordFischer_classical_unique (d := d) hn (M := c)
    (M' := fun _ => 0)
    (fun s _ => by
      simp only [c]
      split_ifs
      · exact (mem_homogeneousMonogenicSubmodule _).mpr
          ⟨cliffordHomogeneousComponent_mem _ _, (hg s).cliffordHomogeneousComponent _⟩
      · exact Submodule.zero_mem _)
    (fun _ _ => Submodule.zero_mem _)
    (by rw [hsame, hcomp]; simp)
    j (Finset.mem_range.mpr (by omega))
  simpa [c, hj, show d - j = i by omega] using huniq

/-- **Almansi uniqueness**, comparing two expansions. -/
theorem almansi_unique
    {n : ℕ} (hn : 0 < n) {m : ℕ} {g g' : ℕ → CliffordPolynomial n}
    (hg : ∀ j, PolynomialMonogenic (g j)) (hg' : ∀ j, PolynomialMonogenic (g' j))
    (h : ∑ j ∈ Finset.range m, polynomialPositionPower j (g j) =
      ∑ j ∈ Finset.range m, polynomialPositionPower j (g' j)) :
    ∀ j < m, g j = g' j := by
  intro j hj
  have hdiff : ∀ j, PolynomialMonogenic (g j - g' j) := fun j => by
    unfold PolynomialMonogenic at *
    rw [← polynomialDiracLinearMap_apply, map_sub, polynomialDiracLinearMap_apply,
      polynomialDiracLinearMap_apply, hg j, hg' j, sub_zero]
  have hsum : ∑ j ∈ Finset.range m, polynomialPositionPower j (g j - g' j) = 0 := by
    simp only [← polynomialPositionPowerLinearMap_apply, map_sub, Finset.sum_sub_distrib]
    simp only [polynomialPositionPowerLinearMap_apply, h, sub_self]
  exact sub_eq_zero.mp (almansi_eq_zero hn hdiff hsum j hj)

/-! ### `ker Dᵐ` as an internal direct sum -/

/-- The `j`-th **Almansi piece** `xʲ · ker D`: position powers of monogenic polynomials, with
no homogeneity imposed. -/
def almansiPiece (n m : ℕ) (j : Fin m) : Submodule ℝ (CliffordPolynomial n) :=
  (LinearMap.ker (polynomialDiracLinearMap (n := n))).map
    (polynomialPositionPowerLinearMap (j : ℕ))

/-- Membership in an Almansi piece. -/
theorem mem_almansiPiece {n m : ℕ} {j : Fin m} {f : CliffordPolynomial n} :
    f ∈ almansiPiece n m j ↔
      ∃ g, PolynomialMonogenic g ∧ polynomialPositionPower (j : ℕ) g = f := by
  simp [almansiPiece, Submodule.mem_map, PolynomialMonogenic]

/-- **The Almansi pieces span `ker Dᵐ`.** -/
theorem iSup_almansiPiece {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ⨆ j, almansiPiece n m j = LinearMap.ker (polynomialDiracLinearMap ^ m) := by
  apply le_antisymm
  · refine iSup_le fun j f hf => ?_
    obtain ⟨g, hg, rfl⟩ := mem_almansiPiece.mp hf
    rw [LinearMap.mem_ker, polynomialDiracLinearMap_pow_apply]
    exact polynomialDiracIterate_polynomialPositionPower_eq_zero_of_monogenic hg j.2
  · intro f hf
    rw [LinearMap.mem_ker, polynomialDiracLinearMap_pow_apply] at hf
    obtain ⟨g, hg, rfl⟩ := (polynomialDiracIterate_eq_zero_iff_exists_almansi hn f m).mp hf
    rw [← Fin.sum_univ_eq_sum_range (fun j => polynomialPositionPower j (g j)) m]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.mem_iSup_of_mem j (mem_almansiPiece.mpr ⟨g j, hg j, rfl⟩)

/-- **The Almansi pieces are independent**: this is uniqueness in Almansi's theorem. -/
theorem almansiPiece_iSupIndep {n : ℕ} (hn : 0 < n) (m : ℕ) :
    iSupIndep (almansiPiece n m) := by
  classical
  refine iSupIndep_of_dfinsupp_lsum_injective _ ?_
  intro v w hvw
  have hsum : ∀ u : Π₀ j : Fin m, ↥(almansiPiece n m j),
      DFinsupp.lsum ℕ (fun j => (almansiPiece n m j).subtype) u =
        ∑ j : Fin m, ((u j : CliffordPolynomial n)) := fun u => by
    simp [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
  choose g hg hg' using fun j : Fin m => mem_almansiPiece.mp (v j).2
  choose g' hg₂ hg₂' using fun j : Fin m => mem_almansiPiece.mp (w j).2
  let G : ℕ → CliffordPolynomial n := fun l => if h : l < m then g ⟨l, h⟩ else 0
  let G' : ℕ → CliffordPolynomial n := fun l => if h : l < m then g' ⟨l, h⟩ else 0
  have hG : ∀ l, PolynomialMonogenic (G l) := fun l => by
    simp only [G]
    split_ifs
    · exact hg _
    · exact polynomialDirac_zero
  have hG' : ∀ l, PolynomialMonogenic (G' l) := fun l => by
    simp only [G']
    split_ifs
    · exact hg₂ _
    · exact polynomialDirac_zero
  have hGsum : ∑ l ∈ Finset.range m, polynomialPositionPower l (G l) =
      ∑ l ∈ Finset.range m, polynomialPositionPower l (G' l) := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => polynomialPositionPower l (G l)) m,
      ← Fin.sum_univ_eq_sum_range (fun l => polynomialPositionPower l (G' l)) m]
    have h1 : ∑ j : Fin m, polynomialPositionPower (j : ℕ) (G j) =
        ∑ j : Fin m, ((v j : CliffordPolynomial n)) :=
      Finset.sum_congr rfl fun j _ => by simp only [G, j.2, ↓reduceDIte, Fin.eta, hg']
    have h2 : ∑ j : Fin m, polynomialPositionPower (j : ℕ) (G' j) =
        ∑ j : Fin m, ((w j : CliffordPolynomial n)) :=
      Finset.sum_congr rfl fun j _ => by simp only [G', j.2, ↓reduceDIte, Fin.eta, hg₂']
    rw [h1, h2, ← hsum, ← hsum, hvw]
  refine DFinsupp.ext fun j => Subtype.ext ?_
  have hj := almansi_unique hn hG hG' hGsum j j.2
  simp only [G, G', j.2, ↓reduceDIte, Fin.eta] at hj
  rw [← hg' j, ← hg₂' j, hj]

/-- **[MR02, (8), p. 1545]**, `P_k = H(k) ⊕ xH(k − 1) ⊕ ⋯ ⊕ xᵏH(0)`, `n ≥ 1`: the pieces
`xˢH(k − s)` are independent and span the homogeneous polynomials of degree `k`
(`positionMonogenicPiece_iSupIndep`, `iSup_positionMonogenicPiece`). -/
theorem positionMonogenicPiece_iSupIndep_and_iSup {n : ℕ} (hn : 0 < n) (k : ℕ) :
    iSupIndep (positionMonogenicPiece n k) ∧
      ⨆ s, positionMonogenicPiece n k s = (homogeneousCliffordSubmodule n k).restrictScalars ℝ :=
  ⟨positionMonogenicPiece_iSupIndep hn k, iSup_positionMonogenicPiece hn k⟩

/-- **Almansi's theorem as an internal direct sum**: `ker Dᵐ = ⨁_{j<m} xʲ · ker D`, read inside
`ker Dᵐ`, where mathlib's predicate lives. -/
theorem almansi_isInternal {n : ℕ} (hn : 0 < n) (m : ℕ) :
    DirectSum.IsInternal fun j : Fin m =>
      (almansiPiece n m j).comap (LinearMap.ker (polynomialDiracLinearMap ^ m)).subtype :=
  directSum_isInternal_comap_subtype (almansiPiece_iSupIndep hn m) (iSup_almansiPiece hn m)

end CliffordAnalysis
