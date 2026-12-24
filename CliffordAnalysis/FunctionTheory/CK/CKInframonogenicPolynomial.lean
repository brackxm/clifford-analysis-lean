/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenicExtension
public import CliffordAnalysis.FunctionTheory.CK.CKInframonogenicSandwich
public import CliffordAnalysis.CK.HomogeneousHarmonicPotential
public import CliffordAnalysis.Smooth.GaussianDifferentialOperators

/-!
# Homogeneous inframonogenic polynomials

[MPS09, pp. 4–5]: the Cauchy–Kowalevski extension `CK[A₀, A₁]` (`inframonogenicCK`, the series
(5)) of homogeneous polynomial data. `P(k)` is `homogeneousCliffordSubmodule n k`, realized by
`cliffordPolynomialRealize`; a homogeneous polynomial of degree `k` in `ℝ^{m+1}` is the realization
`ckRealize n R` of some `R ∈ homogeneousCKSubmodule n k`. The source's `P(k − 1)` for `k = 0` is
`{0}`: hypotheses `Q ∈ P(k − 1)` and `k = 0 → Q = 0`, or `homogeneousCliffordPred n k`.

## Main results

* `inframonogenicCK_realize_eq` — **[MPS09, p. 4]**: for `P ∈ P(k)`, `Q ∈ P(k − 1)`,
  `CK[P, Q] = P + x₀Q − ∑_{n=2}^{k} (−x₀)ⁿ/n! (…)`, "since the other terms vanish"
  (`smoothDiracSandwich_realize_eq_zero`);
* `inframonogenicCK_realize_mem_homogeneous` — **[MPS09, p. 4]**: `CK[P, Q]` is a homogeneous
  inframonogenic polynomial of degree `k` in `ℝ^{m+1}`;
* `inframonogenicCK_zero_fst_of_mem_homogeneous` — **[MPS09, pp. 4–5, "Conversely"]**: a
  homogeneous inframonogenic polynomial `F` of degree `k` has `F(0, ·) ∈ P(k)`,
  `∂₀F(0, ·) ∈ P(k − 1)` and `CK[F(0, ·), ∂₀F(0, ·)] = F`;
* `inframonogenicCKHomogeneous_bijective` — **[MPS09, p. 5]**: `CK` is a bijection
  `P(k) × P(k − 1) → I(k)` (`ckInframonogenicHomogeneous`);
* `cliffordPolynomialDiffOp_dotProduct_pow` — **[MPS09, p. 5]**: `Pₖ(x) = Pₖ(∂ᵤ) ⟨x, u⟩ᵏ/k!`;
* `mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave`,
  `inframonogenicCK_realize_add_smul`, `inframonogenicCK_realize_mem_span_planeWave` —
  **[MPS09, p. 5]**: the plane waves `⟨x, u⟩ᵏ e_A` span `P(k)` over `ℝ`, `CK` is linear, so
  `CK[P, Q]` is a real combination of the `CK[⟨x, u⟩ᵏ e_A, 0]` and `CK[0, ⟨x, u⟩ᵏ⁻¹ e_A]`;
* `smoothDiracSandwich_planeWave` — `∂ₓⁱ(⟨x, u⟩ᵏ a)∂ₓʲ = k!/(k − i − j)! ⟨x, u⟩^{k−i−j} uⁱ a uʲ`;
* `inframonogenicCK_planeWave_zero`, `inframonogenicCK_zero_planeWave` — **[MPS09, p. 5, the two
  displays]**, for every Clifford number `a` in place of `e_A`.

## The proofs

The series (5) is the finite sum `∑_{n ≤ k+1} x₀ⁿ Aₙ` of polynomial coefficients
(`inframonogenicCK_realize_eq_sum`), inframonogenic by the second display of p. 3
(`smoothCKDirac_smoothCKRightDirac_sum_pow_smul`) and the recurrence of the coefficients (4). For
the converse, the time-Taylor coefficients of an inframonogenic `F` are the coefficients (4) of its data
(`iterate_directionalDeriv_zero_fst_eq`), so two homogeneous inframonogenic polynomials with the
same data agree near the origin by their Taylor series in `x₀`, and everywhere by homogeneity.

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
local notation "ℜ" => cliffordPolynomialRealize n

/-! ## The polynomial sandwich -/

/-- `∂ₓⁱ P ∂ₓʲ` on Clifford polynomials. -/
private def polySand (i j : ℕ) (P : CliffordPolynomial n) : CliffordPolynomial n :=
  polynomialDirac^[i] (polynomialRightDirac^[j] P)

private theorem iterate_polynomialDirac_zero (i : ℕ) :
    polynomialDirac^[i] (0 : CliffordPolynomial n) = 0 :=
  Function.iterate_fixed polynomialDirac_zero i

private theorem iterate_polynomialRightDirac_zero (i : ℕ) :
    polynomialRightDirac^[i] (0 : CliffordPolynomial n) = 0 :=
  Function.iterate_fixed polynomialRightDirac_zero i

private theorem polynomialRightDirac_mem_homogeneous' {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) :
    polynomialRightDirac P ∈ homogeneousCliffordSubmodule n (k - 1) := by
  rw [polynomialRightDirac_eq_reverse_conj]
  exact polynomialReverse_mem_homogeneous
    (polynomialDirac_mem_homogeneous (polynomialReverse_mem_homogeneous hP))

private theorem polynomialDirac_eq_zero_of_mem_zero {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n 0) : polynomialDirac P = 0 :=
  ((mem_homogeneousMonogenicSubmodule _).1 (mem_homogeneousMonogenicSubmodule_zero hP)).2

private theorem polynomialRightDirac_eq_zero_of_mem_zero {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n 0) : polynomialRightDirac P = 0 := by
  rw [polynomialRightDirac_eq_reverse_conj,
    polynomialDirac_eq_zero_of_mem_zero (polynomialReverse_mem_homogeneous hP)]
  simp

private theorem iterate_polynomialDirac_mem {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (i : ℕ) :
    polynomialDirac^[i] P ∈ homogeneousCliffordSubmodule n (k - i) := by
  induction i with
  | zero => exact hP
  | succ i ih =>
    rw [Function.iterate_succ_apply', show k - (i + 1) = k - i - 1 by omega]
    exact polynomialDirac_mem_homogeneous ih

private theorem iterate_polynomialRightDirac_mem {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (i : ℕ) :
    polynomialRightDirac^[i] P ∈ homogeneousCliffordSubmodule n (k - i) := by
  induction i with
  | zero => exact hP
  | succ i ih =>
    rw [Function.iterate_succ_apply', show k - (i + 1) = k - i - 1 by omega]
    exact polynomialRightDirac_mem_homogeneous' ih

private theorem iterate_polynomialDirac_eq_zero {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {i : ℕ} (hi : k < i) :
    polynomialDirac^[i] P = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + (k + 1) := ⟨i - (k + 1), by omega⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply',
    polynomialDirac_eq_zero_of_mem_zero (by simpa using iterate_polynomialDirac_mem hP k),
    iterate_polynomialDirac_zero]

private theorem iterate_polynomialRightDirac_eq_zero {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {i : ℕ} (hi : k < i) :
    polynomialRightDirac^[i] P = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + (k + 1) := ⟨i - (k + 1), by omega⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply',
    polynomialRightDirac_eq_zero_of_mem_zero
      (by simpa using iterate_polynomialRightDirac_mem hP k),
    iterate_polynomialRightDirac_zero]

private theorem polySand_mem {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (i j : ℕ) :
    polySand i j P ∈ homogeneousCliffordSubmodule n (k - (i + j)) := by
  have h := iterate_polynomialDirac_mem (iterate_polynomialRightDirac_mem hP j) i
  rwa [show k - j - i = k - (i + j) by omega] at h

private theorem polySand_eq_zero {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {i j : ℕ} (hij : k < i + j) :
    polySand i j P = 0 := by
  rcases lt_or_ge k j with hj | hj
  · rw [polySand, iterate_polynomialRightDirac_eq_zero hP hj, iterate_polynomialDirac_zero]
  · exact iterate_polynomialDirac_eq_zero (iterate_polynomialRightDirac_mem hP j) (by omega)

private theorem iterate_smoothDirac_realize (i : ℕ) (P : CliffordPolynomial n) :
    smoothDirac^[i] (ℜ P) = ℜ (polynomialDirac^[i] P) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      smoothDirac_cliffordPolynomialRealize]

private theorem iterate_smoothRightDirac_realize (i : ℕ) (P : CliffordPolynomial n) :
    smoothRightDirac^[i] (ℜ P) = ℜ (polynomialRightDirac^[i] P) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      smoothRightDirac_cliffordPolynomialRealize]

private theorem smoothDiracSandwich_realize (i j : ℕ) (P : CliffordPolynomial n) :
    smoothDiracSandwich i j (ℜ P) = ℜ (polySand i j P) := by
  rw [smoothDiracSandwich, iterate_smoothRightDirac_realize, iterate_smoothDirac_realize, polySand]

/-- **Iterated Dirac operators of total order above the degree kill a homogeneous polynomial**
[MPS09, p. 4, "the other terms in the series (5) vanish"]: `∂ₓⁱ P ∂ₓʲ = 0` for `P ∈ P(k)`,
`i + j > k`. -/
theorem smoothDiracSandwich_realize_eq_zero {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {i j : ℕ} (hij : k < i + j) :
    smoothDiracSandwich i j (ℜ P) = 0 := by
  rw [smoothDiracSandwich_realize, polySand_eq_zero hP hij, map_zero]

/-! ## The coefficients (4) of polynomial data -/

/-- The coefficients (4) for polynomial data, as polynomials. -/
private def polyCoeff (P Q : CliffordPolynomial n) : ℕ → CliffordPolynomial n
  | 0 => P
  | m + 1 => ((-1 : ℝ) ^ (m + 2) / ((m + 1)! : ℝ)) •
      (∑ j ∈ range m, polySand (m - j) (j + 1) P + ∑ j ∈ range (m + 1), polySand (m - j) j Q)

private theorem realize_polyCoeff (P Q : CliffordPolynomial n) (m : ℕ) :
    ℜ (polyCoeff P Q m) = inframonogenicCKCoeff (ℜ P) (ℜ Q) m := by
  cases m with
  | zero => rfl
  | succ m =>
    funext x
    simp only [polyCoeff, inframonogenicCKCoeff, map_smul, map_add, map_sum, Pi.smul_apply,
      Pi.add_apply, Finset.sum_apply, smoothDiracSandwich_realize]

private theorem polyCoeff_mem {k : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1))
    (m : ℕ) : polyCoeff P Q m ∈ homogeneousCliffordSubmodule n (k - m) := by
  cases m with
  | zero => simpa [polyCoeff] using hP
  | succ m =>
    refine Submodule.smul_of_tower_mem _ _
      (add_mem (sum_mem fun j hj => ?_) (sum_mem fun j hj => ?_))
    · have := polySand_mem hP (m - j) (j + 1)
      rwa [show m - j + (j + 1) = m + 1 by have := mem_range.1 hj; omega] at this
    · have := polySand_mem hQ (m - j) j
      rwa [show k - 1 - (m - j + j) = k - (m + 1) by have := mem_range.1 hj; omega] at this

/-- The coefficients of index `m ≥ k + 2` vanish. -/
private theorem polyCoeff_eq_zero {k : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1))
    {m : ℕ} (hm : k + 2 ≤ m) : polyCoeff P Q m = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [polyCoeff]
  rw [sum_eq_zero fun j hj => polySand_eq_zero hP (by have := mem_range.1 hj; omega),
    sum_eq_zero fun j hj => polySand_eq_zero hQ (by have := mem_range.1 hj; omega), add_zero,
    smul_zero]

/-- The coefficient of index `k + 1` vanishes when `Q = 0` for `k = 0`. -/
private theorem polyCoeff_succ_eq_zero {k : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1))
    (hk0 : k = 0 → Q = 0) : polyCoeff P Q (k + 1) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [polyCoeff, hk0 rfl, polySand]
  simp only [polyCoeff]
  rw [sum_eq_zero fun j hj => polySand_eq_zero hP (by have := mem_range.1 hj; omega),
    sum_eq_zero fun j hj => polySand_eq_zero hQ (by have := mem_range.1 hj; omega), add_zero,
    smul_zero]

/-- **The series (5) is a finite sum for polynomial data**:
`CK[P, Q](t, x) = ∑_{m ≤ k+1} tᵐ Aₘ(x)`. -/
private theorem inframonogenicCK_realize_eq_sum {k : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1))
    (t : ℝ) (x : EuclideanPoint n) :
    inframonogenicCK (ℜ P) (ℜ Q) (t, x) =
      ∑ m ∈ range (k + 2), t ^ m • ℜ (polyCoeff P Q m) x := by
  have h : HasSum (fun m => t ^ m • 𝔈 (inframonogenicCKCoeff (ℜ P) (ℜ Q) m x))
      (∑ m ∈ range (k + 2), t ^ m • 𝔈 (inframonogenicCKCoeff (ℜ P) (ℜ Q) m x)) :=
    hasSum_sum_of_ne_finset_zero fun m hm => by
      rw [← realize_polyCoeff, polyCoeff_eq_zero hP hQ (by simpa using hm)]
      simp
  rw [inframonogenicCK_eq_of_hasSum h]
  apply (𝔈).injective
  simp [map_sum, map_smul, realize_polyCoeff]

/-- The terms `x₀ᵐ⁺² Aₘ₊₂` of (3) are the terms of (5), without coordinates. -/
private theorem pow_smul_coeff_add_two (A₀ A₁ : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (t : ℝ) (x : EuclideanPoint n) (m : ℕ) :
    t ^ (m + 2) • inframonogenicCKCoeff A₀ A₁ (m + 2) x =
      -(((-t) ^ (m + 2) / ((m + 2)! : ℝ)) •
        (∑ j ∈ range (m + 1), smoothDiracSandwich (m + 1 - j) (j + 1) A₀ x +
          ∑ j ∈ range (m + 2), smoothDiracSandwich (m + 1 - j) j A₁ x)) := by
  apply (𝔈).injective
  rw [map_smul, pow_smul_inframonogenicCKCoeff_add_two, map_neg, map_smul]

/-- **[MPS09, p. 4, display after "Clearly,"]**: for `P ∈ P(k)` and `Q ∈ P(k − 1)`,

`CK[P, Q](x₀, x) = P(x) + x₀Q(x) − ∑_{n=2}^{k} (−x₀)ⁿ/n! (∑_{j=0}^{n−2} ∂ₓ^{n−j−1}P∂ₓ^{j+1} + ∑_{j=0}^{n−1} ∂ₓ^{n−j−1}Q∂ₓ^j)`,

"since the other terms in the series (5) vanish" (`smoothDiracSandwich_realize_eq_zero`). -/
theorem inframonogenicCK_realize_eq {k : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1))
    (t : ℝ) (x : EuclideanPoint n) :
    inframonogenicCK (ℜ P) (ℜ Q) (t, x) = ℜ P x + t • ℜ Q x -
      ∑ m ∈ Icc 2 k, ((-t) ^ m / (m ! : ℝ)) •
        (∑ j ∈ range (m - 1), smoothDiracSandwich (m - j - 1) (j + 1) (ℜ P) x +
          ∑ j ∈ range m, smoothDiracSandwich (m - j - 1) j (ℜ Q) x) := by
  have key : ∑ m ∈ range k, t ^ (m + 1 + 1) • ℜ (polyCoeff P Q (m + 1 + 1)) x =
      -∑ m ∈ Icc 2 k, ((-t) ^ m / (m ! : ℝ)) •
        (∑ j ∈ range (m - 1), smoothDiracSandwich (m - j - 1) (j + 1) (ℜ P) x +
          ∑ j ∈ range m, smoothDiracSandwich (m - j - 1) j (ℜ Q) x) := by
    cases k with
    | zero => simp
    | succ k =>
      rw [sum_range_succ, polyCoeff_succ_eq_zero hP hQ (by omega), map_zero, Pi.zero_apply,
        smul_zero, add_zero, ← Finset.Ico_add_one_right_eq_Icc, ← sum_neg_distrib,
        show k + 1 + 1 = k + 2 from rfl, show (2 : ℕ) = 0 + 2 from rfl,
        ← Finset.sum_Ico_add', ← Finset.range_eq_Ico]
      refine sum_congr rfl fun m hm => ?_
      rw [realize_polyCoeff, pow_smul_coeff_add_two]
      congr 3
      · refine sum_congr (by congr 1) fun j hj => ?_
        rw [show m + 2 - j - 1 = m + 1 - j by omega]
      · refine sum_congr rfl fun j hj => ?_
        rw [show m + 2 - j - 1 = m + 1 - j by omega]
  rw [inframonogenicCK_realize_eq_sum hP hQ, sum_range_succ', sum_range_succ', key,
    realize_polyCoeff, realize_polyCoeff, inframonogenicCKCoeff_one, inframonogenicCKCoeff_zero]
  simp only [pow_zero, one_smul, zero_add, pow_one]
  abel

/-! ## `CK[P, Q]` is a homogeneous inframonogenic polynomial -/

private theorem timePow_mul_lift_mem {d : ℕ} (m : ℕ) {C : CliffordPolynomial n}
    (hC : C ∈ homogeneousCliffordSubmodule n d) :
    CKPolynomial.tmul 1 (MvPolynomial.X none ^ m) * ckBoundaryLift C ∈
      homogeneousCKSubmodule n (m + d) := by
  obtain ⟨z, rfl⟩ := hC
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
    rw [homogeneousCliffordInclusion_tmul, ckBoundaryLift_tmul, CKPolynomial.tmul,
      CKPolynomial.tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact CKPolynomial.tmul_mem_homogeneous a
      ((MvPolynomial.isHomogeneous_X_pow none m).mul
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp p.2).rename_isHomogeneous)
  | add x y hx hy => rw [map_add, map_add, mul_add]; exact add_mem hx hy

private theorem ckRealize_timePow_mul_lift (m : ℕ) (C : CliffordPolynomial n)
    (p : ℝ × EuclideanPoint n) :
    ckRealize n (CKPolynomial.tmul 1 (MvPolynomial.X none ^ m) * ckBoundaryLift C) p =
      p.1 ^ m • ℜ C p.2 := by
  rw [map_mul, Pi.mul_apply, ckRealize_timePow, ckRealize_ckBoundaryLift, smul_mul_assoc, one_mul]

/-- `∑_{m < N} x₀ᵐ Aₘ` as a CK polynomial, `Aₘ` the coefficients (4). -/
private def ckPolyOf (P Q : CliffordPolynomial n) (N : ℕ) : CKPolynomial n :=
  ∑ m ∈ range N, CKPolynomial.tmul 1 (MvPolynomial.X none ^ m) * ckBoundaryLift (polyCoeff P Q m)

private theorem ckRealize_ckPolyOf {k : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1)) :
    ckRealize n (ckPolyOf P Q (k + 2)) = inframonogenicCK (ℜ P) (ℜ Q) := by
  funext p
  rw [show p = (p.1, p.2) from rfl, inframonogenicCK_realize_eq_sum hP hQ, ckPolyOf, map_sum,
    Finset.sum_apply]
  simp only [ckRealize_timePow_mul_lift]

private theorem ckPolyOf_mem {k : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1))
    (hk0 : k = 0 → Q = 0) : ckPolyOf P Q (k + 2) ∈ homogeneousCKSubmodule n k := by
  rw [ckPolyOf, sum_range_succ, polyCoeff_succ_eq_zero hP hQ hk0, map_zero, mul_zero, add_zero]
  refine sum_mem fun m hm => ?_
  have := timePow_mul_lift_mem m (polyCoeff_mem hP hQ m)
  rwa [show m + (k - m) = k by have := mem_range.1 hm; omega] at this

private theorem diffAt_realize (C : CliffordPolynomial n) (x : EuclideanPoint n) :
    DifferentiableAt ℝ (cliffordCoordinates (ℜ C)) x :=
  (cliffordPolynomialRealize_smooth C).differentiable_cliffordCoordinates x

private theorem cliffordSmoothOn_realize (C : CliffordPolynomial n) (Ω : Set (EuclideanPoint n)) :
    CliffordSmoothOn (ℜ C) Ω :=
  (cliffordPolynomialRealize_smooth C).contDiffOn

private theorem rd_smul' {u : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hu : DifferentiableAt ℝ (cliffordCoordinates u) x) (c : ℝ) :
    smoothRightDirac (fun y => c • u y) x = c • smoothRightDirac u x := by
  simp only [smoothRightDirac, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => c • u y) = fun y =>
      (c • LinearMap.id : EuclideanCliffordAlgebra n →ₗ[ℝ] _) (u y) from rfl,
    smoothPartial_comp_linearMap_apply i _ hu]
  simp

/-- The bracket of the second display of p. 3 vanishes for the polynomial coefficients. -/
private theorem bracket_eq_zero (P Q : CliffordPolynomial n) (m : ℕ) (x : EuclideanPoint n) :
    (((m + 2) * (m + 1) : ℕ) : ℝ) • ℜ (polyCoeff P Q (m + 2)) x +
      ((m + 1 : ℕ) : ℝ) • (smoothDirac (ℜ (polyCoeff P Q (m + 1))) x +
        smoothRightDirac (ℜ (polyCoeff P Q (m + 1))) x) +
      smoothDirac (smoothRightDirac (ℜ (polyCoeff P Q m))) x = 0 := by
  have h := factorial_smul_inframonogenicCKCoeff_recurrence isOpen_univ
    (cliffordSmoothOn_realize P univ) (cliffordSmoothOn_realize Q univ) m (mem_univ x)
  simp only [← realize_polyCoeff] at h
  have hR : ∀ (C : CliffordPolynomial n) (c : ℝ),
      (smoothRightDirac fun y => c • ℜ C y) = fun y => c • smoothRightDirac (ℜ C) y :=
    fun C c => funext fun y => rd_smul' (diffAt_realize C y) c
  have hdR : DifferentiableAt ℝ
      (cliffordCoordinates (smoothRightDirac (ℜ (polyCoeff P Q m)))) x := by
    rw [smoothRightDirac_cliffordPolynomialRealize]
    exact diffAt_realize _ x
  rw [smoothDirac_const_smul_apply (diffAt_realize _ x), rd_smul' (diffAt_realize _ x), hR,
    smoothDirac_const_smul_apply hdR] at h
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  apply smul_right_injective _ hm
  simp only [smul_zero]
  have e : ((m + 2)! : ℝ) = ((m + 2) * (m + 1) : ℕ) * m ! := by
    rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have e' : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * m ! := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [e, e'] at h
  simp only [smul_add, smul_smul]
  rw [mul_comm _ (((m + 2) * (m + 1) : ℕ) : ℝ), mul_comm _ ((m + 1 : ℕ) : ℝ), h]
  simp only [mul_smul, neg_add]
  abel

/-- `CK[P, Q]` as a finite sum of functions. -/
private theorem inframonogenicCK_realize_eq_fun {k : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1)) :
    inframonogenicCK (ℜ P) (ℜ Q) =
      fun q => ∑ m ∈ range (k + 1 + 1), q.1 ^ m • ℜ (polyCoeff P Q m) q.2 :=
  funext fun q => inframonogenicCK_realize_eq_sum hP hQ q.1 q.2

/-- **[MPS09, p. 4]**: for `P ∈ P(k)`, `Q ∈ P(k − 1)`, `CK[P, Q]` is inframonogenic in all of
`ℝ^{m+1}`. -/
theorem ckInframonogenicOn_inframonogenicCK_realize {k : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1)) :
    CKInframonogenicOn (inframonogenicCK (ℜ P) (ℜ Q)) univ := by
  refine ⟨?_, fun p _ => ?_⟩
  · rw [← ckRealize_ckPolyOf hP hQ]
    exact (ckRealize_ckSmooth _).contDiffOn.of_le (by simp)
  · rw [inframonogenicCK_realize_eq_fun hP hQ,
      smoothCKDirac_smoothCKRightDirac_sum_pow_smul isOpen_univ
        (A := fun m => ℜ (polyCoeff P Q m)) (fun m => cliffordSmoothOn_realize _ univ) (k + 1)
        (fun m hm => by rw [polyCoeff_eq_zero hP hQ (by omega), map_zero]) (mem_univ _)]
    exact sum_eq_zero fun m _ => by rw [bracket_eq_zero, smul_zero]

/-- **[MPS09, p. 4]**: "`CK[Pₖ, Pₖ₋₁]` is a homogeneous inframonogenic polynomial of degree `k` in
`ℝ^{m+1}`", for `P ∈ P(k)`, `Q ∈ P(k − 1)` (`Q = 0` for `k = 0`, where `P(−1) = {0}`). -/
theorem inframonogenicCK_realize_mem_homogeneous {k : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1))
    (hk0 : k = 0 → Q = 0) :
    (∃ R ∈ homogeneousCKSubmodule n k, ckRealize n R = inframonogenicCK (ℜ P) (ℜ Q)) ∧
      CKInframonogenicOn (inframonogenicCK (ℜ P) (ℜ Q)) univ :=
  ⟨⟨ckPolyOf P Q (k + 2), ckPolyOf_mem hP hQ hk0, ckRealize_ckPolyOf hP hQ⟩,
    ckInframonogenicOn_inframonogenicCK_realize hP hQ⟩

/-! ## Analyticity of realized polynomials -/

private theorem analyticAt_eval_ckEvalPoint (q : MvPolynomial (Option (Fin n)) ℝ)
    (p : ℝ × EuclideanPoint n) :
    AnalyticAt ℝ (fun r : ℝ × EuclideanPoint n => MvPolynomial.eval (ckEvalPoint r) q) p := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add q r hq hr => exact (hq.add hr).congr (Eventually.of_forall fun x => by simp)
  | mul_X q o hq =>
    have ho : AnalyticAt ℝ (fun r : ℝ × EuclideanPoint n => ckEvalPoint r o) p := by
      cases o with
      | none => exact (ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n)).analyticAt p
      | some i =>
        exact ((ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))).analyticAt p
    exact (hq.mul ho).congr (Eventually.of_forall fun x => by simp)

private theorem analyticAt_ckCoordinates_ckRealize (R : CKPolynomial n) (p : ℝ × EuclideanPoint n) :
    AnalyticAt ℝ (ckCoordinates (ckRealize n R)) p := by
  induction R using TensorProduct.inductionOn with
  | tmul a q =>
    have h : ckCoordinates (ckRealize n (a ⊗ₜ[ℝ] q)) =
        fun r => MvPolynomial.eval (ckEvalPoint r) q • 𝔈 a := by
      funext r
      simp only [ckCoordinates]
      rw [show a ⊗ₜ[ℝ] q = CKPolynomial.tmul a q from rfl, ckRealize_tmul, map_smul]
    rw [h]
    exact (analyticAt_eval_ckEvalPoint q p).smul analyticAt_const
  | add R S hR hS =>
    exact (hR.add hS).congr (Eventually.of_forall fun x => by simp [ckCoordinates])

private theorem analyticOnNhd_realize (C : CliffordPolynomial n) (Ω : Set (EuclideanPoint n)) :
    AnalyticOnNhd ℝ (cliffordCoordinates (ℜ C)) Ω := fun x _ => by
  have h : cliffordCoordinates (ℜ C) =
      fun y => ckCoordinates (ckRealize n (ckBoundaryLift C)) ((0 : ℝ), y) := by
    funext y
    simp [ckCoordinates, ckRealize_ckBoundaryLift, cliffordCoordinates_apply]
  rw [h]
  exact (analyticAt_ckCoordinates_ckRealize _ _).comp (analyticAt_const.prod analyticAt_id)

/-- **[MPS09, p. 4, (2)]** for polynomial data: `∂₀CK[P, Q](0, x) = Q(x)`, every `x ∈ ℝᵐ`. -/
theorem smoothCKTimeDerivative_inframonogenicCK_realize (P Q : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    smoothCKTimeDerivative (inframonogenicCK (ℜ P) (ℜ Q)) ((0 : ℝ), x) = ℜ Q x :=
  (inframonogenicCK_theorem isOpen_univ (analyticOnNhd_realize P univ)
    (analyticOnNhd_realize Q univ)).choose_spec.2.2.2.2.1 x (mem_univ x)

/-! ## The converse -/

private theorem eval_smul_of_isHomogeneous' {σ : Type*} {q : MvPolynomial σ ℝ} {d : ℕ}
    (hq : q.IsHomogeneous d) (c : ℝ) (z : σ → ℝ) :
    MvPolynomial.eval (c • z) q = c ^ d * MvPolynomial.eval z q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : d = ∑ i ∈ s.support, s i := hq.degree_eq_sum_deg_support hs
  have hprod : ∏ i ∈ s.support, (c • z) i ^ s i =
      c ^ (∑ i ∈ s.support, s i) * ∏ i ∈ s.support, z i ^ s i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hprod, ← hdeg]
  ring

/-- A realized homogeneous CK polynomial of degree `d` is homogeneous of degree `d`. -/
private theorem ckRealize_smul_of_mem {d : ℕ} {R : CKPolynomial n}
    (hR : R ∈ homogeneousCKSubmodule n d) (c : ℝ) (p : ℝ × EuclideanPoint n) :
    ckRealize n R (c • p) = c ^ d • ckRealize n R p := by
  obtain ⟨z, rfl⟩ := hR
  induction z using TensorProduct.inductionOn with
  | tmul a q =>
    rw [homogeneousCKInclusion_tmul, ckRealize_tmul, ckRealize_tmul,
      show ckEvalPoint (c • p) = c • ckEvalPoint p from funext fun o => by cases o <;> rfl,
      eval_smul_of_isHomogeneous' ((MvPolynomial.mem_homogeneousSubmodule _ _).mp q.2), mul_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, smul_add]

private theorem ckTimeDerivative_eq_zero_of_mem_zero {R : CKPolynomial n}
    (hR : R ∈ homogeneousCKSubmodule n 0) : ckTimeDerivative R = 0 := by
  obtain ⟨z, rfl⟩ := hR
  induction z using TensorProduct.inductionOn with
  | tmul a q =>
    have hq := (MvPolynomial.mem_homogeneousSubmodule _ _).mp q.2
    rw [homogeneousCKInclusion_tmul, ckTimeDerivative, ckPartialDerivative_tmul,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hq.totalDegree_le),
      MvPolynomial.pderiv_C]
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- **Uniqueness**: two homogeneous inframonogenic polynomials of degree `k` on `ℝ^{m+1}` with the
same data `F(0, ·)`, `∂₀F(0, ·)` coincide. -/
private theorem eq_of_ckInframonogenicOn {k : ℕ} {R R' : CKPolynomial n}
    (hR : R ∈ homogeneousCKSubmodule n k) (hR' : R' ∈ homogeneousCKSubmodule n k)
    (hi : CKInframonogenicOn (ckRealize n R) univ) (hi' : CKInframonogenicOn (ckRealize n R') univ)
    (h0 : ∀ x, ckRealize n R ((0 : ℝ), x) = ckRealize n R' ((0 : ℝ), x))
    (h1 : ∀ x, smoothCKTimeDerivative (ckRealize n R) ((0 : ℝ), x) =
      smoothCKTimeDerivative (ckRealize n R') ((0 : ℝ), x)) : R = R' := by
  set P := ckBoundaryEval R
  set Q := ckBoundaryEval (ckTimeDerivative R)
  have hs : ∀ S : CKPolynomial n, ContDiffOn ℝ ∞ (ckCoordinates (ckRealize n S)) univ :=
    fun S => (ckRealize_ckSmooth S).contDiffOn
  have hd : ∀ (S : CKPolynomial n) p, DifferentiableAt ℝ (ckCoordinates (ckRealize n S)) p :=
    fun S p => (ckRealize_ckSmooth S).differentiable (by simp) p
  have hT : ∀ (S : CKPolynomial n), CKInframonogenicOn (ckRealize n S) univ →
      (∀ x, ckRealize n S ((0 : ℝ), x) = ℜ P x) →
      (∀ x, smoothCKTimeDerivative (ckRealize n S) ((0 : ℝ), x) = ℜ Q x) →
      ∀ j x, (directionalDeriv ((1 : ℝ), (0 : EuclideanPoint n)))^[j]
        (ckCoordinates (ckRealize n S)) ((0 : ℝ), x) =
          (j ! : ℝ) • 𝔈 (inframonogenicCKCoeff (ℜ P) (ℜ Q) j x) := fun S hiS h0S h1S j x =>
    iterate_directionalDeriv_zero_fst_eq isOpen_univ (hs S)
      ((ckInframonogenicOn_iff isOpen_univ (hs S)).1 hiS) isOpen_univ
      (cliffordSmoothOn_realize P univ) (cliffordSmoothOn_realize Q univ) (fun _ _ => mem_univ _)
      (fun x _ => by simp only [ckCoordinates, h0S])
      (fun x _ => by rw [← coord_smoothCKTimeDerivative (hd S _), h1S]) j (mem_univ x)
  have hP0 : ∀ x, ckRealize n R ((0 : ℝ), x) = ℜ P x := fun x => ckRealize_zero_fst R x
  have hQ0 : ∀ x, smoothCKTimeDerivative (ckRealize n R) ((0 : ℝ), x) = ℜ Q x := fun x => by
    rw [smoothCKTimeDerivative_ckRealize, ckRealize_zero_fst]
  have hTR := hT R hi hP0 hQ0
  have hTR' := hT R' hi' (fun x => (h0 x).symm.trans (hP0 x)) (fun x => (h1 x).symm.trans (hQ0 x))
  -- equality on a box around the origin
  obtain ⟨r₁, hr₁, hΦ⟩ := exists_hasSum_iterate_directionalDeriv
    (analyticAt_ckCoordinates_ckRealize R ((0 : ℝ), (0 : EuclideanPoint n)))
  obtain ⟨r₂, hr₂, hΨ⟩ := exists_hasSum_iterate_directionalDeriv
    (analyticAt_ckCoordinates_ckRealize R' ((0 : ℝ), (0 : EuclideanPoint n)))
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hbox : ∀ p : ℝ × EuclideanPoint n, |p.1| < r → ‖p.2‖ < r →
      ckRealize n R p = ckRealize n R' p := fun p ht hx => by
    have h1' := (hΦ p.2 (by simpa using hx.trans_le (min_le_left _ _)) p.1
      (ht.trans_le (min_le_left _ _))).1
    have h2' := (hΨ p.2 (by simpa using hx.trans_le (min_le_right _ _)) p.1
      (ht.trans_le (min_le_right _ _))).1
    simp only [hTR, hTR'] at h1' h2'
    exact (𝔈).injective (h1'.unique h2')
  apply ckRealize_injective n
  funext p
  set c : ℝ := r / (2 * (|p.1| + ‖p.2‖ + 1))
  have hden : 0 < 2 * (|p.1| + ‖p.2‖ + 1) := by positivity
  have hc : 0 < c := div_pos hr hden
  have hlt : ∀ a : ℝ, 0 ≤ a → a ≤ |p.1| + ‖p.2‖ → c * a < r := fun a ha hab => by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  have hcp := hbox (c • p)
    (by rw [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos hc];
        exact hlt _ (abs_nonneg _) (by linarith [norm_nonneg p.2]))
    (by rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hc.le];
        exact hlt _ (norm_nonneg _) (by linarith [abs_nonneg p.1]))
  rw [ckRealize_smul_of_mem hR, ckRealize_smul_of_mem hR'] at hcp
  exact smul_right_injective _ (pow_ne_zero k hc.ne') hcp

/-- **[MPS09, pp. 4–5, "Conversely"]**: if `F = Pₖ` is a homogeneous inframonogenic polynomial of
degree `k` in `ℝ^{m+1}`, then `F(0, ·) ∈ P(k)`, `∂₀F(0, ·) ∈ P(k − 1)` (`= 0` for `k = 0`), and
`CK[F(0, ·), ∂₀F(0, ·)] = F`. -/
theorem inframonogenicCK_zero_fst_of_mem_homogeneous {k : ℕ} {R : CKPolynomial n}
    (hR : R ∈ homogeneousCKSubmodule n k) (hi : CKInframonogenicOn (ckRealize n R) univ) :
    (∃ P ∈ homogeneousCliffordSubmodule n k, ℜ P = fun x => ckRealize n R ((0 : ℝ), x)) ∧
      (∃ Q ∈ homogeneousCliffordSubmodule n (k - 1), (k = 0 → Q = 0) ∧
        ℜ Q = fun x => smoothCKTimeDerivative (ckRealize n R) ((0 : ℝ), x)) ∧
      inframonogenicCK (fun x => ckRealize n R ((0 : ℝ), x))
        (fun x => smoothCKTimeDerivative (ckRealize n R) ((0 : ℝ), x)) = ckRealize n R := by
  set P := ckBoundaryEval R
  set Q := ckBoundaryEval (ckTimeDerivative R)
  have hP : P ∈ homogeneousCliffordSubmodule n k := ckBoundaryEval_mem_homogeneous hR
  have hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1) :=
    ckBoundaryEval_mem_homogeneous (ckPartialDerivative_mem_homogeneous none hR)
  have hk0 : k = 0 → Q = 0 := fun hk => by
    subst hk
    simp only [Q, ckTimeDerivative_eq_zero_of_mem_zero hR, map_zero]
  have hPe : ℜ P = fun x => ckRealize n R ((0 : ℝ), x) :=
    funext fun x => (ckRealize_zero_fst R x).symm
  have hQe : ℜ Q = fun x => smoothCKTimeDerivative (ckRealize n R) ((0 : ℝ), x) :=
    funext fun x => by rw [smoothCKTimeDerivative_ckRealize, ckRealize_zero_fst]
  refine ⟨⟨P, hP, hPe⟩, ⟨Q, hQ, hk0, hQe⟩, ?_⟩
  rw [← hPe, ← hQe, ← ckRealize_ckPolyOf hP hQ]
  congr 1
  refine eq_of_ckInframonogenicOn (ckPolyOf_mem hP hQ hk0) hR ?_ hi (fun x => ?_) (fun x => ?_)
  · rw [ckRealize_ckPolyOf hP hQ]; exact ckInframonogenicOn_inframonogenicCK_realize hP hQ
  · rw [ckRealize_ckPolyOf hP hQ, inframonogenicCK_zero_fst, hPe]
  · rw [ckRealize_ckPolyOf hP hQ, smoothCKTimeDerivative_inframonogenicCK_realize, hQe]

/-! ## The bijection `P(k) × P(k − 1) → I(k)` -/

/-- **[MPS09, p. 5]**: `I(k)`, the homogeneous inframonogenic polynomials of degree `k` in
`ℝ^{m+1}`: realizations of homogeneous CK polynomials of degree `k`, inframonogenic in `ℝ^{m+1}`. -/
def ckInframonogenicHomogeneous (n k : ℕ) :
    Set (ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :=
  {F | (∃ R ∈ homogeneousCKSubmodule n k, ckRealize n R = F) ∧ CKInframonogenicOn F univ}

/-- [MPS09, p. 5]: `P(k − 1)`, with `P(−1) = {0}`. -/
def homogeneousCliffordPred (n k : ℕ) :
    Submodule (EuclideanCliffordAlgebra n) (CliffordPolynomial n) :=
  if k = 0 then ⊥ else homogeneousCliffordSubmodule n (k - 1)

/-- [MPS09, p. 5]: `Q ∈ P(k − 1)` iff `Q` is homogeneous of degree `k − 1`, and `Q = 0` for
`k = 0`. -/
theorem mem_homogeneousCliffordPred {k : ℕ} {Q : CliffordPolynomial n} :
    Q ∈ homogeneousCliffordPred n k ↔
      Q ∈ homogeneousCliffordSubmodule n (k - 1) ∧ (k = 0 → Q = 0) := by
  unfold homogeneousCliffordPred
  split_ifs with hk
  · subst hk
    simp only [Submodule.mem_bot, forall_const]
    exact ⟨fun h => ⟨h ▸ zero_mem _, h⟩, fun h => h.2⟩
  · simp [hk]

/-- [MPS09, p. 5]: `CK[·, ·] : P(k) × P(k − 1) → I(k)`. -/
def inframonogenicCKHomogeneous (n k : ℕ) :
    homogeneousCliffordSubmodule n k × homogeneousCliffordPred n k →
      ckInframonogenicHomogeneous n k :=
  fun PQ => ⟨inframonogenicCK (cliffordPolynomialRealize n PQ.1) (cliffordPolynomialRealize n PQ.2),
    inframonogenicCK_realize_mem_homogeneous PQ.1.2 (mem_homogeneousCliffordPred.1 PQ.2.2).1
      (mem_homogeneousCliffordPred.1 PQ.2.2).2⟩

/-- **[MPS09, p. 5]**: "`CK[., .]` establishes a bijection between `P(k) × P(k − 1)` and
`I(k)`". -/
theorem inframonogenicCKHomogeneous_bijective (k : ℕ) :
    Function.Bijective (inframonogenicCKHomogeneous n k) := by
  refine ⟨fun PQ PQ' h => ?_, fun F => ?_⟩
  · have h' := congrArg Subtype.val h
    simp only [inframonogenicCKHomogeneous] at h'
    have h0 : ℜ PQ.1 = ℜ PQ'.1 := funext fun x => by
      rw [← inframonogenicCK_zero_fst (A₀ := ℜ PQ.1) (A₁ := ℜ PQ.2) x, h',
        inframonogenicCK_zero_fst]
    have h1 : ℜ PQ.2 = ℜ PQ'.2 := funext fun x => by
      rw [← smoothCKTimeDerivative_inframonogenicCK_realize PQ.1, h',
        smoothCKTimeDerivative_inframonogenicCK_realize]
    exact Prod.ext (Subtype.ext (cliffordPolynomialRealize_injective n h0))
      (Subtype.ext (cliffordPolynomialRealize_injective n h1))
  · obtain ⟨⟨R, hR, hRF⟩, hi⟩ := F.2
    rw [← hRF] at hi
    obtain ⟨⟨P, hP, hPe⟩, ⟨Q, hQ, hk0, hQe⟩, hCK⟩ :=
      inframonogenicCK_zero_fst_of_mem_homogeneous hR hi
    refine ⟨(⟨P, hP⟩, ⟨Q, mem_homogeneousCliffordPred.2 ⟨hQ, hk0⟩⟩), Subtype.ext ?_⟩
    simp only [inframonogenicCKHomogeneous]
    rw [hPe, hQe, hCK, hRF]

/-! ## Linearity, and the plane waves `⟨x, u⟩ᵏ e_A` -/

private theorem coe_polynomialDiracLinearMap :
    ⇑(polynomialDiracLinearMap (n := n)) = polynomialDirac :=
  funext polynomialDiracLinearMap_apply

private theorem coe_polynomialRightDiracLinearMap :
    ⇑(polynomialRightDiracLinearMap (n := n)) = polynomialRightDirac :=
  funext polynomialRightDiracLinearMap_apply

private theorem polySand_eq (i j : ℕ) (P : CliffordPolynomial n) :
    polySand i j P = (polynomialDiracLinearMap ^ i * polynomialRightDiracLinearMap ^ j :
      Module.End ℝ (CliffordPolynomial n)) P := by
  rw [mul_apply_eq_comp, pow_apply_eq_iterate, pow_apply_eq_iterate,
    coe_polynomialDiracLinearMap, coe_polynomialRightDiracLinearMap, polySand]

private theorem polySand_add_smul (i j : ℕ) (P P' : CliffordPolynomial n) (c : ℝ) :
    polySand i j (P + c • P') = polySand i j P + c • polySand i j P' := by
  simp only [polySand_eq, map_add, map_smul]

private theorem polyCoeff_add_smul (P P' Q Q' : CliffordPolynomial n) (c : ℝ) (m : ℕ) :
    polyCoeff (P + c • P') (Q + c • Q') m = polyCoeff P Q m + c • polyCoeff P' Q' m := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [polyCoeff, polySand_add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    module

/-- **`CK` is linear in the data** on `P(k) × P(k − 1)` [MPS09, p. 5, used in "it suffices to
calculate"]: `CK[P + cP', Q + cQ'] = CK[P, Q] + c CK[P', Q']`. -/
theorem inframonogenicCK_realize_add_smul {k : ℕ} {P P' Q Q' : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hP' : P' ∈ homogeneousCliffordSubmodule n k)
    (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1))
    (hQ' : Q' ∈ homogeneousCliffordSubmodule n (k - 1)) (c : ℝ) :
    inframonogenicCK (ℜ (P + c • P')) (ℜ (Q + c • Q')) =
      inframonogenicCK (ℜ P) (ℜ Q) + c • inframonogenicCK (ℜ P') (ℜ Q') := by
  funext p
  rw [Pi.add_apply, Pi.smul_apply, show p = (p.1, p.2) from rfl,
    inframonogenicCK_realize_eq_sum (add_mem hP (Submodule.smul_of_tower_mem _ c hP'))
      (add_mem hQ (Submodule.smul_of_tower_mem _ c hQ')),
    inframonogenicCK_realize_eq_sum hP hQ, inframonogenicCK_realize_eq_sum hP' hQ',
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [polyCoeff_add_smul, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_add,
    smul_comm c]

/-- [MPS09, p. 5]: the plane wave `⟨x, u⟩ᵏ a` as a Clifford polynomial, `⟨x, u⟩ = ∑ⱼ uⱼxⱼ`. -/
def planeWavePolynomial (u : EuclideanPoint n) (k : ℕ) (a : EuclideanCliffordAlgebra n) :
    CliffordPolynomial n :=
  CliffordPolynomial.tmul a ((∑ i, u i • MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k)

/-- **[MPS09, p. 5]**: `⟨x, u⟩ᵏ a ∈ P(k)`. -/
theorem planeWavePolynomial_mem_homogeneous (u : EuclideanPoint n) (k : ℕ)
    (a : EuclideanCliffordAlgebra n) :
    planeWavePolynomial u k a ∈ homogeneousCliffordSubmodule n k :=
  CliffordPolynomial.tmul_mem_homogeneous a (isHomogeneous_sum_smul_X_pow u k)

/-- **[MPS09, p. 5]**: `planeWavePolynomial u k a` realizes to `x ↦ ⟨x, u⟩ᵏ a`. -/
theorem cliffordPolynomialRealize_planeWavePolynomial (u : EuclideanPoint n) (k : ℕ)
    (a : EuclideanCliffordAlgebra n) :
    ℜ (planeWavePolynomial u k a) = fun x => (x ⬝ᵥ u) ^ k • a := by
  funext x
  simp only [planeWavePolynomial, cliffordPolynomialRealize_tmul, map_pow, map_sum, dotProduct]
  congr 2
  exact sum_congr rfl fun i _ => by simp [mul_comm]

/-- **[MPS09, p. 5]**: the plane waves `⟨x, u⟩ᵏ e_A`, `u ∈ ℝᵐ`, `A ⊆ {1, …, m}`, span `P(k)` over
`ℝ`. -/
theorem mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave (k : ℕ)
    (P : CliffordPolynomial n) :
    P ∈ homogeneousCliffordSubmodule n k ↔ P ∈ Submodule.span ℝ
      (Set.range fun uA : EuclideanPoint n × Finset (Fin n) =>
        planeWavePolynomial uA.1 k (euclideanCliffordBasis n uA.2)) := by
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · obtain ⟨z, rfl⟩ := hP
    induction z using TensorProduct.inductionOn with
    | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul, ← (euclideanCliffordBasis n).sum_repr a,
        CliffordPolynomial.tmul, TensorProduct.sum_tmul]
      refine Submodule.sum_mem _ fun A _ => ?_
      rw [← TensorProduct.smul_tmul']
      refine Submodule.smul_mem _ _ ?_
      have hp : p.1 ∈ Submodule.span ℝ (Set.range fun t : Fin n → ℝ =>
          (∑ i, t i • MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k) := by
        rw [span_sum_smul_X_pow_eq_homogeneousSubmodule]; exact p.2
      have h := Submodule.mem_map_of_mem
        (f := TensorProduct.mk ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ)
          (euclideanCliffordBasis n A)) hp
      rw [Submodule.map_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨(t, A), rfl⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · have hle : Submodule.span ℝ (Set.range fun uA : EuclideanPoint n × Finset (Fin n) =>
        planeWavePolynomial uA.1 k (euclideanCliffordBasis n uA.2)) ≤
          (homogeneousCliffordSubmodule n k).restrictScalars ℝ :=
      Submodule.span_le.2 fun _ ⟨uA, h⟩ => h ▸ planeWavePolynomial_mem_homogeneous _ _ _
    exact hle hP

private theorem inframonogenicCK_zero_zero :
    inframonogenicCK (ℜ (0 : CliffordPolynomial n)) (ℜ 0) = 0 := by
  have h := inframonogenicCK_realize_add_smul (k := 0) (zero_mem _) (zero_mem _) (zero_mem _)
    (zero_mem _) (1 : ℝ) (P := (0 : CliffordPolynomial n)) (Q := 0)
  rw [smul_zero, add_zero, one_smul] at h
  simpa using h.symm

private theorem inframonogenicCK_realize_add_left {k : ℕ} {P P' : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hP' : P' ∈ homogeneousCliffordSubmodule n k) :
    inframonogenicCK (ℜ (P + P')) (ℜ 0) =
      inframonogenicCK (ℜ P) (ℜ 0) + inframonogenicCK (ℜ P') (ℜ 0) := by
  simpa using inframonogenicCK_realize_add_smul hP hP' (zero_mem (homogeneousCliffordSubmodule n
    (k - 1))) (zero_mem _) (1 : ℝ)

private theorem inframonogenicCK_realize_smul_left {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (c : ℝ) :
    inframonogenicCK (ℜ (c • P)) (ℜ 0) = c • inframonogenicCK (ℜ P) (ℜ 0) := by
  have h := inframonogenicCK_realize_add_smul (zero_mem _) hP
    (zero_mem (homogeneousCliffordSubmodule n (k - 1))) (zero_mem _) c
  rw [zero_add, smul_zero, zero_add, inframonogenicCK_zero_zero, zero_add] at h
  exact h

private theorem inframonogenicCK_realize_add_right {k : ℕ} {Q Q' : CliffordPolynomial n}
    (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1))
    (hQ' : Q' ∈ homogeneousCliffordSubmodule n (k - 1)) :
    inframonogenicCK (ℜ 0) (ℜ (Q + Q')) =
      inframonogenicCK (ℜ 0) (ℜ Q) + inframonogenicCK (ℜ 0) (ℜ Q') := by
  simpa using inframonogenicCK_realize_add_smul (zero_mem (homogeneousCliffordSubmodule n k))
    (zero_mem _) hQ hQ' (1 : ℝ)

private theorem inframonogenicCK_realize_smul_right {k : ℕ} {Q : CliffordPolynomial n}
    (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1)) (c : ℝ) :
    inframonogenicCK (ℜ 0) (ℜ (c • Q)) = c • inframonogenicCK (ℜ 0) (ℜ Q) := by
  have h := inframonogenicCK_realize_add_smul (zero_mem (homogeneousCliffordSubmodule n k))
    (zero_mem _) (zero_mem _) hQ c
  rw [zero_add, smul_zero, zero_add, inframonogenicCK_zero_zero, zero_add] at h
  exact h

/-- **[MPS09, p. 5]**: "in order to characterize `I(k)`, it suffices to calculate
`CK[⟨x, u⟩ᵏ e_A, 0]` and `CK[0, ⟨x, u⟩ᵏ⁻¹ e_A]` with `u ∈ ℝᵐ`": for `P ∈ P(k)`, `Q ∈ P(k − 1)`,
`CK[P, Q]` is a real linear combination of these (`inframonogenicCK_realize_add_smul`,
`mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave`). -/
theorem inframonogenicCK_realize_mem_span_planeWave {k : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n (k - 1)) :
    inframonogenicCK (ℜ P) (ℜ Q) ∈ Submodule.span ℝ
      (Set.range (fun uA : EuclideanPoint n × Finset (Fin n) =>
          inframonogenicCK (fun x => (x ⬝ᵥ uA.1) ^ k • euclideanCliffordBasis n uA.2) 0) ∪
        Set.range (fun uA : EuclideanPoint n × Finset (Fin n) =>
          inframonogenicCK 0
            (fun x => (x ⬝ᵥ uA.1) ^ (k - 1) • euclideanCliffordBasis n uA.2))) := by
  set S := Set.range (fun uA : EuclideanPoint n × Finset (Fin n) =>
      inframonogenicCK (fun x => (x ⬝ᵥ uA.1) ^ k • euclideanCliffordBasis n uA.2) 0) ∪
    Set.range (fun uA : EuclideanPoint n × Finset (Fin n) =>
      inframonogenicCK 0 (fun x => (x ⬝ᵥ uA.1) ^ (k - 1) • euclideanCliffordBasis n uA.2))
  have hsplit : inframonogenicCK (ℜ P) (ℜ Q) =
      inframonogenicCK (ℜ P) (ℜ 0) + inframonogenicCK (ℜ 0) (ℜ Q) := by
    simpa using inframonogenicCK_realize_add_smul hP (zero_mem _) (zero_mem _) hQ (1 : ℝ)
  have hL : ∀ P ∈ homogeneousCliffordSubmodule n k,
      inframonogenicCK (ℜ P) (ℜ 0) ∈ Submodule.span ℝ S := fun P hP => by
    have hP' := (mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave k P).1 hP
    induction hP' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨uA, rfl⟩ := hx
      rw [cliffordPolynomialRealize_planeWavePolynomial, map_zero]
      exact Submodule.subset_span (Or.inl ⟨uA, rfl⟩)
    | zero => rw [inframonogenicCK_zero_zero]; exact zero_mem _
    | add x y hx hy ihx ihy =>
      have hx' := (mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave k x).2 hx
      have hy' := (mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave k y).2 hy
      rw [inframonogenicCK_realize_add_left hx' hy']
      exact add_mem (ihx hx') (ihy hy')
    | smul c x hx ih =>
      have hx' := (mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave k x).2 hx
      rw [inframonogenicCK_realize_smul_left hx']
      exact Submodule.smul_mem _ c (ih hx')
  have hR : ∀ Q ∈ homogeneousCliffordSubmodule n (k - 1),
      inframonogenicCK (ℜ 0) (ℜ Q) ∈ Submodule.span ℝ S := fun Q hQ => by
    have hQ' := (mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave (k - 1) Q).1 hQ
    induction hQ' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨uA, rfl⟩ := hx
      rw [cliffordPolynomialRealize_planeWavePolynomial, map_zero]
      exact Submodule.subset_span (Or.inr ⟨uA, rfl⟩)
    | zero => rw [inframonogenicCK_zero_zero]; exact zero_mem _
    | add x y hx hy ihx ihy =>
      have hx' := (mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave (k - 1) x).2 hx
      have hy' := (mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave (k - 1) y).2 hy
      rw [inframonogenicCK_realize_add_right (k := k) hx' hy']
      exact add_mem (ihx hx') (ihy hy')
    | smul c x hx ih =>
      have hx' := (mem_homogeneousCliffordSubmodule_iff_mem_span_planeWave (k - 1) x).2 hx
      rw [inframonogenicCK_realize_smul_right (k := k) hx']
      exact Submodule.smul_mem _ c (ih hx')
  rw [hsplit]
  exact add_mem (hL P hP) (hR Q hQ)

/-! ## The plane-wave displays of p. 5 -/

local notation "ιᵤ" u:max => CliffordAlgebra.ι (euclideanQuadraticForm n) u

private theorem pderiv_pow_lin (u : EuclideanPoint n) (i : Fin n) (m : ℕ) :
    MvPolynomial.pderiv i ((∑ j, u j • MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ m) =
      ((m : ℝ) * u i) • (∑ j, u j • MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ (m - 1) := by
  rw [Derivation.leibniz_pow]
  have h : MvPolynomial.pderiv i (∑ j, u j • MvPolynomial.X j : MvPolynomial (Fin n) ℝ) =
      u i • 1 := by
    simp [MvPolynomial.pderiv_X, Pi.single_apply]
  rw [h, smul_eq_mul, mul_smul_comm, mul_one, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

private theorem polynomialDirac_planeWave (u : EuclideanPoint n) (m : ℕ)
    (b : EuclideanCliffordAlgebra n) :
    polynomialDirac (planeWavePolynomial u m b) =
      (m : ℝ) • planeWavePolynomial u (m - 1) (ιᵤ u * b) := by
  rw [polynomialDirac_eq_sum, planeWavePolynomial, planeWavePolynomial, ι_eq_sum_smul_generator u,
    Finset.sum_mul, CliffordPolynomial.tmul, CliffordPolynomial.tmul, TensorProduct.sum_tmul,
    Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [polynomialPartialDerivative_tmul, pderiv_pow_lin, CliffordPolynomial.tmul]
  simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', mul_smul_comm, smul_mul_assoc,
    smul_smul, smul_eq_mul]

private theorem polynomialRightDirac_planeWave (u : EuclideanPoint n) (m : ℕ)
    (b : EuclideanCliffordAlgebra n) :
    polynomialRightDirac (planeWavePolynomial u m b) =
      (m : ℝ) • planeWavePolynomial u (m - 1) (b * ιᵤ u) := by
  rw [polynomialRightDirac_eq_sum, planeWavePolynomial, planeWavePolynomial,
    ι_eq_sum_smul_generator u, Finset.mul_sum, CliffordPolynomial.tmul, CliffordPolynomial.tmul,
    TensorProduct.sum_tmul, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [polynomialPartialDerivative_tmul, pderiv_pow_lin, CliffordPolynomial.tmul,
    TensorProduct.tmul_smul, map_smul, polynomialRightMul_tmul]
  simp only [TensorProduct.smul_tmul', mul_smul_comm, smul_smul]

private theorem iterate_polynomialDirac_smul (i : ℕ) (c : ℝ) (P : CliffordPolynomial n) :
    polynomialDirac^[i] (c • P) = c • polynomialDirac^[i] P := by
  rw [← coe_polynomialDiracLinearMap, ← pow_apply_eq_iterate, ← pow_apply_eq_iterate, map_smul]

private theorem iterate_polynomialDirac_planeWave (u : EuclideanPoint n) (m : ℕ)
    (b : EuclideanCliffordAlgebra n) (i : ℕ) :
    polynomialDirac^[i] (planeWavePolynomial u m b) =
      (m.descFactorial i : ℝ) • planeWavePolynomial u (m - i) (ιᵤ u ^ i * b) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, ← polynomialDiracLinearMap_apply, map_smul,
      polynomialDiracLinearMap_apply, polynomialDirac_planeWave, smul_smul]
    congr 1
    · rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    · rw [← mul_assoc, ← pow_succ', show m - i - 1 = m - (i + 1) by omega]

private theorem iterate_polynomialRightDirac_planeWave (u : EuclideanPoint n) (m : ℕ)
    (b : EuclideanCliffordAlgebra n) (j : ℕ) :
    polynomialRightDirac^[j] (planeWavePolynomial u m b) =
      (m.descFactorial j : ℝ) • planeWavePolynomial u (m - j) (b * ιᵤ u ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ← polynomialRightDiracLinearMap_apply, map_smul,
      polynomialRightDiracLinearMap_apply, polynomialRightDirac_planeWave, smul_smul]
    congr 1
    · rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    · rw [mul_assoc, ← pow_succ, show m - j - 1 = m - (j + 1) by omega]

private theorem polySand_planeWave (u : EuclideanPoint n) (k : ℕ) (a : EuclideanCliffordAlgebra n)
    (i j : ℕ) :
    polySand i j (planeWavePolynomial u k a) =
      (k.descFactorial (i + j) : ℝ) •
        planeWavePolynomial u (k - (i + j)) (ιᵤ u ^ i * a * ιᵤ u ^ j) := by
  have hd : (k - j).descFactorial i * k.descFactorial j = k.descFactorial (i + j) := by
    simpa using Nat.descFactorial_mul_descFactorial (n := k) (Nat.le_add_left j i)
  rw [polySand, iterate_polynomialRightDirac_planeWave, iterate_polynomialDirac_smul,
    iterate_polynomialDirac_planeWave, smul_smul, ← hd, Nat.cast_mul, mul_comm, mul_assoc,
    Nat.sub_sub, add_comm j i]

private theorem smoothDiracSandwich_zero' (i j : ℕ) :
    smoothDiracSandwich i j (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = 0 := by
  have h := smoothDiracSandwich_realize i j (0 : CliffordPolynomial n)
  rwa [map_zero, polySand_eq, map_zero, map_zero] at h

/-- **The sandwich of a plane wave** [MPS09, p. 5, the computation behind the two displays]:
`∂ₓⁱ(⟨x, u⟩ᵏ a)∂ₓʲ = k!/(k − i − j)! ⟨x, u⟩^{k−i−j} uⁱ a uʲ` (`k!/(k − i − j)! = 0` for
`i + j > k`, as `Nat.descFactorial`), `u` read as the vector `ι u`. -/
theorem smoothDiracSandwich_planeWave (u : EuclideanPoint n) (k : ℕ)
    (a : EuclideanCliffordAlgebra n) (i j : ℕ) (x : EuclideanPoint n) :
    smoothDiracSandwich i j (fun y => (y ⬝ᵥ u) ^ k • a) x =
      ((k.descFactorial (i + j) : ℝ) * (x ⬝ᵥ u) ^ (k - (i + j))) •
        (ιᵤ u ^ i * a * ιᵤ u ^ j) := by
  rw [← cliffordPolynomialRealize_planeWavePolynomial, smoothDiracSandwich_realize,
    polySand_planeWave, map_smul, Pi.smul_apply, cliffordPolynomialRealize_planeWavePolynomial,
    smul_smul]

/-- **[MPS09, p. 5, first display]**: `CK[⟨x, u⟩ᵏ a, 0](x₀, x) = ⟨x, u⟩ᵏ a −
∑_{n=2}^{k} (k choose n) (−x₀)ⁿ ⟨x, u⟩^{k−n} ∑_{j=0}^{n−2} u^{n−j−1} a u^{j+1}`, for every
`a ∈ Cl_{0,m}` (the source's `a = e_A`). -/
theorem inframonogenicCK_planeWave_zero (u : EuclideanPoint n) (k : ℕ)
    (a : EuclideanCliffordAlgebra n) (t : ℝ) (x : EuclideanPoint n) :
    inframonogenicCK (fun y => (y ⬝ᵥ u) ^ k • a) 0 (t, x) = (x ⬝ᵥ u) ^ k • a -
      ∑ m ∈ Icc 2 k, ((k.choose m : ℝ) * (-t) ^ m * (x ⬝ᵥ u) ^ (k - m)) •
        ∑ j ∈ range (m - 1), ιᵤ u ^ (m - j - 1) * a * ιᵤ u ^ (j + 1) := by
  have h := inframonogenicCK_realize_eq (planeWavePolynomial_mem_homogeneous u k a)
    (zero_mem (homogeneousCliffordSubmodule n (k - 1))) t x
  rw [cliffordPolynomialRealize_planeWavePolynomial, map_zero] at h
  rw [h]
  simp only [Pi.zero_apply, smul_zero, add_zero]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [sum_eq_zero (s := range m) fun j _ => by rw [smoothDiracSandwich_zero', Pi.zero_apply],
    add_zero,
    Finset.smul_sum, Finset.smul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [smoothDiracSandwich_planeWave, smul_smul, show m - j - 1 + (j + 1) = m by omega]
  congr 1
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  have : (m ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **[MPS09, p. 5, second display]**: for `k ≥ 1`, `CK[0, ⟨x, u⟩ᵏ⁻¹ a](x₀, x) = x₀⟨x, u⟩ᵏ⁻¹ a −
(1/k) ∑_{n=2}^{k} (k choose n) (−x₀)ⁿ ⟨x, u⟩^{k−n} ∑_{j=0}^{n−1} u^{n−j−1} a u^j`, for every
`a ∈ Cl_{0,m}` (the source's `a = e_A`). -/
theorem inframonogenicCK_zero_planeWave (u : EuclideanPoint n) {k : ℕ} (hk : 1 ≤ k)
    (a : EuclideanCliffordAlgebra n) (t : ℝ) (x : EuclideanPoint n) :
    inframonogenicCK 0 (fun y => (y ⬝ᵥ u) ^ (k - 1) • a) (t, x) = t • (x ⬝ᵥ u) ^ (k - 1) • a -
      (1 / (k : ℝ)) • ∑ m ∈ Icc 2 k, ((k.choose m : ℝ) * (-t) ^ m * (x ⬝ᵥ u) ^ (k - m)) •
        ∑ j ∈ range m, ιᵤ u ^ (m - j - 1) * a * ιᵤ u ^ j := by
  have h := inframonogenicCK_realize_eq (zero_mem (homogeneousCliffordSubmodule n k))
    (planeWavePolynomial_mem_homogeneous u (k - 1) a) t x
  rw [cliffordPolynomialRealize_planeWavePolynomial, map_zero] at h
  rw [h]
  simp only [Pi.zero_apply, zero_add]
  congr 1
  rw [Finset.smul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm2 := (mem_Icc.1 hm).1
  have hmk := (mem_Icc.1 hm).2
  rw [sum_eq_zero (s := range (m - 1)) fun j _ => by
      rw [smoothDiracSandwich_zero', Pi.zero_apply], zero_add,
    Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [smoothDiracSandwich_planeWave, smul_smul, smul_smul, show m - j - 1 + j = m - 1 by omega,
    show k - 1 - (m - 1) = k - m by omega]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
  have hc : ((k + 1).choose (m + 1) : ℝ) = (k + 1) * k.choose m / (m + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (Nat.add_one_mul_choose_eq k m).symm
  have : (m ! : ℝ) ≠ 0 := by positivity
  push_cast
  rw [hc]
  field_simp

/-! ## `Pₖ(x) = Pₖ(∂ᵤ) ⟨x, u⟩ᵏ / k!` -/

private theorem polynomialPartialDerivative_planeWave (x : EuclideanPoint n) (m : ℕ)
    (b : EuclideanCliffordAlgebra n) (i : Fin n) :
    polynomialPartialDerivative i (planeWavePolynomial x m b) =
      ((m : ℝ) * x i) • planeWavePolynomial x (m - 1) b := by
  rw [planeWavePolynomial, planeWavePolynomial, polynomialPartialDerivative_tmul, pderiv_pow_lin,
    CliffordPolynomial.tmul, CliffordPolynomial.tmul, TensorProduct.tmul_smul]

private theorem smoothPartialWord_planeWave (x : EuclideanPoint n) (m : ℕ)
    (b : EuclideanCliffordAlgebra n) (w : List (Fin n)) :
    smoothPartialWord w (ℜ (planeWavePolynomial x m b)) =
      ℜ (((m.descFactorial w.length : ℝ) * (w.map x).prod) •
        planeWavePolynomial x (m - w.length) b) := by
  induction w with
  | nil => simp
  | cons i L ih =>
    rw [smoothPartialWord_cons, ih, smoothPartial_cliffordPolynomialRealize,
      LinearMap.map_smul_of_tower, polynomialPartialDerivative_planeWave, smul_smul,
      List.length_cons, List.map_cons, List.prod_cons, Nat.descFactorial_succ, Nat.cast_mul,
      show m - L.length - 1 = m - (L.length + 1) by omega]
    refine congrArg (fun c : ℝ => ℜ (c • planeWavePolynomial x (m - (L.length + 1)) b)) ?_
    ring

private theorem prod_map_multiIndexWord (α : Fin n →₀ ℕ) (x : EuclideanPoint n) :
    ((multiIndexWord (α : Fin n → ℕ)).map x).prod = ∏ i, x i ^ α i := by
  rw [multiIndexWord, List.flatMap, List.map_flatten, List.prod_flatten, List.map_map,
    List.map_map]
  simp only [Function.comp_def, List.map_replicate, List.prod_replicate]
  rw [← Fin.prod_univ_def]

/-- **[MPS09, p. 5]**: "`Pₖ(x) = Pₖ(∂ᵤ) ⟨x, u⟩ᵏ/k!`, `Pₖ ∈ P(k)`, where `Pₖ(∂ᵤ)` is the
differential operator obtained by replacing in `Pₖ(u)` each variable `uⱼ` by `∂_{uⱼ}`"
(`cliffordPolynomialDiffOp`, the Clifford coefficients acting on the left), at every point `u`. -/
theorem cliffordPolynomialDiffOp_dotProduct_pow {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (x u : EuclideanPoint n) :
    cliffordPolynomialDiffOp P
        (fun v => ((x ⬝ᵥ v) ^ k / (k ! : ℝ)) • (1 : EuclideanCliffordAlgebra n)) u = ℜ P x := by
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have hg : (fun v => ((x ⬝ᵥ v) ^ k / (k ! : ℝ)) • (1 : EuclideanCliffordAlgebra n)) =
      ℜ (planeWavePolynomial x k ((1 / (k ! : ℝ)) • 1)) := by
    funext v
    simp only [cliffordPolynomialRealize_planeWavePolynomial]
    rw [dotProduct_comm, smul_smul, div_eq_mul_one_div]
  rw [hg]
  obtain ⟨z, rfl⟩ := hP
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
    rw [homogeneousCliffordInclusion_tmul, cliffordPolynomialDiffOp_tmul,
      cliffordPolynomialRealize_tmul, Finset.sum_apply, MvPolynomial.eval_eq', Finset.sum_smul]
    refine sum_congr rfl fun α hα => ?_
    have hdeg : ∑ i, α i = k := by
      have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp p.2).degree_eq_sum_deg_support hα
      rw [h]
      exact (Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).symm
    rw [Pi.smul_apply, Pi.smul_apply, smoothPartialMulti, smoothPartialWord_planeWave,
      length_multiIndexWord, hdeg, Nat.sub_self, prod_map_multiIndexWord, Nat.descFactorial_self,
      map_smul, Pi.smul_apply, cliffordPolynomialRealize_planeWavePolynomial]
    simp only [pow_zero, smul_smul, smul_eq_mul, mul_one, mul_smul_comm]
    congr 1
    field_simp
  | add x y hx hy =>
    rw [map_add, cliffordPolynomialDiffOp_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply]

end CliffordAnalysis
