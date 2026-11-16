/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteTransform

/-!
# The generalized Clifford–Hermite transform

[BDeSS03, §7] replaces the radial polynomials `H_n` of §6 by the generalized Clifford–Hermite
polynomials `H_{n,k}(x) P_k(x)`, `P_k` an inner spherical monogenic of degree `k`.  For `σ > 0`:

* `genCliffordHermitePoly σ P k n x` — `G_{n,k}^σ(x) = H_{n,k}(√2 x/σ) P_k(x)` (note `P_k(x)`, not
  `P_k(√2 x/σ)`);
* `genCliffordHermiteFunction σ P k n x` — `K_{n,k}^σ = V^σ G_{n,k}^σ`;
* `genCliffordHermiteCoeff σ P k L n p` — the generalized Clifford–Hermite coefficients
  `L_{n,k}^σ(p) = 2^{(2k+m)/2}/(σ^{2k+m} γ_{n,k}) ∫ L(x) H_{n,k}(√2(x − p)/σ) P_k(x − p) V^σ(x − p)² dx`;
* `genCliffordHermiteFilter σ P k n x` — the filter functions
  `D_{n,k}^σ(x) = 2^{(2k+m)/2}/(σ^{2k+m} γ_{n,k}) H_{n,k}(−√2 x/σ) P_k(−x) V^σ(−x)²`.

## Main results

* `cliffordIntegral_cliffordConj_genCliffordHermitePoly_mul` — **the orthogonality behind the
  coefficients**: `∫ Ḡ_{n,k}^σ G_{n',k'}^σ (V^σ)² = δ_{nn'} δ_{kk'} σ^{2k+m}/2^{k+m/2} γ^{lib}_{n,k}
  ∫_{S^{m−1}} P̄ Q dσ`, and `…_of_sphereInner` — `= σ^{2k+m}/2^{k+m/2} γ_{n,k}` under the source's tacit
  normalization `∫_{S^{m−1}} P̄_k P_k dσ = A_m`;
* `genCliffordHermiteCoeff_eq_transformFunction` — the second form of the coefficients;
* `genCliffordHermiteFilter_eq`, `genCliffordHermiteFilter_eq_iterate_smoothDirac` — the second and
  third forms `(−1)^{n+k} 2^{(2k+m)/2}/(σ^{2k+m}γ_{n,k}) H_{n,k}(√2 x/σ) P_k(x) e^{−|x|²/σ²} =
  2^{(2k+m−n)/2} σ^{n−m−2k}/γ_{n,k} (−1)ᵏ ∂ⁿ(e^{−|x|²/σ²} P_k(x))`;
* `genCliffordHermiteFilter_one` — `D_{n,0}^σ = D_n^σ` (`P_0 = 1`);
* `genCliffordHermiteCoeff_eq_integral_filter` — `L_{n,k}^σ(p) = ∫ D_{n,k}^σ(p − x) L(x) dx`;
* `eq_genCliffordHermiteCoeff_of_eq_sum` — the corrected decomposition: the coefficients of a
  finite expansion `V^σ(x − p) L(x) = ∑ L_{j,l} K̄_{j,l}^σ(x − p)` are the `L_{j,l}^σ(p)`.

The printed decomposition of the localized signal with one `P_l` per degree is refuted in
`CliffordAnalysis/Spherical/GeneralizedCliffordHermiteExpansion.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The functions -/

/-- **The polynomials** `G_{n,k}^σ(x) = H_{n,k}(√2 x/σ) P_k(x)` of [BDeSS03, §7]. -/
def genCliffordHermitePoly (σ : ℝ) (P : CliffordPolynomial m) (k n : ℕ) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  cliffordHermiteRadial m k n ((√2 / σ) • x) * cliffordPolynomialRealize m P x

/-- **The orthogonal functions** `K_{n,k}^σ(x) = V^σ(x) G_{n,k}^σ(x)` of [BDeSS03, §7]. -/
def genCliffordHermiteFunction (σ : ℝ) (P : CliffordPolynomial m) (k n : ℕ) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  cliffordHermiteWindow σ x • genCliffordHermitePoly σ P k n x

/-- The normalizing factor `2^{(2k+m)/2}/(σ^{2k+m} γ_{n,k})` of [BDeSS03, §7]. -/
def genCliffordHermiteFactor (m : ℕ) (σ : ℝ) (k n : ℕ) : ℝ :=
  2 ^ ((2 * k + m : ℝ) / 2) / (σ ^ (2 * k + m) * cliffordHermiteTransformConst m n k)

/-- **The generalized Clifford–Hermite coefficients** of a real signal `L` [BDeSS03, §7]:
`L_{n,k}^σ(p) = 2^{(2k+m)/2}/(σ^{2k+m} γ_{n,k}) ∫ L(x) H_{n,k}(√2(x − p)/σ) P_k(x − p) V^σ(x − p)² dx`. -/
def genCliffordHermiteCoeff (σ : ℝ) (P : CliffordPolynomial m) (k : ℕ) (L : EuclideanPoint m → ℝ)
    (n : ℕ) (p : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  genCliffordHermiteFactor m σ k n • cliffordIntegral fun x =>
    (L x * cliffordHermiteWindow σ (x - p) ^ 2) •
      (cliffordHermiteRadial m k n ((√2 / σ) • (x - p)) * cliffordPolynomialRealize m P (x - p))

/-- **[BDeSS03, §7]**, the second form of the coefficients:
`L_{n,k}^σ(p) = 2^{(2k+m)/2}/(σ^{2k+m} γ_{n,k}) ∫ L(x) K_{n,k}^σ(x − p) V^σ(x − p) dx`. -/
theorem genCliffordHermiteCoeff_eq_transformFunction (σ : ℝ) (P : CliffordPolynomial m) (k : ℕ)
    (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    genCliffordHermiteCoeff σ P k L n p =
      genCliffordHermiteFactor m σ k n • cliffordIntegral fun x =>
        (L x * cliffordHermiteWindow σ (x - p)) • genCliffordHermiteFunction σ P k n (x - p) := by
  rw [genCliffordHermiteCoeff]
  congr 2
  funext x
  rw [genCliffordHermiteFunction, genCliffordHermitePoly, smul_smul, mul_assoc, ← sq]

/-! ## Orthogonality -/

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)
include hP hPm

/-- `G_{n,k}^σ(x) = (√2/σ)^{−k} H_n(P_k)(√2 x/σ)`. -/
theorem genCliffordHermitePoly_eq {σ : ℝ} (hσ : σ ≠ 0) (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermitePoly σ P k n x =
      ((√2 / σ) ^ k)⁻¹ • cliffordPolynomialRealize m (cliffordHermite n P) ((√2 / σ) • x) := by
  have hc : (√2 / σ) ^ k ≠ 0 := pow_ne_zero _ (div_ne_zero (by positivity) hσ)
  rw [← cliffordHermiteRadial_mul_realize hP hPm, cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
    mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, one_smul, genCliffordHermitePoly]

end Monogenic

/-- **The orthogonality relation** behind [BDeSS03, §7]: for inner spherical monogenics `P`, `Q` of
degrees `k`, `k'`, `m ≥ 1`, `σ > 0`,
`∫ Ḡ_{n,k}^σ(x) G_{n',k'}^σ(x) V^σ(x)² dx = δ_{nn'} δ_{kk'} σ^{2k+m}/2^{k+m/2} γ^{lib}_{n,k} ∫_{S^{m−1}} P̄ Q dσ`,
`γ^{lib}_{n,k} = cliffordHermiteGamma m n k`. -/
theorem cliffordIntegral_cliffordConj_genCliffordHermitePoly_mul (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    {k k' : ℕ} {P Q : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hQ : Q ∈ homogeneousCliffordSubmodule m k')
    (hQm : PolynomialMonogenic Q) (n n' : ℕ) :
    cliffordIntegral (fun x => cliffordHermiteWindow σ x ^ 2 •
        (cliffordConj (genCliffordHermitePoly σ P k n x) * genCliffordHermitePoly σ Q k' n' x)) =
      if n = n' ∧ k = k' then
        (σ ^ (2 * k + m) / 2 ^ ((k : ℝ) + m / 2) * cliffordHermiteGamma m n k) •
          sphereInner (sphereRestrict m P) (sphereRestrict m Q)
      else 0 := by
  set c := √2 / σ with hc
  have hc0 : 0 < c := by positivity
  set G : EuclideanPoint m → EuclideanCliffordAlgebra m := fun y => gaussian y •
    (cliffordConj (cliffordPolynomialRealize m (cliffordHermite n P) y) *
      cliffordPolynomialRealize m (cliffordHermite n' Q) y) with hG
  have h : (fun x => cliffordHermiteWindow σ x ^ 2 •
      (cliffordConj (genCliffordHermitePoly σ P k n x) * genCliffordHermitePoly σ Q k' n' x)) =
      fun x => ((c ^ k)⁻¹ * (c ^ k')⁻¹) • G (c • x) := by
    funext x
    rw [genCliffordHermitePoly_eq hP hPm hσ.ne', genCliffordHermitePoly_eq hQ hQm hσ.ne',
      cliffordHermiteWindow_sq_eq_gaussian hσ.ne', map_smul, smul_mul_smul_comm, hG, smul_comm]
  have habs : |(c ^ m)⁻¹| = σ ^ m / 2 ^ ((m : ℝ) / 2) := by
    rw [abs_of_pos (by positivity), hc, div_pow, inv_div, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul zero_le_two]
    ring_nf
  rw [h, cliffordIntegral_real_smul, cliffordIntegral_comp_smul, habs, hG]
  change _ • (_ • hermiteInner _ _) = _
  split_ifs with hnk
  · obtain ⟨rfl, rfl⟩ := hnk
    rw [hermiteInner_cliffordHermite_eq_smul_sphereInner hm hP hQ hQm, smul_smul, smul_smul]
    congr 1
    have hck : c ^ k = 2 ^ ((k : ℝ) / 2) / σ ^ k := by
      rw [hc, div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) k,
        ← Real.rpow_mul zero_le_two]
      ring_nf
    rw [hck, cliffordHermiteGamma]
    have h2 : (2 : ℝ) ^ ((n : ℝ) + k + m / 2 - 1) =
        2 ^ ((k : ℝ) + m / 2) * 2 ^ ((k : ℝ) / 2) * 2 ^ ((k : ℝ) / 2) * 2 ^ ((n : ℝ) - 1 - k) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; ring_nf
    rw [h2]
    have hσk : σ ^ k ≠ 0 := pow_ne_zero _ hσ.ne'
    have h2k : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have h2km : (2 : ℝ) ^ ((k : ℝ) + m / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp
    rw [show (2 : ℝ) ^ (((k : ℝ) * 2 + m) / 2) = (2 ^ ((k : ℝ) / 2)) ^ 2 * 2 ^ ((m : ℝ) / 2) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; ring_nf]
    ring
  · have hne : n ≠ n' ∨ k ≠ k' := by tauto
    rw [hermiteInner_cliffordHermite_eq_zero hP hPm hQ hQm hne, smul_zero, smul_zero]

/-- **The orthogonality relation under the source's normalization**: if
`∫_{S^{m−1}} P̄_k P_k dσ = A_m`, the area of `S^{m−1}` (the tacit normalization of [BDeSS03, §7]),
then `∫ Ḡ_{n,k}^σ G_{n,k}^σ V^σ(x)² dx = σ^{2k+m}/2^{k+m/2} γ_{n,k}`. -/
theorem cliffordIntegral_cliffordConj_genCliffordHermitePoly_self (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P)
    (hA : sphereInner (sphereRestrict m P) (sphereRestrict m P) =
      (sphereMeasure m).real Set.univ • (1 : EuclideanCliffordAlgebra m)) (n : ℕ) :
    cliffordIntegral (fun x => cliffordHermiteWindow σ x ^ 2 •
        (cliffordConj (genCliffordHermitePoly σ P k n x) * genCliffordHermitePoly σ P k n x)) =
      (σ ^ (2 * k + m) / 2 ^ ((k : ℝ) + m / 2) * cliffordHermiteTransformConst m n k) •
        (1 : EuclideanCliffordAlgebra m) := by
  rw [cliffordIntegral_cliffordConj_genCliffordHermitePoly_mul hm hσ hP hPm hP hPm, ite_eq_left ⟨rfl, rfl⟩,
    hA, smul_smul, cliffordHermiteTransformConst_eq, mul_assoc]

/-! ## The filter functions -/

/-- **The generalized Clifford–Hermite filter functions** of [BDeSS03, §7]:
`D_{n,k}^σ(x) = 2^{(2k+m)/2}/(σ^{2k+m} γ_{n,k}) H_{n,k}(−√2 x/σ) P_k(−x) V^σ(−x)²`. -/
def genCliffordHermiteFilter (σ : ℝ) (P : CliffordPolynomial m) (k n : ℕ) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  genCliffordHermiteFactor m σ k n • (cliffordHermiteWindow σ (-x) ^ 2 •
    (cliffordHermiteRadial m k n (-(√2 / σ) • x) * cliffordPolynomialRealize m P (-x)))

/-- **[BDeSS03, §7]**, the second form of the filter functions:
`D_{n,k}^σ(x) = (−1)^{n+k} 2^{(2k+m)/2}/(σ^{2k+m} γ_{n,k}) H_{n,k}(√2 x/σ) P_k(x) e^{−|x|²/σ²}`. -/
theorem genCliffordHermiteFilter_eq {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (σ : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteFilter σ P k n x =
      ((-1) ^ (n + k) * genCliffordHermiteFactor m σ k n * Real.exp (-euclideanNormSq x / σ ^ 2)) •
        (cliffordHermiteRadial m k n ((√2 / σ) • x) * cliffordPolynomialRealize m P x) := by
  rw [genCliffordHermiteFilter, cliffordHermiteWindow_neg, cliffordHermiteWindow_sq, neg_smul,
    cliffordHermiteRadial_neg, ← neg_one_smul ℝ x, cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
    smul_mul_smul_comm, smul_smul, smul_smul, pow_add]
  congr 1
  ring

/-- `∂ⁿ (e^{−|x|²/2} P(x)) = (−1)ⁿ e^{−|x|²/2} H_n(P)(x)`, Rodrigues' formula for the generalized
polynomials. -/
theorem iterate_smoothDirac_gaussian_smul_realize (P : CliffordPolynomial m) (n : ℕ)
    (x : EuclideanPoint m) :
    smoothDirac^[n] (fun y => gaussian y • cliffordPolynomialRealize m P y) x =
      ((-1) ^ n * gaussian x) • cliffordPolynomialRealize m (cliffordHermite n P) x := by
  have h := congrFun (gaussian_smul_realize_cliffordHermite P n) x
  rw [iterate_neg_smoothDirac, Pi.smul_apply] at h
  rw [mul_smul, h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- **[BDeSS03, §7]**, the third form of the filter functions:
`D_{n,k}^σ(x) = 2^{(2k+m−n)/2} σ^{n−m−2k}/γ_{n,k} (−1)ᵏ ∂ⁿ (e^{−|x|²/σ²} P_k(x))`. -/
theorem genCliffordHermiteFilter_eq_iterate_smoothDirac {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {σ : ℝ} (hσ : 0 < σ)
    (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteFilter σ P k n x =
      (2 ^ (((2 * k + m : ℝ) - n) / 2) * σ ^ ((n : ℝ) - m - 2 * k) / cliffordHermiteTransformConst m n k *
          (-1) ^ k) •
        smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / σ ^ 2) • cliffordPolynomialRealize m P y) x := by
  have hc0 : 0 < √2 / σ := by positivity
  set G : EuclideanPoint m → EuclideanCliffordAlgebra m :=
    fun z => gaussian z • cliffordPolynomialRealize m P z with hG
  have hg : (fun y => Real.exp (-euclideanNormSq y / σ ^ 2) • cliffordPolynomialRealize m P y) =
      (((√2 / σ) ^ k)⁻¹) • fun y => G ((√2 / σ) • y) := by
    funext y
    simp only [Pi.smul_apply, hG]
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP, smul_smul, smul_smul,
      ← cliffordHermiteWindow_sq_eq_gaussian hσ.ne', cliffordHermiteWindow_sq]
    congr 1
    field_simp
  have hR : cliffordPolynomialRealize m (cliffordHermite n P) ((√2 / σ) • x) =
      (√2 / σ) ^ k • (cliffordHermiteRadial m k n ((√2 / σ) • x) * cliffordPolynomialRealize m P x) := by
    rw [← cliffordHermiteRadial_mul_realize hP hPm, cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
      mul_smul_comm]
  rw [hg, iterate_smoothDirac_real_smul, Pi.smul_apply, iterate_smoothDirac_comp_smul, hG,
    iterate_smoothDirac_gaussian_smul_realize, hR, ← cliffordHermiteWindow_sq_eq_gaussian hσ.ne',
    cliffordHermiteWindow_sq, genCliffordHermiteFilter_eq hP]
  simp only [smul_smul]
  congr 1
  have h2 : (√2 / σ) ^ n = 2 ^ ((n : ℝ) / 2) / σ ^ n := by
    rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) n,
      ← Real.rpow_mul zero_le_two]
    ring_nf
  have hs : σ ^ ((n : ℝ) - m - 2 * k) = σ ^ n / (σ ^ m * σ ^ (2 * k)) := by
    rw [Real.rpow_sub hσ, Real.rpow_sub hσ, Real.rpow_natCast, Real.rpow_natCast,
      show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_div]
  have h3 : (2 : ℝ) ^ (((2 * k + m : ℝ) - n) / 2) * 2 ^ ((n : ℝ) / 2) = 2 ^ ((2 * k + m : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]; ring_nf
  have hck : (√2 / σ) ^ k ≠ 0 := pow_ne_zero _ hc0.ne'
  rw [genCliffordHermiteFactor, h2, hs, ← h3, pow_add]
  have hσn : σ ^ n ≠ 0 := pow_ne_zero _ hσ.ne'
  have hσm : σ ^ m ≠ 0 := pow_ne_zero _ hσ.ne'
  have hσk : σ ^ (2 * k) ≠ 0 := pow_ne_zero _ hσ.ne'
  rw [pow_add σ]
  field_simp

/-- **[BDeSS03, §7]**: `D_{n,0}^σ = D_n^σ`, the filter functions of §6 (with `P_0 = 1`). -/
theorem genCliffordHermiteFilter_one (σ : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteFilter σ (CliffordPolynomial.ofClifford 1) 0 n x = cliffordHermiteFilter σ n x := by
  rw [genCliffordHermiteFilter, cliffordHermiteFilter, genCliffordHermiteFactor]
  simp [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]

/-- **[BDeSS03, §7]**: `L_{n,k}^σ(p) = ∫ D_{n,k}^σ(p − x) L(x) dx`. -/
theorem genCliffordHermiteCoeff_eq_integral_filter (σ : ℝ) (P : CliffordPolynomial m) (k : ℕ)
    (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    genCliffordHermiteCoeff σ P k L n p =
      cliffordIntegral fun x => L x • genCliffordHermiteFilter σ P k n (p - x) := by
  rw [genCliffordHermiteCoeff, ← cliffordIntegral_real_smul]
  congr 1
  funext x
  rw [genCliffordHermiteFilter, neg_sub, neg_smul, ← smul_neg, neg_sub]
  module

/-! ## The coefficients of a finite expansion -/

/-- `V^σ(x)² Ḡ_{n,k}^σ(x) G_{n',k'}^σ(x)`, rescaled to the Gaussian pairing integrand of
`H_n(P)`, `H_{n'}(Q)` at `√2 x/σ`. -/
theorem cliffordHermiteWindow_sq_smul_cliffordConj_genCliffordHermitePoly_mul {σ : ℝ} (hσ : σ ≠ 0)
    {k k' : ℕ} {P Q : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hQ : Q ∈ homogeneousCliffordSubmodule m k')
    (hQm : PolynomialMonogenic Q) (n n' : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWindow σ x ^ 2 •
        (cliffordConj (genCliffordHermitePoly σ P k n x) * genCliffordHermitePoly σ Q k' n' x) =
      (((√2 / σ) ^ k)⁻¹ * ((√2 / σ) ^ k')⁻¹) •
        (gaussian ((√2 / σ) • x) • (cliffordConj (cliffordPolynomialRealize m (cliffordHermite n P)
          ((√2 / σ) • x)) * cliffordPolynomialRealize m (cliffordHermite n' Q) ((√2 / σ) • x))) := by
  rw [genCliffordHermitePoly_eq hP hPm hσ, genCliffordHermitePoly_eq hQ hQm hσ,
    cliffordHermiteWindow_sq_eq_gaussian hσ, map_smul, smul_mul_smul_comm, smul_comm]

/-- The integrand of the orthogonality relation is integrable. -/
theorem integrable_cliffordHermiteWindow_sq_smul_cliffordConj_genCliffordHermitePoly_mul {σ : ℝ}
    (hσ : σ ≠ 0) {k k' : ℕ} {P Q : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hQ : Q ∈ homogeneousCliffordSubmodule m k')
    (hQm : PolynomialMonogenic Q) (n n' : ℕ) :
    Integrable fun x => euclideanCliffordCoordinateEquiv m (cliffordHermiteWindow σ x ^ 2 •
        (cliffordConj (genCliffordHermitePoly σ P k n x) * genCliffordHermitePoly σ Q k' n' x)) := by
  simp_rw [cliffordHermiteWindow_sq_smul_cliffordConj_genCliffordHermitePoly_mul hσ hP hPm hQ hQm,
    map_smul]
  have h : Integrable fun x => gaussianTerm 1 (cliffordHermite n P) 1 (cliffordHermite n' Q)
      ((√2 / σ) • x) :=
    (integrable_gaussianTerm 1 (cliffordHermite n P) 1 (cliffordHermite n' Q)).comp_smul
      (div_ne_zero (Real.sqrt_pos.2 two_pos).ne' hσ)
  refine (Integrable.smul (((√2 / σ) ^ k)⁻¹ * ((√2 / σ) ^ k')⁻¹) h).congr (Filter.Eventually.of_forall
    fun x => ?_)
  simp [gaussianTerm, map_smul]

/-- **The generalized coefficients of a finite expansion** ([BDeSS03, §7], corrected): for a
family `P_l` of inner spherical monogenics of degrees `l`, with `∫_{S^{m−1}} P̄_k P_k dσ = A_m` (the
source's normalization) for the degree `k` considered,
if the localized signal is a finite sum `V^σ(x − p) L(x) = ∑_{(j,l) ∈ I} a_{j,l} K̄_{j,l}^σ(x − p)`,
then every `a_{n,k}`, `(n, k) ∈ I`, is the generalized coefficient `L_{n,k}^σ(p)`. -/
theorem eq_genCliffordHermiteCoeff_of_eq_sum (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    {P : ℕ → CliffordPolynomial m} (hP : ∀ l, P l ∈ homogeneousCliffordSubmodule m l)
    (hPm : ∀ l, PolynomialMonogenic (P l))
    {L : EuclideanPoint m → ℝ} {p : EuclideanPoint m} (I : Finset (ℕ × ℕ))
    (a : ℕ × ℕ → EuclideanCliffordAlgebra m)
    (h : ∀ x, (cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) =
      ∑ i ∈ I, a i * cliffordConj (genCliffordHermiteFunction σ (P i.2) i.2 i.1 (x - p)))
    {i : ℕ × ℕ} (hi : i ∈ I)
    (hA : sphereInner (sphereRestrict m (P i.2)) (sphereRestrict m (P i.2)) =
      (sphereMeasure m).real Set.univ • (1 : EuclideanCliffordAlgebra m)) :
    a i = genCliffordHermiteCoeff σ (P i.2) i.2 L i.1 p := by
  obtain ⟨n, k⟩ := i
  dsimp only
  set c : ℝ := σ ^ (2 * k + m) / 2 ^ ((k : ℝ) + m / 2) * cliffordHermiteTransformConst m n k with hcdef
  have hc : genCliffordHermiteFactor m σ k n * c = 1 := by
    have hγ := (cliffordHermiteTransformConst_pos hm n k).ne'
    rw [genCliffordHermiteFactor, hcdef, show ((2 * k + m : ℝ) / 2) = (k : ℝ) + m / 2 by ring]
    have h2 : (2 : ℝ) ^ ((k : ℝ) + m / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hσ' : σ ^ (2 * k + m) ≠ 0 := pow_ne_zero _ hσ.ne'
    field_simp
  -- the pairing of a conjugated orthogonal function with `K_{n,k}^σ`
  have hpair : ∀ j : ℕ × ℕ, cliffordIntegral (fun x =>
      cliffordConj (genCliffordHermiteFunction σ (P j.2) j.2 j.1 (x - p)) *
        genCliffordHermiteFunction σ (P k) k n (x - p)) =
      if j = (n, k) then c • (1 : EuclideanCliffordAlgebra m) else 0 := by
    intro j
    set F : EuclideanPoint m → EuclideanCliffordAlgebra m := fun y => cliffordHermiteWindow σ y ^ 2 •
      (cliffordConj (genCliffordHermitePoly σ (P j.2) j.2 j.1 y) * genCliffordHermitePoly σ (P k) k n y)
      with hF
    have hfun : (fun x => cliffordConj (genCliffordHermiteFunction σ (P j.2) j.2 j.1 (x - p)) *
        genCliffordHermiteFunction σ (P k) k n (x - p)) = fun x => F (x - p) := by
      funext x
      simp only [hF, genCliffordHermiteFunction, map_smul, smul_mul_smul_comm, sq]
    rw [hfun, cliffordIntegral_comp_sub, hF,
      cliffordIntegral_cliffordConj_genCliffordHermitePoly_mul hm hσ (hP _) (hPm _) (hP _) (hPm _)]
    obtain ⟨j1, j2⟩ := j
    by_cases hj : j1 = n ∧ j2 = k
    · obtain ⟨rfl, rfl⟩ := hj
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, hA, smul_smul, hcdef, cliffordHermiteTransformConst_eq,
        mul_assoc]
    · rw [ite_eq_right hj, ite_eq_right (fun h' => hj (Prod.ext_iff.1 h'))]
  have hint : ∀ j : ℕ × ℕ, Integrable fun x => euclideanCliffordCoordinateEquiv m
      (cliffordConj (genCliffordHermiteFunction σ (P j.2) j.2 j.1 (x - p)) *
        genCliffordHermiteFunction σ (P k) k n (x - p)) := by
    intro j
    have := (integrable_cliffordHermiteWindow_sq_smul_cliffordConj_genCliffordHermitePoly_mul hσ.ne'
      (hP j.2) (hPm j.2) (hP k) (hPm k) j.1 n).comp_sub_right p
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [genCliffordHermiteFunction, map_smul, smul_mul_smul_comm, sq]
  have hL := congrArg cliffordIntegral (funext fun x => congrArg
    (· * genCliffordHermiteFunction σ (P k) k n (x - p)) (h x))
  simp only [Finset.sum_mul, mul_assoc] at hL
  rw [cliffordIntegral_finsetSum I fun j _ => integrable_cliffordCoord_const_mul (hint j) _] at hL
  simp only [cliffordIntegral_const_mul (hint _), hpair, mul_ite, mul_zero] at hL
  rw [Finset.sum_ite_eq' I (n, k), ite_eq_left hi, mul_smul_comm, mul_one] at hL
  rw [genCliffordHermiteCoeff_eq_transformFunction]
  have hl : cliffordIntegral (fun x => (L x * cliffordHermiteWindow σ (x - p)) •
      genCliffordHermiteFunction σ (P k) k n (x - p)) = c • a (n, k) := by
    rw [← hL]
    congr 1
    funext x
    rw [smul_mul_assoc, one_mul, mul_comm]
  rw [hl, smul_smul, hc, one_smul]

end CliffordAnalysis
