/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.PolynomialFischer.PseudoHarmonicFischer
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# The pseudo-monogenic decompositions and the inverses of `Δ̃` and `D̃`

[BCRS89, §4, p. 301], after the pseudo-harmonic decomposition and `D̃² = Δ̃`
(`ClassicalAnalysis/PolynomialFischer/PseudoHarmonicFischer.lean`), says that "in a completely similar way, as described in
sections 2 and 3" one arrives at four decompositions of `R_{p,q}`-valued polynomials, and
[BCRS89, §5, p. 302] that "similar results hold" for the inverses of the pseudo-operators.  Here,
for non-zero `βᵢ`, `n ≥ 1`, `x = ∑ xᵢ eᵢ` and `D̃ = ∑ eᵢ⁻¹ ∂_{xᵢ}`:

* **(a)** a homogeneous `f_k = p̃_k + x p̃_{k−1} + ⋯ + xᵏ p̃_0` with `p̃_j` homogeneous of degree
  `j` and `D̃ p̃_j = 0` (`exists_pseudoMonogenic_decomposition`);
* **(b)** the same for any `R_{p,q}`-valued polynomial, `f = ∑_{j<N} xʲ pⱼ` with `D̃ pⱼ = 0`
  (`exists_pseudoMonogenic_expansion`); both unique (`pseudoMonogenic_expansion_unique`);
* **(c)** a homogeneous `f_k = ṽ_k + xˡ ṽ_{k−l} + x^{2l} ṽ_{k−2l} + ⋯` with `D̃ˡ ṽ_j = 0`
  (`exists_pseudoPolymonogenic_decomposition`), `l ≥ 1`;
* **(d)** the same for any polynomial (`exists_pseudoPolymonogenic_expansion`); both unique
  (`pseudoPolymonogenic_expansion_unique`);
* **§5 (b)** for every real polynomial `f` exactly one `g = r̃² g'` with `Δ̃ g = f`
  (`existsUnique_pseudoLaplacian_eq`);
* **§5 (c)** for every `R_{p,q}`-valued polynomial `f` exactly one `g = x g'` with `D̃ g = f`
  (`existsUnique_pseudoDirac_eq`).
* **the degrees of §5**: for `f` homogeneous of degree `m` these `g` are homogeneous of degree `m + 2`,
  resp. `m + 1` (`isHomogeneous_of_pseudoLaplacian_eq`, `mem_pseudoHomogeneous_of_pseudoDirac_eq`).

## The argument

The relation behind [BCRS89, §2, p. 299] is `D̃ (x f) + x D̃ f = n f + 2 E f`
(`pseudoDirac_pseudoPosition_mul_add`), `E = ∑ xᵢ ∂ᵢ` the Euler operator; with
`E (x f) = x f + x E f` it gives `D̃ (x^{s+1} m) = xˢ (c_s m + b_s E m)` for `D̃ m = 0`, where
`(c_s, b_s) = (n + s, 2)` for even `s` and `(s + 1, 0)` for odd `s`
(`pseudoDirac_pseudoPosition_pow_succ_mul`).  Since `c + b E` is injective and onto for
`c > 0 ≤ b` (on the homogeneous component of degree `e` it is `c + b e`), applying `D̃` to an
expansion lowers every exponent by one and gives uniqueness by induction
(`pseudoMonogenic_expansion_eq_zero`), with no degree needed.  Existence follows the source's
algorithm of §2, p. 300: the pseudo-harmonic decomposition first, then each pseudo-harmonic `h` of
degree `k + 1` split as `h = m + x m'`, `m' = D̃ h / (n + 2k)` (`exists_pseudoMonogenic_step`).
For (c)–(d) the terms are bracketed together `l` by `l` as in [BCRS89, §3, p. 300]; uniqueness
because `D̃ˡ w = 0` forces `w = ∑_{s<l} xˢ pₛ` with `D̃ pₛ = 0`
(`mem_pseudoMonogenicExpansions_of_pseudoDirac_pow`).  For §5, `Δ̃` is onto through the Fischer
transport of `ClassicalAnalysis/PolynomialFischer/PseudoHarmonicFischer.lean` (`pseudoLaplacian_surjective`), hence so is `D̃`
(`D̃² = Δ̃`); then `g = m + x q` with `D̃ m = 0` gives the inverse, and uniqueness is that of the
expansion.  The Laplacian case is Fischer's theorem for the signed form `q = T r̃²`:
`q(∂)(q u) = 0` forces `q u = 0`.

## Deviations from the source

* As in `ClassicalAnalysis/PolynomialFischer/PseudoHarmonicFischer.lean`, any family of non-zero `βᵢ` is allowed, and
  `R_{p,q}`-valued polynomials are `R_{p,q} ⊗ ℝ[x₁, …, xₙ]`; homogeneity of degree `k` is
  membership in `R_{p,q} ⊗ P_k` (`pseudoHomogeneous`).
* The source names REDUCE procedures (`HGMD`, `GMD`, `HPGMD`, `PGMD`, `IGL`, `IGD`) and states
  their outputs; what is proved here is the existence and uniqueness of those outputs, and the
  degree claims of §5 (`ğ` of degree `m + 2`, resp. `m + 1`), from uniqueness and the Euler operator.
* In (c)–(d), and in [BCRS89, §3, eq. (4), p. 300], the source prints `ṽ_k + xˡ ṽ_{k−1} + ⋯`;
  for `ṽ_j` homogeneous of degree `j` the second term must be `xˡ ṽ_{k−l}` (as in its
  Example 4.2, `x²` times a polynomial of degree `1` for `k = 3`, `l = 2`), which is what is
  proved.  In (c)–(d) the source's `ṽ_j` is indexed by degree; here `v t` stands for `ṽ_{k−lt}`.
* §5 (c) is printed as "`ğ₁ = x g'₁` satisfying `Δ̃ ğ₁ = f`"; `Δ̃` lowers degrees by two, so a
  polynomial of degree `m + 1` cannot satisfy it for `f` of degree `m`, and the procedure `IGD`
  inverts `D̃`, as `ID` inverts `D` in (a): the statement proved is `D̃ ğ₁ = f`.
* §5 (b) is stated for real polynomials, the setting of `Δ̃` in `ClassicalAnalysis/PolynomialFischer/PseudoHarmonicFischer.lean`.
-/

@[expose] public section

open scoped BigOperators TensorProduct

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

open MvPolynomial

/-! ### The Clifford algebra `R_{p,q}`, `x² = r̃²` and `D̃² = Δ̃` -/

/-- The quadratic form `Q(x) = ∑ βᵢ xᵢ²` on `ℝⁿ`; its Clifford algebra is the source's
`R_{p,q}` [BCRS89, §4, p. 301]. -/
abbrev pseudoQuadraticForm {n : ℕ} (β : Fin n → ℝ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ β

/-- The generators `eᵢ` of `R_{p,q}`. -/
def pseudoBasis {n : ℕ} (β : Fin n → ℝ) (i : Fin n) : CliffordAlgebra (pseudoQuadraticForm β) :=
  CliffordAlgebra.ι _ (Pi.single i 1)

/-- **`eᵢeⱼ + eⱼeᵢ = 2δᵢⱼβᵢ`** [BCRS89, §4, p. 301], the case `i = j`: `eᵢ² = βᵢ`. -/
theorem pseudoBasis_mul_self {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    pseudoBasis β i * pseudoBasis β i = algebraMap ℝ _ (β i) := by
  classical
  rw [pseudoBasis, CliffordAlgebra.ι_sq_scalar, QuadraticMap.weightedSumSquares_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- **`eᵢeⱼ + eⱼeᵢ = 2δᵢⱼβᵢ`** [BCRS89, §4, p. 301], the case `i ≠ j`. -/
theorem pseudoBasis_mul_add_swap {n : ℕ} (β : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    pseudoBasis β i * pseudoBasis β j + pseudoBasis β j * pseudoBasis β i = 0 := by
  classical
  refine CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho ?_
  rw [QuadraticMap.isOrtho_def]
  simp only [QuadraticMap.weightedSumSquares_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
    · simp [hki, hkj]

/-- The inverse `eᵢ⁻¹ = eᵢ / βᵢ`. -/
def pseudoBasisInv {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    CliffordAlgebra (pseudoQuadraticForm β) :=
  (β i)⁻¹ • pseudoBasis β i

/-- `eᵢ⁻¹ eᵢ = 1`. -/
theorem pseudoBasisInv_mul_pseudoBasis {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    (i : Fin n) : pseudoBasisInv β i * pseudoBasis β i = 1 := by
  rw [pseudoBasisInv, smul_mul_assoc, pseudoBasis_mul_self, Algebra.smul_def, ← map_mul,
    inv_mul_cancel₀ (hβ i), map_one]

/-- `eᵢ eᵢ⁻¹ = 1`. -/
theorem pseudoBasis_mul_pseudoBasisInv {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    (i : Fin n) : pseudoBasis β i * pseudoBasisInv β i = 1 := by
  rw [pseudoBasisInv, mul_smul_comm, pseudoBasis_mul_self, Algebra.smul_def, ← map_mul,
    inv_mul_cancel₀ (hβ i), map_one]

/-- `R_{p,q}`-valued polynomials, `R_{p,q} ⊗ ℝ[x₁, …, xₙ]`. -/
abbrev PseudoCliffordPolynomial {n : ℕ} (β : Fin n → ℝ) :=
  CliffordAlgebra (pseudoQuadraticForm β) ⊗[ℝ] MvPolynomial (Fin n) ℝ

/-- The vector variable `x = ∑ xᵢ eᵢ`. -/
def pseudoPosition {n : ℕ} (β : Fin n → ℝ) : PseudoCliffordPolynomial β :=
  ∑ i, pseudoBasis β i ⊗ₜ X i

/-- **`x² = r̃²`** [BCRS89, §4, p. 301]. -/
theorem pseudoPosition_mul_self {n : ℕ} (β : Fin n → ℝ) :
    pseudoPosition β * pseudoPosition β = 1 ⊗ₜ pseudoRadiusSq β := by
  classical
  have hx : pseudoPosition β = ∑ i, (pseudoBasis β i ⊗ₜ 1) * (1 ⊗ₜ X i) := by
    simp [pseudoPosition, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hx, sum_mul_sum_eq_of_anticommute]
  · simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, pseudoBasis_mul_self,
      pseudoRadiusSq, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_eq_C_mul, pow_two]
  · intro i j
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  · intro i j
    simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
  · intro i j hij
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ← TensorProduct.add_tmul, pseudoBasis_mul_add_swap β hij, TensorProduct.zero_tmul]

/-- The pseudo-Dirac operator `D̃ = ∑ eᵢ⁻¹ ∂_{xᵢ}` [BCRS89, §4, p. 301], acting by `∂ᵢ` on the
polynomial factor and by left multiplication by `eᵢ⁻¹` on the Clifford factor. -/
def pseudoDirac {n : ℕ} (β : Fin n → ℝ) : Module.End ℝ (PseudoCliffordPolynomial β) :=
  ∑ i, LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)) *
    LinearMap.lTensor _ (pderiv i).toLinearMap

/-- `eᵢ⁻¹ eᵢ⁻¹ = 1/βᵢ`. -/
theorem pseudoBasisInv_mul_self {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (i : Fin n) :
    pseudoBasisInv β i * pseudoBasisInv β i = algebraMap ℝ _ (β i)⁻¹ := by
  rw [pseudoBasisInv, smul_mul_smul_comm, pseudoBasis_mul_self, Algebra.smul_def, ← map_mul]
  congr 1
  field_simp [hβ i]

/-- The `eᵢ⁻¹` anticommute pairwise. -/
theorem pseudoBasisInv_mul_add_swap {n : ℕ} (β : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    pseudoBasisInv β i * pseudoBasisInv β j + pseudoBasisInv β j * pseudoBasisInv β i = 0 := by
  rw [pseudoBasisInv, pseudoBasisInv, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (β j)⁻¹,
    ← smul_add, pseudoBasis_mul_add_swap β hij, smul_zero]

/-- **`D̃² = Δ̃`** [BCRS89, §4, p. 301]: the pseudo-Dirac operator factorizes the
pseudo-Laplacian, acting on the polynomial factor. -/
theorem pseudoDirac_mul_self {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) :
    pseudoDirac β * pseudoDirac β = LinearMap.lTensor _ (pseudoLaplacian β) := by
  classical
  rw [pseudoDirac, sum_mul_sum_eq_of_anticommute
    (fun i => LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)))
    (fun i => LinearMap.lTensor _ (pderiv i).toLinearMap)]
  · refine TensorProduct.ext' fun a p => ?_
    rw [LinearMap.sum_apply, LinearMap.lTensor_tmul, pseudoLaplacian, LinearMap.sum_apply,
      TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_apply_eq_comp, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
      Derivation.coeFn_coe, ← mul_assoc, pseudoBasisInv_mul_self hβ,
      ← Algebra.smul_def]
    rw [TensorProduct.smul_tmul]
  · intro i j
    refine TensorProduct.ext' fun a p => ?_
    simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  · intro i j
    refine TensorProduct.ext' fun a p => ?_
    have := LinearMap.congr_fun (pderivEnd_commute n i j).eq p
    simp only [mul_apply_eq_comp, pderivEnd_apply] at this
    simp [LinearMap.lTensor_tmul, this]
  · intro i j hij
    refine TensorProduct.ext' fun a p => ?_
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.rTensor_tmul,
      LinearMap.mulLeft_apply, LinearMap.zero_apply, ← TensorProduct.add_tmul, ← mul_assoc,
      ← add_mul, pseudoBasisInv_mul_add_swap β hij, zero_mul, TensorProduct.zero_tmul]

/-- **The printed pseudo-Dirac operator fails** [BCRS89, §4, p. 301]: for `n = p + q`, `q ≥ 1`,
`∑_{i=1}^{p} eᵢ⁻¹∂_{xᵢ}`, the sum printed first on the line, does not square to `Δ̃`: it kills
`x_{p+1}²`, which `Δ̃` sends to `2/β_{p+1} ≠ 0`. -/
theorem pseudoDirac_printed_mul_self_ne {p q : ℕ} (hq : 0 < q) {β : Fin (p + q) → ℝ}
    (hβ : ∀ i, β i ≠ 0) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => (i : ℕ) < p),
        LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)) *
          LinearMap.lTensor _ (pderiv i).toLinearMap) *
      (∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => (i : ℕ) < p),
        LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)) *
          LinearMap.lTensor _ (pderiv i).toLinearMap) ≠
      LinearMap.lTensor _ (pseudoLaplacian β) := by
  classical
  intro h
  set j : Fin (p + q) := ⟨p, by omega⟩
  have hj := LinearMap.congr_fun h ((1 : CliffordAlgebra (pseudoQuadraticForm β)) ⊗ₜ (X j ^ 2))
  have h0 : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + q) => (i : ℕ) < p),
      pderiv i (X j ^ 2 : MvPolynomial (Fin (p + q)) ℝ) = 0 := fun i hi => by
    have hij : i ≠ j := fun hij => by
      have := (Finset.mem_filter.1 hi).2; rw [hij] at this; exact lt_irrefl _ this
    simp [pderiv_X, hij.symm]
  have hD : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => (i : ℕ) < p),
      LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)) *
        LinearMap.lTensor _ (pderiv i).toLinearMap : Module.End ℝ (PseudoCliffordPolynomial β))
      ((1 : CliffordAlgebra (pseudoQuadraticForm β)) ⊗ₜ (X j ^ 2)) = 0 := by
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by
      rw [mul_apply_eq_comp, LinearMap.lTensor_tmul, Derivation.coeFn_coe, h0 i hi,
        TensorProduct.tmul_zero, map_zero]
  rw [mul_apply_eq_comp, hD, map_zero, LinearMap.lTensor_tmul, pseudoLaplacian_apply] at hj
  have hL : ∑ i, (β i)⁻¹ • pderiv i (pderiv i (X j ^ 2 : MvPolynomial (Fin (p + q)) ℝ)) =
      2 * C (β j)⁻¹ := by
    have h2 : pderiv j (2 : MvPolynomial (Fin (p + q)) ℝ) = 0 := by
      rw [← map_ofNat C 2, pderiv_C]
    rw [Finset.sum_eq_single j]
    · simp [pderiv_X, smul_eq_C_mul, h2, mul_comm]
    · intro i _ hij; simp [pderiv_X, Ne.symm hij]
    · simp
  rw [hL] at hj
  have := Algebra.TensorProduct.includeRight_injective (A := CliffordAlgebra (pseudoQuadraticForm β))
    (B := MvPolynomial (Fin (p + q)) ℝ) (algebraMap ℝ _).injective
    (a₁ := 2 * C (β j)⁻¹) (a₂ := 0) (by simpa using hj.symm)
  simp [hβ j] at this


/-! ### The scalar Euler operator -/

/-- The Euler operator `E = ∑ xᵢ ∂_{xᵢ}` on real polynomials. -/
def mvEuler (n : ℕ) : Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  ∑ i, LinearMap.mulLeft ℝ (X i) ∘ₗ (pderiv i).toLinearMap

theorem mvEuler_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    mvEuler n p = ∑ i, X i * pderiv i p := by
  simp [mvEuler, LinearMap.sum_apply]

/-- Euler's identity `E p = d p` for `p` homogeneous of degree `d`. -/
theorem mvEuler_of_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) : mvEuler n p = (d : ℝ) • p := by
  rw [mvEuler_apply, hp.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]

/-- `E` acts on the homogeneous component of degree `e` by `e`. -/
theorem homogeneousComponent_mvEuler {n : ℕ} (e : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    homogeneousComponent e (mvEuler n p) = (e : ℝ) • homogeneousComponent e p := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, Finset.sum_congr rfl fun d _ =>
    mvEuler_of_isHomogeneous (homogeneousComponent_isHomogeneous d p), map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_single e]
  · rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous e p)]
  · intro d _ hd
    rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous d p)]
    simp [Ne.symm hd]
  · intro he
    rw [homogeneousComponent_eq_zero e p (by simpa using he), map_zero, smul_zero]

/-- `c p + b E p = 0` forces `p = 0` for `c > 0` and `b ≥ 0`. -/
theorem eq_zero_of_smul_add_smul_mvEuler {n : ℕ} {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    {p : MvPolynomial (Fin n) ℝ} (h : c • p + b • mvEuler n p = 0) : p = 0 := by
  have hcomp : ∀ e, homogeneousComponent e p = 0 := by
    intro e
    have := congrArg (homogeneousComponent e) h
    rw [map_add, map_smul, map_smul, homogeneousComponent_mvEuler, smul_smul, ← add_smul,
      map_zero] at this
    have hpos : 0 < c + b * e := by
      have := mul_nonneg hb (Nat.cast_nonneg (α := ℝ) e)
      linarith
    exact (smul_eq_zero.mp this).resolve_left hpos.ne'
  rw [← sum_homogeneousComponent p]
  exact Finset.sum_eq_zero fun e _ => hcomp e

/-- `c + b E` is onto the real polynomials for `c > 0` and `b ≥ 0`: it acts on the homogeneous
component of degree `e` by `c + b e > 0`. -/
theorem exists_smul_add_smul_mvEuler_eq {n : ℕ} {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (q : MvPolynomial (Fin n) ℝ) : ∃ r, c • r + b • mvEuler n r = q := by
  refine ⟨∑ e ∈ Finset.range (q.totalDegree + 1),
    (c + b * e)⁻¹ • homogeneousComponent e q, ?_⟩
  rw [map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [← sum_homogeneousComponent q]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, mvEuler_of_isHomogeneous (homogeneousComponent_isHomogeneous e q), smul_smul,
    smul_smul, smul_smul, ← add_smul]
  have hpos : 0 < c + b * e := by
    have := mul_nonneg hb (Nat.cast_nonneg (α := ℝ) e)
    linarith
  have h1 : c * (c + b * e)⁻¹ + b * (c + b * e)⁻¹ * e = 1 := by
    linear_combination mul_inv_cancel₀ hpos.ne'
  rw [h1, one_smul]

/-- `E (xⱼ p) = xⱼ p + xⱼ E p`. -/
theorem mvEuler_X_mul {n : ℕ} (j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    mvEuler n (X j * p) = X j * p + X j * mvEuler n p := by
  classical
  simp only [mvEuler_apply, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_eq_single j]
    · rw [pderiv_X_self, mul_one, mul_comm]
    · intro i _ hij
      rw [pderiv_X_of_ne (Ne.symm hij), mul_zero, mul_zero]
    · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- `∂ᵢ E p = ∂ᵢ p + E ∂ᵢ p`. -/
theorem pderiv_mvEuler {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    pderiv i (mvEuler n p) = pderiv i p + mvEuler n (pderiv i p) := by
  classical
  simp only [mvEuler_apply, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_eq_single i]
    · rw [pderiv_X_self, mul_one]
    · intro j _ hij
      rw [pderiv_X_of_ne hij, mul_zero]
    · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    have := LinearMap.congr_fun (pderivEnd_commute n i j).eq p
    simp only [mul_apply_eq_comp, pderivEnd_apply] at this
    rw [this]

/-! ### The Euler operator on `R_{p,q}`-valued polynomials -/

section Clifford

variable {n : ℕ} (β : Fin n → ℝ)

/-- The Euler operator `E` on `R_{p,q}`-valued polynomials, acting on the polynomial factor. -/
def pseudoEuler : Module.End ℝ (PseudoCliffordPolynomial β) :=
  LinearMap.lTensor _ (mvEuler n)

theorem pseudoEuler_tmul (a : CliffordAlgebra (pseudoQuadraticForm β))
    (p : MvPolynomial (Fin n) ℝ) : pseudoEuler β (a ⊗ₜ p) = a ⊗ₜ mvEuler n p :=
  LinearMap.lTensor_tmul _ _ _ _

/-- `D̃ (a ⊗ p) = ∑ eᵢ⁻¹ a ⊗ ∂ᵢ p`. -/
theorem pseudoDirac_tmul (a : CliffordAlgebra (pseudoQuadraticForm β))
    (p : MvPolynomial (Fin n) ℝ) :
    pseudoDirac β (a ⊗ₜ p) = ∑ i, (pseudoBasisInv β i * a) ⊗ₜ pderiv i p := by
  simp [pseudoDirac, LinearMap.sum_apply]

/-- `x (a ⊗ p) = ∑ eⱼ a ⊗ xⱼ p`. -/
theorem pseudoPosition_mul_tmul (a : CliffordAlgebra (pseudoQuadraticForm β))
    (p : MvPolynomial (Fin n) ℝ) :
    pseudoPosition β * (a ⊗ₜ p) = ∑ j, (pseudoBasis β j * a) ⊗ₜ (X j * p) := by
  simp only [pseudoPosition, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul]

variable {β}

/-- `c + b E` on `R_{p,q}`-valued polynomials is `c + b E` on the polynomial factor. -/
theorem lTensor_smul_add_smul_mvEuler (c b : ℝ) (f : PseudoCliffordPolynomial β) :
    LinearMap.lTensor (CliffordAlgebra (pseudoQuadraticForm β))
      (c • LinearMap.id + b • mvEuler n) f = c • f + b • pseudoEuler β f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p => simp [pseudoEuler_tmul]
  | add f g hf hg => rw [map_add, hf, hg, map_add]; module

/-- `c f + b E f = 0` forces `f = 0` for `c > 0` and `b ≥ 0`. -/
theorem eq_zero_of_smul_add_smul_pseudoEuler {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    {f : PseudoCliffordPolynomial β} (h : c • f + b • pseudoEuler β f = 0) : f = 0 := by
  have hinj : Function.Injective
      (LinearMap.lTensor (CliffordAlgebra (pseudoQuadraticForm β))
        (c • LinearMap.id + b • mvEuler n)) := by
    refine Module.Flat.lTensor_preserves_injective_linearMap _ ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    exact eq_zero_of_smul_add_smul_mvEuler hc hb hp
  exact hinj (by rw [lTensor_smul_add_smul_mvEuler, h, map_zero])

/-- `c + b E` is onto the `R_{p,q}`-valued polynomials for `c > 0` and `b ≥ 0`. -/
theorem exists_smul_add_smul_pseudoEuler_eq {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (q : PseudoCliffordPolynomial β) : ∃ r, c • r + b • pseudoEuler β r = q := by
  have hs : Function.Surjective
      (c • (LinearMap.id : Module.End ℝ (MvPolynomial (Fin n) ℝ)) + b • mvEuler n) := fun p => by
    obtain ⟨r, hr⟩ := exists_smul_add_smul_mvEuler_eq hc hb p
    exact ⟨r, by simpa using hr⟩
  obtain ⟨r, hr⟩ := LinearMap.lTensor_surjective (CliffordAlgebra (pseudoQuadraticForm β)) hs q
  exact ⟨r, by rw [← lTensor_smul_add_smul_mvEuler, hr]⟩

/-- `eᵢ⁻¹ eⱼ + eⱼ eᵢ⁻¹ = 2 δᵢⱼ`. -/
theorem pseudoBasisInv_mul_pseudoBasis_add (hβ : ∀ i, β i ≠ 0) (i j : Fin n) :
    pseudoBasisInv β i * pseudoBasis β j + pseudoBasis β j * pseudoBasisInv β i =
      if i = j then 2 else 0 := by
  split_ifs with h
  · subst h
    rw [pseudoBasisInv_mul_pseudoBasis hβ, pseudoBasis_mul_pseudoBasisInv hβ, one_add_one_eq_two]
  · rw [pseudoBasisInv, smul_mul_assoc, mul_smul_comm, ← smul_add,
      pseudoBasis_mul_add_swap β h, smul_zero]

/-- **`D̃ (x f) + x D̃ f = n f + 2 E f`**, the pseudo-Euclidean form of the relation behind
`D(x m_{j−1}) = (2 − n − 2j) m_{j−1}` [BCRS89, §2, p. 299]. -/
theorem pseudoDirac_pseudoPosition_mul_add (hβ : ∀ i, β i ≠ 0)
    (f : PseudoCliffordPolynomial β) :
    pseudoDirac β (pseudoPosition β * f) + pseudoPosition β * pseudoDirac β f =
      (n : ℝ) • f + (2 : ℝ) • pseudoEuler β f := by
  classical
  induction f using TensorProduct.inductionOn with
  | add f g hf hg =>
      rw [mul_add, map_add, map_add, mul_add, map_add, smul_add, smul_add, add_add_add_comm, hf,
        hg]
      abel
  | tmul a p =>
      have hd : ∀ i j, pderiv i (X j * p) = X j * pderiv i p + if i = j then p else 0 := by
        intro i j
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        by_cases h : i = j
        · subst h
          simp
        · simp [pderiv_X_of_ne (Ne.symm h), h]
      rw [pseudoPosition_mul_tmul, map_sum, pseudoDirac_tmul, Finset.mul_sum]
      simp only [pseudoDirac_tmul, pseudoPosition_mul_tmul, hd, TensorProduct.tmul_add,
        Finset.sum_add_distrib, pseudoEuler_tmul, mvEuler_apply, TensorProduct.tmul_sum]
      have h2 : ∀ j : Fin n, ∑ i, (pseudoBasisInv β i * (pseudoBasis β j * a)) ⊗ₜ
          (if i = j then p else 0) = a ⊗ₜ[ℝ] p := by
        intro j
        rw [Finset.sum_eq_single j]
        · rw [← mul_assoc, pseudoBasisInv_mul_pseudoBasis hβ, one_mul]
          simp
        · intro i _ hij
          simp [hij]
        · simp
      have h3 : ∀ j : Fin n, ∑ i, (pseudoBasisInv β i * (pseudoBasis β j * a)) ⊗ₜ
          (X j * pderiv i p) + ∑ i, (pseudoBasis β j * (pseudoBasisInv β i * a)) ⊗ₜ
          (X j * pderiv i p) = (2 : ℝ) • (a ⊗ₜ[ℝ] (X j * pderiv j p)) := by
        intro j
        rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
        · rw [← TensorProduct.add_tmul, ← mul_assoc, ← mul_assoc, ← add_mul,
            pseudoBasisInv_mul_pseudoBasis_add hβ]
          simp only [↓reduceIte, two_mul, TensorProduct.add_tmul, two_smul]
        · intro i _ hij
          rw [← TensorProduct.add_tmul, ← mul_assoc, ← mul_assoc, ← add_mul,
            pseudoBasisInv_mul_pseudoBasis_add hβ]
          simp [hij]
        · simp
      rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_comm (f := fun i j =>
        (pseudoBasis β j * (pseudoBasisInv β i * a)) ⊗ₜ[ℝ] (X j * pderiv i p))]
      rw [add_right_comm, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => h3 j,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum,
        Nat.cast_smul_eq_nsmul, add_comm]

/-- `E (x f) = x f + x E f`. -/
theorem pseudoEuler_pseudoPosition_mul (f : PseudoCliffordPolynomial β) :
    pseudoEuler β (pseudoPosition β * f) =
      pseudoPosition β * f + pseudoPosition β * pseudoEuler β f := by
  induction f using TensorProduct.inductionOn with
  | add f g hf hg =>
      rw [mul_add, map_add, hf, hg, map_add, mul_add]
      abel
  | tmul a p =>
      rw [pseudoPosition_mul_tmul, map_sum, pseudoEuler_tmul, pseudoPosition_mul_tmul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pseudoEuler_tmul, mvEuler_X_mul, TensorProduct.tmul_add]

/-- `D̃ E f = E D̃ f + D̃ f`. -/
theorem pseudoDirac_pseudoEuler (f : PseudoCliffordPolynomial β) :
    pseudoDirac β (pseudoEuler β f) = pseudoEuler β (pseudoDirac β f) + pseudoDirac β f := by
  induction f using TensorProduct.inductionOn with
  | add f g hf hg =>
      rw [map_add, map_add, hf, hg, map_add, map_add]
      abel
  | tmul a p =>
      rw [pseudoEuler_tmul, pseudoDirac_tmul, pseudoDirac_tmul, map_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pseudoEuler_tmul, pderiv_mvEuler, TensorProduct.tmul_add, add_comm]

/-- `E (xˢ f) = xˢ (s f + E f)`. -/
theorem pseudoEuler_pseudoPosition_pow_mul (s : ℕ) (f : PseudoCliffordPolynomial β) :
    pseudoEuler β (pseudoPosition β ^ s * f) =
      pseudoPosition β ^ s * ((s : ℝ) • f + pseudoEuler β f) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [pow_succ', mul_assoc, pseudoEuler_pseudoPosition_mul, ih]
      simp only [mul_assoc, mul_add, mul_smul_comm]
      push_cast
      module

/-- The coefficient `c_s` in `D̃ (x^{s+1} m) = xˢ (c_s m + b_s E m)` for `D̃ m = 0`:
`n + s` for even `s`, `s + 1` for odd `s`. -/
def pseudoDiracPowerCoeff (n s : ℕ) : ℝ :=
  if Even s then (n : ℝ) + s else s + 1

/-- The coefficient `b_s` in `D̃ (x^{s+1} m) = xˢ (c_s m + b_s E m)`: `2` for even `s`, `0` for
odd `s`. -/
def pseudoDiracPowerEulerCoeff (s : ℕ) : ℝ :=
  if Even s then 2 else 0

theorem pseudoDiracPowerCoeff_pos {n : ℕ} (hn : 0 < n) (s : ℕ) :
    0 < pseudoDiracPowerCoeff n s := by
  unfold pseudoDiracPowerCoeff
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  split_ifs <;> positivity

theorem pseudoDiracPowerEulerCoeff_nonneg (s : ℕ) : 0 ≤ pseudoDiracPowerEulerCoeff s := by
  unfold pseudoDiracPowerEulerCoeff
  split_ifs <;> norm_num

/-- **`D̃ (x^{s+1} m) = xˢ (c_s m + b_s E m)`** for `D̃ m = 0`; for `m` homogeneous of degree
`d` this is `D̃ (x^{2i+1} m) = (n + 2d + 2i) x^{2i} m` and
`D̃ (x^{2i+2} m) = (2i + 2) x^{2i+1} m`. -/
theorem pseudoDirac_pseudoPosition_pow_succ_mul (hβ : ∀ i, β i ≠ 0) (s : ℕ)
    {m : PseudoCliffordPolynomial β} (hm : pseudoDirac β m = 0) :
    pseudoDirac β (pseudoPosition β ^ (s + 1) * m) = pseudoPosition β ^ s *
      (pseudoDiracPowerCoeff n s • m + pseudoDiracPowerEulerCoeff s • pseudoEuler β m) := by
  induction s with
  | zero =>
      have h := pseudoDirac_pseudoPosition_mul_add hβ m
      rw [hm, mul_zero, add_zero] at h
      simp [pseudoDiracPowerCoeff, pseudoDiracPowerEulerCoeff, h]
  | succ s ih =>
      have h := pseudoDirac_pseudoPosition_mul_add hβ (pseudoPosition β ^ (s + 1) * m)
      rw [ih, pseudoEuler_pseudoPosition_pow_mul] at h
      have hx : ∀ g : PseudoCliffordPolynomial β, pseudoPosition β * (pseudoPosition β ^ s * g) =
          pseudoPosition β ^ (s + 1) * g := fun g => by rw [← mul_assoc, ← pow_succ']
      rw [hx] at h
      rw [pow_succ' _ (s + 1), mul_assoc, eq_sub_of_add_eq h]
      unfold pseudoDiracPowerCoeff pseudoDiracPowerEulerCoeff
      simp only [mul_add, mul_smul_comm]
      rcases Nat.even_or_odd s with hs | hs
      · have hs' : ¬ Even (s + 1) := Nat.not_even_iff_odd.mpr hs.add_one
        simp only [hs, hs', ↓reduceIte]
        push_cast
        module
      · have hs' : Even (s + 1) := hs.add_one
        have hs'' : ¬ Even s := Nat.not_even_iff_odd.mpr hs
        simp only [hs', hs'', ↓reduceIte]
        push_cast
        module

/-- `c m + b E m` is again pseudo-monogenic when `m` is. -/
theorem pseudoDirac_smul_add_smul_pseudoEuler {c b : ℝ} {m : PseudoCliffordPolynomial β}
    (hm : pseudoDirac β m = 0) : pseudoDirac β (c • m + b • pseudoEuler β m) = 0 := by
  rw [map_add, map_smul, map_smul, pseudoDirac_pseudoEuler, hm, map_zero, add_zero, smul_zero,
    smul_zero, add_zero]

/-! ### Uniqueness of the pseudo-monogenic expansion -/

/-- **Uniqueness of the pseudo-monogenic expansion** [BCRS89, §4, (a)–(b), p. 301], `n ≥ 1`:
`∑_{j<N} xʲ pⱼ = 0` with every `D̃ pⱼ = 0` forces `pⱼ = 0` for `j < N`; no degree is needed. -/
theorem pseudoMonogenic_expansion_eq_zero (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) (N : ℕ)
    {p : ℕ → PseudoCliffordPolynomial β} (hp : ∀ j, pseudoDirac β (p j) = 0)
    (h : ∑ j ∈ Finset.range N, pseudoPosition β ^ j * p j = 0) : ∀ j < N, p j = 0 := by
  induction N generalizing p with
  | zero => intro j hj; omega
  | succ N ih =>
      rw [Finset.sum_range_succ'] at h
      have hD := congrArg (pseudoDirac β) h
      rw [map_add, map_sum, pow_zero, one_mul, hp 0, add_zero, map_zero] at hD
      simp only [pseudoDirac_pseudoPosition_pow_succ_mul hβ _ (hp _)] at hD
      have hq := ih (p := fun j => pseudoDiracPowerCoeff n j • p (j + 1) +
        pseudoDiracPowerEulerCoeff j • pseudoEuler β (p (j + 1)))
        (fun j => pseudoDirac_smul_add_smul_pseudoEuler (hp _)) hD
      have hsucc : ∀ j < N, p (j + 1) = 0 := fun j hj =>
        eq_zero_of_smul_add_smul_pseudoEuler (pseudoDiracPowerCoeff_pos hn j)
          (pseudoDiracPowerEulerCoeff_nonneg j) (hq j hj)
      have h0 : p 0 = 0 := by
        rw [Finset.sum_eq_zero fun j hj => by
          rw [hsucc j (Finset.mem_range.mp hj), mul_zero], zero_add, pow_zero, one_mul] at h
        exact h
      intro j hj
      rcases j with _ | j
      · exact h0
      · exact hsucc j (by omega)

/-- **Uniqueness of the pseudo-monogenic expansion**, as an equality of two expansions. -/
theorem pseudoMonogenic_expansion_unique (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) (N : ℕ)
    {p p' : ℕ → PseudoCliffordPolynomial β} (hp : ∀ j, pseudoDirac β (p j) = 0)
    (hp' : ∀ j, pseudoDirac β (p' j) = 0)
    (h : ∑ j ∈ Finset.range N, pseudoPosition β ^ j * p j =
      ∑ j ∈ Finset.range N, pseudoPosition β ^ j * p' j) : ∀ j < N, p j = p' j := by
  intro j hj
  refine sub_eq_zero.mp (pseudoMonogenic_expansion_eq_zero hβ hn N (p := fun j => p j - p' j)
    (fun j => by rw [map_sub, hp, hp', sub_zero]) ?_ j hj)
  simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]

/-! ### Homogeneous `R_{p,q}`-valued polynomials -/

variable (β) in
/-- The `R_{p,q}`-valued polynomials homogeneous of degree `k`, `R_{p,q} ⊗ P_k`. -/
def pseudoHomogeneous (k : ℕ) : Submodule ℝ (PseudoCliffordPolynomial β) :=
  LinearMap.range (LinearMap.lTensor (CliffordAlgebra (pseudoQuadraticForm β))
    (homogeneousSubmodule (Fin n) ℝ k).subtype)

theorem tmul_mem_pseudoHomogeneous {k : ℕ} (a : CliffordAlgebra (pseudoQuadraticForm β))
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous k) :
    a ⊗ₜ p ∈ pseudoHomogeneous β k :=
  ⟨a ⊗ₜ ⟨p, (mem_homogeneousSubmodule _ _).mpr hp⟩, rfl⟩

/-- Induction over `R_{p,q} ⊗ P_k`: pure tensors with a homogeneous polynomial factor, and
sums. -/
theorem pseudoHomogeneous_induction {k : ℕ}
    {P : (f : PseudoCliffordPolynomial β) → f ∈ pseudoHomogeneous β k → Prop}
    (htmul : ∀ a p (hp : MvPolynomial.IsHomogeneous p k),
      P (a ⊗ₜ p) (tmul_mem_pseudoHomogeneous a hp))
    (hadd : ∀ f g hf hg, P f hf → P g hg → P (f + g) (Submodule.add_mem _ hf hg))
    {f : PseudoCliffordPolynomial β} (hf : f ∈ pseudoHomogeneous β k) : P f hf := by
  obtain ⟨t, rfl⟩ := hf
  induction t using TensorProduct.inductionOn with
  | tmul a p => exact htmul a p.1 ((mem_homogeneousSubmodule _ _).mp p.2)
  | add s t hs ht =>
      have key : ∀ (x : PseudoCliffordPolynomial β) (hx : x ∈ pseudoHomogeneous β k),
          x = LinearMap.lTensor _ (homogeneousSubmodule (Fin n) ℝ k).subtype s +
            LinearMap.lTensor _ (homogeneousSubmodule (Fin n) ℝ k).subtype t → P x hx := by
        rintro x hx rfl
        exact hadd _ _ _ _ hs ht
      exact key _ _ (map_add _ s t)

/-- `E f = k f` on `R_{p,q} ⊗ P_k`. -/
theorem pseudoEuler_of_mem {k : ℕ} {f : PseudoCliffordPolynomial β}
    (hf : f ∈ pseudoHomogeneous β k) : pseudoEuler β f = (k : ℝ) • f := by
  induction hf using pseudoHomogeneous_induction with
  | htmul a p hp => rw [pseudoEuler_tmul, mvEuler_of_isHomogeneous hp, TensorProduct.tmul_smul]
  | hadd f g _ _ hf hg => rw [map_add, hf, hg, smul_add]

/-- `D̃` maps `R_{p,q} ⊗ P_{k+1}` into `R_{p,q} ⊗ P_k`. -/
theorem pseudoDirac_mem_pseudoHomogeneous {k : ℕ} {f : PseudoCliffordPolynomial β}
    (hf : f ∈ pseudoHomogeneous β (k + 1)) : pseudoDirac β f ∈ pseudoHomogeneous β k := by
  induction hf using pseudoHomogeneous_induction with
  | htmul a p hp =>
      rw [pseudoDirac_tmul]
      exact Submodule.sum_mem _ fun i _ => tmul_mem_pseudoHomogeneous _ (by simpa using hp.pderiv)
  | hadd f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg

/-- `D̃` kills the constants `R_{p,q} ⊗ P_0`. -/
theorem pseudoDirac_eq_zero_of_mem_zero {f : PseudoCliffordPolynomial β}
    (hf : f ∈ pseudoHomogeneous β 0) : pseudoDirac β f = 0 := by
  induction hf using pseudoHomogeneous_induction with
  | htmul a p hp =>
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      rw [pseudoDirac_tmul, hp]
      simp
  | hadd f g _ _ hf hg => rw [map_add, hf, hg, add_zero]

/-- `x` maps `R_{p,q} ⊗ P_k` into `R_{p,q} ⊗ P_{k+1}`. -/
theorem pseudoPosition_mul_mem {k : ℕ} {f : PseudoCliffordPolynomial β}
    (hf : f ∈ pseudoHomogeneous β k) : pseudoPosition β * f ∈ pseudoHomogeneous β (k + 1) := by
  induction hf using pseudoHomogeneous_induction with
  | htmul a p hp =>
      rw [pseudoPosition_mul_tmul]
      exact Submodule.sum_mem _ fun j _ => tmul_mem_pseudoHomogeneous _
        (by simpa [add_comm] using (isHomogeneous_X ℝ j).mul hp)
  | hadd f g _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg

/-! ### The pseudo-monogenic decompositions (a) and (b) -/

/-- **One step of the pseudo-monogenic decomposition**, `n ≥ 1`: every `f ∈ R_{p,q} ⊗ P_{k+1}` is
`m + x g` with `m ∈ R_{p,q} ⊗ P_{k+1}`, `D̃ m = 0`, and `g ∈ R_{p,q} ⊗ P_k`.  As in
[BCRS89, §2, p. 300], the pseudo-harmonic decomposition first, then each pseudo-harmonic `h` of
degree `k + 1` split as `h = m + x m'` with `m' = D̃ h / (n + 2k)`. -/
theorem exists_pseudoMonogenic_step (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) {k : ℕ}
    {f : PseudoCliffordPolynomial β} (hf : f ∈ pseudoHomogeneous β (k + 1)) :
    ∃ m g, m ∈ pseudoHomogeneous β (k + 1) ∧ pseudoDirac β m = 0 ∧
      g ∈ pseudoHomogeneous β k ∧ f = m + pseudoPosition β * g := by
  induction hf using pseudoHomogeneous_induction with
  | hadd f g _ _ hf hg =>
      obtain ⟨m, g₁, hm, hDm, hg₁, rfl⟩ := hf
      obtain ⟨m', g₂, hm', hDm', hg₂, rfl⟩ := hg
      refine ⟨m + m', g₁ + g₂, Submodule.add_mem _ hm hm', by rw [map_add, hDm, hDm', add_zero],
        Submodule.add_mem _ hg₁ hg₂, by rw [mul_add]; abel⟩
  | htmul a p hp =>
      obtain ⟨q, h, hq, hh, hker, rfl⟩ : ∃ q h,
          pseudoPosition β * (a ⊗ₜ q) ∈ pseudoHomogeneous β k ∧ h.IsHomogeneous (k + 1) ∧
            pseudoLaplacian β h = 0 ∧ p = pseudoRadiusSq β * q + h := by
        rcases k with _ | j
        · exact ⟨0, p, by simp, hp, pseudoLaplacian_eq_zero_of_lt hβ hp (by norm_num),
            by simp⟩
        · obtain ⟨q, h, hq, hh, hker, heq⟩ := exists_pseudoHarmonic_step hβ hn hp
          exact ⟨q, h, pseudoPosition_mul_mem (tmul_mem_pseudoHomogeneous a hq), hh, hker, heq⟩
      have hsplit : a ⊗ₜ (pseudoRadiusSq β * q + h) =
          pseudoPosition β * (pseudoPosition β * (a ⊗ₜ q)) + a ⊗ₜ h := by
        rw [← mul_assoc, pseudoPosition_mul_self, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          TensorProduct.tmul_add]
      have hc : ((n : ℝ) + 2 * k) ≠ 0 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      obtain ⟨m', hm'⟩ : ∃ m', m' = ((n : ℝ) + 2 * k)⁻¹ • pseudoDirac β (a ⊗ₜ h) := ⟨_, rfl⟩
      have hm'k : m' ∈ pseudoHomogeneous β k := hm' ▸
        Submodule.smul_mem _ _ (pseudoDirac_mem_pseudoHomogeneous
          (tmul_mem_pseudoHomogeneous a hh))
      have hDm' : pseudoDirac β m' = 0 := by
        rw [hm', map_smul, ← mul_apply_eq_comp, pseudoDirac_mul_self hβ,
          LinearMap.lTensor_tmul, hker, TensorProduct.tmul_zero, smul_zero]
      have hxm' : pseudoDirac β (pseudoPosition β * m') = ((n : ℝ) + 2 * k) • m' := by
        have := pseudoDirac_pseudoPosition_mul_add hβ m'
        rw [hDm', mul_zero, add_zero, pseudoEuler_of_mem hm'k, smul_smul, ← add_smul] at this
        exact this
      refine ⟨a ⊗ₜ h - pseudoPosition β * m', m' + pseudoPosition β * (a ⊗ₜ q),
        Submodule.sub_mem _ (tmul_mem_pseudoHomogeneous a hh) (pseudoPosition_mul_mem hm'k),
        ?_, Submodule.add_mem _ hm'k hq, ?_⟩
      · rw [map_sub, hxm', hm', smul_smul, mul_inv_cancel₀ hc, one_smul, sub_self]
      · rw [hsplit, mul_add]
        abel

/-- **The pseudo-monogenic decomposition (a)** [BCRS89, §4, (a), p. 301], `n ≥ 1`: a homogeneous
`f_k ∈ R_{p,q} ⊗ P_k` is `f_k = p̃_k + x p̃_{k−1} + ⋯ + xᵏ p̃_0` with `p̃_{k−j}` homogeneous of
degree `k − j` and `D̃ p̃_{k−j} = 0`; here `p j` stands for `p̃_{k−j}`.  Unique by
`pseudoMonogenic_expansion_unique`. -/
theorem exists_pseudoMonogenic_decomposition (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) (k : ℕ)
    {f : PseudoCliffordPolynomial β} (hf : f ∈ pseudoHomogeneous β k) :
    ∃ p : ℕ → PseudoCliffordPolynomial β,
      (∀ j, p j ∈ pseudoHomogeneous β (k - j) ∧ pseudoDirac β (p j) = 0) ∧
        f = ∑ j ∈ Finset.range (k + 1), pseudoPosition β ^ j * p j := by
  classical
  induction k generalizing f with
  | zero =>
      refine ⟨fun j => if j = 0 then f else 0, fun j => ?_, by simp⟩
      by_cases hj : j = 0
      · subst hj
        exact ⟨by simpa using hf, by simpa using pseudoDirac_eq_zero_of_mem_zero hf⟩
      · simp [hj]
  | succ k ih =>
      obtain ⟨m, g, hm, hDm, hg, rfl⟩ := exists_pseudoMonogenic_step hβ hn hf
      obtain ⟨p, hp, rfl⟩ := ih hg
      refine ⟨fun j => if j = 0 then m else p (j - 1), fun j => ?_, ?_⟩
      · rcases j with _ | j
        · exact ⟨by simpa using hm, by simpa using hDm⟩
        · simpa using hp j
      · rw [Finset.sum_range_succ' _ (k + 1), Finset.mul_sum, add_comm m]
        simp only [↓reduceIte, pow_zero, one_mul, Nat.add_one_ne_zero, Nat.add_sub_cancel]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ', mul_assoc]

variable (β) in
/-- The polynomials with a pseudo-monogenic expansion of length `N`,
`{∑_{j<N} xʲ pⱼ : D̃ pⱼ = 0}`. -/
def pseudoMonogenicExpansions (N : ℕ) : Submodule ℝ (PseudoCliffordPolynomial β) where
  carrier := {f | ∃ p : ℕ → PseudoCliffordPolynomial β, (∀ j, pseudoDirac β (p j) = 0) ∧
    f = ∑ j ∈ Finset.range N, pseudoPosition β ^ j * p j}
  add_mem' := by
    rintro f g ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, fun j => by simp [hp, hq], by simp [mul_add, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, fun j => by simp, by simp⟩
  smul_mem' := by
    rintro c f ⟨p, hp, rfl⟩
    exact ⟨c • p, fun j => by simp [hp], by simp [Finset.smul_sum, mul_smul_comm]⟩

theorem pseudoMonogenicExpansions_mono {N M : ℕ} (h : N ≤ M) :
    pseudoMonogenicExpansions β N ≤ pseudoMonogenicExpansions β M := by
  classical
  rintro f ⟨p, hp, rfl⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨fun j => if j < N then p j else 0, fun j => ?_, ?_⟩
  · by_cases hj : j < N <;> simp [hj, hp]
  · rw [Finset.sum_range_add]
    have h2 : ∀ j, ¬ N + j < N := fun j => by omega
    simp only [h2, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]

/-- **The pseudo-monogenic decomposition (b)** [BCRS89, §4, (b), p. 301], `n ≥ 1`: every
`R_{p,q}`-valued polynomial `f`, not necessarily homogeneous, is `∑_{j<N} xʲ pⱼ` with
`D̃ pⱼ = 0`, each homogeneous component decomposed by (a).  Unique by
`pseudoMonogenic_expansion_unique`. -/
theorem exists_pseudoMonogenic_expansion (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    (f : PseudoCliffordPolynomial β) :
    ∃ N, ∃ p : ℕ → PseudoCliffordPolynomial β, (∀ j, pseudoDirac β (p j) = 0) ∧
      f = ∑ j ∈ Finset.range N, pseudoPosition β ^ j * p j := by
  suffices h : ∃ N, f ∈ pseudoMonogenicExpansions β N by
    obtain ⟨N, p, hp, hf⟩ := h
    exact ⟨N, p, hp, hf⟩
  induction f using TensorProduct.inductionOn with
  | add f g hf hg =>
      obtain ⟨N, hN⟩ := hf
      obtain ⟨M, hM⟩ := hg
      exact ⟨N + M, Submodule.add_mem _ (pseudoMonogenicExpansions_mono (by omega) hN)
        (pseudoMonogenicExpansions_mono (by omega) hM)⟩
  | tmul a p =>
      refine ⟨p.totalDegree + 1, ?_⟩
      have hp : a ⊗ₜ p = ∑ d ∈ Finset.range (p.totalDegree + 1),
          a ⊗ₜ[ℝ] homogeneousComponent d p := by
        rw [← TensorProduct.tmul_sum, sum_homogeneousComponent]
      rw [hp]
      refine Submodule.sum_mem _ fun d hd => pseudoMonogenicExpansions_mono
        (Finset.mem_range.mp hd) ?_
      obtain ⟨q, hq, heq⟩ := exists_pseudoMonogenic_decomposition hβ hn d
        (tmul_mem_pseudoHomogeneous a (homogeneousComponent_isHomogeneous d p))
      exact ⟨q, fun j => (hq j).2, heq⟩

/-- Every `R_{p,q}`-valued polynomial is `m + x q` with `D̃ m = 0`. -/
theorem exists_pseudoMonogenic_add_pseudoPosition_mul (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    (f : PseudoCliffordPolynomial β) :
    ∃ m q, pseudoDirac β m = 0 ∧ f = m + pseudoPosition β * q := by
  obtain ⟨N, p, hp, rfl⟩ := exists_pseudoMonogenic_expansion hβ hn f
  rcases N with _ | N
  · exact ⟨0, 0, map_zero _, by simp⟩
  · refine ⟨p 0, ∑ j ∈ Finset.range N, pseudoPosition β ^ j * p (j + 1), hp 0, ?_⟩
    rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ', mul_assoc]

/-! ### The inverses of §5 (b)–(c) -/

/-- `Δ̃` is onto the real polynomials, `n ≥ 1`: `q(∂)` is onto (`fischerOperator_surjective`) and
`q(∂) T = T Δ̃`. -/
theorem pseudoLaplacian_surjective (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) :
    Function.Surjective (pseudoLaplacian β) := by
  intro u
  have hc : ∀ i, pseudoScaling β i ≠ 0 := pseudoScaling_ne_zero hβ
  obtain ⟨H, hH⟩ := fischerOperator_surjective (signedForm_ne_zero hβ hn)
    (diagonalScaling (pseudoScaling β) u)
  refine ⟨diagonalScaling (fun i => (pseudoScaling β i)⁻¹) H, diagonalScaling_injective hc ?_⟩
  rw [← fischerOperator_signedForm hβ, diagonalScaling_inv_comp hc, hH]

/-- **The inverse of the pseudo-Laplacian (§5 (b))** [BCRS89, §5, (b), p. 302], `n ≥ 1`: for every
real polynomial `f` exactly one `g = r̃² g'` has `Δ̃ g = f`.  The pseudo-Euclidean form of the
procedure `IL` (`existsUnique_polynomialLaplacian_eq`). -/
theorem existsUnique_pseudoLaplacian_eq (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    (f : MvPolynomial (Fin n) ℝ) :
    ∃! g, (∃ g', g = pseudoRadiusSq β * g') ∧ pseudoLaplacian β g = f := by
  have hc : ∀ i, pseudoScaling β i ≠ 0 := pseudoScaling_ne_zero hβ
  have hinj := diagonalScaling_injective hc
  obtain ⟨H, hH⟩ := fischerOperator_surjective (signedForm_ne_zero hβ hn)
    (diagonalScaling (pseudoScaling β) f)
  obtain ⟨G, K, hK, rfl⟩ := exists_fischer_decomposition_all (signedForm_isHomogeneous β)
    (signedForm_ne_zero hβ hn) H
  have hT : ∀ g', diagonalScaling (pseudoScaling β) (pseudoRadiusSq β * g') =
      signedForm β * diagonalScaling (pseudoScaling β) g' := fun g' => by
    rw [map_mul, diagonalScaling_pseudoRadiusSq]
  have hG : pseudoLaplacian β (pseudoRadiusSq β *
      diagonalScaling (fun i => (pseudoScaling β i)⁻¹) G) = f := by
    refine hinj ?_
    rw [← fischerOperator_signedForm hβ, hT, diagonalScaling_inv_comp hc, ← hH, map_add, hK,
      add_zero]
  refine ⟨_, ⟨⟨_, rfl⟩, hG⟩, ?_⟩
  rintro g ⟨⟨g', rfl⟩, hg⟩
  have hdiff : pseudoLaplacian β (pseudoRadiusSq β *
      (g' - diagonalScaling (fun i => (pseudoScaling β i)⁻¹) G)) = 0 := by
    rw [mul_sub, map_sub, hg, hG, sub_self]
  have h0 := (pseudoLaplacian_eq_zero_iff hβ _).mp hdiff
  rw [hT] at h0
  have h1 := mul_eq_zero_of_fischerOperator_mul_eq_zero h0
  have h2 : diagonalScaling (pseudoScaling β)
      (g' - diagonalScaling (fun i => (pseudoScaling β i)⁻¹) G) = 0 :=
    (mul_eq_zero.mp h1).resolve_left (signedForm_ne_zero hβ hn)
  rw [← map_zero (diagonalScaling (pseudoScaling β))] at h2
  rw [sub_eq_zero.mp (hinj h2)]

/-- `D̃` is onto the `R_{p,q}`-valued polynomials, `n ≥ 1`: `D̃² = Δ̃` and `Δ̃` is onto. -/
theorem pseudoDirac_surjective (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) :
    Function.Surjective (pseudoDirac β) := by
  intro f
  obtain ⟨w, hw⟩ := LinearMap.lTensor_surjective (CliffordAlgebra (pseudoQuadraticForm β))
    (pseudoLaplacian_surjective hβ hn) f
  exact ⟨pseudoDirac β w, by rw [← mul_apply_eq_comp, pseudoDirac_mul_self hβ, hw]⟩

/-- `D̃ (x q) = 0` forces `x q = 0`: two pseudo-monogenic expansions of `x q`. -/
theorem pseudoPosition_mul_eq_zero_of_pseudoDirac_eq_zero (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    {q : PseudoCliffordPolynomial β} (h : pseudoDirac β (pseudoPosition β * q) = 0) :
    pseudoPosition β * q = 0 := by
  classical
  obtain ⟨N, p, hp, rfl⟩ := exists_pseudoMonogenic_expansion hβ hn q
  have hu := pseudoMonogenic_expansion_unique hβ hn (N + 1)
    (p := fun j => if j = 0 then pseudoPosition β *
      ∑ j ∈ Finset.range N, pseudoPosition β ^ j * p j else 0)
    (p' := fun j => if j = 0 then 0 else p (j - 1))
    (fun j => by split_ifs; exacts [h, map_zero _])
    (fun j => by split_ifs; exacts [map_zero _, hp _]) (by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_one_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add,
        pow_zero, one_mul, Nat.add_sub_cancel, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', mul_assoc]) 0 (by omega)
  simpa using hu

/-- **The inverse of the pseudo-Dirac operator (§5 (c))** [BCRS89, §5, (c), p. 302], `n ≥ 1`: for
every `R_{p,q}`-valued polynomial `f` exactly one `g = x g'` has `D̃ g = f` (printed there as
`Δ̃ ğ₁ = f`, a misprint for `D̃ ğ₁ = f`).  The pseudo-Euclidean form of the procedure `ID`
(`existsUnique_polynomialDirac_eq`). -/
theorem existsUnique_pseudoDirac_eq (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    (f : PseudoCliffordPolynomial β) :
    ∃! g, (∃ g', g = pseudoPosition β * g') ∧ pseudoDirac β g = f := by
  obtain ⟨g₀, hg₀⟩ := pseudoDirac_surjective hβ hn f
  obtain ⟨m, q, hm, rfl⟩ := exists_pseudoMonogenic_add_pseudoPosition_mul hβ hn g₀
  have hq : pseudoDirac β (pseudoPosition β * q) = f := by rw [← hg₀, map_add, hm, zero_add]
  refine ⟨pseudoPosition β * q, ⟨⟨q, rfl⟩, hq⟩, ?_⟩
  rintro g ⟨⟨q', rfl⟩, hq'⟩
  have h0 := pseudoPosition_mul_eq_zero_of_pseudoDirac_eq_zero hβ hn
    (q := q' - q) (by rw [mul_sub, map_sub, hq', hq, sub_self])
  rwa [mul_sub, sub_eq_zero] at h0

/-- **The printed §5 (c) fails** [BCRS89, §5, (c), p. 302]: for `f = 1`, of degree `m = 0`, no
polynomial `g̃₁ = x g̃₁'` of degree `m + 1 = 1` has `Δ̃ g̃₁ = f`, as printed: `Δ̃` kills every
polynomial of degree `1`. -/
theorem not_exists_pseudoLaplacian_eq_one_printed (hβ : ∀ i, β i ≠ 0) :
    ¬ ∃ g ∈ pseudoHomogeneous β (0 + 1), (∃ g', g = pseudoPosition β * g') ∧
      LinearMap.lTensor _ (pseudoLaplacian β) g = 1 := by
  rintro ⟨g, hg, -, hΔ⟩
  have h0 : LinearMap.lTensor _ (pseudoLaplacian β) g = 0 := by
    clear hΔ
    induction hg using pseudoHomogeneous_induction with
    | htmul a p hp => rw [LinearMap.lTensor_tmul, pseudoLaplacian_eq_zero_of_lt hβ hp (by omega),
        TensorProduct.tmul_zero]
    | hadd f g _ _ hf hg => rw [map_add, hf, hg, add_zero]
  have := Algebra.TensorProduct.includeRight_injective (A := CliffordAlgebra (pseudoQuadraticForm β))
    (B := MvPolynomial (Fin n) ℝ) (algebraMap ℝ _).injective
    (a₁ := 1) (a₂ := 0) (by rw [map_one, map_zero, ← hΔ, h0])
  exact one_ne_zero this

/-! ### The pseudo-polymonogenic decompositions (c) and (d) -/

/-- `∑_{j < l T} F j = ∑_{t < T} ∑_{s < l} F (l t + s)`. -/
theorem sum_range_mul_eq_sum_sum {M : Type*} [AddCommMonoid M] (F : ℕ → M) (l T : ℕ) :
    ∑ j ∈ Finset.range (l * T), F j =
      ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range l, F (l * t + s) := by
  induction T with
  | zero => simp
  | succ T ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- `D̃^{s+1} (xˢ m) = 0` for `D̃ m = 0`. -/
theorem pseudoDirac_pow_succ_pseudoPosition_pow_mul (hβ : ∀ i, β i ≠ 0) (s : ℕ)
    {m : PseudoCliffordPolynomial β} (hm : pseudoDirac β m = 0) :
    (pseudoDirac β ^ (s + 1)) (pseudoPosition β ^ s * m) = 0 := by
  induction s generalizing m with
  | zero => simpa using hm
  | succ s ih =>
      rw [pow_succ, mul_apply_eq_comp, pseudoDirac_pseudoPosition_pow_succ_mul hβ s hm]
      exact ih (pseudoDirac_smul_add_smul_pseudoEuler hm)

/-- `D̃ˡ (xˢ m) = 0` for `D̃ m = 0` and `s < l`. -/
theorem pseudoDirac_pow_pseudoPosition_pow_mul_of_lt (hβ : ∀ i, β i ≠ 0) {s l : ℕ}
    (hsl : s < l) {m : PseudoCliffordPolynomial β} (hm : pseudoDirac β m = 0) :
    (pseudoDirac β ^ l) (pseudoPosition β ^ s * m) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hsl
  rw [show s + d + 1 = d + (s + 1) by omega, pow_add, mul_apply_eq_comp,
    pseudoDirac_pow_succ_pseudoPosition_pow_mul hβ s hm, map_zero]

/-- `D̃ˡ w = 0` forces `w = ∑_{s<l} xˢ pₛ` with `D̃ pₛ = 0`, `n ≥ 1`: by induction on `l`, solving
`D̃ (x^{s+1} r) = xˢ q` within `ker D̃` (`exists_smul_add_smul_pseudoEuler_eq`). -/
theorem mem_pseudoMonogenicExpansions_of_pseudoDirac_pow (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    (l : ℕ) {w : PseudoCliffordPolynomial β} (hw : (pseudoDirac β ^ l) w = 0) :
    w ∈ pseudoMonogenicExpansions β l := by
  classical
  induction l generalizing w with
  | zero =>
      rw [pow_zero, one_apply_eq_self] at hw
      rw [hw]
      exact Submodule.zero_mem _
  | succ l ih =>
      rw [pow_succ, mul_apply_eq_comp] at hw
      obtain ⟨q, hq, hDw⟩ := ih hw
      have hr : ∀ s, ∃ r, pseudoDirac β r = 0 ∧ pseudoDiracPowerCoeff n s • r +
          pseudoDiracPowerEulerCoeff s • pseudoEuler β r = q s := by
        intro s
        obtain ⟨r, hr⟩ := exists_smul_add_smul_pseudoEuler_eq (pseudoDiracPowerCoeff_pos hn s)
          (pseudoDiracPowerEulerCoeff_nonneg s) (q s)
        refine ⟨r, ?_, hr⟩
        have hD := congrArg (pseudoDirac β) hr
        rw [map_add, map_smul, map_smul, pseudoDirac_pseudoEuler, hq, smul_add, add_comm,
          add_assoc, ← add_smul, add_comm] at hD
        refine eq_zero_of_smul_add_smul_pseudoEuler (c := pseudoDiracPowerCoeff n s +
          pseudoDiracPowerEulerCoeff s) (b := pseudoDiracPowerEulerCoeff s) ?_
          (pseudoDiracPowerEulerCoeff_nonneg s) ?_
        · linarith [pseudoDiracPowerCoeff_pos hn s, pseudoDiracPowerEulerCoeff_nonneg s]
        · rw [← hD]
          module
      choose r hDr hrq using hr
      obtain ⟨u, hu⟩ : ∃ u, u = ∑ s ∈ Finset.range l, pseudoPosition β ^ (s + 1) * r s :=
        ⟨_, rfl⟩
      have hDu : pseudoDirac β u = pseudoDirac β w := by
        rw [hu, hDw, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [pseudoDirac_pseudoPosition_pow_succ_mul hβ s (hDr s), hrq]
      refine ⟨fun j => if j = 0 then w - u else r (j - 1), fun j => ?_, ?_⟩
      · rcases j with _ | j
        · simp [hDu]
        · simpa using hDr j
      · rw [Finset.sum_range_succ']
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, one_mul]
        rw [← hu, add_sub_cancel]

/-- **The pseudo-polymonogenic decomposition (d)** [BCRS89, §4, (d), p. 301], `n ≥ 1`, `l ≥ 1`:
every `R_{p,q}`-valued polynomial is `f = ∑_{t<T} x^{l t} v_t` with `D̃ˡ v_t = 0`, the terms of
its pseudo-monogenic expansion (b) bracketed together `l` by `l` as in [BCRS89, §3, p. 300]. -/
theorem exists_pseudoPolymonogenic_expansion (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) {l : ℕ}
    (hl : 0 < l) (f : PseudoCliffordPolynomial β) :
    ∃ T, ∃ v : ℕ → PseudoCliffordPolynomial β, (∀ t, (pseudoDirac β ^ l) (v t) = 0) ∧
      f = ∑ t ∈ Finset.range T, pseudoPosition β ^ (l * t) * v t := by
  obtain ⟨N, p, hp, rfl⟩ := exists_pseudoMonogenic_expansion hβ hn f
  obtain ⟨p', hp', heq⟩ := pseudoMonogenicExpansions_mono (β := β)
    (show N ≤ l * N from Nat.le_mul_of_pos_left N hl) ⟨p, hp, rfl⟩
  refine ⟨N, fun t => ∑ s ∈ Finset.range l, pseudoPosition β ^ s * p' (l * t + s),
    fun t => ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun s hs =>
      pseudoDirac_pow_pseudoPosition_pow_mul_of_lt hβ (Finset.mem_range.mp hs) (hp' _)
  · rw [heq, sum_range_mul_eq_sum_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pow_add, mul_assoc]

/-- `xˢ` maps `R_{p,q} ⊗ P_d` into `R_{p,q} ⊗ P_{d+s}`. -/
theorem pseudoPosition_pow_mul_mem {d : ℕ} (s : ℕ) {f : PseudoCliffordPolynomial β}
    (hf : f ∈ pseudoHomogeneous β d) :
    pseudoPosition β ^ s * f ∈ pseudoHomogeneous β (d + s) := by
  induction s with
  | zero => simpa using hf
  | succ s ih =>
      rw [pow_succ', mul_assoc, ← add_assoc]
      exact pseudoPosition_mul_mem ih

/-- **The pseudo-polymonogenic decomposition (c)** [BCRS89, §4, (c), p. 301], `n ≥ 1`, `l ≥ 1`:
a homogeneous `f_k ∈ R_{p,q} ⊗ P_k` is `f_k = v_k + xˡ v_{k−l} + x^{2l} v_{k−2l} + ⋯` with
`v_{k−lt}` homogeneous of degree `k − l t` and `D̃ˡ v_{k−lt} = 0`; here `v t` stands for
`v_{k−lt}` (and is `0` once `l t > k`).  Unique by `pseudoPolymonogenic_expansion_unique`. -/
theorem exists_pseudoPolymonogenic_decomposition (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) {l : ℕ}
    (hl : 0 < l) (k : ℕ) {f : PseudoCliffordPolynomial β} (hf : f ∈ pseudoHomogeneous β k) :
    ∃ v : ℕ → PseudoCliffordPolynomial β,
      (∀ t, v t ∈ pseudoHomogeneous β (k - l * t) ∧ (pseudoDirac β ^ l) (v t) = 0) ∧
        f = ∑ t ∈ Finset.range (k + 1), pseudoPosition β ^ (l * t) * v t := by
  classical
  obtain ⟨p, hp, rfl⟩ := exists_pseudoMonogenic_decomposition hβ hn k hf
  set p' : ℕ → PseudoCliffordPolynomial β := fun j => if j ≤ k then p j else 0 with hp'_def
  have hp'D : ∀ j, pseudoDirac β (p' j) = 0 := fun j => by
    by_cases hj : j ≤ k <;> simp [hp'_def, hj, (hp j).2]
  refine ⟨fun t => ∑ s ∈ Finset.range l, pseudoPosition β ^ s * p' (l * t + s),
    fun t => ⟨?_, ?_⟩, ?_⟩
  · refine Submodule.sum_mem _ fun s _ => ?_
    by_cases hj : l * t + s ≤ k
    · have := pseudoPosition_pow_mul_mem s (hp (l * t + s)).1
      rw [show k - (l * t + s) + s = k - l * t by omega] at this
      simpa [hp'_def, hj] using this
    · simp [hp'_def, hj]
  · rw [map_sum]
    exact Finset.sum_eq_zero fun s hs =>
      pseudoDirac_pow_pseudoPosition_pow_mul_of_lt hβ (Finset.mem_range.mp hs) (hp'D _)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left (k + 1) hl)
    rw [← Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm]
    simp_rw [← mul_assoc, ← pow_add]
    rw [← sum_range_mul_eq_sum_sum (fun j => pseudoPosition β ^ j * p' j), hd,
      Finset.sum_range_add _ (k + 1) d]
    have h2 : ∀ i, p' (k + 1 + i) = 0 := fun i => by
      simp [hp'_def, show ¬ k + 1 + i ≤ k by omega]
    simp only [h2, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [hp'_def, this]

/-- **Uniqueness of the pseudo-polymonogenic expansion** [BCRS89, §4, (c)–(d), p. 301],
`n ≥ 1`: `∑_{t<T} x^{l t} v_t = 0` with every `D̃ˡ v_t = 0` forces `v_t = 0` for `t < T`.  Each
`v_t` is `∑_{s<l} xˢ p_{t,s}` with `D̃ p_{t,s} = 0`
(`mem_pseudoMonogenicExpansions_of_pseudoDirac_pow`), and the `x^{l t + s} p_{t,s}` form one
pseudo-monogenic expansion. -/
theorem pseudoPolymonogenic_expansion_eq_zero (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) {l : ℕ} (T : ℕ)
    {v : ℕ → PseudoCliffordPolynomial β} (hv : ∀ t, (pseudoDirac β ^ l) (v t) = 0)
    (h : ∑ t ∈ Finset.range T, pseudoPosition β ^ (l * t) * v t = 0) : ∀ t < T, v t = 0 := by
  choose p hp hpv using fun t => mem_pseudoMonogenicExpansions_of_pseudoDirac_pow hβ hn l (hv t)
  have hdiv : ∀ t s, s < l → (l * t + s) / l = t ∧ (l * t + s) % l = s := fun t s hs => by
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  have hsum : ∑ j ∈ Finset.range (l * T), pseudoPosition β ^ j * p (j / l) (j % l) = 0 := by
    rw [sum_range_mul_eq_sum_sum, ← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hpv t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨h1, h2⟩ := hdiv t s (Finset.mem_range.mp hs)
    rw [h1, h2, pow_add, mul_assoc]
  have hzero := pseudoMonogenic_expansion_eq_zero hβ hn (l * T)
    (p := fun j => p (j / l) (j % l)) (fun j => hp _ _) hsum
  intro t ht
  rw [hpv t]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hsl := Finset.mem_range.mp hs
  obtain ⟨h1, h2⟩ := hdiv t s hsl
  have := hzero (l * t + s) (by nlinarith)
  simp only [h1, h2] at this
  rw [this, mul_zero]

/-- **Uniqueness of the pseudo-polymonogenic expansion**, as an equality of two expansions. -/
theorem pseudoPolymonogenic_expansion_unique (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) {l : ℕ} (T : ℕ)
    {v v' : ℕ → PseudoCliffordPolynomial β} (hv : ∀ t, (pseudoDirac β ^ l) (v t) = 0)
    (hv' : ∀ t, (pseudoDirac β ^ l) (v' t) = 0)
    (h : ∑ t ∈ Finset.range T, pseudoPosition β ^ (l * t) * v t =
      ∑ t ∈ Finset.range T, pseudoPosition β ^ (l * t) * v' t) : ∀ t < T, v t = v' t := by
  intro t ht
  refine sub_eq_zero.mp (pseudoPolymonogenic_expansion_eq_zero hβ hn T
    (v := fun t => v t - v' t) (fun t => by rw [map_sub, hv, hv', sub_zero]) ?_ t ht)
  simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]

/-! ### The degrees of §5 (b)–(c) -/

/-- **`E p = k p` forces `p` homogeneous of degree `k`**: the component of degree `d ≠ k` satisfies
`d p_d = k p_d`. -/
theorem isHomogeneous_of_mvEuler_eq {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (h : mvEuler n p = (k : ℝ) • p) : p.IsHomogeneous k := by
  classical
  have hcomp : ∀ d, d ≠ k → homogeneousComponent d p = 0 := fun d hd => by
    have := congrArg (homogeneousComponent d) h
    rw [homogeneousComponent_mvEuler, map_smul, ← sub_eq_zero, ← sub_smul] at this
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hd))
  have hp : p = homogeneousComponent k p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [Finset.sum_eq_single k (fun d _ hd => hcomp d hd)]
    intro hk
    exact homogeneousComponent_eq_zero k p (by simpa using hk)
  rw [hp]
  exact homogeneousComponent_isHomogeneous k p

/-- **`E f = k f` forces `f ∈ R_{p,q} ⊗ P_k`**: by flatness the kernel of `1 ⊗ (E − k)` is
`R_{p,q} ⊗ ker (E − k)`, and `ker (E − k) = P_k`. -/
theorem mem_pseudoHomogeneous_of_pseudoEuler_eq {k : ℕ} {f : PseudoCliffordPolynomial β}
    (h : pseudoEuler β f = (k : ℝ) • f) : f ∈ pseudoHomogeneous β k := by
  set L : Module.End ℝ (MvPolynomial (Fin n) ℝ) := mvEuler n - (k : ℝ) • LinearMap.id with hL
  have hker : LinearMap.ker L = homogeneousSubmodule (Fin n) ℝ k := by
    ext p
    rw [LinearMap.mem_ker, mem_homogeneousSubmodule, hL, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    exact ⟨isHomogeneous_of_mvEuler_eq, mvEuler_of_isHomogeneous⟩
  have hf : f ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor ℝ
      (CliffordAlgebra (pseudoQuadraticForm β)) L) := by
    rw [LinearMap.mem_ker]
    change LinearMap.lTensor _ L f = 0
    rw [hL, LinearMap.lTensor_sub, LinearMap.sub_apply, ← pseudoEuler, h, LinearMap.lTensor_smul,
      LinearMap.smul_apply, LinearMap.lTensor_id, LinearMap.id_apply, sub_self]
  rw [Module.Flat.ker_lTensor_eq, hker] at hf
  exact hf

/-- **The degree of the inverse of `D̃` (§5 (c))** [BCRS89, §5, (c), p. 302], `n ≥ 1`: for `f` homogeneous
of degree `m`, the unique `g = x g'` with `D̃ g = f` is homogeneous of degree `m + 1`. `g₂ = E g − (m + 1) g`
is again `x (E g' − m g')` and `D̃ g₂ = E f + f − (m + 1) f = 0`, so `g₂ = 0` by uniqueness. -/
theorem mem_pseudoHomogeneous_of_pseudoDirac_eq (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) {m : ℕ}
    {f : PseudoCliffordPolynomial β} (hf : f ∈ pseudoHomogeneous β m) {g g' : PseudoCliffordPolynomial β}
    (hg : g = pseudoPosition β * g') (hD : pseudoDirac β g = f) : g ∈ pseudoHomogeneous β (m + 1) := by
  set g₂ := pseudoEuler β g - ((m + 1 : ℕ) : ℝ) • g with hg₂
  have hform : g₂ = pseudoPosition β * (pseudoEuler β g' - (m : ℝ) • g') := by
    rw [hg₂, hg, pseudoEuler_pseudoPosition_mul, mul_sub, mul_smul_comm]
    push_cast
    module
  have hD₂ : pseudoDirac β g₂ = 0 := by
    rw [hg₂, map_sub, map_smul, pseudoDirac_pseudoEuler, hD, pseudoEuler_of_mem hf, Nat.cast_succ]
    module
  have h0 := (existsUnique_pseudoDirac_eq hβ hn 0).unique ⟨⟨_, hform⟩, hD₂⟩
    ⟨⟨0, (mul_zero _).symm⟩, map_zero _⟩
  refine mem_pseudoHomogeneous_of_pseudoEuler_eq ?_
  rw [hg₂, sub_eq_zero] at h0
  exact h0

end Clifford

/-- `E (r̃² p) = r̃² (2 p + E p)`. -/
theorem mvEuler_pseudoRadiusSq_mul {n : ℕ} (β : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    mvEuler n (pseudoRadiusSq β * p) = pseudoRadiusSq β * ((2 : ℝ) • p + mvEuler n p) := by
  simp only [pseudoRadiusSq, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : C (β i) * X i ^ 2 * p = (β i) • (X i * (X i * p)) := by
    rw [MvPolynomial.smul_eq_C_mul]; ring
  rw [h, map_smul, mvEuler_X_mul, mvEuler_X_mul, MvPolynomial.smul_eq_C_mul, two_smul]
  ring

/-- `Δ̃ E p = E Δ̃ p + 2 Δ̃ p`. -/
theorem pseudoLaplacian_mvEuler {n : ℕ} (β : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    pseudoLaplacian β (mvEuler n p) = mvEuler n (pseudoLaplacian β p) + (2 : ℝ) • pseudoLaplacian β p := by
  simp only [pseudoLaplacian_apply, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mvEuler, map_add, pderiv_mvEuler]
  module

/-- **The degree of the inverse of `Δ̃` (§5 (b))** [BCRS89, §5, (b), p. 302], `n ≥ 1`: for `f` homogeneous of
degree `m`, the unique `g = r̃² g'` with `Δ̃ g = f` is homogeneous of degree `m + 2`. -/
theorem isHomogeneous_of_pseudoLaplacian_eq {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    {m : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous m) {g g' : MvPolynomial (Fin n) ℝ}
    (hg : g = pseudoRadiusSq β * g') (hD : pseudoLaplacian β g = f) : g.IsHomogeneous (m + 2) := by
  set g₂ := mvEuler n g - ((m + 2 : ℕ) : ℝ) • g with hg₂
  have hform : g₂ = pseudoRadiusSq β * (mvEuler n g' - (m : ℝ) • g') := by
    rw [hg₂, hg, mvEuler_pseudoRadiusSq_mul, mul_sub, mul_add]
    simp only [mul_smul_comm]
    push_cast
    module
  have hD₂ : pseudoLaplacian β g₂ = 0 := by
    rw [hg₂, map_sub, map_smul, pseudoLaplacian_mvEuler, hD, mvEuler_of_isHomogeneous hf]
    push_cast
    module
  have h0 := (existsUnique_pseudoLaplacian_eq hβ hn 0).unique ⟨⟨_, hform⟩, hD₂⟩
    ⟨⟨0, (mul_zero _).symm⟩, map_zero _⟩
  refine isHomogeneous_of_mvEuler_eq ?_
  rw [hg₂, sub_eq_zero] at h0
  exact h0

end CliffordAnalysis
