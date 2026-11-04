/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.CliffordHermiteOperator
public import ClassicalAnalysis.DiagonalCompact


/-!
# The Clifford–Hermite oscillator `∂ D₊ + D₊ ∂`

On the Hilbert sum `L² = L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n}) = ⨁̂_{(s,k)} H_s(M_k)` of
`Spherical/HermiteCompleteness.lean`, `D₊ ∂` and `∂ D₊` act on `H_s(M_k)` by `C(s)` and `C(s + 1)`
(`Ball/CliffordHermiteOperator.lean`, [DSS92, III.1.2.3, Remark to Theorem 6, p. 307]). Their sum
acts by `C(s) + C(s + 1) = 2(s + k) + n`, twice the degree of `H_s(M_k)` plus `n`:

* `positionPowerDiracConstant_succ_add` — `C(s + 1) + C(s) = 2(s + k) + n`;
* `hermiteOscillatorL2`, `closure_polynomialOperator_hermite_add`,
  `isSelfAdjoint_hermiteOscillatorL2` — **`∂ D₊ + D₊ ∂` on the polynomials is essentially
  self-adjoint**, its closure the diagonal operator with eigenvalue `2(s + k) + n` on `H_s(M_k)`;
* `norm_sq_le_inner_hermiteOscillatorL2` — `∂ D₊ + D₊ ∂ ≥ n`;
* `exists_mem_graph_hermiteOscillatorL2_smul_iff` — the eigenvalues are exactly the `2d + n`;
* `hermiteOscillatorResolvent`, `norm_hermiteOscillatorResolvent_le`,
  `hermiteOscillatorL2_hermiteOscillatorResolvent` — the resolvent `(N − λ)⁻¹`, `λ < n`, of norm
  at most `1/(n − λ)`, a right inverse of `N − λ`;
* `isCompactOperator_hermiteOscillatorResolvent` — **`∂ D₊ + D₊ ∂` has compact resolvent**: the
  pieces `H_s(M_k)` are finite-dimensional and `2(s + k) + n → ∞` along the cofinite filter of
  `ℕ × ℕ` (`ClassicalAnalysis/DiagonalCompact.lean`).
* `hermiteOscillatorPolynomialOperator_apply` — **`∂ D₊ + D₊ ∂ = −2Δ + 2E + n`** on the Clifford
  polynomials, `E` the Euler operator, from `∂² = −Δ` and `∂ x + x ∂ = −2E − n`;
* `hermiteOscillatorPolynomialOperator_comp_creation_sub`,
  `hermiteOscillatorPolynomialOperator_comp_dirac_sub` — **the ladder relations**
  `N D₊ − D₊ N = 2 D₊` and `N ∂ − ∂ N = −2 ∂` on the polynomials: `D₊` and `∂` raise and lower
  the eigenvalue by `2`, checked on the spanning family `H_s(M)`.

Not in the source, which treats `D₊ ∂` alone; its eigenvalue `2p` has infinite multiplicity for
`n ≥ 2` (`not_exists_finiteDimensional_eigenvectors_hermiteOperatorL2`), so its resolvent is not
compact, while every eigenvalue of the sum has finite multiplicity.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped LinearPMap

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- **The eigenvalues of `∂ D₊ + D₊ ∂`**: `C(s + 1) + C(s) = 2(s + k) + n`. -/
theorem positionPowerDiracConstant_succ_add (k s : ℕ) :
    positionPowerDiracConstant n k (s + 1) + positionPowerDiracConstant n k s =
      2 * (s + k : ℝ) + n := by
  unfold positionPowerDiracConstant
  by_cases hs : Even s <;> simp only [hs, Nat.even_add_one, not_true_eq_false,
    not_false_eq_true, ↓reduceIte] <;> push_cast <;> ring

/-- The eigenvalue `2(s + k) + n` of `∂ D₊ + D₊ ∂` on `H_s(M_k)`. -/
def hermiteOscillatorEigenvalue (n : ℕ) (i : ℕ × ℕ) : ℝ := 2 * (i.1 + i.2 : ℝ) + n

variable (n) in
/-- **The Clifford–Hermite oscillator** `∂ D₊ + D₊ ∂` on `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`: the
diagonal operator with eigenvalue `2(s + k) + n` on `H_s(M_k)`. -/
def hermiteOscillatorL2 : CliffordGaussianL2 n →ₗ.[ℝ] CliffordGaussianL2 n :=
  hermiteDiagonalL2 n (hermiteOscillatorEigenvalue n)

/-- **`∂ D₊ + D₊ ∂` on the polynomials is essentially self-adjoint**, `n ≥ 1`, with closure
`hermiteOscillatorL2`. -/
theorem closure_polynomialOperator_hermite_add (hn : 0 < n) :
    (polynomialOperator (cliffordGaussianL2Realize n) (cliffordGaussianL2Realize n)
      (hermiteDualPolynomialOperator n + hermitePolynomialOperator n)).closure =
        hermiteOscillatorL2 n :=
  closure_polynomialOperator_eq_hermiteDiagonalL2 hn _ _ fun s k _ hM => by
    rw [LinearMap.add_apply, hermiteDualPolynomialOperator_cliffordHermite s hM,
      hermitePolynomialOperator_cliffordHermite s hM, ← add_smul,
      positionPowerDiracConstant_succ_add, hermiteOscillatorEigenvalue]

/-- **`∂ D₊ + D₊ ∂` is self-adjoint**, `n ≥ 1`. -/
theorem isSelfAdjoint_hermiteOscillatorL2 (hn : 0 < n) : IsSelfAdjoint (hermiteOscillatorL2 n) :=
  isSelfAdjoint_hermiteDiagonalL2 hn _

/-- **`∂ D₊ + D₊ ∂ ≥ n`**: `⟪N f, f⟫ ≥ n ‖f‖²`, `n ≥ 1`. -/
theorem norm_sq_le_inner_hermiteOscillatorL2 (hn : 0 < n) (f : (hermiteOscillatorL2 n).domain) :
    (n : ℝ) * ‖(f : CliffordGaussianL2 n)‖ ^ 2 ≤
      inner ℝ (hermiteOscillatorL2 n f) (f : CliffordGaussianL2 n) := by
  have hH := cliffordHermiteL2_isHilbertSum (n := n) hn
  have h := hasSum_inner_starProjection_of_isHilbertSum hH (hermiteOscillatorL2 n f) f
  have hP : ∀ i, (cliffordHermiteL2 n i).starProjection (hermiteOscillatorL2 n f) =
      hermiteOscillatorEigenvalue n i •
        (cliffordHermiteL2 n i).starProjection (f : CliffordGaussianL2 n) := fun i =>
    starProjection_diagonalOperator cliffordHermiteL2_orthogonalFamily _ f i
  simp_rw [hP, real_inner_smul_left] at h
  have h0 := (hasSum_norm_sq_starProjection_of_isHilbertSum hH (f : CliffordGaussianL2 n)).mul_left
    (n : ℝ)
  refine hasSum_le (fun i => ?_) h0 h
  rw [real_inner_self_eq_norm_sq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simp only [hermiteOscillatorEigenvalue]
  have := Nat.cast_nonneg (α := ℝ) i.1
  have := Nat.cast_nonneg (α := ℝ) i.2
  linarith

/-- **The point spectrum of `∂ D₊ + D₊ ∂`**, `n ≥ 1`: the eigenvalues are exactly the `2d + n`,
`d ∈ ℕ`, twice the degree `d = s + k` of `H_s(M_k)` plus `n`. -/
theorem exists_mem_graph_hermiteOscillatorL2_smul_iff (hn : 0 < n) (c : ℝ) :
    (∃ f ≠ 0, (f, c • f) ∈ (hermiteOscillatorL2 n).graph) ↔ ∃ d : ℕ, c = 2 * d + n := by
  rw [hermiteOscillatorL2, exists_mem_graph_hermiteDiagonalL2_smul_iff hn]
  constructor
  · rintro ⟨s, k, M, -, -, h⟩
    exact ⟨s + k, by rw [← h, hermiteOscillatorEigenvalue]; push_cast; ring⟩
  · rintro ⟨d, rfl⟩
    have hpos : 0 < Module.finrank ℝ (homogeneousMonogenicSubmodule n 0) := by
      rw [finrank_homogeneousMonogenic_closedForm hn]
      exact Nat.mul_pos (Nat.pow_pos two_pos) (Nat.choose_pos (by omega))
    obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
      (M := homogeneousMonogenicSubmodule n 0)).1 (by exact hpos)
    exact ⟨d, 0, x, x.2, fun h => hx (Subtype.ext h), by simp [hermiteOscillatorEigenvalue]⟩

theorem tendsto_hermiteOscillatorEigenvalue :
    Tendsto (hermiteOscillatorEigenvalue n) cofinite atTop := by
  refine tendsto_atTop.2 fun b => eventually_cofinite.2 ?_
  refine ((Finset.range (⌈b⌉₊ + 1) ×ˢ Finset.range (⌈b⌉₊ + 1) : Finset (ℕ × ℕ)).finite_toSet).subset
    fun i hi => ?_
  simp only [Set.mem_ofPred_eq, not_le, hermiteOscillatorEigenvalue] at hi
  have h1 := Nat.cast_nonneg (α := ℝ) i.1
  have h2 := Nat.cast_nonneg (α := ℝ) i.2
  have h3 := Nat.cast_nonneg (α := ℝ) n
  have hb := Nat.le_ceil b
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  constructor
  · have : (i.1 : ℝ) < ⌈b⌉₊ + 1 := by linarith
    exact_mod_cast this
  · have : (i.2 : ℝ) < ⌈b⌉₊ + 1 := by linarith
    exact_mod_cast this

/-- The resolvent multiplier `t ↦ 1/(max(t, n) − λ)`. -/
def hermiteOscillatorResolventMultiplier (n : ℕ) (lam t : ℝ) : ℝ := (max t n - lam)⁻¹

theorem abs_hermiteOscillatorResolventMultiplier_le {lam : ℝ} (hl : lam < n) (t : ℝ) :
    |hermiteOscillatorResolventMultiplier n lam t| ≤ ((n : ℝ) - lam)⁻¹ := by
  have h1 : 0 < (n : ℝ) - lam := by linarith
  have h2 : (n : ℝ) - lam ≤ max t n - lam := by linarith [le_max_right t (n : ℝ)]
  rw [hermiteOscillatorResolventMultiplier, abs_of_pos (inv_pos.2 (h1.trans_le h2))]
  exact inv_anti₀ h1 h2

variable (n) in
/-- **The resolvent** `(∂ D₊ + D₊ ∂ − λ)⁻¹` for `λ < n`. -/
def hermiteOscillatorResolvent (lam : ℝ) (f : CliffordGaussianL2 n) : CliffordGaussianL2 n :=
  diagonalCalc (cliffordHermiteL2 n) (hermiteOscillatorEigenvalue n)
    (hermiteOscillatorResolventMultiplier n lam) f

theorem norm_hermiteOscillatorResolvent_le (hn : 0 < n) {lam : ℝ} (hl : lam < n)
    (f : CliffordGaussianL2 n) :
    ‖hermiteOscillatorResolvent n lam f‖ ≤ ((n : ℝ) - lam)⁻¹ * ‖f‖ :=
  norm_diagonalCalc_le (cliffordHermiteL2_isHilbertSum hn) _
    (abs_hermiteOscillatorResolventMultiplier_le hl) f

theorem hermiteOscillatorResolventMultiplier_eigenvalue (lam : ℝ) (i : ℕ × ℕ) :
    hermiteOscillatorResolventMultiplier n lam (hermiteOscillatorEigenvalue n i) =
      (hermiteOscillatorEigenvalue n i - lam)⁻¹ := by
  rw [hermiteOscillatorResolventMultiplier, max_eq_left]
  simp only [hermiteOscillatorEigenvalue]
  have := Nat.cast_nonneg (α := ℝ) i.1
  have := Nat.cast_nonneg (α := ℝ) i.2
  linarith

/-- **`(∂ D₊ + D₊ ∂ − λ)⁻¹` inverts `∂ D₊ + D₊ ∂ − λ`**, `λ < n`: it maps into the domain and
`N (N − λ)⁻¹ f = f + λ (N − λ)⁻¹ f`. -/
theorem hermiteOscillatorL2_hermiteOscillatorResolvent (hn : 0 < n) {lam : ℝ} (hl : lam < n)
    (f : CliffordGaussianL2 n) :
    (hermiteOscillatorResolvent n lam f, f + lam • hermiteOscillatorResolvent n lam f) ∈
      (hermiteOscillatorL2 n).graph := by
  have hH := cliffordHermiteL2_isHilbertSum (n := n) hn
  have hne : ∀ i, hermiteOscillatorEigenvalue n i - lam ≠ 0 := fun i => by
    simp only [hermiteOscillatorEigenvalue]
    have := Nat.cast_nonneg (α := ℝ) i.1
    have := Nat.cast_nonneg (α := ℝ) i.2
    linarith
  have hP : ∀ i, (cliffordHermiteL2 n i).starProjection (hermiteOscillatorResolvent n lam f) =
      (hermiteOscillatorEigenvalue n i - lam)⁻¹ • (cliffordHermiteL2 n i).starProjection f :=
    fun i => by
      rw [hermiteOscillatorResolvent, starProjection_diagonalCalc hH _
        (abs_hermiteOscillatorResolventMultiplier_le hl),
        hermiteOscillatorResolventMultiplier_eigenvalue]
  have hproj : ∀ i, (cliffordHermiteL2 n i).starProjection
      (f + lam • hermiteOscillatorResolvent n lam f) = hermiteOscillatorEigenvalue n i •
        (cliffordHermiteL2 n i).starProjection (hermiteOscillatorResolvent n lam f) := fun i => by
    rw [map_add, map_smul, hP, smul_smul, smul_smul]
    have h : hermiteOscillatorEigenvalue n i * (hermiteOscillatorEigenvalue n i - lam)⁻¹ =
        1 + lam * (hermiteOscillatorEigenvalue n i - lam)⁻¹ := by
      field_simp [hne i]; ring
    rw [h, add_smul, one_smul]
  refine (mem_graph_diagonalOperator_iff _ hH).2 ⟨?_, hproj⟩
  exact (hasSum_norm_sq_starProjection_of_isHilbertSum hH
    (f + lam • hermiteOscillatorResolvent n lam f)).summable.congr fun i => by rw [hproj]

/-- **The Clifford–Hermite oscillator has compact resolvent**: `(∂ D₊ + D₊ ∂ − λ)⁻¹` is a compact
operator for `λ < n`, `n ≥ 1` — the eigenvalue `2(s + k) + n` has finite multiplicity, unlike the
eigenvalues `2p` of `D₊ ∂` alone. -/
theorem isCompactOperator_hermiteOscillatorResolvent (hn : 0 < n) {lam : ℝ} (hl : lam < n) :
    IsCompactOperator (hermiteOscillatorResolvent n lam) := by
  refine isCompactOperator_diagonalCalc (cliffordHermiteL2_isHilbertSum hn) _
    (abs_hermiteOscillatorResolventMultiplier_le hl) ?_
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ (-lam) (tendsto_hermiteOscillatorEigenvalue (n := n)))
  refine h.congr fun i => ?_
  simp [hermiteOscillatorResolventMultiplier_eigenvalue, sub_eq_add_neg]

/-! ## The ladder relations on the polynomials -/

variable (n) in
/-- `N = ∂ D₊ + D₊ ∂` on Clifford polynomials. -/
def hermiteOscillatorPolynomialOperator : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  hermiteDualPolynomialOperator n + hermitePolynomialOperator n

/-- `N H_s(M) = (2(s + k) + n) H_s(M)` for `M ∈ M_k`. -/
theorem hermiteOscillatorPolynomialOperator_cliffordHermite (s : ℕ) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    hermiteOscillatorPolynomialOperator n (cliffordHermite s M) =
      (2 * (s + k : ℝ) + n) • cliffordHermite s M := by
  rw [hermiteOscillatorPolynomialOperator, LinearMap.add_apply,
    hermiteDualPolynomialOperator_cliffordHermite s hM, hermitePolynomialOperator_cliffordHermite s hM,
    ← add_smul, positionPowerDiracConstant_succ_add]

/-- **`∂ D₊ + D₊ ∂ = −2Δ + 2E + n`** on the Clifford polynomials, `E` the Euler operator: from
`∂² = −Δ` and `∂ x + x ∂ = −2E − n`; the Ornstein–Uhlenbeck form of `N`. -/
theorem hermiteOscillatorPolynomialOperator_apply (P : CliffordPolynomial n) :
    hermiteOscillatorPolynomialOperator n P =
      (-2 : ℝ) • polynomialLaplacian P + (2 : ℝ) • polynomialEuler P + (n : ℝ) • P := by
  have h1 := polynomialDirac_sq P
  have h2 := polynomialDirac_polynomialPosition_anticomm P
  have hsub : polynomialDirac (polynomialDirac P - polynomialPosition P) =
      polynomialDirac (polynomialDirac P) - polynomialDirac (polynomialPosition P) := by
    simpa [polynomialDiracLinearMap_apply] using
      map_sub polynomialDiracLinearMap (polynomialDirac P) (polynomialPosition P)
  have h3 : polynomialDirac (polynomialPosition P) =
      -((2 : ℕ) • polynomialEuler P) - n • P - polynomialPosition (polynomialDirac P) := by
    rw [← h2]; abel
  simp only [hermiteOscillatorPolynomialOperator, LinearMap.add_apply, hermiteDualPolynomialOperator,
    LinearMap.comp_apply, polynomialDiracLinearMap_apply, hermiteCreationLinearMap_apply,
    hermitePolynomialOperator_apply]
  rw [hsub, h1, h3, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  module

/-- **The ladder relation for `D₊`**: `N D₊ − D₊ N = 2 D₊` on the Clifford polynomials, `n ≥ 1`;
`D₊` raises the eigenvalue of `N` by `2`. -/
theorem hermiteOscillatorPolynomialOperator_comp_creation_sub (hn : 0 < n) :
    hermiteOscillatorPolynomialOperator n ∘ₗ hermiteCreationLinearMap n -
        hermiteCreationLinearMap n ∘ₗ hermiteOscillatorPolynomialOperator n =
      (2 : ℝ) • hermiteCreationLinearMap n := by
  refine LinearMap.ext_on (span_cliffordHermiteSet hn) ?_
  rintro _ ⟨s, k, M, hM, rfl⟩
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [hermiteOscillatorPolynomialOperator_cliffordHermite s hM, map_smul,
    hermiteCreationLinearMap_cliffordHermite, map_neg,
    hermiteOscillatorPolynomialOperator_cliffordHermite (s + 1) hM]
  push_cast
  module

/-- **The ladder relation for `∂`**: `N ∂ − ∂ N = −2 ∂` on the Clifford polynomials, `n ≥ 1`;
`∂` lowers the eigenvalue of `N` by `2`. -/
theorem hermiteOscillatorPolynomialOperator_comp_dirac_sub (hn : 0 < n) :
    hermiteOscillatorPolynomialOperator n ∘ₗ polynomialDiracLinearMap -
        polynomialDiracLinearMap ∘ₗ hermiteOscillatorPolynomialOperator n =
      (-2 : ℝ) • (polynomialDiracLinearMap : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n) := by
  refine LinearMap.ext_on (span_cliffordHermiteSet hn) ?_
  rintro _ ⟨s, k, M, hM, rfl⟩
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [hermiteOscillatorPolynomialOperator_cliffordHermite s hM, map_smul,
    polynomialDiracLinearMap_apply]
  rcases s with _ | s
  · have h0 : polynomialDirac M = 0 := hMm
    simp [cliffordHermite_zero, h0]
  · rw [polynomialDirac_cliffordHermite_succ hMh hMm s, map_neg, map_smul,
      hermiteOscillatorPolynomialOperator_cliffordHermite s hM]
    push_cast
    module

end CliffordAnalysis
