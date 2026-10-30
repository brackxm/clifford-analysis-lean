/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.CliffordHermiteOscillator
public import CliffordAnalysis.Polynomial.MonogenicDimension
public import CliffordAnalysis.Polynomial.HomogeneousDimension


/-!
# The semigroup of the Clifford–Hermite oscillator and its trace

For the Clifford–Hermite oscillator `N = ∂ D₊ + D₊ ∂` of `Ball/CliffordHermiteOscillator.lean`,
with eigenvalue `2(s + k) + n` on `H_s(M_k)`:

* `finrank_cliffordHermiteL2` — **`dim H_s(M_k) = dim M_k = 2ⁿ C(n + k − 2, k)`**, `n ≥ 1`:
  `M ↦ H_s(M)` is injective on `M_k`, and the dimension of `M_k` is
  `Polynomial/MonogenicDimension.lean`'s;
* `hermiteOscillatorSemigroup`, `isCompactOperator_hermiteOscillatorSemigroup` — `e^{−tN}`, a
  compact operator for `t > 0`;
* `hasSum_finrank_mul_exp_hermiteOscillatorEigenvalue` — **the trace of `e^{−tN}`**:
  `∑_{s,k} dim H_s(M_k) e^{−t(2(s + k) + n)} = (sinh t)^{−n}`, from
  `∑_k C(n + k − 2, k) qᵏ = (1 − q)^{−(n − 1)}` (`hasSum_choose_add_sub_two_mul_pow`) at `q = e^{−2t}`.
* `hermiteOscillatorSemigroup_add`, `norm_hermiteOscillatorSemigroup_le` — `e^{−sN} e^{−tN} =
  e^{−(s+t)N}` and `‖e^{−tN}‖ ≤ e^{−nt}`;
* `sum_finrank_cliffordHermiteL2_eq` — **the multiplicity of `2d + n`**: the pieces `H_s(M_k)`,
  `s + k = d`, have total dimension `2ⁿ C(n + d − 1, d)`, that of the degree-`d` Clifford polynomials;
* `norm_hermiteOscillatorSemigroup_sub_le` — **the spectral gap**:
  `‖e^{−tN} f − e^{−nt} P₀ f‖ ≤ e^{−(n + 2)t} ‖f‖`, `P₀` the projection onto `H₀(M₀)`.

Not in the source. The trace is the sum over the pieces of the Hilbert sum, equivalently over an
orthonormal basis adapted to it; its independence of the basis is not formalized. It equals
`2ⁿ (2 sinh t)^{−n}`, `2ⁿ` the dimension of `Cl_{0,n}` and `1/(2 sinh t)` the trace of `e^{−tH}` for
the oscillator of `Analysis/Gaussian/OscillatorCompact.lean` (`hasSum_inner_oscillatorSemigroup`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

/-- **`dim H_s(M_k) = dim M_k = 2ⁿ C(n + k − 2, k)`**, `n ≥ 1`: `M ↦ H_s(M)` is injective on `M_k`. -/
theorem finrank_cliffordHermiteL2 (hn : 0 < n) (s k : ℕ) :
    Module.finrank ℝ (cliffordHermiteL2 n (s, k)) = 2 ^ n * (n + k - 2).choose k := by
  set L := cliffordGaussianL2Realize n ∘ₗ cliffordHermiteStep n ^ s
  have hinj : Function.Injective (L ∘ₗ (homogeneousMonogenicSubmodule n k).subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun M hM => ?_
    by_contra h0
    exact cliffordGaussianL2Realize_cliffordHermite_ne_zero hn s M.2
      (fun h => h0 (Subtype.ext h)) hM
  have hmap : cliffordHermiteL2 n (s, k) =
      LinearMap.range (L ∘ₗ (homogeneousMonogenicSubmodule n k).subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  rw [hmap, LinearMap.finrank_range_of_inj hinj]
  exact finrank_homogeneousMonogenic_closedForm hn k

/-- `∑_k C(n + k − 2, k) qᵏ = (1 − q)^{−(n − 1)}` for `0 ≤ q < 1`, `n ≥ 1`. -/
theorem hasSum_choose_add_sub_two_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (hn : 0 < n) :
    HasSum (fun k : ℕ => ((n + k - 2).choose k : ℝ) * q ^ k) ((1 - q)⁻¹ ^ (n - 1)) := by
  rcases n with _ | _ | m
  · omega
  · simp only [zero_add, Nat.sub_self, pow_zero]
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    funext k
    rcases k with _ | k
    · simp
    · simp [show 1 + (k + 1) - 2 = k by omega]
  · have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) m
      (r := q) (by rwa [Real.norm_eq_abs, abs_of_nonneg hq0])
    convert h using 1
    · funext k
      rw [show m + 2 + k - 2 = k + m by omega, Nat.choose_symm_add]
    · rw [show m + 2 - 1 = m + 1 by omega, one_div, inv_pow]

/-- The multiplier `λ ↦ e^{−t max(λ, n)}`. -/
def hermiteOscillatorHeatMultiplier (n : ℕ) (t lam : ℝ) : ℝ := Real.exp (-(t * max lam n))

theorem abs_hermiteOscillatorHeatMultiplier_le {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    |hermiteOscillatorHeatMultiplier n t lam| ≤ 1 := by
  rw [hermiteOscillatorHeatMultiplier, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff,
    neg_nonpos]
  exact mul_nonneg ht ((Nat.cast_nonneg n).trans (le_max_right _ _))

theorem hermiteOscillatorHeatMultiplier_eigenvalue (t : ℝ) (i : ℕ × ℕ) :
    hermiteOscillatorHeatMultiplier n t (hermiteOscillatorEigenvalue n i) =
      Real.exp (-(t * hermiteOscillatorEigenvalue n i)) := by
  rw [hermiteOscillatorHeatMultiplier, max_eq_left]
  simp only [hermiteOscillatorEigenvalue]
  have := Nat.cast_nonneg (α := ℝ) i.1
  have := Nat.cast_nonneg (α := ℝ) i.2
  linarith

variable (n) in
/-- **The semigroup** `e^{−tN}`, `N = ∂ D₊ + D₊ ∂`, `t ≥ 0`. -/
def hermiteOscillatorSemigroup (t : ℝ) (f : CliffordGaussianL2 n) : CliffordGaussianL2 n :=
  diagonalCalc (cliffordHermiteL2 n) (hermiteOscillatorEigenvalue n)
    (hermiteOscillatorHeatMultiplier n t) f

/-- **`e^{−tN}` is a compact operator** for `t > 0`, `n ≥ 1`. -/
theorem isCompactOperator_hermiteOscillatorSemigroup (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (hermiteOscillatorSemigroup n t) := by
  refine isCompactOperator_diagonalCalc (cliffordHermiteL2_isHilbertSum hn) _
    (abs_hermiteOscillatorHeatMultiplier_le ht.le) ?_
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((tendsto_hermiteOscillatorEigenvalue (n := n)).const_mul_atTop ht))
  exact h.congr fun i => by
    simp [hermiteOscillatorHeatMultiplier_eigenvalue]

/-- **The trace of `e^{−tN}`**, `n ≥ 1`, `t > 0`:
`∑_{s,k} dim H_s(M_k) e^{−t(2(s + k) + n)} = (sinh t)^{−n}`. -/
theorem hasSum_finrank_mul_exp_hermiteOscillatorEigenvalue (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    HasSum (fun i : ℕ × ℕ => (Module.finrank ℝ (cliffordHermiteL2 n i) : ℝ) *
      Real.exp (-(t * hermiteOscillatorEigenvalue n i))) ((Real.sinh t)⁻¹ ^ n) := by
  set q := Real.exp (-(2 * t))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg := hasSum_geometric_of_lt_one hq0 hq
  have hc := hasSum_choose_add_sub_two_mul_pow hq0 hq hn
  have hs1 : Summable fun s : ℕ => ‖q ^ s‖ := by simpa using hg.summable
  have hs2 : Summable fun k : ℕ => ‖((n + k - 2).choose k : ℝ) * q ^ k‖ :=
    hc.summable.congr fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hprod := hg.mul hc (summable_mul_of_summable_norm hs1 hs2)
  have hconst := hprod.mul_left (2 ^ n * Real.exp (-(n * t)))
  have hval : 2 ^ n * Real.exp (-(n * t)) * ((1 - q)⁻¹ * (1 - q)⁻¹ ^ (n - 1)) =
      (Real.sinh t)⁻¹ ^ n := by
    have hem : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have hq' : q = Real.exp (-t) ^ 2 := by
      simp only [q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hn' : Real.exp (-(n * t)) = Real.exp (-t) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h1 : 1 - Real.exp (-t) ^ 2 ≠ 0 := by
      have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      nlinarith [Real.exp_pos (-t)]
    have hs : Real.sinh t = (Real.exp (-t))⁻¹ * (1 - Real.exp (-t) ^ 2) / 2 := by
      have he := Real.exp_pos (-t)
      rw [Real.sinh_eq, show Real.exp t = (Real.exp (-t))⁻¹ by rw [Real.exp_neg, inv_inv]]
      generalize Real.exp (-t) = E at he ⊢
      field_simp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hn', hq', Nat.succ_sub_one, ← pow_succ', hs, ← mul_pow, ← mul_pow]
    congr 1
    have he := Real.exp_pos (-t)
    generalize Real.exp (-t) = E at he h1 ⊢
    field_simp
  rw [hval] at hconst
  refine hconst.congr_fun fun i => ?_
  obtain ⟨s, k⟩ := i
  rw [finrank_cliffordHermiteL2 hn s k, hermiteOscillatorEigenvalue]
  simp only [q]
  push_cast
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have : Real.exp (-(t * (2 * (s + k : ℝ) + n))) =
      Real.exp (-(n * t)) * (Real.exp (s * -(2 * t)) * Real.exp (k * -(2 * t))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-! ## The semigroup law and the spectral gap -/

theorem abs_hermiteOscillatorHeatMultiplier_le_exp {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    |hermiteOscillatorHeatMultiplier n t lam| ≤ Real.exp (-(n * t)) := by
  rw [hermiteOscillatorHeatMultiplier, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff,
    mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) ht

/-- **The semigroup law** `e^{−sN} e^{−tN} = e^{−(s + t)N}`, `n ≥ 1`. -/
theorem hermiteOscillatorSemigroup_add (hn : 0 < n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (f : CliffordGaussianL2 n) :
    hermiteOscillatorSemigroup n s (hermiteOscillatorSemigroup n t f) =
      hermiteOscillatorSemigroup n (s + t) f := by
  rw [hermiteOscillatorSemigroup, hermiteOscillatorSemigroup, hermiteOscillatorSemigroup,
    ← diagonalCalc_mul (cliffordHermiteL2_isHilbertSum hn) _ (abs_hermiteOscillatorHeatMultiplier_le hs)
      (abs_hermiteOscillatorHeatMultiplier_le ht)]
  congr 1
  funext lam
  rw [hermiteOscillatorHeatMultiplier, hermiteOscillatorHeatMultiplier, hermiteOscillatorHeatMultiplier,
    ← Real.exp_add]
  congr 1; ring

/-- **`‖e^{−tN} f‖ ≤ e^{−nt} ‖f‖`**, `n ≥ 1`, `t ≥ 0`. -/
theorem norm_hermiteOscillatorSemigroup_le (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (f : CliffordGaussianL2 n) :
    ‖hermiteOscillatorSemigroup n t f‖ ≤ Real.exp (-(n * t)) * ‖f‖ :=
  norm_diagonalCalc_le (cliffordHermiteL2_isHilbertSum hn) _
    (abs_hermiteOscillatorHeatMultiplier_le_exp ht) f

/-- The multiplier of `e^{−tN} − e^{−nt} P₀`: zero at the ground state, `e^{−tλ}` above it. -/
def hermiteOscillatorGapMultiplier (n : ℕ) (t lam : ℝ) : ℝ :=
  if lam ≤ n then 0 else Real.exp (-(t * max lam (n + 2)))

theorem abs_hermiteOscillatorGapMultiplier_le {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    |hermiteOscillatorGapMultiplier n t lam| ≤ Real.exp (-((n + 2) * t)) := by
  rw [hermiteOscillatorGapMultiplier]
  split_ifs
  · simpa using (Real.exp_pos _).le
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) ht

/-- **The spectral gap of `N`**: `‖e^{−tN} f − e^{−nt} P₀ f‖ ≤ e^{−(n + 2)t} ‖f‖` for `t ≥ 0`,
`n ≥ 1`, `P₀` the projection onto the ground states `H₀(M₀)`, the constants of `Cl_{0,n}`. -/
theorem norm_hermiteOscillatorSemigroup_sub_le (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (f : CliffordGaussianL2 n) :
    ‖hermiteOscillatorSemigroup n t f -
        Real.exp (-(n * t)) • (cliffordHermiteL2 n (0, 0)).starProjection f‖ ≤
      Real.exp (-((n + 2) * t)) * ‖f‖ := by
  have hH := cliffordHermiteL2_isHilbertSum (n := n) hn
  have heq : hermiteOscillatorSemigroup n t f -
      Real.exp (-(n * t)) • (cliffordHermiteL2 n (0, 0)).starProjection f =
      diagonalCalc (cliffordHermiteL2 n) (hermiteOscillatorEigenvalue n)
        (hermiteOscillatorGapMultiplier n t) f :=
    eq_of_starProjection_eq hH fun i => by
      rw [map_sub, map_smul, hermiteOscillatorSemigroup, starProjection_diagonalCalc hH _
        (abs_hermiteOscillatorHeatMultiplier_le ht), starProjection_diagonalCalc hH _
        (abs_hermiteOscillatorGapMultiplier_le ht), hermiteOscillatorHeatMultiplier_eigenvalue,
        hermiteOscillatorGapMultiplier]
      by_cases hi : i = (0, 0)
      · subst hi
        rw [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
        simp [hermiteOscillatorEigenvalue, mul_comm]
      · have hi' : (2 : ℝ) ≤ 2 * (i.1 + i.2 : ℝ) := by
          have : 1 ≤ i.1 + i.2 := by
            rcases i with ⟨_ | a, _ | b⟩
            · exact absurd rfl hi
            all_goals omega
          have : (1 : ℝ) ≤ i.1 + i.2 := by exact_mod_cast this
          linarith
        rw [starProjection_eq_zero_of_mem cliffordHermiteL2_orthogonalFamily (Ne.symm hi)
          (Submodule.starProjection_apply_mem _ _), smul_zero, sub_zero,
          ite_eq_right (by simp only [hermiteOscillatorEigenvalue]; linarith),
          max_eq_left (by simp only [hermiteOscillatorEigenvalue]; linarith)]
  rw [heq]
  exact norm_diagonalCalc_le hH _ (abs_hermiteOscillatorGapMultiplier_le ht) f

/-! ## The multiplicities -/

/-- `∑_{k ≤ d} C(n + k − 2, k) = C(n + d − 1, d)` for `n ≥ 1`, the hockey stick. -/
theorem sum_range_choose_add_sub_two (hn : 0 < n) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (n + k - 2).choose k = (n + d - 1).choose d := by
  rcases n with _ | _ | m
  · omega
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by
      rw [show 0 + 1 + (k + 1) - 2 = k by omega]; exact Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · have h := Nat.sum_range_add_choose d m
    rw [show m + 1 + 1 + d - 1 = d + m + 1 by omega]
    calc ∑ k ∈ Finset.range (d + 1), (m + 1 + 1 + k - 2).choose k
        = ∑ k ∈ Finset.range (d + 1), (k + m).choose m :=
          Finset.sum_congr rfl fun k _ => by
            rw [show m + 1 + 1 + k - 2 = k + m by omega, Nat.choose_symm_add]
      _ = (d + m + 1).choose (m + 1) := h
      _ = (d + m + 1).choose d := by
          rw [show d + m + 1 = d + (m + 1) by omega, Nat.choose_symm_add]

/-- **The multiplicity of the eigenvalue `2d + n` of `∂ D₊ + D₊ ∂`**: the pieces `H_s(M_k)`,
`s + k = d`, have total dimension `2ⁿ C(n + d − 1, d)`, the dimension of the Clifford polynomials
homogeneous of degree `d`, `n ≥ 1` — the Fischer decomposition `xˢ M_k`, `s + k = d`, counted in
the Gaussian `L²`. -/
theorem sum_finrank_cliffordHermiteL2_eq (hn : 0 < n) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), Module.finrank ℝ (cliffordHermiteL2 n (d - k, k)) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial n d) := by
  rw [finrank_homogeneousCliffordPolynomial_closedForm,
    Finset.sum_congr rfl fun k _ => finrank_cliffordHermiteL2 hn (d - k) k, ← Finset.mul_sum,
    sum_range_choose_add_sub_two hn]

end CliffordAnalysis
