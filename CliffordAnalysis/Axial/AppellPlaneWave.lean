/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.AppellPolynomial
public import CliffordAnalysis.Spherical.Moments
public import ClassicalAnalysis.SphericalHarmonics.PlaneWaveIntegral
public import ClassicalAnalysis.SphericalHarmonics.Zonal
public import CliffordAnalysis.Spherical.HilbertSum
public import CliffordAnalysis.CK.PlaneWave

/-!
# `Q_k` as the mean of the plane waves `(x₀ + ⟨x, ω⟩ ω)ᵏ`

[DDG23, Corollary 5.4, p. 16]: the Appell polynomial `Q_k` of `Axial/AppellPolynomial.lean` is the
mean over the sphere of the plane waves `(x₀ + ⟨x, ω⟩ ω)ᵏ`,

`∫_{S^{n−1}} (x₀ + ⟨x, ω⟩ ω)ᵏ dσ(ω) = σ(S^{n−1}) Q_k(x₀, x)`,   `n ≥ 1`

(`integral_planeWave_pow_eq_ckAppellPolynomial`, in coordinates). The source derives it from its
plane-wave decomposition of the generalized CK extension (Theorem 5.2) through the Funk–Hecke
formulas (5.2). Here it is a computation of moments:

* `(x₀ + ⟨x, ω⟩ ω)ᵏ = ∑_b C(k, b) x₀^{k−b} ⟨x, ω⟩ᵇ ωᵇ` (`planeWave_pow_eq_sum`), with
  `ωᵇ = (−1)^{⌊b/2⌋}` or `(−1)^{⌊b/2⌋} ω` (`ι_pow_eq_parity`, `Spherical/InvariantPolynomial.lean`);
* the moments `M_b = ∫ ⟨η, ω⟩ᵇ dσ` do not depend on the unit vector `η`
  (`integral_inner_pow_eq`, by rotation invariance), so `∫ ⟨x, ω⟩^{2j} dσ = |x|^{2j} M_{2j}`
  (`integral_dotProduct_pow_even`), and polarizing it in `x + s y` gives the odd moments
  `∫ ⟨x, ω⟩^{2j+1} ⟨y, ω⟩ dσ = |x|^{2j} ⟨x, y⟩ M_{2j+2}` (`integral_dotProduct_pow_odd_mul`); hence
  `∫ ⟨x, ω⟩ᵇ ωᵇ dσ = M_{2⌈b/2⌉} xᵇ` (`integral_dotProduct_pow_smul_ι_pow`);
* the sphere moments of `Spherical/Moments.lean` give `(2j + n) M_{2j+2} = (2j + 1) M_{2j}`
  (`integral_inner_pow_add_two`), and so `M_{2⌈b/2⌉} P(b) = M₀ b!` against the denominators
  `P(b)` of `Q_k` (`integral_inner_pow_mul_appellDenominator`), `M₀ = σ(S^{n−1})`.

The coefficient of `x₀^{k−b} xᵇ` is then `C(k, b) M_{2⌈b/2⌉} = M₀ k!/((k − b)! P(b))`, that of
`σ(S^{n−1}) Q_k`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The moments `∫ ⟨η, ω⟩ᵇ dσ` do not depend on the unit vector `η`.** -/
theorem integral_inner_pow_eq (η η' : unitSphere n) (b : ℕ) :
    ∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ b ∂sphereMeasure n =
      ∫ ω, inner ℝ (η' : EuclideanSpace ℝ (Fin n)) ω ^ b ∂sphereMeasure n := by
  obtain ⟨A, hA, -⟩ := exists_orthogonal_apply_eq η' η
  rw [← integral_comp_orthogonalSphereHomeomorph A, ← hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [coe_orthogonalSphereHomeomorph, LinearIsometryEquiv.inner_map_map]

/-- `⟨u, ω⟩` in the library's coordinates. -/
theorem inner_eq_dotProduct_spherePoint (u : EuclideanSpace ℝ (Fin n)) (ω : unitSphere n) :
    inner ℝ u (ω : EuclideanSpace ℝ (Fin n)) = euclideanSpaceEquiv n u ⬝ᵥ spherePoint ω := by
  simp [PiLp.inner_apply, dotProduct, spherePoint, euclideanSpaceEquiv_apply_coord, mul_comm]

/-- **The even moments**: `∫ ⟨x, ω⟩^{2j} dσ = |x|^{2j} ∫ ⟨η, ω⟩^{2j} dσ` for any unit `η`. -/
theorem integral_dotProduct_pow_even (η : unitSphere n) (x : Fin n → ℝ) (j : ℕ) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (2 * j) ∂sphereMeasure n =
      (x ⬝ᵥ x) ^ j * ∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * j) ∂sphereMeasure n := by
  by_cases hx : x = 0
  · subst hx
    rcases j with _ | j
    · simp
    · simp [pow_succ, mul_add]
  have hxx : 0 < x ⬝ᵥ x := by
    have : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases this.lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hx
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (x ⬝ᵥ x) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.sqrt_pos.mpr hxx
  have hrr : r ^ 2 = x ⬝ᵥ x := hr ▸ Real.sq_sqrt hxx.le
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin n), u = r⁻¹ • (euclideanSpaceEquiv n).symm x :=
    ⟨_, rfl⟩
  have hum : u ∈ unitSphere n := by
    have hs : ∑ i, ‖((euclideanSpaceEquiv n).symm x) i‖ ^ 2 = x ⬝ᵥ x := by
      simp only [Real.norm_eq_abs, sq_abs, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq]
      rfl
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, EuclideanSpace.norm_eq, hs, ← hr,
      Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_cancel₀ hr0.ne']
  have key : ∀ ω : unitSphere n,
      x ⬝ᵥ spherePoint ω = r * inner ℝ u (ω : EuclideanSpace ℝ (Fin n)) :=
    fun ω => by
      rw [hu, inner_smul_left, inner_eq_dotProduct_spherePoint,
        ContinuousLinearEquiv.apply_symm_apply]
      simp [hr0.ne']
  rw [integral_inner_pow_eq η ⟨u, hum⟩]
  simp_rw [key, mul_pow]
  rw [integral_const_mul, pow_mul, hrr]

/-- **The moment recursion** `(2j + n) M_{2j+2} = (2j + 1) M_{2j}`, `M_b = ∫ ⟨η, ω⟩ᵇ dσ`. -/
theorem integral_inner_pow_add_two (η : unitSphere n) (j : ℕ) :
    ((2 * j : ℝ) + n) *
        ∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * j + 2) ∂sphereMeasure n =
      ((2 * j : ℝ) + 1) *
        ∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * j) ∂sphereMeasure n := by
  have hn : n ≠ 0 := by
    rintro rfl
    have h := η.2
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim (η : EuclideanSpace ℝ (Fin 0)) 0,
      norm_zero] at h
    exact zero_ne_one h
  obtain ⟨i, -⟩ : ∃ i : Fin n, i = ⟨0, Nat.pos_of_ne_zero hn⟩ := ⟨_, rfl⟩
  have he : EuclideanSpace.single i (1 : ℝ) ∈ unitSphere n := by
    simp
  have hmom : ∀ b : ℕ, ∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ b ∂sphereMeasure n =
      ∫ ω, ∏ k, euclideanSpaceEquiv n ω k ^ (Pi.single i b : Fin n → ℕ) k ∂sphereMeasure n :=
    fun b => by
      rw [integral_inner_pow_eq η ⟨_, he⟩]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [Fintype.prod_eq_single i fun k hk => by simp [hk]]
      simp [EuclideanSpace.inner_single_left, euclideanSpaceEquiv_apply_coord]
  have heven : ∀ b, Even b → ∀ k, Even ((Pi.single i b : Fin n → ℕ) k) := fun b hb k => by
    by_cases hk : k = i
    · subst hk; simpa using hb
    · simp [hk]
  rw [hmom, hmom, integral_unitSphere_prod_pow, integral_unitSphere_prod_pow,
    ite_eq_left (heven _ ⟨j + 1, by ring⟩), ite_eq_left (heven _ ⟨j, by ring⟩)]
  have hsum : ∀ b : ℕ, (∑ k, (Pi.single i b : Fin n → ℕ) k) = b := fun b => by
    simp
  have hprod : ∀ b : ℕ, ∏ k, Real.Gamma ((((Pi.single i b : Fin n → ℕ) k : ℝ) + 1) / 2) =
      Real.Gamma (((b : ℝ) + 1) / 2) * ∏ k ∈ Finset.univ.erase i, Real.Gamma ((0 + 1) / 2) :=
    fun b => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp
      · exact Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  rw [hsum, hsum, hprod, hprod]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h1 : Real.Gamma ((((2 * j + 2 : ℕ) : ℝ) + 1) / 2) =
      ((2 * j + 1) / 2) * Real.Gamma ((((2 * j : ℕ) : ℝ) + 1) / 2) := by
    rw [show (((2 * j + 2 : ℕ) : ℝ) + 1) / 2 = (((2 * j : ℕ) : ℝ) + 1) / 2 + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
    push_cast; ring
  have h2 : Real.Gamma ((((2 * j + 2 : ℕ) : ℝ) + n) / 2) =
      ((2 * j + n) / 2) * Real.Gamma ((((2 * j : ℕ) : ℝ) + n) / 2) := by
    rw [show (((2 * j + 2 : ℕ) : ℝ) + n) / 2 = (((2 * j : ℕ) : ℝ) + n) / 2 + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
    push_cast; ring
  have hΓ : 0 < Real.Gamma ((((2 * j : ℕ) : ℝ) + n) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [h1, h2]
  push_cast
  field_simp

/-- `ω ↦ ⟨x, ω⟩` is continuous. -/
theorem continuous_dotProduct_spherePoint (x : Fin n → ℝ) :
    Continuous fun ω : unitSphere n => x ⬝ᵥ spherePoint ω :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp continuous_spherePoint)

/-- The linear coefficient of a power: `[qᴺ]₁ = N q₀^{N−1} q₁`. -/
theorem coeff_pow_succ_one (q : Polynomial ℝ) (N : ℕ) :
    (q ^ (N + 1)).coeff 1 = (N + 1) * q.coeff 0 ^ N * q.coeff 1 := by
  have h0 : ∀ M : ℕ, (q ^ M).coeff 0 = q.coeff 0 ^ M := fun M => by
    simp [Polynomial.coeff_zero_eq_eval_zero]
  induction N with
  | zero => simp
  | succ N ih =>
      rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons,
        Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_singleton]
      simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
        Nat.succ_eq_add_one, zero_add, h0, ih]
      rw [show q.coeff ((Function.Embedding.refl ℕ) 0) = q.coeff 0 from rfl]
      push_cast
      ring

/-- **The odd moments, by polarization**: `∫ ⟨x, ω⟩^{2j+1} ⟨y, ω⟩ dσ = |x|^{2j} ⟨x, y⟩ M_{2j+2}`. -/
theorem integral_dotProduct_pow_odd_mul (η : unitSphere n) (x y : Fin n → ℝ) (j : ℕ) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (2 * j + 1) * (y ⬝ᵥ spherePoint ω) ∂sphereMeasure n =
      (x ⬝ᵥ x) ^ j * (x ⬝ᵥ y) *
        ∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * j + 2) ∂sphereMeasure n := by
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * j + 2)
      ∂sphereMeasure n := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨I, hI⟩ : ∃ I : ℕ → ℝ, I = fun m => ∫ ω, (y ⬝ᵥ spherePoint ω) ^ m *
      (x ⬝ᵥ spherePoint ω) ^ (2 * j + 2 - m) ∂sphereMeasure n := ⟨_, rfl⟩
  have hcont : ∀ m, Continuous fun ω : unitSphere n =>
      (y ⬝ᵥ spherePoint ω) ^ m * (x ⬝ᵥ spherePoint ω) ^ (2 * j + 2 - m) := fun m =>
    ((continuous_dotProduct_spherePoint y).pow m).mul ((continuous_dotProduct_spherePoint x).pow _)
  have hfun : ∀ s : ℝ, ∑ m ∈ Finset.range (2 * j + 2 + 1), ((2 * j + 2).choose m * I m) * s ^ m =
      M * ((x ⬝ᵥ x) + (2 * (x ⬝ᵥ y)) * s + (y ⬝ᵥ y) * s ^ 2) ^ (j + 1) := fun s => by
    have h := integral_dotProduct_pow_even η (x + s • y) (j + 1)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, ← hM] at h
    have hxy : (x + s • y) ⬝ᵥ (x + s • y) = (x ⬝ᵥ x) + (2 * (x ⬝ᵥ y)) * s + (y ⬝ᵥ y) * s ^ 2 := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm y x]
      ring
    rw [hxy] at h
    rw [mul_comm M, ← h]
    have hexp : ∀ ω : unitSphere n, ((x + s • y) ⬝ᵥ spherePoint ω) ^ (2 * j + 2) =
        ∑ m ∈ Finset.range (2 * j + 2 + 1), s ^ m * ((2 * j + 2).choose m *
          ((y ⬝ᵥ spherePoint ω) ^ m * (x ⬝ᵥ spherePoint ω) ^ (2 * j + 2 - m))) := fun ω => by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun m _ => integrable_sphereMeasure_of_continuous
      (by have := hcont m; fun_prop)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_const_mul, hI]
    ring
  have hpoly : (∑ m ∈ Finset.range (2 * j + 2 + 1),
      Polynomial.C ((2 * j + 2).choose m * I m) * Polynomial.X ^ m : Polynomial ℝ) =
      Polynomial.C M * (Polynomial.C (x ⬝ᵥ x) + Polynomial.C (2 * (x ⬝ᵥ y)) * Polynomial.X +
        Polynomial.C (y ⬝ᵥ y) * Polynomial.X ^ 2) ^ (j + 1) :=
    Polynomial.funext fun s => by simp [Polynomial.eval_finsetSum, hfun s]
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff 1) hpoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    coeff_pow_succ_one] at hc
  rw [Finset.sum_eq_single 1 (fun m _ hm => by simp [Ne.symm hm])
    (fun h => absurd (Finset.mem_range.mpr (by omega)) h)] at hc
  simp only [ite_true, Nat.choose_one_right, Polynomial.coeff_add, Polynomial.coeff_C_zero,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_succ, Polynomial.coeff_X_zero, Polynomial.coeff_X_one] at hc
  have hI1 : I 1 =
      ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (2 * j + 1) * (y ⬝ᵥ spherePoint ω) ∂sphereMeasure n := by
    rw [hI]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [pow_one, show 2 * j + 2 - 1 = 2 * j + 1 by omega]
    ring
  rw [← hI1]
  norm_num at hc
  have h2 : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  linear_combination hc

/-- **The moments against `P`**: `M_{2j} P(2j) = M₀ (2j)!` and `M_{2j+2} P(2j+1) = M₀ (2j+1)!`. -/
theorem integral_inner_pow_mul_appellDenominator (η : unitSphere n) (j : ℕ) :
    (∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * j) ∂sphereMeasure n) *
        appellDenominator n (2 * j) =
      (sphereMeasure n).real Set.univ * (2 * j).factorial ∧
    (∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * j + 2) ∂sphereMeasure n) *
        appellDenominator n (2 * j + 1) =
      (sphereMeasure n).real Set.univ * (2 * j + 1).factorial := by
  have hstep : ∀ j : ℕ, (∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * j) ∂sphereMeasure n) *
      appellDenominator n (2 * j) = (sphereMeasure n).real Set.univ * (2 * j).factorial →
      (∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * j + 2) ∂sphereMeasure n) *
        appellDenominator n (2 * j + 1) =
      (sphereMeasure n).real Set.univ * (2 * j + 1).factorial := fun j h => by
    have hr := integral_inner_pow_add_two η j
    have hk : positionPowerDiracConstant n 0 (2 * j + 1) = 2 * j + n := by
      unfold positionPowerDiracConstant
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j))]
      push_cast; ring
    rw [appellDenominator, Finset.prod_range_succ, ← appellDenominator, hk, Nat.factorial_succ]
    push_cast
    linear_combination (appellDenominator n (2 * j)) * hr + (2 * (j : ℝ) + 1) * h
  induction j with
  | zero =>
      have h0 : (∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * 0) ∂sphereMeasure n) *
          appellDenominator n (2 * 0) = (sphereMeasure n).real Set.univ * (2 * 0).factorial := by
        simp [appellDenominator]
      exact ⟨h0, hstep 0 h0⟩
  | succ j ih =>
      have h1 : (∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * (j + 1)) ∂sphereMeasure n) *
          appellDenominator n (2 * (j + 1)) =
            (sphereMeasure n).real Set.univ * (2 * (j + 1)).factorial := by
        have hk : positionPowerDiracConstant n 0 (2 * j + 2) = 2 * j + 2 := by
          unfold positionPowerDiracConstant
          rw [ite_eq_left ⟨j + 1, by ring⟩]
          push_cast; ring
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, appellDenominator, Finset.prod_range_succ,
          ← appellDenominator, show 2 * j + 1 + 1 = 2 * j + 2 by ring, hk,
          show 2 * j + 2 = (2 * j + 1) + 1 by ring, Nat.factorial_succ]
        push_cast
        rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring]
        linear_combination (2 * (j : ℝ) + 2) * ih.2
      exact ⟨h1, hstep (j + 1) h1⟩

/-- The plane wave `(x₀ + ⟨x, ω⟩ ω)ᵏ`, binomially expanded. -/
theorem planeWave_pow_eq_sum (t s : ℝ) (g : EuclideanCliffordAlgebra n) (k : ℕ) :
    (algebraMap ℝ (EuclideanCliffordAlgebra n) t + s • g) ^ k =
      ∑ b ∈ Finset.range (k + 1), ((k.choose b : ℝ) * t ^ (k - b) * s ^ b) • g ^ b := by
  rw [add_comm, Commute.add_pow (show Commute (s • g) (algebraMap ℝ _ t) from
    (Algebra.commutes t (s • g)).symm)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_pow, ← map_pow, ← map_natCast (algebraMap ℝ (EuclideanCliffordAlgebra n)),
    mul_assoc, ← map_mul, ← Algebra.commutes, ← Algebra.smul_def, smul_smul]
  congr 1
  ring

/-- A point of the sphere has `|ω|² = 1`. -/
theorem spherePoint_dotProduct_self (ω : unitSphere n) : spherePoint ω ⬝ᵥ spherePoint ω = 1 := by
  rw [← sum_sq_of_mem_unitSphere ω.2]
  simp [dotProduct, spherePoint, euclideanSpaceEquiv_apply_coord, sq]

/-- **One term of the plane-wave integral**: `∫ ⟨x, ω⟩ᵇ ωᵇ dσ = M_{2⌈b/2⌉} xᵇ`, in coordinates. -/
theorem integral_dotProduct_pow_smul_ι_pow (η : unitSphere n) (x : Fin n → ℝ) (b : ℕ) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ b • euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω) ^ b) ∂sphereMeasure n =
      (∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * ((b + 1) / 2)) ∂sphereMeasure n) •
        euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ b) := by
  simp_rw [ι_pow_eq_parity, spherePoint_dotProduct_self]
  obtain ⟨c, hc⟩ : ∃ c : Fin n → EuclideanCliffordCoordinates n, c = fun i =>
      euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) := ⟨_, rfl⟩
  have hι : ∀ v : Fin n → ℝ, euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n) v) = ∑ i, v i • c i := fun v => by
    rw [ι_eq_sum_smul_generator v, map_sum, hc]
    simp only [map_smul]
  rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
  · simp only [ite_eq_left (even_two_mul j), show 2 * j / 2 = j by omega,
      show (2 * j + 1) / 2 = j by omega, map_smul, smul_smul]
    rw [integral_smul_const, integral_mul_const, integral_dotProduct_pow_even η x j]
    congr 1
    rw [neg_pow, neg_pow (x ⬝ᵥ x)]
    ring
  · simp only [ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j)),
      show (2 * j + 1) / 2 = j by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega, map_smul,
      smul_smul, hι, Finset.smul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_sphereMeasure_of_continuous (by
      have := continuous_dotProduct_spherePoint (n := n) x
      have h2 : Continuous fun ω : unitSphere n => spherePoint ω i :=
        (continuous_apply i).comp continuous_spherePoint
      fun_prop)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_const]
    congr 1
    have h := integral_dotProduct_pow_odd_mul η x (Pi.single i 1) j
    simp only [dotProduct_single, single_dotProduct, mul_one, one_mul] at h
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, neg_pow, neg_pow (x ⬝ᵥ x)]
    calc ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (2 * j + 1) * ((-1) ^ j * (1 : ℝ) ^ j * spherePoint ω i)
          ∂sphereMeasure n
        = (-1) ^ j * ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (2 * j + 1) * spherePoint ω i
            ∂sphereMeasure n := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only [one_pow, mul_one]
          ring
      _ = _ := by rw [h]; ring

/-- **`Q_k` is the mean of the plane waves `(x₀ + ⟨x, ω⟩ ω)ᵏ`** [DDG23, Corollary 5.4, p. 16],
`n ≥ 1`:
`∫_{S^{n−1}} (x₀ + ⟨x, ω⟩ ω)ᵏ dσ(ω) = σ(S^{n−1}) Q_k(x₀, x)`, in coordinates. -/
theorem integral_planeWave_pow_eq_ckAppellPolynomial (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    ∫ ω, euclideanCliffordCoordinateEquiv n
        ((algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 + (p.2 ⬝ᵥ spherePoint ω) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω)) ^ k) ∂sphereMeasure n =
      (sphereMeasure n).real Set.univ •
        euclideanCliffordCoordinateEquiv n (ckRealize n (ckAppellPolynomial n k) p) := by
  obtain ⟨t, x⟩ := p
  obtain ⟨i, -⟩ : ∃ i : Fin n, i = ⟨0, Nat.pos_of_ne_zero hn⟩ := ⟨_, rfl⟩
  have he : EuclideanSpace.single i (1 : ℝ) ∈ unitSphere n := by simp
  obtain ⟨η, -⟩ : ∃ η : unitSphere n, η = ⟨_, he⟩ := ⟨_, rfl⟩
  have hint : ∀ b, Integrable (fun ω : unitSphere n => (x ⬝ᵥ spherePoint ω) ^ b •
      euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω) ^ b)) (sphereMeasure n) :=
    fun b => by
      refine integrable_sphereMeasure_of_continuous ?_
      simp_rw [ι_pow_eq_parity, spherePoint_dotProduct_self, map_smul]
      have hι : Continuous fun ω : unitSphere n => euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω)) :=
        (LinearMap.continuous_of_finiteDimensional
          ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
          (CliffordAlgebra.ι (euclideanQuadraticForm n)))).comp continuous_spherePoint
      have hx := (continuous_dotProduct_spherePoint x).pow b
      by_cases hb : Even b
      · simp only [hb, ite_true]
        exact hx.smul continuous_const
      · simp only [hb, ite_false]
        exact hx.smul (hι.const_smul ((-1 : ℝ) ^ (b / 2)))
  simp_rw [planeWave_pow_eq_sum, map_sum, map_smul, mul_smul]
  have hR : euclideanCliffordCoordinateEquiv n (ckRealize n (ckAppellPolynomial n k) (t, x)) =
      ∑ b ∈ Finset.range (k + 1), (appellCoeff n k (k - b) b * t ^ (k - b)) •
        euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ b) := by
    rw [ckAppellPolynomial, ckAxialSum_antidiagonal k _ fun a b h => by simp [appellCoeff, h],
      map_sum, Finset.sum_apply, map_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [show k + 1 - 1 - b = k - b by omega, show k - (k - b) = b by omega, map_smul,
      Pi.smul_apply, ckRealize_ckAxialMonomial, map_smul, map_smul, smul_smul]
  rw [hR, integral_finsetSum]
  swap
  · intro b _
    exact ((hint b).smul (t ^ (k - b))).smul ((k.choose b : ℝ))
  simp_rw [integral_smul, integral_dotProduct_pow_smul_ι_pow η]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [appellCoeff, show k - b + b = k by omega, ite_true]
  have hE : (∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * ((b + 1) / 2)) ∂sphereMeasure n) *
      appellDenominator n b = (sphereMeasure n).real Set.univ * b.factorial := by
    rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
    · rw [show (2 * j + 1) / 2 = j by omega]
      exact (integral_inner_pow_mul_appellDenominator η j).1
    · rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show 2 * (j + 1) = 2 * j + 2 by ring]
      exact (integral_inner_pow_mul_appellDenominator η j).2
  have hP := appellDenominator_ne_zero hn b
  rw [Nat.cast_choose ℝ hb']
  have h1 : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  have h2 : ((k - b).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  linear_combination t ^ (k - b) * hE

end CliffordAnalysis
