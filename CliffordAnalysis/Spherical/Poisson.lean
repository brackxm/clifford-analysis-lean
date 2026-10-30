/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.FunkHecke
public import CliffordAnalysis.Spherical.Moments
public import CliffordAnalysis.Gegenbauer.GeneratingFunction
public import CliffordAnalysis.Gegenbauer.Rodrigues

/-!
# The Poisson kernel of the unit ball

For `n ≥ 2`, `ω, η ∈ S^{n−1}` and `|r| < 1`:

* **the Poisson kernel as a series of zonal harmonics** (`hasSum_pow_mul_zonalKernel`):
  `∑_k rᵏ Z_k(ω, η) = (1 − r²) / (σ(S^{n−1}) |rω − η|ⁿ)`, and so, for `f` continuous, the
  Poisson integral `∫ P_r(ω, η) f(ω) dσ(ω) = ∑ₖ rᵏ ∫ Z_k(ω, η) f(ω) dσ(ω)`
  (`hasSum_integral_zonalKernel_mul`);
* **the Poisson integral of a harmonic polynomial** (`integral_poissonKernel_mul_eval`):
  `∫ (1 − r²) / (σ(S^{n−1}) |rω − η|ⁿ) h(ω) dσ(ω) = h(rη)` for every real harmonic polynomial
  `h`, and in particular the kernel has integral `1` (`integral_poissonKernel`);
* **boundary values** (`tendstoUniformly_integral_poissonKernel_mul`): for `f` continuous on
  `S^{n−1}`, `∫ P_r(ω, η) f(ω) dσ(ω) → f(η)` uniformly in `η` as `r → 1⁻`, the kernel
  `P_r` (`poissonKernel`) being a nonnegative approximate identity.

## The argument

For `n ≥ 3`, by the addition theorem (`zonalKernel_eq_gegenbauerPolynomial`), with `μ = (n − 2)/2` and
`t = ⟨ω, η⟩`, `rᵏ Z_k(ω, η) = (μ σ(S^{n−1}))⁻¹ (k + μ) C_k^μ(t) rᵏ`, and
`∑_k (k + μ) C_k^μ(t) rᵏ = μ (1 − r²)(1 − 2tr + r²)^{−μ−1}`
(`hasSum_add_mul_gegenbauerPolynomial_eval_mul_pow`, from the generating function of the
`C_k^{μ+1}` and `(k + μ) C_k^μ = μ (C_k^{μ+1} − C_{k−2}^{μ+1})`).  For unit `ω`, `η`,
`1 − 2tr + r² = |rω − η|²`, and `μ + 1 = n/2`.

For the integral, `Z_k(·, η)` reproduces the spherical harmonics of degree `k` and annihilates
the others (`integral_zonalKernel_mul_scalarSphereRestrict`), so it picks the homogeneous
component `h_k` out of `h` (`integral_zonalKernel_mul_of_scalarHarmonic`); the series may be
integrated term by term, being dominated by `∑_k |r|ᵏ Z_k(η, η) sup |h|` (`|Z_k(ω, η)| ≤
Z_k(η, η)`, and the series converges at `ω = η`); and `∑_k rᵏ h_k(η) = h(rη)`.

For `n = 2` the Gegenbauer form degenerates (`C_k^0 = 0`, `k ≥ 1`) and the zonal kernel is
`Z_0 = 1/(2π)` (`zonalKernel_zero`) and `Z_k = T_k(t)/π`; with `2T_k = U_k − U_{k−2}` and
`U_k = C_k^1` the series is `(2π)⁻¹ (1 − r²)` times the generating function of the `C_k^1`
(`hasSum_pow_mul_zonalKernel_two`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

/-- For unit vectors, `|rω − η|² = 1 − 2r⟨ω, η⟩ + r²`. -/
theorem norm_smul_sub_sq_of_mem_unitSphere (ω η : unitSphere n) (r : ℝ) :
    ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ 2 =
      1 - 2 * inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η * r + r ^ 2 := by
  have hω : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hη : ‖(η : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, hω, hη, Real.norm_eq_abs, mul_one,
    sq_abs]
  ring

/-- For unit vectors, `|⟨ω, η⟩| ≤ 1`. -/
theorem abs_inner_le_one_of_mem_unitSphere (ω η : unitSphere n) :
    |inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η| ≤ 1 := by
  have hω : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hη : ‖(η : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  simpa [hω, hη] using abs_real_inner_le_norm (ω : EuclideanSpace ℝ (Fin n)) η

/-- **The Poisson kernel** `P_r(ω, η) = (1 − r²) / (σ(S^{n−1}) |rω − η|ⁿ)`. -/
def poissonKernel (n : ℕ) (r : ℝ) (ω η : unitSphere n) : ℝ :=
  (1 - r ^ 2) / ((sphereMeasure n).real Set.univ * ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)

/-- The Poisson kernel as a series of zonal harmonics for `n ≥ 3`, through the Gegenbauer form of
the addition theorem. -/
theorem hasSum_pow_mul_zonalKernel_of_three_le (hn : 3 ≤ n) (ω η : unitSphere n) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k => r ^ k * zonalKernel n k ω η)
      ((1 - r ^ 2) / ((sphereMeasure n).real Set.univ *
        ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)) := by
  set t := inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η
  set μ : ℝ := ((n : ℝ) - 2) / 2 with hμ
  set σ := (sphereMeasure n).real Set.univ with hσdef
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hμ0 : μ ≠ 0 := by rw [hμ]; intro h; linarith
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  have h := (hasSum_add_mul_gegenbauerPolynomial_eval_mul_pow μ
    (abs_inner_le_one_of_mem_unitSphere ω η) hr).mul_left (μ * σ)⁻¹
  have hnorm : (1 - 2 * t * r + r ^ 2) ^ (μ + 1) =
      ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n := by
    rw [← norm_smul_sub_sq_of_mem_unitSphere, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (norm_nonneg _), show (((2 : ℕ) : ℝ) * (μ + 1)) = (n : ℕ) by
        rw [hμ]; push_cast; ring, Real.rpow_natCast]
  convert h using 1
  · funext k
    rw [zonalKernel_eq_gegenbauerPolynomial hn, ← hμ, ← hσdef]
    have e1 : 2 * (k : ℝ) + n - 2 = 2 * (k + μ) := by rw [hμ]; ring
    have e2 : (n : ℝ) - 2 = 2 * μ := by rw [hμ]; ring
    rw [e1, e2]
    field_simp
  · rw [← hnorm]
    field_simp
    rfl

/-- **The zonal kernel of degree `0` is the constant `1/σ(S^{n−1})`**, `n ≥ 2`: its profile has
degree `0`, and its diagonal is `dim H_0 / σ(S^{n−1})`. -/
theorem zonalKernel_zero (hn : 2 ≤ n) (ω η : unitSphere n) :
    zonalKernel n 0 ω η = 1 / (sphereMeasure n).real Set.univ := by
  obtain ⟨F, hdeg, -, hZ⟩ := exists_zonalProfile hn 0
  have hF : ∀ s, F.eval s = F.coeff 0 := fun s => by
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, Polynomial.eval_C, Polynomial.coeff_C_zero]
  rw [hZ, hF, ← hF (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) ω), ← hZ,
    zonalKernel_self_eq_finrank_div (by omega), finrank_scalarHarmonic_degree_zero (by omega),
    Nat.cast_one]

/-- **The Poisson kernel of the unit disc**: `∑_k rᵏ Z_k(ω, η) = (1 − r²)/(2π |rω − η|²)` for
`ω, η ∈ S¹` and `|r| < 1`.  Here `Z_0 = 1/(2π)` and `Z_k = T_k(t)/π`, and `2T_k = U_k − U_{k−2}`
with `U_k = C_k^1`, so the series is `(2π)⁻¹ (1 − r²)` times the generating function of the
`C_k^1`. -/
theorem hasSum_pow_mul_zonalKernel_two (ω η : unitSphere 2) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k => r ^ k * zonalKernel 2 k ω η)
      ((1 - r ^ 2) / ((sphereMeasure 2).real Set.univ *
        ‖r • (ω : EuclideanSpace ℝ (Fin 2)) - η‖ ^ 2)) := by
  set t := inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have h := (hasSum_gegenbauerPolynomial_sub_eval_mul_pow 1
    (abs_inner_le_one_of_mem_unitSphere ω η) hr).mul_left (2 * Real.pi)⁻¹
  have hU : ∀ m : ℕ, (gegenbauerPolynomial 1 m).eval t =
      (Polynomial.Chebyshev.U ℝ m).eval t := fun m => by
    rw [gegenbauerPolynomial_one_eq_chebyshev_U]
  convert h using 1
  · funext k
    rcases k with _ | _ | k
    · rw [zonalKernel_zero le_rfl, sphereMeasure_real_univ_two]
      simp
    · rw [zonalKernel_two_eq_chebyshev le_rfl, hU]
      simp only [show ¬ 2 ≤ 0 + 1 by omega, ↓reduceIte, sub_zero]
      push_cast
      simp only [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.U_one, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_ofNat]
      field_simp
      ring
    · rw [zonalKernel_two_eq_chebyshev (by omega), hU, hU]
      simp only [show 2 ≤ k + 1 + 1 by omega, ↓reduceIte, show k + 1 + 1 - 2 = k by omega]
      have hT := congrArg (Polynomial.eval t)
        (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ (k : ℤ))
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_ofNat] at hT
      push_cast at hT ⊢
      rw [show ((k : ℤ) + 1 + 1) = (k : ℤ) + 2 by ring]
      field_simp
      linear_combination (r ^ (k + 2)) * hT
  · rw [← norm_smul_sub_sq_of_mem_unitSphere, sphereMeasure_real_univ_two, Real.rpow_one]
    field_simp

/-- **The Poisson kernel of the unit ball as a series of zonal harmonics**, `n ≥ 2`:
`∑_k rᵏ Z_k(ω, η) = (1 − r²) / (σ(S^{n−1}) |rω − η|ⁿ)` for `ω, η ∈ S^{n−1}` and `|r| < 1`. -/
theorem hasSum_pow_mul_zonalKernel (hn : 2 ≤ n) (ω η : unitSphere n) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k => r ^ k * zonalKernel n k ω η) (poissonKernel n r ω η) := by
  unfold poissonKernel
  rcases hn.eq_or_lt with rfl | h3
  · exact hasSum_pow_mul_zonalKernel_two ω η hr
  · exact hasSum_pow_mul_zonalKernel_of_three_le h3 ω η hr

/-! ## The Poisson integral of a harmonic polynomial -/

/-- **The zonal kernel reproduces `H_j` and annihilates the others**: for `p ∈ H_j`,
`∫ Z_k(η, ω) p(ω) dσ(ω)` is `p(η)` if `k = j` and `0` otherwise. -/
theorem integral_zonalKernel_mul_scalarSphereRestrict (k : ℕ) {j : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n j) (η : unitSphere n) :
    ∫ ω, zonalKernel n k η ω * scalarSphereRestrict n p ω ∂sphereMeasure n =
      if k = j then scalarSphereRestrict n p η else 0 := by
  have hae : ∫ ω, zonalKernel n k η ω * scalarSphereRestrict n p ω ∂sphereMeasure n =
      ∫ ω, zonalKernel n k η ω * sphereRestrictLp n p ω ∂sphereMeasure n :=
    integral_congr_ae ((sphereRestrictLp_ae_eq p).mono fun ω hω => by simp only [hω])
  rw [hae, integral_zonalKernel_mul k η (sphereRestrictLp n p)]
  have hmem : sphereRestrictLp n p ∈ sphericalHarmonicLp n j := ⟨p, hp, rfl⟩
  split_ifs with hkj
  · subst hkj
    have h : (⟨sphericalHarmonicProjection n k (sphereRestrictLp n p),
        sphericalHarmonicProjection_mem k _⟩ : sphericalHarmonicLp n k) =
        ⟨sphereRestrictLp n p, p, hp, rfl⟩ :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.2 hmem)
    rw [h, sphericalHarmonicEval_sphereRestrictLp hp]
  · have h : (⟨sphericalHarmonicProjection n k (sphereRestrictLp n p),
        sphericalHarmonicProjection_mem k _⟩ : sphericalHarmonicLp n k) = 0 :=
      Subtype.ext ((Submodule.starProjection_apply_eq_zero_iff _).2
        (orthogonalFamily_iff_pairwise.1 sphericalHarmonicLp_orthogonalFamily
          (fun h => hkj h.symm) hmem))
    rw [h, map_zero]

/-- **The zonal kernel picks out the homogeneous components**: for a harmonic polynomial `h`,
`∫ Z_k(ω, η) h(ω) dσ(ω) = h_k(η)`, `h_k` the component of degree `k`. -/
theorem integral_zonalKernel_mul_of_scalarHarmonic (k : ℕ) {p : MvPolynomial (Fin n) ℝ}
    (hp : ScalarHarmonic p) (η : unitSphere n) :
    ∫ ω, zonalKernel n k ω η * scalarSphereRestrict n p ω ∂sphereMeasure n =
      scalarSphereRestrict n (MvPolynomial.homogeneousComponent k p) η := by
  classical
  have hsplit : ∀ ω, scalarSphereRestrict n p ω = ∑ j ∈ Finset.range (p.totalDegree + 1),
      scalarSphereRestrict n (MvPolynomial.homogeneousComponent j p) ω := fun ω => by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [map_sum, Finset.sum_apply]
  have hmem : ∀ j, MvPolynomial.homogeneousComponent j p ∈ scalarHarmonicSubmodule n j :=
    fun j => (mem_scalarHarmonicSubmodule _).2
      ⟨MvPolynomial.homogeneousComponent_isHomogeneous j p, hp.homogeneousComponent j⟩
  simp_rw [hsplit, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => (integrable_sphereMeasure_of_continuous
    ((continuous_zonalKernel_left k η).mul (continuous_scalarSphereRestrict
      (MvPolynomial.homogeneousComponent j p))) : Integrable (fun ω =>
        zonalKernel n k ω η * scalarSphereRestrict n (MvPolynomial.homogeneousComponent j p) ω)
      (sphereMeasure n))]
  simp_rw [zonalKernel_comm k _ η, integral_zonalKernel_mul_scalarSphereRestrict k (hmem _) η]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero k p (by simp at hk; omega), map_zero,
      Pi.zero_apply]

/-- **The Poisson integral of a continuous function as a series of zonal projections**: for `f`
continuous on `S^{n−1}`, `|r| < 1`, `∫ P_r(ω, η) f(ω) dσ(ω) = ∑ₖ rᵏ ∫ Z_k(ω, η) f(ω) dσ(ω)`,
`n ≥ 2`. -/
theorem hasSum_integral_zonalKernel_mul (hn : 2 ≤ n) {f : unitSphere n → ℝ} (hf : Continuous f)
    (η : unitSphere n) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k => r ^ k * ∫ ω, zonalKernel n k ω η * f ω ∂sphereMeasure n)
      (∫ ω, poissonKernel n r ω η * f ω ∂sphereMeasure n) := by
  classical
  set F : ℕ → unitSphere n → ℝ := fun k ω => r ^ k * zonalKernel n k ω η * f ω
  have hpt : ∀ ω, HasSum (fun k => F k ω) (poissonKernel n r ω η * f ω) := fun ω => by
    unfold poissonKernel
    exact (hasSum_pow_mul_zonalKernel hn ω η hr).mul_right _
  have hcont : ∀ k, Continuous (F k) := fun k =>
    (continuous_const.mul (continuous_zonalKernel_left k η)).mul hf
  have hint : ∀ k, Integrable (F k) (sphereMeasure n) := fun k =>
    integrable_sphereMeasure_of_continuous (hcont k)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hdiag : Summable fun k => |r| ^ k * zonalKernel n k η η :=
    (hasSum_pow_mul_zonalKernel hn η η (r := |r|) (by rwa [abs_abs])).summable
  have hbound : ∀ k, ∫ ω, ‖F k ω‖ ∂sphereMeasure n ≤
      (|r| ^ k * zonalKernel n k η η) * (M * (sphereMeasure n).real Set.univ) := fun k => by
    calc ∫ ω, ‖F k ω‖ ∂sphereMeasure n
          ≤ ∫ _ω, |r| ^ k * zonalKernel n k η η * M ∂sphereMeasure n := by
          refine integral_mono (hint k).norm (integrable_const _) fun ω => ?_
          simp only [F, norm_mul, norm_pow, Real.norm_eq_abs]
          have h1 := abs_zonalKernel_le k ω η
          have h2 := hM ω (Set.mem_univ _)
          rw [Real.norm_eq_abs] at h2
          have h0 : 0 ≤ zonalKernel n k η η := (abs_nonneg _).trans h1
          gcongr
      _ = _ := by rw [integral_const, smul_eq_mul]; ring
  have hsum : Summable fun k => ∫ ω, ‖F k ω‖ ∂sphereMeasure n :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun ω => norm_nonneg _) hbound
      (hdiag.mul_right _)
  have key := integral_tsum_of_summable_integral_norm hint hsum
  have hleft : ∫ ω, (∑' k, F k ω) ∂sphereMeasure n =
      ∫ ω, poissonKernel n r ω η * f ω ∂sphereMeasure n :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => (hpt ω).tsum_eq)
  have hterm : ∀ k, ∫ ω, F k ω ∂sphereMeasure n =
      r ^ k * ∫ ω, zonalKernel n k ω η * f ω ∂sphereMeasure n := fun k => by
    simp only [F, mul_assoc]
    rw [integral_const_mul]
  have hs : Summable fun k => ∫ ω, F k ω ∂sphereMeasure n :=
    Summable.of_norm_bounded hsum fun k => norm_integral_le_integral_norm _
  rw [← hleft, ← key]
  simp_rw [← hterm]
  exact hs.hasSum

/-- **The Poisson integral of a harmonic polynomial** (`n ≥ 2`): for a real harmonic polynomial
`h`, `η ∈ S^{n−1}` and `|r| < 1`,
`∫ (1 − r²)/(σ(S^{n−1}) |rω − η|ⁿ) h(ω) dσ(ω) = h(rη)`.  The kernel is `∑_k rᵏ Z_k(ω, η)`,
dominated by `∑_k |r|ᵏ Z_k(η, η) sup |h|`, and `Z_k` picks out `h_k`, with `h_k(rη) = rᵏ h_k(η)`. -/
theorem integral_poissonKernel_mul_eval (hn : 2 ≤ n) {p : MvPolynomial (Fin n) ℝ}
    (hp : ScalarHarmonic p) (η : unitSphere n) {r : ℝ} (hr : |r| < 1) :
    ∫ ω, poissonKernel n r ω η * scalarSphereRestrict n p ω ∂sphereMeasure n =
      MvPolynomial.eval (r • euclideanSpaceEquiv n η) p := by
  have hterm : ∀ k, ∫ ω, zonalKernel n k ω η * scalarSphereRestrict n p ω ∂sphereMeasure n =
      scalarSphereRestrict n (MvPolynomial.homogeneousComponent k p) η := fun k =>
    integral_zonalKernel_mul_of_scalarHarmonic k hp η
  rw [← (hasSum_integral_zonalKernel_mul hn (continuous_scalarSphereRestrict p) η hr).tsum_eq]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (p.totalDegree + 1)) fun k hk => by
    rw [MvPolynomial.homogeneousComponent_eq_zero k p (by simp at hk; omega), map_zero,
      Pi.zero_apply, mul_zero]]
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mvPolynomial_eval_smul_of_isHomogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous k p), scalarSphereRestrict_apply]

/-- **The Poisson kernel has integral `1`** (`n ≥ 2`, `|r| < 1`): the Poisson integral of the
constant `1`. -/
theorem integral_poissonKernel (hn : 2 ≤ n) (η : unitSphere n) {r : ℝ} (hr : |r| < 1) :
    ∫ ω, poissonKernel n r ω η ∂sphereMeasure n = 1 := by
  have h1 : ScalarHarmonic (1 : MvPolynomial (Fin n) ℝ) :=
    scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (MvPolynomial.isHomogeneous_one _ _)
      (by norm_num)
  have h := integral_poissonKernel_mul_eval hn h1 η hr
  simpa [scalarSphereRestrict_apply] using h

/-! ## Boundary values: the Poisson integral of a continuous function -/

/-- For `|r| < 1`, `|rω − η| ≥ 1 − |r| > 0`. -/
theorem one_sub_abs_le_norm_smul_sub (ω η : unitSphere n) (r : ℝ) :
    1 - |r| ≤ ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ := by
  have hω : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hη : ‖(η : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have h := norm_sub_norm_le (η : EuclideanSpace ℝ (Fin n)) (r • (ω : EuclideanSpace ℝ (Fin n)))
  rw [hη, norm_smul, hω, mul_one, Real.norm_eq_abs, norm_sub_rev] at h
  exact h

/-- For `0 ≤ r ≤ 1`, `|rω − η| ≥ |ω − η| − (1 − r)`. -/
theorem norm_sub_sub_le_norm_smul_sub (ω η : unitSphere n) {r : ℝ} (hr1 : r ≤ 1) :
    ‖(ω : EuclideanSpace ℝ (Fin n)) - η‖ - (1 - r) ≤ ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ := by
  have hω : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have h := norm_sub_le_norm_sub_add_norm_sub (ω : EuclideanSpace ℝ (Fin n))
    (r • (ω : EuclideanSpace ℝ (Fin n))) η
  have h1 : ‖(ω : EuclideanSpace ℝ (Fin n)) - r • (ω : EuclideanSpace ℝ (Fin n))‖ = 1 - r := by
    rw [show (ω : EuclideanSpace ℝ (Fin n)) - r • (ω : EuclideanSpace ℝ (Fin n)) =
        (1 - r) • (ω : EuclideanSpace ℝ (Fin n)) by rw [sub_smul, one_smul], norm_smul, hω, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

theorem poissonKernel_nonneg (hn : 1 ≤ n) {r : ℝ} (hr : |r| < 1) (ω η : unitSphere n) :
    0 ≤ poissonKernel n r ω η := by
  have hσ : 0 < (sphereMeasure n).real Set.univ := sphereMeasure_real_univ_pos (by omega)
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
  exact div_nonneg hr2 (mul_nonneg hσ.le (pow_nonneg (norm_nonneg _) _))

theorem continuous_poissonKernel_left (hn : 1 ≤ n) {r : ℝ} (hr : |r| < 1) (η : unitSphere n) :
    Continuous fun ω => poissonKernel n r ω η := by
  have hσ : 0 < (sphereMeasure n).real Set.univ := sphereMeasure_real_univ_pos (by omega)
  have hv : Continuous fun ω : unitSphere n => r • (ω : EuclideanSpace ℝ (Fin n)) - η :=
    (continuous_subtype_val.const_smul r).sub continuous_const
  have hg : Continuous fun ω : unitSphere n => (sphereMeasure n).real Set.univ *
      ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n :=
    continuous_const.mul (hv.norm.pow n)
  have hne : ∀ ω : unitSphere n, (sphereMeasure n).real Set.univ *
      ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n ≠ 0 := fun ω => by
    have h := one_sub_abs_le_norm_smul_sub ω η r
    have : 0 < ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ := by linarith
    exact mul_ne_zero hσ.ne' (pow_ne_zero _ this.ne')
  exact continuous_const.div hg hne

/-- **The Poisson integral of a continuous function tends to it uniformly at the boundary**:
for `n ≥ 2` and `f` continuous on `S^{n−1}`,
`∫ P_r(ω, η) f(ω) dσ(ω) → f(η)` uniformly in `η` as `r → 1⁻`.  The kernel is nonnegative with
integral `1` (`integral_poissonKernel`), and away from `η` it is at most
`(1 − r²) / (σ(S^{n−1}) (δ/2)ⁿ)`, since `|rω − η| ≥ |ω − η| − (1 − r)`. -/
theorem tendstoUniformly_integral_poissonKernel_mul (hn : 2 ≤ n) {f : unitSphere n → ℝ}
    (hf : Continuous f) :
    TendstoUniformly (fun r η => ∫ ω, poissonKernel n r ω η * f ω ∂sphereMeasure n) f
      (𝓝[<] 1) := by
  set σ := (sphereMeasure n).real Set.univ with hσdef
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  set M1 := |M| + 1 with hM1def
  have hM1 : 0 < M1 := by positivity
  have hfM : ∀ x, |f x| ≤ M1 := fun x => by
    have := hM x (Set.mem_univ _)
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M]
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  set c := (δ / 2) ^ n with hcdef
  have hc : 0 < c := by positivity
  set ρ := min (min (δ / 2) (ε * c / (8 * M1))) 1 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρδ : ρ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε * c / (8 * M1) := (min_le_left _ _).trans (min_le_right _ _)
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  filter_upwards [Ioo_mem_nhdsLT (show 1 - ρ < 1 by linarith)] with r hr η
  obtain ⟨hr0', hr1⟩ := hr
  have hr0 : 0 ≤ r := by linarith
  have hrabs : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr1
  have hP0 := poissonKernel_nonneg (n := n) (by omega) hrabs
  have hPc := continuous_poissonKernel_left (by omega) hrabs η
  have hPint : Integrable (fun ω => poissonKernel n r ω η) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous hPc
  have hP1 : ∫ ω, poissonKernel n r ω η ∂sphereMeasure n = 1 := integral_poissonKernel hn η hrabs
  have hdiff : ∫ ω, poissonKernel n r ω η * f ω ∂sphereMeasure n - f η =
      ∫ ω, poissonKernel n r ω η * (f ω - f η) ∂sphereMeasure n := by
    simp_rw [mul_sub]
    rw [integral_sub (integrable_sphereMeasure_of_continuous (hPc.mul hf) :
      Integrable (fun ω => poissonKernel n r ω η * f ω) (sphereMeasure n))
      (hPint.mul_const (f η)), integral_mul_const, hP1, one_mul]
  -- the pointwise bound
  set K := 2 * M1 * (1 - r ^ 2) / (σ * c) with hKdef
  have hbound : ∀ ω, ‖poissonKernel n r ω η * (f ω - f η)‖ ≤
      ε / 2 * poissonKernel n r ω η + K := fun ω => by
    have hK : 0 ≤ K := by
      have : 0 ≤ 1 - r ^ 2 := by nlinarith
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP0 ω η)]
    by_cases hnear : dist ω η < δ
    · have h1 := hd hnear
      rw [Real.dist_eq] at h1
      nlinarith [hP0 ω η]
    · push Not at hnear
      rw [Subtype.dist_eq, dist_eq_norm] at hnear
      have hfar : δ / 2 ≤ ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ := by
        have := norm_sub_sub_le_norm_smul_sub ω η hr1.le
        linarith
      have hPle : poissonKernel n r ω η ≤ (1 - r ^ 2) / (σ * c) := by
        unfold poissonKernel
        have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith
        apply div_le_div_of_nonneg_left hnum (mul_pos hσ hc)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfar n) hσ.le
      have hf2 : |f ω - f η| ≤ 2 * M1 := by
        have := abs_sub (f ω) (f η)
        linarith [hfM ω, hfM η]
      have : poissonKernel n r ω η * |f ω - f η| ≤ (1 - r ^ 2) / (σ * c) * (2 * M1) :=
        mul_le_mul hPle hf2 (abs_nonneg _) ((hP0 ω η).trans hPle)
      have hK' : (1 - r ^ 2) / (σ * c) * (2 * M1) = K := by rw [hKdef]; ring
      nlinarith [hP0 ω η]
  have hint2 : ∫ ω, ‖poissonKernel n r ω η * (f ω - f η)‖ ∂sphereMeasure n ≤
      ε / 2 + K * σ := by
    calc ∫ ω, ‖poissonKernel n r ω η * (f ω - f η)‖ ∂sphereMeasure n
        ≤ ∫ ω, (ε / 2 * poissonKernel n r ω η + K) ∂sphereMeasure n :=
          integral_mono (integrable_sphereMeasure_of_continuous
            ((hPc.mul (hf.sub continuous_const)).norm))
            ((hPint.const_mul _).add (integrable_const _)) hbound
      _ = ε / 2 + K * σ := by
          rw [integral_add (hPint.const_mul _) (integrable_const _), integral_const_mul, hP1,
            integral_const, smul_eq_mul]
          ring
  have hKσ : K * σ < ε / 2 := by
    have h1r : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
    have hlt : 1 - r < ε * c / (8 * M1) := by linarith
    have hKe : K * σ = 2 * M1 * (1 - r ^ 2) / c := by
      rw [hKdef]
      field_simp
    rw [hKe]
    calc 2 * M1 * (1 - r ^ 2) / c ≤ 2 * M1 * (2 * (1 - r)) / c := by gcongr
      _ < 2 * M1 * (2 * (ε * c / (8 * M1))) / c := by gcongr
      _ = ε / 2 := by field_simp; ring
  rw [dist_comm, Real.dist_eq, hdiff]
  calc |∫ ω, poissonKernel n r ω η * (f ω - f η) ∂sphereMeasure n|
      ≤ ∫ ω, ‖poissonKernel n r ω η * (f ω - f η)‖ ∂sphereMeasure n := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ε / 2 + K * σ := hint2
    _ < ε := by linarith

end CliffordAnalysis
