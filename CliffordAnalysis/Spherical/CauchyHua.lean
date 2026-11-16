/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.LieBall.CauchyHuaKernel
public import CliffordAnalysis.Spherical.Poisson
public import ClassicalAnalysis.LieBall.Taylor

/-!
# The reproducing property of the Cauchy–Hua kernel

[BDSVA, §3, p. 3] state that the Cauchy–Hua kernel `K₊` (`cauchyHuaKernel`) reproduces the
holomorphic functions of the Lie ball from their boundary values on the Lie sphere, for the
inner product `(f, g) = (2π A_{m−1})⁻¹ ∫₀^{2π} ∫_{S^{m−1}} conj(f(e^{iθ}ω)) g(e^{iθ}ω) dθ dσ(ω)`,
and [BDSVA, §4, Step 4, p. 6] print the reproducing formula as
`f(z) = (π A_{m−1})⁻¹ ∫₀^π ∫_{S^{m−1}} conj(K₊(z, e^{iθ}ω)) f(e^{iθ}ω) dσ(ω) dθ`.  The kernel
reproduces without the conjugation; with it the formula is false.

## Main results

* `gegenbauerPolynomial_eval_eq_sum_zonalKernel` — `C_n^{m/2}(⟨η, ω⟩) =
  σ(S^{m−1}) ∑_{l ≤ n/2} Z_{n−2l}(η, ω)`, `m ≥ 2`, from
  `σ(S^{m−1}) Z_k = C_k^{m/2} − C_{k−2}^{m/2}` (`sphereMeasure_real_mul_zonalKernel`; for `m = 2`
  through the Chebyshev polynomials).
* `integral_gegenbauerPolynomial_mul_scalarSphereRestrict` — for real `p` homogeneous of degree
  `n`, `∫ C_n^{m/2}(⟨η, ω⟩) p(ω) dσ(ω) = σ(S^{m−1}) p(η)` (Fischer decomposition and the
  reproducing property of the zonal harmonics).
* `integral_eval_cauchyHuaPoly_mul` — **for `P` complex homogeneous of degree `n` and every
  `z ∈ ℂ^m`, `∫ Q_n(z, ω) P(ω) dσ(ω) = σ(S^{m−1}) P(z)`**: both sides are polynomials in `z`
  (`integral_eval_map_mul`), equal on `ℝ^m`.
* `cauchyHuaKernel_reproducing` — **the reproducing property**, `m ≥ 2`: for `f` holomorphic on
  `{L < ρ}`, `ρ > 1`, and analytic at `0`, and `z` in the Lie ball,
  `f(z) = (2π σ(S^{m−1}))⁻¹ ∫₀^{2π} ∫_{S^{m−1}} K₊(z, e^{iθ}ω) f(e^{iθ}ω) dσ(ω) dθ`;
  `cauchyHuaKernel_reproducing_of_analyticOnNhd` for `f` analytic on a neighbourhood of the closed
  Lie ball, `cauchyHuaKernel_reproducing_prod` over the product measure `lieSphereMeasure`.
* `cauchyHuaKernel_reproducing_of_tendsto` — **the reproducing property on `L²₊(LS^{m−1})`**: for
  `f` holomorphic in the Lie ball whose radial values `f(r e^{iθ}ω)` converge in `L²(dθ dσ)` to
  `F` as `r → 1⁻`, `f(z) = (2π σ(S^{m−1}))⁻¹ ∫∫ K₊(z, e^{iθ}ω) F(θ, ω)`.
* `intervalIntegral_two_pi_eq_two_mul`, `cauchyHuaKernel_reproducing_half` — the integrand is a
  function of `e^{iθ}ω`, so the half range `θ ∈ [0, π]` with `(π σ(S^{m−1}))⁻¹` gives the same
  value: the printed formula holds without the conjugation.
* `printedReproducingIntegral_coord`, `not_printed_reproducing_formula` — **the printed formula
  is false**: with `conj(K₊)` its right-hand side vanishes on the coordinate function `w₀` at
  every `z` of the Lie ball, while `w₀ = 1/2` at `z = e₀/2`.

## Hypotheses

`m ≥ 2` (the zonal harmonics of `S^{m−1}` and the Fischer decomposition; `m = 2` is covered).
Holomorphy is `DifferentiableOn ℂ` together with analyticity at `0`: mathlib has no theorem
that complex differentiability in several variables implies analyticity, and the homogeneous
expansion of `f` at `0` is its power series there.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Metric Set Filter Topology Finset MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ### The Gegenbauer polynomial `C_n^{m/2}` as a sum of zonal harmonics -/

/-- **`σ(S^{m−1}) Z_k = C_k^{m/2} − C_{k−2}^{m/2}`**, `m ≥ 2`, on `⟨η, ω⟩`, with
`C_{−2} = C_{−1} = 0`: for `m ≥ 3` from the addition theorem and
`(k + μ) C_k^μ = μ (C_k^{μ+1} − C_{k−2}^{μ+1})`, `μ = (m − 2)/2`; for `m = 2` from
`Z_k = T_k/π` and `2T_k = U_k − U_{k−2}`. -/
theorem sphereMeasure_real_mul_zonalKernel (hm : 2 ≤ m) (k : ℕ) (η ω : unitSphere m) :
    (sphereMeasure m).real Set.univ * zonalKernel m k η ω =
      (gegenbauerPolynomial ((m : ℝ) / 2) k).eval (inner ℝ (η : EuclideanSpace ℝ (Fin m)) ω) -
        if 2 ≤ k then
          (gegenbauerPolynomial ((m : ℝ) / 2) (k - 2)).eval
            (inner ℝ (η : EuclideanSpace ℝ (Fin m)) ω)
        else 0 := by
  rcases hm.eq_or_lt with rfl | h3
  · set t := inner ℝ (η : EuclideanSpace ℝ (Fin 2)) ω
    have hμ : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have hU : ∀ j : ℕ, (gegenbauerPolynomial 1 j).eval t =
        (Polynomial.Chebyshev.U ℝ j).eval t := fun j => by
      rw [gegenbauerPolynomial_one_eq_chebyshev_U]
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hμ, sphereMeasure_real_univ_two]
    rcases k with _ | _ | k
    · rw [zonalKernel_zero le_rfl, sphereMeasure_real_univ_two]
      simp only [show ¬ 2 ≤ 0 by omega, ↓reduceIte, sub_zero, gegenbauerPolynomial_zero,
        Polynomial.eval_one]
      field_simp
    · rw [zonalKernel_two_eq_chebyshev le_rfl]
      simp only [show ¬ 2 ≤ 0 + 1 by omega, ↓reduceIte, sub_zero, zero_add,
        gegenbauerPolynomial_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      push_cast
      simp only [Polynomial.Chebyshev.T_one, Polynomial.eval_X]
      field_simp
      rfl
    · rw [zonalKernel_two_eq_chebyshev (by omega), hU, hU]
      simp only [show 2 ≤ k + 1 + 1 by omega, ↓reduceIte, show k + 1 + 1 - 2 = k by omega]
      have hT := congrArg (Polynomial.eval t)
        (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ (k : ℤ))
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_ofNat] at hT
      push_cast at hT ⊢
      rw [show ((k : ℤ) + 1 + 1) = (k : ℤ) + 2 by ring]
      field_simp
      linear_combination hT
  · have h3' : 3 ≤ m := h3
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast h3'
    rw [zonalKernel_eq_gegenbauerPolynomial h3']
    set t := inner ℝ (η : EuclideanSpace ℝ (Fin m)) ω
    set μ : ℝ := ((m : ℝ) - 2) / 2 with hμ
    have key := add_mul_gegenbauerPolynomial_eval μ t k
    rw [show μ + 1 = (m : ℝ) / 2 by rw [hμ]; ring] at key
    have hσ : 0 < (sphereMeasure m).real Set.univ := sphereMeasure_real_univ_pos (by omega)
    have hμ0 : μ ≠ 0 := by rw [hμ]; intro h; linarith
    have hm2 : (m : ℝ) - 2 ≠ 0 := by intro h; linarith
    have e : (sphereMeasure m).real Set.univ * ((2 * (k : ℝ) + m - 2) /
        ((m - 2) * (sphereMeasure m).real Set.univ) * (gegenbauerPolynomial μ k).eval t) =
        ((k : ℝ) + μ) * (gegenbauerPolynomial μ k).eval t / μ := by
      rw [hμ]; field_simp; ring
    rw [e, key]
    field_simp

/-- Telescoping in steps of two: `∑_{l ≤ n/2} (c_{n−2l} − c_{n−2l−2}) = c_n`, with
`c_{−2} = c_{−1} = 0`. -/
theorem sum_range_sub_two_telescope (c : ℕ → ℝ) (n : ℕ) :
    ∑ l ∈ range (n / 2 + 1),
      (c (n - 2 * l) - if 2 ≤ n - 2 * l then c (n - 2 * l - 2) else 0) = c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [show (n + 2) / 2 + 1 = n / 2 + 1 + 1 by omega, Finset.sum_range_succ']
    have hrest : ∑ l ∈ range (n / 2 + 1),
        (c (n + 2 - 2 * (l + 1)) -
          if 2 ≤ n + 2 - 2 * (l + 1) then c (n + 2 - 2 * (l + 1) - 2) else 0) = c n := by
      rw [← ih n (by omega)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show n + 2 - 2 * (l + 1) = n - 2 * l by omega]
    rw [hrest]
    simp only [mul_zero, Nat.sub_zero, show 2 ≤ n + 2 by omega, ↓reduceIte,
      show n + 2 - 2 = n by omega]
    ring

/-- **`C_n^{m/2}(⟨η, ω⟩) = σ(S^{m−1}) ∑_{l ≤ n/2} Z_{n−2l}(η, ω)`**, `m ≥ 2`: the Gegenbauer
polynomial of the Cauchy–Hua kernel is a sum of zonal harmonics
([BDSVA, §3, p. 3]: `C_n^λ = ∑_l (n − 2l + λ − 1)/(λ − 1) C_{n−2l}^{λ−1}`, `λ = m/2`). -/
theorem gegenbauerPolynomial_eval_eq_sum_zonalKernel (hm : 2 ≤ m) (n : ℕ) (η ω : unitSphere m) :
    (gegenbauerPolynomial ((m : ℝ) / 2) n).eval (inner ℝ (η : EuclideanSpace ℝ (Fin m)) ω) =
      (sphereMeasure m).real Set.univ *
        ∑ l ∈ range (n / 2 + 1), zonalKernel m (n - 2 * l) η ω := by
  rw [Finset.mul_sum]
  simp_rw [sphereMeasure_real_mul_zonalKernel hm]
  exact (sum_range_sub_two_telescope
    (fun k => (gegenbauerPolynomial ((m : ℝ) / 2) k).eval
      (inner ℝ (η : EuclideanSpace ℝ (Fin m)) ω)) n).symm

/-! ### The reproducing property for real polynomials -/

/-- **`C_n^{m/2}` reproduces the homogeneous polynomials of degree `n` on the sphere**, `m ≥ 2`:
`∫ C_n^{m/2}(⟨η, ω⟩) p(ω) dσ(ω) = σ(S^{m−1}) p(η)` for `p` real homogeneous of degree `n`.  The
Fischer decomposition `p = ∑_j |x|^{2j} H_j`, `H_j` harmonic of degree `n − 2j`, gives
`p|_S = ∑_j H_j|_S`, and `Z_{n−2l}(η, ·)` reproduces `H_l` and annihilates the other `H_j`. -/
theorem integral_gegenbauerPolynomial_mul_scalarSphereRestrict (hm : 2 ≤ m) {n : ℕ}
    {p : MvPolynomial (Fin m) ℝ} (hp : p.IsHomogeneous n) (η : unitSphere m) :
    ∫ ω, (gegenbauerPolynomial ((m : ℝ) / 2) n).eval (inner ℝ (η : EuclideanSpace ℝ (Fin m)) ω) *
        scalarSphereRestrict m p ω ∂sphereMeasure m =
      (sphereMeasure m).real Set.univ * scalarSphereRestrict m p η := by
  obtain ⟨H, hH⟩ := scalarFischerAssembly_surjective (n := m) (d := n) (by omega)
    ⟨p, (MvPolynomial.mem_homogeneousSubmodule n p).2 hp⟩
  have hpH : p = ∑ j : Fin (n / 2 + 1), scalarRadiusSquared m ^ (j : ℕ) * (H j).1 := by
    have := congrArg Subtype.val hH
    rw [scalarFischerAssembly_apply] at this
    exact this.symm
  have hres : ∀ ω, scalarSphereRestrict m p ω =
      ∑ j : Fin (n / 2 + 1), scalarSphereRestrict m (H j).1 ω := fun ω => by
    conv_lhs => rw [hpH]
    rw [map_sum, Finset.sum_apply]
    simp only [scalarSphereRestrict_scalarRadiusSquared_pow_mul]
  have hint : ∀ (k : ℕ) (q : MvPolynomial (Fin m) ℝ),
      Integrable (fun ω => zonalKernel m k η ω * scalarSphereRestrict m q ω) (sphereMeasure m) :=
    fun k q => integrable_sphereMeasure_of_continuous
      ((continuous_zonalKernel_right k η).mul (continuous_scalarSphereRestrict q))
  have hterm : ∀ j : Fin (n / 2 + 1),
      ∫ ω, (gegenbauerPolynomial ((m : ℝ) / 2) n).eval
          (inner ℝ (η : EuclideanSpace ℝ (Fin m)) ω) * scalarSphereRestrict m (H j).1 ω
          ∂sphereMeasure m =
        (sphereMeasure m).real Set.univ * scalarSphereRestrict m (H j).1 η := by
    intro j
    simp_rw [gegenbauerPolynomial_eval_eq_sum_zonalKernel hm n η, mul_assoc, Finset.sum_mul]
    rw [integral_const_mul, integral_finsetSum _ fun l _ => hint _ _]
    simp_rw [integral_zonalKernel_mul_scalarSphereRestrict _ (H j).2 η]
    congr 1
    rw [Finset.sum_eq_single_of_mem (j : ℕ) (Finset.mem_range.2 j.2)]
    · simp
    intro l hl hlj
    have hl' := Finset.mem_range.1 hl
    have hj' := j.2
    simp only [show ¬ (n - 2 * l = n - 2 * (j : ℕ)) by omega, ↓reduceIte]
  have hintH : ∀ j : Fin (n / 2 + 1), Integrable (fun ω : unitSphere m =>
      (gegenbauerPolynomial ((m : ℝ) / 2) n).eval (inner ℝ (η : EuclideanSpace ℝ (Fin m)) ω) *
        scalarSphereRestrict m (H j).1 ω) (sphereMeasure m) := fun j =>
    integrable_sphereMeasure_of_continuous
      (((Polynomial.continuous _).comp (continuous_const.inner continuous_subtype_val)).mul
        (continuous_scalarSphereRestrict _))
  simp_rw [hres, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hintH j]
  exact Finset.sum_congr rfl fun j _ => hterm j

/-! ### The reproducing property for complex polynomials at complex points -/

/-- A complex polynomial at a real point, as a combination of real monomials. -/
theorem eval_euclideanRealPoint_eq_sum (P : MvPolynomial (Fin m) ℂ)
    (x : EuclideanSpace ℝ (Fin m)) :
    MvPolynomial.eval (euclideanRealPoint x) P =
      ∑ d ∈ P.support, P.coeff d *
        ((MvPolynomial.eval (euclideanSpaceEquiv m x) (MvPolynomial.monomial d (1 : ℝ)) : ℝ) :
          ℂ) := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  push_cast
  simp

/-- **The reproducing property at real points**, `m ≥ 2`: for `P` complex homogeneous of degree
`n` and `x ∈ ℝ^m`, `∫ Q_n(x, ω) P(ω) dσ(ω) = σ(S^{m−1}) P(x)`.  With `x = |x|η`,
`Q_n(x, ω) = |x|ⁿ C_n^{m/2}(⟨ω, η⟩)`, and `P` is a combination of real monomials of degree `n`
(`integral_gegenbauerPolynomial_mul_scalarSphereRestrict`). -/
theorem integral_eval_cauchyHuaPoly_mul_euclideanRealPoint (hm : 2 ≤ m) {n : ℕ}
    {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous n) (x : EuclideanSpace ℝ (Fin m)) :
    ∫ ω : unitSphere m, MvPolynomial.eval (euclideanRealPoint x)
        (cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m))) *
        MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) P
        ∂sphereMeasure m =
      (sphereMeasure m).real Set.univ * MvPolynomial.eval (euclideanRealPoint x) P := by
  have hm0 : 0 < m := by omega
  set η := sphereDirection hm0 x
  have hη : ‖η‖ = 1 := norm_sphereDirection hm0 x
  set η' : unitSphere m := ⟨η, by simpa using hη⟩
  set mono : (Fin m →₀ ℕ) → MvPolynomial (Fin m) ℝ := fun d => MvPolynomial.monomial d 1
  have hmono : ∀ d ∈ P.support, (mono d).IsHomogeneous n := fun d hd =>
    MvPolynomial.isWeightedHomogeneous_monomial 1 d 1 (hP (MvPolynomial.mem_support_iff.1 hd))
  have hx : x = ‖x‖ • η := (norm_smul_sphereDirection hm0 x).symm
  have hint : ∀ d, Integrable (fun ω : unitSphere m =>
      (gegenbauerPolynomial ((m : ℝ) / 2) n).eval (inner ℝ (η' : EuclideanSpace ℝ (Fin m)) ω) *
        scalarSphereRestrict m (mono d) ω) (sphereMeasure m) := fun d =>
    integrable_sphereMeasure_of_continuous
      (((Polynomial.continuous _).comp (continuous_const.inner continuous_subtype_val)).mul
        (continuous_scalarSphereRestrict _))
  have hlhs : ∀ ω : unitSphere m, MvPolynomial.eval (euclideanRealPoint x)
        (cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m))) *
        MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) P =
      ∑ d ∈ P.support, P.coeff d * (((‖x‖ ^ n * ((gegenbauerPolynomial ((m : ℝ) / 2) n).eval
        (inner ℝ (η' : EuclideanSpace ℝ (Fin m)) ω) * scalarSphereRestrict m (mono d) ω)) : ℝ) :
          ℂ) := fun ω => by
    conv_lhs => rw [hx]
    rw [eval_cauchyHuaPoly_euclideanRealPoint_smul n _ hη, eval_euclideanRealPoint_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [scalarSphereRestrict_apply, real_inner_comm]
    push_cast
    ring
  simp_rw [hlhs]
  rw [integral_finsetSum _ fun d _ => ?_]
  swap
  · exact (((hint d).const_mul (‖x‖ ^ n)).ofReal (𝕜 := ℂ)).const_mul (P.coeff d)
  have hrhs : MvPolynomial.eval (euclideanRealPoint x) P =
      ((‖x‖ ^ n : ℝ) : ℂ) * MvPolynomial.eval (euclideanRealPoint η) P := by
    conv_lhs => rw [hx]
    rw [euclideanRealPoint_smul, eval_smul_of_isHomogeneous hP]
    push_cast; ring
  rw [hrhs, eval_euclideanRealPoint_eq_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [integral_const_mul, integral_complex_ofReal, integral_const_mul,
    integral_gegenbauerPolynomial_mul_scalarSphereRestrict hm (hmono d hd) η',
    scalarSphereRestrict_apply]
  push_cast
  ring

/-- Evaluation at `ω` of continuous functions on the sphere, as a ring homomorphism. -/
def sphereEvalRingHom (ω : unitSphere m) : C(unitSphere m, ℂ) →+* ℂ :=
  (Pi.evalRingHom (fun _ : unitSphere m => ℂ) ω).comp ContinuousMap.coeFnRingHom

@[simp]
theorem sphereEvalRingHom_apply (ω : unitSphere m) (f : C(unitSphere m, ℂ)) :
    sphereEvalRingHom ω f = f ω :=
  rfl

/-- **Integration of a polynomial with continuous coefficients**: for `Φ` a polynomial in `z`
whose coefficients are continuous functions of `ω ∈ S^{m−1}` and `g` continuous,
`∫ Φ(z, ω) g(ω) dσ(ω)` is the polynomial in `z` with the integrated coefficients. -/
theorem integral_eval_map_mul (Φ : MvPolynomial (Fin m) C(unitSphere m, ℂ))
    {g : unitSphere m → ℂ} (hg : Continuous g) (z : Fin m → ℂ) :
    ∫ ω : unitSphere m, MvPolynomial.eval z (MvPolynomial.map (sphereEvalRingHom ω) Φ) * g ω
        ∂sphereMeasure m =
      MvPolynomial.eval z (∑ d ∈ Φ.support,
        MvPolynomial.monomial d (∫ ω : unitSphere m, Φ.coeff d ω * g ω ∂sphereMeasure m)) := by
  simp_rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq, sphereEvalRingHom_apply,
    Finset.sum_mul]
  rw [integral_finsetSum _ fun d _ => ?_]
  swap
  · exact integrable_sphereMeasure_of_continuous
      (((Φ.coeff d).continuous.mul continuous_const).mul hg)
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  simp_rw [mul_right_comm _ _ (g _)]
  rw [integral_mul_const]

/-- The coordinate `ω ↦ ωⱼ` as a continuous function on the sphere. -/
def sphereCoord (j : Fin m) : C(unitSphere m, ℂ) :=
  ⟨fun ω => (((ω : EuclideanSpace ℝ (Fin m)) j : ℝ) : ℂ), by fun_prop⟩

/-- `Q_n(z, ω)` as a polynomial in `z` whose coefficients are polynomials in `ω`, continuous on
the sphere. -/
def cauchyHuaPolyFamily (m n : ℕ) : MvPolynomial (Fin m) C(unitSphere m, ℂ) :=
  ∑ i ∈ range (n / 2 + 1),
    MvPolynomial.C (ContinuousMap.const _ ((gegenbauerTermCoeff ((m : ℝ) / 2) n i : ℝ) : ℂ)) *
      (∑ j, MvPolynomial.C (sphereCoord j) * MvPolynomial.X j) ^ (n - 2 * i) *
      (∑ j, MvPolynomial.X j ^ 2) ^ i

theorem map_cauchyHuaPolyFamily (n : ℕ) (ω : unitSphere m) :
    MvPolynomial.map (sphereEvalRingHom ω) (cauchyHuaPolyFamily m n) =
      cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m)) := by
  simp [cauchyHuaPolyFamily, cauchyHuaPoly, lieBilinPoly, polyRadiusSq, sphereCoord]

/-- **The reproducing property of `Q_n` for homogeneous polynomials** [BDSVA, §3–4], `m ≥ 2`:
for `P` complex homogeneous of degree `n` and every `z ∈ ℂ^m`,
`∫ Q_n(z, ω) P(ω) dσ(ω) = σ(S^{m−1}) P(z)`.  Both sides are polynomials in `z`
(`integral_eval_map_mul`), equal at real points
(`integral_eval_cauchyHuaPoly_mul_euclideanRealPoint`), hence equal
(`eq_of_forall_eval_euclideanRealPoint_eq`). -/
theorem integral_eval_cauchyHuaPoly_mul (hm : 2 ≤ m) {n : ℕ} {P : MvPolynomial (Fin m) ℂ}
    (hP : P.IsHomogeneous n) (z : Fin m → ℂ) :
    ∫ ω : unitSphere m, MvPolynomial.eval z (cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m))) *
        MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) P
        ∂sphereMeasure m =
      (sphereMeasure m).real Set.univ * MvPolynomial.eval z P := by
  have hg : Continuous fun ω : unitSphere m =>
      MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) P :=
    (MvPolynomial.continuous_eval P).comp
      (continuous_euclideanRealPoint.comp continuous_subtype_val)
  have key : ∀ y : Fin m → ℂ,
      ∫ ω : unitSphere m, MvPolynomial.eval y (cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m))) *
        MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) P
        ∂sphereMeasure m =
      MvPolynomial.eval y (∑ d ∈ (cauchyHuaPolyFamily m n).support,
        MvPolynomial.monomial d (∫ ω : unitSphere m, (cauchyHuaPolyFamily m n).coeff d ω *
          MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) P
          ∂sphereMeasure m)) := fun y => by
    rw [← integral_eval_map_mul _ hg y]
    simp_rw [map_cauchyHuaPolyFamily]
  have hpoly : ∑ d ∈ (cauchyHuaPolyFamily m n).support,
      MvPolynomial.monomial d (∫ ω : unitSphere m, (cauchyHuaPolyFamily m n).coeff d ω *
        MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) P
        ∂sphereMeasure m) =
      MvPolynomial.C ((sphereMeasure m).real Set.univ : ℂ) * P := by
    refine eq_of_forall_eval_euclideanRealPoint_eq fun x => ?_
    rw [← key, integral_eval_cauchyHuaPoly_mul_euclideanRealPoint hm hP x, map_mul,
      MvPolynomial.eval_C]
  rw [key, hpoly, map_mul, MvPolynomial.eval_C]

/-! ### The reproducing property on the Lie sphere -/

theorem continuous_lieSpherePoint :
    Continuous fun q : ℝ × EuclideanSpace ℝ (Fin m) => lieSpherePoint q.1 q.2 :=
  (by fun_prop : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin m) => Complex.exp (q.1 * I)).smul
    (continuous_euclideanRealPoint.comp continuous_snd)

/-- The slices `ζ ↦ f(ζy)` of a function holomorphic on `{L < ρ}` are holomorphic on the closed
disc of radius `R` when `R L(y) < ρ`. -/
theorem differentiableOn_slice {f : (Fin m → ℂ) → ℂ} {ρ : ℝ}
    (hf : DifferentiableOn ℂ f {z | lieNorm z < ρ}) {y : Fin m → ℂ} {R : ℝ}
    (hR : R * lieNorm y < ρ) :
    DifferentiableOn ℂ (fun ζ : ℂ => f (ζ • y)) (closedBall 0 R) := by
  refine hf.comp (by fun_prop : Differentiable ℂ fun ζ : ℂ => ζ • y).differentiableOn
    fun ζ hζ => ?_
  rw [mem_closedBall, dist_zero_right] at hζ
  simp only [mem_ofPred_eq]
  rw [lieNorm_smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hζ (lieNorm_nonneg y)) hR

/-- **The reproducing property of the Cauchy–Hua kernel** [BDSVA, §3, p. 3, and §4, Step 4,
p. 6], `m ≥ 2`: for `f` holomorphic on a neighbourhood `{L < ρ}`, `ρ > 1`, of the closed Lie
ball (and analytic at `0`), and `z` in the Lie ball,
`f(z) = (2π σ(S^{m−1}))⁻¹ ∫₀^{2π} ∫_{S^{m−1}} K₊(z, e^{iθ}ω) f(e^{iθ}ω) dσ(ω) dθ`.
Expand `K₊(z, e^{iθ}ω) = ∑ₙ e^{−inθ} Q_n(z, ω)` and `f(e^{iθ}ω) = ∑ₖ e^{ikθ} P_k(ω)`, `P_k` the
homogeneous terms of `f` at `0`: the `θ`-integral keeps `∑ₙ 2π Q_n(z, ω) P_n(ω)`
(`eval_taylorPoly_eq_integral`), the `ω`-integral of each term is `2π σ(S^{m−1}) P_n(z)`
(`integral_eval_cauchyHuaPoly_mul`), and `∑ₙ P_n(z) = f(z)` (`hasSum_taylorPoly_slice`); the
interchanges are dominated by `∑ₙ C_n^{m/2}(1) L(z)ⁿ sup_{LS} |f|`.  The kernel enters without
complex conjugation (see `not_printed_reproducing_formula`). -/
theorem cauchyHuaKernel_reproducing (hm : 2 ≤ m) {f : (Fin m → ℂ) → ℂ} {ρ : ℝ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f {z | lieNorm z < ρ}) (hf0 : AnalyticAt ℂ f 0)
    {z : Fin m → ℂ} (hz : z ∈ lieBall m) :
    f z = ((2 * Real.pi * (sphereMeasure m).real Set.univ : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ω : unitSphere m,
        cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m)) *
          f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))) ∂sphereMeasure m := by
  have hm0 : 0 < m := by omega
  obtain ⟨p, hp⟩ := hf0
  set A := (sphereMeasure m).real Set.univ
  have hA : 0 < A := sphereMeasure_real_univ_pos hm0
  have hπ : 0 < 2 * Real.pi := by positivity
  set P : ℕ → MvPolynomial (Fin m) ℂ := fun n => taylorPoly p n
  have hzL : lieNorm z < 1 := hz
  -- the homogeneous expansion at `z`
  have hsum : HasSum (fun n => MvPolynomial.eval z (P n)) (f z) := by
    have h := hasSum_taylorPoly_slice hp (z := z) (R := (1 + ρ) / 2) (by linarith)
      (differentiableOn_slice hf (by nlinarith [lieNorm_nonneg z])) (ζ := 1)
      (by rw [norm_one]; linarith)
    simpa using h
  -- `f` on the Lie sphere
  have hLS : ∀ θ (ω : unitSphere m),
      lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ∈ {z | lieNorm z < ρ} := fun θ ω => by
    simp only [mem_ofPred_eq]
    rw [lieNorm_lieSpherePoint θ (norm_coe_unitSphere ω)]
    exact hρ
  have hfc : Continuous fun q : ℝ × unitSphere m =>
      f (lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m))) :=
    hf.continuousOn.comp_continuous (continuous_lieSpherePoint.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) fun q => hLS q.1 q.2
  obtain ⟨M, hM⟩ : ∃ M, ∀ θ (ω : unitSphere m),
      ‖f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)))‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_lieSphere.exists_bound_of_continuousOn
      (hf.continuousOn.mono fun w hw => by
        simp only [mem_ofPred_eq]
        rw [lieNorm_eq_one_of_mem_lieSphere hw]
        exact hρ)
    exact ⟨M, fun θ ω => hM _ (lieSpherePoint_mem_lieSphere θ (norm_coe_unitSphere ω))⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM 0 ⟨EuclideanSpace.single (⟨0, hm0⟩ : Fin m) 1, by simp⟩)
  -- the Fourier coefficients of `f` on the circles `θ ↦ e^{iθ}ω`
  have ha : ∀ (n : ℕ) (ω : unitSphere m),
      ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (-((n : ℝ) * θ) * I) *
          f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))) =
        (2 * Real.pi : ℂ) * MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m)))
          (P n) := by
    intro n ω
    have h := eval_taylorPoly_eq_integral hp
      (z := euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m)))
      (differentiableOn_slice hf (by
        rw [lieNorm_euclideanRealPoint, norm_coe_unitSphere, one_mul]; exact hρ)) n
    rw [h, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hπ.ne'), one_mul]
    rfl
  have hPbound : ∀ (n : ℕ) (ω : unitSphere m),
      ‖MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) (P n)‖ ≤ M := by
    intro n ω
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (C := M) (f := fun θ => Complex.exp (-((n : ℝ) * θ) * I) *
        f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)))) fun θ _ => by
      rw [norm_mul, show -((n : ℝ) * θ) * I = ((-((n : ℝ) * θ) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hM θ ω
    rw [ha, norm_mul, sub_zero, abs_of_pos hπ, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg hπ.le]] at hle
    nlinarith
  set B : ℕ → ℝ := fun n => (gegenbauerPolynomial ((m : ℝ) / 2) n).eval 1 * lieNorm z ^ n
  have hBs : Summable B := summable_cauchyHuaBound hz
  have hB0 : ∀ n, 0 ≤ B n := fun n => (norm_nonneg _).trans
    (norm_eval_cauchyHuaPoly_le hm0 n (ω := EuclideanSpace.single (⟨0, hm0⟩ : Fin m) 1)
      (by simp) z)
  -- the `θ`-integral for fixed `ω`
  set Iθ : unitSphere m → ℂ := fun ω => ∫ θ in (0 : ℝ)..2 * Real.pi,
    cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m)) *
      f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)))
  have hI : ∀ ω : unitSphere m, HasSum (fun n => (2 * Real.pi : ℂ) *
      (MvPolynomial.eval z (cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m))) *
        MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) (P n))) (Iθ ω) := by
    intro ω
    have hcθ : Continuous fun θ : ℝ => f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))) :=
      hfc.comp (continuous_id.prodMk continuous_const)
    have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
      (a := 0) (b := 2 * Real.pi)
      (F := fun (n : ℕ) θ => Complex.exp (-((n : ℝ) * θ) * I) *
        MvPolynomial.eval z (cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m))) *
          f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))))
      (f := fun θ => cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m)) *
        f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))))
      (fun n _ => B n * M)
      (fun n => (((by fun_prop : Continuous fun θ : ℝ => Complex.exp (-((n : ℝ) * θ) * I)).mul
        continuous_const).mul hcθ).aestronglyMeasurable)
      (fun n => ae_of_all _ fun θ _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_cauchyHuaKernel_term_le hm0 z θ (norm_coe_unitSphere ω) n)
          (hM θ ω) (norm_nonneg _) (hB0 n))
      (ae_of_all _ fun θ _ => hBs.mul_right M) intervalIntegrable_const
      (ae_of_all _ fun θ _ =>
        (hasSum_cauchyHuaKernel hm0 hz θ (norm_coe_unitSphere ω)).mul_right _)
    convert h using 1
    funext n
    have e : (fun θ : ℝ => Complex.exp (-((n : ℝ) * θ) * I) *
        MvPolynomial.eval z (cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m))) *
          f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)))) =
        fun θ : ℝ => MvPolynomial.eval z (cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m))) *
          (Complex.exp (-((n : ℝ) * θ) * I) *
            f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)))) := by
      funext θ; ring
    rw [e, intervalIntegral.integral_const_mul, ha]
    ring
  -- the `ω`-integral
  have hcω : ∀ n, Continuous fun ω : unitSphere m => (2 * Real.pi : ℂ) *
      (MvPolynomial.eval z (cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m))) *
        MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) (P n)) := fun n =>
    continuous_const.mul (((continuous_eval_cauchyHuaPoly n z).comp continuous_subtype_val).mul
      ((MvPolynomial.continuous_eval _).comp
        (continuous_euclideanRealPoint.comp continuous_subtype_val)))
  have hout := hasSum_integral_of_dominated_convergence (μ := sphereMeasure m)
    (fun n _ => 2 * Real.pi * (B n * M)) (fun n => (hcω n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun ω => by
      rw [norm_mul, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg hπ.le], norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (norm_eval_cauchyHuaPoly_le hm0 n (norm_coe_unitSphere ω) z) (hPbound n ω)
        (norm_nonneg _) (hB0 n)) hπ.le)
    (ae_of_all _ fun _ => (hBs.mul_right M).mul_left _) (integrable_const _) (ae_of_all _ hI)
  have hterm : ∀ n, ∫ ω : unitSphere m, (2 * Real.pi : ℂ) *
      (MvPolynomial.eval z (cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m))) *
        MvPolynomial.eval (euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) (P n))
        ∂sphereMeasure m = ((2 * Real.pi * A : ℝ) : ℂ) * MvPolynomial.eval z (P n) := by
    intro n
    rw [integral_const_mul, integral_eval_cauchyHuaPoly_mul hm (isHomogeneous_taylorPoly p n) z]
    push_cast
    ring
  simp_rw [hterm] at hout
  have hIval : ∫ ω : unitSphere m, Iθ ω ∂sphereMeasure m = ((2 * Real.pi * A : ℝ) : ℂ) * f z :=
    hout.unique (hsum.mul_left _)
  -- Fubini
  have hint : Integrable (Function.uncurry fun (θ : ℝ) (ω : unitSphere m) =>
      cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m)) *
        f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))))
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod (sphereMeasure m)) :=
    Integrable.of_bound ((continuous_cauchyHuaKernel hm0 hz).mul hfc).aestronglyMeasurable
      (cauchyHuaBound z * M) (ae_of_all _ fun q => by
        simp only [Function.uncurry, norm_mul]
        exact mul_le_mul (norm_cauchyHuaKernel_le hm0 hz q.1 (norm_coe_unitSphere q.2))
          (hM q.1 q.2) (norm_nonneg _)
          ((norm_nonneg _).trans (norm_cauchyHuaKernel_le hm0 hz q.1 (norm_coe_unitSphere q.2))))
  have hswap : ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ω : unitSphere m,
      cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m)) *
        f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))) ∂sphereMeasure m =
      ∫ ω : unitSphere m, Iθ ω ∂sphereMeasure m := by
    simp only [Iθ]
    simp_rw [intervalIntegral.integral_of_le hπ.le]
    exact integral_integral_swap hint
  rw [hswap, hIval, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (mul_pos hπ hA).ne'),
    one_mul]

/-- A neighbourhood of the closed Lie ball contains a larger Lie ball `{L < ρ}`, `ρ > 1`. -/
theorem exists_lieNorm_lt_subset {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    (hcl : closure (lieBall m) ⊆ U) : ∃ ρ > 1, {z | lieNorm z < ρ} ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_closure_lieBall.exists_thickening_subset_open hU hcl
  refine ⟨1 + δ / 2, by linarith, fun y hy => hsub ?_⟩
  simp only [mem_ofPred_eq] at hy
  rw [Metric.mem_thickening_iff]
  rcases le_or_gt (lieNorm y) 1 with h | h
  · exact ⟨y, by rw [closure_lieBall]; exact h, by rw [dist_self]; exact hδ⟩
  · have hL : 0 < lieNorm y := by linarith
    refine ⟨((lieNorm y)⁻¹ : ℂ) • y, ?_, ?_⟩
    · rw [closure_lieBall]
      simp only [mem_ofPred_eq]
      rw [lieNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL.le,
        inv_mul_cancel₀ hL.ne']
    · rw [dist_eq_norm, show y - ((lieNorm y)⁻¹ : ℂ) • y = ((1 - (lieNorm y)⁻¹ : ℝ) : ℂ) • y by
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv, sub_smul, one_smul],
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (by
          rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h.le)]
      calc (1 - (lieNorm y)⁻¹) * ‖y‖ ≤ (1 - (lieNorm y)⁻¹) * lieNorm y :=
            mul_le_mul_of_nonneg_left (norm_le_lieNorm y) (by
              rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h.le)
        _ = lieNorm y - 1 := by field_simp
        _ < δ := by linarith

/-- **The reproducing property for functions holomorphic near the closed Lie ball** [BDSVA, §3,
p. 3], `m ≥ 2`: for `f` analytic on an open `U ⊇ closure LB` and `z ∈ LB`,
`f(z) = (2π σ(S^{m−1}))⁻¹ ∫₀^{2π} ∫_{S^{m−1}} K₊(z, e^{iθ}ω) f(e^{iθ}ω) dσ(ω) dθ`. -/
theorem cauchyHuaKernel_reproducing_of_analyticOnNhd (hm : 2 ≤ m) {f : (Fin m → ℂ) → ℂ}
    {U : Set (Fin m → ℂ)} (hU : IsOpen U) (hcl : closure (lieBall m) ⊆ U)
    (hf : AnalyticOnNhd ℂ f U) {z : Fin m → ℂ} (hz : z ∈ lieBall m) :
    f z = ((2 * Real.pi * (sphereMeasure m).real Set.univ : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ω : unitSphere m,
        cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m)) *
          f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))) ∂sphereMeasure m := by
  obtain ⟨ρ, hρ, hsub⟩ := exists_lieNorm_lt_subset hU hcl
  exact cauchyHuaKernel_reproducing hm hρ (hf.differentiableOn.mono hsub)
    (hf 0 (hcl (subset_closure (by simp [mem_lieBall, lieNorm_zero])))) hz

/-! ### The half range `θ ∈ [0, π]` and the printed formula -/

/-- **Halving the `θ`-range**: if `G(θ + π, −ω) = G(θ, ω)` (a function of `e^{iθ}ω` only),
`∫₀^{2π} ∫_S G = 2 ∫₀^π ∫_S G`, since `σ` is invariant under `ω ↦ −ω`. -/
theorem intervalIntegral_two_pi_eq_two_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → unitSphere m → E} (hG : Continuous (Function.uncurry G))
    (hsym : ∀ θ ω, G (θ + Real.pi) (sphereAntipode m ω) = G θ ω) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ω, G θ ω ∂sphereMeasure m =
      (2 : ℝ) • ∫ θ in (0 : ℝ)..Real.pi, ∫ ω, G θ ω ∂sphereMeasure m := by
  have hF : Continuous fun θ => ∫ ω, G θ ω ∂sphereMeasure m := by
    have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure m) hG
      (isCompact_univ (X := unitSphere m))
    simpa only [Measure.restrict_univ] using h
  have hshift : ∀ θ, ∫ ω, G (θ + Real.pi) ω ∂sphereMeasure m = ∫ ω, G θ ω ∂sphereMeasure m :=
    fun θ => by
      rw [← integral_comp_linearIsometrySphereHomeomorph (LinearIsometryEquiv.neg ℝ)]
      exact integral_congr_ae (ae_of_all _ fun ω => hsym θ ω)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := Real.pi)
    (c := 2 * Real.pi) (μ := MeasureTheory.volume) (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)
  have hsecond : ∫ θ in Real.pi..2 * Real.pi, ∫ ω, G θ ω ∂sphereMeasure m =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ ω, G θ ω ∂sphereMeasure m := by
    have h := intervalIntegral.integral_comp_add_right
      (fun θ => ∫ ω, G θ ω ∂sphereMeasure m) (a := 0) (b := Real.pi) Real.pi
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h
    rw [← h]
    simp_rw [hshift]
  rw [← hsplit, hsecond, two_smul]

/-- **The reproducing formula on the half range** `θ ∈ [0, π]` (the form of [BDSVA, §4,
Step 4, p. 6], without its complex conjugation): `f(z) = (π σ(S^{m−1}))⁻¹ ∫₀^π ∫_S K₊ f`, the
integrand being a function of `e^{iθ}ω`. -/
theorem cauchyHuaKernel_reproducing_half (hm : 2 ≤ m) {f : (Fin m → ℂ) → ℂ} {ρ : ℝ}
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f {z | lieNorm z < ρ}) (hf0 : AnalyticAt ℂ f 0)
    {z : Fin m → ℂ} (hz : z ∈ lieBall m) :
    f z = ((Real.pi * (sphereMeasure m).real Set.univ : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..Real.pi, ∫ ω : unitSphere m,
        cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m)) *
          f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))) ∂sphereMeasure m := by
  have hm0 : 0 < m := by omega
  have hLS : ∀ θ (ω : unitSphere m),
      lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ∈ {z | lieNorm z < ρ} := fun θ ω => by
    simp only [mem_ofPred_eq]
    rw [lieNorm_lieSpherePoint θ (norm_coe_unitSphere ω)]
    exact hρ
  have hfc : Continuous fun q : ℝ × unitSphere m =>
      f (lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m))) :=
    hf.continuousOn.comp_continuous (continuous_lieSpherePoint.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) fun q => hLS q.1 q.2
  have h := intervalIntegral_two_pi_eq_two_mul (m := m)
    (G := fun θ (ω : unitSphere m) => cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m)) *
      f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))))
    ((continuous_cauchyHuaKernel hm0 hz).mul hfc) fun θ ω => by
      simp only [coe_sphereAntipode, cauchyHuaKernel_add_pi_neg, lieSpherePoint_add_pi_neg]
  rw [cauchyHuaKernel_reproducing hm hρ hf hf0 hz, h, Complex.real_smul]
  have hA : 0 < (sphereMeasure m).real Set.univ := sphereMeasure_real_univ_pos hm0
  have hπ := Real.pi_pos
  push_cast
  field_simp

/-- **The reproducing formula as printed** in [BDSVA, §4, Step 4, p. 6]:
`(π A_{m−1})⁻¹ ∫₀^π ∫_{S^{m−1}} conj(K₊(z, e^{iθ}ω)) f(e^{iθ}ω) dσ(ω) dθ`, the inner product
`(K₊(z, ·), f)` of §3 with the complex conjugate on its first argument. -/
def printedReproducingIntegral (z : Fin m → ℂ) (f : (Fin m → ℂ) → ℂ) : ℂ :=
  ((Real.pi * (sphereMeasure m).real Set.univ : ℝ) : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..Real.pi, ∫ ω : unitSphere m,
      starRingEnd ℂ (cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m))) *
        f (lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))) ∂sphereMeasure m

/-- `∫₀^{2π} e^{ikθ} dθ = 0` for `k ≥ 1`. -/
theorem intervalIntegral_exp_nat_mul_I {k : ℕ} (hk : 0 < k) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * I * θ) = 0 := by
  have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') I_ne_zero
  rw [integral_exp_mul_complex hc]
  have h1 : Complex.exp ((k : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show (k : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [h1]
  simp

/-- **The θ-orthogonality behind the counterexample**: for the coordinate `f(w) = w₀`,
`∫₀^{2π} conj(K₊(z, e^{iθ}ω)) e^{iθ}ω₀ dθ = 0`: the integrand is `∑ₙ e^{i(n+1)θ} conj(Q_n) ω₀`. -/
theorem intervalIntegral_conj_cauchyHuaKernel_mul_coord (hm0 : 0 < m) {z : Fin m → ℂ}
    (hz : z ∈ lieBall m) (ω : unitSphere m) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      starRingEnd ℂ (cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m))) *
        lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ⟨0, hm0⟩ = 0 := by
  set c : ℂ := (((ω : EuclideanSpace ℝ (Fin m)) ⟨0, hm0⟩ : ℝ) : ℂ)
  have hc : ‖c‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le _ _).trans_eq (norm_coe_unitSphere ω)
  set B : ℕ → ℝ := fun n => (gegenbauerPolynomial ((m : ℝ) / 2) n).eval 1 * lieNorm z ^ n
  have hBs : Summable B := summable_cauchyHuaBound hz
  set Q : ℕ → ℂ := fun n => MvPolynomial.eval z (cauchyHuaPoly n (ω : EuclideanSpace ℝ (Fin m)))
  have hterm : ∀ (n : ℕ) (θ : ℝ),
      starRingEnd ℂ (Complex.exp (-((n : ℝ) * θ) * I) * Q n) *
        lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ⟨0, hm0⟩ =
      starRingEnd ℂ (Q n) * c * Complex.exp (((n + 1 : ℕ) : ℂ) * I * θ) := fun n θ => by
    rw [map_mul, ← Complex.exp_conj, lieSpherePoint_apply]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hexp : Complex.exp (-(((n : ℝ) : ℂ) * (θ : ℂ)) * -I) * Complex.exp ((θ : ℂ) * I) =
        Complex.exp (((n + 1 : ℕ) : ℂ) * I * θ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (starRingEnd ℂ (Q n) * c) * hexp
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := 0) (b := 2 * Real.pi)
    (F := fun (n : ℕ) θ => starRingEnd ℂ (Complex.exp (-((n : ℝ) * θ) * I) * Q n) *
      lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ⟨0, hm0⟩)
    (f := fun θ => starRingEnd ℂ (cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m))) *
      lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ⟨0, hm0⟩)
    (fun n _ => B n)
    (fun n => by
      simp_rw [hterm]
      exact (continuous_const.mul (by fun_prop)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun θ _ => by
      rw [hterm, norm_mul, norm_mul, Complex.norm_conj,
        show ((n + 1 : ℕ) : ℂ) * I * θ = ((((n + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans
        (norm_eval_cauchyHuaPoly_le hm0 n (norm_coe_unitSphere ω) z))
    (ae_of_all _ fun _ _ => hBs) intervalIntegrable_const
    (ae_of_all _ fun θ _ =>
      ((hasSum_cauchyHuaKernel hm0 hz θ (norm_coe_unitSphere ω)).mapL
        Complex.conjCLE.toContinuousLinearMap).mul_right _)
  have hzero : ∀ n : ℕ, ∫ θ in (0 : ℝ)..2 * Real.pi,
      starRingEnd ℂ (Complex.exp (-((n : ℝ) * θ) * I) * Q n) *
        lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ⟨0, hm0⟩ = 0 := fun n => by
    simp_rw [hterm]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_nat_mul_I (Nat.succ_pos n),
      mul_zero]
  simp_rw [hzero] at h
  exact h.unique hasSum_zero

/-- The swap of a bounded continuous double integral over `[a, b] × S^{m−1}`. -/
theorem intervalIntegral_integral_swap {G : ℝ → unitSphere m → ℂ}
    (hG : Continuous (Function.uncurry G)) {C : ℝ} (hC : ∀ θ ω, ‖G θ ω‖ ≤ C) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ θ in a..b, ∫ ω, G θ ω ∂sphereMeasure m = ∫ ω, (∫ θ in a..b, G θ ω) ∂sphereMeasure m := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact integral_integral_swap (Integrable.of_bound hG.aestronglyMeasurable C
    (ae_of_all _ fun q => hC q.1 q.2))

/-- **The printed reproducing formula vanishes on the coordinate `w₀`** [BDSVA, §4, Step 4,
p. 6]: for every `z` in the Lie ball, `(π A)⁻¹ ∫₀^π ∫_S conj(K₊(z, e^{iθ}ω)) e^{iθ}ω₀ = 0`.
The integrand is a function of `e^{iθ}ω`, so the half range gives half the full range
(`intervalIntegral_two_pi_eq_two_mul`), and over the full range every term
`e^{i(n+1)θ} conj(Q_n(z, ω)) ω₀` integrates to `0`. -/
theorem printedReproducingIntegral_coord (hm0 : 0 < m) {z : Fin m → ℂ} (hz : z ∈ lieBall m) :
    printedReproducingIntegral z (fun w => w ⟨0, hm0⟩) = 0 := by
  have hcont : Continuous fun q : ℝ × unitSphere m =>
      starRingEnd ℂ (cauchyHuaKernel z q.1 (q.2 : EuclideanSpace ℝ (Fin m))) *
        lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)) ⟨0, hm0⟩ :=
    (Complex.continuous_conj.comp (continuous_cauchyHuaKernel hm0 hz)).mul
      ((continuous_apply _).comp (continuous_lieSpherePoint.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
  have h2 := intervalIntegral_two_pi_eq_two_mul (m := m)
    (G := fun θ (ω : unitSphere m) =>
      starRingEnd ℂ (cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m))) *
        lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ⟨0, hm0⟩) hcont fun θ ω => by
      simp only [coe_sphereAntipode, cauchyHuaKernel_add_pi_neg, lieSpherePoint_add_pi_neg]
  have hfull : ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ω : unitSphere m,
      starRingEnd ℂ (cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m))) *
        lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ⟨0, hm0⟩ ∂sphereMeasure m = 0 := by
    rw [intervalIntegral_integral_swap (G := fun θ (ω : unitSphere m) =>
      starRingEnd ℂ (cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m))) *
        lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ⟨0, hm0⟩) hcont (C := cauchyHuaBound z)
      (fun θ ω => ?_) (by positivity)]
    · simp_rw [intervalIntegral_conj_cauchyHuaKernel_mul_coord hm0 hz]
      exact integral_zero _ _
    · rw [norm_mul, Complex.norm_conj, lieSpherePoint_apply, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        ((PiLp.norm_apply_le _ _).trans_eq (norm_coe_unitSphere ω))).trans
        (norm_cauchyHuaKernel_le hm0 hz θ (norm_coe_unitSphere ω))
  rw [hfull] at h2
  have h3 : ∫ θ in (0 : ℝ)..Real.pi, ∫ ω : unitSphere m,
      starRingEnd ℂ (cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m))) *
        lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ⟨0, hm0⟩ ∂sphereMeasure m = 0 := by
    have := h2.symm
    rwa [smul_eq_zero, or_iff_right (two_ne_zero)] at this
  rw [printedReproducingIntegral, h3, mul_zero]

/-- **The reproducing formula as printed in [BDSVA, §4, Step 4, p. 6] is false**, `m ≥ 1`: at
`z = e₀/2` in the Lie ball, the entire function `f(w) = w₀` has `f(z) = 1/2`, while the printed
right-hand side, with `conj(K₊)`, is `0` (`printedReproducingIntegral_coord`).  The correct
formula has `K₊` without conjugation (`cauchyHuaKernel_reproducing_half`). -/
theorem not_printed_reproducing_formula (hm0 : 0 < m) :
    ∃ z ∈ lieBall m, (fun w : Fin m → ℂ => w ⟨0, hm0⟩) z ≠
      printedReproducingIntegral z (fun w => w ⟨0, hm0⟩) := by
  set e := EuclideanSpace.single (⟨0, hm0⟩ : Fin m) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨((1 / 2 : ℝ) : ℂ) • euclideanRealPoint e, ?_, ?_⟩
  · rw [mem_lieBall, lieNorm_smul, lieNorm_euclideanRealPoint, he, Complex.norm_real]
    norm_num
  · rw [printedReproducingIntegral_coord hm0 (by
      rw [mem_lieBall, lieNorm_smul, lieNorm_euclideanRealPoint, he, Complex.norm_real]
      norm_num)]
    simp [e]

/-! ### Boundary values in `L²` of the Lie sphere -/

/-- The measure `dθ dσ(ω)` on `(0, 2π] × S^{m−1}`, the parameters of the Lie sphere
`(θ, ω) ↦ e^{iθ}ω` (the paper's inner product is `(2π A_{m−1})⁻¹` times its integral). -/
def lieSphereMeasure (m : ℕ) : Measure (ℝ × unitSphere m) :=
  (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod (sphereMeasure m)

instance : IsFiniteMeasure (lieSphereMeasure m) := by
  unfold lieSphereMeasure; infer_instance

/-- A continuous function `f` on `{L < ρ}`, `ρ > 1`, read on the Lie sphere through `(θ, ω)`, is
continuous and bounded. -/
theorem exists_bound_continuous_comp_lieSpherePoint {f : (Fin m → ℂ) → ℂ} {V : Set (Fin m → ℂ)}
    (hV : lieSphere m ⊆ V) (hf : ContinuousOn f V) :
    Continuous (fun q : ℝ × unitSphere m => f (lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m))))
      ∧ ∃ M, ∀ q : ℝ × unitSphere m,
        ‖f (lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)))‖ ≤ M := by
  have hmem : ∀ q : ℝ × unitSphere m,
      lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)) ∈ lieSphere m := fun q =>
    lieSpherePoint_mem_lieSphere q.1 (norm_coe_unitSphere q.2)
  refine ⟨hf.comp_continuous (continuous_lieSpherePoint.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) fun q => hV (hmem q),
    ?_⟩
  obtain ⟨M, hM⟩ := isCompact_lieSphere.exists_bound_of_continuousOn (hf.mono hV)
  exact ⟨M, fun q => hM _ (hmem q)⟩

/-- **The reproducing property as an integral over `dθ dσ`**: the form of
`cauchyHuaKernel_reproducing` over the product measure `lieSphereMeasure m`. -/
theorem cauchyHuaKernel_reproducing_prod (hm : 2 ≤ m) {f : (Fin m → ℂ) → ℂ} {ρ : ℝ}
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f {z | lieNorm z < ρ}) (hf0 : AnalyticAt ℂ f 0)
    {z : Fin m → ℂ} (hz : z ∈ lieBall m) :
    f z = ((2 * Real.pi * (sphereMeasure m).real Set.univ : ℝ) : ℂ)⁻¹ *
      ∫ q, cauchyHuaKernel z q.1 (q.2 : EuclideanSpace ℝ (Fin m)) *
        f (lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m))) ∂lieSphereMeasure m := by
  have hm0 : 0 < m := by omega
  obtain ⟨hfc, M, hM⟩ := exists_bound_continuous_comp_lieSpherePoint (f := f)
    (fun w hw => by
      simp only [mem_ofPred_eq]; rw [lieNorm_eq_one_of_mem_lieSphere hw]; exact hρ)
    hf.continuousOn
  have hint : Integrable (fun q : ℝ × unitSphere m =>
      cauchyHuaKernel z q.1 (q.2 : EuclideanSpace ℝ (Fin m)) *
        f (lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)))) (lieSphereMeasure m) :=
    Integrable.of_bound ((continuous_cauchyHuaKernel hm0 hz).mul hfc).aestronglyMeasurable
      (cauchyHuaBound z * M) (ae_of_all _ fun q => by
        rw [norm_mul]
        exact mul_le_mul (norm_cauchyHuaKernel_le hm0 hz q.1 (norm_coe_unitSphere q.2)) (hM q)
          (norm_nonneg _)
          ((norm_nonneg _).trans (norm_cauchyHuaKernel_le hm0 hz q.1 (norm_coe_unitSphere q.2))))
  rw [lieSphereMeasure, integral_prod _ hint, ← intervalIntegral.integral_of_le (by positivity)]
  exact cauchyHuaKernel_reproducing hm hρ hf hf0 hz

/-- **The reproducing property on `L²₊(LS^{m−1})`** [BDSVA, §3, p. 3], `m ≥ 2`: let `f` be
holomorphic in the Lie ball (and analytic at `0`) with radial boundary values `F` in `L²` of the
Lie sphere, `f(r e^{iθ}ω) → F(θ, ω)` in `L²(dθ dσ)` as `r → 1⁻`.  Then for `z` in the Lie ball
`f(z) = (2π σ(S^{m−1}))⁻¹ ∫∫ K₊(z, e^{iθ}ω) F(θ, ω) dθ dσ(ω)`.  Apply
`cauchyHuaKernel_reproducing_prod` to `f(r ·)`, holomorphic on `{L < 1/r}`, and let `r → 1⁻`:
`K₊(z, ·)` is bounded, and `L²` convergence on a finite measure implies `L¹` convergence. -/
theorem cauchyHuaKernel_reproducing_of_tendsto (hm : 2 ≤ m) {f : (Fin m → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (lieBall m)) (hf0 : AnalyticAt ℂ f 0)
    {F : ℝ × unitSphere m → ℂ} (hF : MemLp F 2 (lieSphereMeasure m))
    (hlim : Tendsto (fun r : ℝ => eLpNorm (fun q : ℝ × unitSphere m =>
        f ((r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m))) - F q) 2
        (lieSphereMeasure m)) (𝓝[<] 1) (𝓝 0))
    {z : Fin m → ℂ} (hz : z ∈ lieBall m) :
    f z = ((2 * Real.pi * (sphereMeasure m).real Set.univ : ℝ) : ℂ)⁻¹ *
      ∫ q, cauchyHuaKernel z q.1 (q.2 : EuclideanSpace ℝ (Fin m)) * F q ∂lieSphereMeasure m := by
  have hm0 : 0 < m := by omega
  set μ := lieSphereMeasure m
  set K : ℝ × unitSphere m → ℂ := fun q => cauchyHuaKernel z q.1 (q.2 : EuclideanSpace ℝ (Fin m))
  have hKc : Continuous K := continuous_cauchyHuaKernel hm0 hz
  have hKb : ∀ q, ‖K q‖ ≤ cauchyHuaBound z := fun q =>
    norm_cauchyHuaKernel_le hm0 hz q.1 (norm_coe_unitSphere q.2)
  set g : ℝ → ℝ × unitSphere m → ℂ := fun r q =>
    f ((r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)))
  have hevent : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
  -- the scaled functions `f(r ·)`
  have hball : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ y : Fin m → ℂ, lieNorm y < r⁻¹ →
      (r : ℂ) • y ∈ lieBall m := fun r hr y hy => by
    rw [mem_lieBall, lieNorm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    calc r * lieNorm y < r * r⁻¹ := mul_lt_mul_of_pos_left hy hr.1
      _ = 1 := mul_inv_cancel₀ hr.1.ne'
  have hscaled : ∀ r ∈ Set.Ioo (0 : ℝ) 1, f ((r : ℂ) • z) =
      ((2 * Real.pi * (sphereMeasure m).real Set.univ : ℝ) : ℂ)⁻¹ * ∫ q, K q * g r q ∂μ := by
    intro r hr
    have hρ : 1 < r⁻¹ := by rw [lt_inv_comm₀ one_pos hr.1, inv_one]; exact hr.2
    have hd : DifferentiableOn ℂ (fun y => f ((r : ℂ) • y)) {y | lieNorm y < r⁻¹} :=
      hf.comp (by fun_prop : Differentiable ℂ fun y : Fin m → ℂ => (r : ℂ) • y).differentiableOn
        fun y hy => hball r hr y hy
    have ha : AnalyticAt ℂ (fun y : Fin m → ℂ => f ((r : ℂ) • y)) 0 := by
      have h0 : AnalyticAt ℂ f ((r : ℂ) • (0 : Fin m → ℂ)) := by rwa [smul_zero]
      exact h0.comp (analyticAt_id.const_smul (c := (r : ℂ)))
    exact cauchyHuaKernel_reproducing_prod hm hρ hd ha hz
  -- the left-hand side
  have hleft : Tendsto (fun r : ℝ => f ((r : ℂ) • z)) (𝓝[<] 1) (𝓝 (f z)) := by
    have hcz : ContinuousAt f z :=
      (hf.differentiableAt (isOpen_lieBall.mem_nhds hz)).continuousAt
    have hrz : Tendsto (fun r : ℝ => (r : ℂ) • z) (𝓝 1) (𝓝 z) := by
      have h : Continuous fun r : ℝ => (r : ℂ) • z := by fun_prop
      convert h.tendsto 1 using 2
      simp
    exact hcz.tendsto.comp (hrz.mono_left nhdsWithin_le_nhds)
  -- the right-hand side: `L²` convergence gives convergence of the integrals
  have hgc : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Continuous (g r) ∧ ∃ M, ∀ q, ‖g r q‖ ≤ M := by
    intro r hr
    refine exists_bound_continuous_comp_lieSpherePoint (f := fun y => f ((r : ℂ) • y))
      (V := {y | lieNorm y < r⁻¹}) (fun w hw => ?_)
      (hf.continuousOn.comp (by fun_prop : Continuous fun y : Fin m → ℂ => (r : ℂ) • y).continuousOn
        fun y hy => hball r hr y hy)
    simp only [mem_ofPred_eq]
    rw [lieNorm_eq_one_of_mem_lieSphere hw]
    exact (one_lt_inv₀ hr.1).2 hr.2
  have hint : ∀ᶠ r in 𝓝[<] (1 : ℝ), Integrable (fun q => K q * g r q) μ := by
    filter_upwards [hevent] with r hr
    obtain ⟨hc, M, hM⟩ := hgc r hr
    exact Integrable.of_bound (hKc.mul hc).aestronglyMeasurable (cauchyHuaBound z * M)
      (ae_of_all _ fun q => by
        rw [norm_mul]
        exact mul_le_mul (hKb q) (hM q) (norm_nonneg _) ((norm_nonneg _).trans (hKb q)))
  set C : ENNReal := μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  have hle : ∀ᶠ r in 𝓝[<] (1 : ℝ), eLpNorm ((fun q => K q * g r q) - fun q => K q * F q) 1 μ ≤
      ENNReal.ofReal (cauchyHuaBound z) *
        (eLpNorm (fun q => g r q - F q) 2 μ * C) := by
    filter_upwards [hevent] with r hr
    have h1 : eLpNorm ((fun q => K q * g r q) - fun q => K q * F q) 1 μ ≤
        ENNReal.ofReal (cauchyHuaBound z) * eLpNorm (fun q => g r q - F q) 1 μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hKc.mul (hgc r hr).1).aestronglyMeasurable.sub
          (hKc.aestronglyMeasurable.mul hF.aestronglyMeasurable)) (ae_of_all _ fun q => by
        simp only [Pi.sub_apply, Pi.mul_apply]
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right (hKb q) (norm_nonneg _)) 1
    refine h1.trans (mul_le_mul_right ?_ _)
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
      (((hgc r hr).1.aestronglyMeasurable).sub hF.aestronglyMeasurable)
  have hright : Tendsto (fun r => ∫ q, K q * g r q ∂μ) (𝓝[<] 1) (𝓝 (∫ q, K q * F q ∂μ)) := by
    refine tendsto_integral_of_L1' _ hint ?_
    have hup : Tendsto (fun r : ℝ => ENNReal.ofReal (cauchyHuaBound z) *
        (eLpNorm (fun q => g r q - F q) 2 μ * C)) (𝓝[<] 1) (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hlim (Or.inr hC))
        (a := ENNReal.ofReal (cauchyHuaBound z)) (Or.inr ENNReal.ofReal_ne_top)
      rw [zero_mul, mul_zero] at h
      exact h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ => bot_le) hle
  have hboth : Tendsto (fun r : ℝ => f ((r : ℂ) • z)) (𝓝[<] 1)
      (𝓝 (((2 * Real.pi * (sphereMeasure m).real Set.univ : ℝ) : ℂ)⁻¹ *
        ∫ q, K q * F q ∂μ)) :=
    (hright.const_mul _).congr' (by
      filter_upwards [hevent] with r hr
      exact (hscaled r hr).symm)
  exact tendsto_nhds_unique hleft hboth

end CliffordAnalysis
