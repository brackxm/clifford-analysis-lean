/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordFourierTransform
public import ClassicalAnalysis.Gaussian.ComplexMehlerTransform
public import CliffordAnalysis.Polynomial.CliffordHermitePositionDirac

/-!
# The fractional Fourier transform in Clifford analysis

[BDeKS07]. Mehler's integral operator `S_w f(y) = ∫ K_w(y, x) f(x) dx` of
`ClassicalAnalysis/Gaussian/ComplexMehlerTransform.lean`, `|w| ≤ 1`, `w² ≠ 1`, on the generalized
Clifford–Hermite functions `φ_{s,P}(x) = e^{−|x|²/2} H_{s,m,k}(√2 x) P(√2 x)`, `P ∈ M_k`, of
`Spherical/CliffordHermiteFunctions.lean`:

* `complexMehlerTransform_derivOp`, `complexMehlerTransform_dirac` — integration by parts against
  `K_w`: `S_w ∂ⱼ = 2A S_w xⱼ − B yⱼ S_w`, hence `S_w ∂ = 2A S_w x − B y S_w`;
* `complexMehlerTransform_polyOp_gaussianC` — **the Hecke–Mehler identity**
  `S_w[q(√2 x) e^{−|x|²/2}] = wᵖ q(√2 y) e^{−|y|²/2}` for `q` harmonic and homogeneous of degree `p`,
  by induction on `p` (Euler's identity, `Δq = 0`);
* `complexMehlerTransform_step`, `complexMehlerTransform_cliffordHermiteFunction` — **the
  generalized Clifford–Hermite functions are eigenfunctions of `S_w`**, `S_w φ_{s,P} = w^{s+k} φ_{s,P}`,
  by the creation and annihilation formulas `(∂ ∓ x)φ_s` and the identities
  `1 − 2A = −w²(1 + 2A)`, `B = w(1 + 2A)`;
* `cliffordMehlerOp`, `cliffordFractionalFourier` — `w^𝓗` and **the fractional Fourier transform**
  `𝓕^a_C = exp(−iα𝓗_C)`, `α = aπ/2`, on `L²(ℝᵐ; ℂ_m) = ⨁̂ 𝒱_{s,k}`, the multipliers `w^{s+k}`,
  `e^{−i(s+k)α}`; `cliffordFractionalFourier_eq_cliffordMehlerOp`;
* `cliffordFractionalFourier_ae_eq` — **the integral representation**
  `𝓕^a_C f(y) = ∫ K_{e^{−iα}}(y, x) f(x) dx` a.e. for `f ∈ L¹ ∩ L²`, `e^{−2iα} ≠ 1`: the kernel is
  the tensor product of the one-dimensional fractional Fourier kernels, so `𝓕^a_C` is the tensorial
  fractional Fourier transform `𝓕^{a,…,a}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Filter Topology SchwartzMap LineDeriv
open scoped RealInnerProductSpace ComplexConjugate

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-- `S_w(∂ⱼ f) = 2A S_w(xⱼ f) − B yⱼ S_w f` on `𝓢(ℝᵐ; ℂ_m)`. -/
theorem complexMehlerTransform_derivOp {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) (j : Fin m)
    (f : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w ((schwartzDiracWeyl m).D j f) y =
      (2 * mehlerA w) • complexMehlerTransform _ w ((schwartzDiracWeyl m).X j f) y -
        (mehlerB w * (y j : ℂ)) • complexMehlerTransform _ w f y := by
  have h := integral_complexMehlerKernel_smul_lineDeriv hw hw2
    (f := fun x => f x) (f' := fun x => (∂_{unitVec j} f) x) (v := unitVec j)
    (fun x => by
      have := (f.differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt (unitVec j)
      rwa [← SchwartzMap.lineDerivOp_apply_eq_fderiv] at this)
    (f.integrable (μ := volume)) ((∂_{unitVec j} f).integrable (μ := volume))
    (by
      have := ((schwartzDiracWeyl m).X j f).integrable (μ := volume)
      refine this.congr (Eventually.of_forall fun x => ?_)
      change schwartzCoordOp j f x = _
      rw [schwartzCoordOp_apply]; simp only [inner_unitVec]) y
  simp only [inner_unitVec] at h
  unfold complexMehlerTransform
  have hX : ∀ x, ((schwartzDiracWeyl m).X j f) x = ((x j : ℝ) : ℂ) • f x := fun x =>
    schwartzCoordOp_apply j f x
  simp only [hX]
  exact h


section Linear

variable {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1)
include hw hw2

theorem complexMehlerTransform_schwartz_add (f g : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w ⇑(f + g) y =
      complexMehlerTransform _ w f y + complexMehlerTransform _ w g y := by
  simp only [complexMehlerTransform, add_apply, smul_add]
  exact integral_add (integrable_complexMehlerKernel_smul hw hw2 y (f.integrable (μ := volume)))
    (integrable_complexMehlerKernel_smul hw hw2 y (g.integrable (μ := volume)))

omit hw hw2 in
theorem complexMehlerTransform_schwartz_smul (c : ℂ) (f : CliffordSchwartz m)
    (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w ⇑(c • f) y = c • complexMehlerTransform _ w f y := by
  simp only [complexMehlerTransform, smul_apply, smul_comm _ c]
  exact integral_smul c _

omit hw hw2 in
theorem complexMehlerTransform_schwartz_neg (f : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w ⇑(-f) y = -complexMehlerTransform _ w f y := by
  rw [show -f = (-1 : ℂ) • f by simp, complexMehlerTransform_schwartz_smul, neg_one_smul]

theorem complexMehlerTransform_schwartz_sub (f g : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w ⇑(f - g) y =
      complexMehlerTransform _ w f y - complexMehlerTransform _ w g y := by
  rw [sub_eq_add_neg, complexMehlerTransform_schwartz_add hw hw2,
    complexMehlerTransform_schwartz_neg, ← sub_eq_add_neg]

theorem complexMehlerTransform_schwartz_sum {ι : Type*} (s : Finset ι) (f : ι → CliffordSchwartz m)
    (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w ⇑(∑ i ∈ s, f i) y = ∑ i ∈ s, complexMehlerTransform _ w (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [complexMehlerTransform]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, complexMehlerTransform_schwartz_add hw hw2, ih, Finset.sum_insert ha]

/-- `S_w` commutes with the left Clifford multiplications. -/
theorem complexMehlerTransform_cliffordOp (a : EuclideanCliffordAlgebra m) (f : CliffordSchwartz m)
    (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w (schwartzCliffordOp a f) y = cliffordMulC a (complexMehlerTransform _ w f y) := by
  simp only [complexMehlerTransform, schwartzCliffordOp_apply, ← (cliffordMulC a).map_smul]
  exact (cliffordMulC a).integral_comp_comm
    (integrable_complexMehlerKernel_smul hw hw2 y (f.integrable (μ := volume)))

end Linear

theorem schwartz_sum_apply {ι : Type*} (s : Finset ι) (f : ι → CliffordSchwartz m)
    (y : EuclideanSpace ℝ (Fin m)) : (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Left multiplication by the vector `y = ∑ yⱼ eⱼ` on `ℂ_m`. -/
noncomputable def cliffordVecMul (y : EuclideanSpace ℝ (Fin m)) (v : CliffordCoordVec m) : CliffordCoordVec m :=
  ∑ j, ((y j : ℝ) : ℂ) • cliffordMulC (euclideanCliffordGenerator j) v

theorem cliffordVecMul_smul (y : EuclideanSpace ℝ (Fin m)) (c : ℂ) (v : CliffordCoordVec m) :
    cliffordVecMul y (c • v) = c • cliffordVecMul y v := by
  simp only [cliffordVecMul, map_smul, Finset.smul_sum, smul_comm c]

theorem pos_apply_eq_cliffordVecMul (f : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    (schwartzDiracWeyl m).pos f y = cliffordVecMul y (f y) := by
  rw [DiracWeylSystem.pos, LinearMap.sum_apply, schwartz_sum_apply, cliffordVecMul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp]
  change schwartzCliffordOp _ (schwartzCoordOp j f) y = _
  rw [schwartzCliffordOp_apply, schwartzCoordOp_apply, map_smul]


section Ladder

variable {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1)
include hw hw2

/-- **`S_w ∂ = 2A S_w x − B y S_w`**: the Dirac operator against Mehler's kernel. -/
theorem complexMehlerTransform_dirac (f : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w ((schwartzDiracWeyl m).dirac f) y =
      (2 * mehlerA w) • complexMehlerTransform _ w ((schwartzDiracWeyl m).pos f) y -
        mehlerB w • cliffordVecMul y (complexMehlerTransform _ w f y) := by
  rw [DiracWeylSystem.dirac, DiracWeylSystem.pos, LinearMap.sum_apply, LinearMap.sum_apply,
    complexMehlerTransform_schwartz_sum hw hw2, complexMehlerTransform_schwartz_sum hw hw2,
    cliffordVecMul, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  change complexMehlerTransform _ w (schwartzCliffordOp _ _) y =
    _ • complexMehlerTransform _ w (schwartzCliffordOp _ _) y - _
  rw [complexMehlerTransform_cliffordOp hw hw2, complexMehlerTransform_cliffordOp hw hw2,
    complexMehlerTransform_derivOp hw hw2, map_sub, map_smul, map_smul, smul_smul, mul_comm (mehlerB w)]

theorem integral_complexMehlerKernel_gaussianC (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w (gaussianC m) y = gaussianC m y := by
  simp only [complexMehlerTransform, gaussianC_apply, ← Complex.coe_smul, smul_smul]
  rw [integral_smul_const]
  congr 1
  have := integral_complexMehlerKernel_mul_gaussian (V := EuclideanSpace ℝ (Fin m)) hw hw2 y
  rw [← this]

omit hw hw2 in
theorem polyOp_sum {ι : Type*} (s : Finset ι) (r : ι → MvPolynomial (Fin m) ℝ) :
    polyOp (∑ i ∈ s, r i) = ∑ i ∈ s, polyOp (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyOp_add, ih]

/-- **The Hecke–Mehler identity**: for `q` harmonic and homogeneous of degree `p`,
`S_w[q(√2 x) e^{−|x|²/2}] = wᵖ q(√2 y) e^{−|y|²/2}`, by induction on `p` through the integration by
parts of `complexMehlerTransform_derivOp`, Euler's identity and `Δq = 0`. -/
theorem complexMehlerTransform_polyOp_gaussianC (p : ℕ) :
    ∀ q : MvPolynomial (Fin m) ℝ, q.IsHomogeneous p → ScalarHarmonic q →
      ∀ y, complexMehlerTransform _ w (polyOp q (gaussianC m)) y = w ^ p • polyOp q (gaussianC m) y := by
  have hne := one_sub_sq_ne_zero hw hw2
  have hβ := one_add_two_mul_mehlerA_ne_zero hne
  have hB := mehlerB_eq hne
  induction p with
  | zero =>
    intro q hq _ y
    rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous, MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hq
    rw [hq, polyOp_C, LinearMap.smul_apply, one_apply_eq_self,
      complexMehlerTransform_schwartz_smul, integral_complexMehlerKernel_gaussianC hw hw2, pow_zero,
      one_smul, smul_apply]
  | succ p ih =>
    intro q hq hqh y
    set G := gaussianC m
    set g : Fin m → CliffordSchwartz m := fun j => polyOp (MvPolynomial.pderiv j q) G with hgdef
    have hg : ∀ j y, complexMehlerTransform _ w (g j) y = w ^ p • g j y := fun j =>
      ih _ (by simpa using hq.pderiv (i := j)) (scalarHarmonic_pderiv hqh j)
    have h2 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    have hD : ∀ j, (schwartzDiracWeyl m).D j (g j) = -(schwartzDiracWeyl m).X j (g j) +
        (√2 : ℂ) • polyOp (MvPolynomial.pderiv j (MvPolynomial.pderiv j q)) G := by
      intro j
      have h := congrArg (fun T : Module.End ℂ (CliffordSchwartz m) => T G)
        (derivOp_polyOp j (MvPolynomial.pderiv j q))
      simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply] at h
      rw [hgdef, h, derivOp_gaussianC, map_neg]
      have hc := congrArg (fun T : Module.End ℂ (CliffordSchwartz m) => T G)
        (coordOp_polyOp j (MvPolynomial.pderiv j q))
      simp only [mul_apply_eq_comp] at hc
      rw [hc]
    have hX : ∀ j, (schwartzDiracWeyl m).X j (g j) =
        (√2 : ℂ)⁻¹ • polyOp (MvPolynomial.X j * MvPolynomial.pderiv j q) G := by
      intro j
      rw [polyOp_mul, mul_apply_eq_comp, polyOp_X, LinearMap.smul_apply, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    set c : ℂ := ((p + 1 : ℕ) : ℂ) / (√2 : ℂ) with hcdef
    have hc0 : c ≠ 0 := div_ne_zero (by exact_mod_cast (Nat.succ_ne_zero p)) h2
    have hsumX : ∑ j, (schwartzDiracWeyl m).X j (g j) = c • polyOp q G := by
      simp only [hX, ← Finset.smul_sum]
      rw [← LinearMap.sum_apply, ← polyOp_sum, hq.sum_X_mul_pderiv, nsmul_eq_mul,
        show ((p + 1 : ℕ) : MvPolynomial (Fin m) ℝ) * q = ((p + 1 : ℕ) : ℝ) • q by
          rw [MvPolynomial.smul_eq_C_mul]; simp, polyOp_smul, LinearMap.smul_apply, smul_smul, hcdef]
      congr 1; push_cast; ring
    have hsumD : ∑ j, (schwartzDiracWeyl m).D j (g j) = -(c • polyOp q G) := by
      simp only [hD, Finset.sum_add_distrib, Finset.sum_neg_distrib, hsumX, ← Finset.smul_sum]
      rw [← LinearMap.sum_apply, ← polyOp_sum, ← scalarLaplacian_apply, hqh, polyOp_zero,
        LinearMap.zero_apply, smul_zero, add_zero]
    have hy : ∑ j, ((y j : ℝ) : ℂ) • g j y = c • polyOp q G y := by
      rw [← smul_apply, ← hsumX, schwartz_sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (schwartzCoordOp_apply j (g j) y).symm
    -- integrate by parts in each coordinate and sum
    have hibp := fun j => complexMehlerTransform_derivOp hw hw2 j (g j) y
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun j (_ : j ∈ Finset.univ) => hibp j
    rw [← complexMehlerTransform_schwartz_sum hw hw2, hsumD, complexMehlerTransform_schwartz_neg,
      complexMehlerTransform_schwartz_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      ← complexMehlerTransform_schwartz_sum hw hw2, hsumX, complexMehlerTransform_schwartz_smul] at hsum
    simp only [hg, smul_smul] at hsum
    have hsum2 : ∑ j, (mehlerB w * ((y j : ℝ) : ℂ) * w ^ p) • g j y = (mehlerB w * w ^ p) • (c • polyOp q G y) := by
      rw [← hy, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]; congr 1; ring
    rw [hsum2] at hsum
    apply smul_right_injective _ (mul_ne_zero hc0 hβ)
    simp only
    rw [hB] at hsum
    linear_combination (norm := module) (-1 : ℂ) • hsum

/-- **`S_w φ₀ = wᵏ φ₀`**: the Hecke–Mehler identity in each coordinate of `P ∈ M_k`. -/
theorem complexMehlerTransform_cliffordHermiteFunction_zero {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w (cliffordHermiteFunction m 0 P) y = w ^ k • cliffordHermiteFunction m 0 P y := by
  have hsum : cliffordHermiteFunction m 0 P = ∑ A : Finset (Fin m),
      schwartzCliffordOp (euclideanCliffordBasis m A) (polyOp (cliffordPolynomialCoordinate m P A) (gaussianC m)) := by
    rw [cliffordHermiteFunction, cliffordHermite_zero]
    conv_lhs => rw [← sum_tmul_cliffordPolynomialCoordinate P]
    rw [map_sum]
    rfl
  rw [hsum, complexMehlerTransform_schwartz_sum hw hw2, schwartz_sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [complexMehlerTransform_cliffordOp hw hw2, schwartzCliffordOp_apply,
    complexMehlerTransform_polyOp_gaussianC hw hw2 k _ (isHomogeneous_cliffordPolynomialCoordinate hP A)
      ((PolynomialMonogenic.polynomialHarmonic P hPm).scalarHarmonic_cliffordPolynomialCoordinate A),
    map_smul]

/-- **The ladder step**: if `∂c = −(√2/2)(a + Cb)`, `xc = (√2/2)(a − Cb)`, `S_w c = w^N c` and
`C S_w b = C w^{N−1} b`, then `S_w a = w^{N+1} a`. -/
theorem complexMehlerTransform_step {a b c : CliffordSchwartz m} {C : ℂ} {N : ℕ}
    (hd : (schwartzDiracWeyl m).dirac c = -(((√2 : ℂ) / 2) • (a + C • b)))
    (hp : (schwartzDiracWeyl m).pos c = ((√2 : ℂ) / 2) • (a - C • b))
    (hc : ∀ y, complexMehlerTransform _ w c y = w ^ N • c y)
    (hb : ∀ y, C • (w ^ 2 • complexMehlerTransform _ w b y) = C • (w ^ (N + 1) • b y))
    (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w a y = w ^ (N + 1) • a y := by
  have hne := one_sub_sq_ne_zero hw hw2
  have hβ := one_add_two_mul_mehlerA_ne_zero hne
  have h1A := one_sub_two_mul_mehlerA hne
  have hB := mehlerB_eq hne
  have h2 : (√2 : ℂ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne') two_ne_zero
  have rel := complexMehlerTransform_dirac hw hw2 c y
  rw [hd, hp, hc, cliffordVecMul_smul, ← pos_apply_eq_cliffordVecMul, hp] at rel
  simp only [complexMehlerTransform_schwartz_neg, complexMehlerTransform_schwartz_smul,
    complexMehlerTransform_schwartz_add hw hw2, complexMehlerTransform_schwartz_sub hw hw2,
    smul_apply, sub_apply] at rel
  have hb' := hb y
  apply smul_right_injective _ (mul_ne_zero h2 hβ)
  simp only
  rw [hB] at rel
  linear_combination (norm := module) (-1 : ℂ) • rel + (-((√2 : ℂ) / 2 * C)) • (h1A • complexMehlerTransform _ w b y) + ((√2 : ℂ) / 2 * (1 + 2 * mehlerA w)) • hb'

/-- **The generalized Clifford–Hermite functions are eigenfunctions of Mehler's operator**:
`S_w φ_{s,P} = w^{s+k} φ_{s,P}` for `P ∈ M_k`, `|w| ≤ 1`, `w² ≠ 1`. -/
theorem complexMehlerTransform_cliffordHermiteFunction {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w (cliffordHermiteFunction m s P) y =
      w ^ (s + k) • cliffordHermiteFunction m s P y := by
  have h2 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  -- `∂φ_s` and `xφ_s` through the creation and annihilation formulas
  have hdp : ∀ s, (schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) =
        -(((√2 : ℂ) / 2) • (cliffordHermiteFunction m (s + 1) P +
          ((positionPowerDiracConstant m k s : ℝ) : ℂ) • cliffordHermiteFunction m (s - 1) P)) ∧
      (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P) =
        ((√2 : ℂ) / 2) • (cliffordHermiteFunction m (s + 1) P -
          ((positionPowerDiracConstant m k s : ℝ) : ℂ) • cliffordHermiteFunction m (s - 1) P) := by
    intro s
    have hc := dirac_sub_pos_cliffordHermiteFunction s P
    have ha := dirac_add_pos_cliffordHermiteFunction hP hPm s
    simp only [LinearMap.sub_apply, LinearMap.add_apply] at hc ha
    push_cast at ha
    constructor
    · have : (schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) = (1 / 2 : ℂ) •
          (((schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) +
              (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P)) +
            ((schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) -
              (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P))) := by module
      rw [this, ha, hc]; module
    · have : (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P) = (1 / 2 : ℂ) •
          (((schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) +
              (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P)) -
            ((schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) -
              (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P))) := by module
      rw [this, ha, hc]; module
  have key : ∀ s, (∀ y, complexMehlerTransform _ w (cliffordHermiteFunction m s P) y =
        w ^ (s + k) • cliffordHermiteFunction m s P y) ∧
      (∀ y, complexMehlerTransform _ w (cliffordHermiteFunction m (s + 1) P) y =
        w ^ (s + 1 + k) • cliffordHermiteFunction m (s + 1) P y) := by
    intro s
    induction s with
    | zero =>
      have h0 : ∀ y, complexMehlerTransform _ w (cliffordHermiteFunction m 0 P) y =
          w ^ (0 + k) • cliffordHermiteFunction m 0 P y := fun y => by
        rw [zero_add]; exact complexMehlerTransform_cliffordHermiteFunction_zero hw hw2 hP hPm y
      refine ⟨h0, fun y => ?_⟩
      have := complexMehlerTransform_step hw hw2 (hdp 0).1 (hdp 0).2 h0
        (fun y => by simp [positionPowerDiracConstant]) y
      rwa [show 0 + k + 1 = 0 + 1 + k by ring] at this
    | succ s ih =>
      refine ⟨ih.2, fun y => ?_⟩
      have := complexMehlerTransform_step hw hw2 (hdp (s + 1)).1 (hdp (s + 1)).2 ih.2
        (fun y => by
          rw [Nat.add_sub_cancel, ih.1 y, smul_smul, smul_smul, smul_smul]
          congr 1; ring) y
      rwa [show s + 1 + k + 1 = s + 1 + 1 + k by ring] at this
  exact (key s).1 y

end Ladder


/-! ## `𝓗_C φ = (ℓ + k)φ` through `∂(x H_ℓ P)` and `∂² − x∂` -/

theorem dirac_gaussPoly_eq_sub (Q : CliffordPolynomial m) :
    (schwartzDiracWeyl m).dirac (gaussPoly m Q) =
      (√2 : ℂ) • gaussPoly m (polynomialDirac Q) - ((√2 : ℝ)⁻¹ : ℂ) • gaussPoly m (polynomialPosition Q) := by
  rw [← pos_gaussPoly, ← dirac_add_pos_gaussPoly, LinearMap.add_apply]
  abel

/-- **[BDeKS07, proof of Proposition 4], first display**: `(∂² − x² − m)(e^{−|x|²/2} Q(√2 x)) =
e^{−|x|²/2}(−(∂(xQ))(√2 x) − (x∂Q)(√2 x) + 2(∂²Q)(√2 x) − m Q(√2 x))`, the paper's
`−e ∂(xg) − x e ∂g + e ∂²g − m e g` for `g(x) = Q(√2 x)`. -/
theorem dirac_sq_sub_pos_sq_gaussPoly (Q : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (gaussPoly m Q) =
      -gaussPoly m (polynomialDirac (polynomialPosition Q)) -
        gaussPoly m (polynomialPosition (polynomialDirac Q)) +
          (2 : ℂ) • gaussPoly m (polynomialDirac (polynomialDirac Q)) - (m : ℂ) • gaussPoly m Q := by
  have h2 : (√2 : ℂ) * (√2 : ℂ) = 2 := by
    have := Real.mul_self_sqrt (zero_le_two (α := ℝ)); exact_mod_cast this
  have h2' : ((√2 : ℝ)⁻¹ : ℂ) * ((√2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, show ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 by exact_mod_cast h2]; ring
  have h1 : (√2 : ℂ) * ((√2 : ℝ)⁻¹ : ℂ) = 1 := by
    exact mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne')
  have hm : ((m : Module.End ℂ (CliffordSchwartz m))) (gaussPoly m Q) = (m : ℂ) • gaussPoly m Q := by
    simp [Nat.cast_smul_eq_nsmul]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, dirac_gaussPoly_eq_sub, pos_gaussPoly, map_sub, map_smul,
    smul_sub, smul_smul, h2, h2', h1, hm]
  have h1' : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne')
  rw [h1']
  module

section HermiteOscillator

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)
include hP hPm

/-- **[BDeKS07, proof of Proposition 4], second display**, by Proposition 1 (i):
`(∂² − x² − m)φ_ℓ = e^{−|x|²/2}(2(∂²Q)(√2 x) − 2(x∂Q)(√2 x) − (a_ℓ + m) Q(√2 x))`, `Q = H_ℓ P`. -/
theorem dirac_sq_sub_pos_sq_cliffordHermiteFunction (ℓ : ℕ) :
    ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m ℓ P) =
      (2 : ℂ) • gaussPoly m (polynomialDirac (polynomialDirac (cliffordHermite ℓ P))) -
        (2 : ℂ) • gaussPoly m (polynomialPosition (polynomialDirac (cliffordHermite ℓ P))) -
          ((hermitePositionDiracConstant m k ℓ + m : ℝ) : ℂ) • cliffordHermiteFunction m ℓ P := by
  rw [cliffordHermiteFunction, dirac_sq_sub_pos_sq_gaussPoly,
    polynomialDirac_polynomialPosition_cliffordHermite hP hPm, map_add, map_smul]
  push_cast
  rw [← Complex.coe_smul]
  module

/-- **[BDeKS07, proof of Proposition 4], third display**, by Proposition 1 (iii):
`½(∂² − x² − m)φ_ℓ = ½(2C_ℓ − a_ℓ − m) φ_ℓ = (ℓ + k) φ_ℓ`. -/
theorem half_dirac_sq_sub_pos_sq_cliffordHermiteFunction (ℓ : ℕ) :
    (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m ℓ P) =
      (((1 / 2) * (2 * positionPowerDiracConstant m k ℓ - hermitePositionDiracConstant m k ℓ - m) : ℝ) : ℂ) •
        cliffordHermiteFunction m ℓ P ∧
    (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m ℓ P) = ((ℓ + k : ℕ) : ℂ) • cliffordHermiteFunction m ℓ P := by
  have h := dirac_sq_sub_pos_sq_cliffordHermiteFunction hP hPm ℓ
  have hiii := polynomialDirac_sub_polynomialPosition_cliffordHermite hP hPm ℓ
  have hg : gaussPoly m (polynomialDirac (polynomialDirac (cliffordHermite ℓ P))) -
      gaussPoly m (polynomialPosition (polynomialDirac (cliffordHermite ℓ P))) =
      (positionPowerDiracConstant m k ℓ : ℂ) • cliffordHermiteFunction m ℓ P := by
    rw [← map_sub, hiii, map_smul, cliffordHermiteFunction, Complex.coe_smul]
  have h1 : (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m ℓ P) =
      (((1 / 2) * (2 * positionPowerDiracConstant m k ℓ - hermitePositionDiracConstant m k ℓ - m) : ℝ) : ℂ) •
        cliffordHermiteFunction m ℓ P := by
    rw [h, show (2 : ℂ) • gaussPoly m (polynomialDirac (polynomialDirac (cliffordHermite ℓ P))) -
        (2 : ℂ) • gaussPoly m (polynomialPosition (polynomialDirac (cliffordHermite ℓ P))) =
        (2 : ℂ) • (gaussPoly m (polynomialDirac (polynomialDirac (cliffordHermite ℓ P))) -
          gaussPoly m (polynomialPosition (polynomialDirac (cliffordHermite ℓ P)))) by module, hg]
    push_cast
    module
  refine ⟨h1, ?_⟩
  rw [h1, two_mul_positionPowerDiracConstant_sub]
  push_cast
  congr 1
  ring

end HermiteOscillator

/-! ## The fractional Fourier transform on `L²(ℝᵐ; ℂ_m)` -/

/-- Every element of `𝒱_{s,k}` is an eigenfunction of every `S_w` with eigenvalue `w^{s+k}`. -/
theorem isComplexMehlerEigen_cliffordHermitePiece (i : ℕ × ℕ) :
    ∀ v ∈ cliffordHermitePiece m i, IsComplexMehlerEigen _ v (i.1 + i.2) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    have hP' := (mem_homogeneousMonogenicSubmodule _).mp hP
    refine ⟨cliffordHermiteFunction m i.1 P, (cliffordHermiteFunction m i.1 P).integrable,
      ?_, fun w hw hw2 y => complexMehlerTransform_cliffordHermiteFunction hw hw2 hP'.1 hP'.2 i.1 y⟩
    rw [cliffordHermiteFunctionL2_apply]
    exact (cliffordHermiteFunction m i.1 P).coeFn_toLp 2 volume
  | zero => exact isComplexMehlerEigen_zero _
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

variable (hm : 0 < m)

/-- **`w^𝓗`** on `L²(ℝᵐ; ℂ_m)`, `|w| ≤ 1`: the multiplier `w^{s+k}` on `𝒱_{s,k}`. -/
noncomputable def cliffordMehlerOp (w : ℂ) (hw : ‖w‖ ≤ 1) : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  complexMehlerMultiplier (cliffordHermitePiece_isHilbertSum hm) (fun i => i.1 + i.2) w hw

/-- **The fractional Fourier transform in Clifford analysis** `𝓕^a_C = exp(−iα𝓗_C)`,
`α = aπ/2`: the multiplier `e^{−i(s+k)α}` on `𝒱_{s,k}`. -/
noncomputable def cliffordFractionalFourier (α : ℝ) : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  cliffordSpectralExp hm oscillatorEigen α

theorem norm_cexp_neg_I_mul_le (α : ℝ) : ‖Complex.exp (-(Complex.I * α))‖ ≤ 1 :=
  (norm_cexp_neg_I_mul α).le

/-- `𝓕^a_C = w^𝓗` at `w = e^{−iα}`. -/
theorem cliffordFractionalFourier_eq_cliffordMehlerOp (α : ℝ) :
    cliffordFractionalFourier hm α =
      cliffordMehlerOp hm (Complex.exp (-(Complex.I * α))) (norm_cexp_neg_I_mul_le α) :=
  continuousLinearMap_ext_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm) fun i v hv => by
    rw [cliffordFractionalFourier, cliffordSpectralExp_of_mem hm _ _ hv, cliffordMehlerOp,
      complexMehlerMultiplier, hilbertSumMultiplier_of_mem _ _ hv, ← Complex.exp_nat_mul]
    congr 2
    simp only [oscillatorEigen]; push_cast; ring

/-- **The integral representation of `𝓕^a_C`**: for `f ∈ L¹ ∩ L²(ℝᵐ; ℂ_m)` and `e^{−2iα} ≠ 1`,
`𝓕^a_C f(y) = ∫ K_{e^{−iα}}(y, x) f(x) dx` for almost every `y`. -/
theorem cliffordFractionalFourier_ae_eq (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (cliffordFractionalFourier hm α (hf2.toLp f) : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      complexMehlerTransform _ (Complex.exp (-(Complex.I * α))) f := by
  rw [cliffordFractionalFourier_eq_cliffordMehlerOp]
  exact complexMehlerMultiplier_ae_eq _ _ (norm_cexp_neg_I_mul_le α) hα
    (fun i => isComplexMehlerEigen_cliffordHermitePiece i) hf1 hf2

end CliffordAnalysis
