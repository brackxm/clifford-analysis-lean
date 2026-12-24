/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterTransform
public import CliffordAnalysis.CK.Sommen
public import CliffordAnalysis.GeneralizedPower.AppellEstimate

/-!
# The Fueter transforms of `iz`, `1/z` and `zⁿ`

[PS09, Examples 1–3, pp. 7–8], for odd `m`, `Pₖ` homogeneous monogenic of degree `k`,
`K = k + (m − 1)/2`, off the axis `x ≠ 0`, `r = |x|`:

* Example 1: `Ft[iz, Pₖ] = (−1)ᴷ (2k + m − 1)!! (2k + m − 4)!!
  (1/r^{2k+m−2} + (2k + m − 2) x₀ x/r^{2k+m}) Pₖ` for `2k + m ≥ 3` (`fueterTransform_I_mul`);
* Example 2: `Ft[1/z, Pₖ] = (−1)ᴷ ((2k + m − 1)!!)² x̄/|x|^{2k+m+1} Pₖ` (`fueterTransform_inv`);
* Example 3: for `f = zⁿ`, `u + ωv = ∑_ν C(n, ν) x₀^{n−ν} xᵛ` (`radialAxialMul_pow_eq_sum`), and
  `Ft[zⁿ, Pₖ]` is the realization of the polynomial `Δᴷ[(x₀ + x)ⁿ Pₖ]`
  (`fueterTransform_pow_eq_ckRealize`), a homogeneous monogenic polynomial of degree
  `n − k − m + 1`, equal to `c CK[x^{n−(2k+m−1)} Pₖ]` (`exists_ckLaplacian_iterate_ckPosition_pow_eq`),
  with restriction `c x^{n−(2k+m−1)} Pₖ` to `x₀ = 0`; it vanishes for `n < 2k + m − 1`
  (`ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_zero`).
* p. 7: `Ft[iz, 1] ≠ 0 = Ft[z, 1]` for `m = 3`, so `Ft[if]` is not determined by `Ft[f]`
  (`fueterTransform_I_mul_ne_zero`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex Finset
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m k : ℕ} {P : CliffordPolynomial m}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- The upper half plane is open. -/
theorem isOpen_upperHalfPlaneSet : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

/-- `Ω̃` for the upper half plane is `x ≠ 0`. -/
theorem mem_radialAxialDomain_upper {p : ℝ × EuclideanPoint m} :
    p ∈ radialAxialDomain m (planeToC ⁻¹' {z : ℂ | 0 < z.im}) ↔ p.2 ≠ 0 := by
  simp only [radialAxialDomain, Set.mem_ofPred_eq, Set.mem_preimage, planeToC, radialPlanePoint]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_im, ofReal_im,
    mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
  refine ⟨fun h h0 => ?_, fun h => sqrt_euclideanNormSq_pos h⟩
  rw [h0] at h
  simp [euclideanNormSq] at h

private theorem doubleFactorial_two_mul_sub_one {K : ℕ} (hK : 1 ≤ K) :
    ((2 * K - 1)‼ : ℝ) = (2 * K - 1 : ℝ) * (2 * K - 3)‼ := by
  rcases Nat.lt_or_ge K 2 with h | h
  · obtain rfl : K = 1 := by omega
    norm_num
  · rw [show 2 * K - 1 = (2 * K - 3) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * K - 3 + 2 = 2 * K - 1 by omega]
    push_cast [show 1 ≤ 2 * K by omega]
    ring

private theorem doubleFactorial_two_mul' (K : ℕ) : ((2 * K)‼ : ℝ) = 2 ^ K * K.factorial := by
  rw [Nat.doubleFactorial_two_mul]; push_cast; ring

/-! ## Example 1 -/

/-- **[PS09, Example 1], p. 7**: for odd `m`, `2k + m ≥ 3` and `x ≠ 0`,
`Ft[iz, Pₖ](x) = (−1)^{k+(m−1)/2} (2k + m − 1)!! (2k + m − 4)!!
(1/r^{2k+m−2} + (2k + m − 2) x₀ x/r^{2k+m}) Pₖ(x)`. -/
theorem fueterTransform_I_mul (hm : Odd m) (hk : 3 ≤ 2 * k + m)
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    fueterTransform m k (fun z => I * z) P p =
      ((-1) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) * ((2 * k + m - 4)‼ : ℝ)) •
        ((1 / √(euclideanNormSq p.2) ^ (2 * k + m - 2)) • (1 : EuclideanCliffordAlgebra m) +
          (((2 * k + m - 2 : ℕ) : ℝ) * p.1 / √(euclideanNormSq p.2) ^ (2 * k + m)) • ιₘ p.2) *
        cliffordPolynomialRealize m P p.2 := by
  have hp' := (mem_radialAxialDomain_upper (m := m)).2 hp
  rw [fueterTransform_eqOn hm isOpen_upperHalfPlaneSet (fun z hz => hz)
    (by fun_prop : Differentiable ℂ fun z : ℂ => I * z).differentiableOn hP hp']
  obtain ⟨M, rfl⟩ := hm
  set K := k + M with hK
  rw [show (2 * M + 1 - 1) / 2 = M by omega, ← hK]
  have hK1 : 1 ≤ K := by omega
  set r := √(euclideanNormSq p.2) with hr
  have hr0 : 0 < r := sqrt_euclideanNormSq_pos hp
  have ht1 : (radialPlanePoint p.1 r) 1 ≠ 0 := by simpa using hr0.ne'
  have hre : holPlaneRe (fun z => I * z) = (-1 : ℝ) • (fun s : Fin 2 → ℝ => s 1) := by
    funext s; simp [holPlaneRe, planeToC]
  have him : holPlaneIm (fun z => I * z) = fun s : Fin 2 → ℝ => s 0 := by
    funext s; simp [holPlaneIm, planeToC]
  have hA : (invCoordDeriv 1)^[K] (holPlaneRe (fun z => I * z)) (radialPlanePoint p.1 r) =
      -((-1) ^ (K + 1) * ((2 * K - 3)‼ : ℝ) / r ^ (2 * K - 1)) := by
    rw [hre, ((realizesOn_invCoordDeriv isOpen_coord_one_ne_zero (fun s hs => hs)).iterate
      K).eqOn_const_smul (-1) (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => s 1).contDiffOn ht1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [invCoordDeriv_iterate_coord_one hK1 ht1]
    simp
  have hB : (derivInvCoord 1)^[K] (holPlaneIm (fun z => I * z)) (radialPlanePoint p.1 r) =
      (-1) ^ K * ((2 * K - 1)‼ : ℝ) * p.1 / r ^ (2 * K) := by
    rw [him, derivInvCoord_iterate_coord_zero K ht1]
    simp
  simp only [radialAxialMul]
  rw [← hr, hA, hB]
  congr 1
  rw [smul_add, smul_smul, smul_smul, smul_smul]
  rw [show 2 * k + (2 * M + 1) - 1 = 2 * K by omega, show 2 * k + (2 * M + 1) - 4 = 2 * K - 3 by omega,
    show 2 * k + (2 * M + 1) - 2 = 2 * K - 1 by omega, show 2 * k + (2 * M + 1) = 2 * K + 1 by omega,
    doubleFactorial_two_mul_sub_one hK1]
  congr 2
  · field_simp
    ring
  · push_cast [show 1 ≤ 2 * K by omega]
    rw [pow_succ]
    field_simp

/-! ## Example 2 -/

/-- **[PS09, Example 2], p. 8**: for odd `m` and `x ≠ 0`,
`Ft[1/z, Pₖ](x) = (−1)^{k+(m−1)/2} ((2k + m − 1)!!)² x̄/|x|^{2k+m+1} Pₖ(x)`. -/
theorem fueterTransform_inv (hm : Odd m) (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    fueterTransform m k (fun z => z⁻¹) P p =
      ((-1) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) ^ 2 / ckNorm p ^ (2 * k + m + 1)) •
        ckParavectorConj p * cliffordPolynomialRealize m P p.2 := by
  have hp' := (mem_radialAxialDomain_upper (m := m)).2 hp
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {z : ℂ | 0 < z.im} := fun z hz =>
    (differentiableAt_inv (fun h => by simp [h] at hz)).differentiableWithinAt
  rw [fueterTransform_eqOn hm isOpen_upperHalfPlaneSet (fun z hz => hz) hdiff hP hp']
  obtain ⟨M, rfl⟩ := hm
  set K := k + M with hK
  rw [show (2 * M + 1 - 1) / 2 = M by omega, ← hK]
  set r := √(euclideanNormSq p.2) with hr
  have hr0 : 0 < r := sqrt_euclideanNormSq_pos hp
  have ht1 : (radialPlanePoint p.1 r) 1 ≠ 0 := by simpa using hr0.ne'
  have hre : holPlaneRe (fun z : ℂ => z⁻¹) = fun s : Fin 2 → ℝ => s 0 / (s 0 ^ 2 + s 1 ^ 2) := by
    funext s; simp [holPlaneRe, planeToC, Complex.inv_re, Complex.normSq_apply]; ring_nf
  have him : holPlaneIm (fun z : ℂ => z⁻¹) =
      (-1 : ℝ) • fun s : Fin 2 → ℝ => s 1 / (s 0 ^ 2 + s 1 ^ 2) := by
    funext s; simp [holPlaneIm, planeToC, Complex.inv_im, Complex.normSq_apply]; ring_nf
  have hcd : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ => s 1 / (s 0 ^ 2 + s 1 ^ 2)) {s | s 1 ≠ 0} := by
    refine ContDiffOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
    have : s 1 ≠ 0 := hs
    positivity
  have hA := invCoordDeriv_iterate_cauchyRe K ht1
  have hB : (derivInvCoord 1)^[K] (holPlaneIm (fun z : ℂ => z⁻¹)) (radialPlanePoint p.1 r) =
      -((-1) ^ K * 2 ^ K * K.factorial * r / (p.1 ^ 2 + r ^ 2) ^ (K + 1)) := by
    rw [him, ((realizesOn_derivInvCoord isOpen_coord_one_ne_zero (fun s hs => hs)).iterate
      K).eqOn_const_smul (-1) hcd ht1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [derivInvCoord_iterate_cauchyIm K ht1]
    simp
  simp only [radialAxialMul]
  rw [← hr, hre, hA, hB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hρ : ckNorm p ^ (2 * k + (2 * M + 1) + 1) = (p.1 ^ 2 + r ^ 2) ^ (K + 1) := by
    rw [show 2 * k + (2 * M + 1) + 1 = 2 * (K + 1) by omega, pow_mul, ckNorm_sq, ckNormSq, hr,
      Real.sq_sqrt (euclideanNormSq_nonneg _)]
  rw [hρ, show 2 * k + (2 * M + 1) - 1 = 2 * K by omega, doubleFactorial_two_mul']
  congr 1
  rw [ckParavectorConj, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  have hρ0 : p.1 ^ 2 + r ^ 2 ≠ 0 := by positivity
  congr 2 <;> field_simp

/-! ## Example 3 -/

/-- `ω = x/|x|` squares to `−1` off the axis. -/
private theorem omega_sq {x : EuclideanPoint m} (hx : x ≠ 0) :
    ((√(euclideanNormSq x))⁻¹ • ιₘ x) * ((√(euclideanNormSq x))⁻¹ • ιₘ x) = -1 := by
  have hr := (sqrt_euclideanNormSq_pos hx).ne'
  have hs : 0 ≤ euclideanNormSq x := euclideanNormSq_nonneg x
  rw [smul_mul_smul_comm, ι_mul_ι_self, smul_smul,
    show (√(euclideanNormSq x))⁻¹ * (√(euclideanNormSq x))⁻¹ * -euclideanNormSq x = -1 by
      rw [← mul_inv, Real.mul_self_sqrt hs]; field_simp [show euclideanNormSq x ≠ 0 from
        fun h => hr (by rw [h, Real.sqrt_zero])], neg_one_smul]

/-- **`z ↦ Re z + ω Im z`**, an algebra map `ℂ → ℝ_{0,m}` off the axis. -/
private def omegaLift {x : EuclideanPoint m} (hx : x ≠ 0) : ℂ →ₐ[ℝ] EuclideanCliffordAlgebra m :=
  Complex.liftAux _ (omega_sq hx)

private theorem omegaLift_apply {x : EuclideanPoint m} (hx : x ≠ 0) (z : ℂ) :
    omegaLift hx z = z.re • (1 : EuclideanCliffordAlgebra m) +
      z.im • ((√(euclideanNormSq x))⁻¹ • ιₘ x) := by
  rw [omegaLift, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]

/-- `(u + ωv) Q = (x₀ + x)ⁿ Q` for `u + iv = (x₀ + ir)ⁿ`, everywhere. -/
theorem radialAxialMul_pow (n : ℕ) (Q : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (p : ℝ × EuclideanPoint m) :
    radialAxialMul m (holPlaneRe (· ^ n)) (holPlaneIm (· ^ n)) Q p =
      (p.1 • (1 : EuclideanCliffordAlgebra m) + ιₘ p.2) ^ n * Q p.2 := by
  have hz : planeToC (radialPlanePoint p.1 √(euclideanNormSq p.2)) =
      (p.1 : ℂ) + (√(euclideanNormSq p.2) : ℂ) * I := by simp [planeToC]
  by_cases hx : p.2 = 0
  · obtain ⟨a, x⟩ := p
    simp only at hx
    subst hx
    simp only [radialAxialMul, holPlaneRe, holPlaneIm, hz]
    simp [euclideanNormSq, ← ofReal_pow, smul_pow]
  · have e : (p.1 • (1 : EuclideanCliffordAlgebra m) + ιₘ p.2) =
        omegaLift hx ((p.1 : ℂ) + (√(euclideanNormSq p.2) : ℂ) * I) := by
      rw [omegaLift_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add, smul_smul,
        mul_inv_cancel₀ (sqrt_euclideanNormSq_pos hx).ne', one_smul]
    rw [e, ← map_pow, omegaLift_apply]
    simp only [radialAxialMul, holPlaneRe, holPlaneIm, hz]

/-- **[PS09, Example 3], p. 8**: for `f(z) = zⁿ`, `u(x₀, r) + ω v(x₀, r) = ∑_ν C(n, ν) x₀^{n−ν} xᵛ`. -/
theorem radialAxialMul_pow_eq_sum (n : ℕ) (p : ℝ × EuclideanPoint m) :
    radialAxialMul m (holPlaneRe (· ^ n)) (holPlaneIm (· ^ n)) (fun _ => 1) p =
      ∑ ν ∈ range (n + 1), ((n.choose ν : ℝ) * p.1 ^ (n - ν)) • ιₘ p.2 ^ ν := by
  rw [radialAxialMul_pow, mul_one, add_comm,
    (Commute.smul_right (Commute.one_right (ιₘ p.2)) p.1).add_pow]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_pow, one_pow, mul_smul_comm, mul_one, ← (Nat.cast_commute _ _).eq, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- **`Ft[zⁿ, Pₖ]` is the polynomial `Δᴷ[(x₀ + x)ⁿ Pₖ]`**, realized, `K = k + (m − 1)/2`. -/
theorem fueterTransform_pow_eq_ckRealize (n : ℕ) (P : CliffordPolynomial m) :
    fueterTransform m k (· ^ n) P =
      ckRealize m (ckLaplacian^[k + (m - 1) / 2] (ckPosition m ^ n * ckBoundaryLift P)) := by
  rw [fueterTransform, ← smoothCKLaplacian_iterate_ckRealize]
  congr 1
  funext p
  rw [radialAxialMul_pow, map_mul, Pi.mul_apply, map_pow, Pi.pow_apply, ckRealize_ckPosition,
    ckRealize_ckBoundaryLift]

/-! ### Vanishing below degree `2k + m − 1` -/

/-- An array supported on the antidiagonal `a + b = d`. -/
private def ArrayHom (d : ℕ) (c : ℕ → ℕ → ℝ) : Prop := ∀ a b, a + b ≠ d → c a b = 0

/-- The Laplacian on arrays of axial sums times `Pₖ`, in dimension `n`. -/
private def lapArray (n : ℕ) (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  axialTimeShift (axialTimeShift c) + (-1 : ℝ) • axialDiracShift n (axialDiracShift n c)

private theorem lapArray_hom (n d : ℕ) {c : ℕ → ℕ → ℝ} (h : ArrayHom (d + 2) c) :
    ArrayHom d (lapArray n c) := fun a b hab => by
  simp only [lapArray, Pi.add_apply, Pi.smul_apply, axialTimeShift, axialDiracShift, smul_eq_mul]
  rw [h (a + 1 + 1) b (by omega), h a (b + 1 + 1) (by omega)]
  ring

private theorem lapArray_eq_zero_of_lt (n : ℕ) {d : ℕ} (hd : d < 2) {c : ℕ → ℕ → ℝ}
    (h : ArrayHom d c) : lapArray n c = 0 := by
  funext a b
  simp only [lapArray, Pi.add_apply, Pi.smul_apply, axialTimeShift, axialDiracShift, smul_eq_mul,
    Pi.zero_apply]
  rw [h (a + 1 + 1) b (by omega), h a (b + 1 + 1) (by omega)]
  ring

private theorem lapArray_iterate_zero (n j : ℕ) : (lapArray n)^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext a b
    simp [lapArray, axialTimeShift, axialDiracShift]

private theorem lapArray_iterate_eq_zero (n : ℕ) (j : ℕ) :
    ∀ {d : ℕ} {c : ℕ → ℕ → ℝ}, ArrayHom d c → d < 2 * j → (lapArray n)^[j] c = 0 := by
  induction j with
  | zero => intro d c _ h; omega
  | succ j ih =>
    intro d c hc hd
    rw [Function.iterate_succ_apply]
    rcases Nat.lt_or_ge d 2 with h2 | h2
    · rw [lapArray_eq_zero_of_lt n h2 hc, lapArray_iterate_zero]
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      exact ih (lapArray_hom n d' hc) (by omega)

private theorem AxialSupported.lapArray {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c)
    (n : ℕ) : AxialSupported N (lapArray n c) :=
  hc.axialTimeShift.axialTimeShift.add (hc.axialDiracShift.axialDiracShift.smul _)

private theorem ckLaplacian_iterate_ckAxialSum_mul_boundaryLift' {k : ℕ}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic P) {N : ℕ}
    (j : ℕ) : ∀ {c : ℕ → ℕ → ℝ}, AxialSupported N c →
    ckLaplacian^[j] (ckAxialSum m N c * ckBoundaryLift P) =
      ckAxialSum m N ((lapArray (m + 2 * k))^[j] c) * ckBoundaryLift P := by
  induction j with
  | zero => intro c _; rfl
  | succ j ih =>
    intro c hc
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ckLaplacian_ckAxialSum_mul_boundaryLift hP hmono hc]
    exact ih (hc.lapArray _)

/-- **`Δʲ[(x₀ + x)ⁿ Pₖ] = 0` for `n < 2j`**: on the coefficient arrays, `Δ` lowers the degree in
`(x₀, x)` by two. In particular `Ft[zⁿ, Pₖ] = 0` for `n < 2k + m − 1` [PS09, Example 3]. -/
theorem ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_zero {k : ℕ}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic P) {n j : ℕ}
    (h : n < 2 * j) : ckLaplacian^[j] (ckPosition m ^ n * ckBoundaryLift P) = 0 := by
  rw [ckPosition_pow_eq_ckAxialSum,
    ckLaplacian_iterate_ckAxialSum_mul_boundaryLift' hP hmono j (axialSupported_paravectorCoeff n),
    lapArray_iterate_eq_zero _ j (d := n) (fun a b hab => by
      simp only [paravectorCoeff]; rw [ite_eq_right hab]) h,
    ckAxialSum_zero, zero_mul]

/-! ### The CK extension -/

private theorem ckBoundaryEval_ckPosition_pow_mul_boundaryLift (n : ℕ) (P : CliffordPolynomial m) :
    ckBoundaryEval (ckPosition m ^ n * ckBoundaryLift P) = polynomialPositionPower n P := by
  rw [ckPosition_pow_eq_ckAxialSum, ckBoundaryEval_ckAxialSum_mul_boundaryLift,
    Finset.sum_eq_single n]
  · simp [paravectorCoeff]
  · intro b _ hb; simp [paravectorCoeff, hb]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

/-- **[PS09, Example 3], p. 8**: for odd `m` and `n ≥ 2k + m − 1`,
`Δᴷ[(x₀ + x)ⁿ Pₖ] = c CK[x^{n−(2k+m−1)} Pₖ]` for some `c ∈ ℝ`, `K = k + (m − 1)/2`. -/
theorem exists_ckLaplacian_iterate_ckPosition_pow_eq (hm : Odd m) {k : ℕ}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {n : ℕ} (hn : 2 * k + m - 1 ≤ n) :
    ∃ c : ℝ, ckLaplacian^[k + (m - 1) / 2] (ckPosition m ^ n * ckBoundaryLift P) =
      c • ckExtension (polynomialPositionPower (n - (2 * k + m - 1)) P) := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule _).1 hP
  obtain ⟨M, rfl⟩ := hm
  rw [show (2 * M + 1 - 1) / 2 = M by omega]
  rcases Nat.eq_zero_or_pos (M + k) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : M = 0 ∧ k = 0 := by omega
    refine ⟨1, ?_⟩
    rw [one_smul, show 2 * 0 + (2 * 0 + 1) - 1 = 0 by rfl, Nat.sub_zero,
      ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_ckExtension 0 hPh hPm n]
    simp only [Nat.add_zero, Function.iterate_zero, id_eq]
    rw [ckBoundaryEval_ckPosition_pow_mul_boundaryLift]
  · refine ⟨fueterSceConstant (M + k) (n - (2 * k + (2 * M + 1) - 1)), ?_⟩
    have e := ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckExtension M hPh hPm
      hpos.ne' (n - (2 * k + (2 * M + 1) - 1))
    rwa [show n - (2 * k + (2 * M + 1) - 1) + 2 * (M + k) = n by omega] at e

/-- **[PS09, Example 3], p. 8**: for odd `m` and `n ≥ 2k + m − 1`, `Ft[zⁿ, Pₖ]` is (the realization
of) a homogeneous monogenic polynomial of degree `n − k − m + 1` (written `n + 1 − k − m`), whose restriction to `x₀ = 0` is
`c x^{n−(2k+m−1)} Pₖ(x)`, `c ∈ ℝ`, and which is therefore `c CK[x^{n−(2k+m−1)} Pₖ]`. -/
theorem fueterTransform_pow (hm : Odd m) {k : ℕ} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {n : ℕ} (hn : 2 * k + m - 1 ≤ n) :
    ∃ (Q : CKPolynomial m) (c : ℝ), fueterTransform m k (· ^ n) P = ckRealize m Q ∧
      Q ∈ homogeneousCKMonogenicSubmodule m (n + 1 - k - m) ∧
      ckBoundaryEval Q = c • polynomialPositionPower (n - (2 * k + m - 1)) P ∧
      Q = c • ckExtension (polynomialPositionPower (n - (2 * k + m - 1)) P) := by
  obtain ⟨c, hc⟩ := exists_ckLaplacian_iterate_ckPosition_pow_eq hm hP hn
  have hPh := ((mem_homogeneousMonogenicSubmodule _).1 hP).1
  obtain ⟨M, rfl⟩ := hm
  refine ⟨_, c, fueterTransform_pow_eq_ckRealize n P, ?_, ?_, hc⟩
  · rw [hc, mem_homogeneousCKMonogenicSubmodule]
    refine ⟨Submodule.smul_of_tower_mem _ _ ?_, mem_ckMonogenicSubmodule.1
      (Submodule.smul_mem _ c (mem_ckMonogenicSubmodule.2 (ckDirac_ckExtension _)))⟩
    have := ckExtension_mem_homogeneous (polynomialPositionPower_mem_homogeneous
      (n - (2 * k + (2 * M + 1) - 1)) hPh)
    rwa [show k + (n - (2 * k + (2 * M + 1) - 1)) = n + 1 - k - (2 * M + 1) by omega] at this
  · rw [hc, LinearMap.map_smul_of_tower, ckBoundaryEval_ckExtension]

/-! ## `Ft[if] ≠ i Ft[f]` -/

/-- **[PS09, p. 7]**: `Ft[if(z), Pₖ] ≠ i Ft[f(z), Pₖ]`. For `m = 3`, `k = 0`: `Ft[z, 1] = 0` while
`Ft[iz, 1](x) ≠ 0` for every `x ≠ 0`, so `Ft[if]` is no function of `Ft[f]` vanishing at `0`. -/
theorem fueterTransform_I_mul_ne_zero {p : ℝ × EuclideanPoint 3} (hp : p.2 ≠ 0) :
    fueterTransform 3 0 (· ^ 1) 1 = 0 ∧ fueterTransform 3 0 (fun z => I * z) 1 p ≠ 0 := by
  have hP := one_mem_homogeneousMonogenicSubmodule (n := 3)
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule _).1 hP
  refine ⟨?_, ?_⟩
  · rw [fueterTransform_pow_eq_ckRealize, ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_zero
      hPh hPm (by norm_num), map_zero]
  · rw [fueterTransform_I_mul (m := 3) (by decide) (by norm_num) hP hp, show (1 : CliffordPolynomial 3) =
      CliffordPolynomial.ofClifford 1 from rfl, cliffordPolynomialRealize_ofClifford_one, mul_one]
    set r := √(euclideanNormSq p.2)
    have hr : 0 < r := sqrt_euclideanNormSq_pos hp
    intro h
    rw [smul_eq_zero] at h
    rcases h with h | h
    · norm_num at h
    · have h2 := congrArg CliffordAlgebra.involute h
      rw [map_add, map_smul, map_smul, map_one, CliffordAlgebra.involute_ι, map_zero] at h2
      have h3 : (2 * (1 / r ^ (2 * 0 + 3 - 2))) • (1 : EuclideanCliffordAlgebra 3) = 0 := by
        rw [two_mul, add_smul]
        have h4 := congrArg₂ (· + ·) h h2
        simp only [add_zero, smul_neg] at h4
        rw [← h4]
        abel
      rw [smul_eq_zero] at h3
      rcases h3 with h3 | h3
      · have : 0 < 2 * (1 / r ^ (2 * 0 + 3 - 2)) := by positivity
        linarith
      · exact one_ne_zero h3

end CliffordAnalysis
