/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.RealizationIntertwining
public import CliffordAnalysis.Axial.CKPointModel
public import CliffordAnalysis.Spherical.Orthogonality

/-!
# Orthogonality of the CK-monogenic Fischer pieces

The CK extensions `CK(x^s M_k)` of the Fischer pieces, `M_k` homogeneous monogenic of degree `k`,
are the building blocks of the homogeneous CK-monogenics ([DSS92, III.2.2, Theorem 2.2.3 (i)]).
Pieces with different `k` are orthogonal, for all `s`, `t`:

* in the Gaussian pairing on `ℝ × ℝⁿ`,
  `∫∫ e^{−x₀²/2} e^{−|x|²/2} \overline{CK(x^s M_k)} CK(x^t N_l) dx₀ dx = 0`
  (`ckGaussianInner_ckExtension_polynomialPositionPower_eq_zero_of_ne`);
* in `L²(Sⁿ)`, `∫_{Sⁿ} \overline{CK(x^s M_k)} CK(x^t N_l) dσ = 0`
  (`ckSphereInner_ckExtension_polynomialPositionPower_eq_zero_of_ne`) —
  [DSS92, III.2.2, Theorem 2.2.3 (ii), p. 316].

## The argument

`CK(x^s M) = ∑_j c_j x₀^j x^{s−j} M` (`ckExtension_polynomialPositionPower`), so the Gaussian
integrand is a finite sum of products `f(x₀) g(x)`, `f(x₀) = c x₀^{i+j} e^{−x₀²/2}` and
`g(x) = e^{−|x|²/2} \overline{x^{s−i} M} x^{t−j} N`.  Each integrates to
`(∫ f) · hermiteInner (x^{s−i} M, x^{t−j} N)` by Fubini (`integral_prod_smul`), and the second
factor vanishes for `k ≠ l` (`hermiteInner_polynomialPositionPower_eq_zero_of_ne`): orthogonality
slice by slice, with the Gaussian in place of the source's slicing of the sphere.  The printed
proof [DSS92, III.2.2, proof of Theorem 2.2.3 (ii), p. 316] parametrizes `S^m` by
`ω = cos θ + sin θ ω̲`, `θ ∈ [−π, π]`, with weight `sin^{m−1} θ`, which covers `S^m` twice and,
for odd `m − 1`, integrates everything to `0`; the range should be `[0, π]`, and the theorem is
unaffected.

For the sphere, `ℝ × ℝⁿ ≃ ℝ^{n+1}` preserves measure and turns `e^{−x₀²/2} e^{−|x|²/2}` into the
Gaussian of `ℝ^{n+1}` (`ckPointEquiv`, `measurePreserving_ckPointEquiv`); the realized pieces are homogeneous
of degree `s + k` (`ckRealize_ckExtension_polynomialPositionPower_smul`), so polar integration in
dimension `n + 1` makes the Gaussian pairing a positive multiple of the pairing on `Sⁿ`
(`ckGaussianInner_eq_smul_ckSphereInner`), which therefore vanishes too.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The Gaussian pairing on `ℝ × ℝⁿ`**: `∫∫ e^{−x₀²/2} e^{−|x|²/2} \overline{F} G`,
Clifford-valued, taken coordinatewise. -/
def ckGaussianInner (F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm (∫ p, euclideanCliffordCoordinateEquiv n
    ((Real.exp (-p.1 ^ 2 / 2) * gaussian p.2) • (cliffordConj (F p) * G p)))

/-- Multiplying by `x₀ʲ` realizes to multiplication by `x₀ʲ`. -/
theorem ckRealize_ckScalarPolynomialMul_X_none_pow (j : ℕ) (F : CKPolynomial n)
    (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckScalarPolynomialMul (MvPolynomial.X none ^ j) F) p = p.1 ^ j • ckRealize n F p := by
  induction F using TensorProduct.inductionOn with
  | tmul a q =>
      rw [show a ⊗ₜ[ℝ] q = CKPolynomial.tmul a q from rfl, ckScalarPolynomialMul_tmul,
        ckRealize_tmul, ckRealize_tmul, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
        MvPolynomial.eval_X, mul_smul]
      rfl
  | add F G hF hG => simp only [map_add, Pi.add_apply, hF, hG, smul_add]

/-- **The CK extension of `x^s M`, realized**: `∑_j c_j x₀^j (x^{s−j} M)(x)`. -/
theorem ckRealize_ckExtension_polynomialPositionPower {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (s : ℕ)
    (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckExtension (polynomialPositionPower s M)) p =
      ∑ j ∈ Finset.range (s + 1), ((∏ i ∈ Finset.range j, positionPowerDiracConstant n k (s - i)) /
        (j.factorial : ℝ) * p.1 ^ j) •
          cliffordPolynomialRealize n (polynomialPositionPower (s - j) M) p.2 := by
  rw [ckExtension_polynomialPositionPower hM hmono, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, ckRealize_ckScalarPolynomialMul_X_none_pow,
    ckRealize_ckBoundaryLift, smul_smul]

/-- **CK-monogenic Fischer pieces with different `k` are orthogonal in the Gaussian pairing on
`ℝ × ℝⁿ`**: for `M`, `N` homogeneous monogenic of degrees `k ≠ l` and all `s`, `t`,
`⟨CK(x^s M), CK(x^t N)⟩ = 0`. -/
theorem ckGaussianInner_ckExtension_polynomialPositionPower_eq_zero_of_ne {k l : ℕ}
    {M N : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hMm : PolynomialMonogenic M) (hN : N ∈ homogeneousCliffordSubmodule n l)
    (hNm : PolynomialMonogenic N) (hkl : k ≠ l) (s t : ℕ) :
    ckGaussianInner (ckRealize n (ckExtension (polynomialPositionPower s M)))
      (ckRealize n (ckExtension (polynomialPositionPower t N))) = 0 := by
  set c : ℕ → ℝ := fun i => (∏ r ∈ Finset.range i, positionPowerDiracConstant n k (s - r)) /
    (i.factorial : ℝ)
  set d : ℕ → ℝ := fun j => (∏ r ∈ Finset.range j, positionPowerDiracConstant n l (t - r)) /
    (j.factorial : ℝ)
  set f : ℕ → ℕ → ℝ → ℝ := fun i j x₀ => c i * d j * (x₀ ^ (i + j) * Real.exp (-x₀ ^ 2 / 2))
  set g : ℕ → ℕ → EuclideanPoint n → EuclideanCliffordCoordinates n := fun i j =>
    gaussianTerm 1 (polynomialPositionPower (s - i) M) 1 (polynomialPositionPower (t - j) N)
  have hsplit : ∀ p : ℝ × EuclideanPoint n,
      euclideanCliffordCoordinateEquiv n ((Real.exp (-p.1 ^ 2 / 2) * gaussian p.2) •
        (cliffordConj (ckRealize n (ckExtension (polynomialPositionPower s M)) p) *
          ckRealize n (ckExtension (polynomialPositionPower t N)) p)) =
      ∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (t + 1), f i j p.1 • g i j p.2 := by
    intro p
    rw [ckRealize_ckExtension_polynomialPositionPower hM hMm,
      ckRealize_ckExtension_polynomialPositionPower hN hNm]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [f, g, gaussianTerm, c, d, map_one, mul_one, map_smul,
      smul_smul]
    congr 1
    ring
  have hint : ∀ i j, Integrable (fun p : ℝ × EuclideanPoint n => f i j p.1 • g i j p.2)
      (volume.prod volume) := fun i j =>
    (((integrable_pow_mul_exp_neg_sq_div_two (i + j)).const_mul (c i * d j))).smul_prod
      (integrable_gaussianTerm _ _ _ _)
  have hzero : ∀ i j, ∫ x, g i j x = 0 := fun i j => by
    have h := hermiteInner_polynomialPositionPower_eq_zero_of_ne hM hMm hN hNm hkl (s - i) (t - j)
    rw [hermiteInner_eq] at h
    simpa using congrArg (euclideanCliffordCoordinateEquiv n) h
  rw [ckGaussianInner]
  simp_rw [hsplit]
  rw [show (volume : Measure (ℝ × EuclideanPoint n)) = volume.prod volume from rfl,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j, integral_prod_smul, hzero, smul_zero,
    Finset.sum_const_zero, map_zero]

/-! ## On the sphere `Sⁿ` -/

/-- The splitting `ℝ^{n+1} ≃ ℝ × ℝⁿ`, `x ↦ (x₀, (x₁, …, xₙ))`, as a measurable equivalence. -/
@[deprecated "use `ckPointEquiv n`" (since := "2026-11-18")]
def ckSplit (n : ℕ) : EuclideanPoint (n + 1) ≃ᵐ ℝ × EuclideanPoint n :=
  (ckPointEquiv n).toHomeomorph.toMeasurableEquiv

@[deprecated (since := "2026-11-18")] alias ckSplit_apply := ckPointEquiv_apply

@[deprecated "use `map_smul (ckPointEquiv n)`" (since := "2026-11-18")]
theorem ckSplit_smul (r : ℝ) (x : EuclideanPoint (n + 1)) : ckSplit n (r • x) = r • ckSplit n x :=
  map_smul (ckPointEquiv n) r x

@[deprecated (since := "2026-11-18")] alias measurePreserving_ckSplit := measurePreserving_ckPointEquiv

/-- The Gaussian of `ℝ^{n+1}` is `e^{−x₀²/2}` times the Gaussian of `ℝⁿ`. -/
theorem gaussian_eq_exp_mul_gaussian_ckPointEquiv (x : EuclideanPoint (n + 1)) :
    gaussian x = Real.exp (-(ckPointEquiv n x).1 ^ 2 / 2) * gaussian (ckPointEquiv n x).2 := by
  rw [gaussian_eq_prod, gaussian_eq_prod, Fin.prod_univ_succ, ckPointEquiv_apply]
  rfl

@[deprecated (since := "2026-11-18")]
alias gaussian_eq_exp_mul_gaussian_ckSplit := gaussian_eq_exp_mul_gaussian_ckPointEquiv

/-- **The pairing on `Sⁿ`** of `Cl_{0,n}`-valued functions of `(x₀, x)`: `∫_{Sⁿ} \overline{F} G dσ`,
coordinatewise. -/
def ckSphereInner (F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm (∫ ω, euclideanCliffordCoordinateEquiv n
    (cliffordConj (F (ckPointEquiv n (euclideanSpaceEquiv (n + 1) ω))) *
      G (ckPointEquiv n (euclideanSpaceEquiv (n + 1) ω))) ∂sphereMeasure (n + 1))

/-- **The Gaussian pairing on `ℝ × ℝⁿ` is a sphere pairing on `Sⁿ`** when `\overline{F} G` is
positively homogeneous of degree `d`: `⟨F, G⟩ = 2^{(n+1+d)/2−1} Γ((n+1+d)/2) ∫_{Sⁿ} \overline{F} G`. -/
theorem ckGaussianInner_eq_smul_ckSphereInner {F G : ℝ × EuclideanPoint n →
    EuclideanCliffordAlgebra n} (d : ℕ)
    (hFG : ∀ p : ℝ × EuclideanPoint n, ∀ r : ℝ, 0 < r →
      cliffordConj (F (r • p)) * G (r • p) = r ^ d • (cliffordConj (F p) * G p)) :
    ckGaussianInner F G = gaussianRadialFactor (n + 1 + d) • ckSphereInner F G := by
  set H : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n := fun p =>
    euclideanCliffordCoordinateEquiv n (cliffordConj (F p) * G p)
  have hlift : ∫ p, euclideanCliffordCoordinateEquiv n
      ((Real.exp (-p.1 ^ 2 / 2) * gaussian p.2) • (cliffordConj (F p) * G p)) =
      ∫ x : EuclideanPoint (n + 1), gaussian x • H (ckPointEquiv n x) := by
    rw [show (volume : Measure (ℝ × EuclideanPoint n)) = volume.prod volume from rfl,
      ← measurePreserving_ckPointEquiv.integral_comp (ckPointEquiv n).toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [H, map_smul, gaussian_eq_exp_mul_gaussian_ckPointEquiv]
  have hpolar := integral_gaussian_smul_homogeneous (n := n + 1) (Nat.succ_pos n)
    (fun x => H (ckPointEquiv n x)) d fun ω r hr => by
      simp only [H, map_smul, hFG _ r hr]
  rw [ckGaussianInner, hlift, hpolar, map_smul, ckSphereInner, gaussianRadialFactor]
  push_cast
  rfl

/-- The realized CK extension of `x^s M` is homogeneous of degree `s + k` in `(x₀, x)`. -/
theorem ckRealize_ckExtension_polynomialPositionPower_smul {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (s : ℕ)
    (p : ℝ × EuclideanPoint n) (r : ℝ) :
    ckRealize n (ckExtension (polynomialPositionPower s M)) (r • p) =
      r ^ (s + k) • ckRealize n (ckExtension (polynomialPositionPower s M)) p := by
  rw [ckRealize_ckExtension_polynomialPositionPower hM hmono,
    ckRealize_ckExtension_polynomialPositionPower hM hmono, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Prod.smul_snd, cliffordPolynomialRealize_smul_of_mem_homogeneous
    (polynomialPositionPower_mem_homogeneous (s - j) hM), smul_smul, smul_smul, Prod.smul_fst,
    smul_eq_mul]
  congr 1
  rw [show s + k = j + (k + (s - j)) by omega, pow_add]
  ring

/-- **CK-monogenic Fischer pieces with different `k` are orthogonal in `L²(Sⁿ)`**
[DSS92, III.2.2, Theorem 2.2.3 (ii)]: for `M`, `N` homogeneous monogenic of degrees `k ≠ l` and
all `s`, `t`, `∫_{Sⁿ} \overline{CK(x^s M)} CK(x^t N) dσ = 0`. -/
theorem ckSphereInner_ckExtension_polynomialPositionPower_eq_zero_of_ne {k l : ℕ}
    {M N : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hMm : PolynomialMonogenic M) (hN : N ∈ homogeneousCliffordSubmodule n l)
    (hNm : PolynomialMonogenic N) (hkl : k ≠ l) (s t : ℕ) :
    ckSphereInner (ckRealize n (ckExtension (polynomialPositionPower s M)))
      (ckRealize n (ckExtension (polynomialPositionPower t N))) = 0 := by
  have h := ckGaussianInner_eq_smul_ckSphereInner (F := ckRealize n
      (ckExtension (polynomialPositionPower s M)))
    (G := ckRealize n (ckExtension (polynomialPositionPower t N))) (s + k + (t + l))
    fun p r _ => by
      rw [ckRealize_ckExtension_polynomialPositionPower_smul hM hMm,
        ckRealize_ckExtension_polynomialPositionPower_smul hN hNm, map_smul, smul_mul_smul_comm,
        ← pow_add]
  rw [ckGaussianInner_ckExtension_polynomialPositionPower_eq_zero_of_ne hM hMm hN hNm hkl] at h
  exact ((smul_eq_zero.1 h.symm).resolve_left (gaussianRadialFactor_pos (by omega)).ne')

end CliffordAnalysis
