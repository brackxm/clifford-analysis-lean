/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialFamiliesSpecial
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The components of `E = −(1/a_m) x/r^m` and the dot and wedge Dirac operators

[BDeSLES12, §3]. The fundamental solution `E = −(1/a_m) x/r^m` of the Dirac operator, read as the
distribution `−(1/a_m) U_{1−m}` of the radial families (`fundamentalSolutionD`), splits as
`E = ∑ⱼ Eⱼ eⱼ` with the scalar components `Eⱼ = −(1/a_m) xⱼ T_{−m}` (`fundamentalSolutionCompD`,
`fundamentalSolutionD_eq_sum`), each the regular distribution of `−(1/a_m) xⱼ/r^m`
(`fundamentalSolutionCompD_apply`).  Their distributional derivatives involve the finite parts
`Fp 1/r^m = T_{−m}` and `Fp xₖxⱼ/r^{m+2} = xₖxⱼ T_{−m−2}`, both defined through the finite part
`Fp r₊^μ` on the half-line applied to spherical means (`distT`):

* `coordDerivD_fundamentalSolutionCompD` — `∂ₖEⱼ = −δⱼₖ((1/m)δ + (1/a_m) Fp 1/r^m)
  + (m/a_m) Fp xₖxⱼ/r^{m+2}`, with the diagonal (`…_self`) and off-diagonal (`…_of_ne`) cases;
* `diracD_fundamentalSolutionD` — `∂E = δ`.

The Clifford product of the Dirac operator with a distribution split into its dot and wedge parts,
`∂•T = ∑ⱼ ½(eⱼ ∂ⱼT + ∂ⱼT eⱼ)` and `∂∧T = ∑ⱼ ½(eⱼ ∂ⱼT − ∂ⱼT eⱼ)` (`diracDotD`, `diracWedgeD`),
the parts `X•Y = ½(XY + YX)`, `X∧Y = ½(XY − YX)` of the product of two vectors:

* `diracDotD_add_diracWedgeD` — `∂T = ∂•T + ∂∧T`; `diracDotD_eq`, `diracWedgeD_eq` —
  `∂•T = ½(∂T + T∂)`, `∂∧T = ½(∂T − T∂)`;
* `diracDotD_fundamentalSolutionD`, `diracWedgeD_fundamentalSolutionD` — `∂•E = δ`, `∂∧E = 0`:
  `E` is the fundamental solution of `∂•`, by `E∂ = ∂E` (`rightDiracD_distU`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped Distributions

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## `E` and its components -/

variable (m) in
/-- **The fundamental solution `E = −(1/a_m) x/r^m`** as a distribution, `−(1/a_m) U_{1−m}`. -/
def fundamentalSolutionD : CliffordDist m :=
  -((1 / sphereArea m : ℝ) : ℂ) • distU m (1 - m)

variable (m) in
/-- **The component `Eⱼ = −(1/a_m) xⱼ/r^m`** of `E`, the scalar distribution
`−(1/a_m) xⱼ T_{−m}`. -/
def fundamentalSolutionCompD (j : Fin m) : CliffordDist m :=
  -((1 / sphereArea m : ℝ) : ℂ) • coordMulD j (distT m (-(m : ℂ)))

/-- `E = ∑ⱼ Eⱼ eⱼ`. -/
theorem fundamentalSolutionD_eq_sum :
    fundamentalSolutionD m = ∑ j, rmulD (cliffordE j) (fundamentalSolutionCompD m j) := by
  simp only [fundamentalSolutionD, fundamentalSolutionCompD, distU_eq_sum, map_smul,
    Finset.smul_sum]
  rw [show (1 : ℂ) - m - 1 = -(m : ℂ) by ring]

/-- **`Eⱼ` is the function `−(1/a_m) xⱼ/r^m`**: `⟨Eⱼ, φ⟩ = −(1/a_m) ∫ yⱼ/|y|^m φ(y) dy`. -/
theorem fundamentalSolutionCompD_apply (hm : 0 < m) (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    fundamentalSolutionCompD m j φ =
      ((∫ y, -(1 / sphereArea m) * (y j / euclideanNorm y ^ m) * φ y : ℝ) : ℂ) •
        (1 : ComplexClifford m) := by
  have hs : ∀ l : ℕ, (1 - m : ℝ) ≠ -(m : ℝ) - 2 * l - 1 := fun l h => by
    have : (0 : ℝ) ≤ l := by positivity
    linarith
  have hT : radialFamilyT m (-(m : ℂ)) (testCoordMul m j φ) = radialFamilyU m j (1 - m) φ := by
    rw [coe_testCoordMul, radialFamilyT_coordMul φ.contDiff φ.hasCompactSupport j]
    ring_nf
  have hU := radialFamilyU_ofReal (m := m) φ.contDiff φ.hasCompactSupport j hs
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast] at hU
  have hI := radialFinitePartCoord_eq_integral hm φ.contDiff φ.hasCompactSupport j
    (show -(m : ℝ) < 1 - m by linarith)
  have hpt : ∀ y : EuclideanPoint m, y j / euclideanNorm y * (euclideanNorm y ^ (1 - m : ℝ) * φ y) =
      y j / euclideanNorm y ^ m * φ y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hr : 0 < euclideanNorm y := euclideanNorm_pos_of_ne_zero hy
    rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_natCast]
    field_simp
  simp only [fundamentalSolutionCompD, LinearMap.smul_apply, coordMulD_apply, distT_apply, hT, hU,
    hI, hpt, smul_smul]
  congr 1
  simp_rw [mul_assoc, integral_const_mul]
  push_cast
  ring

/-! ## The derivatives of the components: [BDeSLES12, Lemma 2] -/

/-- **`∂ₖEⱼ`** [BDeSLES12, Lemma 2]: `∂ₖEⱼ = −δⱼₖ((1/m)δ + (1/a_m) Fp 1/r^m)
+ (m/a_m) Fp xₖxⱼ/r^{m+2}`, by `∂ₖT_{−m} = −m xₖT_{−m−2} − (a_m/m)∂ₖδ` and `xⱼ∂ₖδ = −δⱼₖδ`. -/
theorem coordDerivD_fundamentalSolutionCompD (hm : 0 < m) (k j : Fin m) :
    coordDerivD k (fundamentalSolutionCompD m j) =
      (if j = k then -((1 / m : ℝ) : ℂ) • deltaD m -
          ((1 / sphereArea m : ℝ) : ℂ) • distT m (-(m : ℂ)) else 0) +
        ((m / sphereArea m : ℝ) : ℂ) • coordMulD k (coordMulD j (distT m (-(m : ℂ) - 2))) := by
  have ha : sphereArea m ≠ 0 := (sphereMeasure_real_univ_pos hm).ne'
  have haC : (sphereArea m : ℂ) ≠ 0 := by exact_mod_cast ha
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [fundamentalSolutionCompD, map_smul, coordDerivD_coordMulD, coordDerivD_distT_neg hm k,
    map_sub, map_smul, map_smul, coordMulD_coordDerivD_deltaD, coordMulD_comm j k]
  split_ifs
  · match_scalars <;> field_simp
  · simp only [add_zero, neg_zero, smul_zero, sub_zero, zero_add, smul_smul]
    congr 1; push_cast; ring

/-- **[BDeSLES12, Lemma 2 (i)–(ii)]**: `∂ⱼEⱼ = −(1/m)δ − (1/a_m) Fp 1/r^m + (m/a_m) Fp xⱼ²/r^{m+2}`. -/
theorem coordDerivD_fundamentalSolutionCompD_self (hm : 0 < m) (j : Fin m) :
    coordDerivD j (fundamentalSolutionCompD m j) =
      -((1 / m : ℝ) : ℂ) • deltaD m - ((1 / sphereArea m : ℝ) : ℂ) • distT m (-(m : ℂ)) +
        ((m / sphereArea m : ℝ) : ℂ) • coordMulD j (coordMulD j (distT m (-(m : ℂ) - 2))) := by
  simp only [coordDerivD_fundamentalSolutionCompD hm, ↓reduceIte]

/-- **[BDeSLES12, Lemma 2 (iii)–(vi)]**: `∂ₖEⱼ = (m/a_m) Fp xₖxⱼ/r^{m+2}` for `k ≠ j`. -/
theorem coordDerivD_fundamentalSolutionCompD_of_ne (hm : 0 < m) {k j : Fin m} (h : k ≠ j) :
    coordDerivD k (fundamentalSolutionCompD m j) =
      ((m / sphereArea m : ℝ) : ℂ) • coordMulD k (coordMulD j (distT m (-(m : ℂ) - 2))) := by
  simp [coordDerivD_fundamentalSolutionCompD hm, Ne.symm h]

/-- **`∂E = δ`** [BDeSLES12, Proposition 1 (i)]. -/
theorem diracD_fundamentalSolutionD (hm : 0 < m) : diracD (fundamentalSolutionD m) = deltaD m :=
  diracD_fundamentalSolution_distU hm

/-- `E∂ = ∂E`. -/
theorem rightDiracD_fundamentalSolutionD :
    rightDiracD (fundamentalSolutionD m) = diracD (fundamentalSolutionD m) := by
  rw [fundamentalSolutionD, map_smul, map_smul, rightDiracD_distU]

/-! ## The dot and wedge parts of the Dirac operator -/

/-- **`∂•T = ∑ⱼ eⱼ • ∂ⱼT`**, the dot part `X•Y = ½(XY + YX)` of the product with the generators:
`∑ⱼ ½(eⱼ ∂ⱼT + ∂ⱼT eⱼ)`. -/
def diracDotD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ j, (1 / 2 : ℂ) • (lmulD (cliffordE j) + rmulD (cliffordE j)) ∘ₗ coordDerivD j

/-- **`∂∧T = ∑ⱼ eⱼ ∧ ∂ⱼT`**, the wedge part `X∧Y = ½(XY − YX)` of the product with the
generators: `∑ⱼ ½(eⱼ ∂ⱼT − ∂ⱼT eⱼ)`. -/
def diracWedgeD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ j, (1 / 2 : ℂ) • (lmulD (cliffordE j) - rmulD (cliffordE j)) ∘ₗ coordDerivD j

/-- `∂•T = ½(∂T + T∂)`. -/
theorem diracDotD_eq (T : CliffordDist m) :
    diracDotD T = (1 / 2 : ℂ) • (diracD T + rightDiracD T) := by
  simp only [diracDotD, diracD, rightDiracD, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.add_apply, ← Finset.smul_sum, Finset.sum_add_distrib]

/-- `∂∧T = ½(∂T − T∂)`. -/
theorem diracWedgeD_eq (T : CliffordDist m) :
    diracWedgeD T = (1 / 2 : ℂ) • (diracD T - rightDiracD T) := by
  simp only [diracWedgeD, diracD, rightDiracD, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, ← Finset.smul_sum, Finset.sum_sub_distrib]

/-- **`∂T = ∂•T + ∂∧T`**: the Clifford product splits into its dot and wedge parts. -/
theorem diracDotD_add_diracWedgeD (T : CliffordDist m) :
    diracDotD T + diracWedgeD T = diracD T := by
  rw [diracDotD_eq, diracWedgeD_eq, ← smul_add]
  module

/-- **`∂•E = δ`** [BDeSLES12, Proposition 2 (i)]: `E` is a fundamental solution of `∂•`. -/
theorem diracDotD_fundamentalSolutionD (hm : 0 < m) :
    diracDotD (fundamentalSolutionD m) = deltaD m := by
  rw [diracDotD_eq, rightDiracD_fundamentalSolutionD, diracD_fundamentalSolutionD hm]
  module

/-- **`∂∧E = 0`** [BDeSLES12, Proposition 2 (ii)]. -/
theorem diracWedgeD_fundamentalSolutionD : diracWedgeD (fundamentalSolutionD m) = 0 := by
  rw [diracWedgeD_eq, rightDiracD_fundamentalSolutionD, sub_self, smul_zero]

/-! ## `Fp 1/r^m ≠ 0`, and Lemma 2 (ii) as printed -/

/-- The bump `ψ` on the line, `1` on `[2, 3]`, supported in `[3/2, 7/2]`. -/
def annulusBump : ContDiffBump (5 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem annulusBump_eq_zero {t : ℝ} (ht : t ≤ 3 / 2 ∨ 7 / 2 ≤ t) : annulusBump t = 0 :=
  annulusBump.zero_of_le_dist (by
    show (1 : ℝ) ≤ dist t (5 / 2)
    rw [Real.dist_eq]
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith)

theorem hasCompactSupport_annulusBump_comp :
    HasCompactSupport fun x : EuclideanPoint m => annulusBump (euclideanNormSq x) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanPoint m) 2)
    fun x hx => annulusBump_eq_zero (Or.inr ?_)
  have h0 : 2 < ‖x‖ := by simpa using hx
  have h : 2 < euclideanNorm x := h0.trans_le (norm_le_euclideanNorm x)
  rw [← sq_euclideanNorm]; nlinarith

variable (m) in
/-- **A radial test function in an annulus**, `ψ(|x|²)`: `1` on `2 ≤ |x|² ≤ 3`, `0` off
`3/2 < |x|² < 7/2`. -/
def annulusTest : 𝓓(euclideanOpens m, ℝ) :=
  ⟨fun x => annulusBump (euclideanNormSq x), annulusBump.contDiff.comp contDiff_euclideanNormSq,
    hasCompactSupport_annulusBump_comp, by simp⟩

/-- **`⟨Fp 1/r^m, ψ(|x|²)⟩ > 0`**: the test function vanishes for `|x| ≤ 1`, so the finite part is
the integral `a_m ∫₁^∞ r⁻¹ ψ(r²) dr`. -/
theorem radialFamilyT_annulusTest_pos (hm : 0 < m) :
    0 < (radialFamilyT m (-(m : ℂ)) (annulusTest m)).re := by
  have ha := sphereArea_pos hm
  have hg : ∀ r, sphereIntegralRadial m (annulusTest m) r = sphereArea m * annulusBump (r ^ 2) := by
    intro r
    simp only [sphereIntegralRadial, annulusTest]
    have : ∀ w : unitSphere m, euclideanNormSq (r • euclideanSpaceEquiv m w) = r ^ 2 := fun w => by
      rw [euclideanNormSq_smul, euclideanNormSq, sum_sq_euclideanSpaceEquiv, mul_one]
    simp only [TestFunction.coe_mk, this, integral_const, smul_eq_mul]
  have h := radialFamilyT_pole (annulusTest m).contDiff (annulusTest m).hasCompactSupport 0
  simp only [CharP.cast_eq_zero, mul_zero, sub_zero, zero_add] at h
  rw [h, Complex.ofReal_re, pseudofunction]
  simp only [Nat.cast_one, Finset.range_zero, Finset.sum_empty, add_zero, tsub_self]
  have h0 : ∫ x in Ioc (0 : ℝ) 1, x ^ (-1 : ℝ) * (sphereIntegralRadial m (annulusTest m) x -
      taylorAtZero (sphereIntegralRadial m (annulusTest m)) 1 x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    simp only [taylorAtZero, Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero, hg,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    rw [annulusBump_eq_zero (Or.inl (by nlinarith [hx.1, hx.2])),
      annulusBump_eq_zero (Or.inl (by norm_num))]
    ring
  rw [h0, zero_add]
  set f : ℝ → ℝ := fun x => x ^ (-1 : ℝ) * sphereIntegralRadial m (annulusTest m) x with hf
  have hfi : IntegrableOn f (Ioi 1) := integrableOn_Ioi_one_rpow_mul
    (contDiff_sphereIntegralRadial (annulusTest m).contDiff).continuous
    (hasCompactSupport_sphereIntegralRadial (annulusTest m).hasCompactSupport) _
  have hf0 : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ f x := fun x hx => by
    simp only [hf, hg]
    have : (0 : ℝ) ≤ annulusBump (x ^ 2) := annulusBump.nonneg
    have : (0 : ℝ) < x := lt_trans one_pos hx
    positivity
  have hsub : Icc (3 / 2 : ℝ) (17 / 10) ⊆ Ioi 1 := fun x hx => by
    simp only [mem_Ioi]; linarith [hx.1]
  have hlow : ∀ x ∈ Icc (3 / 2 : ℝ) (17 / 10), sphereArea m / 2 ≤ f x := fun x hx => by
    simp only [hf, hg]
    have hx1 := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3 / 2) hx.1
    have hx2 := mul_self_le_mul_self (by linarith [hx.1] : (0 : ℝ) ≤ x) hx.2
    rw [annulusBump.one_of_mem_closedBall (by
      show dist (x ^ 2) (5 / 2) ≤ 1 / 2
      rw [Real.dist_eq, abs_le]
      constructor <;> nlinarith)]
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    rw [Real.rpow_neg_one, mul_one, ← div_eq_inv_mul]
    rw [div_le_div_iff₀ two_pos hx0]
    nlinarith [hx.2]
  calc (0 : ℝ) < (17 / 10 - 3 / 2) * (sphereArea m / 2) := by positivity
    _ = ∫ _ in Icc (3 / 2 : ℝ) (17 / 10), sphereArea m / 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
    _ ≤ ∫ x in Icc (3 / 2 : ℝ) (17 / 10), f x :=
        setIntegral_mono_on (integrableOn_const (by simp)) (hfi.mono_set hsub) measurableSet_Icc hlow
    _ ≤ ∫ x in Ioi 1, f x :=
        setIntegral_mono_set hfi ((ae_restrict_iff' measurableSet_Ioi).2
          (Filter.Eventually.of_forall hf0)) (Filter.Eventually.of_forall hsub)

/-- **`Fp 1/r^m = T_{−m} ≠ 0`**, `m ≥ 1`. -/
theorem distT_neg_ne_zero (hm : 0 < m) : distT m (-(m : ℂ)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun T : CliffordDist m => T (annulusTest m)) h
  simp only [distT_apply] at h1
  have h2 : radialFamilyT m (-(m : ℂ)) (annulusTest m) = 0 :=
    (smul_eq_zero.1 h1).resolve_right one_ne_zero
  have := radialFamilyT_annulusTest_pos (m := m) hm
  rw [h2, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- **Lemma 2 (ii) as printed fails** when `a_m ≠ m`: the printed coefficient `−1/m` of
`Fp 1/r^m` differs from `−1/a_m` (`coordDerivD_fundamentalSolutionCompD_self`), and `Fp 1/r^m ≠ 0`. -/
theorem coordDerivD_fundamentalSolutionCompD_self_ne_printed (hm : 0 < m) (ha : sphereArea m ≠ m)
    (j : Fin m) :
    coordDerivD j (fundamentalSolutionCompD m j) ≠
      ((m / sphereArea m : ℝ) : ℂ) • coordMulD j (coordMulD j (distT m (-(m : ℂ) - 2))) -
        ((1 / m : ℝ) : ℂ) • distT m (-(m : ℂ)) - ((1 / m : ℝ) : ℂ) • deltaD m := by
  intro h
  rw [coordDerivD_fundamentalSolutionCompD_self hm] at h
  have hc : ((1 / sphereArea m - 1 / m : ℝ) : ℂ) • distT m (-(m : ℂ)) = 0 := by
    push_cast
    rw [sub_smul]
    linear_combination (norm := module) -h
  have hne : ((1 / sphereArea m - 1 / m : ℝ) : ℂ) ≠ 0 := by
    have := sphereArea_pos hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [Complex.ofReal_ne_zero, sub_ne_zero]
    intro h'
    exact ha (by field_simp at h'; linarith)
  exact distT_neg_ne_zero hm ((smul_eq_zero.1 hc).resolve_left hne)

/-- **Lemma 2 (ii) as printed is not true in every dimension**: it fails for `m = 2`, `a₂ = 2π ≠ 2`. -/
theorem not_forall_coordDerivD_fundamentalSolutionCompD_self_printed :
    ¬ ∀ (m : ℕ), 0 < m → ∀ j : Fin m, coordDerivD j (fundamentalSolutionCompD m j) =
      ((m / sphereArea m : ℝ) : ℂ) • coordMulD j (coordMulD j (distT m (-(m : ℂ) - 2))) -
        ((1 / m : ℝ) : ℂ) • distT m (-(m : ℂ)) - ((1 / m : ℝ) : ℂ) • deltaD m := by
  intro h
  refine coordDerivD_fundamentalSolutionCompD_self_ne_printed two_pos ?_ 0 (h 2 two_pos 0)
  have h2 : sphereArea (1 + 1) = 2 * Real.pi := by simpa using sphereArea_add_self (k := 1) one_pos
  rw [show (2 : ℕ) = 1 + 1 from rfl, h2]
  push_cast
  nlinarith [Real.pi_gt_three]

end CliffordAnalysis
