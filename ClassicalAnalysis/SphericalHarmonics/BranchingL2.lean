/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.Branching
public import ClassicalAnalysis.DiracWeyl.HermitianSphereL2

/-!
# Complex polynomials in `L²` of the ball and the sphere: the Fubini step of the branching

The Clifford-free part of the orthogonality in [BDeSL12, (1)–(3), p. 305]; the orthogonality
theorems themselves are in `CliffordAnalysis/Spherical/SphericalHarmonicBranchingL2.lean`, which
uses the orthogonality of spherical harmonics of different degrees.

* `cpolyFn P` — a complex polynomial as a function on `ℝ^N`;
* `cpolyBallInner P Q = ∫_{B_N} P̄ Q`, on the unit ball of `EuclideanSpace ℝ (Fin N)` with
  Lebesgue measure, and `cpolySphereInner P Q = ∫_{S^{N−1}} P̄ Q dσ`;
* `cpolyBallInner_eq` — for homogeneous `P`, `Q` of degrees `a`, `b`:
  `∫_{B_N} P̄ Q = (N + a + b)⁻¹ ∫_{S^{N−1}} P̄ Q dσ` (polar coordinates);
* `lastSplit` — `ℝ^{n+1} = ℝ × ℝⁿ`, `x ↦ (x_m, x̲)`, measure preserving;
* `cpolySphereInner_harmonicEmbeddingFactor_mul_rename` — **the Fubini step**: if `h ⊥ h'` in
  `L²(S^{n−1})` then `F^{(s)}_{m,j} h ⊥ F^{(s')}_{m,j'} h'` in `L²(S^n)`, for homogeneous `h`, `h'`
  of degrees `j`, `j'`: the Gaussian integral splits over `ℝ × ℝⁿ`, and for fixed `x_m` it is a
  radial weight in `x̲` (the factors depend on `x̲` only through `|x̲|²`) against `h̄ h'`; and
  `cpolyBallInner_harmonicEmbeddingFactor_mul_rename`, the same in `L²(B_{n+1})` from `L²(B_n)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial Set

namespace ClassicalAnalysis

variable {N : ℕ}

/-! ## Complex polynomials as functions -/

/-- A complex polynomial as a function on `ℝ^N`. -/
def cpolyFn (P : MvPolynomial (Fin N) ℂ) (x : EuclideanPoint N) : ℂ := eval (fun i => (x i : ℂ)) P

private theorem cpolyFn_mul (P Q : MvPolynomial (Fin N) ℂ) (x : EuclideanPoint N) :
    cpolyFn (P * Q) x = cpolyFn P x * cpolyFn Q x := map_mul _ _ _

/-- Homogeneity: `P(r x) = r^k P(x)`. -/
private theorem cpolyFn_smul {k : ℕ} {P : MvPolynomial (Fin N) ℂ} (hP : P.IsHomogeneous k) (r : ℝ)
    (x : EuclideanPoint N) : cpolyFn P (r • x) = (r : ℂ) ^ k * cpolyFn P x := by
  rw [cpolyFn, cpolyFn, ← hP.eval_smul]
  congr 2
  funext i
  simp

private theorem eval_ofReal_polyOfReal (a : MvPolynomial (Fin N) ℝ) (x : EuclideanPoint N) :
    eval (fun i => (x i : ℂ)) (polyOfReal a) = (eval x a : ℂ) := by
  rw [polyOfReal_apply]
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- `P(x) = Re P(x) + i Im P(x)` through the real polynomials `polyRe P`, `polyIm P`. -/
theorem cpolyFn_eq_re_add_im (P : MvPolynomial (Fin N) ℂ) (x : EuclideanPoint N) :
    cpolyFn P x = (eval x (polyRe P) : ℂ) + Complex.I * eval x (polyIm P) := by
  conv_lhs => rw [← polyOfReal_polyRe_add_I_smul P]
  rw [cpolyFn, map_add, smul_eval, eval_ofReal_polyOfReal, eval_ofReal_polyOfReal]

/-- `P̄(x) Q(x)` is the polynomial `(map conj P) Q` at a real point. -/
private theorem conj_cpolyFn_mul (P Q : MvPolynomial (Fin N) ℂ) (x : EuclideanPoint N) :
    starRingEnd ℂ (cpolyFn P x) * cpolyFn Q x = cpolyFn (map (starRingEnd ℂ) P * Q) x := by
  rw [cpolyFn_mul]
  congr 1
  rw [cpolyFn, cpolyFn, eval_map]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | mul_X p i hp => simp [eval₂_mul, hp]

private theorem integrable_gaussian_smul_cpolyFn (R : MvPolynomial (Fin N) ℂ) :
    Integrable fun x : EuclideanPoint N => gaussian x • cpolyFn R x := by
  have h1 := (integrable_eval_mul_gaussian (polyRe R)).ofReal (𝕜 := ℂ)
  have h2 := ((integrable_eval_mul_gaussian (polyIm R)).ofReal (𝕜 := ℂ)).const_mul Complex.I
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, cpolyFn_eq_re_add_im, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

/-! ## The pairings -/

/-- The `L²(S^{N−1})` pairing `∫_{S^{N−1}} P̄ Q dσ`. -/
def cpolySphereInner (P Q : MvPolynomial (Fin N) ℂ) : ℂ :=
  ∫ ω, starRingEnd ℂ (cpolyFn P (euclideanSpaceEquiv N ω)) * cpolyFn Q (euclideanSpaceEquiv N ω)
    ∂sphereMeasure N

/-- The `L²(B_N)` pairing `∫_{B_N} P̄ Q dx`, `B_N` the open unit ball of
`EuclideanSpace ℝ (Fin N)` with Lebesgue measure. -/
def cpolyBallInner (P Q : MvPolynomial (Fin N) ℂ) : ℂ :=
  ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
    starRingEnd ℂ (cpolyFn P (euclideanSpaceEquiv N x)) * cpolyFn Q (euclideanSpaceEquiv N x)

private theorem conj_cpolyFn_mul_smul {a b : ℕ} {P Q : MvPolynomial (Fin N) ℂ}
    (hP : P.IsHomogeneous a) (hQ : Q.IsHomogeneous b) (r : ℝ) (x : EuclideanPoint N) :
    starRingEnd ℂ (cpolyFn P (r • x)) * cpolyFn Q (r • x) =
      r ^ (a + b) • (starRingEnd ℂ (cpolyFn P x) * cpolyFn Q x) := by
  rw [cpolyFn_smul hP, cpolyFn_smul hQ, map_mul, map_pow, Complex.conj_ofReal, Complex.real_smul]
  push_cast
  ring

private theorem integral_Ioi_pow_mul_indicator (p : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ p * (if r < 1 then 1 else 0) = 1 / (p + 1) := by
  have h : ∀ r : ℝ, r ^ p * (if r < 1 then 1 else 0) = (Iio (1 : ℝ)).indicator (fun r => r ^ p) r := by
    intro r
    by_cases hr : r < 1 <;> simp [hr, Set.indicator]
  simp_rw [h]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp

/-- **`L²(B_N)` through `L²(S^{N−1})`**: for homogeneous `P`, `Q` of degrees `a`, `b`,
`∫_{B_N} P̄ Q = (N + a + b)⁻¹ ∫_{S^{N−1}} P̄ Q dσ`. -/
theorem cpolyBallInner_eq (hN : 0 < N) {a b : ℕ} {P Q : MvPolynomial (Fin N) ℂ}
    (hP : P.IsHomogeneous a) (hQ : Q.IsHomogeneous b) :
    cpolyBallInner P Q = ((N + a + b : ℕ) : ℂ)⁻¹ * cpolySphereInner P Q := by
  set f : EuclideanPoint N → ℂ := fun y => starRingEnd ℂ (cpolyFn P y) * cpolyFn Q y with hf
  set g : ℝ → ℝ := fun r => if r < 1 then 1 else 0 with hg
  have hball : cpolyBallInner P Q = ∫ x, (fun y => g (euclideanNorm y) • f y) (euclideanSpaceEquiv N x) := by
    rw [cpolyBallInner, ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hg, hf, euclideanNorm_euclideanSpaceEquiv, Set.indicator, Metric.mem_ball,
      dist_zero_right]
    split_ifs <;> simp
  rw [hball, integral_euclideanSpaceEquiv (fun y => g (euclideanNorm y) • f y),
    integral_radial_smul_homogeneous hN g f (a + b) fun ω r _ => conj_cpolyFn_mul_smul hP hQ r _,
    integral_Ioi_pow_mul_indicator, cpolySphereInner, Complex.real_smul]
  congr 1
  have e : ((N - 1 + (a + b) : ℕ) : ℝ) + 1 = ((N + a + b : ℕ) : ℝ) := by
    rw [← Nat.cast_add_one]; congr 1; omega
  rw [e, one_div, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- On homogeneous polynomials, `⟨P, Q⟩_{L²(B_N)} = 0` iff `⟨P, Q⟩_{L²(S^{N−1})} = 0`. -/
theorem cpolyBallInner_eq_zero_iff (hN : 0 < N) {a b : ℕ} {P Q : MvPolynomial (Fin N) ℂ}
    (hP : P.IsHomogeneous a) (hQ : Q.IsHomogeneous b) :
    cpolyBallInner P Q = 0 ↔ cpolySphereInner P Q = 0 := by
  rw [cpolyBallInner_eq hN hP hQ, mul_eq_zero, or_iff_right]
  exact inv_ne_zero (Nat.cast_ne_zero.2 (by omega))

/-- The Gaussian integral of `P̄ Q` is a positive multiple of the sphere pairing. -/
private theorem cpolySphereInner_eq_zero_iff_gaussian (hN : 0 < N) {a b : ℕ}
    {P Q : MvPolynomial (Fin N) ℂ} (hP : P.IsHomogeneous a) (hQ : Q.IsHomogeneous b) :
    cpolySphereInner P Q = 0 ↔
      ∫ x : EuclideanPoint N, gaussian x • (starRingEnd ℂ (cpolyFn P x) * cpolyFn Q x) = 0 := by
  rw [integral_gaussian_smul_homogeneous hN _ (a + b) fun ω r _ => conj_cpolyFn_mul_smul hP hQ r _,
    smul_eq_zero, or_iff_right]
  · rfl
  exact (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity))).ne'

/-! ## Splitting `ℝ^{n+1} = ℝ × ℝⁿ` -/

/-- `ℝ^{n+1} = ℝ × ℝⁿ`, `x ↦ (x_m, x̲)`. -/
def lastSplit (n : ℕ) : EuclideanPoint (n + 1) ≃ᵐ ℝ × EuclideanPoint n :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)

private theorem measurePreserving_lastSplit (n : ℕ) : MeasurePreserving (lastSplit n) :=
  volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)

private theorem lastSplit_symm_apply (n : ℕ) (t : ℝ) (y : EuclideanPoint n) :
    (lastSplit n).symm (t, y) = Fin.snoc y t := by
  simp [lastSplit, MeasurableEquiv.piFinSuccAbove]

private theorem gaussian_snoc {n : ℕ} (y : EuclideanPoint n) (t : ℝ) :
    gaussian (Fin.snoc y t : EuclideanPoint (n + 1)) = Real.exp (-t ^ 2 / 2) * gaussian y := by
  rw [gaussian, gaussian, ← Real.exp_add, euclideanNormSq, euclideanNormSq, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring_nf

private theorem cpolyFn_rename_castSucc_snoc {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (y : EuclideanPoint n)
    (t : ℝ) : cpolyFn (rename Fin.castSucc h) (Fin.snoc y t : EuclideanPoint (n + 1)) = cpolyFn h y := by
  rw [cpolyFn, eval_rename, cpolyFn]
  congr 2
  funext i
  simp

/-- `F^{(s)}_{m,j}` at `(x̲, x_m) = (y, t)` through `ρ = |x̲|²`. -/
private def efEvalR (n j s : ℕ) (t ρ : ℝ) : ℂ :=
  ∑ l ∈ Finset.range (s + 1), ((embeddingNorm n j s * gegenbauerCoeff (embeddingIndex n j) s l *
    t ^ (s - 2 * l) * (ρ + t ^ 2) ^ l : ℝ) : ℂ)

/-- **`F^{(s)}_{m,j}` depends on `x̲` only through `|x̲|²`.** -/
private theorem cpolyFn_harmonicEmbeddingFactor_snoc (n j s : ℕ) (y : EuclideanPoint n) (t : ℝ) :
    cpolyFn (harmonicEmbeddingFactor ℂ n j s) (Fin.snoc y t : EuclideanPoint (n + 1)) =
      efEvalR n j s t (euclideanNorm y ^ 2) := by
  rw [cpolyFn, harmonicEmbeddingFactor, efEvalR, map_sum, sq_euclideanNorm, euclideanNormSq]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [polyRadiusSq, map_mul, map_pow, map_add, map_sum, eval_C, eval_X, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Complex.coe_algebraMap]
  push_cast
  ring

/-! ## The Fubini step -/

/-- **The Fubini step of the branching**: if `h ⊥ h'` in `L²(S^{n−1})`, `h`, `h'` homogeneous, then
`F^{(s)}_{m,j} h ⊥ F^{(s')}_{m,j'} h'` in `L²(S^n)`, `m = n + 1`, for all `j`, `j'`, `s`, `s'`. -/
theorem cpolySphereInner_harmonicEmbeddingFactor_mul_rename {n j j' s s' : ℕ} (hn : 0 < n)
    {h h' : MvPolynomial (Fin n) ℂ} (hh : h.IsHomogeneous j) (hh' : h'.IsHomogeneous j')
    (h0 : cpolySphereInner h h' = 0) :
    cpolySphereInner (harmonicEmbeddingFactor ℂ n j s * rename Fin.castSucc h)
      (harmonicEmbeddingFactor ℂ n j' s' * rename Fin.castSucc h') = 0 := by
  have hP := (isHomogeneous_harmonicEmbeddingFactor (𝕜 := ℂ) n j s).mul (hh.rename_isHomogeneous (f := Fin.castSucc))
  have hQ := (isHomogeneous_harmonicEmbeddingFactor (𝕜 := ℂ) n j' s').mul (hh'.rename_isHomogeneous (f := Fin.castSucc))
  rw [cpolySphereInner_eq_zero_iff_gaussian (by omega) hP hQ,
    ← (measurePreserving_lastSplit n).symm.integral_comp']
  set P := harmonicEmbeddingFactor ℂ n j s * rename Fin.castSucc h
  set Q := harmonicEmbeddingFactor ℂ n j' s' * rename Fin.castSucc h'
  set G : ℝ × EuclideanPoint n → ℂ := fun p =>
    gaussian ((lastSplit n).symm p) • (starRingEnd ℂ (cpolyFn P ((lastSplit n).symm p)) *
      cpolyFn Q ((lastSplit n).symm p)) with hGdef
  have hG : Integrable G := by
    have := integrable_gaussian_smul_cpolyFn (map (starRingEnd ℂ) P * Q)
    simp_rw [← conj_cpolyFn_mul] at this
    exact ((measurePreserving_lastSplit n).symm _).integrable_comp_emb
      (lastSplit n).symm.measurableEmbedding |>.2 this
  change ∫ p, G p = 0
  rw [Measure.volume_eq_prod, integral_prod G (by rwa [← Measure.volume_eq_prod])]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
  -- the inner integral: a radial weight against `h̄ h'`
  set g : ℝ → ℂ := fun r : ℝ => ((Real.exp (-t ^ 2 / 2) * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) *
    (starRingEnd ℂ (efEvalR n j s t (r ^ 2)) * efEvalR n j' s' t (r ^ 2)) with hg
  set f : EuclideanPoint n → ℂ := fun u => starRingEnd ℂ (cpolyFn h u) * cpolyFn h' u with hf
  have hinner : ∀ u, G (t, u) = g (euclideanNorm u) * f u := fun u => by
    simp only [hGdef, hg, hf, P, Q]
    rw [lastSplit_symm_apply, gaussian_snoc]
    simp only [cpolyFn_mul, cpolyFn_rename_castSucc_snoc, cpolyFn_harmonicEmbeddingFactor_snoc,
      map_mul, Complex.real_smul]
    rw [gaussian, ← sq_euclideanNorm]
    push_cast
    ring
  simp only [Pi.zero_apply]
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner),
    integral_radial_mul_homogeneous (N := n) hn g f (j + j') fun ω r _ => by
      simp only [hf]; rw [conj_cpolyFn_mul_smul hh hh' r _, Complex.real_smul]; push_cast; rfl]
  rw [show ∫ ω, f (euclideanSpaceEquiv n ω) ∂sphereMeasure n = 0 from h0, mul_zero]

/-- **The Fubini step in `L²` of the balls**: if `h ⊥ h'` in `L²(B_n)`, `h`, `h'` homogeneous,
then `F^{(s)}_{m,j} h ⊥ F^{(s')}_{m,j'} h'` in `L²(B_{n+1})`. -/
theorem cpolyBallInner_harmonicEmbeddingFactor_mul_rename {n j j' s s' : ℕ} (hn : 0 < n)
    {h h' : MvPolynomial (Fin n) ℂ} (hh : h.IsHomogeneous j) (hh' : h'.IsHomogeneous j')
    (h0 : cpolyBallInner h h' = 0) :
    cpolyBallInner (harmonicEmbeddingFactor ℂ n j s * rename Fin.castSucc h)
      (harmonicEmbeddingFactor ℂ n j' s' * rename Fin.castSucc h') = 0 := by
  rw [cpolyBallInner_eq_zero_iff (by omega)
    ((isHomogeneous_harmonicEmbeddingFactor (𝕜 := ℂ) n j s).mul (hh.rename_isHomogeneous (f := Fin.castSucc)))
    ((isHomogeneous_harmonicEmbeddingFactor (𝕜 := ℂ) n j' s').mul (hh'.rename_isHomogeneous (f := Fin.castSucc)))]
  exact cpolySphereInner_harmonicEmbeddingFactor_mul_rename hn hh hh'
    ((cpolyBallInner_eq_zero_iff hn hh hh').1 h0)

end ClassicalAnalysis
