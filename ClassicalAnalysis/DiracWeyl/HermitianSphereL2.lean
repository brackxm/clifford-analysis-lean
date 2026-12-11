/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianRealCoordinates
public import ClassicalAnalysis.SphericalHarmonics.Rotation

/-!
# Polynomials in `z`, `zᶜ` in `L²` of the sphere: the pairing, the circle action, Fubini over `ℂ × ℂⁿ`

The Clifford-free part of [BDeSL15, §3]; the orthogonality theorems themselves are in
`CliffordAnalysis/Hermitian/HarmonicL2Orthogonality.lean`, which uses the orthogonality of
spherical harmonics of different degrees (`Spherical/Orthogonality.lean`).

* `integral_radial_mul_homogeneous` — a homogeneous function against a complex radial weight,
  `∫ g(|x|) f(x) dx = (∫₀^∞ r^{N−1+k} g(r) dr) ∫_{S^{N−1}} f dσ`;
* `hzSphereInner` — `∫_{S^{2n−1}} P Q̄ dσ` for polynomials in `z`, `zᶜ`, through the real
  pairings (`hzSphereInner_eq`);
* `hzPhaseOrth` — the circle action `z ↦ e^{iθ} z`, a rotation of `ℝ^{2n}`;
* `hzSplit` — `ℂ^{m+1} = ℂ × ℂ^m`, `z ↦ (z_{m+1}, z̲)`, measure preserving on the real coordinates;
* `eval_embFactor` — `F^n_{a,b,c,d}` depends on `z̲` only through `|z̲|²`;
* `hzSphereInner_eq_zero_iff_gaussian`, `hzSphereInner_embFactor_mul_liftZ` — the sphere pairing
  through the Gaussian one, and the Fubini step of [BDeSL15, Proposition 1].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial Set

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## Radial weights -/

/-- **A homogeneous function against a complex radial weight**:
`∫ g(|x|) f(x) dx = (∫₀^∞ r^{N−1+k} g(r) dr) · ∫_{S^{N−1}} f dσ`, no integrability needed. -/
theorem integral_radial_mul_homogeneous {N : ℕ} (hN : 0 < N) (g : ℝ → ℂ)
    (f : EuclideanPoint N → ℂ) (k : ℕ) (hf : ∀ ω : unitSphere N, ∀ r : ℝ, 0 < r →
      f (r • euclideanSpaceEquiv N ω) = (r : ℂ) ^ k * f (euclideanSpaceEquiv N ω)) :
    ∫ x, g (euclideanNorm x) * f x =
      (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (N - 1 + k) * g r) *
        ∫ ω, f (euclideanSpaceEquiv N ω) ∂sphereMeasure N := by
  rw [integral_eq_integral_unitSphere_prod hN]
  have h : ∀ p : unitSphere N × Ioi (0 : ℝ),
      g (euclideanNorm (p.2.1 • euclideanSpaceEquiv N p.1)) *
          f (p.2.1 • euclideanSpaceEquiv N p.1) =
        (g p.2.1 * (p.2.1 : ℂ) ^ k) * f (euclideanSpaceEquiv N p.1) := by
    rintro ⟨ω, r, hr⟩
    have hr' : (0 : ℝ) < r := hr
    rw [← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul, mem_unitSphere_iff.1 ω.2,
      mul_one, Real.norm_eq_abs, abs_of_pos hr', map_smul, hf ω r hr', mul_assoc]
  simp only [h]
  rw [← integral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [integral_prod_mul (fun r : Ioi (0 : ℝ) => g r.1 * (r.1 : ℂ) ^ k)
    (fun ω : unitSphere N => f (euclideanSpaceEquiv N ω)),
    integral_volumeIoiPow (N - 1) fun r => g r * (r : ℂ) ^ k]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [Complex.real_smul]
  push_cast
  ring

/-! ## Polynomials in `z`, `zᶜ` on the sphere -/


/-- `∫_{S^{2n−1}} P Q̄ dσ`. -/
def hzSphereInner (P Q : HZPoly n) : ℂ :=
  ∫ ω, hzFn P (euclideanSpaceEquiv (n + n) ω) *
    starRingEnd ℂ (hzFn Q (euclideanSpaceEquiv (n + n) ω)) ∂sphereMeasure (n + n)

theorem continuous_hzFn_sphere (P : HZPoly n) :
    Continuous fun ω : unitSphere (n + n) => hzFn P (euclideanSpaceEquiv (n + n) ω) :=
  (continuous_hzFn P).comp ((euclideanSpaceEquiv (n + n)).continuous.comp continuous_subtype_val)

/-- `P Q̄` in real and imaginary parts: `(p + iq)(p' − iq') = (pp' + qq') + i(qp' − pq')`. -/
theorem hzFn_mul_conj (P Q : HZPoly n) (x : Fin (n + n) → ℝ) :
    hzFn P x * starRingEnd ℂ (hzFn Q x) =
      ((eval x (polyRe (hzReal n P)) * eval x (polyRe (hzReal n Q)) +
          eval x (polyIm (hzReal n P)) * eval x (polyIm (hzReal n Q)) : ℝ) : ℂ) +
        Complex.I * ((eval x (polyIm (hzReal n P)) * eval x (polyRe (hzReal n Q)) -
          eval x (polyRe (hzReal n P)) * eval x (polyIm (hzReal n Q)) : ℝ) : ℂ) := by
  rw [hzFn_eq_re_add_im, hzFn_eq_re_add_im]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The sphere pairing through the real pairings of the real and imaginary parts. -/
theorem hzSphereInner_eq (P Q : HZPoly n) :
    hzSphereInner P Q =
      ((∫ ω, scalarSphereRestrict (n + n) (polyRe (hzReal n P)) ω *
            scalarSphereRestrict (n + n) (polyRe (hzReal n Q)) ω ∂sphereMeasure (n + n)) +
        (∫ ω, scalarSphereRestrict (n + n) (polyIm (hzReal n P)) ω *
            scalarSphereRestrict (n + n) (polyIm (hzReal n Q)) ω ∂sphereMeasure (n + n)) : ℝ) +
      Complex.I * ((∫ ω, scalarSphereRestrict (n + n) (polyIm (hzReal n P)) ω *
            scalarSphereRestrict (n + n) (polyRe (hzReal n Q)) ω ∂sphereMeasure (n + n)) -
        (∫ ω, scalarSphereRestrict (n + n) (polyRe (hzReal n P)) ω *
            scalarSphereRestrict (n + n) (polyIm (hzReal n Q)) ω ∂sphereMeasure (n + n)) : ℝ) := by
  have hc : ∀ p q : MvPolynomial (Fin (n + n)) ℝ, Integrable (fun ω : unitSphere (n + n) =>
      scalarSphereRestrict (n + n) p ω * scalarSphereRestrict (n + n) q ω) (sphereMeasure (n + n)) :=
    fun p q => integrable_sphereMeasure_of_continuous
      ((continuous_scalarSphereRestrict p).mul (continuous_scalarSphereRestrict q))
  rw [← integral_add (hc _ _) (hc _ _), ← integral_sub (hc _ _) (hc _ _),
    ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add (((hc _ _).add (hc _ _)).ofReal) ((((hc _ _).sub (hc _ _)).ofReal).const_mul _),
    hzSphereInner]
  simp only [hzFn_mul_conj, scalarSphereRestrict_apply]

/-! ## The circle action -/

/-- The matrix of `z ↦ e^{iθ} z` on `ℝ^{2n}`. -/
def hzPhaseMat (θ : ℝ) : Fin (n + n) → Fin (n + n) → ℝ :=
  Fin.addCases
    (fun j => Fin.addCases (fun k => if j = k then Real.cos θ else 0)
      (fun k => if j = k then -Real.sin θ else 0))
    (fun j => Fin.addCases (fun k => if j = k then Real.sin θ else 0)
      (fun k => if j = k then Real.cos θ else 0))

private theorem sum_ite_mul_ite {α : Type*} [Fintype α] [DecidableEq α] (j k : α) (a b : ℝ) :
    ∑ i, (if j = i then a else 0) * (if k = i then b else 0) = if j = k then a * b else 0 := by
  by_cases h : j = k
  · subst h; simp [Finset.sum_ite_eq]
  · rw [ite_eq_right_iff.2 fun h' => absurd h' h]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hj : j = i
    · subst hj; simp [Ne.symm h]
    · simp [hj]

theorem hzPhaseMat_mem (θ : ℝ) :
    Matrix.of (hzPhaseMat (n := n) θ) ∈ Matrix.orthogonalGroup (Fin (n + n)) ℝ := by
  rw [of_mem_orthogonalGroup_iff]
  intro j k
  induction j using Fin.addCases with
  | left j =>
    induction k using Fin.addCases with
    | left k =>
      simp only [hzPhaseMat, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_add,
        sum_ite_mul_ite, CliffordGens.castAdd_eq_castAdd_iff]
      split_ifs <;> nlinarith [Real.sin_sq_add_cos_sq θ]
    | right k =>
      simp only [hzPhaseMat, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_add,
        sum_ite_mul_ite, CliffordGens.castAdd_ne_natAdd j k, ↓reduceIte]
      split_ifs <;> ring
  | right j =>
    induction k using Fin.addCases with
    | left k =>
      simp only [hzPhaseMat, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_add,
        sum_ite_mul_ite, CliffordGens.natAdd_ne_castAdd j k, ↓reduceIte]
      split_ifs <;> ring
    | right k =>
      simp only [hzPhaseMat, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_add,
        sum_ite_mul_ite, Fin.natAdd_inj]
      split_ifs <;> nlinarith [Real.sin_sq_add_cos_sq θ]

/-- `z ↦ e^{iθ} z` as an element of `O(2n)`. -/
def hzPhaseOrth (θ : ℝ) : Matrix.orthogonalGroup (Fin (n + n)) ℝ := ⟨_, hzPhaseMat_mem θ⟩

theorem linearSubstMap_hzPhaseOrth (θ : ℝ) (y : EuclideanPoint (n + n)) :
    linearSubstMap (orthogonalMatrix (hzPhaseOrth θ)) y = hzPhase θ y := by
  funext i
  rw [linearSubstMap_apply]
  induction i using Fin.addCases with
  | left j =>
    simp only [orthogonalMatrix, hzPhaseOrth, Matrix.of_apply, hzPhaseMat, hzPhase,
      Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_add, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  | right j =>
    simp only [orthogonalMatrix, hzPhaseOrth, Matrix.of_apply, hzPhaseMat, hzPhase,
      Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_add, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ## Splitting `ℂ^{k+1} = ℂ × ℂ^k` -/

/-- `ℝ^{2N} ≅ (ℝ × ℝ)^N`, `x ↦ ((xⱼ, x_{N+j}))ⱼ`. -/
def hzPairEquiv (N : ℕ) : EuclideanPoint (N + N) ≃ᵐ (Fin N → ℝ × ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm)

theorem measurePreserving_hzPairEquiv (N : ℕ) : MeasurePreserving (hzPairEquiv N) :=
  ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm _).trans
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)).trans
      ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm _))

private theorem hzPairEquiv_apply (N : ℕ) (x : EuclideanPoint (N + N)) (j : Fin N) :
    hzPairEquiv N x j = (x (Fin.castAdd N j), x (Fin.natAdd N j)) := by
  simp [hzPairEquiv, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
    MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
    MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, -Fin.natAdd_eq_addNat]

private theorem hzX_eq_hzPairEquiv (N : ℕ) (x : EuclideanPoint (N + N)) (j : Fin N) :
    hzX x j = ⟨(hzPairEquiv N x j).1, (hzPairEquiv N x j).2⟩ := by
  rw [hzPairEquiv_apply]; rfl

/-- **`ℂ^{k+1} = ℂ × ℂ^k`** on the real coordinates, `z ↦ (z_{k+1}, z̲)`. -/
def hzSplit (k : ℕ) : EuclideanPoint ((k + 1) + (k + 1)) ≃ᵐ (ℝ × ℝ) × EuclideanPoint (k + k) :=
  (hzPairEquiv (k + 1)).trans ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ × ℝ) (Fin.last k)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (hzPairEquiv k).symm))

theorem measurePreserving_hzSplit (k : ℕ) : MeasurePreserving (hzSplit k) :=
  (measurePreserving_hzPairEquiv (k + 1)).trans
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ × ℝ) (Fin.last k)).trans
      ((MeasurePreserving.id volume).prod ((measurePreserving_hzPairEquiv k).symm _)))

private theorem hzPairEquiv_hzSplit_symm (k : ℕ) (w : ℝ × ℝ) (u : EuclideanPoint (k + k)) :
    hzPairEquiv (k + 1) ((hzSplit k).symm (w, u)) = Fin.snoc (hzPairEquiv k u) w := by
  show hzPairEquiv (k + 1) ((hzPairEquiv (k + 1)).symm
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ × ℝ) (Fin.last k)).symm (w, hzPairEquiv k u))) = _
  rw [MeasurableEquiv.apply_symm_apply]
  simp [MeasurableEquiv.piFinSuccAbove]

/-- The point of `ℂ^{k+1}` of `(w, u)`: `z̲ = z(u)`, `z_{k+1} = w₁ + i w₂`. -/
theorem hzX_hzSplit_symm (k : ℕ) (w : ℝ × ℝ) (u : EuclideanPoint (k + k)) :
    hzX ((hzSplit k).symm (w, u)) = Fin.snoc (hzX u) (⟨w.1, w.2⟩ : ℂ) := by
  funext j
  rw [hzX_eq_hzPairEquiv, hzPairEquiv_hzSplit_symm]
  induction j using Fin.lastCases with
  | last => simp
  | cast j => simp [hzX_eq_hzPairEquiv]

theorem euclideanNormSq_eq_sum_normSq {N : ℕ} (x : EuclideanPoint (N + N)) :
    euclideanNormSq x = ∑ j, Complex.normSq (hzX x j) := by
  rw [euclideanNormSq, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [hzX, Complex.normSq_mk, sq]

theorem gaussian_hzSplit_symm (k : ℕ) (w : ℝ × ℝ) (u : EuclideanPoint (k + k)) :
    gaussian ((hzSplit k).symm (w, u)) = Real.exp (-(w.1 ^ 2 + w.2 ^ 2) / 2) * gaussian u := by
  rw [gaussian, gaussian, ← Real.exp_add, euclideanNormSq_eq_sum_normSq, hzX_hzSplit_symm,
    Fin.sum_univ_castSucc, euclideanNormSq_eq_sum_normSq]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Complex.normSq_mk]
  ring_nf

/-- `hzPt` of the restricted point, read through `liftZ`. -/
private theorem hzPt_comp_hckRestrictIdx (k : ℕ) (z : Fin (k + 1) → ℂ) :
    hzPt z ∘ hckRestrictIdx k = hzPt (fun j => z j.castSucc) := by
  funext i
  induction i using Fin.addCases with
  | left j => simp [hckRestrictIdx_castAdd, hzPt_castAdd]
  | right j => simp [hckRestrictIdx_natAdd, hzPt_natAdd, -Fin.natAdd_eq_addNat]

theorem hzFn_liftZ_hzSplit_symm (k : ℕ) (Q : HZPoly k) (w : ℝ × ℝ) (u : EuclideanPoint (k + k)) :
    hzFn (liftZ k Q) ((hzSplit k).symm (w, u)) = hzFn Q u := by
  rw [hzFn, liftZ, eval_rename, hzPt_comp_hckRestrictIdx, hzX_hzSplit_symm, hzFn]
  simp

/-- `F^n_{a,b,c,d}` at a point, through `s = |z̲|²` and `w = z_n`. -/
def efEval (k a b c d : ℕ) (s : ℝ) (w : ℂ) : ℂ :=
  if c ≤ a ∧ d ≤ b then
    ∑ i ∈ Finset.range (a - c + 1), efCoef k c d (a - c) (b - d) i *
      (if i ≤ a - c ∧ i ≤ b - d then
        (s : ℂ) ^ i * w ^ (a - c - i) * starRingEnd ℂ w ^ (b - d - i) else 0)
  else 0

/-- **`F^n_{a,b,c,d}` depends on `z̲` only through `|z̲|²`.** -/
theorem eval_embFactor (k a b c d : ℕ) (z : Fin (k + 1) → ℂ) :
    eval (hzPt z) (embFactor k a b c d) =
      efEval k a b c d (∑ j : Fin k, Complex.normSq (z j.castSucc)) (z (Fin.last k)) := by
  rw [embFactor, efEval]
  split_ifs with h
  · rw [embF, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, efMon]
    split_ifs with hi
    · simp only [eval_mul, eval_pow, eval_X, eval_zlNormSq, zLastVar, zcLastVar, hzPt_castAdd,
        hzPt_natAdd]
    · simp
  · simp

theorem hzFn_embFactor_hzSplit_symm (k a b c d : ℕ) (w : ℝ × ℝ) (u : EuclideanPoint (k + k)) :
    hzFn (embFactor k a b c d) ((hzSplit k).symm (w, u)) =
      efEval k a b c d (euclideanNorm u ^ 2) ⟨w.1, w.2⟩ := by
  rw [hzFn, eval_embFactor, hzX_hzSplit_symm, sq_euclideanNorm, euclideanNormSq_eq_sum_normSq]
  simp

/-! ## Gaussian and sphere integrals -/

theorem hzFn_mul_conj_smul {a b c d : ℕ} {P Q : HZPoly n} (hP : P ∈ hzBihom n a b)
    (hQ : Q ∈ hzBihom n c d) (r : ℝ) (x : EuclideanPoint (n + n)) :
    hzFn P (r • x) * starRingEnd ℂ (hzFn Q (r • x)) =
      r ^ (a + b + (c + d)) • (hzFn P x * starRingEnd ℂ (hzFn Q x)) := by
  rw [hzFn_smul hP, hzFn_smul hQ, map_mul, map_pow, Complex.conj_ofReal, Complex.real_smul]
  push_cast
  ring

theorem integrable_gaussian_hzFn_mul_conj (P Q : HZPoly n) :
    Integrable fun x : EuclideanPoint (n + n) =>
      gaussian x • (hzFn P x * starRingEnd ℂ (hzFn Q x)) := by
  have h1 := (integrable_eval_mul_gaussian (polyRe (hzReal n P) * polyRe (hzReal n Q) +
    polyIm (hzReal n P) * polyIm (hzReal n Q))).ofReal (𝕜 := ℂ)
  have h2 := ((integrable_eval_mul_gaussian (polyIm (hzReal n P) * polyRe (hzReal n Q) -
    polyRe (hzReal n P) * polyIm (hzReal n Q))).ofReal (𝕜 := ℂ)).const_mul Complex.I
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, hzFn_mul_conj, eval_add, eval_mul, eval_sub, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

/-- **The Gaussian integral is a positive multiple of the sphere integral.** -/
theorem integral_gaussian_hzFn_mul_conj {a b c d : ℕ} {P Q : HZPoly n} (hn : 0 < n)
    (hP : P ∈ hzBihom n a b) (hQ : Q ∈ hzBihom n c d) :
    ∫ x : EuclideanPoint (n + n), gaussian x • (hzFn P x * starRingEnd ℂ (hzFn Q x)) =
      (2 ^ ((((n + n : ℕ) : ℝ) + (a + b + (c + d) : ℕ)) / 2 - 1) *
        Real.Gamma ((((n + n : ℕ) : ℝ) + (a + b + (c + d) : ℕ)) / 2)) • hzSphereInner P Q :=
  integral_gaussian_smul_homogeneous (by omega) _ _ fun ω r _ => hzFn_mul_conj_smul hP hQ r _

private theorem hzSphereInner_eq_zero_iff_gaussian {a b c d : ℕ} {P Q : HZPoly n} (hn : 0 < n)
    (hP : P ∈ hzBihom n a b) (hQ : Q ∈ hzBihom n c d) :
    hzSphereInner P Q = 0 ↔
      ∫ x : EuclideanPoint (n + n), gaussian x • (hzFn P x * starRingEnd ℂ (hzFn Q x)) = 0 := by
  rw [integral_gaussian_hzFn_mul_conj hn hP hQ, smul_eq_zero, or_iff_right]
  exact (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity))).ne'

/-! ## The Gel'fand–Tsetlin polynomials -/

/-- The Fubini step: if `h ⊥ h'` on the sphere of `ℂ^k`, then `F h ⊥ F' h'` on the sphere of
`ℂ^{k+1}` for any embedding factors `F`, `F'`. -/
theorem hzSphereInner_embFactor_mul_liftZ {k a b c d a' b' c' d' : ℕ} (hk : 0 < k)
    {h h' : HZPoly k} (hh : h ∈ hzBihom k c d) (hh' : h' ∈ hzBihom k c' d')
    (hP : embFactor k a b c d * liftZ k h ∈ hzBihom (k + 1) a b)
    (hQ : embFactor k a' b' c' d' * liftZ k h' ∈ hzBihom (k + 1) a' b')
    (h0 : hzSphereInner h h' = 0) :
    hzSphereInner (embFactor k a b c d * liftZ k h) (embFactor k a' b' c' d' * liftZ k h') = 0 := by
  rw [hzSphereInner_eq_zero_iff_gaussian (by omega) hP hQ,
    ← (measurePreserving_hzSplit k).symm.integral_comp' ]
  set G : (ℝ × ℝ) × EuclideanPoint (k + k) → ℂ := fun p =>
    gaussian ((hzSplit k).symm p) • (hzFn (embFactor k a b c d * liftZ k h) ((hzSplit k).symm p) *
      starRingEnd ℂ (hzFn (embFactor k a' b' c' d' * liftZ k h') ((hzSplit k).symm p)))
  have hG : Integrable G := by
    have := integrable_gaussian_hzFn_mul_conj (embFactor k a b c d * liftZ k h)
      (embFactor k a' b' c' d' * liftZ k h')
    exact ((measurePreserving_hzSplit k).symm _).integrable_comp_emb
      (hzSplit k).symm.measurableEmbedding |>.2 this
  change ∫ p, G p = 0
  rw [Measure.volume_eq_prod, integral_prod G (by rwa [← Measure.volume_eq_prod])]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w => ?_)
  -- the inner integral: a radial weight against `h h̄'`
  set g : ℝ → ℂ := fun r : ℝ => ((Real.exp (-(w.1 ^ 2 + w.2 ^ 2) / 2) * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) *
    (efEval k a b c d (r ^ 2) ⟨w.1, w.2⟩ * starRingEnd ℂ (efEval k a' b' c' d' (r ^ 2) ⟨w.1, w.2⟩))
    with hg
  set f : EuclideanPoint (k + k) → ℂ := fun u => hzFn h u * starRingEnd ℂ (hzFn h' u) with hf
  have hinner : ∀ u, G (w, u) = g (euclideanNorm u) * f u := fun u => by
    simp only [G, hg, hf]
    rw [gaussian_hzSplit_symm]
    simp only [hzFn_mul, hzFn_liftZ_hzSplit_symm, hzFn_embFactor_hzSplit_symm, map_mul,
      Complex.real_smul]
    rw [gaussian, ← sq_euclideanNorm]
    push_cast
    ring
  simp only [Pi.zero_apply]
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner),
    integral_radial_mul_homogeneous (N := k + k) (by omega) g f (c + d + (c' + d'))
      fun ω r _ => by
        simp only [hf]; rw [hzFn_mul_conj_smul hh hh' r _, Complex.real_smul]; push_cast; rfl]
  rw [show ∫ ω, f (euclideanSpaceEquiv (k + k) ω) ∂sphereMeasure (k + k) = 0 from h0, mul_zero]

end ClassicalAnalysis
