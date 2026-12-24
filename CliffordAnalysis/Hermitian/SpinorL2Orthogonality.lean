/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianGaussianPairing
public import CliffordAnalysis.Hermitian.HarmonicL2Orthogonality
public import CliffordAnalysis.Hermitian.SpinorGelfandTsetlinModel
public import CliffordAnalysis.Hermitian.PolynomialFischer

/-!
# The spinor-valued Gel'fand–Tsetlin polynomials `g^ν_μ` are orthogonal in `L²` of the sphere

[BDeSL15, §4, Proposition 7], the orthogonality: for `A`-valued polynomials, `A` with a basis whose
form `(x, y)_b = ∑ᵢ x̄ᵢ yᵢ` makes the generators `Gₐ` skew (in the model `ℂ_{2n}`, `(x, y)_b = [x†y]₀`,
the `h`-inner product), the `g^ν_μ` of different patterns with the same top are orthogonal for the
sphere pairing `⟨P, Q⟩_σ = ∫_{S^{2n−1}} (P, Q)_b dσ` (`hSphereForm`).

* `hzListOp` — the words in `z`, `z†`; `hSphereForm_hzListOp_eq_zero` — for `h`-monogenic `N`,
  `N'` with `⟨N, N'⟩_σ = 0`, every `⟨N, w N'⟩_σ` vanishes: `⟨N, z N'⟩` and `⟨N, z† N'⟩` by Gaussian
  integration by parts (`hGaussForm_hz`), `⟨z N, z N'⟩` and `⟨z† N, z† N'⟩` through
  `∂_z z = β + E_z` on `N'`, the longer words by `z² = 0` and `z z† z = |z|² z`, `|z|² = 1` on the
  sphere;
* `hGaussForm_hzMulOp_hLift_eq_zero` — **the Fubini step**: `F h ⊥ F' h'` on the sphere of
  `ℂ^{m+1}` for embedding factors `F`, `F'` when `h ⊥ h'` on the sphere of `ℂ^m`, through the Gaussian
  over `ℂ × ℂ^m` and the radial weights in `z̲`;
* `hSphereForm_spB_eq_zero` — **the orthogonality of the `g^ν_μ`**, by induction on `n` through
  the branching (13): the summands of `X^{n,r,s}_{a,b,c,d} M^{n−1,s}_{c,d}` (`brOp`) are `F` times
  lifts of `M`, `z̲𝔣_n†M`, `z̲z̲†M`, `z̲†z̲M`, `𝔣_n†M`, `z̲†M`, …, orthogonal across different
  `M ⊥ M'` (different bidegrees: harmonic components; different spinor degrees: `β` is
  self-adjoint; the same: induction).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial TensorProduct Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)

/-! ## Words in `z`, `z†` -/

section Words

variable {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- The word `w₁ ⋯ wₗ` in `z` (`true`) and `z†` (`false`). -/
def hzListOp : List Bool → Module.End ℂ (HPoly A n)
  | [] => 1
  | true :: w => (hPolyDW 𝔊).hz * hzListOp w
  | false :: w => (hPolyDW 𝔊).hzDagger * hzListOp w

@[simp] theorem hzListOp_nil : hzListOp 𝔊 [] = 1 := rfl

private theorem hzListOp_true (w : List Bool) : hzListOp 𝔊 (true :: w) = (hPolyDW 𝔊).hz * hzListOp 𝔊 w :=
  rfl

private theorem hzListOp_false (w : List Bool) :
    hzListOp 𝔊 (false :: w) = (hPolyDW 𝔊).hzDagger * hzListOp 𝔊 w := rfl

theorem hzListOp_append (u w : List Bool) :
    hzListOp 𝔊 (u ++ w) = hzListOp 𝔊 u * hzListOp 𝔊 w := by
  induction u with
  | nil => simp
  | cons t u ih => cases t <;> simp [hzListOp_true, hzListOp_false, ih, mul_assoc]

/-- The words keep the bihomogeneous polynomials. -/
theorem hzListOp_mem_hPolyHom {c d : ℕ} {X : HPoly A n} (hX : X ∈ hPolyHom A n c d) :
    ∀ w : List Bool, ∃ c' d' : ℕ, hzListOp 𝔊 w X ∈ hPolyHom A n c' d'
  | [] => ⟨c, d, hX⟩
  | true :: w => by
    obtain ⟨c', d', h⟩ := hzListOp_mem_hPolyHom hX w
    exact ⟨c' + 1, d', by rw [hzListOp_true, mul_apply_eq_comp]; push_cast; exact hz_mem_hPolyHom 𝔊 h⟩
  | false :: w => by
    obtain ⟨c', d', h⟩ := hzListOp_mem_hPolyHom hX w
    exact ⟨c', d' + 1, by
      rw [hzListOp_false, mul_apply_eq_comp]; push_cast; exact hzDagger_mem_hPolyHom 𝔊 h⟩

/-- A left multiplication anticommuting with the `𝔣ⱼ`, `𝔣ⱼ†` anticommutes with the words, up to
the sign `(−1)^{length}`. -/
theorem coefOp_hzListOp_of_anticomm {a : A} (ha : ∀ j, a * 𝔊.witt j = -(𝔊.witt j * a))
    (had : ∀ j, a * 𝔊.wittDagger j = -(𝔊.wittDagger j * a)) :
    ∀ (w : List Bool) (X : HPoly A n),
      coefOp a (hzListOp 𝔊 w X) = (-1 : ℂ) ^ w.length • hzListOp 𝔊 w (coefOp a X)
  | [], X => by simp
  | t :: w, X => by
    have hz : coefOp a * (hPolyDW 𝔊).hz = -((hPolyDW 𝔊).hz * coefOp a) := by
      rw [DiracWeylSystem.hz]
      exact hck_anticomm_sum _ _ _ _ (fun j => by
          rw [hPolyDW_witt, ← coefOp_mul, ha j, coefOp_neg, coefOp_mul])
        (fun j => by rw [zCoord_hPolyDW]; exact coefOp_commute_polyOp _ _)
    have hzd : coefOp a * (hPolyDW 𝔊).hzDagger = -((hPolyDW 𝔊).hzDagger * coefOp a) := by
      rw [DiracWeylSystem.hzDagger]
      exact hck_anticomm_sum _ _ _ _ (fun j => by
          rw [hPolyDW_wittDagger, ← coefOp_mul, had j, coefOp_neg, coefOp_mul])
        (fun j => by rw [zcCoord_hPolyDW]; exact coefOp_commute_polyOp _ _)
    have ih := coefOp_hzListOp_of_anticomm ha had w X
    cases t
    · rw [hzListOp_false, mul_apply_eq_comp, ← mul_apply_eq_comp (coefOp a), hzd,
        LinearMap.neg_apply, mul_apply_eq_comp, ih, map_smul, List.length_cons, pow_succ]
      rw [mul_apply_eq_comp]; module
    · rw [hzListOp_true, mul_apply_eq_comp, ← mul_apply_eq_comp (coefOp a), hz,
        LinearMap.neg_apply, mul_apply_eq_comp, ih, map_smul, List.length_cons, pow_succ]
      rw [mul_apply_eq_comp]; module

end Words

/-! ## The sphere pairing of `h`-monogenics and words -/

section Core

variable {n : ℕ} (𝔊 : CliffordGens A (n + n))
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

/-- The dual word: `⟨w X, Y⟩ = ⟨X, w* Y⟩`, `w*` reversed with `z ↔ z†`. -/
theorem hPolyForm_hzListOp (L : HZPoly n →ₗ[ℂ] ℂ) :
    ∀ (w : List Bool) (X Y : HPoly A n),
      hPolyForm b (hzConjForm L) (hzListOp 𝔊 w X) Y =
        hPolyForm b (hzConjForm L) X (hzListOp 𝔊 (w.reverse.map not) Y)
  | [], X, Y => by simp
  | true :: w, X, Y => by
    rw [hzListOp_true, mul_apply_eq_comp, hPolyForm_hz b 𝔊 hG, hPolyForm_hzListOp L w,
      List.reverse_cons, List.map_append, hzListOp_append]
    rfl
  | false :: w, X, Y => by
    rw [hzListOp_false, mul_apply_eq_comp, hPolyForm_hzDagger b 𝔊 hG, hPolyForm_hzListOp L w,
      List.reverse_cons, List.map_append, hzListOp_append]
    rfl

variable {𝔊}

omit hG in
theorem hDirac_hz_apply {c d : ℕ} {σ : ℂ} {N : HPoly A n} (hN : N ∈ hPolyHom A n c d)
    (hD : (hPolyDW 𝔊).hDirac N = 0) (hβ : (hPolyDW 𝔊).spinEuler N = σ • N) :
    (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz N) = (σ + c) • N := by
  have h := LinearMap.congr_fun (hPolyDW 𝔊).hz_mul_hDirac_add N
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hD, map_zero, zero_add] at h
  rw [h, hβ, hEuler_hPolyDW_of_mem 𝔊 hN, add_smul, Int.cast_natCast]

omit hG in
theorem hDiracDagger_hzDagger_apply {c d : ℕ} {σ : ℂ} {N : HPoly A n} (hN : N ∈ hPolyHom A n c d)
    (hD : (hPolyDW 𝔊).hDiracDagger N = 0) (hβ : (hPolyDW 𝔊).spinEuler N = σ • N) :
    (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger N) = ((n : ℂ) - σ + d) • N := by
  have h := LinearMap.congr_fun (hPolyDW 𝔊).hzDagger_mul_hDiracDagger_add N
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hD, map_zero, zero_add, LinearMap.sub_apply,
    hβ] at h
  rw [h, hEulerDagger_hPolyDW_of_mem 𝔊 hN]
  have : ((n : Module.End ℂ (HPoly A n)) : Module.End ℂ (HPoly A n)) N = (n : ℂ) • N := by
    simp [Nat.cast_smul_eq_nsmul]
  rw [this, add_smul, sub_smul, Int.cast_natCast]

variable (𝔊)

omit hG in
theorem hz_mul_hzDagger_mul_hz :
    (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz =
      (hPolyDW 𝔊).hNormSq * (hPolyDW 𝔊).hz := by
  rw [← (hPolyDW 𝔊).hz_mul_hzDagger_add, add_mul, mul_assoc (hPolyDW 𝔊).hzDagger,
    (hPolyDW 𝔊).hz_mul_hz, mul_zero, add_zero]

omit hG in
theorem hzDagger_mul_hz_mul_hzDagger :
    (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger =
      (hPolyDW 𝔊).hNormSq * (hPolyDW 𝔊).hzDagger := by
  rw [← (hPolyDW 𝔊).hz_mul_hzDagger_add, add_mul, mul_assoc (hPolyDW 𝔊).hz,
    (hPolyDW 𝔊).hzDagger_mul_hzDagger, mul_zero, zero_add]

variable {𝔊}

/-- **The words against `h`-monogenics**: for `N`, `N'` `h`-monogenic of bidegrees `(c, d)`,
`(c', d')`, `N'` of spin-Euler eigenvalue `σ'`, with `⟨N, N'⟩_σ = 0`, every word `w` in `z`, `z†`
gives `⟨N, w N'⟩_σ = 0`. -/
theorem hSphereForm_hzListOp_eq_zero (hn : 0 < n) {c d c' d' : ℕ} {σ' : ℂ} {N N' : HPoly A n}
    (hN : N ∈ hPolyHom A n c d) (hND : (hPolyDW 𝔊).hDirac N = 0)
    (hNDd : (hPolyDW 𝔊).hDiracDagger N = 0)
    (hN' : N' ∈ hPolyHom A n c' d') (hN'D : (hPolyDW 𝔊).hDirac N' = 0)
    (hN'Dd : (hPolyDW 𝔊).hDiracDagger N' = 0) (hβ' : (hPolyDW 𝔊).spinEuler N' = σ' • N')
    (h0 : hSphereForm b N N' = 0) :
    ∀ w : List Bool, hSphereForm b N (hzListOp 𝔊 w N') = 0
  | [] => by simpa using h0
  | [true] => by
    rw [hzListOp_true, hzListOp_nil, mul_one]
    rw [← hGaussForm_eq_zero_iff b hn hN (c := c' + 1) (d := d') (by
      push_cast; exact hz_mem_hPolyHom 𝔊 hN'), hGaussForm_hz b 𝔊 hG, hND, hN'Dd, map_zero,
      LinearMap.zero_apply, map_zero]
    ring
  | [false] => by
    rw [hzListOp_false, hzListOp_nil, mul_one]
    rw [← hGaussForm_eq_zero_iff b hn hN (c := c') (d := d' + 1) (by
      push_cast; exact hzDagger_mem_hPolyHom 𝔊 hN'), hGaussForm_hzDagger b 𝔊 hG, hNDd, hN'D,
      map_zero, LinearMap.zero_apply, map_zero]
    ring
  | [true, false] => by
    rw [hzListOp_true, hzListOp_false, hzListOp_nil, mul_one, mul_apply_eq_comp,
      ← hPolyForm_hzDagger b 𝔊 hG]
    have hG0 : hGaussForm b N N' = 0 := (hGaussForm_eq_zero_iff b hn hN hN').2 h0
    rw [← hGaussForm_eq_zero_iff b hn (a := c) (b' := d + 1) (c := c') (d := d' + 1)
      (by push_cast; exact hzDagger_mem_hPolyHom 𝔊 hN)
      (by push_cast; exact hzDagger_mem_hPolyHom 𝔊 hN'),
      hPolyForm_hzDagger b 𝔊 hG, hGaussForm_hz b 𝔊 hG, hND, map_zero, LinearMap.zero_apply,
      hDiracDagger_hzDagger_apply hN' hN'Dd hβ', map_smul, hG0]
    ring
  | [false, true] => by
    rw [hzListOp_false, hzListOp_true, hzListOp_nil, mul_one, mul_apply_eq_comp,
      ← hPolyForm_hz b 𝔊 hG]
    have hG0 : hGaussForm b N N' = 0 := (hGaussForm_eq_zero_iff b hn hN hN').2 h0
    rw [← hGaussForm_eq_zero_iff b hn (a := c + 1) (b' := d) (c := c' + 1) (d := d')
      (by push_cast; exact hz_mem_hPolyHom 𝔊 hN)
      (by push_cast; exact hz_mem_hPolyHom 𝔊 hN'),
      hPolyForm_hz b 𝔊 hG, hGaussForm_hzDagger b 𝔊 hG, hNDd, map_zero, LinearMap.zero_apply,
      hDirac_hz_apply hN' hN'D hβ', map_smul, hG0]
    ring
  | true :: true :: w => by
    have e := LinearMap.congr_fun (hPolyDW 𝔊).hz_mul_hz (hzListOp 𝔊 w N')
    rw [mul_apply_eq_comp] at e
    simp only [hzListOp_true, mul_apply_eq_comp, e, LinearMap.zero_apply, map_zero]
  | false :: false :: w => by
    have e := LinearMap.congr_fun (hPolyDW 𝔊).hzDagger_mul_hzDagger (hzListOp 𝔊 w N')
    rw [mul_apply_eq_comp] at e
    simp only [hzListOp_false, mul_apply_eq_comp, e, LinearMap.zero_apply, map_zero]
  | true :: false :: false :: w => by
    have e := LinearMap.congr_fun (hPolyDW 𝔊).hzDagger_mul_hzDagger (hzListOp 𝔊 w N')
    rw [mul_apply_eq_comp] at e
    simp only [hzListOp_true, hzListOp_false, mul_apply_eq_comp, e, LinearMap.zero_apply, map_zero]
  | false :: true :: true :: w => by
    have e := LinearMap.congr_fun (hPolyDW 𝔊).hz_mul_hz (hzListOp 𝔊 w N')
    rw [mul_apply_eq_comp] at e
    simp only [hzListOp_true, hzListOp_false, mul_apply_eq_comp, e, LinearMap.zero_apply, map_zero]
  | true :: false :: true :: w => by
    have ih := hSphereForm_hzListOp_eq_zero hn hN hND hNDd hN' hN'D hN'Dd hβ' h0 (true :: w)
    have e := LinearMap.congr_fun (hz_mul_hzDagger_mul_hz 𝔊) (hzListOp 𝔊 w N')
    simp only [mul_apply_eq_comp] at e
    simp only [hzListOp_true, hzListOp_false, mul_apply_eq_comp] at ih ⊢
    rw [e, hNormSq_hPolyDW, hSphereForm_hzNormSqOp, ih]
  | false :: true :: false :: w => by
    have ih := hSphereForm_hzListOp_eq_zero hn hN hND hNDd hN' hN'D hN'Dd hβ' h0 (false :: w)
    have e := LinearMap.congr_fun (hzDagger_mul_hz_mul_hzDagger 𝔊) (hzListOp 𝔊 w N')
    simp only [mul_apply_eq_comp] at e
    simp only [hzListOp_true, hzListOp_false, mul_apply_eq_comp] at ih ⊢
    rw [e, hNormSq_hPolyDW, hSphereForm_hzNormSqOp, ih]

end Core

/-! ## The Fubini step -/

section Fubini

theorem integrable_gaussian_smul_hzFn {n : ℕ} (r : HZPoly n) :
    Integrable fun x : EuclideanPoint (n + n) => gaussian x • hzFn r x :=
  (integrable_gaussian_smul_eval (hzReal n r)).congr
    (Filter.Eventually.of_forall fun x => by simp only [eval_hzReal])

/-- **The scalar Fubini step**: for `R` homogeneous on `ℂ^m` with `∫_{S^{2m−1}} R dσ = 0`, the
Gaussian integral over `ℂ^{m+1}` of `F̄ F' R(z̲)` vanishes for embedding factors `F`, `F'`. -/
theorem hzGaussL_embFactor_liftZ_eq_zero {m : ℕ} (hm : 0 < m) (a b c d a' b' c' d' : ℕ)
    {R : HZPoly m} {D : ℕ}
    (hR : ∀ (r : ℝ) (x : EuclideanPoint (m + m)), hzFn R (r • x) = (r : ℂ) ^ D * hzFn R x)
    (h0 : hzSphereL m R = 0) :
    hzGaussL (m + 1)
      (hzConj (m + 1) (embFactor m a b c d) * embFactor m a' b' c' d' * liftZ m R) = 0 := by
  rw [hzGaussL_apply, ← (measurePreserving_hzSplit m).symm.integral_comp']
  set G : (ℝ × ℝ) × EuclideanPoint (m + m) → ℂ := fun p =>
    gaussian ((hzSplit m).symm p) • hzFn (hzConj (m + 1) (embFactor m a b c d) *
      embFactor m a' b' c' d' * liftZ m R) ((hzSplit m).symm p)
  have hG : Integrable G :=
    ((measurePreserving_hzSplit m).symm _).integrable_comp_emb
      (hzSplit m).symm.measurableEmbedding |>.2 (integrable_gaussian_smul_hzFn _)
  change ∫ p, G p = 0
  rw [Measure.volume_eq_prod, integral_prod G (by rwa [← Measure.volume_eq_prod])]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w => ?_)
  set g : ℝ → ℂ := fun r : ℝ =>
    ((Real.exp (-(w.1 ^ 2 + w.2 ^ 2) / 2) * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) *
      (starRingEnd ℂ (efEval m a b c d (r ^ 2) ⟨w.1, w.2⟩) * efEval m a' b' c' d' (r ^ 2) ⟨w.1, w.2⟩)
    with hg
  have hinner : ∀ u, G (w, u) = g (euclideanNorm u) * hzFn R u := fun u => by
    simp only [G, hg]
    rw [gaussian_hzSplit_symm]
    simp only [hzFn_mul, hzFn_hzConj, hzFn_liftZ_hzSplit_symm, hzFn_embFactor_hzSplit_symm,
      Complex.real_smul]
    rw [gaussian, ← sq_euclideanNorm]
    push_cast
    ring
  simp only [Pi.zero_apply]
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner),
    integral_radial_mul_homogeneous (N := m + m) (by omega) g (hzFn R) D fun ω r _ => hR r _]
  rw [show ∫ ω, hzFn R (euclideanSpaceEquiv (m + m) ω) ∂sphereMeasure (m + m) = 0 from h0, mul_zero]

theorem liftZ_hzConj {m : ℕ} (p : HZPoly m) : liftZ m (hzConj m p) = hzConj (m + 1) (liftZ m p) := by
  have h : (liftZ m).toRingHom.comp (hzConj m) = (hzConj (m + 1)).comp (liftZ m).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [liftZ]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hzConj_X, liftZ,
        rename_X]
      congr 1
      induction i using Fin.addCases with
      | left j => simp [hckRestrictIdx, hzSwap_castAdd, -Fin.natAdd_eq_addNat]
      | right j => simp [hckRestrictIdx, hzSwap_natAdd, -Fin.natAdd_eq_addNat]
  exact RingHom.congr_fun h p

omit [Fintype ι] in
theorem polyCoord_hLift {m : ℕ} (i : ι) (X : HPoly A m) :
    polyCoord b i (hLift A m X) = liftZ m (polyCoord b i X) := by
  induction X using TensorProduct.inductionOn with
  | tmul p x => rw [hLift_tmul, polyCoord_tmul, polyCoord_tmul, map_smul]
  | add X Y hX hY => simp only [map_add, hX, hY]

omit [Fintype ι] in
theorem polyCoord_hzMulOp {n : ℕ} (i : ι) (F : HZPoly n) (X : HPoly A n) :
    polyCoord b i (hzMulOp A F X) = F * polyCoord b i X := by
  rw [hzMulOp, polyCoord_polyOp, LinearMap.mulLeft_apply]

/-- **The Fubini step**: for bihomogeneous `X ⊥ Y` on the sphere of `ℂ^m`, `F X` and `F' Y` (lifted
to `ℂ^{m+1}`, `F`, `F'` embedding factors) are orthogonal for the Gaussian of `ℂ^{m+1}`. -/
theorem hGaussForm_hzMulOp_hLift_eq_zero {m : ℕ} (hm : 0 < m) {c d c' d' : ℕ} {X Y : HPoly A m}
    (hX : X ∈ hPolyHom A m c d) (hY : Y ∈ hPolyHom A m c' d') (h0 : hSphereForm b X Y = 0)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ) :
    hGaussForm b (hzMulOp A (embFactor m a₁ b₁ c₁ d₁) (hLift A m X))
      (hzMulOp A (embFactor m a₂ b₂ c₂ d₂) (hLift A m Y)) = 0 := by
  have e : hGaussForm b (hzMulOp A (embFactor m a₁ b₁ c₁ d₁) (hLift A m X))
      (hzMulOp A (embFactor m a₂ b₂ c₂ d₂) (hLift A m Y)) =
      hzGaussL (m + 1) (hzConj (m + 1) (embFactor m a₁ b₁ c₁ d₁) * embFactor m a₂ b₂ c₂ d₂ *
        liftZ m (∑ i, hzConj m (polyCoord b i X) * polyCoord b i Y)) := by
    rw [hPolyForm_apply, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polyCoord_hzMulOp, polyCoord_hzMulOp, polyCoord_hLift, polyCoord_hLift, hzConjForm_apply,
      map_mul (hzConj (m + 1)), map_mul (liftZ m), liftZ_hzConj]
    ring_nf
  rw [e]
  refine hzGaussL_embFactor_liftZ_eq_zero hm _ _ _ _ _ _ _ _ (D := c + d + (c' + d'))
    (fun r x => ?_) ?_
  · simp only [hzFn_sum, hzFn_mul, hzFn_hzConj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hzFn_smul (polyCoord_mem_hzBihom b hX i), hzFn_smul (polyCoord_mem_hzBihom b hY i), map_mul,
      map_pow, Complex.conj_ofReal]
    ring
  · rw [← h0, hPolyForm_apply, map_sum]
    rfl

/-- The lifts of `Y ∈ 𝒴` times embedding factors. -/
def embLiftSet {m : ℕ} (𝒴 : Set (HPoly A m)) : Set (HPoly A (m + 1)) :=
  {P | ∃ a b c d : ℕ, ∃ Y ∈ 𝒴, P = hzMulOp A (embFactor m a b c d) (hLift A m Y)}

/-- **The Fubini step on spans**: spans of embedding factors times lifts of mutually orthogonal
bihomogeneous families are Gaussian-orthogonal. -/
theorem hGaussForm_eq_zero_of_mem_span {m : ℕ} (hm : 0 < m) {𝒴 𝒴' : Set (HPoly A m)}
    (h𝒴 : ∀ Y ∈ 𝒴, ∃ c d : ℕ, Y ∈ hPolyHom A m c d) (h𝒴' : ∀ Y ∈ 𝒴', ∃ c d : ℕ, Y ∈ hPolyHom A m c d)
    (horth : ∀ Y ∈ 𝒴, ∀ Y' ∈ 𝒴', hSphereForm b Y Y' = 0) {P P' : HPoly A (m + 1)}
    (hP : P ∈ Submodule.span ℂ (embLiftSet 𝒴)) (hP' : P' ∈ Submodule.span ℂ (embLiftSet 𝒴')) :
    hGaussForm b P P' = 0 := by
  have h1 : ∀ P ∈ embLiftSet 𝒴, ∀ P' ∈ Submodule.span ℂ (embLiftSet 𝒴'), hGaussForm b P P' = 0 := by
    rintro P ⟨a₁, b₁, c₁, d₁, Y, hY, rfl⟩
    refine fun P' hP' => (Submodule.span_le (p := LinearMap.ker (hGaussForm b _))).2 ?_ hP'
    rintro P' ⟨a₂, b₂, c₂, d₂, Y', hY', rfl⟩
    obtain ⟨c, d, hc⟩ := h𝒴 Y hY
    obtain ⟨c', d', hc'⟩ := h𝒴' Y' hY'
    exact hGaussForm_hzMulOp_hLift_eq_zero b hm hc hc' (horth Y hY Y' hY') _ _ _ _ _ _ _ _
  exact (Submodule.span_le (p := LinearMap.ker ((hGaussForm b).flip P'))).2
    (fun P hPm => h1 P hPm P' hP') hP

end Fubini

/-! ## Bidegrees and spinor degrees -/

section Separation

variable {n : ℕ} {𝔊 : CliffordGens A (n + n)}

omit [Fintype ι] in
/-- **The components of an `h`-monogenic polynomial of bidegree `(c, d)` are harmonic.** -/
theorem polyCoord_mem_hzHarm {c d : ℕ} {N : HPoly A n} (hN : N ∈ hPolyHom A n c d)
    (hD : (hPolyDW 𝔊).hDirac N = 0) (hDd : (hPolyDW 𝔊).hDiracDagger N = 0) (i : ι) :
    polyCoord b i N ∈ hzHarm n c d := by
  refine ⟨polyCoord_mem_hzBihom b hN i, ?_⟩
  show polyCoord b i N ∈ LinearMap.ker (hzLapOp n)
  rw [LinearMap.mem_ker, ← polyCoord_polyOp, ← hLap_hPolyDW 𝔊,
    (hPolyDW 𝔊).hLap_of_hMonogenic hD hDd, map_zero]

/-- **`h`-monogenics of different bidegrees are orthogonal** on the sphere. -/
theorem hSphereForm_eq_zero_of_bidegree_ne {c d c' d' : ℕ} {N N' : HPoly A n}
    (hN : N ∈ hPolyHom A n c d) (hD : (hPolyDW 𝔊).hDirac N = 0)
    (hDd : (hPolyDW 𝔊).hDiracDagger N = 0) (hN' : N' ∈ hPolyHom A n c' d')
    (hD' : (hPolyDW 𝔊).hDirac N' = 0) (hDd' : (hPolyDW 𝔊).hDiracDagger N' = 0)
    (h : ¬(c = c' ∧ d = d')) : hSphereForm b N N' = 0 := by
  rw [hPolyForm_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hzConjForm_hzSphereL]
  exact hzSphereInner_eq_zero_of_ne (polyCoord_mem_hzHarm b hN' hD' hDd' i)
    (polyCoord_mem_hzHarm b hN hD hDd i) fun h' => h ⟨h'.1.symm, h'.2.symm⟩

/-- **Different spinor degrees are orthogonal**: `β` is self-adjoint. -/
theorem hSphereForm_eq_zero_of_spinEuler_ne
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {σ σ' : ℕ}
    {N N' : HPoly A n} (hβ : (hPolyDW 𝔊).spinEuler N = (σ : ℂ) • N)
    (hβ' : (hPolyDW 𝔊).spinEuler N' = (σ' : ℂ) • N') (h : σ ≠ σ') : hSphereForm b N N' = 0 := by
  have e := hPolyForm_spinEuler b 𝔊 hG (hzSphereL n) N N'
  rw [hβ, hβ', LinearMap.map_smulₛₗ₂, map_smul, Complex.conj_natCast, smul_eq_mul, smul_eq_mul] at e
  have hne : (σ : ℂ) - σ' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
  have : ((σ : ℂ) - σ') * hSphereForm b N N' = 0 := by rw [sub_mul, e, sub_self]
  exact (mul_eq_zero.1 this).resolve_left hne

end Separation

/-! ## The branching -/

section Branching

variable {k : ℕ} {𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))}

local notation "T𝔊" => DiracWeylSystem.restrictLast (hPolyDW 𝔊)

local notation "R𝔊" => hPolyDW (hckRestrictGens 𝔊)

omit [Fintype ι] in
theorem hLift_zCoord (j : Fin (k + 1)) (x : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).zCoord j x) = (T𝔊).zCoord j (hLift A (k + 1) x) := by
  rw [zCoord_hPolyDW, restrictLast_zCoord_hPolyDW]
  exact hLift_hzPolyOp (fun p => by rw [zVarMul_apply, map_mul, liftZ_X_castAdd]; rfl) x

omit [Fintype ι] in
theorem hLift_zcCoord (j : Fin (k + 1)) (x : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).zcCoord j x) = (T𝔊).zcCoord j (hLift A (k + 1) x) := by
  rw [zcCoord_hPolyDW, restrictLast_zcCoord_hPolyDW]
  exact hLift_hzPolyOp (fun p => by rw [zVarMul_apply, map_mul, liftZ_X_natAdd]; rfl) x

omit [Fintype ι] in
theorem hLift_hz (x : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).hz x) = (T𝔊).hz (hLift A (k + 1) x) := by
  simp only [DiracWeylSystem.hz, LinearMap.sum_apply, map_sum, mul_apply_eq_comp, hLift_zCoord,
    hLift_witt]

omit [Fintype ι] in
theorem hLift_hzDagger (x : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).hzDagger x) = (T𝔊).hzDagger (hLift A (k + 1) x) := by
  simp only [DiracWeylSystem.hzDagger, LinearMap.sum_apply, map_sum, mul_apply_eq_comp,
    hLift_zcCoord, hLift_wittDagger]

variable (𝔊) in
/-- The words in `z̲`, `z̲†` applied to `N` and to `𝔣_n† N`. -/
def brWordSet (N : HPoly A (k + 1)) : Set (HPoly A (k + 1)) :=
  {Y | ∃ w : List Bool, Y = hzListOp (hckRestrictGens 𝔊) w N ∨
    Y = hzListOp (hckRestrictGens 𝔊) w (coefOp (𝔊.wittDagger (Fin.last (k + 1))) N)}

omit [Fintype ι] in
/-- **The summands of `X^{n,r,s}_{a,b,c,d} M`**: embedding factors times lifts of `M`, `z̲𝔣_n†M`,
`z̲z̲†M`, `z̲†z̲M` (`s = r`), `𝔣_n†M`, `z̲†M`, `z̲†z̲𝔣_n†M`, `z̲z̲†𝔣_n†M` (`s = r − 1`). -/
theorem brOp_hLift_mem_span (r a b : ℕ) (x : Fin (a + 1) × Fin (b + 1) × Fin 2)
    (N : HPoly A (k + 1)) :
    brOp 𝔊 r a b x (hLift A (k + 1) N) ∈ Submodule.span ℂ (embLiftSet (brWordSet 𝔊 N)) := by
  have gen : ∀ a b c d (Y : HPoly A (k + 1)), Y ∈ brWordSet 𝔊 N →
      hzMulOp A (embFactor (k + 1) a b c d) (hLift A (k + 1) Y) ∈
        Submodule.span ℂ (embLiftSet (brWordSet 𝔊 N)) :=
    fun a b c d Y hY => Submodule.subset_span ⟨a, b, c, d, Y, hY, rfl⟩
  have hw : (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) (hLift A (k + 1) N) =
      hLift A (k + 1) (coefOp (𝔊.wittDagger (Fin.last (k + 1))) N) := by
    rw [hPolyDW_wittDagger, hLift_coefOp]
  unfold brOp
  split_ifs
  · rw [brX_apply, hw]
    simp only [← hLift_hz, ← hLift_hzDagger]
    refine add_mem (sub_mem (gen _ _ _ _ _ ⟨[], Or.inl (by simp)⟩)
      (Submodule.smul_mem _ _ (gen _ _ _ _ _ ⟨[true], Or.inr (by simp [hzListOp_true])⟩)))
      (Submodule.smul_mem _ _ (sub_mem
        (gen _ _ _ _ _ ⟨[true, false], Or.inl (by simp [hzListOp_true, hzListOp_false])⟩)
        (Submodule.smul_mem _ _
          (gen _ _ _ _ _ ⟨[false, true], Or.inl (by simp [hzListOp_true, hzListOp_false])⟩))))
  · rw [brXd_apply, hw]
    simp only [← hLift_hz, ← hLift_hzDagger]
    refine add_mem (sub_mem (gen _ _ _ _ _ ⟨[], Or.inr (by simp)⟩)
      (Submodule.smul_mem _ _ (gen _ _ _ _ _ ⟨[false], Or.inl (by simp [hzListOp_false])⟩)))
      (Submodule.smul_mem _ _ (sub_mem
        (gen _ _ _ _ _ ⟨[false, true], Or.inr (by simp [hzListOp_true, hzListOp_false])⟩)
        (Submodule.smul_mem _ _
          (gen _ _ _ _ _ ⟨[true, false], Or.inr (by simp [hzListOp_true, hzListOp_false])⟩))))

omit [Fintype ι] in
theorem brWordSet_mem_hPolyHom {c d : ℕ} {N : HPoly A (k + 1)} (hN : N ∈ hPolyHom A (k + 1) c d) :
    ∀ Y ∈ brWordSet 𝔊 N, ∃ c' d' : ℕ, Y ∈ hPolyHom A (k + 1) c' d' := by
  rintro Y ⟨w, rfl | rfl⟩
  · exact hzListOp_mem_hPolyHom _ hN w
  · exact hzListOp_mem_hPolyHom _ (coefOp_mem_hPolyHom _ hN) w

variable (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

theorem hckRestrictGens_skew :
    ∀ a x y, basisInner b ((hckRestrictGens 𝔊).G a * x) y =
      -basisInner b x ((hckRestrictGens 𝔊).G a * y) :=
  fun _ => hG _

omit hG in
theorem witt_last_anticomm_witt (j : Fin (k + 1)) :
    𝔊.witt (Fin.last (k + 1)) * (hckRestrictGens 𝔊).witt j =
      -((hckRestrictGens 𝔊).witt j * 𝔊.witt (Fin.last (k + 1))) := by
  rw [hckRestrictGens_witt]
  exact eq_neg_of_add_eq_zero_left (𝔊.witt_anticomm _ _)

omit hG in
theorem witt_last_anticomm_wittDagger (j : Fin (k + 1)) :
    𝔊.witt (Fin.last (k + 1)) * (hckRestrictGens 𝔊).wittDagger j =
      -((hckRestrictGens 𝔊).wittDagger j * 𝔊.witt (Fin.last (k + 1))) := by
  rw [hckRestrictGens_wittDagger]
  refine eq_neg_of_add_eq_zero_left ?_
  rw [𝔊.witt_mul_wittDagger_add]
  simp [(Fin.castSucc_lt_last j).ne']

/-- The words with `𝔣_n†` against words without: `⟨w 𝔣_n† N, w' N'⟩_σ = 0` for `𝔣_n N' = 0`. -/
theorem hSphereForm_brWord_dagger_eq_zero {N N' : HPoly A (k + 1)}
    (hw' : coefOp (𝔊.witt (Fin.last (k + 1))) N' = 0) (w w' : List Bool) :
    hSphereForm b (hzListOp (hckRestrictGens 𝔊) w (coefOp (𝔊.wittDagger (Fin.last (k + 1))) N))
      (hzListOp (hckRestrictGens 𝔊) w' N') = 0 := by
  rw [hPolyForm_hzListOp b _ (hckRestrictGens_skew b hG), ← mul_apply_eq_comp, ← hzListOp_append,
    hPolyForm_coefOp b _ (basisInner_wittDagger_mul b 𝔊 hG _),
    coefOp_hzListOp_of_anticomm _ (witt_last_anticomm_witt) (witt_last_anticomm_wittDagger), hw',
    map_zero, smul_zero, map_zero]

/-- **The words of `brWordSet` are orthogonal** for `h`-monogenic `N ⊥ N'` killed by `𝔣_n`. -/
theorem hSphereForm_brWordSet_eq_zero {c d c' d' s s' : ℕ} {N N' : HPoly A (k + 1)}
    (hN : N ∈ hMonSpin (hckRestrictGens 𝔊) c d (((k + 1 : ℕ) : ℤ) - s))
    (hN' : N' ∈ hMonSpin (hckRestrictGens 𝔊) c' d' (((k + 1 : ℕ) : ℤ) - s'))
    (hw : coefOp (𝔊.witt (Fin.last (k + 1))) N = 0)
    (hw' : coefOp (𝔊.witt (Fin.last (k + 1))) N' = 0) (h0 : hSphereForm b N N' = 0) :
    ∀ Y ∈ brWordSet 𝔊 N, ∀ Y' ∈ brWordSet 𝔊 N', hSphereForm b Y Y' = 0 := by
  obtain ⟨hH, hβ, hD, hDd⟩ := mem_hMonSpin_restrict_iff.1 hN
  obtain ⟨hH', hβ', hD', hDd'⟩ := mem_hMonSpin_restrict_iff.1 hN'
  have hG' := hckRestrictGens_skew b hG
  have hff : coefOp (𝔊.witt (Fin.last (k + 1))) (coefOp (𝔊.wittDagger (Fin.last (k + 1))) N') = N' := by
    rw [← mul_apply_eq_comp, ← coefOp_mul, witt_last_mul_wittDagger_last, sub_eq_add_neg, coefOp_add,
      coefOp_neg, coefOp_one, coefOp_mul]
    simp [mul_apply_eq_comp, hw']
  rintro Y ⟨w, rfl | rfl⟩ Y' ⟨w', rfl | rfl⟩
  · rw [hPolyForm_hzListOp b _ hG', ← mul_apply_eq_comp, ← hzListOp_append]
    exact hSphereForm_hzListOp_eq_zero b hG' (by omega) hH hD hDd hH' hD' hDd' hβ' h0 _
  · rw [hSphereForm_swap, hSphereForm_brWord_dagger_eq_zero b hG hw, map_zero]
  · exact hSphereForm_brWord_dagger_eq_zero b hG hw' w w'
  · rw [hPolyForm_hzListOp b _ hG', ← mul_apply_eq_comp, ← hzListOp_append,
      hPolyForm_coefOp b _ (basisInner_wittDagger_mul b 𝔊 hG _),
      coefOp_hzListOp_of_anticomm _ (witt_last_anticomm_witt) (witt_last_anticomm_wittDagger), hff,
      map_smul]
    rw [hSphereForm_hzListOp_eq_zero b hG' (by omega) hH hD hDd hH' hD' hDd' hβ' h0, smul_zero]

/-- **The summands of the branching (13) are orthogonal** ([BDeSL12, Theorem 2, p. 306]): for
`h`-monogenics `N`, `N'` of `ℂ^{n−1}` killed by `𝔣_n`, of bidegrees and spinor degrees `(c, d, s)`,
`(c', d', s')` with `(c, d, s) ≠ (c', d', s')`, the summands `X^{n,r,s}_{a,b,c,d} N`,
`X^{n,r,s'}_{a,b,c',d'} N'` (`brOp`, lifted) are orthogonal in `L²(S^{2n−1})`. -/
theorem hSphereForm_brOp_hLift_eq_zero {r a b₀ s s' : ℕ} {x x' : Fin (a + 1) × Fin (b₀ + 1) × Fin 2}
    {N N' : HPoly A (k + 1)}
    (hN : N ∈ hMonSpin (hckRestrictGens 𝔊) x.1 x.2.1 (((k + 1 : ℕ) : ℤ) - s))
    (hN' : N' ∈ hMonSpin (hckRestrictGens 𝔊) x'.1 x'.2.1 (((k + 1 : ℕ) : ℤ) - s'))
    (hw : coefOp (𝔊.witt (Fin.last (k + 1))) N = 0)
    (hw' : coefOp (𝔊.witt (Fin.last (k + 1))) N' = 0)
    (hne : ((x.1 : ℕ), (x.2.1 : ℕ), s) ≠ ((x'.1 : ℕ), (x'.2.1 : ℕ), s')) :
    hSphereForm b (brOp 𝔊 r a b₀ x (hLift A (k + 1) N)) (brOp 𝔊 r a b₀ x' (hLift A (k + 1) N')) = 0 := by
  obtain ⟨hH, hβ, hD, hDd⟩ := mem_hMonSpin_restrict_iff.1 hN
  obtain ⟨hH', hβ', hD', hDd'⟩ := mem_hMonSpin_restrict_iff.1 hN'
  have hG' := hckRestrictGens_skew b hG
  have hhom : ∀ {c d : ℕ} (y : Fin (a + 1) × Fin (b₀ + 1) × Fin 2) {M : HPoly A (k + 1)},
      M ∈ hPolyHom A (k + 1) c d → (y.1 : ℕ) = c → (y.2.1 : ℕ) = d →
      brOp 𝔊 r a b₀ y (hLift A (k + 1) M) ∈ hPolyHom A (k + 1 + 1) a b₀ := by
    intro c d y M hM h1 h2
    have hL := hLift_mem_hPolyHom (k := (c : ℤ)) (l := (d : ℤ)) hM
    rw [← h1, ← h2] at hL
    unfold brOp
    split_ifs
    · exact brX_mem_hPolyHom r a b₀ _ _ hL
    · exact brXd_mem_hPolyHom r a b₀ _ _ hL
  rw [← hGaussForm_eq_zero_iff b (by omega) (hhom x hH rfl rfl) (hhom x' hH' rfl rfl)]
  have h0 : hSphereForm b N N' = 0 := by
    by_cases hcd : (x.1 : ℕ) = x'.1 ∧ (x.2.1 : ℕ) = x'.2.1
    · have hs : s ≠ s' := fun h => hne (by rw [hcd.1, hcd.2, h])
      exact hSphereForm_eq_zero_of_spinEuler_ne b hG' hβ hβ' hs
    · exact hSphereForm_eq_zero_of_bidegree_ne b hH hD hDd hH' hD' hDd' hcd
  exact hGaussForm_eq_zero_of_mem_span b (by omega) (brWordSet_mem_hPolyHom hH)
    (brWordSet_mem_hPolyHom hH') (hSphereForm_brWordSet_eq_zero b hG hN hN' hw hw' h0)
    (brOp_hLift_mem_span r a b₀ x _) (brOp_hLift_mem_span r a b₀ x' _)

end Branching

/-! ## The orthogonality -/

/-- **[BDeSL15, Proposition 7], the orthogonality**: for a vacuum `I` with a projection onto the
spinors (`SpinVacuum`) and generators skew for `(·, ·)_b`, the `g^ν_μ` of different patterns with
the same top `(r, a, b)` are orthogonal in `L²(S^{2n−1})`, `n = k + 1`. -/
theorem hSphereForm_spB_eq_zero :
    ∀ (k : ℕ) {r a b' : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A} {ρ : A →ₗ[ℂ] A},
      SpinVacuum 𝔊 I ρ → (∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) →
      ∀ p q : SGTP k r a b', p ≠ q → hSphereForm b (spB 𝔊 I p) (spB 𝔊 I q) = 0
  | 0, r, a, b', 𝔊, I, ρ, _, _, p, q, h =>
    absurd (Subtype.ext rfl : (p : {_u : Unit // (r = 0 ∧ a = 0) ∨ (r = 1 ∧ b' = 0)}) = q) h
  | k + 1, r, a, b', 𝔊, I, ρ, hV, hG, p, q, h => by
    have hP := ((mem_hPolySpin 𝔊).1 ((mem_hMonSpin 𝔊).1 (spB_mem hV p).1).1).1
    have hQ := ((mem_hPolySpin 𝔊).1 ((mem_hMonSpin 𝔊).1 (spB_mem hV q).1).1).1
    rw [← hGaussForm_eq_zero_iff b (by omega) hP hQ]
    obtain ⟨x, p', hp⟩ := p
    obtain ⟨x', q', hq⟩ := q
    rw [spB_succ, spB_succ]
    have hG' := hckRestrictGens_skew b hG
    obtain ⟨hNm, hNfix⟩ := spB_mem hV.restrict p'
    obtain ⟨hN'm, hN'fix⟩ := spB_mem hV.restrict q'
    have hw := (restrictProj_fixed hV hNfix).1
    have hw' := (restrictProj_fixed hV hN'fix).1
    obtain ⟨hH, hβ, hD, hDd⟩ := mem_hMonSpin_restrict_iff.1 hNm
    obtain ⟨hH', hβ', hD', hDd'⟩ := mem_hMonSpin_restrict_iff.1 hN'm
    have h0 : hSphereForm b (spB (hckRestrictGens 𝔊) I p') (spB (hckRestrictGens 𝔊) I q') = 0 := by
      by_cases hx : x = x'
      · subst hx
        exact hSphereForm_spB_eq_zero k hV.restrict hG' p' q' fun hpq => h (by subst hpq; rfl)
      · by_cases hcd : (x.1 : ℕ) = x'.1 ∧ (x.2.1 : ℕ) = x'.2.1
        · have he : (x.2.2 : ℕ) ≠ x'.2.2 := fun he => hx (Prod.ext (Fin.ext hcd.1)
            (Prod.ext (Fin.ext hcd.2) (Fin.ext he)))
          refine hSphereForm_eq_zero_of_spinEuler_ne b hG' hβ hβ' ?_
          have := hp.1; have := hq.1; have := x.2.2.2; have := x'.2.2.2
          omega
        · exact hSphereForm_eq_zero_of_bidegree_ne b hH hD hDd hH' hD' hDd' hcd
    exact hGaussForm_eq_zero_of_mem_span b (by omega) (brWordSet_mem_hPolyHom hH)
      (brWordSet_mem_hPolyHom hH')
      (hSphereForm_brWordSet_eq_zero b hG hNm hN'm hw hw' h0)
      (brOp_hLift_mem_span r a b' x _) (brOp_hLift_mem_span r a b' x' _)

/-! ## Values and the model -/

section Values

variable {n : ℕ}

/-- An `A`-valued polynomial as a function of the real coordinates, `∑ᵢ Pᵢ(z, z̄) bᵢ`. -/
def hPolyFn (P : HPoly A n) (x : Fin (n + n) → ℝ) : A := ∑ i, hzFn (polyCoord b i P) x • b i

theorem hPolyFn_tmul (p : HZPoly n) (y : A) (x : Fin (n + n) → ℝ) :
    hPolyFn b (p ⊗ₜ y) x = hzFn p x • y := by
  simp only [hPolyFn, polyCoord_tmul, hzFn_smul_poly, Module.Basis.coord_apply]
  conv_rhs => rw [← b.sum_repr y, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

theorem coord_hPolyFn (P : HPoly A n) (x : Fin (n + n) → ℝ) (i : ι) :
    b.coord i (hPolyFn b P x) = hzFn (polyCoord b i P) x := by
  classical
  simp only [hPolyFn, map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The sphere form is `∫_{S^{2n−1}} (P, Q)_b dσ`.** -/
theorem hSphereForm_eq_integral (P Q : HPoly A n) :
    hSphereForm b P Q = ∫ ω, basisInner b (hPolyFn b P (euclideanSpaceEquiv (n + n) ω))
      (hPolyFn b Q (euclideanSpaceEquiv (n + n) ω)) ∂sphereMeasure (n + n) := by
  simp only [basisInner, coord_hPolyFn]
  rw [integral_finsetSum (f := fun i (ω : unitSphere (n + n)) =>
    starRingEnd ℂ (hzFn (polyCoord b i P) (euclideanSpaceEquiv (n + n) ω)) *
      hzFn (polyCoord b i Q) (euclideanSpaceEquiv (n + n) ω)) _ fun i _ =>
    integrable_sphereMeasure_of_continuous
      ((Complex.continuous_conj.comp (continuous_hzFn_sphere _)).mul (continuous_hzFn_sphere _)),
    hPolyForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hzConjForm_apply, hzSphereL_apply]
  simp only [hzFn_mul, hzFn_hzConj]

end Values

/-- **[BDeSL15, Proposition 7], the orthogonality, in `ℂ_{2n} I`**: the `g^ν_μ` of different
patterns with top `(r, a, b)` are orthogonal for the `h`-inner product `(λ, μ) = [λ†μ]₀` on
`S^{2n−1}`: `∫_{S^{2n−1}} [g^ν_μ(ω)† g^{ν'}_{μ'}(ω)]₀ dσ(ω) = 0`, `n = k + 1`. -/
theorem integral_hermInner_spB_model_eq_zero (k : ℕ) {r a b' : ℕ} (p q : SGTP k r a b')
    (h : p ≠ q) :
    ∫ ω, hermInner
        (hPolyFn (cliffordCBasis (k + 1 + (k + 1)))
          (spB (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem p)
          (euclideanSpaceEquiv (k + 1 + (k + 1)) ω))
        (hPolyFn (cliffordCBasis (k + 1 + (k + 1)))
          (spB (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem q)
          (euclideanSpaceEquiv (k + 1 + (k + 1)) ω)) ∂sphereMeasure (k + 1 + (k + 1)) = 0 := by
  have e : ∀ x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (k + 1 + (k + 1)),
      hermInner x y = basisInner (cliffordCBasis (k + 1 + (k + 1))) x y := fun x y => by
    rw [basisInner_cliffordCBasis, hermInner]
  simp only [e]
  rw [← hSphereForm_eq_integral]
  exact hSphereForm_spB_eq_zero _ k spinVacuum_hermIdem basisInner_complexEucGens p q h

end CliffordAnalysis
