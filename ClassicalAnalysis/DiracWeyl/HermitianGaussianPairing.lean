/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSphereL2
public import ClassicalAnalysis.Gaussian.GaussianDifferentialOperators

/-!
# Gaussian and sphere pairings of vector-valued polynomials in `z`, `zᶜ`

For the `A`-valued polynomials `HPoly A n` in `z`, `zᶜ` (`A` with a basis `b` and the form
`(x, y)_b = ∑ᵢ x̄ᵢ yᵢ`, `basisInner`), the pairings
`⟨P, Q⟩_γ = ∫_{ℝ^{2n}} e^{−|x|²/2} (P(x), Q(x))_b dx` (`hGaussForm`) and
`⟨P, Q⟩_σ = ∫_{S^{2n−1}} (P, Q)_b dσ` (`hSphereForm`), `zⱼᶜ = z̄ⱼ` at the point
`zⱼ = xⱼ + i x_{n+j}`.

* `integral_eval_X_mul_mul_gaussian` — **Gaussian integration by parts** on real polynomials,
  `∫ xᵢ q γ = ∫ ∂ᵢq γ`; `gaussPolyL` its complex form, a linear functional;
* `gaussPolyL_hzReal_X_castAdd_mul` — the Wirtinger form `∫ zⱼ r γ = 2 ∫ ∂_{zⱼᶜ} r γ`;
* `hzConj`, `hzFn_hzConj` — the conjugate polynomial, `r̃(z, z̄) = \overline{r(z, z̄)}`;
* `hPolyFn`, `basisInner_hPolyFn` — an `A`-valued polynomial as a function, and the pointwise form
  through the coordinates;
* `hGaussForm_zCoord` — **`⟨P, zⱼ Q⟩_γ = 2⟨∂_{zⱼ} P, Q⟩_γ + 2⟨P, ∂_{zⱼᶜ} Q⟩_γ`**, and its conjugate;
* `hGaussForm_coefOp`, `hSphereForm_coefOp` — left multiplication by `c` adjoint to `c'` for
  `(·, ·)_b` stays so;
* `hGaussForm_eq_smul_hSphereForm` — on bihomogeneous `P`, `Q`, the Gaussian pairing is a positive
  multiple of the sphere pairing;
* `hSphereForm_hNormSqOp` — `|z|² = 1` on the sphere.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial TensorProduct

namespace ClassicalAnalysis

/-! ## Gaussian integration by parts -/

/-- **Gaussian integration by parts** on polynomials: `∫ xᵢ q(x) γ(x) dx = ∫ ∂ᵢq(x) γ(x) dx`. -/
theorem integral_eval_X_mul_mul_gaussian {N : ℕ} (i : Fin N) (q : MvPolynomial (Fin N) ℝ) :
    ∫ x : EuclideanPoint N, eval x (X i * q) * gaussian x =
      ∫ x, eval x (pderiv i q) * gaussian x := by
  classical
  set g : EuclideanPoint N → ℝ := fun y => gaussian y * eval y q with hgdef
  have hd : Differentiable ℝ g :=
    (contDiff_gaussian.mul (scalarPolynomialRealize_contDiff q)).differentiable (by simp)
  have hu : (∑ j, C ((Pi.single i (1 : ℝ) : EuclideanPoint N) j) * X j :
      MvPolynomial (Fin N) ℝ) = X i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hg' : ∀ x, fderiv ℝ g x (Pi.single i 1) =
      eval x (pderiv i q) * gaussian x - eval x (X i * q) * gaussian x := fun x => by
    rw [← (hd x).lineDeriv_eq_fderiv, hgdef, lineDeriv_gaussian_mul_eval, hu, gaussianOperator_X,
      gaussianPartialEnd_apply, map_sub]
    ring
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : EuclideanPoint N => (1 : ℝ)) (g := g) (v := Pi.single i 1)
    (by simp) (by
      simp only [one_mul, hg']
      exact (integrable_eval_mul_gaussian _).sub (integrable_eval_mul_gaussian _))
    (by simpa [g, mul_comm] using integrable_eval_mul_gaussian q)
    (fun x _ => differentiableAt_const _) (fun x _ => hd x)
  have h0 : ∀ x : EuclideanPoint N, fderiv ℝ (fun _ : EuclideanPoint N => (1 : ℝ)) x = 0 :=
    fun x => by simp
  simp only [one_mul, hg', h0, zero_apply, zero_mul, integral_zero,
    neg_zero] at key
  rw [integral_sub (integrable_eval_mul_gaussian _) (integrable_eval_mul_gaussian _)] at key
  linarith

theorem eval_ofReal_polyOfReal {N : ℕ} (a : MvPolynomial (Fin N) ℝ) (x : EuclideanPoint N) :
    eval (fun i => (x i : ℂ)) (polyOfReal a) = (eval x a : ℂ) := by
  rw [polyOfReal_apply]
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem integrable_gaussian_smul_eval {N : ℕ} (Q : MvPolynomial (Fin N) ℂ) :
    Integrable fun x : EuclideanPoint N => gaussian x • eval (fun i => (x i : ℂ)) Q := by
  have h1 := (integrable_eval_mul_gaussian (polyRe Q)).ofReal (𝕜 := ℂ)
  have h2 := ((integrable_eval_mul_gaussian (polyIm Q)).ofReal (𝕜 := ℂ)).const_mul Complex.I
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
  conv_rhs => rw [← polyOfReal_polyRe_add_I_smul Q]
  simp only [Pi.add_apply, eval_add, smul_eval, eval_ofReal_polyOfReal, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

/-- **The Gaussian functional** `Q ↦ ∫ γ(x) Q(x) dx` on complex polynomials at real points. -/
def gaussPolyL (N : ℕ) : MvPolynomial (Fin N) ℂ →ₗ[ℂ] ℂ where
  toFun Q := ∫ x : EuclideanPoint N, gaussian x • eval (fun i => (x i : ℂ)) Q
  map_add' P Q := by
    rw [← integral_add (integrable_gaussian_smul_eval P) (integrable_gaussian_smul_eval Q)]
    simp only [eval_add, smul_add]
  map_smul' c Q := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1; funext x
    rw [smul_eval, Complex.real_smul, Complex.real_smul]
    ring

private theorem gaussPolyL_apply {N : ℕ} (Q : MvPolynomial (Fin N) ℂ) :
    gaussPolyL N Q = ∫ x : EuclideanPoint N, gaussian x • eval (fun i => (x i : ℂ)) Q := rfl

theorem gaussPolyL_polyOfReal {N : ℕ} (a : MvPolynomial (Fin N) ℝ) :
    gaussPolyL N (polyOfReal a) = ((∫ x : EuclideanPoint N, eval x a * gaussian x : ℝ) : ℂ) := by
  rw [gaussPolyL_apply, ← integral_complex_ofReal]
  congr 1; funext x
  rw [eval_ofReal_polyOfReal, Complex.real_smul]
  push_cast; ring

theorem polyOfReal_mul {N : ℕ} (a a' : MvPolynomial (Fin N) ℝ) :
    polyOfReal (a * a') = polyOfReal a * polyOfReal a' := by
  rw [polyOfReal_apply, polyOfReal_apply, polyOfReal_apply, map_mul]

theorem polyOfReal_X {N : ℕ} (i : Fin N) : polyOfReal (X i : MvPolynomial (Fin N) ℝ) = X i := by
  rw [polyOfReal_apply, map_X]

/-- **Gaussian integration by parts** on complex polynomials. -/
theorem gaussPolyL_X_mul {N : ℕ} (i : Fin N) (Q : MvPolynomial (Fin N) ℂ) :
    gaussPolyL N (X i * Q) = gaussPolyL N (pderiv i Q) := by
  conv_lhs => rw [← polyOfReal_polyRe_add_I_smul Q]
  conv_rhs => rw [← polyOfReal_polyRe_add_I_smul Q]
  rw [mul_add, mul_smul_comm, ← polyOfReal_X, ← polyOfReal_mul, ← polyOfReal_mul, map_add,
    map_smul, Derivation.map_add, Derivation.map_smul, map_add, map_smul, pderiv_polyOfReal,
    pderiv_polyOfReal, gaussPolyL_polyOfReal, gaussPolyL_polyOfReal, gaussPolyL_polyOfReal,
    gaussPolyL_polyOfReal, integral_eval_X_mul_mul_gaussian, integral_eval_X_mul_mul_gaussian]

/-- **Wirtinger integration by parts**: `∫ zⱼ r γ = 2 ∫ ∂_{zⱼᶜ} r γ` in real coordinates. -/
theorem gaussPolyL_hzReal_X_castAdd_mul {n : ℕ} (j : Fin n) (r : HZPoly n) :
    gaussPolyL (n + n) (hzReal n (X (Fin.castAdd n j) * r)) =
      2 * gaussPolyL (n + n) (hzReal n (pderiv (Fin.natAdd n j) r)) := by
  rw [map_mul, hzReal_X_castAdd, add_mul, smul_mul_assoc, map_add, map_smul, gaussPolyL_X_mul,
    gaussPolyL_X_mul, pderiv_castAdd_hzReal, pderiv_natAdd_hzReal]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Wirtinger integration by parts**: `∫ zⱼᶜ r γ = 2 ∫ ∂_{zⱼ} r γ` in real coordinates. -/
theorem gaussPolyL_hzReal_X_natAdd_mul {n : ℕ} (j : Fin n) (r : HZPoly n) :
    gaussPolyL (n + n) (hzReal n (X (Fin.natAdd n j) * r)) =
      2 * gaussPolyL (n + n) (hzReal n (pderiv (Fin.castAdd n j) r)) := by
  rw [map_mul, hzReal_X_natAdd, sub_mul, smul_mul_assoc, map_sub, map_smul, gaussPolyL_X_mul,
    gaussPolyL_X_mul, pderiv_castAdd_hzReal, pderiv_natAdd_hzReal]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem gaussPolyL_hzReal {n : ℕ} (r : HZPoly n) :
    gaussPolyL (n + n) (hzReal n r) = ∫ x : EuclideanPoint (n + n), gaussian x • hzFn r x := by
  rw [gaussPolyL_apply]
  congr 1; funext x
  rw [eval_hzReal]

/-! ## The conjugate polynomial -/

/-- The index swap `zⱼ ↔ zⱼᶜ`. -/
def hzSwap (n : ℕ) : Fin (n + n) → Fin (n + n) := Fin.addCases (Fin.natAdd n) (Fin.castAdd n)

variable {n : ℕ}

theorem hzSwap_castAdd (j : Fin n) : hzSwap n (Fin.castAdd n j) = Fin.natAdd n j :=
  Fin.addCases_left _

theorem hzSwap_natAdd (j : Fin n) : hzSwap n (Fin.natAdd n j) = Fin.castAdd n j :=
  Fin.addCases_right _

theorem hzSwap_hzSwap (i : Fin (n + n)) : hzSwap n (hzSwap n i) = i := by
  induction i using Fin.addCases <;> simp [hzSwap_castAdd, hzSwap_natAdd, -Fin.natAdd_eq_addNat]

private theorem hzSwap_injective : Function.Injective (hzSwap n) :=
  Function.LeftInverse.injective hzSwap_hzSwap

variable (n) in
/-- **The conjugate polynomial** `r̃`: conjugate coefficients, `zⱼ ↔ zⱼᶜ`; `r̃(z, z̄)` is the complex
conjugate of `r(z, z̄)` (`hzFn_hzConj`). -/
def hzConj : HZPoly n →+* HZPoly n :=
  (rename (hzSwap n)).toRingHom.comp (map (starRingEnd ℂ))

private theorem hzConj_apply (p : HZPoly n) : hzConj n p = rename (hzSwap n) (map (starRingEnd ℂ) p) := rfl

@[simp] theorem hzConj_X (i : Fin (n + n)) : hzConj n (X i) = X (hzSwap n i) := by
  simp [hzConj_apply]

@[simp] theorem hzConj_C (c : ℂ) : hzConj n (C c) = C (starRingEnd ℂ c) := by
  simp [hzConj_apply]

theorem hzConj_smul (c : ℂ) (p : HZPoly n) : hzConj n (c • p) = starRingEnd ℂ c • hzConj n p := by
  rw [smul_eq_C_mul, map_mul, hzConj_C, ← smul_eq_C_mul]

theorem hzConj_hzConj (p : HZPoly n) : hzConj n (hzConj n p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, hzConj_X, hzConj_X, hzSwap_hzSwap]

theorem eval_conj_map_conj (v : Fin (n + n) → ℂ) (p : HZPoly n) :
    eval (fun i => starRingEnd ℂ (v i)) (map (starRingEnd ℂ) p) = starRingEnd ℂ (eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem hzPt_hzSwap (z : Fin n → ℂ) (i : Fin (n + n)) :
    hzPt z (hzSwap n i) = starRingEnd ℂ (hzPt z i) := by
  induction i using Fin.addCases with
  | left j => simp [hzSwap_castAdd, hzPt_castAdd, hzPt_natAdd, -Fin.natAdd_eq_addNat]
  | right j => simp [hzSwap_natAdd, hzPt_castAdd, hzPt_natAdd, -Fin.natAdd_eq_addNat]

/-- **`r̃(z, z̄) = \overline{r(z, z̄)}`.** -/
theorem hzFn_hzConj (p : HZPoly n) (x : Fin (n + n) → ℝ) :
    hzFn (hzConj n p) x = starRingEnd ℂ (hzFn p x) := by
  have h : hzPt (hzX x) ∘ hzSwap n = fun i => starRingEnd ℂ (hzPt (hzX x) i) :=
    funext fun i => hzPt_hzSwap _ i
  rw [hzFn, hzConj_apply, eval_rename, h, eval_conj_map_conj, hzFn]

theorem pderiv_hzConj (i : Fin (n + n)) (p : HZPoly n) :
    pderiv i (hzConj n p) = hzConj n (pderiv (hzSwap n i) p) := by
  conv_lhs => rw [← hzSwap_hzSwap i]
  rw [hzConj_apply, pderiv_rename hzSwap_injective, pderiv_map, hzConj_apply]

/-! ## Sesquilinear forms through a linear functional -/

/-- The sesquilinear form `(p, q) ↦ L(p̃ q)` of a linear functional `L`. -/
def hzConjForm (L : HZPoly n →ₗ[ℂ] ℂ) : HZPoly n →ₗ⋆[ℂ] HZPoly n →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun p q => L (hzConj n p * q))
    (fun p p' q => by rw [map_add, add_mul, map_add])
    (fun c p q => by rw [hzConj_smul, smul_mul_assoc, map_smul, smul_eq_mul])
    (fun p q q' => by rw [mul_add, map_add])
    (fun c p q => by rw [mul_smul_comm, map_smul]; rfl)

theorem hzConjForm_apply (L : HZPoly n →ₗ[ℂ] ℂ) (p q : HZPoly n) :
    hzConjForm L p q = L (hzConj n p * q) := rfl

/-- Multiplication by `f` is adjoint to multiplication by `f̃`. -/
theorem hzConjForm_mul_left (L : HZPoly n →ₗ[ℂ] ℂ) (f p q : HZPoly n) :
    hzConjForm L (f * p) q = hzConjForm L p (hzConj n f * q) := by
  rw [hzConjForm_apply, hzConjForm_apply, map_mul (hzConj n), mul_assoc, mul_left_comm]

theorem hzConjForm_swap (L : HZPoly n →ₗ[ℂ] ℂ)
    (hL : ∀ r, L (hzConj n r) = starRingEnd ℂ (L r)) (p q : HZPoly n) :
    hzConjForm L q p = starRingEnd ℂ (hzConjForm L p q) := by
  rw [hzConjForm_apply, hzConjForm_apply, ← hL, map_mul (hzConj n), hzConj_hzConj, mul_comm]

variable (n) in
/-- The Gaussian functional `r ↦ ∫ γ(x) r(z, z̄) dx` on `ℂ[z, zᶜ]`. -/
def hzGaussL : HZPoly n →ₗ[ℂ] ℂ := (gaussPolyL (n + n)).comp (hzReal n).toLinearMap

theorem hzGaussL_apply (r : HZPoly n) :
    hzGaussL n r = ∫ x : EuclideanPoint (n + n), gaussian x • hzFn r x := by
  rw [hzGaussL, LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussPolyL_hzReal]

theorem hzGaussL_hzConj (r : HZPoly n) : hzGaussL n (hzConj n r) = starRingEnd ℂ (hzGaussL n r) := by
  rw [hzGaussL_apply, hzGaussL_apply, ← integral_conj]
  congr 1; funext x
  rw [hzFn_hzConj, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

variable (n) in
/-- The sphere functional `r ↦ ∫_{S^{2n−1}} r(z, z̄) dσ` on `ℂ[z, zᶜ]`. -/
def hzSphereL : HZPoly n →ₗ[ℂ] ℂ where
  toFun r := ∫ ω, hzFn r (euclideanSpaceEquiv (n + n) ω) ∂sphereMeasure (n + n)
  map_add' p q := by
    rw [← integral_add (integrable_sphereMeasure_of_continuous (continuous_hzFn_sphere p))
      (integrable_sphereMeasure_of_continuous (continuous_hzFn_sphere q))]
    simp only [hzFn_add]
  map_smul' c q := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    simp only [hzFn_smul_poly]

theorem hzSphereL_apply (r : HZPoly n) :
    hzSphereL n r = ∫ ω, hzFn r (euclideanSpaceEquiv (n + n) ω) ∂sphereMeasure (n + n) := rfl

theorem hzSphereL_hzConj (r : HZPoly n) :
    hzSphereL n (hzConj n r) = starRingEnd ℂ (hzSphereL n r) := by
  rw [hzSphereL_apply, hzSphereL_apply, ← integral_conj]
  simp only [hzFn_hzConj]

/-- The sphere form is the sphere pairing of `HarmonicL2Orthogonality.lean`, `⟨p, q⟩_σ = ∫ q p̄`. -/
theorem hzConjForm_hzSphereL (p q : HZPoly n) :
    hzConjForm (hzSphereL n) p q = hzSphereInner q p := by
  rw [hzConjForm_apply, hzSphereL_apply, hzSphereInner]
  simp only [hzFn_mul, hzFn_hzConj, mul_comm]

theorem hzConjForm_hzGaussL (p q : HZPoly n) :
    hzConjForm (hzGaussL n) p q =
      ∫ x : EuclideanPoint (n + n), gaussian x • (hzFn q x * starRingEnd ℂ (hzFn p x)) := by
  rw [hzConjForm_apply, hzGaussL_apply]
  simp only [hzFn_mul, hzFn_hzConj, mul_comm]

/-- **The Gaussian form is a positive multiple of the sphere form** on bihomogeneous polynomials. -/
theorem hzConjForm_hzGaussL_eq_smul {a b c d : ℕ} (hn : 0 < n) {p q : HZPoly n}
    (hp : p ∈ hzBihom n a b) (hq : q ∈ hzBihom n c d) :
    hzConjForm (hzGaussL n) p q =
      (2 ^ ((((n + n : ℕ) : ℝ) + (c + d + (a + b) : ℕ)) / 2 - 1) *
        Real.Gamma ((((n + n : ℕ) : ℝ) + (c + d + (a + b) : ℕ)) / 2)) •
        hzConjForm (hzSphereL n) p q := by
  rw [hzConjForm_hzGaussL, hzConjForm_hzSphereL, integral_gaussian_hzFn_mul_conj hn hq hp]

/-- **Wirtinger integration by parts** in the Gaussian form:
`⟨p, zⱼ q⟩_γ = 2⟨∂_{zⱼ} p, q⟩_γ + 2⟨p, ∂_{zⱼᶜ} q⟩_γ`. -/
theorem hzConjForm_hzGaussL_X_castAdd (j : Fin n) (p q : HZPoly n) :
    hzConjForm (hzGaussL n) p (X (Fin.castAdd n j) * q) =
      2 * hzConjForm (hzGaussL n) (pderiv (Fin.castAdd n j) p) q +
        2 * hzConjForm (hzGaussL n) p (pderiv (Fin.natAdd n j) q) := by
  simp only [hzConjForm_apply, hzGaussL, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [mul_left_comm, gaussPolyL_hzReal_X_castAdd_mul, Derivation.leibniz, pderiv_hzConj,
    hzSwap_natAdd, smul_eq_mul, smul_eq_mul, map_add, map_add, mul_add, mul_comm q, add_comm]

/-- **Wirtinger integration by parts** in the Gaussian form:
`⟨p, zⱼᶜ q⟩_γ = 2⟨∂_{zⱼᶜ} p, q⟩_γ + 2⟨p, ∂_{zⱼ} q⟩_γ`. -/
theorem hzConjForm_hzGaussL_X_natAdd (j : Fin n) (p q : HZPoly n) :
    hzConjForm (hzGaussL n) p (X (Fin.natAdd n j) * q) =
      2 * hzConjForm (hzGaussL n) (pderiv (Fin.natAdd n j) p) q +
        2 * hzConjForm (hzGaussL n) p (pderiv (Fin.castAdd n j) q) := by
  simp only [hzConjForm_apply, hzGaussL, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [mul_left_comm, gaussPolyL_hzReal_X_natAdd_mul, Derivation.leibniz, pderiv_hzConj,
    hzSwap_castAdd, smul_eq_mul, smul_eq_mul, map_add, map_add, mul_add, mul_comm q, add_comm]

/-- `|z|² = 1` on the sphere. -/
theorem hzSphereL_hzNormSqOp (r : HZPoly n) : hzSphereL n (hzNormSqOp n r) = hzSphereL n r := by
  rw [hzSphereL_apply, hzSphereL_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have h1 : hzNormSqOp n r = (∑ j : Fin n, X (Fin.castAdd n j) * X (Fin.natAdd n j)) * r := by
    simp [hzNormSqOp, LinearMap.sum_apply, Finset.sum_mul, mul_assoc, zVarMul_apply]
  show hzFn (hzNormSqOp n r) _ = hzFn r _
  rw [h1, hzFn_mul]
  have h2 : hzFn (∑ j : Fin n, X (Fin.castAdd n j) * X (Fin.natAdd n j))
      (euclideanSpaceEquiv (n + n) ω) = 1 := by
    have := euclideanNormSq_euclideanSpaceEquiv ω
    rw [euclideanNormSq_eq_sum_normSq] at this
    rw [hzFn_sum]
    simp only [hzFn, map_mul, eval_X, hzPt_castAdd, hzPt_natAdd, Complex.mul_conj]
    exact_mod_cast this
  rw [h2, one_mul]

private theorem hzNormSqOp_apply' (r : HZPoly n) :
    hzNormSqOp n r = (∑ j : Fin n, X (Fin.castAdd n j) * X (Fin.natAdd n j)) * r := by
  simp [hzNormSqOp, LinearMap.sum_apply, Finset.sum_mul, mul_assoc, zVarMul_apply]

/-! ## Forms on `A`-valued polynomials -/

section Vector

variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)

/-- **The form `⟨P, Q⟩ = ∑ᵢ φ(Pᵢ, Qᵢ)`** on `A`-valued polynomials, `Pᵢ` the coordinates of the
values in the basis `b`. -/
def hPolyForm (φ : HZPoly n →ₗ⋆[ℂ] HZPoly n →ₗ[ℂ] ℂ) : HPoly A n →ₗ⋆[ℂ] HPoly A n →ₗ[ℂ] ℂ :=
  ∑ i, (φ.compl₂ (polyCoord b i)).comp (polyCoord b i)

theorem hPolyForm_apply (φ : HZPoly n →ₗ⋆[ℂ] HZPoly n →ₗ[ℂ] ℂ) (P Q : HPoly A n) :
    hPolyForm b φ P Q = ∑ i, φ (polyCoord b i P) (polyCoord b i Q) := by
  simp [hPolyForm, LinearMap.sum_apply]

/-- **`⟨p x, q y⟩ = φ(p, q) (x, y)_b`**. -/
theorem hPolyForm_tmul (φ : HZPoly n →ₗ⋆[ℂ] HZPoly n →ₗ[ℂ] ℂ) (p q : HZPoly n) (x y : A) :
    hPolyForm b φ (p ⊗ₜ x) (q ⊗ₜ y) = φ p q * basisInner b x y := by
  simp only [hPolyForm_apply, polyCoord_tmul, LinearMap.map_smulₛₗ₂, map_smul, smul_eq_mul, basisInner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Left multiplication by `c` adjoint to `c'` for `(·, ·)_b` stays so. -/
theorem hPolyForm_coefOp (φ : HZPoly n →ₗ⋆[ℂ] HZPoly n →ₗ[ℂ] ℂ) {c c' : A}
    (hc : ∀ x y, basisInner b (c * x) y = basisInner b x (c' * y)) (P Q : HPoly A n) :
    hPolyForm b φ (coefOp c P) Q = hPolyForm b φ P (coefOp c' Q) := by
  induction P using TensorProduct.inductionOn with
  | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
  | tmul p x =>
    induction Q using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul q y => rw [coefOp_tmul, coefOp_tmul, hPolyForm_tmul, hPolyForm_tmul, hc]

/-- A scalar operator `T` adjoint to `T'` for `φ` stays so. -/
theorem hPolyForm_polyOp (φ : HZPoly n →ₗ⋆[ℂ] HZPoly n →ₗ[ℂ] ℂ) {T T' : Module.End ℂ (HZPoly n)}
    (hT : ∀ p q, φ (T p) q = φ p (T' q)) (P Q : HPoly A n) :
    hPolyForm b φ (hzPolyOp A T P) Q = hPolyForm b φ P (hzPolyOp A T' Q) := by
  simp only [hPolyForm_apply, polyCoord_polyOp, hT]

theorem hPolyForm_swap (φ : HZPoly n →ₗ⋆[ℂ] HZPoly n →ₗ[ℂ] ℂ)
    (hφ : ∀ p q, φ q p = starRingEnd ℂ (φ p q)) (P Q : HPoly A n) :
    hPolyForm b φ Q P = starRingEnd ℂ (hPolyForm b φ P Q) := by
  rw [hPolyForm_apply, hPolyForm_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => hφ _ _

omit [Fintype ι] in
theorem polyCoord_mem_hzBihom {a b' : ℕ} {P : HPoly A n} (hP : P ∈ hPolyHom A n a b') (i : ι) :
    polyCoord b i P ∈ hzBihom n a b' := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, y, h1, h2, rfl⟩ := hx
    rw [polyCoord_tmul]
    have h1' : degZ μ = a := by exact_mod_cast h1
    have h2' : degZc μ = b' := by exact_mod_cast h2
    exact Submodule.smul_mem _ _ (h1' ▸ h2' ▸ monomial_one_mem_hzBihom μ)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- The Gaussian form of `A`-valued polynomials, `⟨P, Q⟩_γ = ∫ γ (P, Q)_b`. -/
abbrev hGaussForm : HPoly A n →ₗ⋆[ℂ] HPoly A n →ₗ[ℂ] ℂ := hPolyForm b (hzConjForm (hzGaussL n))

/-- The sphere form of `A`-valued polynomials, `⟨P, Q⟩_σ = ∫_{S^{2n−1}} (P, Q)_b dσ`. -/
abbrev hSphereForm : HPoly A n →ₗ⋆[ℂ] HPoly A n →ₗ[ℂ] ℂ := hPolyForm b (hzConjForm (hzSphereL n))

private theorem hGaussForm_swap (P Q : HPoly A n) :
    hGaussForm b Q P = starRingEnd ℂ (hGaussForm b P Q) :=
  hPolyForm_swap b _ (hzConjForm_swap _ hzGaussL_hzConj) P Q

theorem hSphereForm_swap (P Q : HPoly A n) :
    hSphereForm b Q P = starRingEnd ℂ (hSphereForm b P Q) :=
  hPolyForm_swap b _ (hzConjForm_swap _ hzSphereL_hzConj) P Q

/-- **The Gaussian form is a positive multiple of the sphere form** on bihomogeneous polynomials. -/
theorem hGaussForm_eq_smul {a b' c d : ℕ} (hn : 0 < n) {P Q : HPoly A n}
    (hP : P ∈ hPolyHom A n a b') (hQ : Q ∈ hPolyHom A n c d) :
    hGaussForm b P Q =
      (2 ^ ((((n + n : ℕ) : ℝ) + (c + d + (a + b') : ℕ)) / 2 - 1) *
        Real.Gamma ((((n + n : ℕ) : ℝ) + (c + d + (a + b') : ℕ)) / 2)) • hSphereForm b P Q := by
  simp only [hPolyForm_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    hzConjForm_hzGaussL_eq_smul hn (polyCoord_mem_hzBihom b hP i) (polyCoord_mem_hzBihom b hQ i)

theorem hGaussForm_eq_zero_iff {a b' c d : ℕ} (hn : 0 < n) {P Q : HPoly A n}
    (hP : P ∈ hPolyHom A n a b') (hQ : Q ∈ hPolyHom A n c d) :
    hGaussForm b P Q = 0 ↔ hSphereForm b P Q = 0 := by
  rw [hGaussForm_eq_smul b hn hP hQ, smul_eq_zero, or_iff_right]
  exact (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity))).ne'

/-- **Wirtinger integration by parts**: `⟨P, zⱼ Q⟩_γ = 2⟨∂_{zⱼ} P, Q⟩_γ + 2⟨P, ∂_{zⱼᶜ} Q⟩_γ`. -/
theorem hGaussForm_zVarMul_castAdd (j : Fin n) (P Q : HPoly A n) :
    hGaussForm b P (hzPolyOp A (zVarMul (Fin.castAdd n j)) Q) =
      2 * hGaussForm b (hzPolyOp A (zVarDer (Fin.castAdd n j)) P) Q +
        2 * hGaussForm b P (hzPolyOp A (zVarDer (Fin.natAdd n j)) Q) := by
  simp only [hPolyForm_apply, polyCoord_polyOp, zVarMul_apply, zVarDer_apply,
    hzConjForm_hzGaussL_X_castAdd, Finset.sum_add_distrib, Finset.mul_sum]

/-- **Wirtinger integration by parts**: `⟨P, zⱼᶜ Q⟩_γ = 2⟨∂_{zⱼᶜ} P, Q⟩_γ + 2⟨P, ∂_{zⱼ} Q⟩_γ`. -/
theorem hGaussForm_zVarMul_natAdd (j : Fin n) (P Q : HPoly A n) :
    hGaussForm b P (hzPolyOp A (zVarMul (Fin.natAdd n j)) Q) =
      2 * hGaussForm b (hzPolyOp A (zVarDer (Fin.natAdd n j)) P) Q +
        2 * hGaussForm b P (hzPolyOp A (zVarDer (Fin.castAdd n j)) Q) := by
  simp only [hPolyForm_apply, polyCoord_polyOp, zVarMul_apply, zVarDer_apply,
    hzConjForm_hzGaussL_X_natAdd, Finset.sum_add_distrib, Finset.mul_sum]

/-- `|z|² = 1` on the sphere. -/
theorem hSphereForm_hzNormSqOp (P Q : HPoly A n) :
    hSphereForm b P (hzPolyOp A (hzNormSqOp n) Q) = hSphereForm b P Q := by
  simp only [hPolyForm_apply, polyCoord_polyOp, hzConjForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hzNormSqOp_apply', mul_left_comm, ← hzNormSqOp_apply', hzSphereL_hzNormSqOp]

/-! ### The Dirac operators -/

variable (𝔊 : CliffordGens A (n + n))
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

/-- **`zⱼ` is adjoint to `zⱼᶜ`** pointwise: `⟨z P, Q⟩ = ⟨P, z† Q⟩` for either form. -/
theorem hPolyForm_hz (L : HZPoly n →ₗ[ℂ] ℂ) (P Q : HPoly A n) :
    hPolyForm b (hzConjForm L) ((hPolyDW 𝔊).hz P) Q =
      hPolyForm b (hzConjForm L) P ((hPolyDW 𝔊).hzDagger Q) := by
  simp only [DiracWeylSystem.hz, DiracWeylSystem.hzDagger, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hPolyDW_witt, hPolyDW_wittDagger, zCoord_hPolyDW,
    zcCoord_hPolyDW, hPolyForm_coefOp b _ (basisInner_witt_mul b 𝔊 hG j),
    hPolyForm_polyOp b _ (T' := zVarMul (Fin.natAdd n j))
      (fun p q => by rw [zVarMul_apply, zVarMul_apply, hzConjForm_mul_left, hzConj_X,
        hzSwap_castAdd]),
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, coefOp_commute_polyOp]

theorem hPolyForm_hzDagger (L : HZPoly n →ₗ[ℂ] ℂ) (P Q : HPoly A n) :
    hPolyForm b (hzConjForm L) ((hPolyDW 𝔊).hzDagger P) Q =
      hPolyForm b (hzConjForm L) P ((hPolyDW 𝔊).hz Q) := by
  simp only [DiracWeylSystem.hz, DiracWeylSystem.hzDagger, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hPolyDW_witt, hPolyDW_wittDagger, zCoord_hPolyDW,
    zcCoord_hPolyDW, hPolyForm_coefOp b _ (basisInner_wittDagger_mul b 𝔊 hG j),
    hPolyForm_polyOp b _ (T' := zVarMul (Fin.castAdd n j))
      (fun p q => by rw [zVarMul_apply, zVarMul_apply, hzConjForm_mul_left, hzConj_X,
        hzSwap_natAdd]),
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, coefOp_commute_polyOp]

/-- **`β` is self-adjoint** for either form. -/
theorem hPolyForm_spinEuler (L : HZPoly n →ₗ[ℂ] ℂ) (P Q : HPoly A n) :
    hPolyForm b (hzConjForm L) ((hPolyDW 𝔊).spinEuler P) Q =
      hPolyForm b (hzConjForm L) P ((hPolyDW 𝔊).spinEuler Q) := by
  simp only [DiracWeylSystem.spinEuler, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hPolyDW_witt, hPolyDW_wittDagger,
    hPolyForm_coefOp b _ (basisInner_wittDagger_mul b 𝔊 hG j),
    hPolyForm_coefOp b _ (basisInner_witt_mul b 𝔊 hG j)]

/-- **Gaussian integration by parts for `z`**: `⟨P, z Q⟩_γ = 2⟨∂_z P, Q⟩_γ + 2⟨P, ∂_z† Q⟩_γ`. -/
theorem hGaussForm_hz (P Q : HPoly A n) :
    hGaussForm b P ((hPolyDW 𝔊).hz Q) =
      2 * hGaussForm b ((hPolyDW 𝔊).hDirac P) Q + 2 * hGaussForm b P ((hPolyDW 𝔊).hDiracDagger Q) := by
  simp only [DiracWeylSystem.hz, DiracWeylSystem.hDirac, DiracWeylSystem.hDiracDagger,
    LinearMap.sum_apply, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_apply_eq_comp, hPolyDW_witt, hPolyDW_wittDagger, zCoord_hPolyDW, dz_hPolyDW,
    dzc_hPolyDW]
  rw [← hPolyForm_coefOp b _ (basisInner_wittDagger_mul b 𝔊 hG j), hGaussForm_zVarMul_castAdd,
    hPolyForm_coefOp b _ (basisInner_wittDagger_mul b 𝔊 hG j)]
  congr 2
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, coefOp_commute_polyOp]

/-- **Gaussian integration by parts for `z†`**: `⟨P, z† Q⟩_γ = 2⟨∂_z† P, Q⟩_γ + 2⟨P, ∂_z Q⟩_γ`. -/
theorem hGaussForm_hzDagger (P Q : HPoly A n) :
    hGaussForm b P ((hPolyDW 𝔊).hzDagger Q) =
      2 * hGaussForm b ((hPolyDW 𝔊).hDiracDagger P) Q + 2 * hGaussForm b P ((hPolyDW 𝔊).hDirac Q) := by
  simp only [DiracWeylSystem.hzDagger, DiracWeylSystem.hDirac, DiracWeylSystem.hDiracDagger,
    LinearMap.sum_apply, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_apply_eq_comp, hPolyDW_witt, hPolyDW_wittDagger, zcCoord_hPolyDW, dz_hPolyDW,
    dzc_hPolyDW]
  rw [← hPolyForm_coefOp b _ (basisInner_witt_mul b 𝔊 hG j), hGaussForm_zVarMul_natAdd,
    hPolyForm_coefOp b _ (basisInner_witt_mul b 𝔊 hG j)]
  congr 2
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, coefOp_commute_polyOp]

end Vector

end ClassicalAnalysis
