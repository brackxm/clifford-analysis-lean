/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSpinorBranching
public import ClassicalAnalysis.PotentialTheory.HarmonicComplexification
public import ClassicalAnalysis.Sphere.EuclideanPoint
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomials in `z`, `zᶜ` as polynomials in the real coordinates of `ℂⁿ = ℝ^{2n}`

The polynomials `ℂ[z, zᶜ]` of the Hermitean modules (`HZPoly n`) and the complex polynomials
`ℂ[x]` in the `2n` real coordinates of `ℂⁿ` are the same ring in two systems of variables:
`zⱼ = xⱼ + i x_{n+j}`, `zⱼᶜ = xⱼ − i x_{n+j}` and back `xⱼ = ½(zⱼ + zⱼᶜ)`,
`x_{n+j} = −(i/2)(zⱼ − zⱼᶜ)`.

* `hzX`, `hzFn` — the point `z ∈ ℂⁿ` of real coordinates `x`, and a polynomial in `z`, `zᶜ` as a
  function of `x` (evaluated at `zᶜ = z̄`, `hzPt`);
* `hzReal`, `hzComplex` — the two changes of variables, inverse algebra isomorphisms
  (`hzComplex_hzReal`, `hzReal_hzComplex`), with `eval x (hzReal P) = hzFn P x`;
* `polyLaplacian_hzReal` — **the Laplacian**: `Δ (hzReal P) = 4 hzReal (∑ⱼ ∂_{zⱼᶜ}∂_{zⱼ} P)`,
  from `∂_{xⱼ} = ∂_{zⱼ} + ∂_{zⱼᶜ}`, `∂_{x_{n+j}} = i(∂_{zⱼ} − ∂_{zⱼᶜ})`;
* `hzReal_mem_harmonicSubmodule` — a harmonic of bidegree `(a, b)` is a harmonic of degree
  `a + b` in the real coordinates; `hzFn_eq_re_add_im` — its function is `p + i q` with `p`, `q`
  real harmonic polynomials;
* `exists_hzHarm_sum_eq` — conversely **every real harmonic polynomial of degree `k` is a sum of
  harmonics of bidegree `(a, k − a)`** as functions, by `hzComplex` and the bihomogeneous parts,
  `∑ⱼ ∂_{zⱼᶜ}∂_{zⱼ}` lowering the bidegree by `(1, 1)` (`hzBihomProj_hzLapOp`);
* `hzFn_smul`, `hzFn_phase` — the homogeneity `P(rz) = r^{a+b} P(z)` and the circle action
  `P(e^{iθ} z) = e^{i(a−b)θ} P(z)` on a polynomial of bidegree `(a, b)`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## Points and functions -/

/-- The point `z ∈ ℂⁿ` of real coordinates `x`: `zⱼ = xⱼ + i x_{n+j}`. -/
def hzX (x : Fin (n + n) → ℝ) : Fin n → ℂ := fun j => ⟨x (Fin.castAdd n j), x (Fin.natAdd n j)⟩

/-- A polynomial in `z`, `zᶜ` as a function of the real coordinates, `zᶜ = z̄`. -/
def hzFn (P : HZPoly n) (x : Fin (n + n) → ℝ) : ℂ := eval (hzPt (hzX x)) P

theorem hzFn_add (P Q : HZPoly n) (x : Fin (n + n) → ℝ) : hzFn (P + Q) x = hzFn P x + hzFn Q x :=
  eval_add

theorem hzFn_mul (P Q : HZPoly n) (x : Fin (n + n) → ℝ) : hzFn (P * Q) x = hzFn P x * hzFn Q x :=
  eval_mul

theorem hzFn_smul_poly (c : ℂ) (P : HZPoly n) (x : Fin (n + n) → ℝ) :
    hzFn (c • P) x = c * hzFn P x := by
  simp [hzFn, smul_eval]

theorem hzFn_sum {ι : Type*} (s : Finset ι) (P : ι → HZPoly n) (x : Fin (n + n) → ℝ) :
    hzFn (∑ i ∈ s, P i) x = ∑ i ∈ s, hzFn (P i) x := by
  simp [hzFn, map_sum]

private theorem hzX_apply (x : Fin (n + n) → ℝ) (j : Fin n) :
    hzX x j = (x (Fin.castAdd n j) : ℂ) + x (Fin.natAdd n j) * Complex.I := by
  apply Complex.ext <;> simp [hzX]

private theorem continuous_hzX : Continuous (hzX : (Fin (n + n) → ℝ) → Fin n → ℂ) := by
  refine continuous_pi fun j => ?_
  simp only [hzX_apply]
  fun_prop

private theorem continuous_hzPt : Continuous (hzPt : (Fin n → ℂ) → Fin (n + n) → ℂ) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.addCases with
  | left j => simpa [hzPt_castAdd] using continuous_apply j
  | right j =>
    simp only [hzPt_natAdd]
    exact Complex.continuous_conj.comp (continuous_apply (A := fun _ : Fin n => ℂ) j)

theorem continuous_hzFn (P : HZPoly n) : Continuous (hzFn P) :=
  (MvPolynomial.continuous_eval (p := P)).comp (continuous_hzPt.comp continuous_hzX)

/-! ## The changes of variables -/

/-- `zⱼ ↦ xⱼ + i x_{n+j}`, `zⱼᶜ ↦ xⱼ − i x_{n+j}`. -/
def hzRealVar (n : ℕ) : Fin (n + n) → MvPolynomial (Fin (n + n)) ℂ :=
  Fin.addCases (fun j => X (Fin.castAdd n j) + Complex.I • X (Fin.natAdd n j))
    (fun j => X (Fin.castAdd n j) - Complex.I • X (Fin.natAdd n j))

/-- `xⱼ ↦ ½(zⱼ + zⱼᶜ)`, `x_{n+j} ↦ −(i/2)(zⱼ − zⱼᶜ)`. -/
def hzComplexVar (n : ℕ) : Fin (n + n) → HZPoly n :=
  Fin.addCases (fun j => (2⁻¹ : ℂ) • (X (Fin.castAdd n j) + X (Fin.natAdd n j)))
    (fun j => (-(Complex.I / 2)) • (X (Fin.castAdd n j) - X (Fin.natAdd n j)))

/-- **`ℂ[z, zᶜ] → ℂ[x]`**: a polynomial in `z`, `zᶜ` written in the real coordinates. -/
def hzReal (n : ℕ) : HZPoly n →ₐ[ℂ] MvPolynomial (Fin (n + n)) ℂ := aeval (hzRealVar n)

/-- **`ℂ[x] → ℂ[z, zᶜ]`**: a polynomial in the real coordinates written in `z`, `zᶜ`. -/
def hzComplex (n : ℕ) : MvPolynomial (Fin (n + n)) ℂ →ₐ[ℂ] HZPoly n := aeval (hzComplexVar n)

theorem hzReal_X_castAdd (j : Fin n) :
    hzReal n (X (Fin.castAdd n j)) = X (Fin.castAdd n j) + Complex.I • X (Fin.natAdd n j) := by
  simp [hzReal, hzRealVar, -Fin.natAdd_eq_addNat]

theorem hzReal_X_natAdd (j : Fin n) :
    hzReal n (X (Fin.natAdd n j)) = X (Fin.castAdd n j) - Complex.I • X (Fin.natAdd n j) := by
  simp [hzReal, hzRealVar, -Fin.natAdd_eq_addNat]

private theorem hzComplex_X_castAdd (j : Fin n) :
    hzComplex n (X (Fin.castAdd n j)) = (2⁻¹ : ℂ) • (X (Fin.castAdd n j) + X (Fin.natAdd n j)) := by
  simp [hzComplex, hzComplexVar, -Fin.natAdd_eq_addNat]

private theorem hzComplex_X_natAdd (j : Fin n) :
    hzComplex n (X (Fin.natAdd n j)) =
      (-(Complex.I / 2)) • (X (Fin.castAdd n j) - X (Fin.natAdd n j)) := by
  simp [hzComplex, hzComplexVar, -Fin.natAdd_eq_addNat]

private theorem hzComplex_comp_hzReal : (hzComplex n).comp (hzReal n) = AlgHom.id ℂ (HZPoly n) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  induction i using Fin.addCases with
  | left j =>
    simp only [AlgHom.comp_apply, hzReal_X_castAdd, map_add, map_smul, hzComplex_X_castAdd,
      hzComplex_X_natAdd, AlgHom.id_apply, smul_sub, smul_add, smul_smul]
    match_scalars <;> norm_num [Complex.ext_iff]
  | right j =>
    simp only [AlgHom.comp_apply, hzReal_X_natAdd, map_sub, map_smul, hzComplex_X_castAdd,
      hzComplex_X_natAdd, AlgHom.id_apply, smul_sub, smul_add, smul_smul]
    match_scalars <;> norm_num [Complex.ext_iff]

private theorem hzReal_comp_hzComplex :
    (hzReal n).comp (hzComplex n) = AlgHom.id ℂ (MvPolynomial (Fin (n + n)) ℂ) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  induction i using Fin.addCases with
  | left j =>
    simp only [AlgHom.comp_apply, hzComplex_X_castAdd, map_add, map_smul, hzReal_X_castAdd,
      hzReal_X_natAdd, AlgHom.id_apply, smul_sub, smul_add, smul_smul]
    match_scalars <;> norm_num [Complex.ext_iff]
  | right j =>
    simp only [AlgHom.comp_apply, hzComplex_X_natAdd, map_sub, map_smul, hzReal_X_castAdd,
      hzReal_X_natAdd, AlgHom.id_apply, smul_sub, smul_add, smul_smul]
    match_scalars <;> norm_num [Complex.ext_iff]

theorem hzComplex_hzReal (P : HZPoly n) : hzComplex n (hzReal n P) = P :=
  AlgHom.congr_fun hzComplex_comp_hzReal P

theorem hzReal_hzComplex (Q : MvPolynomial (Fin (n + n)) ℂ) : hzReal n (hzComplex n Q) = Q :=
  AlgHom.congr_fun hzReal_comp_hzComplex Q

theorem hzReal_injective : Function.Injective (hzReal n) :=
  Function.LeftInverse.injective hzComplex_hzReal

/-- **The value at the real point `x`** of `hzReal P` is that of `P` at `(z, z̄)`. -/
theorem eval_hzReal (P : HZPoly n) (x : Fin (n + n) → ℝ) :
    eval (fun i => (x i : ℂ)) (hzReal n P) = hzFn P x := by
  have h : (aeval fun i => (x i : ℂ)).comp (hzReal n) = aeval (hzPt (hzX x)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    induction i using Fin.addCases with
    | left j =>
      simp only [AlgHom.comp_apply, hzReal_X_castAdd, map_add, map_smul, aeval_X, hzPt_castAdd,
        hzX, smul_eq_mul]
      apply Complex.ext <;> simp
    | right j =>
      simp only [AlgHom.comp_apply, hzReal_X_natAdd, map_sub, map_smul, aeval_X, hzPt_natAdd,
        hzX, smul_eq_mul]
      apply Complex.ext <;> simp
  have := AlgHom.congr_fun h P
  simpa [hzFn, MvPolynomial.coe_aeval_eq_eval] using this

/-! ## Derivatives and the Laplacian -/

private theorem pderiv_X_castAdd_castAdd {R : Type*} [CommSemiring R] (j k : Fin n) :
    pderiv (Fin.castAdd n j) (X (Fin.castAdd n k) : MvPolynomial (Fin (n + n)) R) =
      if j = k then 1 else 0 := by
  classical
  rw [pderiv_X]
  by_cases h : j = k
  · subst h; simp
  · rw [Pi.single_eq_of_ne (fun h' => h ((CliffordGens.castAdd_eq_castAdd_iff k j).1 h').symm)]
    simp [h]

private theorem pderiv_X_natAdd_natAdd {R : Type*} [CommSemiring R] (j k : Fin n) :
    pderiv (Fin.natAdd n j) (X (Fin.natAdd n k) : MvPolynomial (Fin (n + n)) R) =
      if j = k then 1 else 0 := by
  classical
  rw [pderiv_X]
  by_cases h : j = k
  · subst h; simp
  · rw [Pi.single_eq_of_ne (fun h' => h ((Fin.natAdd_inj n).1 h').symm)]
    simp [h]

private theorem pderiv_X_castAdd_natAdd {R : Type*} [CommSemiring R] (j k : Fin n) :
    pderiv (Fin.castAdd n j) (X (Fin.natAdd n k) : MvPolynomial (Fin (n + n)) R) = 0 := by
  classical
  rw [pderiv_X, Pi.single_eq_of_ne (CliffordGens.natAdd_ne_castAdd k j)]

private theorem pderiv_X_natAdd_castAdd {R : Type*} [CommSemiring R] (j k : Fin n) :
    pderiv (Fin.natAdd n j) (X (Fin.castAdd n k) : MvPolynomial (Fin (n + n)) R) = 0 := by
  classical
  rw [pderiv_X, Pi.single_eq_of_ne (CliffordGens.castAdd_ne_natAdd k j)]

private theorem pderiv_castAdd_hzRealVar (j : Fin n) (i : Fin (n + n)) :
    pderiv (Fin.castAdd n j) (hzRealVar n i) =
      hzReal n (pderiv (Fin.castAdd n j) (X i) + pderiv (Fin.natAdd n j) (X i)) := by
  induction i using Fin.addCases with
  | left k =>
    rw [hzRealVar, Fin.addCases_left, map_add, Derivation.map_smul, pderiv_X_castAdd_castAdd,
      pderiv_X_castAdd_natAdd, pderiv_X_natAdd_castAdd]
    split_ifs <;> simp
  | right k =>
    rw [hzRealVar, Fin.addCases_right, map_sub, Derivation.map_smul, pderiv_X_castAdd_castAdd,
      pderiv_X_castAdd_natAdd, pderiv_X_natAdd_natAdd]
    split_ifs <;> simp

private theorem pderiv_natAdd_hzRealVar (j : Fin n) (i : Fin (n + n)) :
    pderiv (Fin.natAdd n j) (hzRealVar n i) =
      Complex.I • hzReal n (pderiv (Fin.castAdd n j) (X i) - pderiv (Fin.natAdd n j) (X i)) := by
  induction i using Fin.addCases with
  | left k =>
    rw [hzRealVar, Fin.addCases_left, map_add, Derivation.map_smul, pderiv_X_natAdd_castAdd,
      pderiv_X_natAdd_natAdd, pderiv_X_castAdd_castAdd]
    split_ifs <;> simp
  | right k =>
    rw [hzRealVar, Fin.addCases_right, map_sub, Derivation.map_smul, pderiv_X_natAdd_castAdd,
      pderiv_X_natAdd_natAdd, pderiv_X_castAdd_natAdd]
    split_ifs <;> simp

/-- `∂_{xⱼ} = ∂_{zⱼ} + ∂_{zⱼᶜ}`. -/
theorem pderiv_castAdd_hzReal (j : Fin n) (P : HZPoly n) :
    pderiv (Fin.castAdd n j) (hzReal n P) =
      hzReal n (pderiv (Fin.castAdd n j) P + pderiv (Fin.natAdd n j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hzReal]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    have hX : hzReal n (X i) = hzRealVar n i := by simp [hzReal]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hp, hX,
      pderiv_castAdd_hzRealVar]
    simp only [smul_eq_mul, map_add, map_mul, hX]
    ring

/-- `∂_{x_{n+j}} = i(∂_{zⱼ} − ∂_{zⱼᶜ})`. -/
theorem pderiv_natAdd_hzReal (j : Fin n) (P : HZPoly n) :
    pderiv (Fin.natAdd n j) (hzReal n P) =
      Complex.I • hzReal n (pderiv (Fin.castAdd n j) P - pderiv (Fin.natAdd n j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hzReal]
  | add p q hp hq => simp only [map_add, hp, hq, map_sub]; rw [← smul_add]; congr 1; ring
  | mul_X p i hp =>
    have hX : hzReal n (X i) = hzRealVar n i := by simp [hzReal]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hp, hX,
      pderiv_natAdd_hzRealVar]
    simp only [smul_eq_mul, map_add, map_sub, map_mul, hX, Algebra.smul_def, algebraMap_eq]
    ring

/-- **The Laplacian in `z`, `zᶜ`**: `Δ (hzReal P) = 4 hzReal (∑ⱼ ∂_{zⱼᶜ}∂_{zⱼ} P)`. -/
theorem polyLaplacian_hzReal (P : HZPoly n) :
    polyLaplacian ℂ (n + n) (hzReal n P) = (4 : ℂ) • hzReal n (hzLapOp n P) := by
  rw [polyLaplacian_apply, Fin.sum_univ_add, hzLapOp, LinearMap.sum_apply, map_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_castAdd_hzReal, pderiv_castAdd_hzReal, pderiv_natAdd_hzReal, Derivation.map_smul,
    pderiv_natAdd_hzReal, smul_smul, Complex.I_mul_I, mul_apply_eq_comp, zVarDer_apply,
    zVarDer_apply]
  simp only [map_add, map_sub, neg_smul, one_smul]
  rw [pderiv_comm (Fin.castAdd n j) (Fin.natAdd n j) P]
  module

/-! ## Degrees -/

private theorem isHomogeneous_of_mem_hzBihom {a b : ℕ} {P : HZPoly n} (hP : P ∈ hzBihom n a b) :
    P.IsHomogeneous (a + b) := by
  intro μ hμ
  have h := (mem_hzBihom_iff.1 hP) μ (mem_support_iff.2 hμ)
  rw [← h.1, ← h.2, degZ, degZc, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fin.sum_univ_add]
  simp

private theorem isHomogeneous_hzRealVar (i : Fin (n + n)) : (hzRealVar n i).IsHomogeneous 1 := by
  induction i using Fin.addCases with
  | left j =>
    rw [hzRealVar, Fin.addCases_left]
    exact (isHomogeneous_X _ _).add ((homogeneousSubmodule _ ℂ 1).smul_mem _ (isHomogeneous_X _ _))
  | right j =>
    rw [hzRealVar, Fin.addCases_right]
    exact (isHomogeneous_X _ _).sub ((homogeneousSubmodule _ ℂ 1).smul_mem _ (isHomogeneous_X _ _))

private theorem isHomogeneous_hzComplexVar (i : Fin (n + n)) : (hzComplexVar n i).IsHomogeneous 1 := by
  induction i using Fin.addCases with
  | left j =>
    rw [hzComplexVar, Fin.addCases_left]
    exact (homogeneousSubmodule _ ℂ 1).smul_mem _ ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))
  | right j =>
    rw [hzComplexVar, Fin.addCases_right]
    exact (homogeneousSubmodule _ ℂ 1).smul_mem _ ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _))

private theorem isHomogeneous_hzReal {d : ℕ} {P : HZPoly n} (hP : P.IsHomogeneous d) :
    (hzReal n P).IsHomogeneous d := by
  have := hP.aeval (hzRealVar n) isHomogeneous_hzRealVar
  rwa [one_mul] at this

theorem isHomogeneous_hzComplex {d : ℕ} {Q : MvPolynomial (Fin (n + n)) ℂ}
    (hQ : Q.IsHomogeneous d) : (hzComplex n Q).IsHomogeneous d := by
  have := hQ.aeval (hzComplexVar n) isHomogeneous_hzComplexVar
  rwa [one_mul] at this

/-- **A harmonic of bidegree `(a, b)` is a harmonic of degree `a + b`** in the real coordinates. -/
theorem hzReal_mem_harmonicSubmodule {a b : ℕ} {P : HZPoly n} (hP : P ∈ hzHarm n a b) :
    hzReal n P ∈ harmonicSubmodule ℂ (n + n) (a + b) := by
  rw [mem_harmonicSubmodule]
  refine ⟨isHomogeneous_hzReal (isHomogeneous_of_mem_hzBihom hP.1), ?_⟩
  rw [polyLaplacian_hzReal, (hzHarm_eigen hP).2.2, map_zero, smul_zero]

theorem eval_polyOfReal (a : MvPolynomial (Fin (n + n)) ℝ) (x : Fin (n + n) → ℝ) :
    eval (fun i => (x i : ℂ)) (polyOfReal a) = (eval x a : ℂ) := by
  rw [polyOfReal_apply]
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The real and imaginary parts: `P(z, z̄) = p(x) + i q(x)`, `p`, `q` real polynomials. -/
theorem hzFn_eq_re_add_im (P : HZPoly n) (x : Fin (n + n) → ℝ) :
    hzFn P x = (eval x (polyRe (hzReal n P)) : ℂ) + Complex.I * eval x (polyIm (hzReal n P)) := by
  rw [← eval_hzReal]
  conv_lhs => rw [← polyOfReal_polyRe_add_I_smul (hzReal n P)]
  rw [eval_add, smul_eval, eval_polyOfReal, eval_polyOfReal, mul_comm]

/-! ## The real harmonics as sums of bihomogeneous ones -/

theorem hzBihomProj_eq_zero_of_mem {a b c d : ℕ} {x : HZPoly n} (hx : x ∈ hzBihom n c d)
    (h : ¬(c = a ∧ d = b)) : hzBihomProj n a b x = 0 := by
  rw [hzBihom, restrictSupport_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, hμ, rfl⟩ := hx
    rw [hzBihomProj_monomial, ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd ⟨hμ.1 ▸ h1, hμ.2 ▸ h2⟩ h
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- `∑ⱼ ∂_{zⱼᶜ}∂_{zⱼ}` lowers the bidegree by `(1, 1)` and kills the bidegrees `(0, b)`, `(a, 0)`. -/
theorem hzLapOp_mem_hzBihom {a b : ℕ} {x : HZPoly n} (hx : x ∈ hzBihom n a b) :
    hzLapOp n x ∈ hzBihom n (a - 1) (b - 1) ∧ (a = 0 ∨ b = 0 → hzLapOp n x = 0) := by
  rw [← map_hzRid_hPolyHom] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hL := hzLapOp_mem hy
  have hval : hzLapOp n (hzRid n y) = hzRid n (hzPolyOp ℂ (hzLapOp n) y) :=
    (hzRid_hzPolyOp _ _).symm
  refine ⟨?_, fun h0 => ?_⟩
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · rw [ha, hPolyHom_eq_bot_of_neg_left (by simp)] at hL
      rw [Submodule.mem_bot] at hL
      rw [LinearEquiv.coe_coe, hval, hL, map_zero]; exact zero_mem _
    rcases Nat.eq_zero_or_pos b with hb | hb
    · rw [hb, hPolyHom_eq_bot_of_neg_right (by simp)] at hL
      rw [Submodule.mem_bot] at hL
      rw [LinearEquiv.coe_coe, hval, hL, map_zero]; exact zero_mem _
    rw [← map_hzRid_hPolyHom, LinearEquiv.coe_coe, hval]
    have e1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
    have e2 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    rw [e1, e2]
    exact ⟨_, hL, rfl⟩
  · rcases h0 with h0 | h0
    · rw [h0, hPolyHom_eq_bot_of_neg_left (by simp), Submodule.mem_bot] at hL
      rw [LinearEquiv.coe_coe, hval, hL, map_zero]
    · rw [h0, hPolyHom_eq_bot_of_neg_right (by simp), Submodule.mem_bot] at hL
      rw [LinearEquiv.coe_coe, hval, hL, map_zero]

/-- The bihomogeneous parts and `∑ⱼ ∂_{zⱼᶜ}∂_{zⱼ}`. -/
theorem hzBihomProj_hzLapOp (a b : ℕ) (P : HZPoly n) :
    hzBihomProj n a b (hzLapOp n P) = hzLapOp n (hzBihomProj n (a + 1) (b + 1) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [show (monomial μ c : HZPoly n) = c • monomial μ 1 by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hm := monomial_one_mem_hzBihom μ
    by_cases h : degZ μ = a + 1 ∧ degZc μ = b + 1
    · obtain ⟨h1, h2⟩ := h
      have hm' : (monomial μ 1 : HZPoly n) ∈ hzBihom n (a + 1) (b + 1) := h1 ▸ h2 ▸ hm
      rw [hzBihomProj_of_mem hm']
      apply hzBihomProj_of_mem
      simpa using (hzLapOp_mem_hzBihom hm').1
    · rw [hzBihomProj_eq_zero_of_mem hm h, map_zero]
      by_cases h0 : degZ μ = 0 ∨ degZc μ = 0
      · rw [(hzLapOp_mem_hzBihom hm).2 h0, map_zero]
      · refine hzBihomProj_eq_zero_of_mem (hzLapOp_mem_hzBihom hm).1 fun h' => h ⟨?_, ?_⟩ <;>
          omega
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

/-- A homogeneous polynomial of degree `k` is the sum of its parts of bidegree `(a, k − a)`. -/
theorem sum_hzBihomProj {k : ℕ} {P : HZPoly n} (hP : P.IsHomogeneous k) :
    ∑ a ∈ Finset.range (k + 1), hzBihomProj n a (k - a) P = P := by
  conv_rhs => rw [P.as_sum]
  conv_lhs => rw [P.as_sum]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hdeg : degZ μ + degZc μ = k := by
    have := hP (mem_support_iff.1 hμ)
    rw [← this, degZ, degZc, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fin.sum_univ_add]
    simp
  rw [show (monomial μ (P.coeff μ) : HZPoly n) = P.coeff μ • monomial μ 1 by
    rw [smul_monomial, smul_eq_mul, mul_one]]
  simp only [map_smul, hzBihomProj_monomial]
  rw [Finset.sum_eq_single (degZ μ)]
  · rw [ite_eq_left_iff.2 fun h => absurd ⟨rfl, by omega⟩ h]
  · intro a _ ha
    rw [ite_eq_right_iff.2 fun h => absurd h.1.symm ha, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- **A real harmonic polynomial of degree `k` is a sum of harmonics of bidegree `(a, k − a)`**,
as functions on `ℂⁿ`. -/
theorem exists_hzHarm_sum_eq {k : ℕ} {p : MvPolynomial (Fin (n + n)) ℝ}
    (hp : p ∈ harmonicSubmodule ℝ (n + n) k) :
    ∃ Q : ℕ → HZPoly n, (∀ a, Q a ∈ hzHarm n a (k - a)) ∧
      ∀ x : Fin (n + n) → ℝ, ((eval x p : ℝ) : ℂ) = ∑ a ∈ Finset.range (k + 1), hzFn (Q a) x := by
  set P := hzComplex n (polyOfReal p)
  have hpC := (polyOfReal_mem_harmonicSubmodule_iff (n := n + n)).2 hp
  rw [mem_harmonicSubmodule] at hpC
  have hPr : hzReal n P = polyOfReal p := hzReal_hzComplex _
  have hPh : P.IsHomogeneous k := isHomogeneous_hzComplex hpC.1
  have hL : hzLapOp n P = 0 := by
    apply hzReal_injective
    have h := polyLaplacian_hzReal P
    rw [hPr, hpC.2] at h
    rw [map_zero]
    exact (smul_eq_zero.1 h.symm).resolve_left (by norm_num)
  refine ⟨fun a => hzBihomProj n a (k - a) P, fun a => ⟨hzBihomProj_mem _ _ _, ?_⟩,
    fun x => ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    by_cases h0 : a = 0 ∨ k - a = 0
    · exact (hzLapOp_mem_hzBihom (hzBihomProj_mem a (k - a) P)).2 h0
    · show hzLapOp n (hzBihomProj n a (k - a) P) = 0
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', hb'⟩ : ∃ b', k - (a' + 1) = b' + 1 := ⟨k - (a' + 1) - 1, by omega⟩
      rw [hb', ← hzBihomProj_hzLapOp, hL, map_zero]
  · rw [← hzFn_sum, sum_hzBihomProj hPh, ← eval_hzReal, hPr, eval_polyOfReal]

/-! ## Homogeneity and the circle action -/

private theorem hzPt_smul (r : ℝ) (x : Fin (n + n) → ℝ) :
    hzPt (hzX (r • x)) = (r : ℂ) • hzPt (hzX x) := by
  funext i
  induction i using Fin.addCases with
  | left j => simp [hzPt_castAdd, hzX, Complex.ext_iff]
  | right j => simp [hzPt_natAdd, hzX, Complex.ext_iff, -Fin.natAdd_eq_addNat]

/-- **Homogeneity**: `P(rz) = r^{a+b} P(z)` for real `r`, `P` of bidegree `(a, b)`. -/
theorem hzFn_smul {a b : ℕ} {P : HZPoly n} (hP : P ∈ hzBihom n a b) (r : ℝ)
    (x : Fin (n + n) → ℝ) : hzFn P (r • x) = (r : ℂ) ^ (a + b) * hzFn P x := by
  rw [hzFn, hzPt_smul, (isHomogeneous_of_mem_hzBihom hP).eval_smul]; rfl

/-- The rotation by `θ` in each plane `(xⱼ, x_{n+j})`: `z ↦ e^{iθ} z`. -/
def hzPhase (θ : ℝ) (x : Fin (n + n) → ℝ) : Fin (n + n) → ℝ :=
  Fin.addCases (fun j => Real.cos θ * x (Fin.castAdd n j) - Real.sin θ * x (Fin.natAdd n j))
    (fun j => Real.sin θ * x (Fin.castAdd n j) + Real.cos θ * x (Fin.natAdd n j))

private theorem hzX_hzPhase (θ : ℝ) (x : Fin (n + n) → ℝ) (j : Fin n) :
    hzX (hzPhase θ x) j = Complex.exp (θ * Complex.I) * hzX x j := by
  rw [Complex.exp_mul_I]
  apply Complex.ext
  · simp [hzX, hzPhase, ← Complex.ofReal_cos, ← Complex.ofReal_sin, -Fin.natAdd_eq_addNat]
  · simp [hzX, hzPhase, ← Complex.ofReal_cos, ← Complex.ofReal_sin, -Fin.natAdd_eq_addNat]
    ring

private theorem hzPt_hzPhase (θ : ℝ) (x : Fin (n + n) → ℝ) :
    hzPt (hzX (hzPhase θ x)) = fun i => Fin.addCases
      (fun j => Complex.exp (θ * Complex.I) * hzPt (hzX x) (Fin.castAdd n j))
      (fun j => Complex.exp (-(θ * Complex.I)) * hzPt (hzX x) (Fin.natAdd n j)) i := by
  funext i
  induction i using Fin.addCases with
  | left j => simp [hzPt_castAdd, hzX_hzPhase]
  | right j =>
    simp only [hzPt_natAdd, hzX_hzPhase, Fin.addCases_right, map_mul]
    congr 1
    rw [← Complex.exp_conj]
    simp [Complex.conj_ofReal]

/-- **The circle action**: `P(e^{iθ}z) = e^{i(a−b)θ} P(z)` for `P` of bidegree `(a, b)`. -/
theorem hzFn_phase {a b : ℕ} {P : HZPoly n} (hP : P ∈ hzBihom n a b) (θ : ℝ)
    (x : Fin (n + n) → ℝ) :
    hzFn P (hzPhase θ x) = Complex.exp (((a : ℤ) - b : ℤ) * (θ * Complex.I)) * hzFn P x := by
  rw [hzFn, hzFn, hzPt_hzPhase, P.as_sum, eval_sum, eval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have h := (mem_hzBihom_iff.1 hP) μ hμ
  simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_add,
    Fin.addCases_left, Fin.addCases_right, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← h.1, ← h.2, degZ, degZc]
  generalize (∑ j : Fin n, μ (Fin.castAdd n j)) = A
  generalize (∑ j : Fin n, μ (Fin.natAdd n j)) = B
  have : Complex.exp ((((A : ℤ) - B : ℤ) : ℂ) * (θ * Complex.I)) =
      Complex.exp ((A : ℂ) * (θ * Complex.I)) * Complex.exp ((B : ℂ) * -(θ * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]
  ring

end ClassicalAnalysis
