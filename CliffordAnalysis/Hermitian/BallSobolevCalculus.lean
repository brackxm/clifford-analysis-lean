/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.BallCompletedCalculus
public import CliffordAnalysis.Spherical.BallSobolevZeroTrace

/-!
# The operator calculus of [ABBDeSMS14] on the Sobolev scales of the unit ball

The circulant matrix distributions `V = BallMatDist n` on the unit ball `B` of `ℝ^{2n}` with the
scales `W₂ᵏ(B)` (`ballMatSobolev`) and `W₂^{k−½}(∂B)` (`sphereMatSobolev`) carry every hypothesis
of `ClassicalAnalysis.DirichletCalculus` (`ballSobolevDirichletCalculus`), with the paper's
constant `c = (−1)^{n(n+1)/2}(2i)ⁿ`:

* `symZ`, `symZd`, `symM`, `matEval_ballMatD` — **`𝒟` by its symbol**, `⟨𝒟U, φ⟩ = −∑ᵢ Mᵢ⟨U, ∂ᵢφ⟩`;
  `conj_mul_symZ`, `conj_mul_symZd`, `circIp_symM` — **the symbol is adjoint to the swapped
  symbol** for the pointwise pairing `(a, b) ↦` first row of `a† b` (`circIp`), the pointwise form
  of `(𝒟)† = σ𝒟`;
* `ballIpV` — **the pairing `⟨U, V⟩ = ∫_B U† V`** through the `L²(B)` coordinates (`matCoord`),
  extended along a complement of `W₂⁰(B)`; `ballIpV_self` — its definiteness (the real scalar
  part of `⟨U, U⟩` is the sum of the squared coordinate norms);
* `ballIpV_green` — **Stokes' formula `⟨U, 𝒟S⟩ = 0`** for `𝒟U = 0`, `U ∈ W₂⁰(B)`, and
  `S ∈ W₂¹(B)` with `tr S = 0`: by the symbol, each coordinate is `∑ᵢ ⟨Gᵢ, ∂ᵢs⟩` for a field of
  weak divergence `0` (`sum_inner_ballPartial_eq_zero`);
* `ballMatLaplace_unique`, `ballMatLaplace_exists_zero` — **the Dirichlet problem for `Δ`**:
  uniqueness in `W₂¹(B)` and existence in `W̊₂¹(B)` for `ΔZ = 4σ𝒟U`, `U ∈ W₂⁰(B)`, coordinatewise
  (`eq_zero_of_isBallWeakLaplacian`, `exists_ballDirichlet_div`);
* `ballSobolevDirichletCalculus` — **the calculus on the ball**: with `T_B`, `C_{∂B}`, `H`, `trExt`
  of `Hermitian/BallCompletedCalculus.lean`, so [ABBDeSMS14] Theorems 5–7 hold on the ball for
  Sobolev data;
* `ballMat_dirichlet_dirac`, `ballMat_bergman_decomposition`, `ballMat_dirichlet_dirac_sq` —
  **[ABBDeSMS14] Theorems 5–7 on the ball, stated without the calculus**: the first-order problem,
  the Bergman projection `ℙ` characterized by the splitting `U = ℙU + 𝒟S` and equal to
  `C(tr T C)⁻¹ tr T`, and the second-order problem with `ℙ𝒟H`, `ℚT F` given by such splittings
  (the paper's headline theorems).

[ABBDeSMS14] on the ball; see the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis

open scoped TensorProduct Distributions

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "Ix" => Finset (Fin (n + 1 + n + 1))
local notation "𝔇" => 𝓓(ballOpens (n + 1 + n + 1), ℝ)
local notation "L2B" => BallL2 (n + 1 + n + 1)
local notation "Ξ" => Bool × Bool × Finset (Fin (n + 1 + n + 1))
local notation "𝔠" => complexCliffordConj (n + 1 + n + 1)

/-! ## The symbol of `𝒟` -/

variable (n) in
/-- The rotation `a ↦ s a s̄` of the values by the spin element `s_J`, complexified. -/
abbrev adJ : 𝔸 →ₗ[ℂ] 𝔸 := (spinAd (sJSpin n)).baseChange ℂ

variable (n) in
/-- The rotation `a ↦ s̄ a s` of the values, complexified. -/
abbrev adJ' : 𝔸 →ₗ[ℂ] 𝔸 := (spinAd (star (sJSpin n))).baseChange ℂ

/-- **The symbol of `∂_Z`** in the direction `eᵢ`: `a ↦ −¼(eᵢa − i s_J(eᵢ(s̄_J a s_J))s̄_J)`. -/
def symZ (i : Fin (n + 1 + n + 1)) : 𝔸 →ₗ[ℂ] 𝔸 :=
  (-(1 / 4 : ℂ)) • (LinearMap.mulLeft ℂ (ballGen i) -
    Complex.I • (adJ n ∘ₗ LinearMap.mulLeft ℂ (ballGen i) ∘ₗ adJ' n))

/-- **The symbol of `∂_{Z†}`** in the direction `eᵢ`: `a ↦ ¼(eᵢa + i s_J(eᵢ(s̄_J a s_J))s̄_J)`. -/
def symZd (i : Fin (n + 1 + n + 1)) : 𝔸 →ₗ[ℂ] 𝔸 :=
  (1 / 4 : ℂ) • (LinearMap.mulLeft ℂ (ballGen i) +
    Complex.I • (adJ n ∘ₗ LinearMap.mulLeft ℂ (ballGen i) ∘ₗ adJ' n))

private theorem ballDistDiracX_apply (T : BallDist n) (φ : 𝔇) :
    ballDistDiracX n T φ = -∑ i, ballGen i * T (testDeriv _ i φ) := by
  simp [ballDistDiracX, ballDistLmul, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => map_neg (LinearMap.mulLeft ℝ (ballGen i)) _

private theorem ballDistDiracJ_apply (T : BallDist n) (φ : 𝔇) :
    ballDistDiracJ n T φ = -∑ i, adJ n (ballGen i * adJ' n (T (testDeriv _ i φ))) := by
  simp only [ballDistDiracJ, LinearMap.comp_apply, ballDistAd, valMap_apply, ballDistDiracX_apply]
  rw [map_neg, map_sum]

/-- **`∂_Z` by its symbol**: `⟨∂_Z T, φ⟩ = −∑ᵢ Zᵢ⟨T, ∂ᵢφ⟩`. -/
private theorem ballDistDZ_apply (T : BallDist n) (φ : 𝔇) :
    ballDistDZ n T φ = -∑ i, symZ i (T (testDeriv _ i φ)) := by
  simp only [ballDistDZ, LinearMap.smul_apply, LinearMap.sub_apply, ballDistDiracX_apply,
    ballDistDiracJ_apply, symZ, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, smul_neg, smul_sub, ← Finset.smul_sum, Finset.sum_sub_distrib]
  module

/-- **`∂_{Z†}` by its symbol**: `⟨∂_{Z†} T, φ⟩ = −∑ᵢ Z†ᵢ⟨T, ∂ᵢφ⟩`. -/
private theorem ballDistDZd_apply (T : BallDist n) (φ : 𝔇) :
    ballDistDZd n T φ = -∑ i, symZd i (T (testDeriv _ i φ)) := by
  simp only [ballDistDZd, LinearMap.smul_apply, LinearMap.add_apply, ballDistDiracX_apply,
    ballDistDiracJ_apply, symZd, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, smul_neg, smul_add, ← Finset.smul_sum, Finset.sum_add_distrib]
  module

/-- **The symbol of `𝒟_{(Z,Z†)}`** in the direction `eᵢ`, on first rows. -/
def symM (i : Fin (n + 1 + n + 1)) : 𝔸 × 𝔸 →ₗ[ℂ] 𝔸 × 𝔸 :=
  LinearMap.prod (symZ i ∘ₗ LinearMap.fst ℂ _ _ + symZd i ∘ₗ LinearMap.snd ℂ _ _)
    (symZd i ∘ₗ LinearMap.fst ℂ _ _ + symZ i ∘ₗ LinearMap.snd ℂ _ _)

/-- The values of a matrix distribution at a test function. -/
def matEval (U : BallMatDist n) (φ : 𝔇) : 𝔸 × 𝔸 := (U.1 φ, U.2 φ)

/-- **`𝒟` by its symbol**: `⟨𝒟U, φ⟩ = −∑ᵢ Mᵢ⟨U, ∂ᵢφ⟩`. -/
theorem matEval_ballMatD (U : BallMatDist n) (φ : 𝔇) :
    matEval (ballMatD n U) φ = -∑ i, symM i (matEval U (testDeriv _ i φ)) := by
  have h1 : (ballMatD n U).1 = ballDistDZ n U.1 + ballDistDZd n U.2 := rfl
  have h2 : (ballMatD n U).2 = ballDistDZd n U.1 + ballDistDZ n U.2 := rfl
  have hM : ∀ i (a : 𝔸 × 𝔸), symM i a = (symZ i a.1 + symZd i a.2, symZd i a.1 + symZ i a.2) :=
    fun _ _ => rfl
  refine Prod.ext ?_ ?_
  · simp only [matEval, h1, LinearMap.add_apply, ballDistDZ_apply, ballDistDZd_apply, Prod.fst_neg,
      Prod.fst_sum, hM]
    rw [← neg_add, ← Finset.sum_add_distrib]
  · simp only [matEval, h2, LinearMap.add_apply, ballDistDZ_apply, ballDistDZd_apply, Prod.snd_neg,
      Prod.snd_sum, hM]
    rw [← neg_add, ← Finset.sum_add_distrib]

/-! ## The conjugation and the symbol -/

private theorem conj_ballGen (i : Fin (n + 1 + n + 1)) : 𝔠 (ballGen i) = -ballGen i := by
  rw [ballGen, complexCliffordConj_tmul, map_one, cliffordConj_ι, TensorProduct.tmul_neg]

private theorem adJ_mul_adJ' (g a : 𝔸) : adJ n (g * adJ' n a) = adJ n g * a := by
  have hs : ((sJSpin n : ℛ)) * star (sJSpin n : ℛ) = 1 := spinGroup.coe_mul_star_self _
  induction g using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | tmul c r =>
    induction a using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, mul_add]
    | tmul d t =>
      simp only [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, spinAd_apply,
        spinGroup.coe_star, star_star]
      congr 1
      rw [show (sJSpin n : ℛ) * (r * (star (sJSpin n : ℛ) * t * (sJSpin n : ℛ))) *
          star (sJSpin n : ℛ) = (sJSpin n : ℛ) * r * star (sJSpin n : ℛ) * t *
            ((sJSpin n : ℛ) * star (sJSpin n : ℛ)) by noncomm_ring, hs, mul_one]

private theorem conj_adJ_ballGen (i : Fin (n + 1 + n + 1)) :
    𝔠 (adJ n (ballGen i)) = -adJ n (ballGen i) := by
  rw [ballGen, LinearMap.baseChange_tmul, complexCliffordConj_tmul, map_one, spinAd_apply,
    cliffordConj_mul, cliffordConj_mul, cliffordConj_ι, cliffordConj_eq_star, cliffordConj_eq_star,
    star_star, ← TensorProduct.tmul_neg]
  congr 1
  noncomm_ring

/-- Left multiplication by a conjugation-odd element moves across the conjugation. -/
private theorem conj_mul_mul_of_odd {w : 𝔸} (hw : 𝔠 w = -w) (x y : 𝔸) :
    𝔠 x * (w * y) = -(𝔠 (w * x) * y) := by
  rw [complexCliffordConj_mul, hw, mul_assoc, show -w * y = -(w * y) from
    map_neg (LinearMap.mulRight ℝ y) w, show 𝔠 x * -(w * y) = -(𝔠 x * (w * y)) from
    map_neg (LinearMap.mulLeft ℝ (𝔠 x)) _, neg_neg]

private theorem symZ_apply (i : Fin (n + 1 + n + 1)) (a : 𝔸) :
    symZ i a = (-(1 / 4 : ℂ)) • (ballGen i * a - Complex.I • (adJ n (ballGen i) * a)) := by
  simp [symZ, adJ_mul_adJ']

private theorem symZd_apply (i : Fin (n + 1 + n + 1)) (a : 𝔸) :
    symZd i a = (1 / 4 : ℂ) • (ballGen i * a + Complex.I • (adJ n (ballGen i) * a)) := by
  simp [symZd, adJ_mul_adJ']

/-- **`Ā (Zᵢ b) = (Z†ᵢ a)‾ b`**: the symbol of `∂_Z` is adjoint to that of `∂_{Z†}`. -/
theorem conj_mul_symZ (i : Fin (n + 1 + n + 1)) (x y : 𝔸) :
    𝔠 x * symZ i y = 𝔠 (symZd i x) * y := by
  have h1 := conj_mul_mul_of_odd (conj_ballGen i) x y
  have h2 := conj_mul_mul_of_odd (conj_adJ_ballGen i) x y
  rw [symZ_apply, symZd_apply, mul_smul_comm, mul_sub, mul_smul_comm, h1, h2, complexCliffordConj_complex_smul, map_add,
    complexCliffordConj_complex_smul, smul_mul_assoc, add_mul, smul_mul_assoc]
  simp only [map_div₀, map_one, map_ofNat, Complex.conj_I]
  module

/-- **`Ā (Z†ᵢ b) = (Zᵢ a)‾ b`**. -/
theorem conj_mul_symZd (i : Fin (n + 1 + n + 1)) (x y : 𝔸) :
    𝔠 x * symZd i y = 𝔠 (symZ i x) * y := by
  have h1 := conj_mul_mul_of_odd (conj_ballGen i) x y
  have h2 := conj_mul_mul_of_odd (conj_adJ_ballGen i) x y
  rw [symZ_apply, symZd_apply, mul_smul_comm, mul_add, mul_smul_comm, h1, h2, complexCliffordConj_complex_smul, map_sub,
    complexCliffordConj_complex_smul, smul_mul_assoc, sub_mul, smul_mul_assoc]
  simp only [map_neg, map_div₀, map_one, map_ofNat, Complex.conj_I]
  module


private theorem complexCliffordCoord_cBasisVec (b : Bool) (A S : Ix) :
    complexCliffordCoord _ S (cBasisVec n b A) = if S = A then cond b Complex.I 1 else 0 := by
  apply Complex.ext
  · rw [← (euclideanCliffordCoordinateEquiv_complexify _ _).1, ← cCoord_false_apply, cCoord_cBasisVec]
    by_cases h : S = A
    · subst h; cases b <;> simp
    · have h' : ¬A = S := fun e => h e.symm
      cases b <;> simp [h, h']
  · rw [← (euclideanCliffordCoordinateEquiv_complexify _ _).2, ← cCoord_true_apply, cCoord_cBasisVec]
    by_cases h : S = A
    · subst h; cases b <;> simp
    · have h' : ¬A = S := fun e => h e.symm
      cases b <;> simp [h, h']

/-- **The real scalar part of `x̄ e`** for a basis vector `e` is the coordinate of `x`. -/
private theorem cCoord_conj_mul_cBasisVec (x : 𝔸) (b : Bool) (A : Ix) :
    cCoord n false ∅ (𝔠 x * cBasisVec n b A) = cCoord n b A x := by
  rw [cCoord_false_apply, (euclideanCliffordCoordinateEquiv_complexify _ _).1, complexCliffordCoord_empty_conj_mul]
  simp only [complexCliffordCoord_cBasisVec, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  cases b
  · simp [cCoord_false_apply, (euclideanCliffordCoordinateEquiv_complexify x A).1]
  · simp [cCoord_true_apply, (euclideanCliffordCoordinateEquiv_complexify x A).2]


/-! ## The real coordinates of the values of a matrix distribution -/

/-- The real basis of `ℂ_{2n} × ℂ_{2n}`: `cBasisVec` in the entry `ξ.1`. -/
def matVec (ξ : Ξ) : 𝔸 × 𝔸 :=
  cond ξ.1 (0, cBasisVec n ξ.2.1 ξ.2.2) (cBasisVec n ξ.2.1 ξ.2.2, 0)

/-- The dual coordinates. -/
def matVecCoord (ξ : Ξ) : 𝔸 × 𝔸 →ₗ[ℝ] ℝ :=
  cCoord n ξ.2.1 ξ.2.2 ∘ₗ cond ξ.1 (LinearMap.snd ℝ 𝔸 𝔸) (LinearMap.fst ℝ 𝔸 𝔸)

private theorem matVecCoord_matVec (ξ η : Ξ) :
    matVecCoord η (matVec (n := n) ξ) = if ξ = η then 1 else 0 := by
  obtain ⟨i, b, A⟩ := ξ
  obtain ⟨j, b', B⟩ := η
  cases i <;> cases j <;>
    simp [matVec, matVecCoord, cCoord_cBasisVec]

private theorem sum_matVecCoord_smul (y : 𝔸 × 𝔸) : ∑ ξ : Ξ, matVecCoord ξ y • matVec ξ = y := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, matVec, matVecCoord, Bool.cond_true,
      Bool.cond_false, LinearMap.comp_apply, LinearMap.fst_apply, smul_zero, Finset.sum_const_zero,
      zero_add]
    exact sum_cCoord_smul y.1
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, matVec, matVecCoord, Bool.cond_true,
      Bool.cond_false, LinearMap.comp_apply, LinearMap.snd_apply, smul_zero, Finset.sum_const_zero,
      add_zero]
    exact sum_cCoord_smul y.2

private theorem ext_matVecCoord {y y' : 𝔸 × 𝔸} (h : ∀ ξ : Ξ, matVecCoord ξ y = matVecCoord ξ y') :
    y = y' := by
  rw [← sum_matVecCoord_smul y, ← sum_matVecCoord_smul y']
  simp only [h]

/-- The values of a matrix distribution of `W₂ᵏ(B)` in its `L²(B)` coordinates. -/
private theorem matVecCoord_matEval {k : ℕ} {U : BallMatDist n} (hU : U ∈ ballMatSobolev n k)
    (ξ : Ξ) (φ : 𝔇) : matVecCoord ξ (matEval U φ) = ballDist (matCoord U ξ) φ := by
  obtain ⟨i, b, A⟩ := ξ
  cases i <;> exact LinearMap.congr_fun (cCoord_comp_matEntry hU _) φ

/-- Two matrix distributions with the same values agree. -/
private theorem ext_matEval {U U' : BallMatDist n}
    (h : ∀ φ (ξ : Ξ), matVecCoord ξ (matEval U φ) = matVecCoord ξ (matEval U' φ)) : U = U' := by
  have h' : ∀ φ, matEval U φ = matEval U' φ := fun φ => ext_matVecCoord (h φ)
  exact Prod.ext (LinearMap.ext fun φ => congrArg Prod.fst (h' φ))
    (LinearMap.ext fun φ => congrArg Prod.snd (h' φ))

/-- **The `L²(B)` extension of a matrix distribution of `W₂⁰(B)`**: `g ↦ ∫_B g U`. -/
def matExt (U : BallMatDist n) : L2B →ₗ[ℝ] 𝔸 × 𝔸 :=
  ∑ ξ : Ξ, (innerₗ L2B (matCoord U ξ)).smulRight (matVec ξ)

private theorem matExt_apply (U : BallMatDist n) (g : L2B) :
    matExt U g = ∑ ξ : Ξ, inner ℝ (matCoord U ξ) g • matVec ξ := by
  simp [matExt, LinearMap.sum_apply]

/-- A real functional of the extension is the pairing with an element of `L²(B)`. -/
private theorem functional_matExt (Φ : 𝔸 × 𝔸 →ₗ[ℝ] ℝ) (U : BallMatDist n) (g : L2B) :
    Φ (matExt U g) = inner ℝ (∑ ξ : Ξ, Φ (matVec ξ) • matCoord U ξ) g := by
  rw [matExt_apply, map_sum, sum_inner]
  exact Finset.sum_congr rfl fun ξ _ => by rw [map_smul, inner_smul_left, smul_eq_mul]; simp [mul_comm]

private theorem matVecCoord_matExt (U : BallMatDist n) (η : Ξ) (g : L2B) :
    matVecCoord η (matExt U g) = inner ℝ (matCoord U η) g := by
  rw [matExt_apply, map_sum, Finset.sum_eq_single η]
  · rw [map_smul, matVecCoord_matVec]; simp
  · intro ξ _ hξ
    rw [map_smul, matVecCoord_matVec]; simp [hξ]
  · intro h; exact absurd (Finset.mem_univ η) h

private theorem matEval_eq_matExt {k : ℕ} {U : BallMatDist n} (hU : U ∈ ballMatSobolev n k)
    (φ : 𝔇) : matEval U φ = matExt U (testLp φ) := by
  refine ext_matVecCoord fun η => ?_
  rw [matVecCoord_matEval hU, matVecCoord_matExt, ballDist_apply_inner]

private theorem ballTrace_eq_zero_of_comp {T : ballDistSobolev n 1} (hT : ballDistTrace n T = 0)
    {b : Bool} {A : Ix} {f : L2B} (hf : f ∈ ballSobolev 1)
    (e : cCoord n b A ∘ₗ (T : BallDist n) = ballDist f) : ballTrace (by omega) 0 ⟨f, hf⟩ = 0 := by
  have h := comp_ballDistTraceFun T (cCoord n b A) hf e
  rw [← ballDistTrace_apply, hT, LinearMap.comp_zero] at h
  have hg := LinearMap.congr_fun h (ballTrace (N := n + 1 + n + 1) (by omega) 0 ⟨f, hf⟩)
  simp only [LinearMap.zero_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hg
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hg.symm)

/-- The coordinates of an element of `W₂¹(B)` with vanishing trace have vanishing traces. -/
private theorem ballTrace_matCoord {S : BallMatDist n} (hS : S ∈ ballMatSobolev n 1)
    (htr : ballMatTr n S = 0) (ζ : Ξ) :
    ballTrace (by omega) 0 ⟨matCoord S ζ, matCoord_mem hS ζ⟩ = 0 := by
  rw [ballMatTr_of_mem hS] at htr
  obtain ⟨i, b, A⟩ := ζ
  cases i
  · exact ballTrace_eq_zero_of_comp (congrArg Prod.fst htr) _ (cCoord_comp_matEntry hS (false, b, A))
  · exact ballTrace_eq_zero_of_comp (congrArg Prod.snd htr) _ (cCoord_comp_matEntry hS (true, b, A))

private theorem ballDistTrace_eq_zero_of_coord {T : ballDistSobolev n 1}
    (h : ∀ b A, ∃ (f : L2B) (hf : f ∈ ballSobolev 1),
      cCoord n b A ∘ₗ (T : BallDist n) = ballDist f ∧ ballTrace (by omega) 0 ⟨f, hf⟩ = 0) :
    ballDistTrace n T = 0 := by
  refine ext_cCoord fun b A => ?_
  obtain ⟨f, hf, e, h0⟩ := h b A
  rw [ballDistTrace_apply, comp_ballDistTraceFun T _ hf e, h0, map_zero, LinearMap.comp_zero]

/-- A matrix distribution with coordinates in `W₂¹(B)` of vanishing traces has vanishing trace. -/
private theorem ballMatTr_matAssemble {F : Ξ → L2B} (hF : ∀ ξ, F ξ ∈ ballSobolev 1)
    (htr : ∀ ξ, ballTrace (by omega) 0 ⟨F ξ, hF ξ⟩ = 0) : ballMatTr n (matAssemble F) = 0 := by
  have hm : matAssemble F ∈ ballMatSobolev n 1 := matAssemble_mem hF
  have hc : ∀ ξ, cCoord n ξ.2.1 ξ.2.2 ∘ₗ matEntry (matAssemble F) ξ.1 = ballDist (F ξ) := fun ξ => by
    rw [cCoord_comp_matEntry hm ξ, matCoord_matAssemble]
  rw [ballMatTr_of_mem hm]
  exact Prod.ext (ballDistTrace_eq_zero_of_coord fun b A => ⟨_, hF (false, b, A), hc (false, b, A),
    htr _⟩) (ballDistTrace_eq_zero_of_coord fun b A => ⟨_, hF (true, b, A), hc (true, b, A), htr _⟩)

private theorem matAssemble_zero : matAssemble (n := n) (fun _ => 0) = 0 := by
  simp [matAssemble, cAssemble]

/-! ## The pairing `⟨U, V⟩ = ∫_B U† V` -/

/-- **The pointwise pairing** `(a, b) ↦` the first row of `[[a₁, a₂], [a₂, a₁]]† [[b₁, b₂], [b₂, b₁]]`,
`(ā₁b₁ + ā₂b₂, ā₁b₂ + ā₂b₁)`, real-bilinear. -/
def circIp : (𝔸 × 𝔸) →ₗ[ℝ] (𝔸 × 𝔸) →ₗ[ℝ] (𝔸 × 𝔸) :=
  LinearMap.mk₂ ℝ (fun a b => (𝔠 a.1 * b.1 + 𝔠 a.2 * b.2, 𝔠 a.1 * b.2 + 𝔠 a.2 * b.1))
    (fun a a' b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Prod.mk_add_mk]
      congr 1 <;> abel)
    (fun r a b => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_mul_assoc, Prod.smul_mk, smul_add])
    (fun a b b' => by
      simp only [Prod.fst_add, Prod.snd_add, mul_add, Prod.mk_add_mk]
      congr 1 <;> abel)
    (fun r a b => by
      simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, Prod.smul_mk, smul_add])

private theorem circIp_apply (a b : 𝔸 × 𝔸) :
    circIp a b = (𝔠 a.1 * b.1 + 𝔠 a.2 * b.2, 𝔠 a.1 * b.2 + 𝔠 a.2 * b.1) := rfl

/-- The swap of the two entries of a first row, real-linear. -/
def swapR : 𝔸 × 𝔸 →ₗ[ℝ] 𝔸 × 𝔸 := LinearMap.prod (LinearMap.snd ℝ 𝔸 𝔸) (LinearMap.fst ℝ 𝔸 𝔸)

private theorem swapR_apply (a : 𝔸 × 𝔸) : swapR a = (a.2, a.1) := rfl

/-- **`⟨a, Mᵢb⟩ = ⟨σMᵢa, b⟩`**: the symbol of `𝒟` is adjoint to the swapped symbol, the pointwise
form of `(𝒟)† = σ𝒟`. -/
theorem circIp_symM (i : Fin (n + 1 + n + 1)) (a b : 𝔸 × 𝔸) :
    circIp a (symM i b) = circIp (swapR (symM i a)) b := by
  have hM : ∀ c : 𝔸 × 𝔸, symM i c = (symZ i c.1 + symZd i c.2, symZd i c.1 + symZ i c.2) :=
    fun _ => rfl
  simp only [circIp_apply, hM, swapR_apply, mul_add, map_add, add_mul, conj_mul_symZ,
    conj_mul_symZd]
  refine Prod.ext ?_ ?_ <;> simp only <;> abel

variable (n) in
/-- The projection onto `W₂⁰(B)` along the complement of `isCompl_ballMatSobolev_zero`. -/
abbrev projW0 : BallMatDist n →ₗ[ℂ] ballMatSobolev n 0 :=
  (ballMatSobolev n 0).projectionOnto _ isCompl_ballMatSobolev_zero

private theorem projW0_of_mem {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 0) :
    (projW0 n U : BallMatDist n) = U := by
  rw [Submodule.projectionOnto_apply_of_mem_left _ hU]

/-- The pairing of two matrix distributions of `W₂⁰(B)` by their coordinates. -/
def ballIpFunV (U W : BallMatDist n) : 𝔸 × 𝔸 :=
  ∑ η : Ξ, circIp (matExt (projW0 n U : BallMatDist n) (matCoord (projW0 n W : BallMatDist n) η))
    (matVec η)

private theorem matExt_add {U U' : BallMatDist n} (hU : U ∈ ballMatSobolev n 0)
    (hU' : U' ∈ ballMatSobolev n 0) : matExt (U + U') = matExt U + matExt U' := by
  refine LinearMap.ext fun g => ?_
  simp only [matExt_apply, LinearMap.add_apply, matCoord_add hU hU', Pi.add_apply, inner_add_left,
    add_smul, Finset.sum_add_distrib]

theorem ballIpFunV_add_right (U W W' : BallMatDist n) :
    ballIpFunV U (W + W') = ballIpFunV U W + ballIpFunV U W' := by
  simp only [ballIpFunV, map_add, Submodule.coe_add,
    matCoord_add (projW0 n W).2 (projW0 n W').2, Pi.add_apply, LinearMap.add_apply,
    Finset.sum_add_distrib]

theorem ballIpFunV_add_left (U U' W : BallMatDist n) :
    ballIpFunV (U + U') W = ballIpFunV U W + ballIpFunV U' W := by
  simp only [ballIpFunV, map_add, Submodule.coe_add, matExt_add (projW0 n U).2 (projW0 n U').2,
    LinearMap.add_apply, Finset.sum_add_distrib]

/-- **The pairing** `⟨U, V⟩ = ∫_B U† V` of [ABBDeSMS14, §3.2] on the circulant matrix distributions:
by the `L²(B)` coordinates on `W₂⁰(B)`, through the projection onto `W₂⁰(B)` (only its values on
`W₂⁰(B)` enter the calculus); biadditive. -/
def ballIpV : BallMatDist n →+ BallMatDist n →+ 𝔸 × 𝔸 :=
  AddMonoidHom.mk' (fun U => AddMonoidHom.mk' (ballIpFunV U) (ballIpFunV_add_right U))
    fun U U' => AddMonoidHom.ext fun W => ballIpFunV_add_left U U' W

private theorem ballIpV_of_mem {U W : BallMatDist n} (hU : U ∈ ballMatSobolev n 0)
    (hW : W ∈ ballMatSobolev n 0) :
    ballIpV U W = ∑ η : Ξ, circIp (matExt U (matCoord W η)) (matVec η) := by
  change ballIpFunV U W = _
  rw [ballIpFunV, projW0_of_mem hU, projW0_of_mem hW]

/-- `⟨U, V⟩` is `∑ₖ ⟨U, hₖ⟩ yₖ` for any representation `⟨V, φ⟩ = ∑ₖ ⟨hₖ, φ⟩ yₖ` of the values. -/
private theorem ballIpV_eq_sum {U W : BallMatDist n} (hU : U ∈ ballMatSobolev n 0)
    (hW : W ∈ ballMatSobolev n 0) {ι κ : Type*} [Fintype ι] [Fintype κ] (h : ι → κ → L2B)
    (y : ι → κ → 𝔸 × 𝔸) (hrep : ∀ φ, matEval W φ = ∑ i, ∑ k, inner ℝ (h i k) (testLp φ) • y i k) :
    ballIpV U W = ∑ i, ∑ k, circIp (matExt U (h i k)) (y i k) := by
  have hc : ∀ η, matCoord W η = ∑ i, ∑ k, matVecCoord η (y i k) • h i k := fun η => by
    refine matCoord_eq (LinearMap.ext fun φ => ?_)
    have e := matVecCoord_matEval (k := 0) hW η φ
    rw [cCoord_comp_matEntry hW η, ← e, hrep φ, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, ballDist_apply_inner, smul_eq_mul, smul_eq_mul,
      mul_comm]
  rw [ballIpV_of_mem hU hW]
  simp only [hc, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← map_smul, ← map_sum]
  rw [sum_matVecCoord_smul]

/-- **The definiteness of the pairing on `W₂⁰(B)`**: the real scalar part of `⟨U, U⟩` is
`∑ ‖coordinates‖²`, so `⟨U, U⟩ = 0` forces `U = 0`. -/
theorem ballIpV_self {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 0) (h : ballIpV U U = 0) :
    U = 0 := by
  rw [ballIpV_of_mem hU hU] at h
  have hs : ∀ (a : 𝔸 × 𝔸) (η : Ξ),
      cCoord n false ∅ (circIp a (matVec η)).1 = matVecCoord η a := fun a η => by
    obtain ⟨i, b, A⟩ := η
    cases i <;> simp [circIp_apply, matVec, matVecCoord, cCoord_conj_mul_cBasisVec]
  have h1 := congrArg (fun y => cCoord n false ∅ y.1) h
  simp only [Prod.fst_sum, map_sum, hs, Prod.fst_zero, map_zero] at h1
  simp only [matVecCoord_matExt, real_inner_self_eq_norm_sq] at h1
  have h0 : ∀ ξ, matCoord U ξ = 0 := fun ξ => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ => sq_nonneg ‖matCoord U ξ‖).1 h1 ξ
      (Finset.mem_univ _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  rw [← matAssemble_matCoord hU, funext h0, matAssemble_zero]


/-! ## Stokes' formula against a function with vanishing trace -/

/-- The values of an element of `W₂⁰(B)` in its coordinates. -/
private theorem matEval_eq_sum {k : ℕ} {U : BallMatDist n} (hU : U ∈ ballMatSobolev n k) (φ : 𝔇) :
    matEval U φ = ∑ ξ : Ξ, ballDist (matCoord U ξ) φ • matVec ξ := by
  rw [← sum_matVecCoord_smul (matEval U φ)]
  simp only [matVecCoord_matEval hU]

/-- The symbol on a real combination of the basis. -/
private theorem symM_sum_smul (i : Fin (n + 1 + n + 1)) (c : Ξ → ℝ) :
    symM i (∑ ξ : Ξ, c ξ • matVec ξ) = ∑ ξ : Ξ, c ξ • symM i (matVec ξ) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun ξ _ => LinearMap.map_smul_of_tower _ _ _

/-- The weak derivative of a coordinate against a test function. -/
private theorem neg_ballDist_testDeriv {S : BallMatDist n} (hS : S ∈ ballMatSobolev n 1)
    (i : Fin (n + 1 + n + 1)) (ζ : Ξ) (φ : 𝔇) :
    -ballDist (matCoord S ζ) (testDeriv _ i φ) =
      inner ℝ (ballPartial i 0 ⟨matCoord S ζ, matCoord_mem hS ζ⟩ : L2B) (testLp φ) := by
  have hd := LinearMap.congr_fun (isBallWeakDeriv_ballPartial i 0 ⟨matCoord S ζ, matCoord_mem hS ζ⟩) φ
  rw [LinearMap.neg_apply, LinearMap.comp_apply] at hd
  rw [← ballDist_apply_inner, hd]

/-- One summand of `𝒟S` in coordinates. -/
private theorem neg_smul_symM {S : BallMatDist n} (hS : S ∈ ballMatSobolev n 1)
    (i : Fin (n + 1 + n + 1)) (ζ : Ξ) (φ : 𝔇) :
    -(ballDist (matCoord S ζ) (testDeriv _ i φ) • symM i (matVec ζ)) =
      inner ℝ (ballPartial i 0 ⟨matCoord S ζ, matCoord_mem hS ζ⟩ : L2B) (testLp φ) •
        symM i (matVec ζ) := by
  rw [← neg_smul, neg_ballDist_testDeriv hS]

/-- One direction of `𝒟S` in coordinates. -/
private theorem neg_symM_matEval_testDeriv {S : BallMatDist n} (hS : S ∈ ballMatSobolev n 1)
    (i : Fin (n + 1 + n + 1)) (φ : 𝔇) :
    -symM i (matEval S (testDeriv _ i φ)) = ∑ ζ : Ξ,
      inner ℝ (ballPartial i 0 ⟨matCoord S ζ, matCoord_mem hS ζ⟩ : L2B) (testLp φ) •
        symM i (matVec ζ) := by
  rw [matEval_eq_sum hS, symM_sum_smul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ζ _ => neg_smul_symM hS i ζ φ

/-- **`𝒟S` in coordinates**: `⟨𝒟S, φ⟩ = ∑ᵢ∑_ζ ⟨∂ᵢs_ζ, φ⟩ Mᵢe_ζ` for `S ∈ W₂¹(B)` with coordinates
`s_ζ`. -/
private theorem matEval_ballMatD_eq_sum {S : BallMatDist n} (hS : S ∈ ballMatSobolev n 1) (φ : 𝔇) :
    matEval (ballMatD n S) φ = ∑ i, ∑ ζ : Ξ,
      inner ℝ (ballPartial i 0 ⟨matCoord S ζ, matCoord_mem hS ζ⟩ : L2B) (testLp φ) •
        symM i (matVec ζ) := by
  rw [matEval_ballMatD, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => neg_symM_matEval_testDeriv hS i φ

/-- **Stokes' formula against a function with vanishing trace** ([ABBDeSMS14, Theorem 1] on the
ball): `⟨U, 𝒟S⟩ = 0` for `U ∈ W₂⁰(B)` with `𝒟U = 0` and `S ∈ W₂¹(B)` with `tr S = 0`. -/
theorem ballIpV_green {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 0) (hD : ballMatD n U = 0)
    {S : BallMatDist n} (hS : S ∈ ballMatSobolev n 1) (htr : ballMatTr n S = 0) :
    ballIpV U (ballMatD n S) = 0 := by
  have hDS : ballMatD n S ∈ ballMatSobolev n 0 := ballMatD_mem hS
  set d : Fin (n + 1 + n + 1) → Ξ → L2B :=
    fun i ζ => (ballPartial i 0 ⟨matCoord S ζ, matCoord_mem hS ζ⟩ : L2B)
  rw [ballIpV_eq_sum hU hDS d (fun i ζ => symM i (matVec ζ)) (matEval_ballMatD_eq_sum hS)]
  simp only [circIp_symM]
  refine ext_matVecCoord fun η => ?_
  simp only [map_zero, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ζ _ => ?_
  set Φ : Fin (n + 1 + n + 1) → 𝔸 × 𝔸 →ₗ[ℝ] ℝ := fun i =>
    matVecCoord η ∘ₗ circIp.flip (matVec ζ) ∘ₗ swapR ∘ₗ (symM i).restrictScalars ℝ
  have hΦ : ∀ i, matVecCoord η (circIp (swapR (symM i (matExt U (d i ζ)))) (matVec ζ)) =
      inner ℝ (∑ ξ : Ξ, Φ i (matVec ξ) • matCoord U ξ) (d i ζ) := fun i => by
    rw [← functional_matExt]; rfl
  simp only [hΦ]
  refine sum_inner_ballPartial_eq_zero (by omega) (fun φ => ?_) (matCoord_mem hS ζ)
    (ballTrace_matCoord hS htr ζ)
  have e : ∀ i, ballDist (∑ ξ : Ξ, Φ i (matVec ξ) • matCoord U ξ) (testDeriv _ i φ) =
      Φ i (matEval U (testDeriv _ i φ)) := fun i => by
    rw [ballDist_apply_inner, ← functional_matExt, matEval_eq_matExt hU]
  simp only [e]
  have h0 : ∑ i, symM i (matEval U (testDeriv _ i φ)) = 0 := by
    have h := matEval_ballMatD U φ
    rw [hD] at h
    exact neg_eq_zero.1 (h.symm.trans rfl)
  have : ∑ i, Φ i (matEval U (testDeriv _ i φ)) = (matVecCoord η ∘ₗ circIp.flip (matVec ζ) ∘ₗ swapR)
      ((∑ i, symM i (matEval U (testDeriv _ i φ)) : 𝔸 × 𝔸)) := by
    rw [map_sum]; rfl
  rw [this, h0, map_zero]

/-! ## The Dirichlet problem for `Δ` -/

private theorem matEval_ballMatLap (U : BallMatDist n) (φ : 𝔇) :
    matEval (ballMatLap n U) φ = matEval U (testLap _ φ) :=
  Prod.ext (ballDistLap_apply_eq U.1 φ) (ballDistLap_apply_eq U.2 φ)

/-- **Uniqueness for the Dirichlet problem for `Δ` in `W₂¹(B)`** — the field `laplace_unique`:
`ΔU = 0` and `tr U = 0` force `U = 0`. -/
theorem ballMatLaplace_unique {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 1)
    (htr : ballMatTr n U = 0) (hΔ : ballMatLap n U = 0) : U = 0 := by
  have h0 : ∀ ξ, matCoord U ξ = 0 := fun ξ => by
    refine eq_zero_of_isBallWeakLaplacian (by omega) (matCoord_mem hU ξ) (ballTrace_matCoord hU htr ξ)
      (LinearMap.ext fun φ => ?_)
    rw [map_zero, LinearMap.zero_apply, LinearMap.comp_apply, ← matVecCoord_matEval hU,
      ← matEval_ballMatLap, hΔ]
    exact (map_zero (matVecCoord ξ)).symm
  rw [← matAssemble_matCoord hU, funext h0, matAssemble_zero]

/-- **The Dirichlet problem `ΔZ = 4σ𝒟U`, `tr Z = 0` in `W₂¹(B)` for `U ∈ W₂⁰(B)`** — the field
`laplace_exists` at `k = 0`, coordinatewise from `exists_ballDirichlet_div`. -/
theorem ballMatLaplace_exists_zero {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 0) :
    ∃ Z ∈ ballMatSobolev n 1, ballMatTr n Z = 0 ∧
      ballMatLap n Z = (4 : ℂ) • ballMatSwap n (ballMatD n U) := by
  set Ψ : Ξ → Fin (n + 1 + n + 1) → 𝔸 × 𝔸 →ₗ[ℝ] ℝ := fun η i =>
    matVecCoord η ∘ₗ ((4 : ℂ) • swapR.restrictScalars ℝ) ∘ₗ (symM i).restrictScalars ℝ with hΨ
  choose z hz htz hΔz using fun η : Ξ =>
    exists_ballDirichlet_div (N := n + 1 + n + 1) (by omega)
      fun i => ∑ ξ : Ξ, Ψ η i (matVec ξ) • matCoord U ξ
  refine ⟨matAssemble z, matAssemble_mem hz, ballMatTr_matAssemble hz htz, ext_matEval fun φ η => ?_⟩
  rw [matEval_ballMatLap, matVecCoord_matEval (matAssemble_mem (k := 1) hz), matCoord_matAssemble]
  have h1 := LinearMap.congr_fun (hΔz η) φ
  rw [LinearMap.comp_apply] at h1
  rw [h1, LinearMap.neg_apply, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, ballDist_apply_inner, ← functional_matExt, ← matEval_eq_matExt hU]
  have e : matEval ((4 : ℂ) • ballMatSwap n (ballMatD n U)) φ =
      (4 : ℂ) • swapR (matEval (ballMatD n U) φ) := rfl
  rw [e, matEval_ballMatD, map_neg, smul_neg, map_neg, map_sum, Finset.smul_sum, map_sum]
  rfl

/-! ## The calculus -/

variable (n) in
/-- **The operator calculus of [ABBDeSMS14, §3] on the Sobolev scales of the unit ball**: every
hypothesis of `ClassicalAnalysis.DirichletCalculus` holds for the circulant matrix distributions on
the ball with the scales `W₂ᵏ(B)` and `W₂^{k−½}(S)`, the matrix Dirac operator, the Teodorescu
transform and the Cauchy integral of the ball extended by density, the trace, the Hilbert transform
read through the Plemelj formula, the pairing `∫_B U† V` and the paper's constant
`c = (−1)^{n(n+1)/2}(2i)ⁿ`. -/
def ballSobolevDirichletCalculus :
    DirichletCalculus (BallMatDist n) (SphereMatDist n) (𝔸 × 𝔸) where
  W := ballMatSobolev n
  Wb := sphereMatSobolev n
  D := ballMatD n
  Δ := ballMatLap n
  σ := ballMatSwap n
  T := ballTV n
  C := ballCV n
  tr := ballMatTr n
  trExt := ballTrExtV n
  H := ballHV n
  c := hermConst n
  ip := ballIpV
  c_ne_zero := hermConst_ne_zero
  W_succ_le := ballMatSobolev_succ_le
  σ_σ := ballMatSwap_ballMatSwap
  four_D_D := four_ballMatD_ballMatD
  D_mem _ _ hu := ballMatD_mem hu
  T_mem _ _ hu := ballTV_mem hu
  C_mem _ _ hg := ballCV_mem hg
  tr_mem _ _ hu := ballMatTr_mem hu
  exists_tr _ _ hg := exists_ballMatTr_eq hg
  borelPompeiu _ hu := ballBorelPompeiuV hu
  D_T _ hu := ballMatD_ballTV hu
  D_C _ hg := ballMatD_ballCV hg
  tr_C g _ := ballMatTr_ballCV g
  trExt_eq g _ := ballTrExtV_apply g
  H_H := ballHV_ballHV
  green _ hu hD _ hs htr := ballIpV_green hu hD hs htr
  ip_self _ hu h := ballIpV_self hu h
  laplace_unique _ hu htr hΔ := ballMatLaplace_unique hu htr hΔ
  laplace_exists k _ hu := match k with
    | 0 => ballMatLaplace_exists_zero hu
    | _ + 1 => ballMatLaplace_exists hu


/-! ## Theorems 5–7 on the ball, stated without the calculus -/

/-- `P u` is the kernel part `a` of any splitting `u = a + 𝒟s`, `𝒟a = 0`, `tr s = 0`. -/
private theorem bergman_eq_of_dirac {V B M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup M] (S : DirichletCalculus V B M) {u a s : V} (hu : u ∈ S.W 0)
    (ha : a ∈ S.W 0) (hDa : S.D a = 0) (hs : s ∈ S.W 1) (hts : S.tr s = 0) (h : u = a + S.D s) :
    S.bergman u = a := by
  obtain ⟨hP, hQ⟩ := S.bergman_mem hu
  have hDs : S.D s ∈ S.diracImage 0 := Submodule.mem_map.2 ⟨s, ⟨hs, hts⟩, rfl⟩
  have hm : a - S.bergman u ∈ S.kerW 0 ⊓ S.diracImage 0 := by
    refine ⟨Submodule.sub_mem _ ⟨ha, hDa⟩ hP, ?_⟩
    have e : a - S.bergman u = S.bergmanCompl u - S.D s := by
      rw [sub_eq_sub_iff_add_eq_add, ← h, add_comm]
      exact (S.bergman_add_compl u).symm
    rw [e]
    exact Submodule.sub_mem _ hQ hDs
  rw [S.inf_ker_eq_bot 0, Submodule.mem_bot, sub_eq_zero] at hm
  exact hm.symm

private theorem ballMatSobolev_of_le {k l : ℕ} (h : k ≤ l) {U : BallMatDist n}
    (hU : U ∈ ballMatSobolev n l) : U ∈ ballMatSobolev n k :=
  antitone_nat_of_succ_le (ballMatSobolev_succ_le (n := n)) h hU

private theorem sphereMatSobolev_one {k : ℕ} {G : SphereMatDist n}
    (hG : G ∈ sphereMatSobolev n (k + 1)) : G ∈ sphereMatSobolev n 1 := by
  obtain ⟨U, hU, rfl⟩ := exists_ballMatTr_eq hG
  exact ballMatTr_mem (k := 0) (ballMatSobolev_of_le (by omega) hU)

/-- **[ABBDeSMS14, Theorem 5], p. 10, on the unit ball `B` of `ℝ^{2n}` for Sobolev data**: for
`F ∈ W₂^{k+1}(B)` and `G ∈ W₂^{k+½}(∂B)` of circulant matrix distributions, `𝒟U = F` in `B`,
`U = G` on `∂B` has a solution in `W₂¹(B)` iff `P⁻_{∂B}[G] = c G − tr C_{∂B}[G] = tr T_B[F]`, and
every solution is `c⁻¹(C_{∂B}G + T_B F)` and lies in `W₂^{k+1}(B)`;
`c = (−1)^{n(n+1)/2}(2i)ⁿ`. -/
theorem ballMat_dirichlet_dirac {k : ℕ} {F : BallMatDist n} {G : SphereMatDist n}
    (hF : F ∈ ballMatSobolev n (k + 1)) (hG : G ∈ sphereMatSobolev n (k + 1)) :
    ((∃ U ∈ ballMatSobolev n 1, ballMatD n U = F ∧ ballMatTr n U = G) ↔
        hermConst n • G - ballMatTr n (ballCV n G) = ballMatTr n (ballTV n F)) ∧
      ∀ U ∈ ballMatSobolev n 1, ballMatD n U = F → ballMatTr n U = G →
        U = (hermConst n)⁻¹ • (ballCV n G + ballTV n F) ∧ U ∈ ballMatSobolev n (k + 1) := by
  set S := ballSobolevDirichletCalculus n
  have e : S.pMinus G = hermConst n • G - ballMatTr n (ballCV n G) := by
    have h1 := S.pPlus_add_pMinus G
    rw [S.pPlus_eq (sphereMatSobolev_one hG)] at h1
    exact eq_sub_of_add_eq' h1
  refine ⟨e ▸ S.exists_solution_iff hF hG, fun U hU hD ht => ⟨?_, ?_⟩⟩
  · exact S.solution_eq hU hD ht
  · exact S.solution_mem hU hD ht hF hG

/-- **[ABBDeSMS14, Theorem 7], p. 13, with Proposition 2, on the unit ball for Sobolev data**: a
`U ∈ W₂^{k+1}(B)` splits as `U = C_{∂B}g + 𝒟s` with `s ∈ W₂^{k+2}(B)`, `tr s = 0`, for every
`g ∈ W₂^{k+½}(∂B)` with `tr T_B C_{∂B} g = tr T_B U` — one exists in `im P⁺_{∂B}`,
`c g = tr C_{∂B} g` — and `C_{∂B}g ∈ W₂^{k+1}(B) ∩ ker 𝒟` is the kernel part `ℙ[U]` of every
splitting `U = A + 𝒟s`, `A ∈ L₂(B) ∩ ker 𝒟`, `s ∈ W₂¹(B)`, `tr s = 0`: so
`ℙ[U] = C_{∂B}(tr T_B C_{∂B})⁻¹ tr T_B[U]` and `ℚ[U] = U − ℙ[U]`. -/
theorem ballMat_bergman_decomposition {k : ℕ} {U : BallMatDist n}
    (hU : U ∈ ballMatSobolev n (k + 1)) :
    (∃ g ∈ sphereMatSobolev n (k + 1), hermConst n • g = ballMatTr n (ballCV n g) ∧
        ballMatTr n (ballTV n (ballCV n g)) = ballMatTr n (ballTV n U)) ∧
      ∀ g ∈ sphereMatSobolev n (k + 1),
        ballMatTr n (ballTV n (ballCV n g)) = ballMatTr n (ballTV n U) →
        ballCV n g ∈ ballMatSobolev n (k + 1) ∧ ballMatD n (ballCV n g) = 0 ∧
          (∃ s ∈ ballMatSobolev n (k + 2), ballMatTr n s = 0 ∧ U = ballCV n g + ballMatD n s) ∧
          ∀ A ∈ ballMatSobolev n 0, ∀ s ∈ ballMatSobolev n 1, ballMatD n A = 0 →
            ballMatTr n s = 0 → U = A + ballMatD n s → A = ballCV n g := by
  set S := ballSobolevDirichletCalculus n
  have hU0 : U ∈ ballMatSobolev n 0 := ballMatSobolev_of_le (Nat.zero_le _) hU
  obtain ⟨⟨hP, hDP⟩, hQ⟩ := S.bergman_mem hU
  obtain ⟨v, ⟨hv, htv⟩, hDv⟩ := Submodule.mem_map.1 hQ
  have hDP' : ballMatD n (S.bergman U) = 0 := hDP
  have htv' : ballMatTr n v = 0 := htv
  have hP1 : S.bergman U ∈ ballMatSobolev n 1 := ballMatSobolev_of_le (by omega) hP
  have hUv : U = S.bergman U + ballMatD n v := by
    rw [show ballMatD n v = S.bergmanCompl U from hDv]
    exact (S.bergman_add_compl U).symm
  -- `ℙ[U]` is the Cauchy integral of any `g` with `tr T C g = tr T U`
  have key : ∀ g ∈ sphereMatSobolev n (k + 1),
      ballMatTr n (ballTV n (ballCV n g)) = ballMatTr n (ballTV n U) → ballCV n g = S.bergman U := by
    intro g hg htg
    have hCg : ballCV n g ∈ ballMatSobolev n (k + 1) := ballCV_mem hg
    have hm : U - ballCV n g ∈ ballMatSobolev n 0 :=
      Submodule.sub_mem _ hU0 (ballMatSobolev_of_le (Nat.zero_le _) hCg)
    have h0 : S.tr (S.T (U - ballCV n g)) = 0 := by
      change ballMatTr n (ballTV n (U - ballCV n g)) = 0
      rw [map_sub, map_sub, htg, sub_self]
    obtain ⟨w, ⟨hw, htw⟩, hDw⟩ := Submodule.mem_map.1 ((S.tr_T_eq_zero_iff hm).1 h0)
    exact (bergman_eq_of_dirac S hU0 (ballMatSobolev_of_le (Nat.zero_le _) hCg)
      (ballMatD_ballCV (sphereMatSobolev_one hg)) hw htw
      (by rw [hDw]; abel)).symm
  refine ⟨⟨(hermConst n)⁻¹ • ballMatTr n (S.bergman U),
    Submodule.smul_mem _ _ (ballMatTr_mem hP), ?_⟩, fun g hg htg => ?_⟩
  · have hC : ballCV n ((hermConst n)⁻¹ • ballMatTr n (S.bergman U)) = S.bergman U := by
      have h := ballBorelPompeiuV hP1
      rw [hDP', map_zero, add_zero] at h
      rw [map_smul, h, smul_smul, inv_mul_cancel₀ hermConst_ne_zero, one_smul]
    rw [hC, smul_smul, mul_inv_cancel₀ hermConst_ne_zero, one_smul]
    refine ⟨rfl, ?_⟩
    have h0 : S.tr (S.T (S.bergmanCompl U)) = 0 :=
      (S.tr_T_eq_zero_iff (Submodule.sub_mem _ hU0 (ballMatSobolev_of_le (Nat.zero_le _) hP))).2
        (Submodule.mem_map.2 ⟨v, ⟨ballMatSobolev_of_le (by omega) hv, htv⟩, hDv⟩)
    have h1 := congrArg (fun W => ballMatTr n (ballTV n W)) (S.bergman_add_compl U)
    simp only [map_add] at h1
    change ballMatTr n (ballTV n (S.bergmanCompl U)) = 0 at h0
    rw [h0, add_zero] at h1
    exact h1
  · rw [key g hg htg]
    refine ⟨hP, hDP', ⟨v, hv, htv', hUv⟩, fun A hA s hs hDA hts h => ?_⟩
    exact (bergman_eq_of_dirac S hU0 hA hDA hs hts h).symm

/-- **[ABBDeSMS14, Theorem 6], p. 12, on the unit ball for Sobolev data**: for `F ∈ W₂ᵏ(B)` and
`H ∈ W₂^{k+2}(B)`, with the splittings `𝒟H = A + 𝒟s` and `T_B F = A' + 𝒟s'` of
`ballMat_bergman_decomposition` (`A, A' ∈ L₂(B) ∩ ker 𝒟`, `s, s' ∈ W₂¹(B)` of trace `0`, so
`A = ℙ[𝒟H]` and `𝒟s' = ℚ[T_B F]`),
`U = c⁻¹(C_{∂B}[tr H] + T_B A) + c⁻² T_B 𝒟s' ∈ W₂^{k+2}(B)` solves `𝒟²U = F` in `B`,
`U = tr H` on `∂B`, and it is the only solution in `W₂¹(B)`. -/
theorem ballMat_dirichlet_dirac_sq {k : ℕ} {F H A A' s s' : BallMatDist n}
    (hF : F ∈ ballMatSobolev n k) (hH : H ∈ ballMatSobolev n (k + 2))
    (hA : A ∈ ballMatSobolev n 0) (hDA : ballMatD n A = 0) (hs : s ∈ ballMatSobolev n 1)
    (hts : ballMatTr n s = 0) (hDH : ballMatD n H = A + ballMatD n s)
    (hA' : A' ∈ ballMatSobolev n 0) (hDA' : ballMatD n A' = 0) (hs' : s' ∈ ballMatSobolev n 1)
    (hts' : ballMatTr n s' = 0) (hTF : ballTV n F = A' + ballMatD n s') :
    ((hermConst n)⁻¹ • (ballCV n (ballMatTr n H) + ballTV n A) +
          ((hermConst n)⁻¹) ^ 2 • ballTV n (ballMatD n s') ∈ ballMatSobolev n (k + 2) ∧
      ballMatTr n ((hermConst n)⁻¹ • (ballCV n (ballMatTr n H) + ballTV n A) +
          ((hermConst n)⁻¹) ^ 2 • ballTV n (ballMatD n s')) = ballMatTr n H ∧
      ballMatD n (ballMatD n ((hermConst n)⁻¹ • (ballCV n (ballMatTr n H) + ballTV n A) +
          ((hermConst n)⁻¹) ^ 2 • ballTV n (ballMatD n s'))) = F) ∧
    ∀ U ∈ ballMatSobolev n 1, ballMatD n (ballMatD n U) = F → ballMatTr n U = ballMatTr n H →
      U = (hermConst n)⁻¹ • (ballCV n (ballMatTr n H) + ballTV n A) +
          ((hermConst n)⁻¹) ^ 2 • ballTV n (ballMatD n s') := by
  set S := ballSobolevDirichletCalculus n
  have hDH0 : ballMatD n H ∈ ballMatSobolev n 0 :=
    ballMatSobolev_of_le (Nat.zero_le _) (ballMatD_mem (k := k + 1) hH)
  have hF0 : F ∈ ballMatSobolev n 0 := ballMatSobolev_of_le (Nat.zero_le _) hF
  have hTF0 : ballTV n F ∈ ballMatSobolev n 0 :=
    ballMatSobolev_of_le (Nat.zero_le _) (ballTV_mem (k := 0) hF0)
  have hP : S.bergman (S.D H) = A := bergman_eq_of_dirac S hDH0 hA hDA hs hts hDH
  have hQ : S.bergmanCompl (S.T F) = ballMatD n s' := by
    have hB : S.bergman (S.T F) = A' := bergman_eq_of_dirac S hTF0 hA' hDA' hs' hts' hTF
    rw [DirichletCalculus.bergmanCompl, hB]
    change ballTV n F - A' = _
    rw [hTF, add_sub_cancel_left]
  have hsol := S.dirichlet2_solution hF hH rfl
  rw [hP, hQ] at hsol
  refine ⟨hsol, fun U hU hD ht => S.dirichlet2_unique hU
    (ballMatSobolev_of_le (by omega) hsol.1) hD hsol.2.2 ht hsol.2.1⟩

end CliffordAnalysis
