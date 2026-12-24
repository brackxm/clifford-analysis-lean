/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.BallPolynomialCore

/-!
# The operator calculus of [ABBDeSMS14] on the unit ball: the polynomial core

A concrete `ClassicalAnalysis.DirichletCalculus` (`ballDirichletCalculus`) on the unit ball `B`
of `ℝ^{2n}` (dimension `n + 1 + n + 1`), with the paper's constant `c = (−1)^{n(n+1)/2}(2i)ⁿ`
(`hermConst`) and the paper's operators restricted to circulant matrix functions with polynomial
entries (`BallV`, pairs of `hermPolyFun`): `𝒟 = 𝒟_{(Z,Z†)}` (`ballD`), `Δ = diag(Δ, Δ)`
(`ballLap`), the swap `σ`, the matrix Teodorescu transform `T_B` (`ballT`, equal in `B` to
`hermMatTeod`, `ballT_spec`), the trace on `∂B` (`ballTr`, onto `BallB`), the matrix Cauchy
integral `C_{∂B}` (`ballC`, equal in `B` to `matrixCauchy`, `ballC_spec`), and the Hilbert
transform read through the Plemelj formula, `H = 2c⁻¹ tr C − I` (`ballH`). Every scale `W k`,
`Wb k` is the whole polynomial space: polynomials lie in every Sobolev space of the ball, and
this is the dense core from which the calculus on the Sobolev scales of the ball is completed
(`Hermitian/BallCoreEmbedding.lean`, `Hermitian/BallCompletedCalculus.lean`,
`Hermitian/BallSobolevCalculus.lean`).

The fields are proved as follows: `4𝒟² = σΔ` from `∂_X² = ∂_{X|}² = −Δ`; Theorem 3 (`𝒟T = c`)
from `hermMatTeod_spec` on `B`, the derivatives of `T_B u` and of the polynomial `ballT u`
agreeing in the open ball; Borel–Pompeiu by the definition `C(tr u) = c u − T𝒟u` together with
`matrixCauchy_eq_sub_hermMatTeod`, which identifies it with the Cauchy integral; `𝒟C = 0` and
`H² = I` by operator algebra from these two; uniqueness and existence for the Dirichlet problem
of `Δ` from the polynomial Dirichlet problem on the ball (`eq_of_polynomialHarmonic_of_sphereRestrict_eq`,
`dirichletSolution`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis

open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "ℜ" => cliffordPolynomialRealize (n + 1 + n + 1)
local notation "𝔹" => unitBallDomain (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))
local notation "ℙ" => CliffordPolynomial (n + 1 + n + 1)

/-! ## Real operators through the polynomials -/

/-- The polynomial functions are the Clifford polynomials. -/
def polyEquiv : ℙ ≃ₗ[ℝ] realPolyFun n :=
  LinearEquiv.ofInjective ℜ (cliffordPolynomialRealize_injective _)

private theorem coe_polyEquiv (P : ℙ) : (polyEquiv P : 𝔼 → ℛ) = ℜ P := rfl

/-- A polynomial operator acting on the polynomial functions. -/
def liftOp (L : ℙ →ₗ[ℝ] ℙ) : realPolyFun n →ₗ[ℝ] realPolyFun n :=
  polyEquiv.toLinearMap ∘ₗ L ∘ₗ polyEquiv.symm.toLinearMap

private theorem coe_liftOp (L : ℙ →ₗ[ℝ] ℙ) {S : (𝔼 → ℛ) → (𝔼 → ℛ)} (hS : ∀ P, S (ℜ P) = ℜ (L P))
    (f : realPolyFun n) : (liftOp L f : 𝔼 → ℛ) = S f := by
  obtain ⟨P, rfl⟩ := polyEquiv.surjective f
  simp only [liftOp, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    coe_polyEquiv, hS]

/-- `a ↦ s a s̄` on the coefficients. -/
def rotP (s : 𝕊) : ℙ →ₗ[ℝ] ℙ := LinearMap.rTensor _ (spinAd s)

theorem realize_rotP (s : 𝕊) (P : ℙ) : ℜ (rotP s P) = fun x => spinAd s (ℜ P x) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    funext x
    rw [rotP, LinearMap.rTensor_tmul]
    change ℜ (CliffordPolynomial.tmul _ p) x = spinAd s (ℜ (CliffordPolynomial.tmul a p) x)
    rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, map_smul]
  | add P Q hP hQ =>
    funext x
    simp only [map_add, Pi.add_apply]
    rw [congrFun hP x, congrFun hQ x]

private theorem rotP_star_rotP (s : 𝕊) (P : ℙ) : rotP (star s) (rotP s P) = P := by
  apply cliffordPolynomialRealize_injective
  rw [realize_rotP, realize_rotP]
  funext x; rw [spinAd_star_spinAd]

private theorem rotP_rotP_star (s : 𝕊) (P : ℙ) : rotP s (rotP (star s) P) = P := by
  apply cliffordPolynomialRealize_injective
  rw [realize_rotP, realize_rotP]
  funext x; rw [spinAd_spinAd_star]

private theorem partial_rotP (s : 𝕊) (i : Fin (n + 1 + n + 1)) (P : ℙ) :
    polynomialPartialDerivative i (rotP s P) = rotP s (polynomialPartialDerivative i P) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    rw [rotP, LinearMap.rTensor_tmul]
    change polynomialPartialDerivative i (CliffordPolynomial.tmul _ p) =
      LinearMap.rTensor _ (spinAd s) (polynomialPartialDerivative i (CliffordPolynomial.tmul a p))
    rw [polynomialPartialDerivative_tmul, polynomialPartialDerivative_tmul]
    rfl
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]

private theorem laplacian_rotP (s : 𝕊) (P : ℙ) :
    polynomialLaplacian (rotP s P) = rotP s (polynomialLaplacian P) := by
  rw [polynomialLaplacian_eq_sum, polynomialLaplacian_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [partial_rotP, partial_rotP]

/-- The rotated polynomial Dirac operator `s ∂[s̄ · s] s̄`. -/
def rotDiracP (s : 𝕊) : ℙ →ₗ[ℝ] ℙ := rotP s ∘ₗ polynomialDiracLinearMap ∘ₗ rotP (star s)

private theorem rotDirac_realize (s : 𝕊) (P : ℙ) : rotDirac s (ℜ P) = ℜ (rotDiracP s P) := by
  simp only [rotDiracP, LinearMap.comp_apply, polynomialDiracLinearMap_apply, realize_rotP,
    ← smoothDirac_cliffordPolynomialRealize]
  funext x
  rfl

private theorem rotDiracP_sq (s : 𝕊) (P : ℙ) :
    rotDiracP s (rotDiracP s P) = -polynomialLaplacian P := by
  simp only [rotDiracP, LinearMap.comp_apply, polynomialDiracLinearMap_apply, rotP_star_rotP,
    polynomialDirac_sq, map_neg, laplacian_rotP, rotP_rotP_star]

/-- `∂_X` on the polynomial functions. -/
def diracR : realPolyFun n →ₗ[ℝ] realPolyFun n :=
  liftOp (n := n) polynomialDiracLinearMap

/-- `∂_{X|}` on the polynomial functions. -/
def diracJR : realPolyFun n →ₗ[ℝ] realPolyFun n := liftOp (n := n) (rotDiracP (sJSpin n))

/-- The Laplacian on the polynomial functions. -/
def lapR : realPolyFun n →ₗ[ℝ] realPolyFun n :=
  liftOp (n := n) (polynomialLaplacianLinearMap.restrictScalars ℝ)

private theorem coe_diracR (f : realPolyFun n) : (diracR f : 𝔼 → ℛ) = smoothDirac f :=
  coe_liftOp polynomialDiracLinearMap (S := smoothDirac)
    (fun P => by rw [polynomialDiracLinearMap_apply, smoothDirac_cliffordPolynomialRealize]) f

private theorem coe_diracJR (f : realPolyFun n) : (diracJR f : 𝔼 → ℛ) = rotDirac (sJSpin n) f :=
  coe_liftOp (rotDiracP (sJSpin n)) (S := rotDirac (sJSpin n)) (fun P => rotDirac_realize _ P) f

private theorem coe_lapR (f : realPolyFun n) : (lapR f : 𝔼 → ℛ) = smoothLaplacian f :=
  coe_liftOp (polynomialLaplacianLinearMap.restrictScalars ℝ) (S := smoothLaplacian) (fun P => by
    rw [LinearMap.restrictScalars_apply, polynomialLaplacianLinearMap_apply,
      smoothLaplacian_cliffordPolynomialRealize]) f

private theorem diracR_diracR (f : realPolyFun n) : diracR (diracR f) = -lapR f := by
  obtain ⟨P, rfl⟩ := polyEquiv.surjective f
  simp only [diracR, lapR, liftOp, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, polynomialDiracLinearMap_apply, polynomialDirac_sq,
    LinearMap.restrictScalars_apply, polynomialLaplacianLinearMap_apply, map_neg]

private theorem diracJR_diracJR (f : realPolyFun n) : diracJR (diracJR f) = -lapR f := by
  obtain ⟨P, rfl⟩ := polyEquiv.surjective f
  simp only [diracJR, lapR, liftOp, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, rotDiracP_sq, LinearMap.restrictScalars_apply,
    polynomialLaplacianLinearMap_apply, map_neg]

/-! ## Complexification -/

/-- The `ℂ_{2n}`-valued polynomial functions. -/
abbrev BallPoly (n : ℕ) := ↥(hermPolyFun n)

/-- The real part of a `ℂ_{2n}`-valued polynomial function. -/
def reP (u : BallPoly n) : realPolyFun n := ⟨reF u, u.2.1⟩

/-- The imaginary part of a `ℂ_{2n}`-valued polynomial function. -/
def imP (u : BallPoly n) : realPolyFun n := ⟨imF u, u.2.2⟩

theorem reP_add (u v : BallPoly n) : reP (u + v) = reP u + reP v :=
  Subtype.ext (funext fun x => by simp [reP, reF])

theorem imP_add (u v : BallPoly n) : imP (u + v) = imP u + imP v :=
  Subtype.ext (funext fun x => by simp [imP, imF])

theorem reP_smul (c : ℂ) (u : BallPoly n) : reP (c • u) = c.re • reP u - c.im • imP u :=
  Subtype.ext (funext fun x => by simp [reP, imP, reF, imF, complexifyRe_smul])

theorem imP_smul (c : ℂ) (u : BallPoly n) : imP (c • u) = c.re • imP u + c.im • reP u :=
  Subtype.ext (funext fun x => by simp [reP, imP, reF, imF, complexifyIm_smul])

/-- The complexification of a real operator on the polynomial functions. -/
def complexOp (L : realPolyFun n →ₗ[ℝ] realPolyFun n) : BallPoly n →ₗ[ℂ] BallPoly n where
  toFun u := ⟨fun x => cplx ((L (reP u) : 𝔼 → ℛ) x) ((L (imP u) : 𝔼 → ℛ) x),
    cplx_mem_hermPolyFun (L (reP u)).2 (L (imP u)).2⟩
  map_add' u v := Subtype.ext (funext fun x => by
    simp only [reP_add, imP_add, map_add, Submodule.coe_add, Pi.add_apply, cplx_add_cplx])
  map_smul' c u := Subtype.ext (funext fun x => by
    simp only [reP_smul, imP_smul, map_add, map_sub, map_smul, Submodule.coe_add,
      Submodule.coe_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      RingHom.id_apply, SetLike.val_smul, smul_cplx])

private theorem coe_complexOp (L : realPolyFun n →ₗ[ℝ] realPolyFun n) (u : BallPoly n) :
    (complexOp L u : 𝔼 → 𝔸) = fun x => cplx ((L (reP u) : 𝔼 → ℛ) x) ((L (imP u) : 𝔼 → ℛ) x) :=
  rfl

theorem complexOp_comp (L L' : realPolyFun n →ₗ[ℝ] realPolyFun n) (u : BallPoly n) :
    complexOp L (complexOp L' u) = complexOp (L ∘ₗ L') u := by
  have hre : reP (complexOp L' u) = L' (reP u) := Subtype.ext (funext fun x => by
    simp [reP, reF, coe_complexOp])
  have him : imP (complexOp L' u) = L' (imP u) := Subtype.ext (funext fun x => by
    simp [imP, imF, coe_complexOp])
  apply Subtype.ext
  rw [coe_complexOp, coe_complexOp, hre, him]
  rfl

private theorem complexOp_neg (L : realPolyFun n →ₗ[ℝ] realPolyFun n) (u : BallPoly n) :
    complexOp (-L) u = -complexOp L u :=
  Subtype.ext (funext fun x => complexify_ext (by simp [coe_complexOp]) (by simp [coe_complexOp]))

/-- `∂_X`. -/
def ballCDirac : BallPoly n →ₗ[ℂ] BallPoly n := complexOp diracR

/-- `∂_{X|}`. -/
def ballCDiracJ : BallPoly n →ₗ[ℂ] BallPoly n := complexOp diracJR

/-- The Laplacian. -/
def ballCLap : BallPoly n →ₗ[ℂ] BallPoly n := complexOp lapR

private theorem coe_ballCDirac (u : BallPoly n) : (ballCDirac u : 𝔼 → 𝔸) = cDirac u := by
  funext x
  simp only [ballCDirac, coe_complexOp, coe_diracR, reP, imP, cDirac]

private theorem coe_ballCDiracJ (u : BallPoly n) : (ballCDiracJ u : 𝔼 → 𝔸) = cDiracJ u := by
  funext x
  simp only [ballCDiracJ, coe_complexOp, coe_diracJR, reP, imP, cDiracJ]

private theorem coe_ballCLap (u : BallPoly n) :
    (ballCLap u : 𝔼 → 𝔸) = fun x => cplx (smoothLaplacian (reF u) x) (smoothLaplacian (imF u) x) := by
  funext x
  simp only [ballCLap, coe_complexOp, coe_lapR, reP, imP]

private theorem ballCDirac_ballCDirac (u : BallPoly n) : ballCDirac (ballCDirac u) = -ballCLap u := by
  simp only [ballCDirac, ballCLap]
  rw [complexOp_comp, ← complexOp_neg,
    show (diracR (n := n)) ∘ₗ diracR = -lapR from LinearMap.ext diracR_diracR]

private theorem ballCDiracJ_ballCDiracJ (u : BallPoly n) :
    ballCDiracJ (ballCDiracJ u) = -ballCLap u := by
  simp only [ballCDiracJ, ballCLap]
  rw [complexOp_comp, ← complexOp_neg,
    show (diracJR (n := n)) ∘ₗ diracJR = -lapR from LinearMap.ext diracJR_diracJR]

/-- `∂_Z = −¼(∂_X − i∂_{X|})`. -/
def ballDZ : BallPoly n →ₗ[ℂ] BallPoly n :=
  (-(1 / 4 : ℂ)) • (ballCDirac - Complex.I • ballCDiracJ)

/-- `∂_{Z†} = ¼(∂_X + i∂_{X|})`. -/
def ballDZd : BallPoly n →ₗ[ℂ] BallPoly n :=
  (1 / 4 : ℂ) • (ballCDirac + Complex.I • ballCDiracJ)

private theorem coe_ballDZ (u : BallPoly n) : (ballDZ u : 𝔼 → 𝔸) = hDiracZ u := by
  funext x
  simp only [ballDZ, LinearMap.smul_apply, LinearMap.sub_apply, Submodule.coe_smul,
    Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, coe_ballCDirac, coe_ballCDiracJ, hDiracZ]

private theorem coe_ballDZd (u : BallPoly n) : (ballDZd u : 𝔼 → 𝔸) = hDiracZDagger u := by
  funext x
  simp only [ballDZd, LinearMap.smul_apply, LinearMap.add_apply, Submodule.coe_smul,
    Submodule.coe_add, Pi.smul_apply, Pi.add_apply, coe_ballCDirac, coe_ballCDiracJ, hDiracZDagger]

private theorem four_dZ_dZ (u : BallPoly n) : (4 : ℂ) • (ballDZ (ballDZ u) + ballDZd (ballDZd u)) = 0 := by
  simp only [ballDZ, ballDZd, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    map_smul, map_sub, map_add, ballCDirac_ballCDirac, ballCDiracJ_ballCDiracJ]
  match_scalars <;> ring_nf
  simp only [Complex.I_sq]
  ring

private theorem four_dZ_dZd (u : BallPoly n) :
    (4 : ℂ) • (ballDZ (ballDZd u) + ballDZd (ballDZ u)) = ballCLap u := by
  simp only [ballDZ, ballDZd, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    map_smul, map_sub, map_add, ballCDirac_ballCDirac, ballCDiracJ_ballCDiracJ]
  match_scalars <;> ring_nf
  simp only [Complex.I_sq]
  ring

/-! ## The matrix functions and the operators `𝒟`, `Δ`, `σ` -/

/-- **The circulant matrix functions with polynomial entries** in the ball, by their first rows. -/
abbrev BallV (n : ℕ) := BallPoly n × BallPoly n

/-- **`𝒟_{(Z,Z†)}`** on first rows: `(g₁, g₂) ↦ (∂_Z g₁ + ∂_{Z†} g₂, ∂_{Z†} g₁ + ∂_Z g₂)`. -/
def ballD : BallV n →ₗ[ℂ] BallV n :=
  LinearMap.prod (ballDZ ∘ₗ LinearMap.fst ℂ _ _ + ballDZd ∘ₗ LinearMap.snd ℂ _ _)
    (ballDZd ∘ₗ LinearMap.fst ℂ _ _ + ballDZ ∘ₗ LinearMap.snd ℂ _ _)

/-- **`Δ = diag(Δ₂ₙ, Δ₂ₙ)`**. -/
def ballLap : BallV n →ₗ[ℂ] BallV n := LinearMap.prodMap ballCLap ballCLap

/-- **The swap** `[[g₁, g₂], [g₂, g₁]] ↦ [[g₂, g₁], [g₁, g₂]]`. -/
def ballSwap : BallV n →ₗ[ℂ] BallV n := LinearMap.prod (LinearMap.snd ℂ _ _) (LinearMap.fst ℂ _ _)

private theorem coe_ballD (u : BallV n) :
    ((ballD u).1 : 𝔼 → 𝔸) = (hermMatDirac ((u.1 : 𝔼 → 𝔸), (u.2 : 𝔼 → 𝔸))).1 ∧
      ((ballD u).2 : 𝔼 → 𝔸) = (hermMatDirac ((u.1 : 𝔼 → 𝔸), (u.2 : 𝔼 → 𝔸))).2 := by
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩ <;>
  simp [ballD, hermMatDirac, coe_ballDZ, coe_ballDZd]

/-- **`4𝒟² = σΔ`** on the polynomial matrix functions. -/
theorem four_ballD_ballD (u : BallV n) : (4 : ℂ) • ballD (ballD u) = ballSwap (ballLap u) := by
  have h₁ := four_dZ_dZ u.1
  have h₂ := four_dZ_dZd u.2
  have h₃ := four_dZ_dZ u.2
  have h₄ := four_dZ_dZd u.1
  refine Prod.ext ?_ ?_
  · change (4 : ℂ) • (ballDZ (ballDZ u.1 + ballDZd u.2) + ballDZd (ballDZd u.1 + ballDZ u.2)) =
      ballCLap u.2
    rw [map_add, map_add]
    linear_combination (norm := module) h₁ + h₂
  · change (4 : ℂ) • (ballDZd (ballDZ u.1 + ballDZd u.2) + ballDZ (ballDZd u.1 + ballDZ u.2)) =
      ballCLap u.1
    rw [map_add, map_add]
    linear_combination (norm := module) h₃ + h₄

/-! ## Locality and integrability -/

private theorem smoothDirac_congr {f g : 𝔼 → ℛ} {Y : 𝔼} (h : f =ᶠ[𝓝 Y] g) :
    smoothDirac f Y = smoothDirac g Y := by
  simp only [smoothDirac]
  exact Finset.sum_congr rfl fun i _ => by rw [smoothPartial_congr_of_eventuallyEq i h]

private theorem hDiracZ_congr {F G : 𝔼 → 𝔸} {Y : 𝔼} (h : F =ᶠ[𝓝 Y] G) :
    hDiracZ F Y = hDiracZ G Y ∧ hDiracZDagger F Y = hDiracZDagger G Y := by
  have h₁ : reF F =ᶠ[𝓝 Y] reF G := h.fun_comp complexifyRe
  have h₂ : imF F =ᶠ[𝓝 Y] imF G := h.fun_comp complexifyIm
  have hr : ∀ {f g : 𝔼 → ℛ}, f =ᶠ[𝓝 Y] g → rotDirac (sJSpin n) f Y = rotDirac (sJSpin n) g Y :=
    fun {f g} hfg => by
      simp only [rotDirac]
      rw [smoothDirac_congr (f := fun y => spinAd (star (sJSpin n)) (f y))
        (g := fun y => spinAd (star (sJSpin n)) (g y)) (hfg.mono fun y hy => congrArg _ hy)]
  simp only [hDiracZ, hDiracZDagger, cDirac, cDiracJ, smoothDirac_congr h₁, smoothDirac_congr h₂,
    hr h₁, hr h₂]
  exact ⟨trivial, trivial⟩

private theorem partsIntegrableOn_ball {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) :
    PartsIntegrableOn u (domainInner 𝔹) := by
  have hm := (isOpen_domainInner 𝔹).measurableSet
  have hK := isCompact_closure_domainInner 𝔹
  refine ⟨(integrable_indicator_iff hm).2 ?_, (integrable_indicator_iff hm).2 ?_⟩
  · exact ((cliffordSmooth_of_mem_realPolyFun hu.1).continuous.continuousOn.integrableOn_compact
      hK).mono_set subset_closure
  · exact ((cliffordSmooth_of_mem_realPolyFun hu.2).continuous.continuousOn.integrableOn_compact
      hK).mono_set subset_closure

/-! ## The Teodorescu transform -/

theorem exists_ballT (u : BallV n) : ∃ q : BallV n, ∀ Y ∈ domainInner 𝔹,
    (hermMatTeod (domainInner 𝔹) u.1 u.2).1 Y = (q.1 : 𝔼 → 𝔸) Y ∧
      (hermMatTeod (domainInner 𝔹) u.1 u.2).2 Y = (q.2 : 𝔼 → 𝔸) Y := by
  obtain ⟨q₁, h₁, q₂, h₂, e⟩ := exists_hermMatTeod_eq u.1.2 u.2.2
  exact ⟨(⟨q₁, h₁⟩, ⟨q₂, h₂⟩), e⟩

/-- The polynomial equal to `T_B u` in the ball. -/
def ballTFun (u : BallV n) : BallV n := (exists_ballT u).choose

private theorem ballTFun_spec (u : BallV n) : ∀ Y ∈ domainInner 𝔹,
    (hermMatTeod (domainInner 𝔹) u.1 u.2).1 Y = ((ballTFun u).1 : 𝔼 → 𝔸) Y ∧
      (hermMatTeod (domainInner 𝔹) u.1 u.2).2 Y = ((ballTFun u).2 : 𝔼 → 𝔸) Y :=
  (exists_ballT u).choose_spec

theorem ballTFun_eq {u q : BallV n} (h : ∀ Y ∈ domainInner 𝔹,
    (hermMatTeod (domainInner 𝔹) u.1 u.2).1 Y = (q.1 : 𝔼 → 𝔸) Y ∧
      (hermMatTeod (domainInner 𝔹) u.1 u.2).2 Y = (q.2 : 𝔼 → 𝔸) Y) : ballTFun u = q :=
  Prod.ext (Subtype.ext (eq_of_eqOn_ball (ballTFun u).1.2 q.1.2 fun Y hY =>
      ((ballTFun_spec u Y hY).1.symm.trans (h Y hY).1)))
    (Subtype.ext (eq_of_eqOn_ball (ballTFun u).2.2 q.2.2 fun Y hY =>
      ((ballTFun_spec u Y hY).2.symm.trans (h Y hY).2)))

private theorem hermMatTeod_smul_add (u v : BallV n) (a b : ℂ) {Y : 𝔼} :
    (hermMatTeod (domainInner 𝔹) (a • u + b • v).1 (a • u + b • v).2).1 Y =
        a • (hermMatTeod (domainInner 𝔹) u.1 u.2).1 Y + b • (hermMatTeod (domainInner 𝔹) v.1 v.2).1 Y ∧
      (hermMatTeod (domainInner 𝔹) (a • u + b • v).1 (a • u + b • v).2).2 Y =
        a • (hermMatTeod (domainInner 𝔹) u.1 u.2).2 Y + b • (hermMatTeod (domainInner 𝔹) v.1 v.2).2 Y := by
  have hs : closure (domainInner 𝔹) ⊆ (univ : Set 𝔼) := subset_univ _
  have e₁ : (((a • u + b • v).1 : BallPoly n) : 𝔼 → 𝔸) = fun y => a • (u.1 : 𝔼 → 𝔸) y + b • (v.1 : 𝔼 → 𝔸) y := rfl
  have e₂ : (((a • u + b • v).2 : BallPoly n) : 𝔼 → 𝔸) = fun y => a • (u.2 : 𝔼 → 𝔸) y + b • (v.2 : 𝔼 → 𝔸) y := rfl
  have c₁ := cCont_of_mem_hermPolyFun u.1.2 univ
  have c₂ := cCont_of_mem_hermPolyFun u.2.2 univ
  have d₁ := cCont_of_mem_hermPolyFun v.1.2 univ
  have d₂ := cCont_of_mem_hermPolyFun v.2.2 univ
  simp only [hermMatTeod, hermTeod₁, hermTeod₂, e₁, e₂, cTeod_smul_add hs c₁ d₁ a b,
    cTeodJ_smul_add hs c₁ d₁ a b, cTeod_smul_add hs c₂ d₂ a b, cTeodJ_smul_add hs c₂ d₂ a b]
  constructor <;> module

/-- **The matrix Teodorescu transform `T_B`** on the polynomial matrix functions
(`ballT_spec`: it is `hermMatTeod` in the ball). -/
def ballT : BallV n →ₗ[ℂ] BallV n where
  toFun := ballTFun
  map_add' u v := ballTFun_eq fun Y hY => by
    have h := hermMatTeod_smul_add u v 1 1 (Y := Y)
    simp only [one_smul] at h
    rw [h.1, h.2, (ballTFun_spec u Y hY).1, (ballTFun_spec v Y hY).1, (ballTFun_spec u Y hY).2,
      (ballTFun_spec v Y hY).2]
    exact ⟨rfl, rfl⟩
  map_smul' c u := ballTFun_eq fun Y hY => by
    have h := hermMatTeod_smul_add u u c 0 (Y := Y)
    simp only [zero_smul, add_zero] at h
    rw [h.1, h.2, (ballTFun_spec u Y hY).1, (ballTFun_spec u Y hY).2]
    exact ⟨rfl, rfl⟩

/-- **`ballT` is the matrix Teodorescu transform in the ball.** -/
theorem ballT_spec (u : BallV n) {Y : 𝔼} (hY : Y ∈ domainInner 𝔹) :
    (hermMatTeod (domainInner 𝔹) u.1 u.2).1 Y = ((ballT u).1 : 𝔼 → 𝔸) Y ∧
      (hermMatTeod (domainInner 𝔹) u.1 u.2).2 Y = ((ballT u).2 : 𝔼 → 𝔸) Y :=
  ballTFun_spec u Y hY

/-- **[ABBDeSMS14, Theorem 3] on the ball**: `𝒟 T_B = c`. -/
theorem ballD_ballT (u : BallV n) : ballD (ballT u) = hermConst n • u := by
  have hT : ∀ Y ∈ domainInner 𝔹,
      ((ballT u).1 : 𝔼 → 𝔸) =ᶠ[𝓝 Y] (hermMatTeod (domainInner 𝔹) u.1 u.2).1 ∧
        ((ballT u).2 : 𝔼 → 𝔸) =ᶠ[𝓝 Y] (hermMatTeod (domainInner 𝔹) u.1 u.2).2 := fun Y hY =>
    ⟨Filter.eventually_of_mem ((isOpen_domainInner 𝔹).mem_nhds hY) fun Z hZ => (ballT_spec u hZ).1.symm,
      Filter.eventually_of_mem ((isOpen_domainInner 𝔹).mem_nhds hY) fun Z hZ => (ballT_spec u hZ).2.symm⟩
  have hs := fun Y (hY : Y ∈ domainInner 𝔹) => hermMatTeod_spec (isOpen_domainInner 𝔹)
    (partsContDiffOn_of_mem_hermPolyFun u.1.2 _) (partsContDiffOn_of_mem_hermPolyFun u.2.2 _)
    (partsIntegrableOn_ball u.1.2) (partsIntegrableOn_ball u.2.2) hY
  refine Prod.ext (Subtype.ext (eq_of_eqOn_ball (ballD (ballT u)).1.2
    ((hermConst n • u).1.2) fun Y hY => ?_)) (Subtype.ext (eq_of_eqOn_ball (ballD (ballT u)).2.2
    ((hermConst n • u).2.2) fun Y hY => ?_))
  · rw [(coe_ballD (ballT u)).1]
    simp only [hermMatDirac]
    rw [(hDiracZ_congr (hT Y hY).1).1, (hDiracZ_congr (hT Y hY).2).2]
    exact (Prod.mk.inj (hs Y hY)).1
  · rw [(coe_ballD (ballT u)).2]
    simp only [hermMatDirac]
    rw [(hDiracZ_congr (hT Y hY).1).2, (hDiracZ_congr (hT Y hY).2).1]
    exact (Prod.mk.inj (hs Y hY)).2

/-! ## The trace and the Cauchy integral -/

/-- **The trace on the unit sphere** `∂B`. -/
def ballTrL : BallV n →ₗ[ℂ] ((𝔹).boundary → 𝔸 × 𝔸) where
  toFun u ζ := ((u.1 : 𝔼 → 𝔸) (𝔢 ζ), (u.2 : 𝔼 → 𝔸) (𝔢 ζ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The traces of the polynomial matrix functions** on `∂B`. -/
abbrev BallB (n : ℕ) := ↥(LinearMap.range (ballTrL (n := n)))

/-- **The trace** `tr_{∂B}`. -/
def ballTr : BallV n →ₗ[ℂ] BallB n := (ballTrL (n := n)).rangeRestrict

private theorem hIntegral_eq_zero {D : SmoothDomain (n + 1 + n + 1)}
    {F : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸} (hF : ∀ ζ ∈ D.boundary, F ζ = 0) :
    hIntegral D F = 0 := by
  have h₁ : ∫ ζ, 𝔈 (reF F ζ) ∂D.surfaceMeasure = 0 := integral_eq_zero_of_ae
    (D.ae_mem_boundary.mono fun ζ hζ => by simp [reF, hF ζ hζ])
  have h₂ : ∫ ζ, 𝔈 (imF F ζ) ∂D.surfaceMeasure = 0 := integral_eq_zero_of_ae
    (D.ae_mem_boundary.mono fun ζ hζ => by simp [imF, hF ζ hζ])
  simp only [hIntegral]
  rw [h₁, h₂]
  simp [cplx]

/-- The Cauchy integral of densities vanishing on the boundary vanishes. -/
private theorem matrixCauchy_eq_zero_of_boundary {D : SmoothDomain (n + 1 + n + 1)}
    {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸}
    (h : ∀ ζ ∈ D.boundary, g₁ ζ = 0 ∧ g₂ ζ = 0) (Y : 𝔼) : matrixCauchy D g₁ g₂ Y = 0 := by
  refine Prod.ext (hIntegral_eq_zero fun ζ hζ => ?_) (hIntegral_eq_zero fun ζ hζ => ?_) <;>
  simp [circMul, (h ζ hζ).1, (h ζ hζ).2]

/-- `u ↦ c u − T_B 𝒟 u`, which is `C_{∂B} tr u` (Borel–Pompeiu). -/
def ballCFun : BallV n →ₗ[ℂ] BallV n := hermConst n • LinearMap.id - ballT ∘ₗ ballD

/-- **The Cauchy integral of a trace**: `C_{∂B}[tr u] = c u − T_B 𝒟 u` in the ball. -/
private theorem matrixCauchy_eq_ballCFun (u : BallV n) {Y : 𝔼} (hY : Y ∈ domainInner 𝔹) :
    matrixCauchy 𝔹 (fun ζ => (u.1 : 𝔼 → 𝔸) (𝔢 ζ)) (fun ζ => (u.2 : 𝔼 → 𝔸) (𝔢 ζ)) Y =
      (((ballCFun u).1 : 𝔼 → 𝔸) Y, ((ballCFun u).2 : 𝔼 → 𝔸) Y) := by
  rw [matrixCauchy_eq_sub_hermMatTeod u.1.2 u.2.2 hY]
  have hD := coe_ballD u
  have hT := ballT_spec (ballD u) hY
  rw [hD.1, hD.2] at hT
  rw [hT.1, hT.2]
  rfl

theorem ballCFun_eq_zero {u : BallV n} (hu : ballTrL u = 0) : ballCFun u = 0 := by
  have h0 : ∀ Y ∈ domainInner 𝔹, (((ballCFun u).1 : 𝔼 → 𝔸) Y, ((ballCFun u).2 : 𝔼 → 𝔸) Y) = 0 :=
    fun Y hY => by
      rw [← matrixCauchy_eq_ballCFun u hY]
      refine matrixCauchy_eq_zero_of_boundary (fun ζ hζ => ?_) Y
      have := congrFun hu ⟨ζ, hζ⟩
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  exact Prod.ext (Subtype.ext (eq_zero_of_eqOn_ball (ballCFun u).1.2 fun Y hY =>
    congrArg Prod.fst (h0 Y hY))) (Subtype.ext (eq_zero_of_eqOn_ball (ballCFun u).2.2 fun Y hY =>
    congrArg Prod.snd (h0 Y hY)))

/-- **The matrix Cauchy integral `C_{∂B}`** on the traces (`ballC_spec`: it is `matrixCauchy` in
the ball). -/
def ballC : BallB n →ₗ[ℂ] BallV n :=
  ((LinearMap.ker (ballTrL (n := n))).liftQ ballCFun fun _ hu =>
      LinearMap.mem_ker.2 (ballCFun_eq_zero (LinearMap.mem_ker.1 hu))) ∘ₗ
    (ballTrL (n := n)).quotKerEquivRange.symm.toLinearMap

private theorem ballC_ballTr (u : BallV n) : ballC (ballTr u) = ballCFun u := by
  simp only [ballC, ballTr, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [show (ballTrL (n := n)).rangeRestrict u = ⟨ballTrL u, LinearMap.mem_range_self _ u⟩ from rfl,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

/-- **`ballC` is the matrix Cauchy integral in the ball**: `C_{∂B}[tr u] = ballC (tr u)` there. -/
theorem ballC_spec (u : BallV n) {Y : 𝔼} (hY : Y ∈ domainInner 𝔹) :
    matrixCauchy 𝔹 (fun ζ => (u.1 : 𝔼 → 𝔸) (𝔢 ζ)) (fun ζ => (u.2 : 𝔼 → 𝔸) (𝔢 ζ)) Y =
      (((ballC (ballTr u)).1 : 𝔼 → 𝔸) Y, ((ballC (ballTr u)).2 : 𝔼 → 𝔸) Y) := by
  rw [ballC_ballTr, matrixCauchy_eq_ballCFun u hY]

theorem ballTr_surjective : Function.Surjective (ballTr (n := n)) :=
  LinearMap.surjective_rangeRestrict _

theorem ballBorelPompeiu (u : BallV n) : ballC (ballTr u) + ballT (ballD u) = hermConst n • u := by
  rw [ballC_ballTr, ballCFun]
  simp

theorem ballD_ballC (g : BallB n) : ballD (ballC g) = 0 := by
  obtain ⟨u, rfl⟩ := ballTr_surjective g
  rw [ballC_ballTr, ballCFun, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, ballD_ballT,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul, sub_self]

private theorem ballTr_ballC_ballTr_ballC (g : BallB n) :
    ballTr (ballC (ballTr (ballC g))) = hermConst n • ballTr (ballC g) := by
  have h := ballBorelPompeiu (ballC g)
  rw [ballD_ballC, map_zero, add_zero] at h
  rw [h, map_smul]

/-- **The Hilbert transform through the Plemelj formula**, `H = 2c⁻¹ tr C − I`. -/
def ballH : BallB n →ₗ[ℂ] BallB n := (2 / hermConst n) • (ballTr ∘ₗ ballC) - LinearMap.id

/-- **The exterior trace of the Cauchy integral**, `c(−½ + ½H)`. -/
def ballTrExt : BallB n →ₗ[ℂ] BallB n :=
  hermConst n • ((-(1 / 2 : ℂ)) • LinearMap.id + (1 / 2 : ℂ) • ballH)

theorem ballTr_ballC (g : BallB n) :
    ballTr (ballC g) = hermConst n • ((1 / 2 : ℂ) • g + (1 / 2 : ℂ) • ballH g) := by
  have hc := hermConst_ne_zero (n := n)
  simp only [ballH, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, smul_sub, smul_smul]
  have e : hermConst n * ((1 / 2 : ℂ) * (2 / hermConst n)) = 1 := by field_simp
  rw [show (1 / 2 : ℂ) • g + (((1 / 2 : ℂ) * (2 / hermConst n)) • ballTr (ballC g) - (1 / 2 : ℂ) • g) =
    ((1 / 2 : ℂ) * (2 / hermConst n)) • ballTr (ballC g) by abel, smul_smul, e, one_smul]

theorem ballH_ballH (g : BallB n) : ballH (ballH g) = g := by
  have hc := hermConst_ne_zero (n := n)
  have h := ballTr_ballC_ballTr_ballC g
  simp only [ballH, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, map_sub, map_smul, h, smul_smul]
  rw [show 2 / hermConst n * hermConst n = 2 by field_simp]
  module

/-! ## The Dirichlet problem for the Laplacian -/

private theorem real_harmonic_eq_zero {f : 𝔼 → ℛ} (hf : f ∈ realPolyFun n)
    (hΔ : smoothLaplacian f = 0) (htr : ∀ ζ ∈ (𝔹).boundary, f (𝔢 ζ) = 0) : f = 0 := by
  obtain ⟨P, rfl⟩ := hf
  have hP : PolynomialHarmonic P := by
    apply cliffordPolynomialRealize_injective
    rw [← smoothLaplacian_cliffordPolynomialRealize, hΔ, map_zero]
  have h0 : PolynomialHarmonic (0 : ℙ) := by
    rw [PolynomialHarmonic, ← polynomialLaplacianLinearMap_apply, map_zero]
  have := eq_of_polynomialHarmonic_of_sphereRestrict_eq (by omega) hP h0 (by
    rw [map_zero]
    funext ζ
    refine htr ζ.1 ?_
    have h1 : ‖(ζ.1 : EuclideanSpace ℝ (Fin (n + 1 + n + 1)))‖ = 1 := by simp
    change ‖ζ.1‖ ^ 2 - 1 = 0
    rw [h1]; norm_num)
  rw [this, map_zero]

private theorem harmonic_eq_zero (w : BallPoly n) (hΔ : ballCLap w = 0)
    (htr : ∀ ζ ∈ (𝔹).boundary, (w : 𝔼 → 𝔸) (𝔢 ζ) = 0) : w = 0 := by
  have hw := congrArg Subtype.val hΔ
  rw [coe_ballCLap] at hw
  have h₁ : smoothLaplacian (reF (w : 𝔼 → 𝔸)) = 0 := funext fun x =>
    (cplx_eq_zero_iff.1 (congrFun hw x)).1
  have h₂ : smoothLaplacian (imF (w : 𝔼 → 𝔸)) = 0 := funext fun x =>
    (cplx_eq_zero_iff.1 (congrFun hw x)).2
  have e₁ := real_harmonic_eq_zero w.2.1 h₁ fun ζ hζ => by simp [reF, htr ζ hζ]
  have e₂ := real_harmonic_eq_zero w.2.2 h₂ fun ζ hζ => by simp [imF, htr ζ hζ]
  apply Subtype.ext
  funext x
  have a₁ : complexifyRe ((w : 𝔼 → 𝔸) x) = 0 := congrFun e₁ x
  have a₂ : complexifyIm ((w : 𝔼 → 𝔸) x) = 0 := congrFun e₂ x
  exact eq_zero_of_complexifyRe_of_complexifyIm a₁ a₂

private theorem exists_real_harmonic {f : 𝔼 → ℛ} (hf : f ∈ realPolyFun n) :
    ∃ h ∈ realPolyFun n, smoothLaplacian h = 0 ∧ ∀ ζ ∈ (𝔹).boundary, h (𝔢 ζ) = f (𝔢 ζ) := by
  obtain ⟨P, rfl⟩ := hf
  have hn : 0 < n + 1 + n + 1 := by omega
  refine ⟨ℜ (dirichletSolution hn P), realize_mem_realPolyFun _, ?_, fun ζ hζ => ?_⟩
  · rw [smoothLaplacian_cliffordPolynomialRealize, polynomialHarmonic_dirichletSolution hn P,
      map_zero]
  · have hS : ζ ∈ unitSphere (n + 1 + n + 1) := by
      have h1 : ‖ζ‖ ^ 2 - 1 = 0 := hζ
      have h2 : ‖ζ‖ = 1 := by nlinarith [norm_nonneg ζ]
      simpa using h2
    exact congrFun (sphereRestrict_dirichletSolution hn P) ⟨ζ, hS⟩

private theorem exists_harmonic (w : BallPoly n) :
    ∃ h : BallPoly n, ballCLap h = 0 ∧ ∀ ζ ∈ (𝔹).boundary, (h : 𝔼 → 𝔸) (𝔢 ζ) = (w : 𝔼 → 𝔸) (𝔢 ζ) := by
  obtain ⟨h₁, hh₁, Δ₁, e₁⟩ := exists_real_harmonic w.2.1
  obtain ⟨h₂, hh₂, Δ₂, e₂⟩ := exists_real_harmonic w.2.2
  refine ⟨⟨fun x => cplx (h₁ x) (h₂ x), cplx_mem_hermPolyFun hh₁ hh₂⟩, ?_, fun ζ hζ => ?_⟩
  · apply Subtype.ext
    rw [coe_ballCLap]
    have r₁ : reF (fun x => cplx (h₁ x) (h₂ x)) = h₁ := by funext x; simp [reF]
    have r₂ : imF (fun x => cplx (h₁ x) (h₂ x)) = h₂ := by funext x; simp [imF]
    funext x
    simp only [r₁, r₂, Δ₁, Δ₂, Pi.zero_apply, ZeroMemClass.coe_zero]
    simp [cplx]
  · change cplx (h₁ (𝔢 ζ)) (h₂ (𝔢 ζ)) = _
    rw [e₁ ζ hζ, e₂ ζ hζ]
    exact cplx_re_im _

theorem ballLaplace_unique (u : BallV n) (htr : ballTr u = 0) (hΔ : ballLap u = 0) : u = 0 := by
  have ht : ballTrL u = 0 := congrArg Subtype.val htr
  refine Prod.ext (harmonic_eq_zero u.1 (congrArg Prod.fst hΔ) fun ζ hζ => ?_)
    (harmonic_eq_zero u.2 (congrArg Prod.snd hΔ) fun ζ hζ => ?_)
  · exact congrArg Prod.fst (congrFun ht ⟨ζ, hζ⟩)
  · exact congrArg Prod.snd (congrFun ht ⟨ζ, hζ⟩)

theorem ballLaplace_exists (u : BallV n) :
    ∃ z : BallV n, ballTr z = 0 ∧ ballLap z = (4 : ℂ) • ballSwap (ballD u) := by
  have hc := hermConst_ne_zero (n := n)
  set v := (hermConst n)⁻¹ • ballT u
  have hv : ballD v = u := by
    simp only [v, map_smul, ballD_ballT, smul_smul, inv_mul_cancel₀ hc, one_smul]
  obtain ⟨h₁, Δ₁, e₁⟩ := exists_harmonic v.1
  obtain ⟨h₂, Δ₂, e₂⟩ := exists_harmonic v.2
  refine ⟨v - (h₁, h₂), ?_, ?_⟩
  · apply Subtype.ext
    funext ζ
    change ((v.1 : 𝔼 → 𝔸) (𝔢 ζ) - (h₁ : 𝔼 → 𝔸) (𝔢 ζ), (v.2 : 𝔼 → 𝔸) (𝔢 ζ) - (h₂ : 𝔼 → 𝔸) (𝔢 ζ)) = 0
    rw [e₁ ζ ζ.2, e₂ ζ ζ.2, sub_self, sub_self]
    rfl
  · have h4 := four_ballD_ballD v
    rw [hv] at h4
    have hL : ballLap (h₁, h₂) = 0 := Prod.ext Δ₁ Δ₂
    have hss : ∀ w : BallV n, ballSwap (ballSwap w) = w := fun w => rfl
    rw [map_sub, hL, sub_zero, ← hss (ballLap v), ← h4, map_smul]

/-! ## Conjugation and the right Dirac operators -/

local notation "𝔠" => complexCliffordConj (n + 1 + n + 1)

private theorem cliffordConj_spinAd (s : 𝕊) (a : ℛ) :
    cliffordConj (spinAd s a) = spinAd s (cliffordConj a) := by
  simp only [cliffordConj_eq_star, spinAd_apply, star_mul, star_star, mul_assoc]

private theorem complexify_conj (x : 𝔸) :
    complexifyRe (𝔠 x) = cliffordConj (complexifyRe x) ∧
      complexifyIm (𝔠 x) = -cliffordConj (complexifyIm x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    rw [complexCliffordConj_tmul, complexifyRe_tmul, complexifyRe_tmul, complexifyIm_tmul,
      complexifyIm_tmul, map_smul, map_smul]
    simp
  | add x y hx hy => simp only [map_add, hx.1, hx.2, hy.1, hy.2, neg_add]; exact ⟨trivial, trivial⟩

private theorem reF_conj (F : 𝔼 → 𝔸) : reF (fun y => 𝔠 (F y)) = fun y => cliffordConj (reF F y) :=
  funext fun y => (complexify_conj (F y)).1

private theorem imF_conj (F : 𝔼 → 𝔸) :
    imF (fun y => 𝔠 (F y)) = fun y => cliffordConj (-(imF F y)) :=
  funext fun y => by rw [map_neg]; exact (complexify_conj (F y)).2

private theorem cRightDirac_conj {F : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x) :
    cRightDirac (fun y => 𝔠 (F y)) x = -𝔠 (cDirac F x) := by
  have h₂ : DifferentiableAt ℝ (cliffordCoordinates fun y => -(imF F y)) x := by
    have : cliffordCoordinates (fun y => -(imF F y)) = fun y => -cliffordCoordinates (imF F) y :=
      funext fun y => by simp [cliffordCoordinates_apply]
    rw [this]; exact hF.2.neg
  rw [cRightDirac, reF_conj, imF_conj, smoothRightDirac_cliffordConj hF.1,
    smoothRightDirac_cliffordConj h₂, smoothDirac_neg_apply', cDirac, complexCliffordConj_cplx]
  apply complexify_ext <;> simp

private theorem rotRightDirac_conj (s : 𝕊) {h : 𝔼 → ℛ} {x : 𝔼}
    (hh : DifferentiableAt ℝ (cliffordCoordinates h) x) :
    rotRightDirac s (fun y => cliffordConj (h y)) x = -cliffordConj (rotDirac s h x) := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun y => spinAd (star s) (h y)) x := by
    rw [cliffordCoordinates_spinAd]; exact (spinAdCoord (star s)).differentiableAt.comp x hh
  simp only [rotRightDirac, rotDirac, ← cliffordConj_spinAd]
  rw [smoothRightDirac_cliffordConj hd, map_neg, cliffordConj_spinAd]

private theorem cRightDiracJ_conj {F : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x) :
    cRightDiracJ (fun y => 𝔠 (F y)) x = -𝔠 (cDiracJ F x) := by
  have h₂ : DifferentiableAt ℝ (cliffordCoordinates fun y => -(imF F y)) x := by
    have : cliffordCoordinates (fun y => -(imF F y)) = fun y => -cliffordCoordinates (imF F) y :=
      funext fun y => by simp [cliffordCoordinates_apply]
    rw [this]; exact hF.2.neg
  have hneg : rotDirac (sJSpin n) (fun y => -(imF F y)) x = -rotDirac (sJSpin n) (imF F) x := by
    simp only [rotDirac, map_neg, smoothDirac_neg_apply']
  rw [cRightDiracJ, reF_conj, imF_conj, rotRightDirac_conj _ hF.1, rotRightDirac_conj _ h₂, hneg,
    cDiracJ, complexCliffordConj_cplx]
  apply complexify_ext <;> simp

/-- `G ∂_Z` of `Ḡ` is the conjugate of `∂_{Z†} G`. -/
private theorem hRightDiracZ_conj {F : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x) :
    hRightDiracZ (fun y => 𝔠 (F y)) x = 𝔠 (hDiracZDagger F x) ∧
      hRightDiracZDagger (fun y => 𝔠 (F y)) x = 𝔠 (hDiracZ F x) := by
  have e₁ : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by rw [map_div₀, map_one, map_ofNat]
  have e₂ : (starRingEnd ℂ) (-(1 / 4 : ℂ)) = -(1 / 4) := by rw [map_neg, e₁]
  simp only [hRightDiracZ, hRightDiracZDagger, hDiracZ, hDiracZDagger, cRightDirac_conj hF,
    cRightDiracJ_conj hF, complexCliffordConj_complex_smul, map_add, map_sub, e₁, e₂, Complex.conj_I]
  constructor <;> module

/-! ## The pairing `⟨U, V⟩ = ∫_B U† V` -/

private theorem cInt_ball {F : 𝔼 → 𝔸} (hF : Continuous (fun x => 𝔈 (reF F x)))
    (hF' : Continuous (fun x => 𝔈 (imF F x))) : CInt (volume.restrict (domainInner 𝔹)) F :=
  ⟨(hF.continuousOn.integrableOn_compact (isCompact_closure_domainInner 𝔹)).mono_set subset_closure,
    (hF'.continuousOn.integrableOn_compact (isCompact_closure_domainInner 𝔹)).mono_set subset_closure⟩

private theorem continuous_coord_of_mem {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) :
    Continuous (fun x => 𝔈 (reF u x)) ∧ Continuous (fun x => 𝔈 (imF u x)) :=
  ⟨(cliffordSmooth_of_mem_realPolyFun hu.1).continuous,
    (cliffordSmooth_of_mem_realPolyFun hu.2).continuous⟩

/-- The parts of a product of continuous `ℂ_{2n}`-valued functions are continuous. -/
private theorem continuous_parts_mul {F G : 𝔼 → 𝔸} (hF : Continuous (fun x => 𝔈 (reF F x)))
    (hF' : Continuous (fun x => 𝔈 (imF F x))) (hG : Continuous (fun x => 𝔈 (reF G x)))
    (hG' : Continuous (fun x => 𝔈 (imF G x))) :
    Continuous (fun x => 𝔈 (reF (fun y => F y * G y) x)) ∧
      Continuous (fun x => 𝔈 (imF (fun y => F y * G y) x)) := by
  have hp := CCont.mul (S := univ) ⟨hF.continuousOn, hF'.continuousOn⟩ ⟨hG.continuousOn, hG'.continuousOn⟩
  exact ⟨continuousOn_univ.1 hp.1, continuousOn_univ.1 hp.2⟩

private theorem continuous_coord_conj {f : 𝔼 → ℛ} (hf : Continuous (fun x => 𝔈 (f x))) :
    Continuous (fun x => 𝔈 (cliffordConj (f x))) := by
  have hL := LinearMap.continuous_of_finiteDimensional
    ((𝔈).toLinearMap ∘ₗ cliffordConj ∘ₗ (𝔈).symm.toLinearMap)
  convert hL.comp hf using 1
  funext x
  simp

private theorem cCont_conj {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) : CCont univ (fun y => 𝔠 (u y)) := by
  have h := continuous_coord_of_mem hu
  refine ⟨?_, ?_⟩
  · rw [reF_conj]; exact (continuous_coord_conj h.1).continuousOn
  · rw [imF_conj]
    refine (continuous_coord_conj ?_).continuousOn
    have e : (fun x => 𝔈 (-(imF u x))) = fun x => -𝔈 (imF u x) := funext fun x => map_neg _ _
    rw [e]; exact h.2.neg

private theorem partsContDiffOn_conj {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) :
    PartsContDiffOn (fun y => 𝔠 (u y)) univ := by
  have hL := (LinearMap.toContinuousLinearMap
    ((𝔈).toLinearMap ∘ₗ cliffordConj ∘ₗ (𝔈).symm.toLinearMap)).contDiff (n := 1)
  have hs₁ : ContDiff ℝ 1 (cliffordCoordinates (reF u)) :=
    (cliffordSmooth_of_mem_realPolyFun hu.1).of_le (by exact_mod_cast le_top)
  have hs₂ : ContDiff ℝ 1 (cliffordCoordinates (imF u)) :=
    (cliffordSmooth_of_mem_realPolyFun hu.2).of_le (by exact_mod_cast le_top)
  refine ⟨?_, ?_⟩
  · rw [reF_conj]
    change ContDiffOn ℝ 1 (cliffordCoordinates fun y => cliffordConj (reF u y)) univ
    have e : (cliffordCoordinates fun y => cliffordConj (reF u y)) =
        (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ cliffordConj ∘ₗ (𝔈).symm.toLinearMap)) ∘
          cliffordCoordinates (reF u) := funext fun x => by simp [cliffordCoordinates_apply]
    rw [e]; exact (hL.comp hs₁).contDiffOn
  · rw [imF_conj]
    change ContDiffOn ℝ 1 (cliffordCoordinates fun y => cliffordConj (-imF u y)) univ
    have e : (cliffordCoordinates fun y => cliffordConj (-imF u y)) =
        (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ cliffordConj ∘ₗ (𝔈).symm.toLinearMap)) ∘
          fun x => -cliffordCoordinates (imF u) x := funext fun x => by simp [cliffordCoordinates_apply]
    rw [e]; exact (hL.comp hs₂.neg).contDiffOn

private theorem cInt_of_cCont {F : 𝔼 → 𝔸} (hF : CCont univ F) :
    CInt (volume.restrict (domainInner 𝔹)) F :=
  cInt_ball (continuousOn_univ.1 hF.1) (continuousOn_univ.1 hF.2)

/-- The two entries of `U† V`. -/
def ipIntegrand (u v : BallV n) (i : Bool) (x : 𝔼) : 𝔸 :=
  if i then (circMul (𝔠 ((u.1 : 𝔼 → 𝔸) x), 𝔠 ((u.2 : 𝔼 → 𝔸) x)) ((v.1 : 𝔼 → 𝔸) x, (v.2 : 𝔼 → 𝔸) x)).1
  else (circMul (𝔠 ((u.1 : 𝔼 → 𝔸) x), 𝔠 ((u.2 : 𝔼 → 𝔸) x)) ((v.1 : 𝔼 → 𝔸) x, (v.2 : 𝔼 → 𝔸) x)).2

private theorem cCont_ipIntegrand (u v : BallV n) (i : Bool) : CCont univ (ipIntegrand u v i) := by
  have a₁ := cCont_conj u.1.2
  have a₂ := cCont_conj u.2.2
  have b₁ := cCont_of_mem_hermPolyFun v.1.2 univ
  have b₂ := cCont_of_mem_hermPolyFun v.2.2 univ
  cases i
  · exact (a₁.mul b₂).add (a₂.mul b₁)
  · exact (a₁.mul b₁).add (a₂.mul b₂)

/-- **The pairing** `⟨U, V⟩ = ∫_B U† V dV` of [ABBDeSMS14, §3.2], by the first row of `U† V`. -/
def ballIpFun (u v : BallV n) : 𝔸 × 𝔸 := (hVol 𝔹 (ipIntegrand u v true), hVol 𝔹 (ipIntegrand u v false))

theorem ballIpFun_add_right (u v w : BallV n) :
    ballIpFun u (v + w) = ballIpFun u v + ballIpFun u w := by
  have e : ∀ i, ipIntegrand u (v + w) i = fun x => ipIntegrand u v i x + ipIntegrand u w i x :=
    fun i => funext fun x => by cases i <;> simp only [ipIntegrand, circMul, Prod.fst_add,
      Prod.snd_add, Submodule.coe_add, Pi.add_apply, mul_add, Bool.false_eq_true, ite_true,
      ite_false] <;> abel
  simp only [ballIpFun, e]
  exact Prod.ext (cInt_add (cInt_of_cCont (cCont_ipIntegrand u v true))
    (cInt_of_cCont (cCont_ipIntegrand u w true))) (cInt_add (cInt_of_cCont (cCont_ipIntegrand u v false))
    (cInt_of_cCont (cCont_ipIntegrand u w false)))

theorem ballIpFun_add_left (u u' v : BallV n) :
    ballIpFun (u + u') v = ballIpFun u v + ballIpFun u' v := by
  have e : ∀ i, ipIntegrand (u + u') v i = fun x => ipIntegrand u v i x + ipIntegrand u' v i x :=
    fun i => funext fun x => by cases i <;> simp only [ipIntegrand, circMul, Prod.fst_add,
      Prod.snd_add, Submodule.coe_add, Pi.add_apply, map_add, add_mul, Bool.false_eq_true,
      ite_true, ite_false] <;> abel
  simp only [ballIpFun, e]
  exact Prod.ext (cInt_add (cInt_of_cCont (cCont_ipIntegrand u v true))
    (cInt_of_cCont (cCont_ipIntegrand u' v true))) (cInt_add (cInt_of_cCont (cCont_ipIntegrand u v false))
    (cInt_of_cCont (cCont_ipIntegrand u' v false)))

/-- **The pairing** `⟨U, V⟩ = ∫_B U† V dV`, biadditive. -/
def ballIp : BallV n →+ BallV n →+ 𝔸 × 𝔸 :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (ballIpFun u) (ballIpFun_add_right u))
    fun u u' => AddMonoidHom.ext fun v => ballIpFun_add_left u u' v

/-- **Stokes' formula against a function with vanishing trace** ([ABBDeSMS14, Theorem 1]):
`⟨U, 𝒟S⟩ = 0` for `𝒟U = 0` and `tr S = 0`. -/
theorem ballIp_green {u s : BallV n} (hu : ballD u = 0) (hs : ballTr s = 0) :
    ballIp u (ballD s) = 0 := by
  have ht : ballTrL s = 0 := congrArg Subtype.val hs
  have hsb : ∀ ζ ∈ (𝔹).boundary, (s.1 : 𝔼 → 𝔸) (𝔢 ζ) = 0 ∧ (s.2 : 𝔼 → 𝔸) (𝔢 ζ) = 0 :=
    fun ζ hζ => ⟨congrArg Prod.fst (congrFun ht ⟨ζ, hζ⟩), congrArg Prod.snd (congrFun ht ⟨ζ, hζ⟩)⟩
  have hD := coe_ballD u
  have hu₁ : ∀ x, hDiracZ (u.1 : 𝔼 → 𝔸) x + hDiracZDagger (u.2 : 𝔼 → 𝔸) x = 0 := fun x => by
    have := congrFun hD.1 x
    rw [hu] at this
    exact this.symm
  have hu₂ : ∀ x, hDiracZDagger (u.1 : 𝔼 → 𝔸) x + hDiracZ (u.2 : 𝔼 → 𝔸) x = 0 := fun x => by
    have := congrFun hD.2 x
    rw [hu] at this
    exact this.symm
  have hR : ∀ x, (hRightDiracZ (fun y => 𝔠 ((u.1 : 𝔼 → 𝔸) y)) x +
      hRightDiracZDagger (fun y => 𝔠 ((u.2 : 𝔼 → 𝔸) y)) x,
      hRightDiracZDagger (fun y => 𝔠 ((u.1 : 𝔼 → 𝔸) y)) x +
        hRightDiracZ (fun y => 𝔠 ((u.2 : 𝔼 → 𝔸) y)) x) = 0 := fun x => by
    obtain ⟨a₁, b₁⟩ := hRightDiracZ_conj (partsDifferentiableAt_of_mem_hermPolyFun u.1.2 x)
    obtain ⟨a₂, b₂⟩ := hRightDiracZ_conj (partsDifferentiableAt_of_mem_hermPolyFun u.2.2 x)
    rw [a₁, b₁, a₂, b₂, ← map_add, ← map_add, hu₁, hu₂, map_zero]
    rfl
  have hSt := matrixStokes (D := 𝔹) isOpen_univ (subset_univ _) (partsContDiffOn_conj u.1.2)
    (partsContDiffOn_conj u.2.2) (partsContDiffOn_of_mem_hermPolyFun s.1.2 univ)
    (partsContDiffOn_of_mem_hermPolyFun s.2.2 univ)
  have k : ∀ x, circMul (hRightDiracZ (fun y => 𝔠 ((u.1 : 𝔼 → 𝔸) y)) x +
      hRightDiracZDagger (fun y => 𝔠 ((u.2 : 𝔼 → 𝔸) y)) x,
      hRightDiracZDagger (fun y => 𝔠 ((u.1 : 𝔼 → 𝔸) y)) x +
        hRightDiracZ (fun y => 𝔠 ((u.2 : 𝔼 → 𝔸) y)) x) ((s.1 : 𝔼 → 𝔸) x, (s.2 : 𝔼 → 𝔸) x) = 0 :=
    fun x => by rw [hR x]; simp [circMul]
  simp only [k, zero_add] at hSt
  rw [hIntegral_eq_zero (fun ζ hζ => by simp [circMul, (hsb ζ hζ).1, (hsb ζ hζ).2]),
    hIntegral_eq_zero (fun ζ hζ => by simp [circMul, (hsb ζ hζ).1, (hsb ζ hζ).2])] at hSt
  have hc := hermConst_ne_zero (n := n)
  have hDs := coe_ballD s
  have e₁ : ipIntegrand u (ballD s) true = fun x => (circMul (𝔠 ((u.1 : 𝔼 → 𝔸) x),
      𝔠 ((u.2 : 𝔼 → 𝔸) x)) (hDiracZ (s.1 : 𝔼 → 𝔸) x + hDiracZDagger (s.2 : 𝔼 → 𝔸) x,
        hDiracZDagger (s.1 : 𝔼 → 𝔸) x + hDiracZ (s.2 : 𝔼 → 𝔸) x)).1 := funext fun x => by
    simp only [ipIntegrand]; rw [hDs.1, hDs.2]; rfl
  have e₂ : ipIntegrand u (ballD s) false = fun x => (circMul (𝔠 ((u.1 : 𝔼 → 𝔸) x),
      𝔠 ((u.2 : 𝔼 → 𝔸) x)) (hDiracZ (s.1 : 𝔼 → 𝔸) x + hDiracZDagger (s.2 : 𝔼 → 𝔸) x,
        hDiracZDagger (s.1 : 𝔼 → 𝔸) x + hDiracZ (s.2 : 𝔼 → 𝔸) x)).2 := funext fun x => by
    simp only [ipIntegrand, Bool.false_eq_true, ite_false]; rw [hDs.1, hDs.2]; rfl
  change (hVol 𝔹 (ipIntegrand u (ballD s) true), hVol 𝔹 (ipIntegrand u (ballD s) false)) = 0
  rw [e₁, e₂]
  have h0 := Prod.mk.inj hSt.symm
  simp only [hVolW] at h0
  exact Prod.ext ((smul_eq_zero_iff_right hc).1 h0.1) ((smul_eq_zero_iff_right hc).1 h0.2)

/-- The Clifford coordinates of the real and imaginary parts of `y ∈ ℂ_{2n}` are the real and
imaginary parts of its complex Clifford coordinates. -/
theorem euclideanCliffordCoordinateEquiv_complexify (y : 𝔸) (S : Finset (Fin (n + 1 + n + 1))) :
    𝔈 (complexifyRe y) S = (complexCliffordCoord _ S y).re ∧
      𝔈 (complexifyIm y) S = (complexCliffordCoord _ S y).im := by
  induction y using TensorProduct.inductionOn with
  | tmul c a =>
    rw [complexifyRe_tmul, complexifyIm_tmul, complexCliffordCoord_tmul, map_smul, map_smul]
    simp [euclideanCliffordCoordinateEquiv]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx.1, hx.2, hy.1, hy.2, Complex.add_re,
      Complex.add_im, and_self]

private theorem eq_zero_of_coord {y : 𝔸} (h : ∀ S, complexCliffordCoord _ S y = 0) : y = 0 := by
  apply eq_zero_of_complexifyRe_of_complexifyIm
  · apply (𝔈).injective; funext S; rw [(euclideanCliffordCoordinateEquiv_complexify y S).1, h S]; simp
  · apply (𝔈).injective; funext S; rw [(euclideanCliffordCoordinateEquiv_complexify y S).2, h S]; simp

private theorem coord_ipIntegrand_self (u : BallV n) (x : 𝔼) :
    𝔈 (complexifyRe (ipIntegrand u u true x)) ∅ =
      (∑ S, Complex.normSq (complexCliffordCoord _ S ((u.1 : 𝔼 → 𝔸) x))) +
        ∑ S, Complex.normSq (complexCliffordCoord _ S ((u.2 : 𝔼 → 𝔸) x)) := by
  simp only [ipIntegrand, ite_true, circMul, map_add, Pi.add_apply, (euclideanCliffordCoordinateEquiv_complexify _ _).1,
    complexCliffordCoord_empty_conj_mul_self, Complex.ofReal_re]

/-- **The definiteness of the pairing**: `⟨U, U⟩ = 0` forces `U = 0`. -/
theorem ballIp_self {u : BallV n} (h : ballIp u u = 0) : u = 0 := by
  have h1 : hVol 𝔹 (ipIntegrand u u true) = 0 := congrArg Prod.fst h
  set μ := volume.restrict (domainInner 𝔹)
  have hc := cInt_of_cCont (cCont_ipIntegrand u u true)
  set g : 𝔼 → ℝ := fun x => 𝔈 (complexifyRe (ipIntegrand u u true x)) ∅ with hg
  have hgi : Integrable g μ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1 + n + 1)) => ℝ) ∅).integrable_comp hc.1
  have hint : ∫ x, g x ∂μ = 0 := by
    have e := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1 + n + 1)) => ℝ)
      ∅).integral_comp_comm hc.1
    have h2 : complexifyRe (hVol 𝔹 (ipIntegrand u u true)) = 0 := by rw [h1, map_zero]
    simp only [hVol, cInt, complexifyRe_cplx] at h2
    have h3 : ∫ x, 𝔈 (reF (ipIntegrand u u true) x) ∂μ = 0 := by
      have := congrArg 𝔈 h2
      rwa [LinearEquiv.apply_symm_apply, map_zero] at this
    rw [h3] at e
    exact e
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [hg]
    rw [coord_ipIntegrand_self]
    exact add_nonneg (Finset.sum_nonneg fun S _ => Complex.normSq_nonneg _)
      (Finset.sum_nonneg fun S _ => Complex.normSq_nonneg _)
  have hgc : Continuous g :=
    (continuous_apply ∅).comp (continuousOn_univ.1 (cCont_ipIntegrand u u true).1)
  have hzero : ∀ x ∈ domainInner 𝔹, g x = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨x₀, hx₀, hgx⟩ := hne
    have hpos : 0 < ∫ x, g x ∂μ := by
      rw [integral_pos_iff_support_of_nonneg hg0 hgi]
      have hO : IsOpen (Function.support g ∩ domainInner 𝔹) :=
        (isOpen_ne_fun hgc continuous_const).inter (isOpen_domainInner 𝔹)
      have hne : (Function.support g ∩ domainInner 𝔹).Nonempty := ⟨x₀, hgx, hx₀⟩
      rw [Measure.restrict_apply' (isOpen_domainInner 𝔹).measurableSet]
      exact hO.measure_pos volume hne
    linarith
  have hpt : ∀ x ∈ domainInner 𝔹, (u.1 : 𝔼 → 𝔸) x = 0 ∧ (u.2 : 𝔼 → 𝔸) x = 0 := by
    intro x hx
    have hx0 := hzero x hx
    simp only [hg] at hx0
    rw [coord_ipIntegrand_self] at hx0
    have hA := Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) =>
      Complex.normSq_nonneg (complexCliffordCoord _ S ((u.1 : 𝔼 → 𝔸) x))
    have hB := Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) =>
      Complex.normSq_nonneg (complexCliffordCoord _ S ((u.2 : 𝔼 → 𝔸) x))
    have hA0 := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => Complex.normSq_nonneg _).1
      (by linarith : ∑ S, Complex.normSq (complexCliffordCoord _ S ((u.1 : 𝔼 → 𝔸) x)) = 0)
    have hB0 := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => Complex.normSq_nonneg _).1
      (by linarith : ∑ S, Complex.normSq (complexCliffordCoord _ S ((u.2 : 𝔼 → 𝔸) x)) = 0)
    exact ⟨eq_zero_of_coord fun S => Complex.normSq_eq_zero.1 (hA0 S (Finset.mem_univ _)),
      eq_zero_of_coord fun S => Complex.normSq_eq_zero.1 (hB0 S (Finset.mem_univ _))⟩
  exact Prod.ext (Subtype.ext (eq_zero_of_eqOn_ball u.1.2 fun x hx => (hpt x hx).1))
    (Subtype.ext (eq_zero_of_eqOn_ball u.2.2 fun x hx => (hpt x hx).2))

/-! ## The calculus on the ball -/

variable (n) in
/-- **The operator calculus of [ABBDeSMS14, §3] on the unit ball**, on the circulant matrix
functions with polynomial entries: every hypothesis of `ClassicalAnalysis.DirichletCalculus`
holds, with the paper's constant `c = (−1)^{n(n+1)/2}(2i)ⁿ`, the matrix Dirac operator, the
matrix Teodorescu transform and Cauchy integral of the ball, the trace on the sphere and the
pairing `∫_B U† V`. -/
def ballDirichletCalculus : DirichletCalculus (BallV n) (BallB n) (𝔸 × 𝔸) where
  W _ := ⊤
  Wb _ := ⊤
  D := ballD
  Δ := ballLap
  σ := ballSwap
  T := ballT
  C := ballC
  tr := ballTr
  trExt := ballTrExt
  H := ballH
  c := hermConst n
  ip := ballIp
  c_ne_zero := hermConst_ne_zero
  W_succ_le _ := le_rfl
  σ_σ _ := rfl
  four_D_D := four_ballD_ballD
  D_mem _ _ _ := Submodule.mem_top
  T_mem _ _ _ := Submodule.mem_top
  C_mem _ _ _ := Submodule.mem_top
  tr_mem _ _ _ := Submodule.mem_top
  exists_tr _ g _ := let ⟨u, hu⟩ := ballTr_surjective g; ⟨u, Submodule.mem_top, hu⟩
  borelPompeiu u _ := ballBorelPompeiu u
  D_T u _ := ballD_ballT u
  D_C g _ := ballD_ballC g
  tr_C g _ := ballTr_ballC g
  trExt_eq g _ := by simp [ballTrExt]
  H_H := ballH_ballH
  green _ _ hu _ _ hs := ballIp_green hu hs
  ip_self _ _ h := ballIp_self h
  laplace_unique u _ htr hΔ := ballLaplace_unique u htr hΔ
  laplace_exists _ u _ := let ⟨z, h₁, h₂⟩ := ballLaplace_exists u; ⟨z, Submodule.mem_top, h₁, h₂⟩

private theorem ballDirichletCalculus_mem_W (k : ℕ) (u : BallV n) : u ∈ (ballDirichletCalculus n).W k :=
  Submodule.mem_top

private theorem ballDirichletCalculus_mem_Wb (k : ℕ) (g : BallB n) : g ∈ (ballDirichletCalculus n).Wb k :=
  Submodule.mem_top

/-- `P⁻ G = c G − tr C G` on the ball. -/
private theorem ballDirichletCalculus_pMinus (g : BallB n) :
    (ballDirichletCalculus n).pMinus g = hermConst n • g - ballTr (ballC g) := by
  have h := (ballDirichletCalculus n).pPlus_add_pMinus g
  rw [(ballDirichletCalculus n).pPlus_eq (ballDirichletCalculus_mem_Wb 1 g)] at h
  exact (eq_sub_of_add_eq' h).trans rfl

/-- **[ABBDeSMS14, Theorem 5] on the ball**: `𝒟Ξ = F`, `tr Ξ = G` is solvable iff
`c G − tr C G = tr T F`, the solution is unique and equal to `c⁻¹(C G + T F)`. -/
theorem ball_theorem_5 (F : BallV n) (G : BallB n) :
    ((∃ Ξ, ballD Ξ = F ∧ ballTr Ξ = G) ↔ hermConst n • G - ballTr (ballC G) = ballTr (ballT F)) ∧
      ∀ Ξ, ballD Ξ = F → ballTr Ξ = G → Ξ = (hermConst n)⁻¹ • (ballC G + ballT F) := by
  set S := ballDirichletCalculus n
  have h := S.exists_solution_iff (k := 0) (ballDirichletCalculus_mem_W 1 F)
    (ballDirichletCalculus_mem_Wb 1 G)
  rw [ballDirichletCalculus_pMinus] at h
  refine ⟨⟨fun ⟨Ξ, h₁, h₂⟩ => h.1 ⟨Ξ, ballDirichletCalculus_mem_W 1 Ξ, h₁, h₂⟩,
    fun h' => let ⟨Ξ, _, h₁, h₂⟩ := h.2 h'; ⟨Ξ, h₁, h₂⟩⟩, fun Ξ h₁ h₂ => ?_⟩
  exact S.solution_eq (ballDirichletCalculus_mem_W 1 Ξ) h₁ h₂

/-- **[ABBDeSMS14, Theorem 6] on the ball**: for `F` and an extension `H` of `G = tr H`,
`Ξ = c⁻¹(C G + T ℙ 𝒟H) + c⁻² T ℚ T F` solves `𝒟²Ξ = F`, `tr Ξ = G`, and the solution is unique. -/
theorem ball_theorem_6 (F H : BallV n) :
    ballD (ballD ((hermConst n)⁻¹ • (ballC (ballTr H) +
        ballT ((ballDirichletCalculus n).bergman (ballD H))) +
        ((hermConst n)⁻¹) ^ 2 • ballT ((ballDirichletCalculus n).bergmanCompl (ballT F)))) = F ∧
      ballTr ((hermConst n)⁻¹ • (ballC (ballTr H) +
        ballT ((ballDirichletCalculus n).bergman (ballD H))) +
        ((hermConst n)⁻¹) ^ 2 • ballT ((ballDirichletCalculus n).bergmanCompl (ballT F))) =
          ballTr H ∧
      ∀ Ξ Ξ', ballD (ballD Ξ) = F → ballD (ballD Ξ') = F → ballTr Ξ = ballTr H →
        ballTr Ξ' = ballTr H → Ξ = Ξ' := by
  obtain ⟨-, h₂, h₃⟩ := (ballDirichletCalculus n).dirichlet2_solution (k := 0)
    (ballDirichletCalculus_mem_W 0 F) (ballDirichletCalculus_mem_W 2 H) rfl
  exact ⟨h₃, h₂, fun Ξ Ξ' a b c d => (ballDirichletCalculus n).dirichlet2_unique
    (ballDirichletCalculus_mem_W 1 Ξ) (ballDirichletCalculus_mem_W 1 Ξ') a b c d⟩

/-- **[ABBDeSMS14, Theorem 7] on the ball**: `ℙ Ξ = C (tr T C)⁻¹ tr T Ξ` and
`ℚ Ξ = Ξ − C (tr T C)⁻¹ tr T Ξ`. -/
theorem ball_theorem_7 (Ξ : BallV n) :
    (ballDirichletCalculus n).bergman Ξ =
        ballC ((ballDirichletCalculus n).trTCInv 0 (ballTr (ballT Ξ))) ∧
      (ballDirichletCalculus n).bergmanCompl Ξ =
        Ξ - ballC ((ballDirichletCalculus n).trTCInv 0 (ballTr (ballT Ξ))) :=
  let h := (ballDirichletCalculus n).bergman_eq (k := 0) (ballDirichletCalculus_mem_W 1 Ξ)
  ⟨h.1, h.2.1⟩

end CliffordAnalysis
