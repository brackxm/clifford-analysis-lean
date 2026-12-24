/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.BallCoreSobolev
public import CliffordAnalysis.Hermitian.BallMatrixSobolev

/-!
# The polynomial core of [ABBDeSMS14] on the ball inside the circulant matrix distributions

The circulant matrix functions with polynomial entries on the
unit ball `B` of `ℝ^{2n}` (`BallV n`, `Hermitian/BallDirichletCalculus.lean`) as circulant matrix
distributions (`BallMatDist n`, `Hermitian/BallMatrixSobolev.lean`), through their real
coordinates:

* `cBasisVec`, `cCoord` — the real basis `1 ⊗ e_A`, `i ⊗ e_A` of `ℂ ⊗ ℝ_{0,2n}` and its dual
  coordinates (the real and imaginary parts in the Clifford basis), `cAssemble` the
  `ℂ ⊗ ℝ_{0,2n}`-valued functional with given coordinates;
* `ballPolyCoord u b A` — the coordinate polynomials of a `ℂ_{2n}`-valued polynomial function,
  the summands of the core norms `ballVSobolevSq`, `ballVTraceSq` (`polyQuad_eq_sum`);
  `ballPolyOfCoord` — the polynomial function with given coordinate polynomials;
* `ballPolyDist`, `ballEmb` — **the embedding of the core into the matrix distributions**,
  `⟨u, φ⟩ = ∫_B φ u`, coordinatewise; its image lies in every scale `W₂ᵏ(B)`
  (`ballEmb_mem`);
* `ballEmb_ballD` — **it intertwines the matrix Dirac operators**, `ι(𝒟u) = 𝒟(ιu)` (the
  Dirac operators `∂_X`, `∂_{X|}` of polynomials and of distributions built alike from partial
  derivatives and coefficient maps); `ballEmb_ballSwap` — and the swaps;
* `ballSphEmb`, `ballMatTr_ballEmb` — **and the traces**: the trace of `ιu` is the matrix function
  on the sphere with the restrictions of the coordinate polynomials as coordinates.

The Teodorescu transform and the Cauchy integral are intertwined by construction of their
extensions (`Hermitian/BallCompletedCalculus.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis MvPolynomial

open scoped TensorProduct Distributions

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "ℙ" => CliffordPolynomial (n + 1 + n + 1)
local notation "𝒫" => MvPolynomial (Fin (n + 1 + n + 1)) ℝ
local notation "κ" => cliffordPolynomialCoordinate (n + 1 + n + 1)
local notation "𝔟" => euclideanCliffordBasis (n + 1 + n + 1)
local notation "Ix" => Finset (Fin (n + 1 + n + 1))
local notation "𝔇" => 𝓓(ballOpens (n + 1 + n + 1), ℝ)
local notation "L2S" => Lp ℝ 2 (sphereMeasure (n + 1 + n + 1))

/-! ## Real coordinates of `ℂ ⊗ ℝ_{0,2n}` -/

variable (n) in
/-- The real basis of `ℂ ⊗ ℝ_{0,2n}`: `1 ⊗ e_A` (`b = false`) and `i ⊗ e_A` (`b = true`). -/
def cBasisVec (b : Bool) (A : Finset (Fin (n + 1 + n + 1))) : 𝔸 :=
  cond b (cplx 0 (𝔟 A)) (cplx (𝔟 A) 0)

variable (n) in
/-- The dual coordinates: the `e_A` coordinate of the real (`b = false`) or imaginary (`b = true`)
part. -/
def cCoord (b : Bool) (A : Finset (Fin (n + 1 + n + 1))) : 𝔸 →ₗ[ℝ] ℝ :=
  LinearMap.proj A ∘ₗ (𝔈).toLinearMap ∘ₗ cond b complexifyIm complexifyRe

theorem cCoord_false_apply (A : Ix) (x : 𝔸) : cCoord n false A x = 𝔈 (complexifyRe x) A := rfl

theorem cCoord_true_apply (A : Ix) (x : 𝔸) : cCoord n true A x = 𝔈 (complexifyIm x) A := rfl

private theorem cCoord_cplx (b : Bool) (A : Ix) (x y : ℛ) : cCoord n b A (cplx x y) = 𝔈 (cond b y x) A := by
  cases b <;> simp [cCoord_false_apply, cCoord_true_apply]

theorem cCoord_cBasisVec (b b' : Bool) (A B : Ix) :
    cCoord n b A (cBasisVec n b' B) = if b' = b ∧ B = A then 1 else 0 := by
  cases b <;> cases b' <;>
    simp [cBasisVec, cCoord_cplx, euclideanCliffordCoordinateEquiv_basis_apply]

/-- **Every element in the real coordinates.** -/
theorem sum_cCoord_smul (x : 𝔸) : ∑ b, ∑ A, cCoord n b A x • cBasisVec n b A = x := by
  refine complexify_ext ?_ ?_ <;>
  · simp only [map_add, map_sum, map_smul, Fintype.sum_bool, cBasisVec, Bool.cond_true, Bool.cond_false,
      complexifyRe_cplx, complexifyIm_cplx, smul_zero, Finset.sum_const_zero, zero_add, add_zero,
      cCoord_false_apply, cCoord_true_apply]
    exact (𝔟).sum_repr _

/-- A real functional of the values in the coordinates. -/
private theorem comp_eq_sum_cCoord {M : Type*} [AddCommMonoid M] [Module ℝ M] (ℓ : 𝔸 →ₗ[ℝ] ℝ)
    (G : M →ₗ[ℝ] 𝔸) : ℓ ∘ₗ G = ∑ b, ∑ A, ℓ (cBasisVec n b A) • (cCoord n b A ∘ₗ G) := by
  ext φ
  conv_lhs => rw [LinearMap.comp_apply, ← sum_cCoord_smul (G φ)]
  simp [map_sum, map_smul, mul_comm]

/-- **The coordinates separate.** -/
theorem ext_cCoord {M : Type*} [AddCommMonoid M] [Module ℝ M] {G G' : M →ₗ[ℝ] 𝔸}
    (h : ∀ b A, cCoord n b A ∘ₗ G = cCoord n b A ∘ₗ G') : G = G' :=
  LinearMap.ext fun φ => by
    rw [← sum_cCoord_smul (G φ), ← sum_cCoord_smul (G' φ)]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun A _ => by
      rw [← LinearMap.comp_apply, h b A, LinearMap.comp_apply]

theorem cCoord_false_smul (A : Ix) (c : ℂ) (x : 𝔸) :
    cCoord n false A (c • x) = c.re * cCoord n false A x - c.im * cCoord n true A x := by
  simp [cCoord_false_apply, cCoord_true_apply, complexifyRe_smul]

theorem cCoord_true_smul (A : Ix) (c : ℂ) (x : 𝔸) :
    cCoord n true A (c • x) = c.re * cCoord n true A x + c.im * cCoord n false A x := by
  simp [cCoord_false_apply, cCoord_true_apply, complexifyIm_smul]

/-- The `ℂ ⊗ ℝ_{0,2n}`-valued functional with given real coordinates. -/
def cAssemble {M : Type*} [AddCommMonoid M] [Module ℝ M] (g : Bool → Ix → M →ₗ[ℝ] ℝ) :
    M →ₗ[ℝ] 𝔸 :=
  ∑ b, ∑ A, (g b A).smulRight (cBasisVec n b A)

theorem cCoord_comp_cAssemble {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (g : Bool → Ix → M →ₗ[ℝ] ℝ) (b : Bool) (A : Ix) : cCoord n b A ∘ₗ cAssemble g = g b A := by
  ext φ
  simp [cAssemble, cCoord_cBasisVec]
  cases b <;> simp

theorem cAssemble_apply {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (g : Bool → Ix → M →ₗ[ℝ] ℝ) (φ : M) : cAssemble g φ = ∑ b, ∑ A, g b A φ • cBasisVec n b A := by
  simp [cAssemble, LinearMap.sum_apply]

@[simp] theorem cCoord_cAssemble_apply {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (g : Bool → Ix → M →ₗ[ℝ] ℝ) (b : Bool) (A : Ix) (φ : M) : cCoord n b A (cAssemble g φ) = g b A φ :=
  LinearMap.congr_fun (cCoord_comp_cAssemble g b A) φ

theorem comp_cAssemble {M : Type*} [AddCommMonoid M] [Module ℝ M] (ℓ : 𝔸 →ₗ[ℝ] ℝ)
    (g : Bool → Ix → M →ₗ[ℝ] ℝ) :
    ℓ ∘ₗ cAssemble g = ∑ b, ∑ A, ℓ (cBasisVec n b A) • g b A := by
  rw [comp_eq_sum_cCoord ℓ]
  simp only [cCoord_comp_cAssemble]

/-- **A distribution lies in `W₂ᵏ(B)` once its real coordinates do.** -/
private theorem mem_ballDistSobolev_of_cCoord {k : ℕ} {T : BallDist n}
    (h : ∀ b A, ∃ f ∈ ballSobolev (N := n + 1 + n + 1) k, cCoord n b A ∘ₗ T = ballDist f) :
    T ∈ ballDistSobolev n k := fun ℓ => by
  choose f hf e using h
  refine ⟨∑ b, ∑ A, ℓ (cBasisVec n b A) • f b A, Submodule.sum_mem _ fun b _ =>
    Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (hf b A), ?_⟩
  rw [comp_eq_sum_cCoord ℓ, map_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [map_sum]; exact Finset.sum_congr rfl fun A _ => by rw [e, map_smul]

/-- A distribution in `W₂ᵏ(B)` built from coordinates in `W₂ᵏ(B)`. -/
theorem cAssemble_mem {k : ℕ} {f : Bool → Ix → BallL2 (n + 1 + n + 1)}
    (hf : ∀ b A, f b A ∈ ballSobolev k) :
    cAssemble (fun b A => ballDist (f b A)) ∈ ballDistSobolev n k :=
  mem_ballDistSobolev_of_cCoord fun b A => ⟨f b A, hf b A, cCoord_comp_cAssemble _ b A⟩

/-! ## The coordinate polynomials of the core -/

/-- **The coordinate polynomials** of a `ℂ_{2n}`-valued polynomial function: the `e_A` coordinate
of its real (`b = false`) or imaginary (`b = true`) part. -/
def ballPolyCoord (u : BallPoly n) (b : Bool) (A : Ix) : 𝒫 :=
  κ (polyEquiv.symm (cond b (imP u) (reP u))) A

theorem ballPolyCoord_add (u v : BallPoly n) (b : Bool) (A : Ix) :
    ballPolyCoord (u + v) b A = ballPolyCoord u b A + ballPolyCoord v b A := by
  cases b <;> simp [ballPolyCoord, reP_add, imP_add]

theorem ballPolyCoord_false_smul (c : ℂ) (u : BallPoly n) (A : Ix) :
    ballPolyCoord (c • u) false A = c.re • ballPolyCoord u false A - c.im • ballPolyCoord u true A := by
  simp [ballPolyCoord, reP_smul]

theorem ballPolyCoord_true_smul (c : ℂ) (u : BallPoly n) (A : Ix) :
    ballPolyCoord (c • u) true A = c.re • ballPolyCoord u true A + c.im • ballPolyCoord u false A := by
  simp [ballPolyCoord, imP_smul]

private theorem ballPolyCoord_zero (b : Bool) (A : Ix) : ballPolyCoord (0 : BallPoly n) b A = 0 := by
  cases b
  · simpa using ballPolyCoord_false_smul (0 : ℂ) (0 : BallPoly n) A
  · simpa using ballPolyCoord_true_smul (0 : ℂ) (0 : BallPoly n) A

private theorem ballPolyCoord_neg (u : BallPoly n) (b : Bool) (A : Ix) :
    ballPolyCoord (-u) b A = -ballPolyCoord u b A := by
  have e : -u = (-1 : ℂ) • u := (neg_one_smul ℂ u).symm
  cases b
  · rw [e, ballPolyCoord_false_smul]; simp
  · rw [e, ballPolyCoord_true_smul]; simp

theorem ballPolyCoord_sub (u v : BallPoly n) (b : Bool) (A : Ix) :
    ballPolyCoord (u - v) b A = ballPolyCoord u b A - ballPolyCoord v b A := by
  rw [sub_eq_add_neg, ballPolyCoord_add, ballPolyCoord_neg, ← sub_eq_add_neg]

/-- The core norms are sums over the coordinate polynomials. -/
theorem polyQuad_eq_sum (F : 𝒫 → ℝ) (u : BallPoly n) :
    polyQuad F u = ∑ b, ∑ A, F (ballPolyCoord u b A) := by
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- **The polynomial function with given coordinate polynomials.** -/
def ballPolyOfCoord (q : Bool → Ix → 𝒫) : BallPoly n :=
  ⟨fun x => cplx (((polyEquiv (n := n) (∑ A, 𝔟 A ⊗ₜ[ℝ] q false A) : realPolyFun n) : 𝔼 → ℛ) x)
    (((polyEquiv (n := n) (∑ A, 𝔟 A ⊗ₜ[ℝ] q true A) : realPolyFun n) : 𝔼 → ℛ) x),
    cplx_mem_hermPolyFun (polyEquiv _).2 (polyEquiv _).2⟩

private theorem coord_sum_tmul (q : Ix → 𝒫) (A : Ix) : κ (∑ B, 𝔟 B ⊗ₜ[ℝ] q B) A = q A := by
  rw [map_sum, Finset.sum_apply]
  simp only [cliffordPolynomialCoordinate_tmul, euclideanCliffordCoordinateEquiv_basis_apply,
    ite_smul, one_smul, zero_smul]
  simp

theorem ballPolyCoord_ballPolyOfCoord (q : Bool → Ix → 𝒫) (b : Bool) (A : Ix) :
    ballPolyCoord (ballPolyOfCoord q) b A = q b A := by
  have hre : reP (ballPolyOfCoord q) = polyEquiv (n := n) (∑ A, 𝔟 A ⊗ₜ[ℝ] q false A) :=
    Subtype.ext (funext fun x => by simp [reP, reF, ballPolyOfCoord])
  have him : imP (ballPolyOfCoord q) = polyEquiv (n := n) (∑ A, 𝔟 A ⊗ₜ[ℝ] q true A) :=
    Subtype.ext (funext fun x => by simp [imP, imF, ballPolyOfCoord])
  cases b
  · simp only [ballPolyCoord, Bool.cond_false, hre, LinearEquiv.symm_apply_apply, coord_sum_tmul]
  · simp only [ballPolyCoord, Bool.cond_true, him, LinearEquiv.symm_apply_apply, coord_sum_tmul]

/-- The coordinate polynomials determine the polynomial function. -/
private theorem ballPoly_ext {u v : BallPoly n} (h : ∀ b A, ballPolyCoord u b A = ballPolyCoord v b A) :
    u = v := by
  have hre : reP u = reP v := polyEquiv.symm.injective
    (cliffordPolynomialCoordinate_injective _ (funext fun A => h false A))
  have him : imP u = imP v := polyEquiv.symm.injective
    (cliffordPolynomialCoordinate_injective _ (funext fun A => h true A))
  refine Subtype.ext (funext fun x => complexify_ext ?_ ?_)
  · exact congrFun (congrArg Subtype.val hre) x
  · exact congrFun (congrArg Subtype.val him) x

/-! ## The embedding -/

/-- **A `ℂ_{2n}`-valued polynomial function as a distribution on the ball**,
`⟨u, φ⟩ = ∫_B φ u`, coordinatewise. -/
def ballPolyDistFun (u : BallPoly n) : BallDist n :=
  cAssemble fun b A => ballDist (ballPolyLp (ballPolyCoord u b A))

/-- **A `ℂ_{2n}`-valued polynomial function as a distribution on the ball**, as a linear map. -/
def ballPolyDist : BallPoly n →ₗ[ℂ] BallDist n where
  toFun := ballPolyDistFun
  map_add' u v := by
    refine ext_cCoord fun b A => ?_
    rw [LinearMap.comp_add]
    simp only [ballPolyDistFun, cCoord_comp_cAssemble, ballPolyCoord_add, map_add]
  map_smul' c u := by
    refine ext_cCoord fun b A => LinearMap.ext fun φ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply]
    cases b
    · rw [cCoord_false_smul]
      simp [ballPolyDistFun, ballPolyCoord_false_smul]
    · rw [cCoord_true_smul]
      simp [ballPolyDistFun, ballPolyCoord_true_smul]

private theorem ballPolyDist_apply (u : BallPoly n) : ballPolyDist u = ballPolyDistFun u := rfl

theorem cCoord_comp_ballPolyDist (u : BallPoly n) (b : Bool) (A : Ix) :
    cCoord n b A ∘ₗ ballPolyDist u = ballDist (ballPolyLp (ballPolyCoord u b A)) := by
  rw [ballPolyDist_apply, ballPolyDistFun]
  exact cCoord_comp_cAssemble _ b A

/-- The real coordinates of `ιu` for any real functional of the values. -/
private theorem comp_ballPolyDist (ℓ : 𝔸 →ₗ[ℝ] ℝ) (u : BallPoly n) :
    ℓ ∘ₗ ballPolyDist u =
      ballDist (ballPolyLp (∑ b, ∑ A, ℓ (cBasisVec n b A) • ballPolyCoord u b A)) := by
  rw [comp_eq_sum_cCoord ℓ]
  simp only [cCoord_comp_ballPolyDist, map_sum, map_smul]

private theorem ballPolyDist_mem (k : ℕ) (u : BallPoly n) : ballPolyDist u ∈ ballDistSobolev n k := by
  rw [ballPolyDist_apply, ballPolyDistFun]
  exact cAssemble_mem fun b A => ballPolyLp_mem_ballSobolev k _

variable (n) in
/-- **The embedding of the polynomial core into the circulant matrix distributions.** -/
def ballEmb : BallV n →ₗ[ℂ] BallMatDist n := LinearMap.prodMap ballPolyDist ballPolyDist

theorem ballEmb_apply (u : BallV n) : ballEmb n u = (ballPolyDist u.1, ballPolyDist u.2) := rfl

/-- **The core lies in every scale `W₂ᵏ(B)`.** -/
theorem ballEmb_mem (k : ℕ) (u : BallV n) : ballEmb n u ∈ ballMatSobolev n k :=
  ⟨ballPolyDist_mem k u.1, ballPolyDist_mem k u.2⟩

/-! ## The Dirac operators -/

/-- A complex operator on the core is intertwined with one on the distributions. -/
private abbrev Intertw (P : BallPoly n →ₗ[ℂ] BallPoly n) (O : BallDist n →ₗ[ℂ] BallDist n) : Prop :=
  ∀ u, ballPolyDist (P u) = O (ballPolyDist u)

private theorem Intertw.comp {P P' : BallPoly n →ₗ[ℂ] BallPoly n} {O O' : BallDist n →ₗ[ℂ] BallDist n}
    (h : Intertw P O) (h' : Intertw P' O') : Intertw (P ∘ₗ P') (O ∘ₗ O') := by
  intro u
  rw [LinearMap.comp_apply, h, h']; rfl

private theorem Intertw.add {P P' : BallPoly n →ₗ[ℂ] BallPoly n} {O O' : BallDist n →ₗ[ℂ] BallDist n}
    (h : Intertw P O) (h' : Intertw P' O') : Intertw (P + P') (O + O') := by
  intro u
  rw [LinearMap.add_apply, map_add, h, h']; rfl

private theorem Intertw.sub {P P' : BallPoly n →ₗ[ℂ] BallPoly n} {O O' : BallDist n →ₗ[ℂ] BallDist n}
    (h : Intertw P O) (h' : Intertw P' O') : Intertw (P - P') (O - O') := by
  intro u
  rw [LinearMap.sub_apply, map_sub, h, h']; rfl

private theorem Intertw.smul {P : BallPoly n →ₗ[ℂ] BallPoly n} {O : BallDist n →ₗ[ℂ] BallDist n}
    (c : ℂ) (h : Intertw P O) : Intertw (c • P) (c • O) := by
  intro u
  rw [LinearMap.smul_apply, map_smul, h]; rfl

/-- A real operator on the Clifford polynomials, complexified on the core. -/
private abbrev cOp (L : ℙ →ₗ[ℝ] ℙ) : BallPoly n →ₗ[ℂ] BallPoly n := complexOp (liftOp L)

private theorem ballPolyCoord_cOp (L : ℙ →ₗ[ℝ] ℙ) (u : BallPoly n) (b : Bool) (A : Ix) :
    ballPolyCoord (cOp L u) b A = κ (L (polyEquiv.symm (cond b (imP u) (reP u)))) A := by
  cases b <;> simp [ballPolyCoord, reP_complexOp, imP_complexOp, liftOp]

private theorem cOp_comp (L L' : ℙ →ₗ[ℝ] ℙ) : cOp (L ∘ₗ L') = (cOp L ∘ₗ cOp L' : BallPoly n →ₗ[ℂ] _) :=
  LinearMap.ext fun u => ballPoly_ext fun b A => by
    simp only [LinearMap.comp_apply, ballPolyCoord_cOp]
    cases b <;> simp [reP_complexOp, imP_complexOp, liftOp]

private theorem cOp_add (L L' : ℙ →ₗ[ℝ] ℙ) : cOp (L + L') = (cOp L + cOp L' : BallPoly n →ₗ[ℂ] _) :=
  LinearMap.ext fun u => ballPoly_ext fun b A => by
    simp only [LinearMap.add_apply, ballPolyCoord_add, ballPolyCoord_cOp, map_add, Pi.add_apply]

private theorem cOp_sum {ι : Type*} (s : Finset ι) (L : ι → ℙ →ₗ[ℝ] ℙ) :
    cOp (∑ i ∈ s, L i) = (∑ i ∈ s, cOp (L i) : BallPoly n →ₗ[ℂ] _) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine LinearMap.ext fun u => ballPoly_ext fun b A => ?_
    simp [ballPolyCoord_cOp, ballPolyCoord_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cOp_add, ih]

private theorem Intertw.sum {ι : Type*} (s : Finset ι) {P : ι → BallPoly n →ₗ[ℂ] BallPoly n}
    {O : ι → BallDist n →ₗ[ℂ] BallDist n} (h : ∀ i, Intertw (P i) (O i)) :
    Intertw (∑ i ∈ s, P i) (∑ i ∈ s, O i) := by
  intro u
  simp only [LinearMap.sum_apply, map_sum, h]

/-- The partial derivatives. -/
private theorem intertw_partial (i : Fin (n + 1 + n + 1)) :
    Intertw (cOp (n := n) ((polynomialPartialDerivative i).restrictScalars ℝ)) (ballDistDeriv n i) := by
  intro u
  refine ext_cCoord fun b A => ?_
  · rw [cCoord_comp_ballPolyDist, ballPolyCoord_cOp, LinearMap.restrictScalars_apply,
      cliffordPolynomialCoordinate_polynomialPartialDerivative]
    have h := isBallWeakDeriv_ballPolyLp (N := n + 1 + n + 1) i (ballPolyCoord u b A)
    rw [IsBallWeakDeriv] at h
    rw [show κ (polyEquiv.symm (cond b (imP u) (reP u))) A = ballPolyCoord u b A from rfl, h,
      ← cCoord_comp_ballPolyDist]
    ext φ
    simp

private theorem baseChange_cplx (φ : ℛ →ₗ[ℝ] ℛ) (x y : ℛ) :
    φ.baseChange ℂ (cplx x y) = cplx (φ x) (φ y) := by
  simp [cplx, LinearMap.baseChange_tmul]

/-- The coefficient maps. -/
private theorem intertw_rTensor (φ : ℛ →ₗ[ℝ] ℛ) :
    Intertw (cOp (n := n) (LinearMap.rTensor _ φ)) (valMap (φ.baseChange ℂ)) := by
  intro u
  refine ext_cCoord fun b A => LinearMap.ext fun ψ => ?_
  · rw [cCoord_comp_ballPolyDist, ballPolyCoord_cOp, coord_rTensor, LinearMap.comp_apply,
      valMap_apply, ballPolyDist_apply, ballPolyDistFun, cAssemble_apply]
    have e : ∀ B, κ (polyEquiv.symm (cond b (imP u) (reP u))) B = ballPolyCoord u b B := fun B => rfl
    simp only [e, map_sum, map_smul, LinearMap.map_smul_of_tower, LinearMap.sum_apply,
      LinearMap.smul_apply, cBasisVec, smul_eq_mul]
    rw [Fintype.sum_bool]
    cases b <;>
    · simp only [baseChange_cplx, cCoord_cplx, map_zero, Bool.cond_true, Bool.cond_false,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private theorem mulLeft_eq_baseChange (a : ℛ) :
    LinearMap.mulLeft ℂ ((1 : ℂ) ⊗ₜ[ℝ] a) = (LinearMap.mulLeft ℝ a).baseChange ℂ := by
  ext x
  simp [Algebra.TensorProduct.tmul_mul_tmul]

private theorem leftCliffordMulRealLinear_eq (a : ℛ) :
    leftCliffordMulRealLinear a = LinearMap.rTensor _ (LinearMap.mulLeft ℝ a) :=
  LinearMap.ext fun P => smul_eq_rTensor a P

private theorem intertw_dirac :
    Intertw (cOp (n := n) (polynomialDiracLinearMap (n := n + 1 + n + 1))) (ballDistDiracX n) := by
  rw [polynomialDiracLinearMap, cOp_sum, ballDistDiracX]
  refine Intertw.sum _ fun i => ?_
  rw [cOp_comp, leftCliffordMulRealLinear_eq, ballDistLmul, ballGen, mulLeft_eq_baseChange]
  exact (intertw_rTensor _).comp (intertw_partial i)

/-- **`ι ∂_X = ∂_X ι`.** -/
private theorem ballPolyDist_ballCDirac (u : BallPoly n) :
    ballPolyDist (ballCDirac u) = ballDistDiracX n (ballPolyDist u) := by
  unfold ballCDirac diracR
  exact intertw_dirac u

/-- **`ι ∂_{X|} = ∂_{X|} ι`.** -/
private theorem ballPolyDist_ballCDiracJ (u : BallPoly n) :
    ballPolyDist (ballCDiracJ u) = ballDistDiracJ n (ballPolyDist u) := by
  have h : Intertw (cOp (n := n) (rotDiracP (sJSpin n))) (ballDistDiracJ n) := by
    unfold rotDiracP rotP ballDistDiracJ ballDistAd
    rw [cOp_comp, cOp_comp]
    exact (intertw_rTensor _).comp (intertw_dirac.comp (intertw_rTensor _))
  unfold ballCDiracJ diracJR
  exact h u

private theorem intertw_dZ : Intertw (ballDZ (n := n)) (ballDistDZ n) := by
  have h1 : Intertw (ballCDirac (n := n)) (ballDistDiracX n) := ballPolyDist_ballCDirac
  have h2 : Intertw (ballCDiracJ (n := n)) (ballDistDiracJ n) := ballPolyDist_ballCDiracJ
  exact (h1.sub (h2.smul Complex.I)).smul _

private theorem intertw_dZd : Intertw (ballDZd (n := n)) (ballDistDZd n) := by
  have h1 : Intertw (ballCDirac (n := n)) (ballDistDiracX n) := ballPolyDist_ballCDirac
  have h2 : Intertw (ballCDiracJ (n := n)) (ballDistDiracJ n) := ballPolyDist_ballCDiracJ
  exact (h1.add (h2.smul Complex.I)).smul _

/-- **`ι 𝒟 = 𝒟 ι`**: the embedding intertwines the matrix Dirac operators. -/
theorem ballEmb_ballD (u : BallV n) : ballEmb n (ballD u) = ballMatD n (ballEmb n u) := by
  refine Prod.ext ?_ ?_
  · change ballPolyDist (ballDZ u.1 + ballDZd u.2) =
      ballDistDZ n (ballPolyDist u.1) + ballDistDZd n (ballPolyDist u.2)
    rw [map_add, intertw_dZ, intertw_dZd]
  · change ballPolyDist (ballDZd u.1 + ballDZ u.2) =
      ballDistDZd n (ballPolyDist u.1) + ballDistDZ n (ballPolyDist u.2)
    rw [map_add, intertw_dZ, intertw_dZd]

/-- `ι σ = σ ι`. -/
theorem ballEmb_ballSwap (u : BallV n) : ballEmb n (ballSwap u) = ballMatSwap n (ballEmb n u) := rfl

/-! ## The trace -/

/-- **The trace of a `ℂ_{2n}`-valued polynomial function** as a function on the sphere, the
restrictions of its coordinate polynomials as coordinates. -/
def ballPolySphFun (u : BallPoly n) : SphereDist n :=
  cAssemble fun b A => innerₗ L2S (sphereRestrictLp _ (ballPolyCoord u b A))

/-- The trace of a `ℂ_{2n}`-valued polynomial function, as a linear map. -/
def ballPolySph : BallPoly n →ₗ[ℂ] SphereDist n where
  toFun := ballPolySphFun
  map_add' u v := by
    refine ext_cCoord fun b A => ?_
    rw [LinearMap.comp_add]
    simp only [ballPolySphFun, cCoord_comp_cAssemble, ballPolyCoord_add, map_add]
  map_smul' c u := by
    refine ext_cCoord fun b A => LinearMap.ext fun φ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply]
    cases b
    · rw [cCoord_false_smul]
      simp [ballPolySphFun, ballPolyCoord_false_smul]
    · rw [cCoord_true_smul]
      simp [ballPolySphFun, ballPolyCoord_true_smul]

private theorem ballPolySph_apply (u : BallPoly n) : ballPolySph u = ballPolySphFun u := rfl

theorem cCoord_comp_ballPolySph (u : BallPoly n) (b : Bool) (A : Ix) :
    cCoord n b A ∘ₗ ballPolySph u = innerₗ L2S (sphereRestrictLp _ (ballPolyCoord u b A)) := by
  rw [ballPolySph_apply, ballPolySphFun]
  exact cCoord_comp_cAssemble _ b A

variable (n) in
/-- The traces of the core as circulant matrix functions on the sphere. -/
def ballSphEmb : BallV n →ₗ[ℂ] SphereMatDist n := LinearMap.prodMap ballPolySph ballPolySph

private theorem ballDistTrace_ballPolyDist (u : BallPoly n) :
    ballDistTrace n ⟨ballPolyDist u, ballPolyDist_mem 1 u⟩ = ballPolySph u := by
  refine ext_cCoord fun b A => ?_
  · have h := comp_ballDistTraceFun ⟨ballPolyDist u, ballPolyDist_mem 1 u⟩ (cCoord n b A)
      (ballPolyLp_mem_ballSobolev 1 _) (cCoord_comp_ballPolyDist u b A)
    rw [ballTrace_ballPolyLp] at h
    rw [ballDistTrace_apply, h, cCoord_comp_ballPolySph]

/-- **The trace of the embedded core** is the embedded trace. -/
theorem ballMatTr_ballEmb (u : BallV n) : ballMatTr n (ballEmb n u) = ballSphEmb n u := by
  rw [ballMatTr_of_mem (ballEmb_mem 1 u)]
  exact Prod.ext (ballDistTrace_ballPolyDist u.1) (ballDistTrace_ballPolyDist u.2)

end CliffordAnalysis
