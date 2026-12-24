/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.CliffordHermiteOrthogonality
public import ClassicalAnalysis.DiracWeyl.HermitianGeneralizedCliffordHermite
public import CliffordAnalysis.Hermitian.ComplexStructureExtension

/-!
# The generalized Hermitean Clifford–Hermite polynomials as functions

[BDeSDeSS09, §4]: on the smooth `ℂ_{2n}`-valued functions of `ℝ^{2n}` (`smoothDiracWeylC (n + n)`), the
four types `H_{s,k,ℓ}` of `ClassicalAnalysis/DiracWeyl/HermitianGeneralizedCliffordHermite.lean` are
multiplication operators:

* `IsLeftMulOp` — `(T g)(ξ) = (T 1)(ξ) g(ξ)`, the pointwise product of `ℂ_{2n}`; the coordinates,
  the generators and everything built from them are (`isLeftMulOp_X`, `isLeftMulOp_G`, `isLeftMulOp_mul`,
  …, `isLeftMulOp_radOp`), so `ghcOdd₁ k ℓ p P = H_{2p+1,k,ℓ}^{(1)} P` with the polynomial
  `H_{2p+1,k,ℓ}^{(1)} = ghcOdd₁ k ℓ p 1` (`ghcPoly₁`, …, `ghcOdd₁_apply`, …);
* `ghc_rodrigues_gaussian` — **(12)**: `D_s(∂_z, ∂_z†)(e^{−|z|²/2} P_{k,ℓ}) = e^{−|z|²/2} H_{s,k,ℓ} P_{k,ℓ}` for an
  `h`-spherical monogenic `P_{k,ℓ}`, with the Euclidean `∂_X^{2p}(e^{−|X|²/2}P) = H_{2p,k+ℓ}(X)e^{−|X|²/2}P` of the
  proof of Proposition 1 (`gchp_rodrigues_gaussian`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem Polynomial

namespace CliffordAnalysis

variable {m n : ℕ}

local notation "𝔖" => smoothDiracWeylC m
local notation "𝒮" => smoothDiracWeylC (n + n)

/-! ## Left multiplications -/

/-- `T` acts as the left multiplication by the function `T 1`: `(T g)(ξ) = (T 1)(ξ) g(ξ)`. -/
def IsLeftMulOp (T : Module.End ℂ (cliffordSmoothFun m)) : Prop :=
  ∀ g ξ, T g ξ = cliffordCoordMul (T (smoothOneC m) ξ) (g ξ)

private theorem isLeftMulOp_one : IsLeftMulOp (1 : Module.End ℂ (cliffordSmoothFun m)) := fun g ξ => by
  simp [smoothOneC_apply, cliffordCoordMul_cliffordC_one_left]

private theorem isLeftMulOp_X (j : Fin m) : IsLeftMulOp ((𝔖).X j) := fun g ξ => by
  simp only [smoothDiracWeylC_X_apply, smoothOneC_apply, cliffordCoordMul_smul_left,
    cliffordCoordMul_cliffordC_one_left]

private theorem isLeftMulOp_G (j : Fin m) : IsLeftMulOp ((𝔖).G j) := fun g ξ => by
  simp [smoothOneC_apply, cliffordMulC_cliffordC, cliffordCoordMul_cliffordC_left]

theorem IsLeftMulOp.mul {T U : Module.End ℂ (cliffordSmoothFun m)} (hT : IsLeftMulOp T)
    (hU : IsLeftMulOp U) : IsLeftMulOp (T * U) := fun g ξ => by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hT, hU, hT (U (smoothOneC m)), hU (smoothOneC m),
    smoothOneC_apply, cliffordCoordMul_cliffordC_one_right, cliffordCoordMul_assoc]

private theorem IsLeftMulOp.add {T U : Module.End ℂ (cliffordSmoothFun m)} (hT : IsLeftMulOp T)
    (hU : IsLeftMulOp U) : IsLeftMulOp (T + U) := fun g ξ => by
  simp only [LinearMap.add_apply, cliffordSmoothFun.add_apply, hT g ξ, hU g ξ, cliffordCoordMul_add_left]

private theorem IsLeftMulOp.sub {T U : Module.End ℂ (cliffordSmoothFun m)} (hT : IsLeftMulOp T)
    (hU : IsLeftMulOp U) : IsLeftMulOp (T - U) := fun g ξ => by
  simp only [LinearMap.sub_apply, cliffordSmoothFun.sub_apply, hT g ξ, hU g ξ, cliffordCoordMul_sub_left]

private theorem IsLeftMulOp.smul {T : Module.End ℂ (cliffordSmoothFun m)} (c : ℂ) (hT : IsLeftMulOp T) :
    IsLeftMulOp (c • T) := fun g ξ => by
  simp only [LinearMap.smul_apply, cliffordSmoothFun.smul_apply, hT g ξ, cliffordCoordMul_smul_left]

private theorem IsLeftMulOp.neg {T : Module.End ℂ (cliffordSmoothFun m)} (hT : IsLeftMulOp T) :
    IsLeftMulOp (-T) := by
  rw [← neg_one_smul ℂ T]; exact hT.smul _

private theorem IsLeftMulOp.sum {ι : Type*} (s : Finset ι) {T : ι → Module.End ℂ (cliffordSmoothFun m)}
    (hT : ∀ i ∈ s, IsLeftMulOp (T i)) : IsLeftMulOp (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro g ξ; simp [cliffordCoordMul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add (ih fun i hi => hT i (Finset.mem_insert_of_mem hi))

private theorem isLeftMulOp_natCast (k : ℕ) : IsLeftMulOp (k : Module.End ℂ (cliffordSmoothFun m)) := by
  rw [show (k : Module.End ℂ (cliffordSmoothFun m)) = (k : ℂ) • 1 by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]]
  exact isLeftMulOp_one.smul _

private theorem IsLeftMulOp.pow {T : Module.End ℂ (cliffordSmoothFun m)} (hT : IsLeftMulOp T) (k : ℕ) :
    IsLeftMulOp (T ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isLeftMulOp_one
  | succ k ih => rw [pow_succ]; exact ih.mul hT

private theorem IsLeftMulOp.aeval {T : Module.End ℂ (cliffordSmoothFun m)} (hT : IsLeftMulOp T) (a : ℂ[X]) :
    IsLeftMulOp (Polynomial.aeval T a) := by
  induction a using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact isLeftMulOp_one.smul c
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial k c _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hT.pow _).smul c

private theorem isLeftMulOp_zCoord (j : Fin n) : IsLeftMulOp ((𝒮).zCoord j) :=
  (isLeftMulOp_X _).add ((isLeftMulOp_X _).smul _)

private theorem isLeftMulOp_zcCoord (j : Fin n) : IsLeftMulOp ((𝒮).zcCoord j) :=
  (isLeftMulOp_X _).sub ((isLeftMulOp_X _).smul _)

private theorem isLeftMulOp_witt (j : Fin n) : IsLeftMulOp ((𝒮).witt j) := by
  rw [(𝒮).witt_eq]
  exact ((isLeftMulOp_G _).sub ((isLeftMulOp_G _).smul _)).smul _

private theorem isLeftMulOp_wittDagger (j : Fin n) : IsLeftMulOp ((𝒮).wittDagger j) := by
  rw [(𝒮).wittDagger_eq]
  exact (((isLeftMulOp_G _).add ((isLeftMulOp_G _).smul _)).smul _).neg

theorem isLeftMulOp_hz : IsLeftMulOp (𝒮).hz :=
  IsLeftMulOp.sum _ fun j _ => (isLeftMulOp_witt j).mul (isLeftMulOp_zCoord j)

theorem isLeftMulOp_hzDagger : IsLeftMulOp (𝒮).hzDagger :=
  IsLeftMulOp.sum _ fun j _ => (isLeftMulOp_wittDagger j).mul (isLeftMulOp_zcCoord j)

private theorem isLeftMulOp_spinEuler : IsLeftMulOp (𝒮).spinEuler :=
  IsLeftMulOp.sum _ fun j _ => (isLeftMulOp_wittDagger j).mul (isLeftMulOp_witt j)

private theorem isLeftMulOp_pos : IsLeftMulOp (𝔖).pos :=
  IsLeftMulOp.sum _ fun j _ => (isLeftMulOp_G j).mul (isLeftMulOp_X j)

private theorem isLeftMulOp_twistedPos : IsLeftMulOp (𝒮).twistedPos := by
  rw [(𝒮).twistedPos_eq]
  exact (isLeftMulOp_hz.add isLeftMulOp_hzDagger).smul _

private theorem isLeftMulOp_radOp (a : ℂ[X]) : IsLeftMulOp ((𝒮).radOp a) := by
  refine IsLeftMulOp.aeval (IsLeftMulOp.smul _ ?_) a
  exact IsLeftMulOp.sum _ fun j _ => (isLeftMulOp_zCoord j).mul (isLeftMulOp_zcCoord j)

/-! ## The polynomials -/

private theorem isLeftMulOp_ghcOdd₁ (k ℓ p : ℕ) : IsLeftMulOp ((𝒮).ghcOdd₁ k ℓ p) :=
  (isLeftMulOp_hz.mul (isLeftMulOp_radOp _)).smul _

private theorem isLeftMulOp_ghcOdd₂ (k ℓ p : ℕ) : IsLeftMulOp ((𝒮).ghcOdd₂ k ℓ p) :=
  (isLeftMulOp_hzDagger.mul (isLeftMulOp_radOp _)).smul _

private theorem isLeftMulOp_ghcEven₁ (k ℓ p : ℕ) : IsLeftMulOp ((𝒮).ghcEven₁ k ℓ p) :=
  ((isLeftMulOp_hzDagger.mul isLeftMulOp_hz).mul (isLeftMulOp_radOp _)).add
    (((isLeftMulOp_spinEuler.add (isLeftMulOp_natCast k)).mul (isLeftMulOp_radOp _)).smul _)

private theorem isLeftMulOp_ghcEven₂ (k ℓ p : ℕ) : IsLeftMulOp ((𝒮).ghcEven₂ k ℓ p) :=
  ((isLeftMulOp_hz.mul isLeftMulOp_hzDagger).mul (isLeftMulOp_radOp _)).add
    (IsLeftMulOp.smul _ ((((isLeftMulOp_natCast n).sub isLeftMulOp_spinEuler).add
      (isLeftMulOp_natCast ℓ)).mul (isLeftMulOp_radOp _)))

variable (n) in
/-- **`H_{2p+1,k,ℓ}^{(1)}`** [BDeSDeSS09, §4]: the polynomial `(−1)ᵖ(−½) z H̃_{2p,k+ℓ}` of Propositions 1–2. -/
def ghcPoly₁ (k ℓ p : ℕ) : cliffordSmoothFun (n + n) := (𝒮).ghcOdd₁ k ℓ p (smoothOneC (n + n))

variable (n) in
/-- **`H_{2p+1,k,ℓ}^{(2)}`** [BDeSDeSS09, §4]: `(−1)ᵖ(−½) z† H̃_{2p,k+ℓ}`. -/
def ghcPoly₂ (k ℓ p : ℕ) : cliffordSmoothFun (n + n) := (𝒮).ghcOdd₂ k ℓ p (smoothOneC (n + n))

variable (n) in
/-- **`H_{2p+2,k,ℓ}^{(3)}`** [BDeSDeSS09, §4]: `z†z K_{2p,k+ℓ} + (−1)^{p+1}½(β + k)H̃_{2p,k+ℓ}` of Remark 2. -/
def ghcPoly₃ (k ℓ p : ℕ) : cliffordSmoothFun (n + n) := (𝒮).ghcEven₁ k ℓ p (smoothOneC (n + n))

variable (n) in
/-- **`H_{2p+2,k,ℓ}^{(4)}`** [BDeSDeSS09, §4]: `z z† K_{2p,k+ℓ} + (−1)^{p+1}½(n − β + ℓ)H̃_{2p,k+ℓ}`. -/
def ghcPoly₄ (k ℓ p : ℕ) : cliffordSmoothFun (n + n) := (𝒮).ghcEven₂ k ℓ p (smoothOneC (n + n))

/-- **`H_{s,k,ℓ} P` is the pointwise product**: `(ghcOdd₁ k ℓ p P)(ξ) = H_{2p+1,k,ℓ}^{(1)}(ξ) P(ξ)`, …. -/
theorem ghc_apply (k ℓ p : ℕ) (P : cliffordSmoothFun (n + n)) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    (𝒮).ghcOdd₁ k ℓ p P ξ = cliffordCoordMul (ghcPoly₁ n k ℓ p ξ) (P ξ) ∧
    (𝒮).ghcOdd₂ k ℓ p P ξ = cliffordCoordMul (ghcPoly₂ n k ℓ p ξ) (P ξ) ∧
    (𝒮).ghcEven₁ k ℓ p P ξ = cliffordCoordMul (ghcPoly₃ n k ℓ p ξ) (P ξ) ∧
    (𝒮).ghcEven₂ k ℓ p P ξ = cliffordCoordMul (ghcPoly₄ n k ℓ p ξ) (P ξ) :=
  ⟨isLeftMulOp_ghcOdd₁ k ℓ p P ξ, isLeftMulOp_ghcOdd₂ k ℓ p P ξ, isLeftMulOp_ghcEven₁ k ℓ p P ξ,
    isLeftMulOp_ghcEven₂ k ℓ p P ξ⟩

/-- `H_{2p,κ}(X) g = (H_{2p,κ}(X))(ξ) g(ξ)`, and the same for `H_{2p+1,κ}(X) = X H̃_{2p,κ}` and `H_{2p+1,κ}(X|)`. -/
theorem gchp_apply (N p : ℕ) (P : cliffordSmoothFun (n + n)) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    (𝒮).gchpEven N p P ξ = cliffordCoordMul ((𝒮).gchpEven N p (smoothOneC (n + n)) ξ) (P ξ) ∧
    (𝒮).gchpOdd N p P ξ = cliffordCoordMul ((𝒮).gchpOdd N p (smoothOneC (n + n)) ξ) (P ξ) ∧
    (𝒮).gchpOddTw N p P ξ = cliffordCoordMul ((𝒮).gchpOddTw N p (smoothOneC (n + n)) ξ) (P ξ) :=
  ⟨isLeftMulOp_radOp _ P ξ, (isLeftMulOp_pos.mul (isLeftMulOp_radOp _)) P ξ,
    (isLeftMulOp_twistedPos.mul (isLeftMulOp_radOp _)) P ξ⟩

/-! ## The Rodrigues formula (12) -/

/-- **(12)** [BDeSDeSS09, §4]: for an `h`-spherical monogenic `P` of degree `(k, ℓ)`,
`∂_z†Δᵖ(e^{−|z|²/2}P) = e^{−|z|²/2}H_{2p+1,k,ℓ}^{(1)}P`, `∂_zΔᵖ(e^{−|z|²/2}P) = e^{−|z|²/2}H_{2p+1,k,ℓ}^{(2)}P`,
`∂_z∂_z†Δᵖ(e^{−|z|²/2}P) = e^{−|z|²/2}H_{2p+2,k,ℓ}^{(3)}P`, `∂_z†∂_zΔᵖ(e^{−|z|²/2}P) = e^{−|z|²/2}H_{2p+2,k,ℓ}^{(4)}P`. -/
theorem ghc_rodrigues_gaussian {P : cliffordSmoothFun (n + n)} {k ℓ : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (p : ℕ) :
    ((𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ P) = gaussianMulC _ ((𝒮).ghcOdd₁ k ℓ p P) ∧
    ((𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ P) = gaussianMulC _ ((𝒮).ghcOdd₂ k ℓ p P) ∧
    ((𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ P) =
      gaussianMulC _ ((𝒮).ghcEven₁ k ℓ p P) ∧
    ((𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ P) =
      gaussianMulC _ ((𝒮).ghcEven₂ k ℓ p P) := by
  obtain ⟨h1, h2, h3, h4⟩ := (𝒮).rodrigues_semiconj smoothDiracWeylC_D_mul_gaussianMulC
    smoothDiracWeylC_G_mul_gaussianMulC p
  obtain ⟨r1, r2, r3, r4⟩ := ghc_rodrigues hP p
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_apply_eq_comp, h1, mul_apply_eq_comp, r1]
  · rw [← mul_apply_eq_comp, h2, mul_apply_eq_comp, r2]
  · rw [← mul_apply_eq_comp, h3, mul_apply_eq_comp, r3]
  · rw [← mul_apply_eq_comp, h4, mul_apply_eq_comp, r4]

open scoped TensorProduct

/-! ## Adjointness -/

private theorem conj_real_const {c : ℂ} (r : ℝ) (h : c = (r : ℂ)) : starRingEnd ℂ c = c := by
  rw [h, Complex.conj_ofReal]

private theorem mulr_real (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) (r : ℝ) : x * ((r : ℂ) • 1) = (r : ℂ) • x := by
  rw [mul_smul_comm, mul_one]

/-- **`(H_{2p+1,k,ℓ}^{(1)})† = H_{2p+1,k,ℓ}^{(2)}`** [BDeSDeSS09, §4]: the odd types are mutually adjoint. -/
theorem cliffordDagger_ghcPoly_odd (k ℓ p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordDagger (n + n) (ghcPoly₁ n k ℓ p ξ) = ghcPoly₂ n k ℓ p ξ ∧
    cliffordDagger (n + n) (ghcPoly₂ n k ℓ p ξ) = ghcPoly₁ n k ℓ p ξ := by
  obtain ⟨s, hs⟩ := radOp_real_apply (n := n) (hTildeReal (n + k + ℓ) p) ξ
  rw [map_hTildeReal (n := n + k + ℓ)] at hs
  have hc := conj_real_const ((-1 : ℝ) ^ p * (-1 / 2)) (c := (-1 : ℂ) ^ p * (-1 / 2)) (by push_cast; ring)
  have d1 : cliffordDagger (n + n) (ghcPoly₁ n k ℓ p ξ) = ghcPoly₂ n k ℓ p ξ := by
    simp only [ghcPoly₁, ghcPoly₂, DiracWeylSystem.ghcOdd₁, DiracWeylSystem.ghcOdd₂, LinearMap.smul_apply,
      mul_apply_eq_comp, cliffordSmoothFun.smul_apply]
    rw [hz_apply_of_eq hs, hzDagger_apply_of_eq hs, cliffordDagger_smul, hc, mulr_real, mulr_real,
      coordOf_smul, coordOf_smul, cliffordDagger_smul, Complex.conj_ofReal, cliffordDagger_coordOf_hvec]
  exact ⟨d1, by rw [← d1, cliffordDagger_cliffordDagger]⟩

/-- **`(H_{2p+2,k,ℓ}^{(3)})† = H_{2p+2,k,ℓ}^{(3)}`, `(H_{2p+2,k,ℓ}^{(4)})† = H_{2p+2,k,ℓ}^{(4)}`** [BDeSDeSS09, §4]:
the even types are self-adjoint. -/
theorem cliffordDagger_ghcPoly_even (k ℓ p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordDagger (n + n) (ghcPoly₃ n k ℓ p ξ) = ghcPoly₃ n k ℓ p ξ ∧
    cliffordDagger (n + n) (ghcPoly₄ n k ℓ p ξ) = ghcPoly₄ n k ℓ p ξ := by
  obtain ⟨s, hs⟩ := radOp_real_apply (n := n) (hTildeReal (n + k + ℓ) p) ξ
  obtain ⟨t, ht⟩ := radOp_real_apply (n := n) (kTildeReal (n + k + ℓ) p) ξ
  rw [map_hTildeReal (n := n + k + ℓ)] at hs
  rw [map_kTildeReal (n := n + k + ℓ)] at ht
  have hc := conj_real_const ((-1 : ℝ) ^ (p + 1) * (1 / 2)) (c := (-1 : ℂ) ^ (p + 1) * (1 / 2))
    (by push_cast; ring)
  have hA := hzDagger_apply_of_eq (hz_apply_of_eq ht)
  have hB := hz_apply_of_eq (hzDagger_apply_of_eq ht)
  have hβ := spinEuler_apply_of_eq hs
  have hr : ∀ r : ℝ, cliffordDagger (n + n) (coordOf ((r : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)))) =
      coordOf ((r : ℂ) • 1) := fun r => by
    rw [coordOf_smul, cliffordDagger_smul, Complex.conj_ofReal, cliffordDagger_coordOf_one]
  have hns : ∀ (j : ℕ) (g : cliffordSmoothFun (n + n)), (j • g) ξ = j • g ξ := fun _ _ => rfl
  have e3 : cliffordDagger (n + n) (coordOf ((complexEucGens (n + n)).hvecDagger (zAt ξ) *
      ((complexEucGens (n + n)).hvec (zAt ξ) * (t : ℂ) • 1))) = coordOf ((complexEucGens (n + n)).hvecDagger (zAt ξ) *
      ((complexEucGens (n + n)).hvec (zAt ξ) * (t : ℂ) • 1)) := by
    rw [mulr_real, mul_smul_comm, coordOf_smul, cliffordDagger_smul, Complex.conj_ofReal, coordOf_mul,
      cliffordDagger_mul, cliffordDagger_coordOf_hvec, cliffordDagger_coordOf_hvecDagger, ← coordOf_mul]
  have e4 : cliffordDagger (n + n) (coordOf ((complexEucGens (n + n)).hvec (zAt ξ) *
      ((complexEucGens (n + n)).hvecDagger (zAt ξ) * (t : ℂ) • 1))) = coordOf ((complexEucGens (n + n)).hvec (zAt ξ) *
      ((complexEucGens (n + n)).hvecDagger (zAt ξ) * (t : ℂ) • 1)) := by
    rw [mulr_real, mul_smul_comm, coordOf_smul, cliffordDagger_smul, Complex.conj_ofReal, coordOf_mul,
      cliffordDagger_mul, cliffordDagger_coordOf_hvec, cliffordDagger_coordOf_hvecDagger, ← coordOf_mul]
  have eβ : cliffordDagger (n + n) (coordOf ((complexEucGens (n + n)).spinElt * (s : ℂ) • 1)) =
      coordOf ((complexEucGens (n + n)).spinElt * (s : ℂ) • 1) := by
    rw [mulr_real, coordOf_smul, cliffordDagger_smul, Complex.conj_ofReal, cliffordDagger_coordOf_spinElt]
  constructor
  · simp only [ghcPoly₃, DiracWeylSystem.ghcEven₁, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      cliffordSmoothFun.add_apply, cliffordSmoothFun.smul_apply, natCast_apply_eq_smul, hns]
    rw [hA, hβ, hs, map_add, cliffordDagger_smul, hc, map_add, map_nsmul, hr, e3, eβ]
  · simp only [ghcPoly₄, DiracWeylSystem.ghcEven₂, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, cliffordSmoothFun.add_apply, cliffordSmoothFun.sub_apply, cliffordSmoothFun.smul_apply,
      natCast_apply_eq_smul, hns]
    rw [hB, hβ, hs, map_add, cliffordDagger_smul, hc, map_add, map_sub, map_nsmul, map_nsmul, hr, e4, eβ]

/-! ## Remark 3: the difference of the even types -/

local notation "𝔈" => complexEucGens (n + n)

private theorem complexConjCl_witt (j : Fin n) :
    complexConjCl n ((𝔈).witt j) = (-1 : ℂ) • (𝔈).wittDagger j := by
  simp only [CliffordGens.witt, CliffordGens.wittDagger, CliffordGens.vecG, map_sum, complexConjCl_smul,
    complexConjCl_G, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
    simp only [CliffordGens.wittCoeff, CliffordGens.wittDaggerCoeff, Fin.append_left, Fin.append_right,
      Pi.single_apply] <;> split_ifs <;> simp [map_ofNat, map_div₀, Complex.conj_I, neg_div]

private theorem complexConjCl_involutive (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    complexConjCl n (complexConjCl n x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c b => rw [complexConjCl_tmul, complexConjCl_tmul, Complex.conj_conj]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem complexConjCl_wittDagger (j : Fin n) :
    complexConjCl n ((𝔈).wittDagger j) = (-1 : ℂ) • (𝔈).witt j := by
  have h := congrArg (complexConjCl n) (complexConjCl_witt (n := n) j)
  rw [complexConjCl_involutive, complexConjCl_smul] at h
  rw [h, smul_smul]
  simp [map_neg, map_one]

/-- `z̄ = −z†`, `(z†)‾ = −z` for the complex conjugation of the coefficients. -/
private theorem complexConjCl_hvec (z : Fin n → ℂ) :
    complexConjCl n ((𝔈).hvec z) = (-1 : ℂ) • (𝔈).hvecDagger z ∧
      complexConjCl n ((𝔈).hvecDagger z) = (-1 : ℂ) • (𝔈).hvec z := by
  constructor <;> simp only [CliffordGens.hvec, CliffordGens.hvecDagger, map_sum, complexConjCl_smul,
    complexConjCl_witt, complexConjCl_wittDagger, Finset.smul_sum, smul_smul, Complex.conj_conj, mul_comm]

/-- `β̄ = n − β`. -/
private theorem complexConjCl_spinElt : complexConjCl n (𝔈).spinElt = (n : ℂ) • 1 - (𝔈).spinElt := by
  have h : ∀ j : Fin n, complexConjCl n ((𝔈).wittDagger j * (𝔈).witt j) = 1 - (𝔈).wittDagger j * (𝔈).witt j :=
    fun j => by
      rw [map_mul, complexConjCl_witt, complexConjCl_wittDagger, smul_mul_assoc, mul_smul_comm, smul_smul]
      have := (𝔈).witt_mul_wittDagger_add j j
      simp only [↓reduceIte] at this
      rw [← this]
      norm_num
  rw [CliffordGens.spinElt, map_sum, Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

variable (n) in
/-- **A purely imaginary value** `λ = i b`, `b ∈ ℝ_{0,2n}`: `λ̄ = −λ` for the complex conjugation of the
coefficients. -/
def IsPurelyImaginary (v : CliffordCoordVec (n + n)) : Prop := conjCoordLin n v = -v

private theorem conjCoordLin_coordOf (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    conjCoordLin n (coordOf x) = coordOf (complexConjCl n x) := by
  change coordEquiv (n + n) (complexConjCl n ((coordEquiv (n + n)).symm (coordOf x))) = _
  rw [coordEquiv_symm_coordOf, coordEquiv_apply]

private theorem coordOf_add' (x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    coordOf (x + y) = coordOf x + coordOf y := map_add (coordOfLinear (m := n + n)) x y

private theorem coordOf_sub' (x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    coordOf (x - y) = coordOf x - coordOf y := map_sub (coordOfLinear (m := n + n)) x y

private theorem coordOf_neg' (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    coordOf (-x) = -coordOf x := map_neg (coordOfLinear (m := n + n)) x

/-- The values of the even types: `H^{(3)}(ξ) = t z†z + c(sβ + ks)`, `H^{(4)}(ξ) = t zz† + c(s(n − β) + ℓs)`,
`c = (−1)^{p+1}/2`, with real `t = K(ξ)`, `s = H̃(ξ)`. -/
private theorem ghcPoly_even_eq (k ℓ p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    ∃ s t : ℝ, (𝒮).radOp (hTildePoly (n + k + ℓ) p) (smoothOneC (n + n)) ξ = coordOf ((s : ℂ) • 1) ∧
      ghcPoly₃ n k ℓ p ξ = coordOf ((t : ℂ) • ((𝔈).hvecDagger (zAt ξ) * (𝔈).hvec (zAt ξ)) +
        ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • ((s : ℂ) • (𝔈).spinElt + ((k : ℂ) * s) • 1)) ∧
      ghcPoly₄ n k ℓ p ξ = coordOf ((t : ℂ) • ((𝔈).hvec (zAt ξ) * (𝔈).hvecDagger (zAt ξ)) +
        ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • ((s : ℂ) • ((n : ℂ) • 1 - (𝔈).spinElt) + ((ℓ : ℂ) * s) • 1)) := by
  obtain ⟨s, hs⟩ := radOp_real_apply (n := n) (hTildeReal (n + k + ℓ) p) ξ
  obtain ⟨t, ht⟩ := radOp_real_apply (n := n) (kTildeReal (n + k + ℓ) p) ξ
  rw [map_hTildeReal (n := n + k + ℓ)] at hs
  rw [map_kTildeReal (n := n + k + ℓ)] at ht
  have hns : ∀ (j : ℕ) (g : cliffordSmoothFun (n + n)), (j • g) ξ = j • g ξ := fun _ _ => rfl
  have hA := hzDagger_apply_of_eq (hz_apply_of_eq ht)
  have hB := hz_apply_of_eq (hzDagger_apply_of_eq ht)
  have hβ := spinEuler_apply_of_eq hs
  refine ⟨s, t, hs, ?_, ?_⟩
  · simp only [ghcPoly₃, DiracWeylSystem.ghcEven₁, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      cliffordSmoothFun.add_apply, cliffordSmoothFun.smul_apply, natCast_apply_eq_smul, hns]
    rw [hA, hβ, hs, mulr_real, mul_smul_comm, mulr_real]
    simp only [coordOf_add', coordOf_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  · simp only [ghcPoly₄, DiracWeylSystem.ghcEven₂, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, cliffordSmoothFun.add_apply, cliffordSmoothFun.sub_apply, cliffordSmoothFun.smul_apply,
      natCast_apply_eq_smul, hns]
    rw [hB, hβ, hs, mulr_real, mul_smul_comm, mulr_real]
    simp only [coordOf_add', coordOf_sub', coordOf_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_sub]
    module

/-- **The conjugate of the difference** `D = H_{2p+2,k,ℓ}^{(3)} − H_{2p+2,k,ℓ}^{(4)}`:
`D̄ = −D + (−1)^{p+1}(k − ℓ)H̃_{2p,k+ℓ}`. -/
theorem conjCoordLin_ghcPoly_sub (k ℓ p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    conjCoordLin n (ghcPoly₃ n k ℓ p ξ - ghcPoly₄ n k ℓ p ξ) =
      -(ghcPoly₃ n k ℓ p ξ - ghcPoly₄ n k ℓ p ξ) + ((-1 : ℂ) ^ (p + 1) * ((k : ℂ) - ℓ)) •
        (𝒮).radOp (hTildePoly (n + k + ℓ) p) (smoothOneC (n + n)) ξ := by
  obtain ⟨s, t, hs, h3, h4⟩ := ghcPoly_even_eq k ℓ p ξ
  obtain ⟨c1, c2⟩ := complexConjCl_hvec (n := n) (zAt ξ)
  rw [h3, h4, hs, ← coordOf_sub', conjCoordLin_coordOf, ← coordOf_smul, ← coordOf_neg', ← coordOf_add']
  congr 1
  simp only [map_sub, map_add, complexConjCl_smul, map_mul, c1, c2, complexConjCl_spinElt, map_one,
    Complex.conj_ofReal, map_natCast, map_pow, map_neg, map_div₀, map_ofNat, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

private theorem radOp_apply_zero (a : ℂ[X]) (g : cliffordSmoothFun (n + n)) :
    (𝒮).radOp a g 0 = a.eval 0 • g 0 := by
  induction a using Polynomial.induction_on with
  | C c => rw [DiracWeylSystem.radOp_C, eval_C]; rfl
  | add a b ha hb => rw [DiracWeylSystem.radOp_add, LinearMap.add_apply, cliffordSmoothFun.add_apply, ha, hb,
      eval_add, add_smul]
  | monomial k c _ =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, DiracWeylSystem.radOp_X_mul, mul_apply_eq_comp,
      DiracWeylSystem.halfNormSq, LinearMap.smul_apply, cliffordSmoothFun.smul_apply, hNormSq_apply]
    simp [zAt]

private theorem generalizedLaguerre_eval_zero_pos (N : ℕ) (p : ℕ) : 0 < (generalizedLaguerre (N : ℝ) p).eval 0 := by
  simp only [generalizedLaguerre, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [zero_pow hi]) (fun h => absurd (Finset.mem_range.2
    (Nat.succ_pos p)) h)]
  simp only [pow_zero, one_mul, mul_one, tsub_zero, Nat.factorial_zero, Nat.cast_one]
  exact div_pos (Finset.prod_pos fun l _ => by positivity : (0 : ℝ) < _) (by positivity)

/-- `H̃_{2p,k+ℓ}(0) ≠ 0`. -/
private theorem radOp_hTildePoly_zero_ne (N p : ℕ) :
    (𝒮).radOp (hTildePoly N p) (smoothOneC (n + n)) 0 ≠ 0 := by
  rw [radOp_apply_zero, smoothOneC_apply, hTildePoly, eval_mul, eval_C, lagC, Polynomial.eval_zero_map]
  refine smul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (by exact_mod_cast
    (Nat.factorial_pos p).ne')) (by rw [Complex.ofRealHom_eq_coe]; exact_mod_cast (generalizedLaguerre_eval_zero_pos N p).ne')) ?_
  intro h
  have := congrArg (fun v : CliffordCoordVec (n + n) => v ∅) h
  simp only [cliffordC_one_empty, PiLp.zero_apply] at this
  exact one_ne_zero this

/-- **[BDeSDeSS09, Remark 3], the second claim corrected**: the difference `H^{(3)} − H^{(4)}` is purely
imaginary at every point exactly when `k = ℓ`. -/
theorem isPurelyImaginary_ghcPoly_sub_iff (k ℓ p : ℕ) :
    (∀ ξ, IsPurelyImaginary n (ghcPoly₃ n k ℓ p ξ - ghcPoly₄ n k ℓ p ξ)) ↔ k = ℓ := by
  constructor
  · intro h
    have h0 := h 0
    rw [IsPurelyImaginary, conjCoordLin_ghcPoly_sub, add_eq_left] at h0
    rcases smul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (pow_ne_zero _ (by norm_num))
      · exact_mod_cast sub_eq_zero.1 h2
    · exact absurd h1 (radOp_hTildePoly_zero_ne _ _)
  · rintro rfl ξ
    rw [IsPurelyImaginary, conjCoordLin_ghcPoly_sub, sub_self, mul_zero, zero_smul, add_zero]

/-- **[BDeSDeSS09, Remark 3], the first claim**: for `n ≥ 1`, the difference `H^{(3)} − H^{(4)}` is not a scalar
at the origin, `(H^{(3)} − H^{(4)})(0) = (−1)^{p+1}H̃(0)(β − ½(n − k + ℓ))` with `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`. -/
theorem ghcPoly_sub_zero_ne_scalar (hn : 0 < n) (k ℓ p : ℕ) (c : ℂ) :
    ghcPoly₃ n k ℓ p 0 - ghcPoly₄ n k ℓ p 0 ≠ c • cliffordC (n + n) 1 := by
  obtain ⟨s, t, hs, h3, h4⟩ := ghcPoly_even_eq k ℓ p (0 : EuclideanSpace ℝ (Fin (n + n)))
  have hz : zAt (0 : EuclideanSpace ℝ (Fin (n + n))) = 0 := by funext j; simp [zAt]
  have hv : (𝔈).hvec (0 : Fin n → ℂ) = 0 := by simp [CliffordGens.hvec]
  have hvd : (𝔈).hvecDagger (0 : Fin n → ℂ) = 0 := by simp [CliffordGens.hvecDagger]
  have hs0 : (s : ℂ) ≠ 0 := by
    intro h0
    apply radOp_hTildePoly_zero_ne (n := n) (n + k + ℓ) p
    rw [hs, h0, zero_smul]
    exact map_zero (coordOfLinear (m := n + n))
  intro h
  rw [h3, h4, hz, hv, hvd, ← coordOf_sub', show c • cliffordC (n + n) 1 = coordOf (c • 1) by
    rw [coordOf_smul, show (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) = (1 : ℂ) ⊗ₜ 1 from rfl, coordOf_tmul,
      one_smul]] at h
  have h1 := coordOf_injective h
  simp only [mul_zero, smul_zero, zero_add] at h1
  set c₀ : ℂ := (-1 : ℂ) ^ (p + 1) * (1 / 2)
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
  have h2 : (2 * c₀ * s) • (𝔈).spinElt = (c - c₀ * s * ((k : ℂ) - ℓ - n)) • 1 := by
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]
    module
  have h3' := congrArg (· * (𝔈).hermIdem) h2
  simp only [smul_mul_assoc, (𝔈).spinElt_mul_hermIdem, smul_zero, one_mul] at h3'
  rcases smul_eq_zero.1 h3'.symm with h4' | h4'
  · rw [h4', zero_smul, smul_eq_zero] at h2
    rcases h2 with h5 | h5
    · exact (mul_ne_zero (mul_ne_zero two_ne_zero hc₀) hs0) h5
    · have h6 := complexConjCl_spinElt (n := n)
      rw [h5, map_zero, sub_zero] at h6
      have h7 := congrArg (· * (𝔈).hermIdem) h6
      simp only [smul_mul_assoc, one_mul, zero_mul] at h7
      rcases smul_eq_zero.1 h7.symm with h8 | h8
      · exact hn.ne' (by exact_mod_cast h8)
      · exact hermIdem_ne_zero h8
  · exact hermIdem_ne_zero h4'

end CliffordAnalysis
