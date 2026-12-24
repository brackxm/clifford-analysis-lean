/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HelmholtzContinuousCauchy
public import ClassicalAnalysis.SmoothDomain.ShellDomain

/-!
# Radiating null solutions of `𝒟^𝒦` and the exterior Cauchy formula of [ABBDeSS12b]

For the outgoing kernel `𝓔_K` of `Hermitian/HelmholtzOutgoingPompeiu.lean`, `k ≠ 0`, in `ℝ^{2n}`
(the paper's `n` written `n + 1`, `N = 2n − 1` for the paper's `n`):

* **the radiation condition** for the first row `(g₁, g₂)` of a circulant matrix function
  (`IsHelmRadiating`): `g₁, g₂ = O(|X|^{−N/2})` and, with `X̂ = X/|X|`,
  `(1 + i X̂)(g₁ − g₂)` and `(1 + i X̂|)(g₁ + g₂)` are `o(|X|^{−N/2})` uniformly in the direction,
  `X̂| = s_J X̂ s̄_J` (the Sommerfeld condition for the parts `g₁ − g₂`, `g₁ + g₂`, which are null
  solutions of `∂_X + k`, `∂_{X|} + k`);
* **the exterior Cauchy integrals are radiating** (`isHelmRadiating_helmMatrixCauchyOut`), from
  the asymptotics of the outgoing profile at infinity
  (`ClassicalAnalysis.helmRadialOut_decay`): `(1 + iX̂)E'_k(Z − X) = O(|X|^{−(N/2 + 1)})`;
* **the exterior Cauchy formula for radiating null solutions continuous up to `∂Γ`**
  (`helmMatrixCauchyOut_eq_of_radiating`): for `G₁₂` of class `C¹` and Helmholtz H-monogenic in
  `Γ⁻`, continuous up to `∂Γ` and radiating, `C^K_Γ[G₁₂] = −cG₁₂` in `Γ⁻` and `0` in `Γ⁺`, by
  Sommerfeld's argument: the Cauchy formula on the shell `Γ⁻ ∩ {|X| < R}`
  (`helmMatrixCauchyOut_eq_of_continuous` on `ClassicalAnalysis.SmoothDomain.shellDomain`) splits
  into `−C^K_Γ` and the integral over the sphere `|X| = R` (`helmMatrixCauchyOut_shellDomain`), and
  the latter tends to `0` (`exists_norm_helmMatrixCauchyOut_ballDomain_le`): on the sphere
  `E'_k(Z − Y) N = −ikθ (1 + iX̂) + O(R^{−(N/2 + 1)})`, so the radiation condition makes the
  integrand `o(R^{−N})` against the area `O(R^N)`.

The estimates are made in `ℂ_{2n}` normed by the operator norm of left multiplication
(`CliffordOpAlg`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory ClassicalAnalysis Metric
open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝔄" => CliffordOpAlg (n + 1 + n + 1)
local notation "𝔮" => CliffordOpAlg.equiv (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1))
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))
local notation "σₕ" => MeasureTheory.Measure.real (sphereMeasure (n + 1 + n + 1)) univ
local notation "𝒩" => ((n + 1 + n : ℕ) : ℝ)

/-! ## Vectors and directions -/

section Vectors

private theorem spinAd_one_apply (a : ℛ) : spinAd (1 : 𝕊) a = a := by
  simp [spinAd_apply]

private theorem tmul_real_smul (r : ℝ) (a : ℛ) :
    (1 : ℂ) ⊗ₜ[ℝ] (r • a) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] a) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  congr 1

variable (n) in
/-- **The vector `X` in `ℂ_{2n}`, twisted by `s`**: `1 ⊗ s X s̄`, with the operator norm. -/
def spinVec (s : 𝕊) (x : 𝔼) : 𝔄 := 𝔮 ((1 : ℂ) ⊗ₜ spinAd s (ι x))

private theorem spinVec_add (s : 𝕊) (x y : 𝔼) : spinVec n s (x + y) = spinVec n s x + spinVec n s y := by
  simp only [spinVec, map_add, TensorProduct.tmul_add]

private theorem spinVec_sub (s : 𝕊) (x y : 𝔼) : spinVec n s (x - y) = spinVec n s x - spinVec n s y := by
  simp only [spinVec, map_sub, TensorProduct.tmul_sub]

private theorem spinVec_smul (s : 𝕊) (r : ℝ) (x : 𝔼) : spinVec n s (r • x) = (r : ℂ) • spinVec n s x := by
  simp only [spinVec, map_smul, tmul_real_smul]

private theorem spinVec_neg (s : 𝕊) (x : 𝔼) : spinVec n s (-x) = -spinVec n s x := by
  simp only [spinVec, map_neg, TensorProduct.tmul_neg]

/-- **`X² = −|X|²`** in `ℂ_{2n}`, also twisted. -/
private theorem spinVec_mul_self (s : 𝕊) (x : 𝔼) :
    spinVec n s x * spinVec n s x = -(((euclideanNorm x ^ 2 : ℝ) : ℂ) • (1 : 𝔄)) := by
  rw [spinVec, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← spinAd_mul,
    ι_mul_ι_self_eq_neg_sq_euclideanNorm, map_smul, spinAd_one, tmul_real_smul,
    Algebra.TensorProduct.one_def.symm, map_smul, map_one]
  push_cast
  exact neg_smul _ _

private theorem norm_le_euclideanNorm (x : 𝔼) : ‖x‖ ≤ euclideanNorm x := by
  rw [← norm_euclideanSpaceEquiv_symm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact PiLp.norm_apply_le ((𝔢).symm x) i

/-- `X ↦ 1 ⊗ s X s̄` as a real-linear map. -/
private def spinVecL (s : 𝕊) : 𝔼 →ₗ[ℝ] 𝔄 where
  toFun := spinVec n s
  map_add' := spinVec_add s
  map_smul' r x := by rw [spinVec_smul, RingHom.id_apply, Complex.coe_smul]

/-- `|1 ⊗ s X s̄| ≤ c₀|X|`. -/
private theorem exists_norm_spinVec_le (s : 𝕊) : ∃ c₀, 0 ≤ c₀ ∧ ∀ x : 𝔼, ‖spinVec n s x‖ ≤ c₀ * euclideanNorm x := by
  let L := LinearMap.toContinuousLinearMap (spinVecL (n := n) s)
  refine ⟨‖L‖, norm_nonneg _, fun x => ?_⟩
  calc ‖spinVec n s x‖ = ‖L x‖ := rfl
    _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    _ ≤ ‖L‖ * euclideanNorm x := mul_le_mul_of_nonneg_left (norm_le_euclideanNorm x) (norm_nonneg _)

variable (n) in
/-- The direction `X̂ = X/|X|` (`0` at the origin). -/
def dirOf (x : 𝔼) : 𝔼 := (euclideanNorm x)⁻¹ • x

theorem euclideanNorm_eq_norm (x : 𝔼) : euclideanNorm x = ‖(𝔢).symm x‖ :=
  (norm_euclideanSpaceEquiv_symm x).symm

private theorem euclideanNorm_dirOf {x : 𝔼} (hx : x ≠ 0) : euclideanNorm (dirOf n x) = 1 := by
  have h0 : euclideanNorm x ≠ 0 := by
    rw [euclideanNorm_eq_norm]; exact norm_ne_zero_iff.2 (by simpa using hx)
  rw [euclideanNorm_eq_norm, dirOf, map_smul, norm_smul, ← euclideanNorm_eq_norm,
    Real.norm_of_nonneg (inv_nonneg.2 (euclideanNorm_nonneg x)), inv_mul_cancel₀ h0]

private theorem spinVec_dirOf_mul_self (s : 𝕊) {x : 𝔼} (hx : x ≠ 0) :
    spinVec n s (dirOf n x) * spinVec n s (dirOf n x) = -1 := by
  rw [spinVec_mul_self, euclideanNorm_dirOf hx]; simp

/-- **Directions**: `|â − b̂| ≤ 2|a − b|/|b|`. -/
private theorem euclideanNorm_dirOf_sub_le (a : 𝔼) {b : 𝔼} (hb : b ≠ 0) :
    euclideanNorm (dirOf n a - dirOf n b) ≤ 2 * euclideanNorm (a - b) / euclideanNorm b := by
  simp only [euclideanNorm_eq_norm, dirOf, map_sub, map_smul]
  set a' := (𝔢).symm a
  set b' := (𝔢).symm b
  have hb' : b' ≠ 0 := by simpa [b'] using hb
  have hbn : 0 < ‖b'‖ := norm_pos_iff.2 hb'
  rw [le_div_iff₀ hbn]
  by_cases ha : a' = 0
  · rw [ha, norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hbn.ne', zero_sub, norm_neg, one_mul]
    linarith
  have han : 0 < ‖a'‖ := norm_pos_iff.2 ha
  have e : ‖a'‖⁻¹ • a' - ‖b'‖⁻¹ • b' =
      ‖b'‖⁻¹ • (a' - b') + (‖a'‖⁻¹ - ‖b'‖⁻¹) • a' := by
    rw [smul_sub, sub_smul]; abel
  have h2 : ‖(‖a'‖⁻¹ - ‖b'‖⁻¹) • a'‖ * ‖b'‖ ≤ ‖a' - b'‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc, abs_sub_comm]
    have : |‖b'‖⁻¹ - ‖a'‖⁻¹| * (‖a'‖ * ‖b'‖) = |‖a'‖ - ‖b'‖| := by
      rw [← abs_of_pos (mul_pos han hbn), ← abs_mul]
      congr 1; field_simp
    rw [this]; exact abs_norm_sub_norm_le a' b'
  rw [e]
  calc ‖‖b'‖⁻¹ • (a' - b') + (‖a'‖⁻¹ - ‖b'‖⁻¹) • a'‖ * ‖b'‖
      ≤ (‖‖b'‖⁻¹ • (a' - b')‖ + ‖(‖a'‖⁻¹ - ‖b'‖⁻¹) • a'‖) * ‖b'‖ :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) hbn.le
    _ = ‖a' - b'‖ + ‖(‖a'‖⁻¹ - ‖b'‖⁻¹) • a'‖ * ‖b'‖ := by
        rw [norm_smul, norm_inv, norm_norm, add_mul, mul_comm, ← mul_assoc,
          mul_inv_cancel₀ hbn.ne', one_mul]
    _ ≤ 2 * ‖a' - b'‖ := by linarith

end Vectors

/-! ## The outgoing kernel at infinity -/

section Kernel

variable {k : ℝ}

variable (n) in
/-- **The outgoing kernel `E'_k` of `C^K_Γ`, twisted by `s`**:
`1 ⊗ s E'_re s̄ + i ⊗ s E'_im s̄` in `ℂ_{2n}` with the operator norm. -/
def outKernel (k : ℝ) (s : 𝕊) (x : 𝔼) : 𝔄 :=
  𝔮 ((1 : ℂ) ⊗ₜ spinAd s (helmFundReflOf n k (helmProfileRe n k) x) +
    Complex.I • ((1 : ℂ) ⊗ₜ spinAd s (helmFundReflOf n k (helmProfileIm n k) x)))

private theorem helmFundReflOf_eq (p : (ℝ → ℝ) × (ℝ → ℝ)) (x : 𝔼) :
    helmFundReflOf n k p x = σₕ⁻¹ • ((p.2 (euclideanNorm x) / euclideanNorm x) • ι x +
      (k * p.1 (euclideanNorm x)) • 1) := by
  rw [helmFundReflOf, eigenKernel_eq]
  congr 1
  rw [neg_mul, neg_smul, sub_neg_eq_add]

/-- **The outgoing kernel through the complex profile**: with `G = g_re + i g_im` the outgoing
radial solution and `r = |X|`, `E'_k(X) = σ⁻¹((G'(r)/r) X + kG(r))`. -/
theorem outKernel_eq (s : 𝕊) (x : 𝔼) :
    outKernel n k s x = ((σₕ⁻¹ : ℝ) : ℂ) • ((helmRadialOutDeriv (n + 1 + n) k (euclideanNorm x) /
      (euclideanNorm x : ℂ)) • spinVec n s x +
        ((k : ℂ) * helmRadialOut (n + 1 + n) k (euclideanNorm x)) • (1 : 𝔄)) := by
  set r := euclideanNorm x
  set G := helmRadialOut (n + 1 + n) k r
  set G' := helmRadialOutDeriv (n + 1 + n) k r
  have hre : helmFundReflOf n k (helmProfileRe n k) x =
      σₕ⁻¹ • ((G'.re / r) • ι x + (k * G.re) • 1) := helmFundReflOf_eq _ x
  have him : helmFundReflOf n k (helmProfileIm n k) x =
      σₕ⁻¹ • ((G'.im / r) • ι x + (k * G.im) • 1) := helmFundReflOf_eq _ x
  have hG : G = (G.re : ℂ) + (G.im : ℂ) * Complex.I := (Complex.re_add_im G).symm
  have hG' : G' = (G'.re : ℂ) + (G'.im : ℂ) * Complex.I := (Complex.re_add_im G').symm
  conv_rhs => rw [hG, hG']
  rw [outKernel, hre, him]
  simp only [map_smul, map_add, spinAd_one, TensorProduct.tmul_add, tmul_real_smul, spinVec]
  rw [← Algebra.TensorProduct.one_def]
  simp only [map_one]
  push_cast
  module

/-- `E'_k(X) = σ⁻¹(G'(r) X̂ + kG(r))` for `X ≠ 0`. -/
private theorem outKernel_eq_dirOf (s : 𝕊) {x : 𝔼} (hx : x ≠ 0) :
    outKernel n k s x = (((σₕ⁻¹ : ℝ) : ℂ) * helmRadialOutDeriv (n + 1 + n) k (euclideanNorm x)) •
        spinVec n s (dirOf n x) +
      (((σₕ⁻¹ : ℝ) : ℂ) * ((k : ℂ) * helmRadialOut (n + 1 + n) k (euclideanNorm x))) • (1 : 𝔄) := by
  have hr : euclideanNorm x ≠ 0 := by
    rw [euclideanNorm_eq_norm]; exact norm_ne_zero_iff.2 (by simpa using hx)
  have hv : spinVec n s x = (euclideanNorm x : ℂ) • spinVec n s (dirOf n x) := by
    rw [dirOf, spinVec_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr,
      Complex.ofReal_one, one_smul]
  rw [outKernel_eq, hv, smul_smul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hr), smul_add,
    smul_smul, smul_smul]

end Kernel

/-! ## The algebra of the radiation condition -/

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- `(bV + a)W = −ia(1 + iW) + a i(V − W)W + (b − ia)VW` for `W² = −1`. -/
private theorem mul_vec_eq (a b : ℂ) (V W : A) (hW : W * W = -1) :
    (b • V + a • 1) * W = (-Complex.I * a) • (1 + Complex.I • W) +
      (a • ((Complex.I • (V - W)) * W) + (b - Complex.I * a) • (V * W)) := by
  have e1 : (Complex.I • (V - W)) * W = Complex.I • (V * W) + Complex.I • (1 : A) := by
    rw [smul_mul_assoc, sub_mul, hW, sub_neg_eq_add, smul_add]
  rw [e1, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  match_scalars
  all_goals first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

/-- `(1 + iW)(bV + a) = a(1 + iW) i(V + W) + (b − ia)(1 + iW)V` for `W² = −1`. -/
private theorem vec_mul_eq (a b : ℂ) (V W : A) (hW : W * W = -1) :
    (1 + Complex.I • W) * (b • V + a • 1) =
      a • ((1 + Complex.I • W) * (Complex.I • (V + W))) +
        (b - Complex.I * a) • ((1 + Complex.I • W) * V) := by
  have e1 : (1 + Complex.I • W) * (Complex.I • (V + W)) =
      Complex.I • V + Complex.I • W - (W * V) + 1 := by
    simp only [add_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, hW]
    rw [Complex.I_mul_I]
    module
  rw [e1]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add]
  match_scalars
  all_goals first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

end Algebra

/-! ## Bounds for the outgoing kernel -/

section Bounds

variable {k : ℝ}

private theorem sigma_pos : 0 < σₕ := sphereMeasure_real_univ_pos (by omega)

/-- **On a sphere around the data**: `E'_k(X) W h = −iσ⁻¹kG (1 + iW) h + e h` with
`|e| ≤ σ⁻¹(|k||G| c₀²|X̂ − ω| + |G' − ikG| c₀²)`, `W = ω` a unit vector. -/
theorem norm_outKernel_mul_le (s : 𝕊) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : ∀ x : 𝔼, ‖spinVec n s x‖ ≤ c₀ * euclideanNorm x) {x ω : 𝔼} (hx : x ≠ 0) (hω : ω ≠ 0)
    (hω1 : euclideanNorm ω = 1) (h : 𝔄) :
    ‖outKernel n k s x * spinVec n s ω * h‖ ≤
      σₕ⁻¹ * |k| * ‖helmRadialOut (n + 1 + n) k (euclideanNorm x)‖ *
          ‖(1 + Complex.I • spinVec n s ω) * h‖ +
        σₕ⁻¹ * (|k| * ‖helmRadialOut (n + 1 + n) k (euclideanNorm x)‖ * c₀ ^ 2 *
            euclideanNorm (dirOf n x - ω) +
          ‖helmRadialOutDeriv (n + 1 + n) k (euclideanNorm x) -
            (k : ℂ) * Complex.I * helmRadialOut (n + 1 + n) k (euclideanNorm x)‖ * c₀ ^ 2) * ‖h‖ := by
  set G := helmRadialOut (n + 1 + n) k (euclideanNorm x)
  set G' := helmRadialOutDeriv (n + 1 + n) k (euclideanNorm x)
  set V := spinVec n s (dirOf n x)
  set W := spinVec n s ω
  have hW : W * W = -1 := by
    have := spinVec_dirOf_mul_self (n := n) s hω
    rwa [dirOf, hω1, inv_one, one_smul] at this
  have hσ := sigma_pos (n := n)
  set a : ℂ := ((σₕ⁻¹ : ℝ) : ℂ) * ((k : ℂ) * G)
  set b : ℂ := ((σₕ⁻¹ : ℝ) : ℂ) * G'
  have hV : ‖V‖ ≤ c₀ := by simpa [euclideanNorm_dirOf hx] using hc (dirOf n x)
  have hWn : ‖W‖ ≤ c₀ := by simpa [hω1] using hc ω
  have hVW : ‖V - W‖ ≤ c₀ * euclideanNorm (dirOf n x - ω) := by
    rw [← spinVec_sub]; exact hc _
  have ha : ‖a‖ = σₕ⁻¹ * |k| * ‖G‖ := by
    simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ)]
    ring
  have hb : ‖b - Complex.I * a‖ = σₕ⁻¹ * ‖G' - (k : ℂ) * Complex.I * G‖ := by
    have : b - Complex.I * a = ((σₕ⁻¹ : ℝ) : ℂ) * (G' - (k : ℂ) * Complex.I * G) := by
      simp only [a, b]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ)]
  rw [outKernel_eq_dirOf s hx, mul_vec_eq a b V W hW, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [smul_mul_assoc, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, ha]
  · refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, ha, hb]
    have e1 : ‖(Complex.I • (V - W)) * W‖ ≤ c₀ * euclideanNorm (dirOf n x - ω) * c₀ := by
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ hWn (norm_nonneg _) (by positivity))
      rw [norm_smul, Complex.norm_I, one_mul]; exact hVW
    have e2 : ‖V * W‖ ≤ c₀ * c₀ := (norm_mul_le _ _).trans (mul_le_mul hV hWn (norm_nonneg _) hc₀)
    have hσ' : 0 ≤ σₕ⁻¹ := (inv_pos.2 hσ).le
    calc σₕ⁻¹ * |k| * ‖G‖ * ‖(Complex.I • (V - W)) * W‖ +
          σₕ⁻¹ * ‖G' - (k : ℂ) * Complex.I * G‖ * ‖V * W‖
        ≤ σₕ⁻¹ * |k| * ‖G‖ * (c₀ * euclideanNorm (dirOf n x - ω) * c₀) +
          σₕ⁻¹ * ‖G' - (k : ℂ) * Complex.I * G‖ * (c₀ * c₀) := by gcongr
      _ = _ := by ring

/-- **The radiation of the kernel**: `|(1 + iω) E'_k(X)| ≤
σ⁻¹(|k||G|(|1| + c₀)c₀|X̂ + ω| + |G' − ikG|(|1| + c₀)c₀)` for a unit vector `ω`. -/
theorem norm_rad_mul_outKernel_le (s : 𝕊) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : ∀ x : 𝔼, ‖spinVec n s x‖ ≤ c₀ * euclideanNorm x) {x ω : 𝔼} (hx : x ≠ 0) (hω : ω ≠ 0)
    (hω1 : euclideanNorm ω = 1) :
    ‖(1 + Complex.I • spinVec n s ω) * outKernel n k s x‖ ≤
      σₕ⁻¹ * (|k| * ‖helmRadialOut (n + 1 + n) k (euclideanNorm x)‖ * ((‖(1 : 𝔄)‖ + c₀) * c₀) *
          euclideanNorm (dirOf n x + ω) +
        ‖helmRadialOutDeriv (n + 1 + n) k (euclideanNorm x) -
          (k : ℂ) * Complex.I * helmRadialOut (n + 1 + n) k (euclideanNorm x)‖ *
            ((‖(1 : 𝔄)‖ + c₀) * c₀)) := by
  set G := helmRadialOut (n + 1 + n) k (euclideanNorm x)
  set G' := helmRadialOutDeriv (n + 1 + n) k (euclideanNorm x)
  set V := spinVec n s (dirOf n x)
  set W := spinVec n s ω
  have hW : W * W = -1 := by
    have := spinVec_dirOf_mul_self (n := n) s hω
    rwa [dirOf, hω1, inv_one, one_smul] at this
  have hσ := sigma_pos (n := n)
  set a : ℂ := ((σₕ⁻¹ : ℝ) : ℂ) * ((k : ℂ) * G)
  set b : ℂ := ((σₕ⁻¹ : ℝ) : ℂ) * G'
  have hV : ‖V‖ ≤ c₀ := by simpa [euclideanNorm_dirOf hx] using hc (dirOf n x)
  have hWn : ‖W‖ ≤ c₀ := by simpa [hω1] using hc ω
  have h1W : ‖1 + Complex.I • W‖ ≤ ‖(1 : 𝔄)‖ + c₀ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_I, one_mul]; exact hWn
  have hVW : ‖Complex.I • (V + W)‖ ≤ c₀ * euclideanNorm (dirOf n x + ω) := by
    rw [norm_smul, Complex.norm_I, one_mul, ← spinVec_add]; exact hc _
  have ha : ‖a‖ = σₕ⁻¹ * |k| * ‖G‖ := by
    simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ)]
    ring
  have hb : ‖b - Complex.I * a‖ = σₕ⁻¹ * ‖G' - (k : ℂ) * Complex.I * G‖ := by
    have : b - Complex.I * a = ((σₕ⁻¹ : ℝ) : ℂ) * (G' - (k : ℂ) * Complex.I * G) := by
      simp only [a, b]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ)]
  rw [outKernel_eq_dirOf s hx, vec_mul_eq a b V W hW]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, ha, hb]
  have e1 : ‖(1 + Complex.I • W) * (Complex.I • (V + W))‖ ≤
      (‖(1 : 𝔄)‖ + c₀) * (c₀ * euclideanNorm (dirOf n x + ω)) :=
    (norm_mul_le _ _).trans (mul_le_mul h1W hVW (norm_nonneg _) (by positivity))
  have e2 : ‖(1 + Complex.I • W) * V‖ ≤ (‖(1 : 𝔄)‖ + c₀) * c₀ :=
    (norm_mul_le _ _).trans (mul_le_mul h1W hV (norm_nonneg _) (by positivity))
  have hσ' : 0 ≤ σₕ⁻¹ := (inv_pos.2 hσ).le
  calc σₕ⁻¹ * |k| * ‖G‖ * ‖(1 + Complex.I • W) * (Complex.I • (V + W))‖ +
        σₕ⁻¹ * ‖G' - (k : ℂ) * Complex.I * G‖ * ‖(1 + Complex.I • W) * V‖
      ≤ σₕ⁻¹ * |k| * ‖G‖ * ((‖(1 : 𝔄)‖ + c₀) * (c₀ * euclideanNorm (dirOf n x + ω))) +
        σₕ⁻¹ * ‖G' - (k : ℂ) * Complex.I * G‖ * ((‖(1 : 𝔄)‖ + c₀) * c₀) := by gcongr
    _ = _ := by ring

/-- `|E'_k(X)| ≤ σ⁻¹(|G'| c₀ + |k||G||1|)`. -/
private theorem norm_outKernel_le (s : 𝕊) {c₀ : ℝ} (hc : ∀ x : 𝔼, ‖spinVec n s x‖ ≤ c₀ * euclideanNorm x)
    {x : 𝔼} (hx : x ≠ 0) :
    ‖outKernel n k s x‖ ≤ σₕ⁻¹ * (‖helmRadialOutDeriv (n + 1 + n) k (euclideanNorm x)‖ * c₀ +
      |k| * ‖helmRadialOut (n + 1 + n) k (euclideanNorm x)‖ * ‖(1 : 𝔄)‖) := by
  have hσ := sigma_pos (n := n)
  have hV : ‖spinVec n s (dirOf n x)‖ ≤ c₀ := by simpa [euclideanNorm_dirOf hx] using hc (dirOf n x)
  rw [outKernel_eq_dirOf s hx]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ)]
  have hσ' : 0 ≤ σₕ⁻¹ := (inv_pos.2 hσ).le
  calc σₕ⁻¹ * ‖helmRadialOutDeriv (n + 1 + n) k (euclideanNorm x)‖ * ‖spinVec n s (dirOf n x)‖ +
        σₕ⁻¹ * (|k| * ‖helmRadialOut (n + 1 + n) k (euclideanNorm x)‖) * ‖(1 : 𝔄)‖
      ≤ σₕ⁻¹ * ‖helmRadialOutDeriv (n + 1 + n) k (euclideanNorm x)‖ * c₀ +
        σₕ⁻¹ * (|k| * ‖helmRadialOut (n + 1 + n) k (euclideanNorm x)‖) * ‖(1 : 𝔄)‖ := by gcongr
    _ = _ := by ring

end Bounds

/-! ## Integrals in `𝔄` -/

section Integrals

/-- A function with continuous parts has continuous values in `𝔄`. -/
private theorem CCont.continuousOn_equiv {α : Type*} [TopologicalSpace α] {S : Set α} {F : α → 𝔸}
    (hF : CCont S F) : ContinuousOn (fun a => 𝔮 (F a)) S := by
  let Φ := LinearMap.toContinuousLinearMap (coordInvL (n := n))
  exact (Φ.continuous.comp_continuousOn (hF.1.prodMk hF.2)).congr fun x _ =>
    (coordInvL_coord (F x)).symm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

omit [MeasurableSpace α] in
private theorem equiv_eq_coord (F : α → 𝔸) :
    (fun a => 𝔮 (F a)) = fun a => LinearMap.toContinuousLinearMap (coordInvL (n := n))
      (𝔈 (reF F a), 𝔈 (imF F a)) :=
  funext fun a => (coordInvL_coord (F a)).symm

/-- Integrable parts give an integrable function in `𝔄`. -/
private theorem CInt.integrable_equiv {F : α → 𝔸} (hF : CInt μ F) : Integrable (fun a => 𝔮 (F a)) μ := by
  rw [equiv_eq_coord]
  exact (LinearMap.toContinuousLinearMap (coordInvL (n := n))).integrable_comp (hF.1.prodMk hF.2)

/-- **`cInt` as a Bochner integral in `𝔄`.** -/
private theorem equiv_cInt {F : α → 𝔸} (hF : CInt μ F) : 𝔮 (cInt μ F) = ∫ a, 𝔮 (F a) ∂μ := by
  rw [equiv_eq_coord, ContinuousLinearMap.integral_comp_comm _ (hF.1.prodMk hF.2),
    integral_pair hF.1 hF.2]
  rfl

/-- `cInt` on a sum of measures. -/
private theorem cInt_add_measure {ν : Measure α} {F : α → 𝔸} (hμ : CInt μ F) (hν : CInt ν F) :
    cInt (μ + ν) F = cInt μ F + cInt ν F := by
  rw [cInt, cInt, cInt, integral_add_measure hμ.1 hν.1, integral_add_measure hμ.2 hν.2, map_add,
    map_add, cplx_add_cplx]

end Integrals

/-! ## The integrand in diagonal coordinates -/

section Diagonal

variable {k : ℝ}

private theorem circMul_add_smul_left (x y s z : 𝔸 × 𝔸) (c : ℂ) :
    circMul (circMul (x + c • y) s) z = circMul (circMul x s) z + c • circMul (circMul y s) z := by
  simp only [circMul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_mul,
    smul_mul_assoc, Prod.smul_mk, Prod.mk_add_mk, smul_add]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> abel

/-- **The integrand of `C^K_Γ` in diagonal coordinates**: the difference of its entries is
`c E'_k(Z − Y) ν (a − b)`, the sum `c E'|_k(Z − Y) ν| (a + b)`. -/
private theorem equiv_helmIntegrandOut (D : SmoothDomain (n + 1 + n + 1)) (Y : 𝔼) (ζ : 𝔼₂) (a b : 𝔸) :
    𝔮 ((circMul (circMul (-helmKernelOut n k (Y - 𝔢 ζ), -helmKernelStarOut n k (Y - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (a, b)).1 -
      (circMul (circMul (-helmKernelOut n k (Y - 𝔢 ζ), -helmKernelStarOut n k (Y - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (a, b)).2) =
      hermConst n • (outKernel n k 1 (𝔢 ζ - Y) * spinVec n 1 (𝔢 (D.normal ζ)) * 𝔮 (a - b)) ∧
    𝔮 ((circMul (circMul (-helmKernelOut n k (Y - 𝔢 ζ), -helmKernelStarOut n k (Y - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (a, b)).1 +
      (circMul (circMul (-helmKernelOut n k (Y - 𝔢 ζ), -helmKernelStarOut n k (Y - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (a, b)).2) =
      hermConst n • (outKernel n k (sJSpin n) (𝔢 ζ - Y) * spinVec n (sJSpin n) (𝔢 (D.normal ζ)) *
        𝔮 (a + b)) := by
  have hK : ((-helmKernelOut n k (Y - 𝔢 ζ), -helmKernelStarOut n k (Y - 𝔢 ζ)) : 𝔸 × 𝔸) =
      (-helmKernelOf n k (helmProfileRe n k) (Y - 𝔢 ζ),
          -helmKernelStarOf n k (helmProfileRe n k) (Y - 𝔢 ζ)) +
        Complex.I • (-helmKernelOf n k (helmProfileIm n k) (Y - 𝔢 ζ),
          -helmKernelStarOf n k (helmProfileIm n k) (Y - 𝔢 ζ)) := by
    rw [helmKernelOut, helmKernelStarOut]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_neg, neg_add]
  rw [hK, circMul_add_smul_left, helmMatrixIntegrand_eq, helmMatrixIntegrand_eq]
  simp only [outKernel, spinVec, spinAd_one_apply, rotNormal, cliffordNormal, ← map_mul,
    ← map_smul]
  constructor <;> congr 1 <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_mul, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← spinAd_mul, mul_sub, mul_add] <;> module

end Diagonal

/-! ## The radiation condition -/

section Radiation

variable (n) in
/-- **The radiation condition** for the first row `(g₁, g₂)` of a circulant matrix function:
`|g₁| + |g₂| = O(|X|^{−N/2})` and `|(1 + iX̂)(g₁ − g₂)| + |(1 + iX̂|)(g₁ + g₂)| = o(|X|^{−N/2})`
uniformly in the direction, `X̂ = X/|X|`, `X̂| = s_J X̂ s̄_J`, `N = 2n − 1` (the paper's `n`). -/
def IsHelmRadiating (u₁ u₂ : 𝔼 → 𝔸) : Prop :=
  (∃ C R₀, ∀ x : 𝔼, R₀ ≤ euclideanNorm x →
    ‖𝔮 (u₁ x)‖ + ‖𝔮 (u₂ x)‖ ≤ C * (euclideanNorm x ^ (𝒩 / 2))⁻¹) ∧
  ∀ ε > 0, ∃ R₀, ∀ x : 𝔼, R₀ ≤ euclideanNorm x →
    ‖(1 + Complex.I • spinVec n 1 (dirOf n x)) * 𝔮 (u₁ x - u₂ x)‖ +
      ‖(1 + Complex.I • spinVec n (sJSpin n) (dirOf n x)) * 𝔮 (u₁ x + u₂ x)‖ ≤
        ε * (euclideanNorm x ^ (𝒩 / 2))⁻¹

/-- The radiation condition only sees large `|X|`. -/
theorem IsHelmRadiating.congr {u₁ u₂ v₁ v₂ : 𝔼 → 𝔸} (h : IsHelmRadiating n u₁ u₂) {R₀ : ℝ}
    (he : ∀ x, R₀ ≤ euclideanNorm x → v₁ x = u₁ x ∧ v₂ x = u₂ x) : IsHelmRadiating n v₁ v₂ := by
  obtain ⟨⟨C, R₁, hC⟩, hr⟩ := h
  refine ⟨⟨C, max R₀ R₁, fun x hx => ?_⟩, fun ε hε => ?_⟩
  · rw [(he x (le_of_max_le_left hx)).1, (he x (le_of_max_le_left hx)).2]
    exact hC x (le_of_max_le_right hx)
  · obtain ⟨R₂, hR₂⟩ := hr ε hε
    refine ⟨max R₀ R₂, fun x hx => ?_⟩
    rw [(he x (le_of_max_le_left hx)).1, (he x (le_of_max_le_left hx)).2]
    exact hR₂ x (le_of_max_le_right hx)

theorem isHelmRadiating_zero : IsHelmRadiating n (fun _ => 0) (fun _ => 0) :=
  ⟨⟨0, 0, fun x _ => by simp⟩, fun ε hε => ⟨0, fun x _ => by
    simp only [sub_zero, add_zero, map_zero, mul_zero, norm_zero]
    positivity⟩⟩

theorem IsHelmRadiating.add {u₁ u₂ v₁ v₂ : 𝔼 → 𝔸} (hu : IsHelmRadiating n u₁ u₂)
    (hv : IsHelmRadiating n v₁ v₂) :
    IsHelmRadiating n (fun x => u₁ x + v₁ x) (fun x => u₂ x + v₂ x) := by
  obtain ⟨⟨C, R₁, hC⟩, hr⟩ := hu
  obtain ⟨⟨C', R₁', hC'⟩, hr'⟩ := hv
  refine ⟨⟨C + C', max R₁ R₁', fun x hx => ?_⟩, fun ε hε => ?_⟩
  · have h1 := hC x (le_of_max_le_left hx)
    have h2 := hC' x (le_of_max_le_right hx)
    rw [map_add, map_add]
    calc ‖𝔮 (u₁ x) + 𝔮 (v₁ x)‖ + ‖𝔮 (u₂ x) + 𝔮 (v₂ x)‖
        ≤ (‖𝔮 (u₁ x)‖ + ‖𝔮 (u₂ x)‖) + (‖𝔮 (v₁ x)‖ + ‖𝔮 (v₂ x)‖) := by
          linarith [norm_add_le (𝔮 (u₁ x)) (𝔮 (v₁ x)), norm_add_le (𝔮 (u₂ x)) (𝔮 (v₂ x))]
      _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2
  · obtain ⟨R₂, hR₂⟩ := hr (ε / 2) (half_pos hε)
    obtain ⟨R₂', hR₂'⟩ := hr' (ε / 2) (half_pos hε)
    refine ⟨max R₂ R₂', fun x hx => ?_⟩
    have h1 := hR₂ x (le_of_max_le_left hx)
    have h2 := hR₂' x (le_of_max_le_right hx)
    have e1 : u₁ x + v₁ x - (u₂ x + v₂ x) = (u₁ x - u₂ x) + (v₁ x - v₂ x) := by abel
    have e2 : u₁ x + v₁ x + (u₂ x + v₂ x) = (u₁ x + u₂ x) + (v₁ x + v₂ x) := by abel
    rw [e1, e2, map_add, map_add, mul_add, mul_add]
    have := norm_add_le ((1 + Complex.I • spinVec n 1 (dirOf n x)) * 𝔮 (u₁ x - u₂ x))
      ((1 + Complex.I • spinVec n 1 (dirOf n x)) * 𝔮 (v₁ x - v₂ x))
    have := norm_add_le ((1 + Complex.I • spinVec n (sJSpin n) (dirOf n x)) * 𝔮 (u₁ x + u₂ x))
      ((1 + Complex.I • spinVec n (sJSpin n) (dirOf n x)) * 𝔮 (v₁ x + v₂ x))
    linarith

theorem IsHelmRadiating.smul {u₁ u₂ : 𝔼 → 𝔸} (hu : IsHelmRadiating n u₁ u₂) (z : ℂ) :
    IsHelmRadiating n (fun x => z • u₁ x) (fun x => z • u₂ x) := by
  obtain ⟨⟨C, R₁, hC⟩, hr⟩ := hu
  refine ⟨⟨‖z‖ * C, R₁, fun x hx => ?_⟩, fun ε hε => ?_⟩
  · rw [map_smul, map_smul, norm_smul, norm_smul, ← mul_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg z)
  · obtain ⟨R₂, hR₂⟩ := hr (ε / (‖z‖ + 1)) (by positivity)
    refine ⟨R₂, fun x hx => ?_⟩
    rw [← smul_sub, ← smul_add, map_smul, map_smul, mul_smul_comm, mul_smul_comm, norm_smul,
      norm_smul, ← mul_add]
    have h := hR₂ x hx
    have hz : ‖z‖ ≤ ‖z‖ + 1 := by linarith
    have hP : 0 ≤ (euclideanNorm x ^ (𝒩 / 2))⁻¹ := by positivity
    calc ‖z‖ * (_ + _) ≤ ‖z‖ * (ε / (‖z‖ + 1) * (euclideanNorm x ^ (𝒩 / 2))⁻¹) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg z)
      _ = ‖z‖ / (‖z‖ + 1) * ε * (euclideanNorm x ^ (𝒩 / 2))⁻¹ := by ring
      _ ≤ 1 * ε * (euclideanNorm x ^ (𝒩 / 2))⁻¹ := by
          gcongr; rw [div_le_one (by positivity)]; exact hz
      _ = _ := by ring

end Radiation

/-! ## The integrand on a boundary -/

section Integrand

variable {k : ℝ}

private theorem norm_add_norm_le (p q : 𝔄) : ‖p‖ + ‖q‖ ≤ ‖p - q‖ + ‖p + q‖ := by
  have h1 : (2 : ℂ) • p = (p + q) + (p - q) := by module
  have h2 : (2 : ℂ) • q = (p + q) - (p - q) := by module
  have n1 : 2 * ‖p‖ ≤ ‖p + q‖ + ‖p - q‖ := by
    have := norm_add_le (p + q) (p - q)
    rwa [← h1, norm_smul, Complex.norm_ofNat] at this
  have n2 : 2 * ‖q‖ ≤ ‖p + q‖ + ‖p - q‖ := by
    have := norm_sub_le (p + q) (p - q)
    rwa [← h2, norm_smul, Complex.norm_ofNat] at this
  linarith

/-- The integrand is continuous on a set of boundary points with a continuous normal. -/
private theorem cCont_integrand (hk : k ≠ 0) {S : Set 𝔼} {ū₁ ū₂ : 𝔼 → 𝔸} (hc₁ : CCont S ū₁)
    (hc₂ : CCont S ū₂) {Y : 𝔼} {T : Set 𝔼₂} (hT : ∀ ζ ∈ T, 𝔢 ζ ∈ S ∧ 𝔢 ζ ≠ Y) {N : 𝔼₂ → 𝔼₂}
    (hN : ContinuousOn N T) :
    CCont T (fun ζ => (helmCauchyIntegrandAt n k Y ū₁ ū₂ ζ (N ζ)).1) ∧
      CCont T (fun ζ => (helmCauchyIntegrandAt n k Y ū₁ ū₂ ζ (N ζ)).2) := by
  have hC := cCont_helmCauchyIntegrandAt (n := n) hk (Y := Y) hc₁ hc₂
  have hg : ContinuousOn (fun ζ : 𝔼₂ => (ζ, N ζ)) T := continuousOn_id.prodMk hN
  have hm : MapsTo (fun ζ : 𝔼₂ => (ζ, N ζ)) T ({y : 𝔼₂ | 𝔢 y ∈ S ∧ 𝔢 y ≠ Y} ×ˢ univ) :=
    fun ζ hζ => ⟨show 𝔢 ζ ∈ S ∧ 𝔢 ζ ≠ Y from hT ζ hζ, trivial⟩
  have h₁ : CCont T (fun ζ => (fun p : 𝔼₂ × 𝔼₂ => (helmCauchyIntegrandAt n k Y ū₁ ū₂ p.1 p.2).1)
      (ζ, N ζ)) := CCont.comp' hC.1 hg hm
  have h₂ : CCont T (fun ζ => (fun p : 𝔼₂ × 𝔼₂ => (helmCauchyIntegrandAt n k Y ū₁ ū₂ p.1 p.2).2)
      (ζ, N ζ)) := CCont.comp' hC.2 hg hm
  exact ⟨by simpa only using h₁, by simpa only using h₂⟩

private theorem cInt_integrand (hk : k ≠ 0) (D : SmoothDomain (n + 1 + n + 1)) {S : Set 𝔼}
    {ū₁ ū₂ : 𝔼 → 𝔸} (hc₁ : CCont S ū₁) (hc₂ : CCont S ū₂) {Y : 𝔼}
    (hT : ∀ ζ ∈ D.boundary, 𝔢 ζ ∈ S ∧ 𝔢 ζ ≠ Y) :
    CInt D.surfaceMeasure (fun ζ => (helmCauchyIntegrandAt n k Y ū₁ ū₂ ζ (D.normal ζ)).1) ∧
      CInt D.surfaceMeasure (fun ζ => (helmCauchyIntegrandAt n k Y ū₁ ū₂ ζ (D.normal ζ)).2) := by
  obtain ⟨h₁, h₂⟩ := cCont_integrand hk hc₁ hc₂ hT
    (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx)
  exact ⟨h₁.cInt_surface, h₂.cInt_surface⟩

/-- **`C^K_Γ` in diagonal coordinates as Bochner integrals**: off `∂Γ`, the difference and the sum
of the entries of `C^K_Γ[G₁₂]` are `c ∫ E'_k(ζ − Y) ν (g₁ − g₂) dσ` and
`c ∫ E'|_k(ζ − Y) ν| (g₁ + g₂) dσ`, with integrable integrands. -/
private theorem equiv_helmMatrixCauchyOut_diag (hk : k ≠ 0) (D : SmoothDomain (n + 1 + n + 1)) {S : Set 𝔼}
    {ū₁ ū₂ : 𝔼 → 𝔸} (hc₁ : CCont S ū₁) (hc₂ : CCont S ū₂) {Y : 𝔼}
    (hT : ∀ ζ ∈ D.boundary, 𝔢 ζ ∈ S ∧ 𝔢 ζ ≠ Y) :
    𝔮 ((helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).1 -
        (helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).2) =
      hermConst n • ∫ ζ, outKernel n k 1 (𝔢 ζ - Y) * (spinVec n 1 (𝔢 (D.normal ζ)) *
        𝔮 (ū₁ (𝔢 ζ) - ū₂ (𝔢 ζ))) ∂D.surfaceMeasure ∧
    𝔮 ((helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).1 +
        (helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).2) =
      hermConst n • ∫ ζ, outKernel n k (sJSpin n) (𝔢 ζ - Y) *
        (spinVec n (sJSpin n) (𝔢 (D.normal ζ)) * 𝔮 (ū₁ (𝔢 ζ) + ū₂ (𝔢 ζ))) ∂D.surfaceMeasure ∧
    Integrable (fun ζ => outKernel n k 1 (𝔢 ζ - Y) * (spinVec n 1 (𝔢 (D.normal ζ)) *
        𝔮 (ū₁ (𝔢 ζ) - ū₂ (𝔢 ζ)))) D.surfaceMeasure ∧
    Integrable (fun ζ => outKernel n k (sJSpin n) (𝔢 ζ - Y) *
        (spinVec n (sJSpin n) (𝔢 (D.normal ζ)) * 𝔮 (ū₁ (𝔢 ζ) + ū₂ (𝔢 ζ)))) D.surfaceMeasure := by
  obtain ⟨h₁, h₂⟩ := cInt_integrand hk D hc₁ hc₂ hT
  have hc := hermConst_ne_zero (n := n)
  have e : ∀ ζ, _ := fun ζ => by
    have h := equiv_helmIntegrandOut (k := k) D Y ζ (ū₁ (𝔢 ζ)) (ū₂ (𝔢 ζ))
    rw [hermSurface_eq, neg_hermSurfaceDagger_eq] at h
    exact h
  have i₁ := (h₁.sub h₂).integrable_equiv
  have i₂ := (h₁.add h₂).integrable_equiv
  have j₁ : Integrable (fun ζ => outKernel n k 1 (𝔢 ζ - Y) * (spinVec n 1 (𝔢 (D.normal ζ)) *
      𝔮 (ū₁ (𝔢 ζ) - ū₂ (𝔢 ζ)))) D.surfaceMeasure :=
    (i₁.smul (hermConst n)⁻¹).congr (Eventually.of_forall fun ζ => by
      simp only [helmCauchyIntegrandAt, Pi.smul_apply]
      rw [(e ζ).1, smul_smul, inv_mul_cancel₀ hc, one_smul, mul_assoc])
  have j₂ : Integrable (fun ζ => outKernel n k (sJSpin n) (𝔢 ζ - Y) *
      (spinVec n (sJSpin n) (𝔢 (D.normal ζ)) * 𝔮 (ū₁ (𝔢 ζ) + ū₂ (𝔢 ζ)))) D.surfaceMeasure :=
    (i₂.smul (hermConst n)⁻¹).congr (Eventually.of_forall fun ζ => by
      simp only [helmCauchyIntegrandAt, Pi.smul_apply]
      rw [(e ζ).2, smul_smul, inv_mul_cancel₀ hc, one_smul, mul_assoc])
  refine ⟨?_, ?_, j₁, j₂⟩
  · rw [helmMatrixCauchyOut_eq_integrandAt, ← cInt_sub h₁ h₂, equiv_cInt (h₁.sub h₂),
      ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [helmCauchyIntegrandAt]
    rw [(e ζ).1, mul_assoc]
  · rw [helmMatrixCauchyOut_eq_integrandAt, ← cInt_add h₁ h₂, equiv_cInt (h₁.add h₂),
      ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [helmCauchyIntegrandAt]
    rw [(e ζ).2, mul_assoc]

end Integrand

/-! ## The shell between `∂Γ` and a large sphere -/

section Shell

variable {k : ℝ}

private theorem hermSurfaceAt_neg (v : 𝔼₂) :
    hermSurfaceAt n (-v) = (-1 : ℂ) • hermSurfaceAt n v ∧
      hermSurfaceDaggerAt n (-v) = (-1 : ℂ) • hermSurfaceDaggerAt n v := by
  simp only [hermSurfaceAt, hermSurfaceDaggerAt, map_neg, TensorProduct.tmul_neg]
  constructor <;> module

/-- The integrand is odd in the normal. -/
private theorem helmCauchyIntegrandAt_neg (Y : 𝔼) (ū₁ ū₂ : 𝔼 → 𝔸) (y v : 𝔼₂) :
    helmCauchyIntegrandAt n k Y ū₁ ū₂ y (-v) = -helmCauchyIntegrandAt n k Y ū₁ ū₂ y v := by
  simp only [helmCauchyIntegrandAt, (hermSurfaceAt_neg v).1, (hermSurfaceAt_neg v).2, circMul,
    Prod.neg_mk, add_mul, mul_smul_comm, smul_mul_assoc]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

/-- **`C^K` of the shell `Γ⁻ ∩ {|X| < R}`**: `−C^K_Γ` plus `C^K` of the ball `|X| < R`, for data
continuous on the boundary of the shell and `Y` off it. -/
theorem helmMatrixCauchyOut_shellDomain (hk : k ≠ 0) (D : SmoothDomain (n + 1 + n + 1)) {R : ℝ}
    (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) {S : Set 𝔼} {ū₁ ū₂ : 𝔼 → 𝔸} (hc₁ : CCont S ū₁)
    (hc₂ : CCont S ū₂) {Y : 𝔼}
    (hT : ∀ ζ ∈ (D.shellDomain (by omega) hR).boundary, 𝔢 ζ ∈ S ∧ 𝔢 ζ ≠ Y) :
    helmMatrixCauchyOut n (D.shellDomain (by omega) hR) k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ))
        Y =
      -helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y +
        helmMatrixCauchyOut n (SmoothDomain.ballDomain _ (D.pos_of_subset_ball hR)) k
          (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y := by
  have hR0 := D.pos_of_subset_ball hR
  rw [helmMatrixCauchyOut_eq_integrandAt, helmMatrixCauchyOut_eq_integrandAt,
    helmMatrixCauchyOut_eq_integrandAt, SmoothDomain.surfaceMeasure_shellDomain]
  have hDS : D.boundary ⊆ (D.shellDomain (by omega) hR).boundary := fun ζ hζ =>
    (SmoothDomain.mem_shellDomain_boundary _ hR).2 (Or.inl hζ)
  have hBS : (SmoothDomain.ballDomain (n + 1 + n + 1) hR0).boundary ⊆
      (D.shellDomain (by omega) hR).boundary := fun ζ hζ =>
    (SmoothDomain.mem_shellDomain_boundary _ hR).2
      (Or.inr ((SmoothDomain.mem_ballDomain_boundary hR0).1 hζ))
  obtain ⟨c₁, c₂⟩ := cCont_integrand hk hc₁ hc₂ hT
    ((D.shellDomain (by omega) hR).continuousOn_normal.mono fun x hx =>
      (D.shellDomain (by omega) hR).gradient_ne_zero x hx)
  have hneg : ∀ᵐ ζ ∂D.surfaceMeasure,
      helmCauchyIntegrandAt n k Y ū₁ ū₂ ζ ((D.shellDomain (by omega) hR).normal ζ) =
        -helmCauchyIntegrandAt n k Y ū₁ ū₂ ζ (D.normal ζ) :=
    D.ae_mem_boundary.mono fun ζ hζ => by
      rw [SmoothDomain.normal_shellDomain_of_boundary _ hR hζ, helmCauchyIntegrandAt_neg]
  have hball : ∀ᵐ ζ ∂(SmoothDomain.ballDomain (n + 1 + n + 1) hR0).surfaceMeasure,
      helmCauchyIntegrandAt n k Y ū₁ ū₂ ζ ((D.shellDomain (by omega) hR).normal ζ) =
        helmCauchyIntegrandAt n k Y ū₁ ū₂ ζ
          ((SmoothDomain.ballDomain (n + 1 + n + 1) hR0).normal ζ) :=
    (SmoothDomain.ballDomain (n + 1 + n + 1) hR0).ae_mem_boundary.mono fun ζ hζ => by
      have h := (SmoothDomain.mem_ballDomain_boundary hR0).1 hζ
      rw [SmoothDomain.normal_shellDomain_of_norm_eq _ hR h, SmoothDomain.normal_ballDomain hR0 h]
  refine Prod.ext ?_ ?_
  · rw [cInt_add_measure (c₁.mono hDS).cInt_surface (c₁.mono hBS).cInt_surface,
      cInt_congr_ae (hneg.mono fun ζ h => by rw [h, Prod.fst_neg]), cInt_neg,
      cInt_congr_ae (hball.mono fun ζ h => by rw [h])]
    rfl
  · rw [cInt_add_measure (c₂.mono hDS).cInt_surface (c₂.mono hBS).cInt_surface,
      cInt_congr_ae (hneg.mono fun ζ h => by rw [h, Prod.snd_neg]), cInt_neg,
      cInt_congr_ae (hball.mono fun ζ h => by rw [h])]
    rfl

end Shell

/-! ## The integral over a large sphere -/

section Sphere

variable {k : ℝ}

private theorem inv_rpow_le_of_half {a r R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hr : R / 2 ≤ r) :
    (r ^ a)⁻¹ ≤ 2 ^ a * (R ^ a)⁻¹ := by
  have h1 : (R / 2) ^ a ≤ r ^ a := Real.rpow_le_rpow (by positivity) hr ha
  rw [Real.div_rpow hR.le (by norm_num)] at h1
  have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hR a
  have h2a : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos two_pos a
  calc (r ^ a)⁻¹ ≤ (R ^ a / 2 ^ a)⁻¹ := inv_anti₀ (by positivity) h1
    _ = 2 ^ a * (R ^ a)⁻¹ := by rw [inv_div, div_eq_mul_inv]

private theorem euclideanNorm_sub_ge (x y : 𝔼) :
    euclideanNorm x - euclideanNorm y ≤ euclideanNorm (x - y) := by
  simp only [euclideanNorm_eq_norm, map_sub]; exact norm_sub_norm_le _ _

private theorem euclideanNorm_neg' (x : 𝔼) : euclideanNorm (-x) = euclideanNorm x := by
  simp only [euclideanNorm_eq_norm, map_neg, norm_neg]

private theorem ne_zero_of_euclideanNorm {x : 𝔼} {r : ℝ} (hx : r ≤ euclideanNorm x) (hr : 0 < r) :
    x ≠ 0 := by
  rintro rfl
  rw [euclideanNorm_eq_norm, map_zero, norm_zero] at hx
  linarith

/-- **The integral over a large sphere tends to `0`** under the radiation condition: for `h`
with `|h| = O(R^{−N/2})` and `|(1 + iX̂)h| = o(R^{−N/2})`,
`∫_{|X| = R} E'_k(X − Y) X̂ h(X) dσ → 0`. -/
private theorem exists_norm_integral_ballDomain_le (hk : k ≠ 0) (s : 𝕊) {h : 𝔼 → 𝔄}
    (hdec : ∃ C R₀, ∀ x : 𝔼, R₀ ≤ euclideanNorm x → ‖h x‖ ≤ C * (euclideanNorm x ^ (𝒩 / 2))⁻¹)
    (hrad : ∀ ε > 0, ∃ R₀, ∀ x : 𝔼, R₀ ≤ euclideanNorm x →
      ‖(1 + Complex.I • spinVec n s (dirOf n x)) * h x‖ ≤ ε * (euclideanNorm x ^ (𝒩 / 2))⁻¹)
    (Y : 𝔼) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₁, ∀ R (hR : 0 < R), R₁ ≤ R →
      ‖∫ ζ, outKernel n k s (𝔢 ζ - Y) *
        (spinVec n s (𝔢 ((SmoothDomain.ballDomain (n + 1 + n + 1) hR).normal ζ)) * h (𝔢 ζ))
          ∂(SmoothDomain.ballDomain (n + 1 + n + 1) hR).surfaceMeasure‖ ≤ ε := by
  obtain ⟨C, hC⟩ := helmRadialOut_decay (n + 1 + n) (by omega) hk
  have hC0 : 0 ≤ C := by
    have := (hC 1 le_rfl).1
    simp only [Real.one_rpow, inv_one, mul_one] at this
    exact (norm_nonneg _).trans this
  obtain ⟨c₀, hc₀, hc⟩ := exists_norm_spinVec_le (n := n) s
  obtain ⟨Cu, Ru, hCu⟩ := hdec
  set a : ℝ := 𝒩 / 2 with ha_def
  have ha : 0 ≤ a := by positivity
  have hσ := sigma_pos (n := n)
  set y := euclideanNorm Y
  have hy : 0 ≤ y := euclideanNorm_nonneg Y
  set Cu' := max Cu 0
  have hCu' : 0 ≤ Cu' := le_max_right _ _
  set K₁ := σₕ⁻¹ * |k| * (C * 2 ^ a)
  set K₂ := σₕ⁻¹ * (|k| * (C * 2 ^ a) * c₀ ^ 2 * (2 * y) + C * 2 ^ (a + 1) * c₀ ^ 2) * Cu'
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  set ε' := ε / (2 * (σₕ * K₁ + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨Rr, hRr⟩ := hrad ε' hε'
  refine ⟨max (max Ru Rr) (max (2 * y + 2) (2 * σₕ * K₂ / ε + 1)), fun R hR hR₁ => ?_⟩
  have hRu : Ru ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR₁
  have hRr' : Rr ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR₁
  have hRy : 2 * y + 2 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR₁
  have hRK : 2 * σₕ * K₂ / ε + 1 ≤ R :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR₁
  set P := (R ^ a)⁻¹ with hP_def
  have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hR a
  have hP : 0 < P := inv_pos.2 hRa
  have hbound : ∀ᵐ ζ ∂(SmoothDomain.ballDomain (n + 1 + n + 1) hR).surfaceMeasure,
      ‖outKernel n k s (𝔢 ζ - Y) *
        (spinVec n s (𝔢 ((SmoothDomain.ballDomain (n + 1 + n + 1) hR).normal ζ)) * h (𝔢 ζ))‖ ≤
        P * P * (K₁ * ε' + K₂ / R) := by
    filter_upwards [(SmoothDomain.ballDomain (n + 1 + n + 1) hR).ae_mem_boundary] with ζ hζ
    have hζR : ‖ζ‖ = R := (SmoothDomain.mem_ballDomain_boundary hR).1 hζ
    have hX : euclideanNorm (𝔢 ζ) = R := by
      rw [euclideanNorm_eq_norm, ContinuousLinearEquiv.symm_apply_apply, hζR]
    have hX0 : 𝔢 ζ ≠ 0 := ne_zero_of_euclideanNorm hX.ge hR
    have hν : 𝔢 ((SmoothDomain.ballDomain (n + 1 + n + 1) hR).normal ζ) = dirOf n (𝔢 ζ) := by
      rw [SmoothDomain.normal_ballDomain hR hζR, map_smul, dirOf, hX]
    have hr : R / 2 ≤ euclideanNorm (𝔢 ζ - Y) := by
      have := euclideanNorm_sub_ge (𝔢 ζ) Y; rw [hX] at this; linarith
    have hr1 : 1 ≤ euclideanNorm (𝔢 ζ - Y) := by linarith
    have hx0 : 𝔢 ζ - Y ≠ 0 := ne_zero_of_euclideanNorm hr1 one_pos
    have hω := euclideanNorm_dirOf (n := n) hX0
    have hω0 : dirOf n (𝔢 ζ) ≠ 0 := ne_zero_of_euclideanNorm hω.ge one_pos
    have key := norm_outKernel_mul_le (k := k) s hc₀ hc hx0 hω0 hω (h (𝔢 ζ))
    rw [hν, ← mul_assoc]
    obtain ⟨g1, g4⟩ := hC _ hr1
    have g1' : ‖helmRadialOut (n + 1 + n) k (euclideanNorm (𝔢 ζ - Y))‖ ≤ C * 2 ^ a * P :=
      g1.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (inv_rpow_le_of_half ha hR hr) hC0)
    have g4' : ‖helmRadialOutDeriv (n + 1 + n) k (euclideanNorm (𝔢 ζ - Y)) - (k : ℂ) * Complex.I *
        helmRadialOut (n + 1 + n) k (euclideanNorm (𝔢 ζ - Y))‖ ≤ C * 2 ^ (a + 1) * (P * R⁻¹) := by
      refine g4.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((inv_rpow_le_of_half (by positivity) hR hr).trans
        (le_of_eq ?_)) hC0
      rw [Real.rpow_add_one hR.ne', mul_inv]
    have g2 : ‖(1 + Complex.I • spinVec n s (dirOf n (𝔢 ζ))) * h (𝔢 ζ)‖ ≤ ε' * P := by
      have := hRr (𝔢 ζ) (by rw [hX]; exact hRr'); rwa [hX] at this
    have g3 : euclideanNorm (dirOf n (𝔢 ζ - Y) - dirOf n (𝔢 ζ)) ≤ 2 * y / R := by
      have := euclideanNorm_dirOf_sub_le (n := n) (𝔢 ζ - Y) hX0
      rwa [sub_sub_cancel_left, euclideanNorm_neg', hX] at this
    have g5 : ‖h (𝔢 ζ)‖ ≤ Cu' * P := by
      have := hCu (𝔢 ζ) (by rw [hX]; exact hRu); rw [hX] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le)
    refine key.trans ?_
    have hσ' : 0 ≤ σₕ⁻¹ := (inv_pos.2 hσ).le
    calc _ ≤ σₕ⁻¹ * |k| * (C * 2 ^ a * P) * (ε' * P) +
          σₕ⁻¹ * (|k| * (C * 2 ^ a * P) * c₀ ^ 2 * (2 * y / R) +
            C * 2 ^ (a + 1) * (P * R⁻¹) * c₀ ^ 2) * (Cu' * P) := by gcongr
      _ = P * P * (K₁ * ε' + K₂ / R) := by simp only [K₁, K₂]; field_simp
  have hmass : (SmoothDomain.ballDomain (n + 1 + n + 1) hR).surfaceMeasure.real univ =
      R ^ (n + 1 + n) * σₕ := by
    rw [SmoothDomain.surfaceMeasure_ballDomain (by omega) hR,
      SmoothDomain.sphereSurfaceMeasure_real_univ hR]
    rfl
  have hRP : R ^ (n + 1 + n) * (P * P) = 1 := by
    have : (R : ℝ) ^ (n + 1 + n) = R ^ a * R ^ a := by
      rw [← Real.rpow_add hR, ← Real.rpow_natCast]; congr 1; simp only [a]; ring
    rw [this, hP_def]; field_simp
  have t1 : σₕ * K₁ * ε' ≤ ε / 2 := by
    have h1 : σₕ * K₁ / (σₕ * K₁ + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc σₕ * K₁ * ε' = ε / 2 * (σₕ * K₁ / (σₕ * K₁ + 1)) := by
          simp only [ε']; field_simp
      _ ≤ ε / 2 * 1 := by gcongr
      _ = ε / 2 := mul_one _
  have t2 : σₕ * K₂ / R ≤ ε / 2 := by
    rw [div_le_iff₀ hR]
    have := (div_le_iff₀ hε).1 (show 2 * σₕ * K₂ / ε ≤ R by linarith)
    nlinarith
  calc _ ≤ P * P * (K₁ * ε' + K₂ / R) *
        (SmoothDomain.ballDomain (n + 1 + n + 1) hR).surfaceMeasure.real univ :=
        norm_integral_le_of_norm_le_const hbound
    _ = (R ^ (n + 1 + n) * (P * P)) * (σₕ * K₁ * ε' + σₕ * K₂ / R) := by rw [hmass]; ring
    _ ≤ ε := by rw [hRP, one_mul]; linarith

end Sphere

/-! ## The exterior Cauchy formula -/

section Exterior

variable {k : ℝ}

private theorem eq_zero_of_norm_le {a : 𝔸} (h : ∀ ε > 0, ‖𝔮 a‖ ≤ ε) : a = 0 := by
  have : ‖𝔮 a‖ = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε => by
    simpa using h ε hε) (norm_nonneg _)
  exact (𝔮).injective (by rw [norm_eq_zero.1 this, map_zero])

/-- **The sphere term tends to `0`**: for radiating data continuous for large `|X|`, the
Cauchy integral over the sphere `|X| = R` at a fixed `Y` is small for all large `R`. -/
theorem exists_norm_helmMatrixCauchyOut_ballDomain_le (hk : k ≠ 0) {ū₁ ū₂ : 𝔼 → 𝔸}
    (hrad : IsHelmRadiating n ū₁ ū₂) {R₀ : ℝ} (hc₁ : CCont {x | R₀ ≤ euclideanNorm x} ū₁)
    (hc₂ : CCont {x | R₀ ≤ euclideanNorm x} ū₂) (Y : 𝔼) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₁, ∀ R (hR : 0 < R), R₁ ≤ R →
      ‖𝔮 (helmMatrixCauchyOut n (SmoothDomain.ballDomain (n + 1 + n + 1) hR) k
          (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).1‖ +
        ‖𝔮 (helmMatrixCauchyOut n (SmoothDomain.ballDomain (n + 1 + n + 1) hR) k
          (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).2‖ ≤ ε := by
  obtain ⟨⟨C, Rd, hC⟩, hr⟩ := hrad
  set ε' := ε / (2 * (‖hermConst n‖ + 1))
  have hε' : 0 < ε' := by positivity
  have hdec₁ : ∃ C R₀, ∀ x : 𝔼, R₀ ≤ euclideanNorm x →
      ‖𝔮 (ū₁ x - ū₂ x)‖ ≤ C * (euclideanNorm x ^ (𝒩 / 2))⁻¹ :=
    ⟨C, Rd, fun x hx => by rw [map_sub]; exact (norm_sub_le _ _).trans (hC x hx)⟩
  have hdec₂ : ∃ C R₀, ∀ x : 𝔼, R₀ ≤ euclideanNorm x →
      ‖𝔮 (ū₁ x + ū₂ x)‖ ≤ C * (euclideanNorm x ^ (𝒩 / 2))⁻¹ :=
    ⟨C, Rd, fun x hx => by rw [map_add]; exact (norm_add_le _ _).trans (hC x hx)⟩
  have hrad₁ : ∀ ε > 0, ∃ R₀, ∀ x : 𝔼, R₀ ≤ euclideanNorm x →
      ‖(1 + Complex.I • spinVec n 1 (dirOf n x)) * 𝔮 (ū₁ x - ū₂ x)‖ ≤
        ε * (euclideanNorm x ^ (𝒩 / 2))⁻¹ := fun ε hε => by
    obtain ⟨R, hR⟩ := hr ε hε
    exact ⟨R, fun x hx => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hR x hx)⟩
  have hrad₂ : ∀ ε > 0, ∃ R₀, ∀ x : 𝔼, R₀ ≤ euclideanNorm x →
      ‖(1 + Complex.I • spinVec n (sJSpin n) (dirOf n x)) * 𝔮 (ū₁ x + ū₂ x)‖ ≤
        ε * (euclideanNorm x ^ (𝒩 / 2))⁻¹ := fun ε hε => by
    obtain ⟨R, hR⟩ := hr ε hε
    exact ⟨R, fun x hx => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hR x hx)⟩
  obtain ⟨R₁, hR₁⟩ := exists_norm_integral_ballDomain_le (k := k) hk 1 hdec₁ hrad₁ Y hε'
  obtain ⟨R₂, hR₂⟩ := exists_norm_integral_ballDomain_le (k := k) hk (sJSpin n) hdec₂ hrad₂ Y hε'
  refine ⟨max (max R₁ R₂) (max R₀ (euclideanNorm Y + 1)), fun R hR hRR => ?_⟩
  have hT : ∀ ζ ∈ (SmoothDomain.ballDomain (n + 1 + n + 1) hR).boundary,
      𝔢 ζ ∈ {x : 𝔼 | R₀ ≤ euclideanNorm x} ∧ 𝔢 ζ ≠ Y := fun ζ hζ => by
    have hX : euclideanNorm (𝔢 ζ) = R := by
      rw [euclideanNorm_eq_norm, ContinuousLinearEquiv.symm_apply_apply,
        (SmoothDomain.mem_ballDomain_boundary hR).1 hζ]
    refine ⟨show R₀ ≤ euclideanNorm (𝔢 ζ) by
      rw [hX]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRR, fun h => ?_⟩
    have : euclideanNorm Y + 1 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRR
    rw [← h, hX] at this; linarith
  obtain ⟨e₁, e₂, -, -⟩ := equiv_helmMatrixCauchyOut_diag hk _ hc₁ hc₂ hT
  have i₁ := hR₁ R hR (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRR)
  have i₂ := hR₂ R hR (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRR)
  refine (norm_add_norm_le _ _).trans ?_
  rw [← map_sub, ← map_add, e₁, e₂, norm_smul, norm_smul]
  calc ‖hermConst n‖ * _ + ‖hermConst n‖ * _ ≤ ‖hermConst n‖ * ε' + ‖hermConst n‖ * ε' := by
        gcongr
    _ = ε * (‖hermConst n‖ / (‖hermConst n‖ + 1)) := by simp only [ε']; field_simp; ring
    _ ≤ ε * 1 := by gcongr; exact div_le_one_of_le₀ (by linarith) (by positivity)
    _ = ε := mul_one ε

/-- **[ABBDeSS12b], the exterior Cauchy formula for radiating null solutions continuous up to
`∂Γ`** (Sommerfeld's argument): for `G₁₂` of class `C¹` and Helmholtz H-monogenic in `Γ⁻`,
radiating (`IsHelmRadiating`), with a continuous extension `Ḡ₁₂` to `closure Γ⁻`,
`C^K_Γ[Ḡ₁₂] = −cG₁₂` in `Γ⁻` and `0` in `Γ⁺`, any smooth domain, `k ≠ 0`. -/
theorem helmMatrixCauchyOut_eq_of_radiating (hk : k ≠ 0) (D : SmoothDomain (n + 1 + n + 1))
    {u₁ u₂ ū₁ ū₂ : 𝔼 → 𝔸} (hs₁ : PartsContDiffOn u₁ (domainOuter D))
    (hs₂ : PartsContDiffOn u₂ (domainOuter D))
    (hmon : ∀ x ∈ domainOuter D, IsHelmholtzHMonogenicAt k u₁ u₂ x)
    (hc₁ : CCont (closure (domainOuter D)) ū₁) (hc₂ : CCont (closure (domainOuter D)) ū₂)
    (he₁ : ∀ x ∈ domainOuter D, ū₁ x = u₁ x) (he₂ : ∀ x ∈ domainOuter D, ū₂ x = u₂ x)
    (hrad : IsHelmRadiating n u₁ u₂) :
    (∀ Y ∈ domainOuter D, helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y =
      -(hermConst n • u₁ Y, hermConst n • u₂ Y)) ∧
    ∀ Y ∈ domainInner D,
      helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y = 0 := by
  obtain ⟨M, hM⟩ := (D.isCompact_le le_rfl).isBounded.subset_ball (0 : 𝔼₂)
  have hfar : ∀ x : 𝔼, M ≤ euclideanNorm x → x ∈ domainOuter D := fun x hx => by
    show 0 < D.ρ ((𝔢).symm x)
    by_contra h
    have := hM (show D.ρ ((𝔢).symm x) ≤ 1 by linarith)
    rw [mem_ball, dist_zero_right, ← euclideanNorm_eq_norm] at this
    linarith
  have hrad' : IsHelmRadiating n ū₁ ū₂ := hrad.congr (R₀ := M) fun x hx =>
    ⟨he₁ x (hfar x hx), he₂ x (hfar x hx)⟩
  have hcfar : ∀ {ū : 𝔼 → 𝔸}, CCont (closure (domainOuter D)) ū →
      CCont {x | M ≤ euclideanNorm x} ū := fun h =>
    h.mono fun x hx => subset_closure (hfar x hx)
  -- the shell for large `R`
  have main : ∀ Y, ∀ ε > 0, ∃ R, ∃ hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R, M ≤ R ∧
      euclideanNorm Y < R ∧
      ‖𝔮 (helmMatrixCauchyOut n (SmoothDomain.ballDomain (n + 1 + n + 1)
          (D.pos_of_subset_ball hR)) k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).1‖ +
        ‖𝔮 (helmMatrixCauchyOut n (SmoothDomain.ballDomain (n + 1 + n + 1)
          (D.pos_of_subset_ball hR)) k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).2‖ ≤ ε :=
    fun Y ε hε => by
      obtain ⟨R₁, hR₁⟩ := exists_norm_helmMatrixCauchyOut_ballDomain_le hk hrad'
        (hcfar hc₁) (hcfar hc₂) Y hε
      have hMR : M ≤ max R₁ (max M (euclideanNorm Y + 1)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hYR : euclideanNorm Y + 1 ≤ max R₁ (max M (euclideanNorm Y + 1)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hR : {x | D.ρ x ≤ 1} ⊆ ball 0 (max R₁ (max M (euclideanNorm Y + 1))) :=
        hM.trans (ball_subset_ball hMR)
      exact ⟨_, hR, hMR, by linarith, hR₁ _ _ (le_max_left _ _)⟩
  have hsub : ∀ {R} (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R),
      domainInner (D.shellDomain (by omega) hR) ⊆ domainOuter D := fun hR x hx => by
    have : (𝔢).symm x ∈ (D.shellDomain (by omega) hR).inner := hx
    rw [SmoothDomain.shellDomain_inner] at this
    exact this.1
  have hT : ∀ {R} (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R), M ≤ R → ∀ {Y : 𝔼},
      Y ∉ domainBoundary (D.shellDomain (by omega) hR) →
      ∀ ζ ∈ (D.shellDomain (by omega) hR).boundary,
        𝔢 ζ ∈ closure (domainOuter D) ∧ 𝔢 ζ ≠ Y := fun hR hMR Y hY ζ hζ => by
    refine ⟨?_, fun h => hY (h ▸ (mem_domainBoundary_euclideanSpaceEquiv _).2 hζ)⟩
    rcases (SmoothDomain.mem_shellDomain_boundary _ hR).1 hζ with h | h
    · exact domainBoundary_subset_closure_domainOuter D
        ((mem_domainBoundary_euclideanSpaceEquiv D).2 h)
    · refine subset_closure (hfar _ ?_)
      rw [euclideanNorm_eq_norm, ContinuousLinearEquiv.symm_apply_apply, h]
      exact hMR
  have hcont : ∀ {R} (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R),
      (∀ Y ∈ domainInner (D.shellDomain (by omega) hR),
        helmMatrixCauchyOut n (D.shellDomain (by omega) hR) k (fun ζ => ū₁ (𝔢 ζ))
          (fun ζ => ū₂ (𝔢 ζ)) Y = (hermConst n • u₁ Y, hermConst n • u₂ Y)) ∧
      ∀ Y ∈ domainOuter (D.shellDomain (by omega) hR),
        helmMatrixCauchyOut n (D.shellDomain (by omega) hR) k (fun ζ => ū₁ (𝔢 ζ))
          (fun ζ => ū₂ (𝔢 ζ)) Y = 0 := fun hR =>
    helmMatrixCauchyOut_eq_of_continuous hk _ (hs₁.mono (hsub hR)) (hs₂.mono (hsub hR))
      (fun x hx => hmon x (hsub hR hx)) (hc₁.mono (closure_mono (hsub hR)))
      (hc₂.mono (closure_mono (hsub hR))) (fun x hx => he₁ x (hsub hR hx))
      (fun x hx => he₂ x (hsub hR hx))
  refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · have key : ∀ ε > 0,
        ‖𝔮 ((helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).1 +
          hermConst n • u₁ Y)‖ ≤ ε ∧
        ‖𝔮 ((helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).2 +
          hermConst n • u₂ Y)‖ ≤ ε := fun ε hε => by
      obtain ⟨R, hR, hMR, hYR, hJ⟩ := main Y ε hε
      have hYin : Y ∈ domainInner (D.shellDomain (by omega) hR) := by
        show (𝔢).symm Y ∈ (D.shellDomain (by omega) hR).inner
        rw [SmoothDomain.shellDomain_inner]
        exact ⟨hY, by rw [mem_ball, dist_zero_right, ← euclideanNorm_eq_norm]; exact hYR⟩
      have h := helmMatrixCauchyOut_shellDomain hk D hR hc₁ hc₂
        (hT hR hMR (notMem_domainBoundary_of_mem_domainInner _ hYin))
      rw [(hcont hR).1 Y hYin] at h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      simp only [Prod.fst_add, Prod.fst_neg, Prod.snd_add, Prod.snd_neg] at h₁ h₂
      rw [h₁, h₂, add_neg_cancel_left, add_neg_cancel_left]
      exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) hJ,
        le_trans (le_add_of_nonneg_left (norm_nonneg _)) hJ⟩
    refine Prod.ext ?_ ?_
    · exact eq_neg_of_add_eq_zero_left (eq_zero_of_norm_le fun ε hε => (key ε hε).1)
    · exact eq_neg_of_add_eq_zero_left (eq_zero_of_norm_le fun ε hε => (key ε hε).2)
  · have key : ∀ ε > 0,
        ‖𝔮 (helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).1‖ ≤ ε ∧
        ‖𝔮 (helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).2‖ ≤ ε :=
        fun ε hε => by
      obtain ⟨R, hR, hMR, -, hJ⟩ := main Y ε hε
      have hYout : Y ∈ domainOuter (D.shellDomain (by omega) hR) :=
        SmoothDomain.mem_shellDomain_outer_of_inner _ hR hY
      have h := helmMatrixCauchyOut_shellDomain hk D hR hc₁ hc₂
        (hT hR hMR (notMem_domainBoundary_of_mem_domainOuter _ hYout))
      rw [(hcont hR).2 Y hYout] at h
      have h' := (neg_add_eq_zero.1 h.symm)
      rw [h']
      exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) hJ,
        le_trans (le_add_of_nonneg_left (norm_nonneg _)) hJ⟩
    exact Prod.ext (eq_zero_of_norm_le fun ε hε => (key ε hε).1)
      (eq_zero_of_norm_le fun ε hε => (key ε hε).2)

end Exterior

/-! ## The exterior Cauchy integrals are radiating -/

section CauchyRadiating

variable {k : ℝ}

private theorem dirOf_neg (x : 𝔼) : dirOf n (-x) = -dirOf n x := by
  rw [dirOf, dirOf, euclideanNorm_neg', smul_neg]

/-- One part of `C^K_Γ` at infinity: `|∫ E'_k(ζ − Y) b dσ| = O(|Y|^{−N/2})` and
`|(1 + iŶ) ∫ E'_k(ζ − Y) b dσ| = O(|Y|^{−N/2 − 1})`. -/
private theorem exists_part_le (hk : k ≠ 0) (s : 𝕊) (D : SmoothDomain (n + 1 + n + 1))
    {b : 𝔼₂ → 𝔄} {B M : ℝ} (hM0 : 0 ≤ M) (hb : ∀ ζ ∈ D.boundary, ‖b ζ‖ ≤ B)
    (hM : ∀ ζ ∈ D.boundary, ‖ζ‖ ≤ M)
    (hint : ∀ Y : 𝔼, 2 * M + 2 ≤ euclideanNorm Y →
      Integrable (fun ζ => outKernel n k s (𝔢 ζ - Y) * b ζ) D.surfaceMeasure) :
    ∃ C, ∀ Y : 𝔼, 2 * M + 2 ≤ euclideanNorm Y →
      ‖∫ ζ, outKernel n k s (𝔢 ζ - Y) * b ζ ∂D.surfaceMeasure‖ ≤
          C * (euclideanNorm Y ^ (𝒩 / 2))⁻¹ ∧
        ‖(1 + Complex.I • spinVec n s (dirOf n Y)) *
          ∫ ζ, outKernel n k s (𝔢 ζ - Y) * b ζ ∂D.surfaceMeasure‖ ≤
          C * (euclideanNorm Y ^ (𝒩 / 2))⁻¹ * (euclideanNorm Y)⁻¹ := by
  obtain ⟨CG, hCG⟩ := helmRadialOut_decay (n + 1 + n) (by omega) hk
  obtain ⟨CD, hCD⟩ := exists_norm_helmRadialOutDeriv_le (n + 1 + n) (by omega) hk
  have hCG0 : 0 ≤ CG := by
    have := (hCG 1 le_rfl).1
    simp only [Real.one_rpow, inv_one, mul_one] at this
    exact (norm_nonneg _).trans this
  have hCD0 : 0 ≤ CD := by
    have := hCD 1 le_rfl
    simp only [Real.one_rpow, inv_one, mul_one] at this
    exact (norm_nonneg _).trans this
  obtain ⟨c₀, hc₀, hc⟩ := exists_norm_spinVec_le (n := n) s
  set a : ℝ := 𝒩 / 2
  have ha : 0 ≤ a := by positivity
  have hσ := sigma_pos (n := n)
  set B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  set m := D.surfaceMeasure.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  set K₁ := σₕ⁻¹ * (CD * 2 ^ a * c₀ + |k| * (CG * 2 ^ a) * ‖(1 : 𝔄)‖) * B'
  set K₂ := σₕ⁻¹ * (|k| * (CG * 2 ^ a) * ((‖(1 : 𝔄)‖ + c₀) * c₀) * (2 * M) +
    CG * 2 ^ (a + 1) * ((‖(1 : 𝔄)‖ + c₀) * c₀)) * B'
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨max K₁ K₂ * m, fun Y hY => ?_⟩
  set y := euclideanNorm Y
  have hy : 0 < y := by linarith
  set P := (y ^ a)⁻¹ with hP_def
  have hP : 0 < P := inv_pos.2 (Real.rpow_pos_of_pos hy a)
  have hY0 : Y ≠ 0 := ne_zero_of_euclideanNorm hY (by linarith)
  have hσ' : 0 ≤ σₕ⁻¹ := (inv_pos.2 hσ).le
  have pt : ∀ ζ ∈ D.boundary, y / 2 ≤ euclideanNorm (𝔢 ζ - Y) ∧ 1 ≤ euclideanNorm (𝔢 ζ - Y) ∧
      euclideanNorm (𝔢 ζ) ≤ M := fun ζ hζ => by
    have hX : euclideanNorm (𝔢 ζ) ≤ M := by
      rw [euclideanNorm_eq_norm, ContinuousLinearEquiv.symm_apply_apply]; exact hM ζ hζ
    have h1 := euclideanNorm_sub_ge Y (𝔢 ζ)
    have h2 : euclideanNorm (Y - 𝔢 ζ) = euclideanNorm (𝔢 ζ - Y) := by
      rw [← euclideanNorm_neg', neg_sub]
    refine ⟨by linarith, by linarith, hX⟩
  have gG : ∀ ζ ∈ D.boundary,
      ‖helmRadialOut (n + 1 + n) k (euclideanNorm (𝔢 ζ - Y))‖ ≤ CG * 2 ^ a * P := fun ζ hζ =>
    (hCG _ (pt ζ hζ).2.1).1.trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (inv_rpow_le_of_half ha hy (pt ζ hζ).1) hCG0)
  have gb : ∀ ζ ∈ D.boundary, ‖b ζ‖ ≤ B' := fun ζ hζ => (hb ζ hζ).trans (le_max_left _ _)
  constructor
  · refine (norm_integral_le_of_norm_le_const (C := K₁ * P) ?_).trans ?_
    · filter_upwards [D.ae_mem_boundary] with ζ hζ
      obtain ⟨hr, hr1, -⟩ := pt ζ hζ
      have hx0 : 𝔢 ζ - Y ≠ 0 := ne_zero_of_euclideanNorm hr1 one_pos
      have k1 := norm_outKernel_le (k := k) s hc hx0
      have g2 : ‖helmRadialOutDeriv (n + 1 + n) k (euclideanNorm (𝔢 ζ - Y))‖ ≤ CD * 2 ^ a * P :=
        (hCD _ hr1).trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (inv_rpow_le_of_half ha hy hr) hCD0)
      have g1 := gG ζ hζ
      have g3 := gb ζ hζ
      refine (norm_mul_le _ _).trans ?_
      calc _ ≤ σₕ⁻¹ * (CD * 2 ^ a * P * c₀ + |k| * (CG * 2 ^ a * P) * ‖(1 : 𝔄)‖) * B' := by
            gcongr; exact k1.trans (by gcongr)
        _ = K₁ * P := by simp only [K₁]; ring
    · calc K₁ * P * m ≤ max K₁ K₂ * P * m := by gcongr; exact le_max_left _ _
        _ = max K₁ K₂ * m * P := by ring
  · rw [← ContinuousLinearMap.mul_apply' (𝕜 := ℂ),
      ← ((ContinuousLinearMap.mul ℂ 𝔄) _).integral_comp_comm (hint Y hY)]
    simp only [ContinuousLinearMap.mul_apply']
    refine (norm_integral_le_of_norm_le_const (C := K₂ * P * y⁻¹) ?_).trans ?_
    · filter_upwards [D.ae_mem_boundary] with ζ hζ
      obtain ⟨hr, hr1, hX⟩ := pt ζ hζ
      have hx0 : 𝔢 ζ - Y ≠ 0 := ne_zero_of_euclideanNorm hr1 one_pos
      have hW0 : dirOf n Y ≠ 0 := ne_zero_of_euclideanNorm (euclideanNorm_dirOf hY0).ge one_pos
      have k2 := norm_rad_mul_outKernel_le (k := k) s hc₀ hc hx0 hW0 (euclideanNorm_dirOf hY0)
      have g4 : ‖helmRadialOutDeriv (n + 1 + n) k (euclideanNorm (𝔢 ζ - Y)) - (k : ℂ) *
          Complex.I * helmRadialOut (n + 1 + n) k (euclideanNorm (𝔢 ζ - Y))‖ ≤
          CG * 2 ^ (a + 1) * (P * y⁻¹) := by
        refine (hCG _ hr1).2.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((inv_rpow_le_of_half (by positivity) hy hr).trans
          (le_of_eq ?_)) hCG0
        rw [Real.rpow_add_one hy.ne', mul_inv]
      have g5 : euclideanNorm (dirOf n (𝔢 ζ - Y) + dirOf n Y) ≤ 2 * M / y := by
        have := euclideanNorm_dirOf_sub_le (n := n) (𝔢 ζ - Y) (neg_ne_zero.2 hY0)
        rw [dirOf_neg, sub_neg_eq_add, sub_neg_eq_add, sub_add_cancel, euclideanNorm_neg'] at this
        exact this.trans (by gcongr)
      have g1 := gG ζ hζ
      have g3 := gb ζ hζ
      rw [← mul_assoc]
      refine (norm_mul_le _ _).trans ?_
      calc _ ≤ σₕ⁻¹ * (|k| * (CG * 2 ^ a * P) * ((‖(1 : 𝔄)‖ + c₀) * c₀) * (2 * M / y) +
            CG * 2 ^ (a + 1) * (P * y⁻¹) * ((‖(1 : 𝔄)‖ + c₀) * c₀)) * B' := by
            gcongr; exact k2.trans (by gcongr)
        _ = K₂ * P * y⁻¹ := by simp only [K₂]; field_simp
    · calc K₂ * P * y⁻¹ * m ≤ max K₁ K₂ * P * y⁻¹ * m := by gcongr; exact le_max_right _ _
        _ = max K₁ K₂ * m * P * y⁻¹ := by ring

/-- **[ABBDeSS12b], the exterior Cauchy integrals are radiating**: for data continuous on `∂Γ`,
`C^K_Γ[G₁₂]` satisfies the radiation condition (`IsHelmRadiating`), any smooth domain,
`k ≠ 0`. -/
theorem isHelmRadiating_helmMatrixCauchyOut (hk : k ≠ 0) (D : SmoothDomain (n + 1 + n + 1))
    {S : Set 𝔼} {ū₁ ū₂ : 𝔼 → 𝔸} (hc₁ : CCont S ū₁) (hc₂ : CCont S ū₂)
    (hS : ∀ ζ ∈ D.boundary, 𝔢 ζ ∈ S) :
    IsHelmRadiating n
      (fun Y => (helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).1)
      (fun Y => (helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y).2) := by
  obtain ⟨M₀, hM₀⟩ := D.isCompact_boundary.isBounded.subset_closedBall (0 : 𝔼₂)
  set M := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ ζ ∈ D.boundary, ‖ζ‖ ≤ M := fun ζ hζ => by
    have := hM₀ hζ
    rw [mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hT : ∀ Y : 𝔼, 2 * M + 2 ≤ euclideanNorm Y → ∀ ζ ∈ D.boundary, 𝔢 ζ ∈ S ∧ 𝔢 ζ ≠ Y :=
    fun Y hY ζ hζ => ⟨hS ζ hζ, fun h => by
      have := hM ζ hζ
      rw [← h, euclideanNorm_eq_norm, ContinuousLinearEquiv.symm_apply_apply] at hY
      linarith⟩
  have hcont : ∀ s : 𝕊, ∀ {ū : 𝔼 → 𝔸}, CCont S ū →
      ContinuousOn (fun ζ => spinVec n s (𝔢 (D.normal ζ)) * 𝔮 (ū (𝔢 ζ))) D.boundary :=
    fun s ū hū => by
      have hL := (LinearMap.toContinuousLinearMap (spinVecL (n := n) s)).continuous
      refine ContinuousOn.mul ?_ ?_
      · exact hL.comp_continuousOn ((𝔢).continuous.comp_continuousOn
          (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx))
      · exact (hū.continuousOn_equiv).comp (𝔢).continuous.continuousOn fun ζ hζ => hS ζ hζ
  obtain ⟨B₁, hB₁⟩ := D.isCompact_boundary.exists_bound_of_continuousOn (hcont 1 (hc₁.sub hc₂))
  obtain ⟨B₂, hB₂⟩ := D.isCompact_boundary.exists_bound_of_continuousOn
    (hcont (sJSpin n) (hc₁.add hc₂))
  have hdiag := fun Y hY => equiv_helmMatrixCauchyOut_diag (k := k) hk D hc₁ hc₂ (hT Y hY)
  obtain ⟨C₁, hC₁⟩ := exists_part_le (k := k) hk 1 D hM0 (b := fun ζ => spinVec n 1
    (𝔢 (D.normal ζ)) * 𝔮 (ū₁ (𝔢 ζ) - ū₂ (𝔢 ζ))) (fun ζ hζ => hB₁ ζ hζ) hM
    (fun Y hY => (hdiag Y hY).2.2.1)
  obtain ⟨C₂, hC₂⟩ := exists_part_le (k := k) hk (sJSpin n) D hM0 (b := fun ζ => spinVec n
    (sJSpin n) (𝔢 (D.normal ζ)) * 𝔮 (ū₁ (𝔢 ζ) + ū₂ (𝔢 ζ))) (fun ζ hζ => hB₂ ζ hζ) hM
    (fun Y hY => (hdiag Y hY).2.2.2)
  have hc := norm_nonneg (hermConst n)
  refine ⟨⟨‖hermConst n‖ * (C₁ + C₂), 2 * M + 2, fun Y hY => ?_⟩, fun ε hε => ?_⟩
  · obtain ⟨e₁, e₂, -, -⟩ := hdiag Y hY
    refine (norm_add_norm_le _ _).trans ?_
    rw [← map_sub, ← map_add, e₁, e₂, norm_smul, norm_smul]
    have := (hC₁ Y hY).1
    have := (hC₂ Y hY).1
    calc _ ≤ ‖hermConst n‖ * (C₁ * (euclideanNorm Y ^ (𝒩 / 2))⁻¹) +
          ‖hermConst n‖ * (C₂ * (euclideanNorm Y ^ (𝒩 / 2))⁻¹) := by gcongr
      _ = _ := by ring
  · refine ⟨max (2 * M + 2) (‖hermConst n‖ * (|C₁| + |C₂|) / ε + 1), fun Y hY => ?_⟩
    have hY1 := le_trans (le_max_left _ _) hY
    have hY2 := le_trans (le_max_right _ _) hY
    obtain ⟨e₁, e₂, -, -⟩ := hdiag Y hY1
    set y := euclideanNorm Y
    have hy : 0 < y := by linarith
    have hP : 0 ≤ (y ^ (𝒩 / 2))⁻¹ := by positivity
    rw [e₁, e₂, mul_smul_comm, mul_smul_comm, norm_smul, norm_smul]
    have h1 := (hC₁ Y hY1).2
    have h2 := (hC₂ Y hY1).2
    have hy' : ‖hermConst n‖ * (|C₁| + |C₂|) * y⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ hy]
      have := (div_le_iff₀ hε).1 (show ‖hermConst n‖ * (|C₁| + |C₂|) / ε ≤ y by linarith)
      linarith
    calc _ ≤ ‖hermConst n‖ * (C₁ * (y ^ (𝒩 / 2))⁻¹ * y⁻¹) +
          ‖hermConst n‖ * (C₂ * (y ^ (𝒩 / 2))⁻¹ * y⁻¹) := by gcongr
      _ ≤ ‖hermConst n‖ * (|C₁| * (y ^ (𝒩 / 2))⁻¹ * y⁻¹) +
          ‖hermConst n‖ * (|C₂| * (y ^ (𝒩 / 2))⁻¹ * y⁻¹) := by
          gcongr <;> exact le_abs_self _
      _ = ‖hermConst n‖ * (|C₁| + |C₂|) * y⁻¹ * (y ^ (𝒩 / 2))⁻¹ := by ring
      _ ≤ ε * (y ^ (𝒩 / 2))⁻¹ := by gcongr

end CauchyRadiating

end CliffordAnalysis
