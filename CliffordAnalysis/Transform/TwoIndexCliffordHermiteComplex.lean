/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.DiracWeylShift
public import CliffordAnalysis.Transform.LiftedCliffordHermite

/-!
# `H_{k,0}(x, t) = H_k(x − it)` and the complex Dirac operator

[BDeSDeSS08, §§3, 6]: the two-index Clifford–Hermite polynomials with `ℓ = 0` are the radial Clifford–Hermite
polynomials of the complex vector variable `z^c = x − it`, and the derivatives of the Gabor weight are those of
`exp((z^c)²/2)` under the complex Dirac operator `∂_{z^c} = ½(∂_x + i∂_t)`.

* `cliffordComplexVecEval m p z` — a real polynomial `p` evaluated at `z ∈ ℂ_m`, `∑ pⱼ zʲ`;
* `polynomial_eq_of_forall_aeval_ι` — a real polynomial in the vector variable is determined by its values on
  `ℝᵐ`, `m ≥ 1`; so the lifted polynomials `H*_{s,0}` are `H_s` coefficientwise (`liftedHermiteVector_zero_eq`);
* `twoIndexHermite_zero_right_eq` — **`H_{k,0}(x, t) = H_k(x − it)`**, from the creation operator
  `x − it − ∂` being the shifted `x − ∂` of `DiracWeylSystem.shift` and the fundamental formulae on the constant `1`;
* `hasDerivAt_twoIndexHermite_zero_snd` — `∂_{tⱼ} H_{k,0} = −i ∂_{xⱼ} H_{k,0}`, whence
  `diracC_gaborSq_smul_snd`: `∂_t = −i∂_x` on `exp((z^c)²/2) H_{k,0}`;
* `complexDiracC`, `iterate_diracC_gaborWeight_eq_complexDiracC` — **`∂_xᵏ e^φ = ∂_{z^c}ᵏ[exp((z^c)²/2)] e^{−|t|²/2}`**;
* `exists_gaborWeight_ckExtension` — the CK extension `F*` of the Gabor weight through its real and imaginary parts,
  `F* = ∑ₖ x₀ᵏ/k! H_{k,0}(x, t) e^φ = ∑ₖ x₀ᵏ/k! H_k(z^c) e^φ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "𝔖" => smoothDiracWeylC m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Real polynomials in the vector variable -/

/-- A real polynomial in the vector variable is determined by its values on `ℝᵐ`, `m ≥ 1`. -/
theorem polynomial_eq_of_forall_aeval_ι (hm : 0 < m) {p q : ℝ[X]}
    (h : ∀ x : EuclideanPoint m, aeval (ιₘ x) p = aeval (ιₘ x) q) : p = q := by
  set e₀ : EuclideanPoint m := Pi.single ⟨0, hm⟩ 1
  have he : ιₘ e₀ * ιₘ e₀ = -1 := by
    rw [ι_mul_ι_self]
    have : euclideanNormSq e₀ = 1 := by simp [e₀, euclideanNormSq, Pi.single_apply]
    rw [this, neg_smul, one_smul]
  set φ : ℂ →ₐ[ℝ] EuclideanCliffordAlgebra m := Complex.lift ⟨ιₘ e₀, he⟩
  have : Nontrivial (EuclideanCliffordAlgebra m) := ⟨⟨1, 0, CliffordAnalysis.euclideanClifford_one_ne_zero⟩⟩
  have hφ : Function.Injective φ := (φ : ℂ →+* EuclideanCliffordAlgebra m).injective
  have hval : ∀ s : ℝ, φ ((s : ℂ) * Complex.I) = ιₘ (s • e₀) := fun s => by
    have h1 : φ (s : ℂ) = algebraMap ℝ _ s := φ.commutes s
    have h2 : φ Complex.I = ιₘ e₀ := by simp [φ]
    rw [map_mul, h1, h2, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
  have hs : ∀ s : ℝ, aeval ((s : ℂ) * Complex.I) p = aeval ((s : ℂ) * Complex.I) q := fun s => by
    apply hφ
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, hval, h]
  have hmap : p.map (algebraMap ℝ ℂ) = q.map (algebraMap ℝ ℂ) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.infinite_of_injective_forall_mem (f := fun s : ℝ => (s : ℂ) * Complex.I) ?_ fun s => ?_
    · intro a b hab
      simpa using hab
    · simp only [Set.mem_ofPred_eq, eval_map_algebraMap]
      exact hs s
  exact Polynomial.map_injective _ (algebraMap ℝ ℂ).injective hmap

/-- `H*_{s,0} = H_s` coefficientwise: `liftedHermiteVector m 0 s = hermiteRadial m s`, `m ≥ 1`. -/
theorem liftedHermiteVector_zero_eq (hm : 0 < m) (s : ℕ) :
    liftedHermiteVector ((m : ℝ) + 2 * (0 : ℕ)) 0 s = hermiteRadial (m + 2 * 0) s :=
  polynomial_eq_of_forall_aeval_ι hm fun x => liftedCliffordHermite_zero_zero s x

/-! ## The complex vector variable -/

variable (m) in
/-- **A real polynomial at a complex vector** `p(z) = ∑ pⱼ zʲ`, `z ∈ ℂ_m`, the powers by `cliffordCoordMul`. -/
def cliffordComplexVecEval (p : ℝ[X]) (z : V) : V :=
  ∑ i ∈ Finset.range (p.natDegree + 1), ((p.coeff i : ℝ) : ℂ) • (cliffordCoordMul z)^[i] (cliffordC m 1)

variable (m) in
/-- The Dirac–Weyl system with the coordinates shifted by `itⱼ`: its position vector is `x − it`. -/
def complexShiftC (t : E) : DiracWeylSystem (Module.End ℂ (cliffordSmoothFun m)) m :=
  (𝔖).shift fun j => Complex.I * ((t j : ℝ) : ℂ)

theorem complexShiftC_pos (t : E) : (complexShiftC m t).pos = (𝔖).pos - Complex.I • smoothVecMulC m t := by
  rw [complexShiftC, DiracWeylSystem.shift_pos, smoothVecMulC, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]

/-- The creation operator is the shifted `x − ∂`: `x − it − ∂`. -/
theorem twoIndexCreation_eq_complexShiftC (t : E) :
    twoIndexCreation m t = (complexShiftC m t).pos - (complexShiftC m t).dirac := by
  rw [twoIndexCreation, complexShiftC_pos, complexShiftC, DiracWeylSystem.shift_dirac]

theorem complexShiftC_D_smul_smoothOneC (t : E) (j : Fin m) : (complexShiftC m t).D j • smoothOneC m = 0 := by
  rw [Module.End.smul_def]
  refine cliffordSmoothFun.ext fun ξ => ?_
  change smoothDerivOpC j (smoothOneC m) ξ = 0
  rw [smoothDerivOpC_apply]
  change fderiv ℝ (fun _ : E => cliffordC m 1) ξ _ = 0
  rw [fderiv_const_apply, zero_apply]

/-- `((x − it)ⁿ 1)(x) = (x − it)ⁿ` in `ℂ_m`. -/
theorem complexShiftC_pos_pow_smul_apply (t : E) (n : ℕ) (x : E) :
    (((complexShiftC m t).pos ^ n) • smoothOneC m) x =
      (cliffordCoordMul (cliffordVecCL m x - Complex.I • cliffordVecCL m t))^[n] (cliffordC m 1) := by
  induction n with
  | zero => rw [pow_zero, one_smul, smoothOneC_apply, Function.iterate_zero_apply]
  | succ n ih =>
    rw [pow_succ', mul_smul, Function.iterate_succ_apply', ← ih, Module.End.smul_def, complexShiftC_pos,
      LinearMap.sub_apply, LinearMap.smul_apply, cliffordSmoothFun.sub_apply, cliffordSmoothFun.smul_apply,
      smoothDiracWeylC_pos_apply', smoothVecMulC_apply, cliffordCoordMul_sub_left, cliffordCoordMul_smul_left]

/-- **`∂ (x − it)ⁿ = −Bₙ (x − it)ⁿ⁻¹`** on the constant `1`, `B_{2j} = 2j`, `B_{2j+1} = 2j + m`. -/
theorem complexShiftC_dirac_pos_pow (t : E) (n : ℕ) :
    (complexShiftC m t).dirac • (((complexShiftC m t).pos ^ n) • smoothOneC m) =
      -(((vectorDiracConstant ((m : ℝ) + 2 * (0 : ℕ)) n : ℝ) : ℂ) •
        (((complexShiftC m t).pos ^ (n - 1)) • smoothOneC m)) := by
  have hv := complexShiftC_D_smul_smoothOneC (m := m) t
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases j with _ | i
    · rw [mul_zero, pow_zero, one_smul, DiracWeylSystem.dirac_smul_of_D _ hv, vectorDiracConstant_zero,
        Complex.ofReal_zero, zero_smul, neg_zero]
    · rw [show 2 * (i + 1) = 2 * i + 2 by ring, (DiracWeylSystem.dirac_smul_pos_pow_fundamental _ hv i).2,
        show 2 * i + 2 - 1 = 2 * i + 1 by omega, show 2 * i + 2 = 2 * (i + 1) by ring, vectorDiracConstant_even,
        ← Nat.cast_smul_eq_nsmul ℂ]
      push_cast; ring_nf
  · rw [(DiracWeylSystem.dirac_smul_pos_pow_fundamental _ hv j).1, show 2 * j + 1 - 1 = 2 * j by omega,
      vectorDiracConstant_odd, ← Nat.cast_smul_eq_nsmul ℂ]
    push_cast; ring_nf

/-- The real polynomial `p` at the operator `x − it`, applied to `1`. -/
theorem complexShiftC_aeval_sub_dirac (t : E) (p : ℝ[X]) :
    ((complexShiftC m t).pos - (complexShiftC m t).dirac) •
        (aeval (complexShiftC m t).pos (p.map (algebraMap ℝ ℂ)) • smoothOneC m) =
      aeval (complexShiftC m t).pos ((X * p - vectorDirac ((m : ℝ) + 2 * (0 : ℕ)) p).map (algebraMap ℝ ℂ)) •
        smoothOneC m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, add_smul, smul_add, hp, hq, mul_add, vectorDirac_add, add_sub_add_comm,
      Polynomial.map_add, map_add, add_smul]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, vectorDirac_C_mul_X_pow_eq]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_sub, map_C, map_X,
      map_mul, map_pow, map_neg, map_sub, aeval_C, aeval_X, mul_smul,
      Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    have hsub : ∀ (A B : Module.End ℂ (cliffordSmoothFun m)) (g : cliffordSmoothFun m),
        (A - B) • g = A • g - B • g := fun A B g => LinearMap.sub_apply A B g
    have hneg : ∀ (A : Module.End ℂ (cliffordSmoothFun m)) (g : cliffordSmoothFun m),
        (-A) • g = -(A • g) := fun A g => LinearMap.neg_apply A g
    have hr : ∀ (r : ℝ) (A : Module.End ℂ (cliffordSmoothFun m)) (g : cliffordSmoothFun m),
        (r • A) • g = (r : ℂ) • (A • g) := fun r A g => by
      rw [Module.End.smul_def, Module.End.smul_def, LinearMap.smul_apply]
      exact (Complex.coe_smul r (A g)).symm
    have hc : ∀ (A : Module.End ℂ (cliffordSmoothFun m)) (g : cliffordSmoothFun m) (z : ℂ),
        A • (z • g) = z • (A • g) := fun A g z => by
      rw [Module.End.smul_def, Module.End.smul_def, map_smul]
    rw [hsub, hsub, hneg]
    simp only [mul_smul, hr, one_smul]
    rw [← Complex.coe_smul c ((complexShiftC m t).pos ^ n • smoothOneC m), hc, hc, complexShiftC_dirac_pos_pow, ← mul_smul, ← pow_succ',
      smul_neg]

/-- `H_{k,0}(·, t) = H_k(x − it) 1` as operators: `(x − it − ∂)ᵏ 1 = L_k(x − it) 1`. -/
theorem twoIndexHermiteSmooth_zero_right (k : ℕ) (t : E) :
    twoIndexHermiteSmooth m k 0 t = aeval (complexShiftC m t).pos
      ((liftedHermiteVector ((m : ℝ) + 2 * (0 : ℕ)) 0 k).map (algebraMap ℝ ℂ)) • smoothOneC m := by
  induction k with
  | zero =>
    rw [twoIndexHermiteSmooth, pow_zero, pow_zero, pow_zero, one_smul, one_apply_eq_self, one_apply_eq_self,
      liftedHermiteVector_zero, pow_zero, Polynomial.map_one, map_one, one_smul]
  | succ k ih =>
    rw [twoIndexHermiteSmooth, pow_succ', mul_apply_eq_comp, ← twoIndexHermiteSmooth, ih,
      twoIndexCreation_eq_complexShiftC, ← Module.End.smul_def, complexShiftC_aeval_sub_dirac,
      liftedHermiteVector_succ]

/-- Evaluating `p(x − it) 1` at `x`. -/
theorem aeval_complexShiftC_smul_apply (t : E) (p : ℝ[X]) (x : E) :
    (aeval (complexShiftC m t).pos (p.map (algebraMap ℝ ℂ)) • smoothOneC m) x =
      cliffordComplexVecEval m p (cliffordVecCL m x - Complex.I • cliffordVecCL m t) := by
  rw [aeval_eq_sum_range, Finset.sum_smul, cliffordSmoothFun.sum_apply, cliffordComplexVecEval,
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_assoc, cliffordSmoothFun.smul_apply, complexShiftC_pos_pow_smul_apply, coeff_map]
  rfl

/-- At a real vector, `p(x)` in `ℂ_m` is the real evaluation. -/
theorem cliffordComplexVecEval_cliffordVecCL (p : ℝ[X]) (x : E) :
    cliffordComplexVecEval m p (cliffordVecCL m x) = cliffordC m (aeval (ιₘ (WithLp.ofLp x)) p) := by
  have hit : ∀ i, (cliffordCoordMul (cliffordVecCL m x))^[i] (cliffordC m 1) = cliffordC m (ιₘ (WithLp.ofLp x) ^ i) :=
    fun i => by
      induction i with
      | zero => rw [Function.iterate_zero_apply, pow_zero]
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih, cliffordVecCL_apply, euclideanVec, cliffordCoordMul_cliffordC, pow_succ']
  rw [cliffordComplexVecEval, aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hit, map_smul, Complex.coe_smul]

/-- **[BDeSDeSS08, §6]**: `H_{k,0}(x, t) = H_k(x − it)`, the radial Clifford–Hermite polynomial `H_k` at the complex
vector `z^c = x − it` of `ℂ_m`, `m ≥ 1`. -/
theorem twoIndexHermite_zero_right_eq (hm : 0 < m) (k : ℕ) (x t : E) :
    twoIndexHermite m k 0 x t =
      cliffordComplexVecEval m (hermiteRadial (m + 2 * 0) k) (cliffordVecCL m x - Complex.I • cliffordVecCL m t) := by
  rw [twoIndexHermite, twoIndexHermiteSmooth_zero_right, aeval_complexShiftC_smul_apply, liftedHermiteVector_zero_eq hm]

/-! ## The complex Dirac operator `∂_{z^c} = ½(∂_x + i∂_t)` -/

theorem ring_D_mul_sub {R : Type*} [Ring R] {P Q D G : R} (h1 : D * P = P * D + G) (h2 : D * Q = Q * D) :
    D * (P - Q) = (P - Q) * D + G := by
  rw [mul_sub, sub_mul, h1, h2]; abel

theorem ring_deriv_seq {R : Type*} [Ring R] [Algebra ℂ R] {A D G : R} (h : D * A = A * D + G) (d : ℕ → R)
    (h0 : d 0 = 0) (hs : ∀ k, d (k + 1) = (-Complex.I) • (G * A ^ k) + A * d k) :
    ∀ k, d k = (-Complex.I) • (D * A ^ k - A ^ k * D) := by
  intro k
  induction k with
  | zero => rw [h0, pow_zero, mul_one, one_mul, sub_self, smul_zero]
  | succ k ih =>
    rw [hs, ih, mul_smul_comm, ← smul_add, pow_succ', ← mul_assoc, h, add_mul, mul_sub, mul_assoc, mul_assoc]
    congr 1; abel

/-- `𝔇ⱼ = −i[∂ⱼ, (x − it − ∂)ᵏ]`: the `tⱼ`-derivative of the creation powers. -/
theorem twoIndexDeriv_eq (t : E) (j : Fin m) (k : ℕ) :
    twoIndexDeriv m t j k = (-Complex.I) • ((𝔖).D j * twoIndexCreation m t ^ k -
      twoIndexCreation m t ^ k * (𝔖).D j) := by
  have hA : (𝔖).D j * twoIndexCreation m t = twoIndexCreation m t * (𝔖).D j + (𝔖).G j := by
    rw [twoIndexCreation_eq_complexShiftC]
    exact ring_D_mul_sub (R := Module.End ℂ (cliffordSmoothFun m)) ((complexShiftC m t).D_mul_pos j)
      ((complexShiftC m t).D_mul_dirac j)
  exact ring_deriv_seq (R := Module.End ℂ (cliffordSmoothFun m)) hA (twoIndexDeriv m t j) rfl (fun _ => rfl) k

/-- `exp((x − it)²/2)`, `(x − it)² = −|x|² + |t|² + 2i⟨x, t⟩`. -/
def gaborSq (x t : E) : ℂ := Complex.exp ((((-‖x‖ ^ 2 + ‖t‖ ^ 2 : ℝ) : ℂ) + 2 * ⟪x, t⟫ * Complex.I) / 2)

theorem gaborWeight_eq_gaborSq (x t : E) : gaborWeight x t = gaborSq x t * (Real.exp (-‖t‖ ^ 2 / 2) : ℂ) :=
  gaborWeight_eq_exp_sq x t

theorem hasDerivAt_quadratic (A B C : ℂ) : HasDerivAt (fun s : ℝ => A + B * (s : ℂ) + C * (s : ℂ) ^ 2) B 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h := ((h1.const_mul B).const_add A).add ((h1.pow 2).const_mul C)
  convert h using 1
  simp

theorem norm_add_smul_unitVec_sq (x : E) (j : Fin m) (s : ℝ) :
    ‖x + s • unitVec j‖ ^ 2 = ‖x‖ ^ 2 + 2 * s * x j + s ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, unitVec, EuclideanSpace.inner_single_right]
  simp [Real.norm_eq_abs, sq_abs]; ring

theorem inner_add_smul_unitVec (x t : E) (j : Fin m) (s : ℝ) : ⟪x + s • unitVec j, t⟫ = ⟪x, t⟫ + s * t j := by
  rw [inner_add_left, real_inner_smul_left, unitVec, EuclideanSpace.inner_single_left]; simp

/-- `∂_{xⱼ} exp((x − it)²/2) = exp((x − it)²/2)(−xⱼ + itⱼ)`. -/
theorem hasDerivAt_gaborSq_fst (x t : E) (j : Fin m) :
    HasDerivAt (fun s : ℝ => gaborSq (x + s • unitVec j) t) (gaborSq x t * (-(x j : ℂ) + Complex.I * t j)) 0 := by
  have h := (hasDerivAt_quadratic (((-‖x‖ ^ 2 + ‖t‖ ^ 2 : ℝ) : ℂ) / 2 + ⟪x, t⟫ * Complex.I)
    (-(x j : ℂ) + Complex.I * t j) (-1 / 2)).cexp
  convert h using 1
  · funext s
    rw [gaborSq, norm_add_smul_unitVec_sq, inner_add_smul_unitVec]
    congr 1; push_cast; ring
  · rw [gaborSq]; congr 2; push_cast; ring

/-- `∂_{tⱼ} exp((x − it)²/2) = exp((x − it)²/2)(tⱼ + ixⱼ)`. -/
theorem hasDerivAt_gaborSq_snd (x t : E) (j : Fin m) :
    HasDerivAt (fun s : ℝ => gaborSq x (t + s • unitVec j)) (gaborSq x t * ((t j : ℂ) + Complex.I * x j)) 0 := by
  have h := (hasDerivAt_quadratic (((-‖x‖ ^ 2 + ‖t‖ ^ 2 : ℝ) : ℂ) / 2 + ⟪x, t⟫ * Complex.I)
    ((t j : ℂ) + Complex.I * x j) (1 / 2)).cexp
  convert h using 1
  · funext s
    rw [gaborSq, norm_add_smul_unitVec_sq, inner_add_right, real_inner_smul_right, unitVec,
      EuclideanSpace.inner_single_right]
    simp only [one_mul, starRingEnd_apply, star_trivial]
    congr 1; push_cast; ring
  · rw [gaborSq]; congr 2; push_cast; ring

theorem differentiable_gaborSq_fst (t : E) : Differentiable ℝ fun y : E => gaborSq y t := by
  have hr : Differentiable ℝ (fun y : E => (((-‖y‖ ^ 2 + ‖t‖ ^ 2 : ℝ)) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp (((differentiable_id.norm_sq ℝ).neg).add_const _)
  have hi : Differentiable ℝ (fun y : E => ((⟪y, t⟫ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp (differentiable_id.inner ℝ (differentiable_const t))
  unfold gaborSq; fun_prop

theorem differentiable_gaborSq_snd (x : E) : Differentiable ℝ fun s : E => gaborSq x s := by
  have hr : Differentiable ℝ (fun s : E => (((-‖x‖ ^ 2 + ‖s‖ ^ 2 : ℝ)) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp ((differentiable_id.norm_sq ℝ).const_add _)
  have hi : Differentiable ℝ (fun s : E => ((⟪x, s⟫ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp ((differentiable_const x).inner ℝ differentiable_id)
  unfold gaborSq; fun_prop

/-- The derivative along a line computes `fderiv`. -/
theorem fderiv_apply_eq_of_hasDerivAt_lineC {f : E → V} {x v : E} {d : V} (hf : DifferentiableAt ℝ f x)
    (h : HasDerivAt (fun s : ℝ => f (x + s • v)) d 0) : fderiv ℝ f x v = d := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique h

theorem hasDerivAt_twoIndexHermite_zero_fst (k : ℕ) (x t : E) (j : Fin m) :
    HasDerivAt (fun s : ℝ => twoIndexHermite m k 0 (x + s • unitVec j) t)
      (((𝔖).D j (twoIndexHermiteSmooth m k 0 t)) x) 0 := by
  have hline : HasDerivAt (fun s : ℝ => x + s • unitVec j) (unitVec j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVec j)).const_add x
  exact (cliffordSmoothFun.hasFDerivAt (twoIndexHermiteSmooth m k 0 t) x).comp_hasDerivAt_of_eq (0 : ℝ) hline
    (by simp)

/-- **`∂_{tⱼ} H_{k,0} = −i ∂_{xⱼ} H_{k,0}`**: `H_{k,0}` is a function of `x − it`. -/
theorem hasDerivAt_twoIndexHermite_zero_snd (k : ℕ) (x t : E) (j : Fin m) :
    HasDerivAt (fun s : ℝ => twoIndexHermite m k 0 x (t + s • unitVec j))
      ((-Complex.I) • ((𝔖).D j (twoIndexHermiteSmooth m k 0 t)) x) 0 := by
  have h := hasDerivAt_apply_twoIndexCreation_pow ((-Complex.I) ^ 0 • ((𝔖).pos ^ 0) (smoothOneC m)) x t j k 1
  have hD : (𝔖).D j (smoothOneC m) = 0 := by
    have := complexShiftC_D_smul_smoothOneC (m := m) t j
    rwa [Module.End.smul_def] at this
  rw [twoIndexDeriv_eq] at h
  convert h using 1
  · funext s
    simp only [twoIndexHermite, twoIndexHermiteSmooth, pow_zero, one_smul, one_apply_eq_self]
  · simp only [twoIndexHermiteSmooth, pow_zero, one_smul, one_apply_eq_self, LinearMap.smul_apply,
      LinearMap.sub_apply, mul_apply_eq_comp, hD, map_zero, sub_zero, cliffordSmoothFun.smul_apply]

theorem hasDerivAt_gaborSq_smul_fst (a : ℂ) (k : ℕ) (x t : E) (j : Fin m) :
    HasDerivAt (fun s : ℝ => (a * gaborSq (x + s • unitVec j) t) • twoIndexHermite m k 0 (x + s • unitVec j) t)
      ((a * gaborSq x t) • ((𝔖).D j (twoIndexHermiteSmooth m k 0 t)) x +
        (a * (gaborSq x t * (-(x j : ℂ) + Complex.I * t j))) • twoIndexHermite m k 0 x t) 0 := by
  have h := ((hasDerivAt_gaborSq_fst x t j).const_mul a).smul (hasDerivAt_twoIndexHermite_zero_fst k x t j)
  convert h using 1
  simp

theorem hasDerivAt_gaborSq_smul_snd (a : ℂ) (k : ℕ) (x t : E) (j : Fin m) :
    HasDerivAt (fun s : ℝ => (a * gaborSq x (t + s • unitVec j)) • twoIndexHermite m k 0 x (t + s • unitVec j))
      ((a * gaborSq x t) • ((-Complex.I) • ((𝔖).D j (twoIndexHermiteSmooth m k 0 t)) x) +
        (a * (gaborSq x t * ((t j : ℂ) + Complex.I * x j))) • twoIndexHermite m k 0 x t) 0 := by
  have h := ((hasDerivAt_gaborSq_snd x t j).const_mul a).smul (hasDerivAt_twoIndexHermite_zero_snd k x t j)
  convert h using 1
  simp

/-- **The `t`-Dirac operator is `−i` times the `x`-Dirac operator** on `exp((x − it)²/2) H_{k,0}(x, t)`. -/
theorem diracC_gaborSq_smul_snd (a : ℂ) (k : ℕ) (x t : E) :
    diracC m (fun s => (a * gaborSq x s) • twoIndexHermite m k 0 x s) t =
      (-Complex.I) • diracC m (fun y => (a * gaborSq y t) • twoIndexHermite m k 0 y t) x := by
  have hx : DifferentiableAt ℝ (fun y => (a * gaborSq y t) • twoIndexHermite m k 0 y t) x :=
    (((differentiable_gaborSq_fst t) x).const_mul a).smul
      (cliffordSmoothFun.differentiable (twoIndexHermiteSmooth m k 0 t) x)
  have ht : DifferentiableAt ℝ (fun s => (a * gaborSq x s) • twoIndexHermite m k 0 x s) t :=
    (((differentiable_gaborSq_snd x) t).const_mul a).smul
      ((contDiff_of_mem_clifPolyFun (twoIndexHermite_mem_clifPolyFun_snd k 0 x)).differentiable (by simp) t)
  simp only [diracC, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_apply_eq_of_hasDerivAt_lineC ht (hasDerivAt_gaborSq_smul_snd a k x t j),
    fderiv_apply_eq_of_hasDerivAt_lineC hx (hasDerivAt_gaborSq_smul_fst a k x t j), ← map_smul]
  congr 1
  simp only [smul_add, smul_smul]
  congr 2
  · ring
  · linear_combination (a * gaborSq x t * ((WithLp.ofLp t) j : ℂ)) * Complex.I_sq

/-- `∂_x [exp((x − it)²/2) H_{k,0}] = −exp((x − it)²/2) H_{k+1,0}`. -/
theorem diracC_gaborSq_smul_fst (a : ℂ) (k : ℕ) (x t : E) :
    diracC m (fun y => (a * gaborSq y t) • twoIndexHermite m k 0 y t) x =
      -((a * gaborSq x t) • twoIndexHermite m (k + 1) 0 x t) := by
  set c : ℂ := a * (Real.exp (‖t‖ ^ 2 / 2) : ℂ)
  have hc : ∀ y, a * gaborSq y t = c * gaborWeight y t := fun y => by
    have he' : Real.exp (‖t‖ ^ 2 / 2) * Real.exp (-‖t‖ ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show ‖t‖ ^ 2 / 2 + -‖t‖ ^ 2 / 2 = 0 by ring, Real.exp_zero]
    have he : (Real.exp (‖t‖ ^ 2 / 2) : ℂ) * Real.exp (-‖t‖ ^ 2 / 2) = 1 := by exact_mod_cast he'
    rw [gaborWeight_eq_gaborSq]
    linear_combination (-(a * gaborSq y t)) * he
  have e : (fun y => (a * gaborSq y t) • twoIndexHermite m k 0 y t) =
      ⇑(c • planeWaveMulC m t (gaussianMulC m (twoIndexHermiteSmooth m k 0 t))) := by
    funext y
    rw [hc, cliffordSmoothFun.smul_apply, planeWaveMulC_gaussianMulC_apply, smul_smul]; rfl
  rw [e, ← smoothDiracWeylC_dirac_apply', map_smul]
  have h := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T (twoIndexHermiteSmooth m k 0 t))
    (smoothDiracWeylC_dirac_mul_planeWave_gaussian (m := m) t)
  simp only [mul_apply_eq_comp, LinearMap.neg_apply] at h
  rw [cliffordSmoothFun.smul_apply, h, cliffordSmoothFun.neg_apply, planeWaveMulC_gaussianMulC_apply, hc,
    smul_neg, smul_smul]
  simp only [twoIndexHermite, twoIndexHermiteSmooth, pow_succ', mul_apply_eq_comp]

variable (m) in
/-- **The complex Dirac operator** `∂_{z^c} = ½(∂_x + i∂_t)` [BDeSDeSS08, §3] on `ℂ_m`-valued functions of `(x, t)`, both
Dirac operators acting from the left. -/
def complexDiracC (F : E → E → V) : E → E → V := fun x t =>
  (1 / 2 : ℂ) • (diracC m (fun y => F y t) x + Complex.I • diracC m (fun s => F x s) t)

/-- `∂_{z^c}ᵏ exp((z^c)²/2) = (−1)ᵏ exp((z^c)²/2) H_{k,0}(x, t)`. -/
theorem iterate_complexDiracC_gaborSq (k : ℕ) :
    (complexDiracC m)^[k] (fun x t => gaborSq x t • cliffordC m 1) =
      fun x t => ((-1) ^ k * gaborSq x t) • twoIndexHermite m k 0 x t := by
  induction k with
  | zero =>
    funext x t
    rw [Function.iterate_zero_apply, twoIndexHermite_zero, pow_zero, pow_zero, one_mul, one_smul, pow_zero]
  | succ k ih =>
    funext x t
    rw [Function.iterate_succ_apply', ih, complexDiracC, diracC_gaborSq_smul_snd, smul_smul, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
      one_smul, ← two_smul ℂ, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, diracC_gaborSq_smul_fst,
      ← neg_smul, pow_succ]
    congr 1; ring

/-- **[BDeSDeSS08, §3]**: `∂_xᵏ [e^{i⟨x,t⟩ − |x|²/2}] = ∂_{z^c}ᵏ [exp((z^c)²/2)] e^{−|t|²/2}`. -/
theorem iterate_diracC_gaborWeight_eq_complexDiracC (k : ℕ) (x t : E) :
    (diracC m)^[k] (fun y => gaborWeight y t • cliffordC m 1) x =
      (Real.exp (-‖t‖ ^ 2 / 2) : ℂ) • (complexDiracC m)^[k] (fun y s => gaborSq y s • cliffordC m 1) x t := by
  have h := twoIndexHermite_rodrigues (m := m) k 0 x t
  simp only [pow_zero, one_smul, add_zero] at h
  rw [iterate_complexDiracC_gaborSq]
  dsimp only
  rw [h, smul_smul, smul_smul]
  conv_lhs => rw [← one_smul ℂ ((diracC m)^[k] (fun y => gaborWeight y t • cliffordC m 1) x)]
  congr 1
  have hg : gaborSq x t ≠ 0 := Complex.exp_ne_zero _
  have he : (Real.exp (-‖t‖ ^ 2 / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [gaborWeight_eq_gaborSq]
  field_simp
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-! ## The CK extension of the Gabor weight -/

variable (m) in
/-- The real and imaginary parts `e^{−|x|²/2} cos⟨x, t⟩`, `e^{−|x|²/2} sin⟨x, t⟩` of the Gabor weight. -/
def gaborPart (f : ℝ → ℝ) (t : E) (y : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (Real.exp (-euclideanNormSq y / 2) * f ⟪t, WithLp.toLp 2 y⟫) • (1 : EuclideanCliffordAlgebra m)

theorem analyticAt_gaborPart_profile {f : ℝ → ℝ} (hf : ∀ r, AnalyticAt ℝ f r) (t : E) (y : EuclideanPoint m) :
    AnalyticAt ℝ (fun y : EuclideanPoint m => Real.exp (-euclideanNormSq y / 2) * f ⟪t, WithLp.toLp 2 y⟫) y := by
  set L : EuclideanPoint m →L[ℝ] ℝ :=
    (innerSL ℝ t).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap
  have hL : ∀ y, L y = ⟪t, WithLp.toLp 2 y⟫ := fun y => rfl
  simp only [← hL]
  exact (analyticAt_exp_neg_half_euclideanNormSq y).mul ((hf _).comp (L.analyticAt y))

theorem hasMultiPowerSeriesAt_gaborPart {f : ℝ → ℝ} (hf : ∀ r, AnalyticAt ℝ f r) (t : E) (y : EuclideanPoint m) :
    HasMultiPowerSeriesAt (gaborPart m f t) y := by
  refine hasMultiPowerSeriesAt_of_analyticAt ?_
  simp only [gaborPart, map_smul]
  exact (analyticAt_gaborPart_profile hf t y).smul analyticAt_const

theorem cliffordSmooth_gaborPart {f : ℝ → ℝ} (hf : ∀ r, AnalyticAt ℝ f r) (t : E) :
    CliffordSmooth (gaborPart m f t) := by
  unfold CliffordSmooth
  simp only [gaborPart, map_smul]
  exact (AnalyticOnNhd.contDiff fun y _ => analyticAt_gaborPart_profile hf t y).smul contDiff_const

theorem cliffordCFun_gaborPart_cos_add (t y : E) :
    cliffordCFun (gaborPart m Real.cos t) y + Complex.I • cliffordCFun (gaborPart m Real.sin t) y =
      gaborWeight y t • cliffordC m 1 := by
  simp only [cliffordCFun, gaborPart, map_smul, WithLp.toLp_ofLp, ← Complex.coe_smul, smul_smul, ← add_smul]
  congr 1
  rw [gaborWeight, sub_eq_add_neg, Complex.exp_add, real_inner_comm, ← norm_sq_eq_euclideanNormSq_ofLp,
    Complex.exp_mul_I]
  push_cast
  rw [show -((‖y‖ : ℂ) ^ 2 / 2) = -(‖y‖ : ℂ) ^ 2 / 2 by ring]
  ring

/-- `∂ᵏ` of the Gabor weight from its real and imaginary parts. -/
theorem iterate_diracC_cliffordCFun_add {f₁ f₂ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (h₁ : CliffordSmooth f₁) (h₂ : CliffordSmooth f₂) (k : ℕ) :
    (diracC m)^[k] (fun y => cliffordCFun f₁ y + Complex.I • cliffordCFun f₂ y) =
      fun y => cliffordCFun (smoothDirac^[k] f₁) y + Complex.I • cliffordCFun (smoothDirac^[k] f₂) y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext y
    rw [diracC_add_smul (differentiableAt_cliffordCFun (CliffordAnalysis.cliffordSmooth_smoothDirac_iterate h₁ k) y)
      (differentiableAt_cliffordCFun (CliffordAnalysis.cliffordSmooth_smoothDirac_iterate h₂ k) y),
      diracC_cliffordCFun (CliffordAnalysis.cliffordSmooth_smoothDirac_iterate h₁ k),
      diracC_cliffordCFun (CliffordAnalysis.cliffordSmooth_smoothDirac_iterate h₂ k), Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem analyticAt_cos' (r : ℝ) : AnalyticAt ℝ Real.cos r := Real.analyticAt_cos

theorem analyticAt_sin' (r : ℝ) : AnalyticAt ℝ Real.sin r := Real.analyticAt_sin

/-- `(−∂)ᵏ` of the real and imaginary parts recombine to `e^{i⟨x,t⟩ − |x|²/2} H_{k,0}(x, t)`. -/
theorem iterate_neg_smoothDirac_gaborPart (k : ℕ) (x t : E) :
    cliffordC m ((fun g => -smoothDirac g)^[k] (gaborPart m Real.cos t) (WithLp.ofLp x)) +
        Complex.I • cliffordC m ((fun g => -smoothDirac g)^[k] (gaborPart m Real.sin t) (WithLp.ofLp x)) =
      gaborWeight x t • twoIndexHermite m k 0 x t := by
  have h1 := cliffordSmooth_gaborPart (m := m) analyticAt_cos' t
  have h2 := cliffordSmooth_gaborPart (m := m) analyticAt_sin' t
  have hG : (fun y => cliffordCFun (gaborPart m Real.cos t) y + Complex.I • cliffordCFun (gaborPart m Real.sin t) y) =
      fun y => gaborWeight y t • cliffordC m 1 := funext fun y => cliffordCFun_gaborPart_cos_add t y
  have hit := congrFun (iterate_diracC_cliffordCFun_add h1 h2 k) x
  rw [hG] at hit
  have h := twoIndexHermite_rodrigues (m := m) k 0 x t
  simp only [pow_zero, one_smul, add_zero] at h
  rw [iterate_neg_smoothDirac, iterate_neg_smoothDirac, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul,
    ← Complex.coe_smul, ← Complex.coe_smul, smul_comm Complex.I, ← smul_add]
  change ((((-1 : ℝ) ^ k : ℝ) : ℂ)) • (cliffordCFun (smoothDirac^[k] (gaborPart m Real.cos t)) x +
    Complex.I • cliffordCFun (smoothDirac^[k] (gaborPart m Real.sin t)) x) = _
  rw [← hit, h, smul_smul]
  congr 1
  have hg : gaborWeight x t ≠ 0 := gaborWeight_ne_zero x t
  push_cast
  field_simp

/-- **The CK extension of the Gabor weight** [BDeSDeSS08, §3], `t` a parameter: the real and imaginary parts
`e^{−|x|²/2} cos⟨x, t⟩`, `e^{−|x|²/2} sin⟨x, t⟩` have CK extensions `F₁`, `F₂` on `x₀`-normal neighbourhoods of
`ℝᵐ`, and `F* = F₁ + iF₂ = ∑ₖ x₀ᵏ/k! H_{k,0}(x, t) e^{i⟨x,t⟩ − |x|²/2}` near each `(0, x)`, `m ≥ 1`. -/
theorem exists_gaborWeight_ckExtension (hm : m ≠ 0) (t : E) :
    ∃ U₁ U₂, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U₁ ∧
      IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U₂ ∧
      ∃ F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
        SmoothCKMonogenicOnNhd F₁ U₁ ∧ SmoothCKMonogenicOnNhd F₂ U₂ ∧
        (∀ x : E, cliffordC m (F₁ (0, WithLp.ofLp x)) + Complex.I • cliffordC m (F₂ (0, WithLp.ofLp x)) =
          gaborWeight x t • cliffordC m 1) ∧
        ∀ x : E, ∃ r > 0, ∀ x₀ : ℝ, |x₀| < r →
          HasSum (fun k => ((x₀ ^ k / k.factorial : ℝ) : ℂ) • (gaborWeight x t • twoIndexHermite m k 0 x t))
            (cliffordC m (F₁ (x₀, WithLp.ofLp x)) + Complex.I • cliffordC m (F₂ (x₀, WithLp.ofLp x))) := by
  obtain ⟨U₁, hU₁, F₁, hF₁, hF₁0⟩ := exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hm isOpen_univ
    (fun y _ => hasMultiPowerSeriesAt_gaborPart (m := m) analyticAt_cos' t y)
  obtain ⟨U₂, hU₂, F₂, hF₂, hF₂0⟩ := exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hm isOpen_univ
    (fun y _ => hasMultiPowerSeriesAt_gaborPart (m := m) analyticAt_sin' t y)
  refine ⟨U₁, U₂, hU₁, hU₂, F₁, F₂, hF₁, hF₂, fun x => ?_, fun x => ?_⟩
  · rw [hF₁0 _ trivial, hF₂0 _ trivial]
    exact cliffordCFun_gaborPart_cos_add t x
  obtain ⟨r₁, hr₁, h₁⟩ := hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU₁.1 hF₁ isOpen_univ
    (fun y _ => hF₁0 y trivial) (Set.mem_univ (WithLp.ofLp x)) (hU₁.2.1 _ trivial)
  obtain ⟨r₂, hr₂, h₂⟩ := hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU₂.1 hF₂ isOpen_univ
    (fun y _ => hF₂0 y trivial) (Set.mem_univ (WithLp.ofLp x)) (hU₂.2.1 _ trivial)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x₀ hx₀ => ?_⟩
  have s₁ := (h₁ x₀ (lt_of_lt_of_le hx₀ (min_le_left _ _))).mapL (cliffordCoordsC m)
  have s₂ := (h₂ x₀ (lt_of_lt_of_le hx₀ (min_le_right _ _))).mapL (cliffordCoordsC m)
  simp only [map_smul, cliffordCoordsC_coords] at s₁ s₂
  convert s₁.add (s₂.const_smul Complex.I) using 1
  funext k
  rw [← iterate_neg_smoothDirac_gaborPart, smul_add, ← Complex.coe_smul, ← Complex.coe_smul, smul_comm Complex.I]

/-- **[BDeSDeSS08, §3]**: `F*(x₀, x) = ∑ₖ x₀ᵏ/k! H_k(z^c) e^{i⟨x,t⟩ − |x|²/2}`, `z^c = x − it`, `m ≥ 1`. -/
theorem hasSum_gaborWeight_ckExtension_complex (hm : 0 < m) (t : E) {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : E} {x₀ : ℝ}
    (h : HasSum (fun k => ((x₀ ^ k / k.factorial : ℝ) : ℂ) • (gaborWeight x t • twoIndexHermite m k 0 x t))
      (cliffordC m (F₁ (x₀, WithLp.ofLp x)) + Complex.I • cliffordC m (F₂ (x₀, WithLp.ofLp x)))) :
    HasSum (fun k => ((x₀ ^ k / k.factorial : ℝ) : ℂ) • (gaborWeight x t •
        cliffordComplexVecEval m (hermiteRadial (m + 2 * 0) k) (cliffordVecCL m x - Complex.I • cliffordVecCL m t)))
      (cliffordC m (F₁ (x₀, WithLp.ofLp x)) + Complex.I • cliffordC m (F₂ (x₀, WithLp.ofLp x))) := by
  simpa only [twoIndexHermite_zero_right_eq hm] using h

end CliffordAnalysis
