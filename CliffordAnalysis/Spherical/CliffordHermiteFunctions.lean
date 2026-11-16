/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.ComplexCliffordCoordinates
public import CliffordAnalysis.Scalar.HeckeFourier
public import CliffordAnalysis.Spherical.MonogenicKernel
public import ClassicalAnalysis.DiracWeylAlgebra
public import ClassicalAnalysis.Gaussian.GaussianSchwartz

/-!
# The generalized Clifford–Hermite functions and the operators `∂`, `x`, `Γ`, `𝓗`, `O₁`, `O₂`

On the `ℂ_m`-valued Schwartz functions `𝓢(ℝᵐ; ℂ_m)` (`CliffordSchwartz m`, `ℂ_m` in the monomial
coordinates of `Smooth/ComplexCliffordCoordinates.lean`), the directional derivatives `∂ⱼ`, the
multiplications by the coordinates `xⱼ` and the left multiplications by the generators `eⱼ` satisfy
the relations of `ClassicalAnalysis/DiracWeylAlgebra.lean` (`schwartzDiracWeyl`), and the unitary
Fourier transform `F[f](y) = (2π)^{−m/2} ∫ e^{−i⟨x, y⟩} f(x) dx` of
`ClassicalAnalysis/UnitaryFourier.lean` those of the Fourier transform there
(`schwartzDiracWeylFourier`).  So `∂`, `x`, `E`, `Γ`, `𝓗 = ½(−Δ + r² − m)`, `O₁ = ½(∂ − x)(∂ + x)`,
`O₂ = ½(∂ + x)(∂ − x)`, `𝓗^± = O_{1,2} − m/2` act on `𝓢(ℝᵐ; ℂ_m)` with every identity of that file.

The generalized Clifford–Hermite functions [Som88; DSS92, III.1.2]

`φ_{s,P}(x) = e^{−|x|²/2} H_{s,m,k}(√2 x) P(√2 x)`,

`P` an inner spherical monogenic of degree `k` (`homogeneousMonogenicSubmodule m k`) and
`H_{s,m,k}(x) P(x) = (x − ∂)ˢ P` the Clifford–Hermite polynomial of `Polynomial/CliffordHermite.lean`
(`cliffordHermite s P`), are built as Schwartz functions through `gaussPoly`,
`Q ↦ e^{−|x|²/2} Q(√2 x)` on Clifford polynomials (`cliffordHermiteFunction`,
`cliffordHermiteFunction_apply`):

* `pos_gaussPoly`, `dirac_add_pos_gaussPoly` — `x[e^{−|x|²/2} Q(√2 x)] = 2^{−1/2} e^{−|x|²/2} (xQ)(√2 x)`,
  `(∂ + x)[e^{−|x|²/2} Q(√2 x)] = √2 e^{−|x|²/2} (∂Q)(√2 x)`;
* `dirac_sub_pos_cliffordHermiteFunction`, `dirac_add_pos_cliffordHermiteFunction_succ` — **the
  creation and annihilation formulas** `(∂ − x)φ_s = −√2 φ_{s+1}`, `(∂ + x)φ_{s+1} = −√2 C(s + 1) φ_s`,
  `(∂ + x)φ_0 = 0`, with `C(s) = C_{s,m,k}` the constant of `Polynomial/PositionPowerDirac.lean`;
* `opOne_cliffordHermiteFunction`, `opTwo_cliffordHermiteFunction`,
  `oscillator_cliffordHermiteFunction`, `gamma_cliffordHermiteFunction`,
  `hPlus_cliffordHermiteFunction`, `hMinus_cliffordHermiteFunction` — `O₁φ_s = C(s)φ_s`,
  `O₂φ_s = C(s + 1)φ_s`, `𝓗φ_s = (s + k)φ_s`, `Γφ_s = −k φ_s` (`s` even), `(m − 1 + k)φ_s` (`s` odd),
  `𝓗^±φ_s = C^±φ_s`;
* `unitaryFourier_cliffordHermiteFunction` — **`F[φ_s] = (−i)^{s+k} φ_s`**, from the Hecke identity
  `F[e^{−|x|²/2} P] = (−i)ᵏ e^{−|y|²/2} P` (`Scalar/HeckeFourier.lean`) and `F(∂ − x) = −i(∂ − x)F`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open SchwartzMap LineDeriv Real
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-- **The `ℂ_m`-valued Schwartz functions** on `ℝᵐ`. -/
abbrev CliffordSchwartz (m : ℕ) := 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)

/-- The unit vector `eⱼ` of `ℝᵐ`. -/
abbrev unitVec (j : Fin m) : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1

theorem inner_unitVec (x : EuclideanSpace ℝ (Fin m)) (j : Fin m) : ⟪x, unitVec j⟫ = x j := by
  simp [unitVec, EuclideanSpace.inner_single_right]

/-! ## The operators on `𝓢(ℝᵐ; ℂ_m)` -/

/-- Multiplication by the coordinate `xⱼ`. -/
def schwartzCoordOp (j : Fin m) : Module.End ℂ (CliffordSchwartz m) :=
  (smulLeftCLM (CliffordCoordVec m)
    (fun x : EuclideanSpace ℝ (Fin m) => ((⟪x, unitVec j⟫ : ℝ) : ℂ))).toLinearMap

/-- The partial derivative `∂ⱼ`. -/
def schwartzDerivOp (j : Fin m) : Module.End ℂ (CliffordSchwartz m) :=
  (lineDerivOpCLM ℂ (CliffordSchwartz m) (unitVec j)).toLinearMap

/-- Left multiplication by `b ∈ ℝ_{0,m}`. -/
def schwartzCliffordOp (b : EuclideanCliffordAlgebra m) : Module.End ℂ (CliffordSchwartz m) :=
  (postcompCLM (cliffordMulC b) : CliffordSchwartz m →L[ℂ] CliffordSchwartz m).toLinearMap

theorem schwartzCoordOp_apply (j : Fin m) (f : CliffordSchwartz m) (x : EuclideanSpace ℝ (Fin m)) :
    schwartzCoordOp j f x = ((x j : ℝ) : ℂ) • f x := by
  change smulLeftCLM _ _ f x = _
  rw [smulLeftCLM_apply_apply (by fun_prop), inner_unitVec]

theorem schwartzDerivOp_apply (j : Fin m) (f : CliffordSchwartz m) :
    schwartzDerivOp j f = ∂_{unitVec j} f := rfl

theorem schwartzCliffordOp_apply (b : EuclideanCliffordAlgebra m) (f : CliffordSchwartz m)
    (x : EuclideanSpace ℝ (Fin m)) : schwartzCliffordOp b f x = cliffordMulC b (f x) := rfl

theorem schwartzCliffordOp_mul (b c : EuclideanCliffordAlgebra m) :
    schwartzCliffordOp b * schwartzCliffordOp c = schwartzCliffordOp (b * c) :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [Module.End.mul_apply, schwartzCliffordOp_apply, schwartzCliffordOp_apply,
      schwartzCliffordOp_apply, ← cliffordMulC_mul, ContinuousLinearMap.comp_apply]

theorem schwartzCliffordOp_neg (b : EuclideanCliffordAlgebra m) :
    schwartzCliffordOp (-b) = -schwartzCliffordOp b :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [schwartzCliffordOp_apply, cliffordMulC_neg]; rfl

theorem schwartzCliffordOp_one : schwartzCliffordOp (1 : EuclideanCliffordAlgebra m) = 1 :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [schwartzCliffordOp_apply, cliffordMulC_one]; rfl

theorem inner_unitVec_unitVec (i j : Fin m) :
    (⟪unitVec j, unitVec i⟫ : ℂ) = if i = j then 1 else 0 := by
  rw [inner_unitVec]
  simp only [unitVec, PiLp.single_apply]
  split_ifs <;> simp_all

variable (m) in
/-- **The relations of `∂ⱼ`, `xⱼ`, `eⱼ` on `𝓢(ℝᵐ; ℂ_m)`**. -/
def schwartzDiracWeyl : DiracWeylSystem (Module.End ℂ (CliffordSchwartz m)) m where
  D := schwartzDerivOp
  X := schwartzCoordOp
  G j := schwartzCliffordOp (euclideanCliffordGenerator j)
  D_comm i j := LinearMap.ext fun f => lineDerivOp_lineDerivOp_comm_schwartz _ _ f
  X_comm i j := LinearMap.ext fun f => smulLeftCLM_inner_comm _ _ f
  D_X i j := LinearMap.ext fun f => by
    rw [Module.End.mul_apply, LinearMap.add_apply, Module.End.mul_apply]
    change ∂_{unitVec i} (smulLeftCLM _ _ f) = smulLeftCLM _ _ (∂_{unitVec i} f) + _
    rw [lineDerivOp_smulLeftCLM_inner, inner_unitVec_unitVec]
    split_ifs <;> simp
  G_D i j := LinearMap.ext fun f => (lineDerivOp_postcompCLM _ _ f).symm
  G_X i j := LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [Module.End.mul_apply, Module.End.mul_apply, schwartzCliffordOp_apply, schwartzCoordOp_apply,
      schwartzCoordOp_apply, map_smul, schwartzCliffordOp_apply]
  G_sq i := by rw [schwartzCliffordOp_mul, euclideanCliffordGenerator_sq, schwartzCliffordOp_neg,
    schwartzCliffordOp_one]
  G_anticomm i j h := by
    rw [schwartzCliffordOp_mul, schwartzCliffordOp_mul, ← schwartzCliffordOp_neg,
      eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute h)]

variable (m) in
/-- **The Fourier transform** `F[f](y) = (2π)^{−m/2} ∫ e^{−i⟨x, y⟩} f(x) dx` on `𝓢(ℝᵐ; ℂ_m)`, with
the commutation rules `F ∂ⱼ = i yⱼ F`, `F xⱼ = i ∂ⱼ F`, `F eⱼ = eⱼ F`. -/
def schwartzDiracWeylFourier : DiracWeylFourier (schwartzDiracWeyl m) where
  F := (unitaryFourier (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)).toLinearMap
  F_D j := LinearMap.ext fun f => unitaryFourier_lineDerivOp f (unitVec j)
  F_X j := LinearMap.ext fun f => unitaryFourier_smulLeftCLM_inner f (unitVec j)
  F_G _ := LinearMap.ext fun f => unitaryFourier_postcompCLM _ f

theorem schwartzDiracWeylFourier_F_apply (f : CliffordSchwartz m) :
    (schwartzDiracWeylFourier m).F f = unitaryFourier _ _ f := rfl

/-! ## Multiplication by polynomials in `√2 x` and the Gaussian -/

variable (m) in
/-- The coordinate `√2 xⱼ` as a continuous linear form on `ℝᵐ`. -/
def sqrtTwoCoord (j : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  √2 • EuclideanSpace.proj j

theorem sqrtTwoCoord_apply (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    sqrtTwoCoord m j x = √2 * x j := rfl

/-- Multiplication by `p(√2 x)` for a real polynomial `p`. -/
def polyOp (p : MvPolynomial (Fin m) ℝ) : Module.End ℂ (CliffordSchwartz m) :=
  (smulLeftCLM (CliffordCoordVec m) (fun x : EuclideanSpace ℝ (Fin m) =>
    ((MvPolynomial.eval (fun j => sqrtTwoCoord m j x) p : ℝ) : ℂ))).toLinearMap

theorem polyOp_apply (p : MvPolynomial (Fin m) ℝ) (f : CliffordSchwartz m)
    (x : EuclideanSpace ℝ (Fin m)) :
    polyOp p f x = ((MvPolynomial.eval (fun j => √2 * x j) p : ℝ) : ℂ) • f x := by
  change smulLeftCLM _ _ f x = _
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_eval_comp _ (sqrtTwoCoord m) p)]
  rfl

theorem polyOp_C (a : ℝ) : polyOp (MvPolynomial.C a : MvPolynomial (Fin m) ℝ) = (a : ℂ) • 1 :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [polyOp_apply, MvPolynomial.eval_C]; rfl

theorem polyOp_zero : polyOp (0 : MvPolynomial (Fin m) ℝ) = 0 := by
  simpa using polyOp_C (m := m) 0

theorem polyOp_add (p q : MvPolynomial (Fin m) ℝ) : polyOp (p + q) = polyOp p + polyOp q :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [LinearMap.add_apply, add_apply, polyOp_apply, polyOp_apply, polyOp_apply, map_add,
      Complex.ofReal_add, add_smul]

theorem polyOp_smul (r : ℝ) (p : MvPolynomial (Fin m) ℝ) : polyOp (r • p) = (r : ℂ) • polyOp p :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [LinearMap.smul_apply, smul_apply, polyOp_apply, polyOp_apply, MvPolynomial.smul_eval,
      Complex.ofReal_mul, mul_smul]

theorem polyOp_mul (p q : MvPolynomial (Fin m) ℝ) : polyOp (p * q) = polyOp p * polyOp q :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [Module.End.mul_apply, polyOp_apply, polyOp_apply, polyOp_apply, map_mul,
      Complex.ofReal_mul, mul_smul]

theorem polyOp_X (j : Fin m) :
    polyOp (MvPolynomial.X j) = (√2 : ℂ) • (schwartzDiracWeyl m).X j :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [polyOp_apply, MvPolynomial.eval_X, LinearMap.smul_apply, smul_apply]
    change _ = (√2 : ℂ) • schwartzCoordOp j f x
    rw [schwartzCoordOp_apply, smul_smul]
    push_cast; rfl

theorem schwartzCliffordOp_polyOp (b : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    schwartzCliffordOp b * polyOp p = polyOp p * schwartzCliffordOp b :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [Module.End.mul_apply, Module.End.mul_apply, schwartzCliffordOp_apply, polyOp_apply,
      polyOp_apply, map_smul, schwartzCliffordOp_apply]

theorem coordOp_polyOp (j : Fin m) (p : MvPolynomial (Fin m) ℝ) :
    (schwartzDiracWeyl m).X j * polyOp p = polyOp p * (schwartzDiracWeyl m).X j :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    change schwartzCoordOp j (polyOp p f) x = polyOp p (schwartzCoordOp j f) x
    rw [schwartzCoordOp_apply, polyOp_apply, polyOp_apply, schwartzCoordOp_apply, smul_comm]

/-- **`[∂ⱼ, p(√2 x)] = √2 (∂ⱼp)(√2 x)`**. -/
theorem derivOp_polyOp (j : Fin m) (p : MvPolynomial (Fin m) ℝ) :
    (schwartzDiracWeyl m).D j * polyOp p =
      polyOp p * (schwartzDiracWeyl m).D j + (√2 : ℂ) • polyOp (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.pderiv_C, polyOp_zero, polyOp_C, smul_zero, add_zero, mul_smul_comm,
      smul_mul_assoc, mul_one, one_mul]
  | add p q hp hq =>
    rw [polyOp_add, mul_add, hp, hq, map_add, polyOp_add, add_mul, smul_add]
    abel
  | mul_X p i hp =>
    have hd : MvPolynomial.pderiv j (p * MvPolynomial.X i) =
        MvPolynomial.pderiv j p * MvPolynomial.X i + if j = i then p else 0 := by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      split_ifs with h <;> simp [h]
    have hDX := (schwartzDiracWeyl m).D_X j i
    rw [hd, polyOp_add, polyOp_mul, polyOp_mul, polyOp_X, ← mul_assoc, hp]
    split_ifs at hDX ⊢ with h
    · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, hDX, mul_one,
        smul_add]
      module
    · rw [add_zero] at hDX
      simp only [add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, hDX, smul_add, polyOp_zero,
        add_zero]

variable (m) in
/-- **The Gaussian** `e^{−|x|²/2}` in `𝓢(ℝᵐ; ℂ_m)`, scalar-valued. -/
def gaussianC : CliffordSchwartz m :=
  postcompCLM (𝕜 := ℝ) ((1 : ℝ →L[ℝ] ℝ).smulRight (cliffordC m 1))
    (gaussianSchwartz (EuclideanSpace ℝ (Fin m)))

theorem gaussianC_apply (x : EuclideanSpace ℝ (Fin m)) :
    gaussianC m x = Real.exp (-(‖x‖ ^ 2) / 2) • cliffordC m 1 := rfl

/-- **`∂ⱼ e^{−|x|²/2} = −xⱼ e^{−|x|²/2}`**. -/
theorem derivOp_gaussianC (j : Fin m) :
    (schwartzDiracWeyl m).D j (gaussianC m) = -(schwartzDiracWeyl m).X j (gaussianC m) := by
  change ∂_{unitVec j} (gaussianC m) = -schwartzCoordOp j (gaussianC m)
  rw [gaussianC, lineDerivOp_postcompCLM]
  refine SchwartzMap.ext fun x => ?_
  rw [postcompCLM_apply, lineDerivOp_gaussianSchwartz_apply, neg_apply, schwartzCoordOp_apply,
    postcompCLM_apply, inner_unitVec]
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  rw [← Complex.coe_smul (gaussianSchwartz _ x), smul_smul, ← neg_smul, ← Complex.coe_smul]
  push_cast; ring_nf

theorem schwartzCliffordOp_add (b c : EuclideanCliffordAlgebra m) :
    schwartzCliffordOp (b + c) = schwartzCliffordOp b + schwartzCliffordOp c :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [LinearMap.add_apply, add_apply, schwartzCliffordOp_apply, schwartzCliffordOp_apply,
      schwartzCliffordOp_apply, cliffordMulC_add, add_apply]

theorem schwartzCliffordOp_smul (r : ℝ) (b : EuclideanCliffordAlgebra m) :
    schwartzCliffordOp (r • b) = (r : ℂ) • schwartzCliffordOp b :=
  LinearMap.ext fun f => SchwartzMap.ext fun x => by
    rw [LinearMap.smul_apply, smul_apply, schwartzCliffordOp_apply, schwartzCliffordOp_apply,
      cliffordMulC_smul, smul_apply]

/-! ## `Q ↦ e^{−|x|²/2} Q(√2 x)` -/

variable (m) in
/-- **`Q ↦ e^{−|x|²/2} Q(√2 x)`** from the real Clifford polynomials to `𝓢(ℝᵐ; ℂ_m)`
(`gaussPoly_apply`); on `a ⊗ p` it is `a · p(√2 x) e^{−|x|²/2}`. -/
def gaussPoly : CliffordPolynomial m →ₗ[ℝ] CliffordSchwartz m :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun p => schwartzCliffordOp a (polyOp p (gaussianC m))
          map_add' := fun p q => by rw [polyOp_add, LinearMap.add_apply, map_add]
          map_smul' := fun r p => by
            rw [polyOp_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply, Complex.coe_smul] }
      map_add' := fun a b => LinearMap.ext fun p => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, schwartzCliffordOp_add]
      map_smul' := fun r a => LinearMap.ext fun p => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, schwartzCliffordOp_smul,
          RingHom.id_apply, Complex.coe_smul] }

theorem gaussPoly_tmul (a : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    gaussPoly m (CliffordPolynomial.tmul a p) = schwartzCliffordOp a (polyOp p (gaussianC m)) :=
  rfl

/-- **`gaussPoly Q (x) = e^{−|x|²/2} Q(√2 x)`**. -/
theorem gaussPoly_apply (Q : CliffordPolynomial m) (x : EuclideanSpace ℝ (Fin m)) :
    gaussPoly m Q x =
      Real.exp (-(‖x‖ ^ 2) / 2) • cliffordC m (cliffordPolynomialRealize m Q (fun j => √2 * x j)) := by
  induction Q using TensorProduct.inductionOn with
  | add P Q hP hQ => rw [map_add, add_apply, hP, hQ, map_add, Pi.add_apply, map_add, smul_add]
  | tmul a p =>
    change gaussPoly m (CliffordPolynomial.tmul a p) x = _
    rw [gaussPoly_tmul, schwartzCliffordOp_apply, polyOp_apply, gaussianC_apply,
      (cliffordMulC a).map_smul, (cliffordMulC a).map_smul_of_tower, cliffordMulC_cliffordC, mul_one,
      cliffordPolynomialRealize_tmul, map_smul, Complex.coe_smul, smul_comm]

theorem coordOp_schwartzCliffordOp (j : Fin m) (a : EuclideanCliffordAlgebra m)
    (f : CliffordSchwartz m) :
    (schwartzDiracWeyl m).X j (schwartzCliffordOp a f) =
      schwartzCliffordOp a ((schwartzDiracWeyl m).X j f) := SchwartzMap.ext fun x => by
  change schwartzCoordOp j (schwartzCliffordOp a f) x = schwartzCliffordOp a (schwartzCoordOp j f) x
  rw [schwartzCoordOp_apply, schwartzCliffordOp_apply, schwartzCliffordOp_apply,
    schwartzCoordOp_apply, map_smul]

theorem derivOp_schwartzCliffordOp (j : Fin m) (a : EuclideanCliffordAlgebra m)
    (f : CliffordSchwartz m) :
    (schwartzDiracWeyl m).D j (schwartzCliffordOp a f) =
      schwartzCliffordOp a ((schwartzDiracWeyl m).D j f) :=
  lineDerivOp_postcompCLM _ _ f

theorem schwartzCliffordOp_G (j : Fin m) (a : EuclideanCliffordAlgebra m) (f : CliffordSchwartz m) :
    (schwartzDiracWeyl m).G j (schwartzCliffordOp a f) =
      schwartzCliffordOp (euclideanCliffordGenerator j * a) f := by
  rw [← schwartzCliffordOp_mul, Module.End.mul_apply]; rfl

theorem polynomialPosition_tmul_eq (a : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    polynomialPosition (CliffordPolynomial.tmul a p) =
      ∑ j, CliffordPolynomial.tmul (euclideanCliffordGenerator j * a) (MvPolynomial.X j * p) :=
  polynomialPosition_tmul a p

theorem polynomialDirac_tmul_eq (a : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    polynomialDirac (CliffordPolynomial.tmul a p) =
      ∑ j, CliffordPolynomial.tmul (euclideanCliffordGenerator j * a) (MvPolynomial.pderiv j p) := by
  rw [polynomialDirac_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polynomialPartialDerivative_tmul, CliffordPolynomial.tmul, TensorProduct.smul_tmul',
    smul_eq_mul]
  rfl

/-- **`x[e^{−|x|²/2} Q(√2 x)] = 2^{−1/2} e^{−|x|²/2} (xQ)(√2 x)`**. -/
theorem pos_gaussPoly (Q : CliffordPolynomial m) :
    (schwartzDiracWeyl m).pos (gaussPoly m Q) =
      ((√2 : ℝ)⁻¹ : ℂ) • gaussPoly m (polynomialPosition Q) := by
  induction Q using TensorProduct.inductionOn with
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, show polynomialPosition (P + Q) =
      polynomialPosition P + polynomialPosition Q from map_add polynomialPositionLinearMap P Q,
      map_add, smul_add]
  | tmul a p =>
    change _ = _ • gaussPoly m (polynomialPosition (CliffordPolynomial.tmul a p))
    rw [polynomialPosition_tmul_eq, map_sum, Finset.smul_sum, DiracWeylSystem.pos,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.End.mul_apply, gaussPoly_tmul, gaussPoly_tmul, coordOp_schwartzCliffordOp,
      schwartzCliffordOp_G, polyOp_mul, polyOp_X, ← map_smul]
    congr 1
    rw [Module.End.mul_apply, LinearMap.smul_apply, smul_smul]
    rw [show ((√2 : ℝ)⁻¹ : ℂ) * (√2 : ℂ) = 1 from
      inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'), one_smul]

/-- **`(∂ + x)[e^{−|x|²/2} Q(√2 x)] = √2 e^{−|x|²/2} (∂Q)(√2 x)`**. -/
theorem dirac_add_pos_gaussPoly (Q : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (gaussPoly m Q) =
      (√2 : ℂ) • gaussPoly m (polynomialDirac Q) := by
  induction Q using TensorProduct.inductionOn with
  | add P Q hP hQ =>
    have h : polynomialDirac (P + Q) = polynomialDirac P + polynomialDirac Q := by
      simpa [polynomialDiracLinearMap_apply] using map_add (polynomialDiracLinearMap (n := m)) P Q
    rw [map_add, map_add, hP, hQ, h, map_add, smul_add]
  | tmul a p =>
    change _ = _ • gaussPoly m (polynomialDirac (CliffordPolynomial.tmul a p))
    rw [polynomialDirac_tmul_eq, map_sum, Finset.smul_sum, LinearMap.add_apply,
      DiracWeylSystem.dirac, DiracWeylSystem.pos, LinearMap.sum_apply, LinearMap.sum_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, gaussPoly_tmul, gaussPoly_tmul,
      coordOp_schwartzCliffordOp, schwartzCliffordOp_G, derivOp_schwartzCliffordOp,
      schwartzCliffordOp_G, ← map_add, ← map_smul]
    congr 1
    rw [← Module.End.mul_apply (f := (schwartzDiracWeyl m).D j), derivOp_polyOp, LinearMap.add_apply,
      Module.End.mul_apply, derivOp_gaussianC, map_neg, LinearMap.smul_apply,
      ← Module.End.mul_apply (f := (schwartzDiracWeyl m).X j), coordOp_polyOp, Module.End.mul_apply]
    abel

/-- **`(∂ − x)[e^{−|x|²/2} Q(√2 x)] = −√2 e^{−|x|²/2} ((x − ∂)Q)(√2 x)`**. -/
theorem dirac_sub_pos_gaussPoly (Q : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (gaussPoly m Q) =
      -((√2 : ℂ) • gaussPoly m (cliffordHermiteStep m Q)) := by
  have h2 : ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (gaussPoly m Q) =
      ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (gaussPoly m Q) -
        (2 : ℂ) • (schwartzDiracWeyl m).pos (gaussPoly m Q) := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply]; module
  have hs : (2 : ℂ) * ((√2 : ℝ)⁻¹ : ℂ) = (√2 : ℂ) := by
    have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hne : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    field_simp
    exact_mod_cast h.symm
  rw [h2, dirac_add_pos_gaussPoly, pos_gaussPoly, smul_smul, hs, cliffordHermiteStep_apply,
    map_sub, smul_sub]
  abel

/-! ## The Clifford–Hermite functions -/

variable (m) in
/-- **The generalized Clifford–Hermite function** `φ_{s,P}(x) = e^{−|x|²/2} H_{s,m,k}(√2 x) P(√2 x)`
(`cliffordHermiteFunction_apply`), `H_{s,m,k}(x) P(x) = (x − ∂)ˢ P` (`cliffordHermite s P`). -/
def cliffordHermiteFunction (s : ℕ) (P : CliffordPolynomial m) : CliffordSchwartz m :=
  gaussPoly m (cliffordHermite s P)

theorem cliffordHermiteFunction_apply (s : ℕ) (P : CliffordPolynomial m)
    (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m s P x = Real.exp (-(‖x‖ ^ 2) / 2) •
      cliffordC m (cliffordPolynomialRealize m (cliffordHermite s P) (fun j => √2 * x j)) :=
  gaussPoly_apply _ x

/-- **The creation formula** `(∂ − x) φ_s = −√2 φ_{s+1}`. -/
theorem dirac_sub_pos_cliffordHermiteFunction (s : ℕ) (P : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m s P) =
      -((√2 : ℂ) • cliffordHermiteFunction m (s + 1) P) := by
  rw [cliffordHermiteFunction, dirac_sub_pos_gaussPoly, cliffordHermiteFunction,
    cliffordHermite_succ, ← cliffordHermiteStep_apply]

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)
include hP hPm

/-- **The annihilation formula** `(∂ + x) φ_{s+1} = −√2 C(s + 1) φ_s`. -/
theorem dirac_add_pos_cliffordHermiteFunction_succ (s : ℕ) :
    ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m (s + 1) P) =
      -(((√2 * positionPowerDiracConstant m k (s + 1) : ℝ) : ℂ) • cliffordHermiteFunction m s P) := by
  rw [cliffordHermiteFunction, dirac_add_pos_gaussPoly, polynomialDirac_cliffordHermite_succ hP hPm,
    map_neg, map_smul, smul_neg, ← Complex.coe_smul, smul_smul, cliffordHermiteFunction]
  push_cast; ring_nf

omit hP in
/-- `(∂ + x) φ_0 = 0`. -/
theorem dirac_add_pos_cliffordHermiteFunction_zero :
    ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m 0 P) = 0 := by
  rw [cliffordHermiteFunction, dirac_add_pos_gaussPoly, cliffordHermite_zero, hPm, map_zero,
    smul_zero]

/-- The annihilation formula for every `s`, with `φ_{−1}` read as `0`: `(∂ + x) φ_s = −√2 C(s) φ_{s−1}`. -/
theorem dirac_add_pos_cliffordHermiteFunction (s : ℕ) :
    ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m s P) =
      -(((√2 * positionPowerDiracConstant m k s : ℝ) : ℂ) • cliffordHermiteFunction m (s - 1) P) := by
  rcases s with _ | s
  · rw [dirac_add_pos_cliffordHermiteFunction_zero hPm]
    simp [positionPowerDiracConstant]
  · rw [dirac_add_pos_cliffordHermiteFunction_succ hP hPm, Nat.add_sub_cancel]

/-- **`O₁ φ_s = C(s) φ_s`** [Proposition 1 (vii)]. -/
theorem opOne_cliffordHermiteFunction (s : ℕ) :
    (schwartzDiracWeyl m).opOne (cliffordHermiteFunction m s P) =
      (positionPowerDiracConstant m k s : ℂ) • cliffordHermiteFunction m s P := by
  rw [DiracWeylSystem.opOne, LinearMap.smul_apply, Module.End.mul_apply]
  rcases s with _ | s
  · rw [dirac_add_pos_cliffordHermiteFunction_zero hPm, map_zero, smul_zero]
    simp [positionPowerDiracConstant]
  · rw [dirac_add_pos_cliffordHermiteFunction_succ hP hPm, map_neg, map_smul,
      dirac_sub_pos_cliffordHermiteFunction]
    simp only [smul_neg, neg_neg, smul_smul]
    congr 1
    push_cast
    linear_combination (1 / 2 * (positionPowerDiracConstant m k (s + 1) : ℂ)) * sqrt_two_sq_complex

/-- **`O₂ φ_s = C(s + 1) φ_s`** [Proposition 1 (viii)]. -/
theorem opTwo_cliffordHermiteFunction (s : ℕ) :
    (schwartzDiracWeyl m).opTwo (cliffordHermiteFunction m s P) =
      (positionPowerDiracConstant m k (s + 1) : ℂ) • cliffordHermiteFunction m s P := by
  rw [DiracWeylSystem.opTwo, LinearMap.smul_apply, Module.End.mul_apply,
    dirac_sub_pos_cliffordHermiteFunction, map_neg, map_smul,
    dirac_add_pos_cliffordHermiteFunction_succ hP hPm]
  simp only [smul_neg, neg_neg, smul_smul]
  congr 1
  push_cast
  linear_combination (1 / 2 * (positionPowerDiracConstant m k (s + 1) : ℂ)) * sqrt_two_sq_complex

/-- **`𝓗 φ_s = (s + k) φ_s`**. -/
theorem oscillator_cliffordHermiteFunction (s : ℕ) :
    (schwartzDiracWeyl m).oscillator (cliffordHermiteFunction m s P) =
      ((s + k : ℕ) : ℂ) • cliffordHermiteFunction m s P := by
  have h := (schwartzDiracWeyl m).opOne_add_opTwo.2
  have hH : (schwartzDiracWeyl m).oscillator =
      (1 / 2 : ℂ) • ((schwartzDiracWeyl m).opOne + (schwartzDiracWeyl m).opTwo) -
        ((m : ℂ) / 2) • 1 := by
    rw [h]; module
  have hC := positionPowerDiracConstant_succ_add (n := m) k s
  rw [hH, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    opOne_cliffordHermiteFunction hP hPm, opTwo_cliffordHermiteFunction hP hPm, LinearMap.smul_apply,
    Module.End.one_apply, ← add_smul, smul_smul, ← sub_smul]
  congr 1
  have hC' := congrArg (fun t : ℝ => (t : ℂ)) hC
  push_cast at hC' ⊢
  linear_combination (1 / 2 : ℂ) * hC'

variable (m) in
/-- The eigenvalue of `Γ` on `φ_{s,P}`, `P ∈ M_k`: `−k` for even `s`, `m − 1 + k` for odd `s`. -/
def cliffordHermiteGammaEigenvalue (k s : ℕ) : ℝ := if Even s then -(k : ℝ) else (m : ℝ) - 1 + k

/-- **`Γ φ_s = −k φ_s` (`s` even), `(m − 1 + k) φ_s` (`s` odd)**. -/
theorem gamma_cliffordHermiteFunction (s : ℕ) :
    (schwartzDiracWeyl m).gamma (cliffordHermiteFunction m s P) =
      (cliffordHermiteGammaEigenvalue m k s : ℂ) • cliffordHermiteFunction m s P := by
  have h := (schwartzDiracWeyl m).opOne_sub_opTwo
  have hG : (schwartzDiracWeyl m).gamma =
      (1 / 2 : ℂ) • ((schwartzDiracWeyl m).opOne - (schwartzDiracWeyl m).opTwo) +
        ((m : ℂ) / 2) • 1 := by
    rw [h]; module
  have hC := positionPowerDiracConstant_succ_sub (n := m) k s
  rw [hG, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    opOne_cliffordHermiteFunction hP hPm, opTwo_cliffordHermiteFunction hP hPm, LinearMap.smul_apply,
    Module.End.one_apply, ← sub_smul, smul_smul, ← add_smul]
  congr 1
  have hC' := congrArg (fun t : ℝ => (t : ℂ)) hC
  unfold cliffordHermiteGammaEigenvalue
  split_ifs at hC' ⊢ with hs
  · push_cast at hC' ⊢; linear_combination (-1 / 2 : ℂ) * hC'
  · push_cast at hC' ⊢; linear_combination (-1 / 2 : ℂ) * hC'

/-- **`𝓗^+ φ_s = (C(s) − m/2) φ_s`**. -/
theorem hPlus_cliffordHermiteFunction (s : ℕ) :
    (schwartzDiracWeyl m).hPlus (cliffordHermiteFunction m s P) =
      ((positionPowerDiracConstant m k s - m / 2 : ℝ) : ℂ) • cliffordHermiteFunction m s P := by
  rw [DiracWeylSystem.hPlus, LinearMap.sub_apply, opOne_cliffordHermiteFunction hP hPm,
    LinearMap.smul_apply, Module.End.one_apply, ← sub_smul]
  push_cast; rfl

/-- **`𝓗^− φ_s = (C(s + 1) − m/2) φ_s`**. -/
theorem hMinus_cliffordHermiteFunction (s : ℕ) :
    (schwartzDiracWeyl m).hMinus (cliffordHermiteFunction m s P) =
      ((positionPowerDiracConstant m k (s + 1) - m / 2 : ℝ) : ℂ) • cliffordHermiteFunction m s P := by
  rw [DiracWeylSystem.hMinus, LinearMap.sub_apply, opTwo_cliffordHermiteFunction hP hPm,
    LinearMap.smul_apply, Module.End.one_apply, ← sub_smul]
  push_cast; rfl

/-- **`F[e^{−|x|²/2} P(√2 x)] = (−i)ᵏ e^{−|y|²/2} P(√2 y)`**, `m ≥ 1`, by the Hecke identity in
each coordinate. -/
theorem unitaryFourier_cliffordHermiteFunction_zero (hm : 0 < m) :
    unitaryFourier _ _ (cliffordHermiteFunction m 0 P) =
      (-Complex.I) ^ k • cliffordHermiteFunction m 0 P := by
  refine SchwartzMap.ext fun y => ?_
  ext A
  set fA : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
    postcompCLM (EuclideanSpace.proj A : CliffordCoordVec m →L[ℂ] ℂ) (cliffordHermiteFunction m 0 P)
  have hF := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) => g y)
    (unitaryFourier_postcompCLM (V := EuclideanSpace ℝ (Fin m))
      (EuclideanSpace.proj A : CliffordCoordVec m →L[ℂ] ℂ) (cliffordHermiteFunction m 0 P))
  simp only [postcompCLM_apply] at hF
  change (EuclideanSpace.proj A : CliffordCoordVec m →L[ℂ] ℂ) (unitaryFourier _ _ _ y) = _
  rw [← hF]
  have hfA : ∀ x, fA x = (((√2 : ℝ) ^ k : ℝ) : ℂ) *
      ((polyEval (cliffordPolynomialCoordinate m P A) x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) := by
    intro x
    change (cliffordHermiteFunction m 0 P x) A = _
    rw [cliffordHermiteFunction_apply, cliffordHermite_zero, PiLp.smul_apply, cliffordC_apply,
      euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize]
    have he : MvPolynomial.eval (fun j => √2 * x j) (cliffordPolynomialCoordinate m P A) =
        polyEval (cliffordPolynomialCoordinate m P A) (√2 • x) := rfl
    rw [he, polyEval_smul (isHomogeneous_cliffordPolynomialCoordinate hP A), Complex.real_smul]
    push_cast; ring
  set g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := ((((√2 : ℝ) ^ k : ℝ) : ℂ)⁻¹) • fA
  have hpos : (((√2 : ℝ) ^ k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero _ (Real.sqrt_pos.2 two_pos).ne'
  have hfg : fA = (((√2 : ℝ) ^ k : ℝ) : ℂ) • g := by
    simp only [g, smul_smul, mul_inv_cancel₀ hpos, one_smul]
  have hg : ∀ x, g x = ((polyEval (cliffordPolynomialCoordinate m P A) x *
      Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) := by
    intro x
    simp only [g, smul_apply, hfA, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  have hH := unitaryFourier_polyEval_mul_gaussian hm (isHomogeneous_cliffordPolynomialCoordinate hP A)
    ((PolynomialMonogenic.polynomialHarmonic P hPm).scalarHarmonic_cliffordPolynomialCoordinate A) g hg y
  change unitaryFourier _ ℂ fA y = (-Complex.I) ^ k * fA y
  have hfy : fA y = (((√2 : ℝ) ^ k : ℝ) : ℂ) * g y := by rw [hg, hfA]
  conv_lhs => rw [hfg, map_smul, smul_apply, hH]
  rw [hfy, smul_eq_mul]
  ring

/-- **`F[φ_s] = (−i)^{s+k} φ_s`**: the Clifford–Hermite functions are eigenfunctions of the Fourier
transform, `m ≥ 1`. -/
theorem unitaryFourier_cliffordHermiteFunction (hm : 0 < m) (s : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m s P) =
      (-Complex.I) ^ (s + k) • cliffordHermiteFunction m s P := by
  induction s with
  | zero => rw [zero_add]; exact unitaryFourier_cliffordHermiteFunction_zero hP hPm hm
  | succ s ih =>
    have hc := dirac_sub_pos_cliffordHermiteFunction s P
    have hne : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    have hφ : cliffordHermiteFunction m (s + 1) P = (-(√2 : ℂ)⁻¹) •
        ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m s P) := by
      rw [hc, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hF := congrArg (fun T : Module.End ℂ (CliffordSchwartz m) => T (cliffordHermiteFunction m s P))
      (schwartzDiracWeylFourier m).F_dirac_sub_pos
    simp only [Module.End.mul_apply, LinearMap.smul_apply, schwartzDiracWeylFourier_F_apply] at hF
    rw [hφ, map_smul, hF, ih, map_smul, smul_smul, smul_smul, smul_smul,
      show s + 1 + k = (s + k) + 1 by ring, pow_succ]
    congr 1
    ring

end Monogenic

end CliffordAnalysis
