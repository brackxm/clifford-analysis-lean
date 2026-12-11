/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HalfSpaceHilbert

/-!
# The convolution kernel of `K = iH_XH_X|`

[BDKDeSDeSS07, p. 8]: the transform `K = iH_XH_X|` of `Hermitian/HalfSpaceHilbert.lean` on
`L²(ℝ^{2n}; ℂ_{2n+1})` is the principal value convolution with

`K(X̲) = i(n−1)!/πⁿ Pv(n X̲X̲|/|X̲|^{2n+2} + ∑ⱼ eⱼe_{n+j}/|X̲|^{2n})`

plus the multiple `(i/n)∑ⱼ eⱼe_{n+j}` of the identity (the point mass at the origin), on test
functions:

* `HasPrincipalValueFourier.tendsto_fourierInv` — a principal value `Pv Ω(ω)/r^m` whose Fourier
  transform is `σ(ξ/|ξ|)` (Horváth's formula of `Spherical/HarmonicKernelFourier.lean`) convolves a
  test function `ψ` to `𝓕⁻(σ 𝓕ψ)`;
* `pairElt`, `hermE`, `kernelQ` — with `P_{ab} = e_{a}J(e_{b})`, `X̲X̲| = ∑ uₐu_b P_{ab}`
  (`spatialVec_mul_jRot_eq_sum`), `∑ₐ P_{aa} = −2∑ⱼ eⱼe_{n+j}` (`sum_pairElt_diag`), so the
  numerator `nX̲X̲| + |X̲|²∑ⱼeⱼe_{n+j}` is `∑ₐ_b Ω_{ab}(X̲) Q_{ab}` with the harmonic quadratics
  `Ω_{ab} = uₐu_b − δ_{ab}|u|²/(2n)` (`kernelOmega`, `hessianTrace_kernelOmega`):
  the second-order Riesz kernels, whose principal values have the symbols
  `−(πⁿ/n!) Ω_{ab}(ξ/|ξ|)` by Horváth's formula;
* `tendsto_kernelPrinted` — **`𝒦ψ = K ∗ ψ + (i/n)∑ⱼeⱼe_{n+j} ψ`** almost everywhere, for
  `ψ(x) = φ(x)w`, `φ` a real test function: the symbol `iξ̲|ξ̲/|ξ|²` of `K` has the mean
  `(i/n)∑ⱼeⱼe_{n+j}` over the sphere, which no principal value carries;
  `not_forall_tendsto_kernelPrinted` — the printed `𝒦ψ = K ∗ ψ` fails.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace ComplexInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## Principal values through the Fourier transform -/

/-- **A principal value convolution through its symbol**: if `F[Pv Ω(ω)/r^m] = σ(ξ/|ξ|)`, then for
a real test function `ψ`, `lim_{ε→0⁺} ∫_{|y|>ε} Ω(y/|y|)|y|^{−m} ψ(z − y) dy = 𝓕⁻(σ 𝓕ψ)(z)`. -/
theorem HasPrincipalValueFourier.tendsto_fourierInv {m : ℕ} {Ω : EuclideanPoint m → ℝ}
    {σ : EuclideanPoint m → ℂ} (h : HasPrincipalValueFourier m Ω σ) {ψ : EuclideanPoint m → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (z : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (Ω ((euclideanNorm y)⁻¹ • y) * ψ (euclideanSpaceEquiv m z - y)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (𝓕⁻ (fun ξ => σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
        𝓕 (testSchwartz hψ hc : EuclideanSpace ℝ (Fin m) → ℂ) ξ) z)) := by
  obtain ⟨K, hpv, hF⟩ := h
  have e : K (testSchwartz (contDiff_reflect hψ (euclideanSpaceEquiv m z))
      (hasCompactSupport_reflect hc (euclideanSpaceEquiv m z))) =
      𝓕⁻ (fun ξ => σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
        𝓕 (testSchwartz hψ hc : EuclideanSpace ℝ (Fin m) → ℂ) ξ) z := by
    set f := schwartzReflectTranslate (EuclideanSpace ℝ (Fin m)) z (testSchwartz hψ hc)
    have hf : 𝓕 (𝓕⁻ f) = f := FourierTransform.fourier_fourierInv_eq f
    rw [← schwartzReflectTranslate_testSchwartz hψ hc z]
    change K f = _
    rw [← hf, hF, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have e1 := fourierInv_schwartzReflectTranslate z (testSchwartz hψ hc) ξ
    rw [← SchwartzMap.fourier_coe]
    change σ _ * (𝓕⁻ f) ξ = _
    rw [e1]
    simp only [smul_eq_mul, real_inner_comm z ξ]
    ring
  rw [← e]
  exact hpv _ _ _

/-! ## The numerator `nX̲X̲| + |X̲|²∑ⱼeⱼe_{n+j}` -/

section Algebra

variable {n : ℕ}

local notation "Cl" => EuclideanCliffordAlgebra (n + n + 1)

local notation "ιJ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1))

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))

variable (n) in
/-- `P_{ab} = e_{a}J(e_{b})`, the coefficient of `uₐu_b` in `X̲X̲|`. -/
def pairElt (a b : Fin (n + n)) : EuclideanCliffordAlgebra (n + n + 1) :=
  CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1)) (standardBasisVector a.succ) *
    CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1)) (jRotSpatial n (standardBasisVector b.succ))

variable (n) in
/-- **`∑ⱼ eⱼe_{n+j}`**. -/
def hermE : EuclideanCliffordAlgebra (n + n + 1) :=
  ∑ j : Fin n, CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1))
      (standardBasisVector (Fin.castAdd n j).succ) *
    CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1)) (standardBasisVector (Fin.natAdd n j).succ)

/-- `X̲X̲| = ∑ₐ_b ξₐξ_b P_{ab}`. -/
private theorem spatialVec_mul_jRot_eq_sum (ξ : 𝔼) :
    ιJ (spatialVec ξ) * ιJ (spatialVec (jRotVec ξ)) = ∑ a, ∑ b, (ξ a * ξ b) • pairElt n a b := by
  rw [← jRotSpatial_spatialVec, spatialVec, map_sum, map_sum, map_sum, Finset.sum_mul_sum]
  simp only [map_smul, smul_mul_smul_comm, pairElt]

private theorem ι_std_mul_ι_std_anticomm {i j : Fin (n + n + 1)} (hij : i ≠ j) :
    ιJ (standardBasisVector i) * ιJ (standardBasisVector j) =
      -(ιJ (standardBasisVector j) * ιJ (standardBasisVector i)) :=
  eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute hij)

/-- **`∑ₐ P_{aa} = −2∑ⱼeⱼe_{n+j}`**: `eⱼJ(eⱼ) = e_{n+j}J(e_{n+j}) = −eⱼe_{n+j}`. -/
theorem sum_pairElt_diag : ∑ a, pairElt n a a = (-2 : ℝ) • hermE n := by
  rw [Fin.sum_univ_add, hermE, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pairElt, pairElt, jRotSpatial_castAdd, jRotSpatial_natAdd, map_neg, mul_neg,
    ι_std_mul_ι_std_anticomm (castAdd_succ_ne_natAdd_succ j j).symm]
  module

variable (n) in
/-- `Q_{ab} = nP_{ab} + δ_{ab}∑ⱼeⱼe_{n+j}`: `nX̲X̲| + |X̲|²∑ⱼeⱼe_{n+j} = ∑ₐ_b uₐu_bQ_{ab}`. -/
def kernelQ (a b : Fin (n + n)) : EuclideanCliffordAlgebra (n + n + 1) :=
  (n : ℝ) • pairElt n a b + if a = b then hermE n else 0

/-- **`∑ₐ Q_{aa} = 0`**: the numerator has mean zero over the sphere. -/
theorem sum_kernelQ_diag : ∑ a, kernelQ n a a = 0 := by
  simp only [kernelQ, ite_true, Finset.sum_add_distrib, ← Finset.smul_sum, sum_pairElt_diag,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  module

variable (n) in
/-- **The harmonic quadratics** `Ω_{ab}(u) = uₐu_b − δ_{ab}|u|²/(2n)`. -/
def kernelOmega (a b : Fin (n + n)) (v : EuclideanPoint (n + n)) : ℝ :=
  v a * v b - if a = b then euclideanNormSq v / ((n + n : ℕ) : ℝ) else 0

private theorem sum_kernelOmega_smul (v : EuclideanPoint (n + n)) :
    ∑ a, ∑ b, kernelOmega n a b v • kernelQ n a b = ∑ a, ∑ b, (v a * v b) • kernelQ n a b := by
  simp only [kernelOmega, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.smul_sum, sum_kernelQ_diag, smul_zero,
    sub_zero]

/-- `∑ₐ_b ξₐξ_bQ_{ab} = nX̲X̲| + |ξ|²∑ⱼeⱼe_{n+j}`. -/
private theorem sum_smul_kernelQ (ξ : 𝔼) :
    ∑ a, ∑ b, (ξ a * ξ b) • kernelQ n a b =
      (n : ℝ) • (ιJ (spatialVec ξ) * ιJ (spatialVec (jRotVec ξ))) + ‖ξ‖ ^ 2 • hermE n := by
  simp only [kernelQ, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, spatialVec_mul_jRot_eq_sum, Finset.smul_sum, smul_smul]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  · rw [← Finset.sum_smul, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq, abs_mul_abs_self]

private theorem spatialVec_smul (c : ℝ) (ξ : 𝔼) : spatialVec (c • ξ) = c • spatialVec ξ := by
  simp only [spatialVec, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- `X̲X̲|` is quadratic. -/
private theorem spatialVec_mul_jRot_smul (c : ℝ) (ξ : 𝔼) :
    ιJ (spatialVec (c • ξ)) * ιJ (spatialVec (jRotVec (c • ξ))) =
      (c ^ 2) • (ιJ (spatialVec ξ) * ιJ (spatialVec (jRotVec ξ))) := by
  rw [← jRotSpatial_spatialVec, ← jRotSpatial_spatialVec, spatialVec_smul, map_smul, map_smul,
    map_smul, smul_mul_smul_comm, sq]

variable (n) in
/-- **The printed kernel** `n X̲X̲|/|X̲|^{2n+2} + ∑ⱼeⱼe_{n+j}/|X̲|^{2n}` at `u`, `X̲ = ∑ₐ uₐe_{a+1}`,
`X̲| = J X̲ = ∑ⱼ(eⱼyⱼ − e_{n+j}xⱼ)` (`jRotVec`). -/
def kernelPrinted (u : EuclideanPoint (n + n)) : EuclideanCliffordAlgebra (n + n + 1) :=
  ((n : ℝ) / euclideanNorm u ^ (2 * n + 2)) •
      (CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1))
          (spatialVec ((euclideanSpaceEquiv (n + n)).symm u)) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1))
          (spatialVec (jRotVec ((euclideanSpaceEquiv (n + n)).symm u)))) +
    (euclideanNorm u ^ (2 * n))⁻¹ • hermE n

/-- `∑ₐ_b vₐv_bQ_{ab} = nX̲X̲| + |v|²∑ⱼeⱼe_{n+j}` on coordinates. -/
private theorem sum_smul_kernelQ' (v : EuclideanPoint (n + n)) :
    ∑ a, ∑ b, (v a * v b) • kernelQ n a b =
      (n : ℝ) • (ιJ (spatialVec ((euclideanSpaceEquiv (n + n)).symm v)) *
        ιJ (spatialVec (jRotVec ((euclideanSpaceEquiv (n + n)).symm v)))) +
        euclideanNormSq v • hermE n := by
  rw [← sq_euclideanNorm, ← norm_euclideanSpaceEquiv_symm]
  exact sum_smul_kernelQ _

/-- **The kernel through the harmonic quadratics**: off the origin,
`K = |u|^{−2n} ∑ₐ_b Ω_{ab}(u/|u|) Q_{ab}`. -/
theorem kernelPrinted_eq {u : EuclideanPoint (n + n)} (hu : 0 < euclideanNorm u) :
    kernelPrinted n u = euclideanNorm u ^ (-((n + n : ℕ) : ℝ)) •
      ∑ a, ∑ b, kernelOmega n a b ((euclideanNorm u)⁻¹ • u) • kernelQ n a b := by
  have hξ : (euclideanSpaceEquiv (n + n)).symm ((euclideanNorm u)⁻¹ • u) =
      (euclideanNorm u)⁻¹ • (euclideanSpaceEquiv (n + n)).symm u := map_smul _ _ _
  have hn1 : euclideanNormSq ((euclideanNorm u)⁻¹ • u) = 1 := by
    rw [euclideanNormSq_smul, ← sq_euclideanNorm, inv_pow, inv_mul_cancel₀ (by positivity)]
  rw [sum_kernelOmega_smul, sum_smul_kernelQ', hξ, hn1, spatialVec_mul_jRot_smul, kernelPrinted,
    smul_add, smul_smul, smul_smul, one_smul, Real.rpow_neg (euclideanNorm_nonneg u),
    Real.rpow_natCast]
  congr 2
  · rw [inv_pow, show 2 * n + 2 = (n + n) + 2 by ring, pow_add]
    field_simp
  · rw [two_mul]

end Algebra

/-! ## The harmonic quadratics -/

section Harmonic

variable {m : ℕ}

private theorem hessianTrace_const (c : ℝ) : hessianTrace (fun _ : EuclideanPoint m => c) = 0 := by
  funext x
  simp [hessianTrace, iteratedFDeriv_const_of_ne (show (2 : ℕ) ≠ 0 by norm_num)]

private theorem coordDeriv_const (i : Fin m) (c : ℝ) :
    coordDeriv i (fun _ : EuclideanPoint m => c) = 0 := by
  funext x
  simp [coordDeriv]

private theorem coordDeriv_coord_eq_ite (i k : Fin m) :
    coordDeriv i (fun y : EuclideanPoint m => y k) = fun _ => if k = i then 1 else 0 := by
  have h := coordDeriv_coord_mul (contDiff_const (c := (1 : ℝ))) i k
  simp only [mul_one, coordDeriv_const, Pi.zero_apply, mul_zero, add_zero] at h
  exact h

private theorem hessianTrace_coord (k : Fin m) : hessianTrace (fun y : EuclideanPoint m => y k) = 0 := by
  have h := hessianTrace_coord_mul (contDiff_const (c := (1 : ℝ))) k
  simp only [mul_one, hessianTrace_const, coordDeriv_const, Pi.zero_apply, mul_zero,
    add_zero] at h
  rw [h]
  rfl

/-- `Δ(uₐu_b) = 2δ_{ab}`. -/
private theorem hessianTrace_coord_mul_coord (a b : Fin m) :
    hessianTrace (fun y : EuclideanPoint m => y a * y b) =
      fun _ => 2 * if b = a then 1 else 0 := by
  rw [hessianTrace_coord_mul (contDiff_apply ℝ (fun _ => ℝ) b) a, hessianTrace_coord,
    coordDeriv_coord_eq_ite]
  simp

/-- `Δ|u|² = 2m`. -/
private theorem hessianTrace_euclideanNormSq :
    hessianTrace (euclideanNormSq (n := m)) = fun _ => 2 * (m : ℝ) := by
  have h := hessianTrace_normSq_mul (m := m) (g := fun _ => 1) contDiff_const
    (hessianTrace_const 1) (p := 0) (fun x => by simp [coordDeriv_const])
  simp only [mul_one, CharP.cast_eq_zero, mul_zero, add_zero] at h
  exact h

end Harmonic

section Symbol

variable {n : ℕ}

local notation "Cl" => EuclideanCliffordAlgebra (n + n + 1)

local notation "ιJ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1))

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))

private theorem contDiff_kernelOmega (a b : Fin (n + n)) : ContDiff ℝ ∞ (kernelOmega n a b) := by
  unfold kernelOmega
  split_ifs
  · exact ((contDiff_apply ℝ (fun _ => ℝ) a).mul (contDiff_apply ℝ (fun _ => ℝ) b)).sub
      (contDiff_euclideanNormSq.div_const _)
  · exact ((contDiff_apply ℝ (fun _ => ℝ) a).mul (contDiff_apply ℝ (fun _ => ℝ) b)).sub
      contDiff_const

private theorem kernelOmega_smul (a b : Fin (n + n)) (t : ℝ) (v : EuclideanPoint (n + n)) :
    kernelOmega n a b (t • v) = t ^ 2 * kernelOmega n a b v := by
  simp only [kernelOmega, Pi.smul_apply, smul_eq_mul, euclideanNormSq_smul]
  split_ifs <;> ring

/-- **`Ω_{ab}` is harmonic**. -/
theorem hessianTrace_kernelOmega (hn : 0 < n) (a b : Fin (n + n)) :
    hessianTrace (kernelOmega n a b) = 0 := by
  have hm : ((n + n : ℕ) : ℝ) ≠ 0 := by positivity
  have e : kernelOmega n a b = fun v => v a * v b +
      (-(if a = b then ((n + n : ℕ) : ℝ)⁻¹ else 0)) * euclideanNormSq v := by
    funext v
    simp only [kernelOmega]
    split_ifs <;> ring
  rw [e, hessianTrace_add_const_mul ((contDiff_apply ℝ (fun _ => ℝ) a).mul
    (contDiff_apply ℝ (fun _ => ℝ) b)) contDiff_euclideanNormSq, hessianTrace_coord_mul_coord,
    hessianTrace_euclideanNormSq]
  funext v
  by_cases h : a = b
  · subst h
    simp only [ite_true, Pi.zero_apply]
    field_simp
    ring
  · simp [h, Ne.symm h]

/-- **The principal value of `Ω_{ab}(ω)/r^{2n}`** (Horváth): its Fourier transform is
`−(πⁿ/n!) Ω_{ab}(ξ/|ξ|)`. -/
theorem hasPrincipalValueFourier_kernelOmega (hn : 0 < n) (a b : Fin (n + n)) :
    HasPrincipalValueFourier (n + n) (kernelOmega n a b)
      fun x => horvathConst (n + n) 2 * kernelOmega n a b x :=
  hasPrincipalValueFourier_harmonic (by omega) (by norm_num) (contDiff_kernelOmega a b)
    (kernelOmega_smul a b) (hessianTrace_kernelOmega hn a b)

private theorem horvathConst_two (n : ℕ) :
    horvathConst (n + n) 2 = -((Real.pi ^ n / n.factorial : ℝ) : ℂ) := by
  have h1 : ((n + n : ℕ) : ℝ) / 2 = (n : ℕ) := by push_cast; ring
  have h2 : (((n + n : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) / 2 = (n : ℝ) + 1 := by push_cast; ring
  rw [horvathConst, h1, h2, Real.rpow_natCast, Nat.cast_ofNat, div_self two_ne_zero, Real.Gamma_one,
    Real.Gamma_nat_eq_factorial, mul_one, neg_sq, Complex.I_sq, neg_one_mul]

variable (n) in
/-- The constant `i(n−1)!/πⁿ` of the kernel. -/
def kConst : ℂ := Complex.I * ((((n - 1).factorial : ℝ) / Real.pi ^ n : ℝ) : ℂ)

private theorem kConst_mul_horvathConst (hn : 0 < n) :
    kConst n * horvathConst (n + n) 2 = -(Complex.I / n) := by
  have hf : (n.factorial : ℝ) = n * (n - 1).factorial := by
    rw [← Nat.mul_factorial_pred hn.ne']; push_cast; ring
  have hp : (Real.pi : ℝ) ^ n ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hfa : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [kConst, horvathConst_two, hf]
  push_cast
  field_simp
  rw [neg_inj, div_mul_eq_div_div, div_self (by exact_mod_cast hfa)]

private theorem cliffordLift_lmul_smul (r : ℝ) (x : Cl) :
    cliffordLift (n + n) (Algebra.lmul ℝ Cl (r • x)) =
      (r : ℂ) • cliffordLift (n + n) (Algebra.lmul ℝ Cl x) := by
  rw [map_smul, cliffordLift_smul]

/-- **The symbol of `K` against the harmonic quadratics**: off the origin,
`i ξ̲|ξ̲/|ξ|² = ∑ₐ_b (i(n−1)!/πⁿ)(−πⁿ/n!)Ω_{ab}(ξ/|ξ|) Q_{ab} + (i/n)∑ⱼeⱼe_{n+j}`. -/
theorem kSymbol_eq_sum (hn : 0 < n) {ξ : 𝔼} (hξ : ξ ≠ 0) (w : CliffordC (n + n)) :
    (Complex.I • (hilbertSymbol (n + n) ξ * hilbertSymbol (n + n) (jRotVec ξ))) w =
      ∑ a, ∑ b, (kConst n * (horvathConst (n + n) 2 *
          kernelOmega n a b (euclideanSpaceEquiv (n + n) (‖ξ‖⁻¹ • ξ)))) •
        cliffordLift (n + n) (Algebra.lmul ℝ Cl (kernelQ n a b)) w +
        (Complex.I / n) • cliffordLift (n + n) (Algebra.lmul ℝ Cl (hermE n)) w := by
  set η := ‖ξ‖⁻¹ • ξ
  have hξ0 : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hη : ‖η‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξ0]
  have hξη : ξ = ‖ξ‖ • η := by rw [smul_smul, mul_inv_cancel₀ hξ0, one_smul]
  have hsum : ∑ a, ∑ b, (kConst n * (horvathConst (n + n) 2 *
        kernelOmega n a b (euclideanSpaceEquiv (n + n) η))) •
        cliffordLift (n + n) (Algebra.lmul ℝ Cl (kernelQ n a b)) w =
      (kConst n * horvathConst (n + n) 2) • cliffordLift (n + n) (Algebra.lmul ℝ Cl
        (∑ a, ∑ b, kernelOmega n a b (euclideanSpaceEquiv (n + n) η) • kernelQ n a b)) w := by
    simp only [map_sum, cliffordLift_lmul_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul,
      mul_assoc]
  have hnorm : euclideanNormSq (euclideanSpaceEquiv (n + n) η) = 1 := by
    rw [← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv, hη, one_pow]
  rw [hsum, sum_kernelOmega_smul, sum_smul_kernelQ', hnorm,
    ContinuousLinearEquiv.symm_apply_apply, kConst_mul_horvathConst hn, kSymbol_eq hξ w]
  have ha := lmulι_anticomm (n := n) (u := spatialVec ξ) (v := spatialVec (jRotVec ξ))
    (sum_spatialVec_mul_jRotVec ξ)
  have hl : lmulι (n + n) (spatialVec (jRotVec ξ)) * lmulι (n + n) (spatialVec ξ) =
      -Algebra.lmul ℝ Cl (ιJ (spatialVec ξ) * ιJ (spatialVec (jRotVec ξ))) := by
    have h2 : lmulι (n + n) (spatialVec (jRotVec ξ)) * lmulι (n + n) (spatialVec ξ) =
        -(lmulι (n + n) (spatialVec ξ) * lmulι (n + n) (spatialVec (jRotVec ξ))) :=
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans ha)
    rw [h2, map_mul]
    rfl
  rw [hl, hξη, spatialVec_mul_jRot_smul, ← hξη]
  simp only [map_neg, map_add, cliffordLift_lmul_smul, one_smul, neg_apply, add_apply, smul_apply]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hξ1 : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hξ0
  match_scalars
  · field_simp
  · field_simp
    ring

end Symbol

/-! ## The kernel on test functions -/

section Kernel

/-- `y ↦ |y|^{−m}Ω(y/|y|)φ(y)` is integrable off the ball of radius `ε > 0`. -/
private theorem integrableOn_weight_div_rpow {m : ℕ} {Ω : EuclideanPoint m → ℝ} (hΩ : Continuous Ω)
    {φ : EuclideanPoint m → ℝ} (hφ : Continuous φ) (hcs : HasCompactSupport φ) {ε : ℝ}
    (hε : 0 < ε) :
    IntegrableOn (fun y => euclideanNorm y ^ (-(m : ℝ)) * (Ω ((euclideanNorm y)⁻¹ • y) * φ y))
      {y | ε < euclideanNorm y} := by
  have hT : MeasurableSet {y : EuclideanPoint m | ε ≤ euclideanNorm y} :=
    measurableSet_le measurable_const continuous_euclideanNorm.measurable
  have hK : IsCompact (tsupport φ ∩ {y : EuclideanPoint m | ε ≤ euclideanNorm y}) :=
    hcs.isCompact.inter_right (isClosed_le continuous_const continuous_euclideanNorm)
  have hc : ContinuousOn (fun y => euclideanNorm y ^ (-(m : ℝ)) *
      (Ω ((euclideanNorm y)⁻¹ • y) * φ y)) {y : EuclideanPoint m | ε ≤ euclideanNorm y} := by
    intro y hy
    have hy0 : euclideanNorm y ≠ 0 := (lt_of_lt_of_le hε hy).ne'
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuous_euclideanNorm.continuousAt.rpow_const (Or.inl hy0)).mul
      ((hΩ.continuousAt.comp ((continuous_euclideanNorm.continuousAt.inv₀ hy0).smul
        continuousAt_id)).mul hφ.continuousAt)
  refine (((hc.mono inter_subset_right).integrableOn_compact hK).of_forall_sdiff_eq_zero hT
    fun y hy => ?_).mono_set fun y (hy : ε < euclideanNorm y) => le_of_lt hy
  have : y ∉ tsupport φ := fun h => hy.2 ⟨h, hy.1⟩
  rw [image_eq_zero_of_notMem_tsupport this, mul_zero, mul_zero]

/-- The Schwartz function `x ↦ φ(x)w` of a real test function `φ` and `w ∈ ℂ_{m+1}`. -/
def testClifford {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (w : CliffordC m) : 𝓢(EuclideanSpace ℝ (Fin m), CliffordC m) :=
  (testSchwartz hφ hcs).postcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight w)

theorem testClifford_apply {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (w : CliffordC m) (x : EuclideanSpace ℝ (Fin m)) :
    testClifford hφ hcs w x = ((φ (euclideanSpaceEquiv m x) : ℝ) : ℂ) • w := by
  simp [testClifford, SchwartzMap.postcompCLM_apply, testSchwartz_apply]

private theorem fourier_testClifford {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (w : CliffordC m) (ξ : EuclideanSpace ℝ (Fin m)) :
    𝓕 (testClifford hφ hcs w) ξ = 𝓕 (testSchwartz hφ hcs : EuclideanSpace ℝ (Fin m) → ℂ) ξ • w := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, ← integral_smul_const]
  congr 1
  funext x
  rw [testClifford_apply, testSchwartz_apply, Circle.smul_def, Circle.smul_def, smul_smul,
    smul_eq_mul]

/-- `𝓕⁻(c h)` against a constant vector. -/
private theorem fourierInv_mul_smul {m : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (c : ℂ) (h : EuclideanSpace ℝ (Fin m) → ℂ) (v : F)
    (y : EuclideanSpace ℝ (Fin m)) :
    𝓕⁻ (fun ξ => (c * h ξ) • v) y = (c * 𝓕⁻ h y) • v := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_const_mul, ← integral_smul_const]
  congr 1
  funext ξ
  rw [smul_smul, smul_eq_mul]
  ring_nf

private theorem fourierInv_fourier_testSchwartz {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (y : EuclideanSpace ℝ (Fin m)) :
    𝓕⁻ (𝓕 (testSchwartz hφ hcs : EuclideanSpace ℝ (Fin m) → ℂ)) y =
      ((φ (euclideanSpaceEquiv m y) : ℝ) : ℂ) := by
  have h : 𝓕⁻ (𝓕 (testSchwartz hφ hcs)) = testSchwartz hφ hcs :=
    FourierTransform.fourierInv_fourier_eq _
  have h2 := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) => g y) h
  simp only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] at h2
  rw [h2, testSchwartz_apply]

variable {n : ℕ}

local notation "Cl" => EuclideanCliffordAlgebra (n + n + 1)

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))

/-- **The kernel of `K`** [BDKDeSDeSS07, p. 8], corrected: for `ψ(x) = φ(x)w`, `φ` a real test
function, `w ∈ ℂ_{2n+1}`, almost everywhere

`𝒦ψ(y) = lim_{ε→0⁺} i(n−1)!/πⁿ ∫_{|u|>ε} (n X̲X̲|/|X̲|^{2n+2} + ∑ⱼeⱼe_{n+j}/|X̲|^{2n}) ψ(y − u) du
  + (i/n)∑ⱼeⱼe_{n+j} ψ(y)`, `X̲ = u`. -/
theorem tendsto_kernelPrinted (hn : 0 < n) {φ : EuclideanPoint (n + n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (w : CliffordC (n + n)) :
    ∀ᵐ y : 𝔼, Tendsto (fun ε : ℝ => kConst n •
        ∫ u in {u : EuclideanPoint (n + n) | ε < euclideanNorm u},
          cliffordLift (n + n) (Algebra.lmul ℝ Cl (kernelPrinted n u))
            (((φ (euclideanSpaceEquiv (n + n) y - u) : ℝ) : ℂ) • w)) (𝓝[>] 0)
      (𝓝 ((kOp (hilbertXL2 n) (hilbertXJL2 n) ((testClifford hφ hcs w).toLp 2) :
          𝔼 → CliffordC (n + n)) y -
        (Complex.I / n) • cliffordLift (n + n) (Algebra.lmul ℝ Cl (hermE n))
          (((φ (euclideanSpaceEquiv (n + n) y) : ℝ) : ℂ) • w))) := by
  set f := testClifford hφ hcs w
  set F : 𝔼 → ℂ := 𝓕 (testSchwartz hφ hcs : 𝔼 → ℂ)
  set v : Fin (n + n) → Fin (n + n) → CliffordC (n + n) := fun a b =>
    cliffordLift (n + n) (Algebra.lmul ℝ Cl (kernelQ n a b)) w
  set v0 := cliffordLift (n + n) (Algebra.lmul ℝ Cl (hermE n)) w
  set g : Fin (n + n) → Fin (n + n) → 𝔼 → ℂ := fun a b ξ =>
    horvathConst (n + n) 2 * kernelOmega n a b (euclideanSpaceEquiv (n + n) (‖ξ‖⁻¹ • ξ)) * F ξ
  have hS := ((isL2Symbol_hilbertSymbol (m := n + n)).mul (isL2Symbol_hilbertJ (n := n))).const_smul
    Complex.I
  have h1 : (kOp (hilbertXL2 n) (hilbertXJL2 n) (f.toLp 2) : 𝔼 → CliffordC (n + n)) =ᵐ[volume]
      𝓕⁻ (fun ξ => (Complex.I • (hilbertSymbol (n + n) ξ * hilbertSymbol (n + n) (jRotVec ξ)))
        (𝓕 f ξ)) := by
    rw [kOp_hilbertX_eq]
    exact coeFn_opFourierMultiplierL2_schwartz hS f
  have hg : ∀ a b, Integrable (g a b) := fun a b => by
    have := (integrable_sphereWeight_mul_schwartz (contDiff_kernelOmega (n := n) a b).continuous
      (𝓕 (testSchwartz hφ hcs))).const_mul (horvathConst (n + n) 2)
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    simp only [g, F, SchwartzMap.fourier_coe, mul_assoc]
  have hF : Integrable F := by
    simpa only [F, SchwartzMap.fourier_coe] using (𝓕 (testSchwartz hφ hcs)).integrable
  have hae : (fun ξ => (Complex.I • (hilbertSymbol (n + n) ξ * hilbertSymbol (n + n) (jRotVec ξ)))
      (𝓕 f ξ)) =ᵐ[volume] fun ξ => (∑ a, ∑ b, (kConst n * g a b ξ) • v a b) +
        (Complex.I / n * F ξ) • v0 := by
    filter_upwards [ae_ne_zero (m := n + n) (by omega)] with ξ hξ
    rw [show 𝓕 f ξ = F ξ • w from fourier_testClifford hφ hcs w ξ, map_smul,
      kSymbol_eq_sum hn hξ w, smul_add, Finset.smul_sum, smul_smul]
    simp only [Finset.smul_sum, smul_smul, g, v, v0]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    ring
    ring_nf
  have hsumint : Integrable fun ξ => ∑ a, ∑ b, (kConst n * g a b ξ) • v a b :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      ((hg a b).const_mul _).smul_const _
  have key : ∀ y, 𝓕⁻ (fun ξ => (Complex.I • (hilbertSymbol (n + n) ξ *
      hilbertSymbol (n + n) (jRotVec ξ))) (𝓕 f ξ)) y =
      kConst n • (∑ a, ∑ b, 𝓕⁻ (g a b) y • v a b) +
        (Complex.I / n) • (((φ (euclideanSpaceEquiv (n + n) y) : ℝ) : ℂ) • v0) := fun y => by
    have e1 : 𝓕⁻ (fun ξ => (Complex.I • (hilbertSymbol (n + n) ξ *
        hilbertSymbol (n + n) (jRotVec ξ))) (𝓕 f ξ)) y = 𝓕⁻ (fun ξ =>
          (∑ a, ∑ b, (kConst n * g a b ξ) • v a b) + (Complex.I / n * F ξ) • v0) y := by
      simp only [Real.fourierInv_eq']
      exact integral_congr_ae (hae.mono fun ξ h => by simp only at h ⊢; rw [h])
    rw [e1, fourierInv_add_of_integrable hsumint ((hF.const_mul _).smul_const _),
      fourierInv_sum_of_integrable _ fun a _ => integrable_finsetSum _ fun b _ =>
        ((hg a b).const_mul _).smul_const _]
    have hFy : 𝓕⁻ F y = ((φ (euclideanSpaceEquiv (n + n) y) : ℝ) : ℂ) :=
      fourierInv_fourier_testSchwartz hφ hcs y
    simp only [fun a => fourierInv_sum_of_integrable (f := fun b ξ => (kConst n * g a b ξ) • v a b)
      Finset.univ (fun b _ => ((hg a b).const_mul _).smul_const _) y, fourierInv_mul_smul, hFy,
      Finset.smul_sum, smul_smul]
  filter_upwards [h1] with y hy
  rw [hy, key, map_smul, add_sub_cancel_right]
  have hint : ∀ ε, 0 < ε → ∫ u in {u : EuclideanPoint (n + n) | ε < euclideanNorm u},
      cliffordLift (n + n) (Algebra.lmul ℝ Cl (kernelPrinted n u))
        (((φ (euclideanSpaceEquiv (n + n) y - u) : ℝ) : ℂ) • w) =
      ∑ a, ∑ b, (((∫ u in {u : EuclideanPoint (n + n) | ε < euclideanNorm u},
        euclideanNorm u ^ (-((n + n : ℕ) : ℝ)) * (kernelOmega n a b ((euclideanNorm u)⁻¹ • u) *
          φ (euclideanSpaceEquiv (n + n) y - u)) : ℝ) : ℂ) • v a b) := fun ε hε => by
    have hS : MeasurableSet {u : EuclideanPoint (n + n) | ε < euclideanNorm u} :=
      measurableSet_lt measurable_const continuous_euclideanNorm.measurable
    have hI : ∀ a b, IntegrableOn (fun u : EuclideanPoint (n + n) =>
        euclideanNorm u ^ (-((n + n : ℕ) : ℝ)) * (kernelOmega n a b ((euclideanNorm u)⁻¹ • u) *
          φ (euclideanSpaceEquiv (n + n) y - u))) {u | ε < euclideanNorm u} := fun a b =>
      integrableOn_weight_div_rpow (contDiff_kernelOmega a b).continuous
        (contDiff_reflect hφ _).continuous (hasCompactSupport_reflect hcs _) hε
    have hpt : ∀ u ∈ {u : EuclideanPoint (n + n) | ε < euclideanNorm u},
        cliffordLift (n + n) (Algebra.lmul ℝ Cl (kernelPrinted n u))
          (((φ (euclideanSpaceEquiv (n + n) y - u) : ℝ) : ℂ) • w) =
        ∑ a, ∑ b, ((euclideanNorm u ^ (-((n + n : ℕ) : ℝ)) * (kernelOmega n a b
          ((euclideanNorm u)⁻¹ • u) * φ (euclideanSpaceEquiv (n + n) y - u)) : ℝ) : ℂ) • v a b :=
      fun u (hu : ε < euclideanNorm u) => by
        rw [kernelPrinted_eq (lt_trans hε hu)]
        simp only [map_sum, map_smul, cliffordLift_smul, sum_apply, smul_apply, Finset.smul_sum,
          smul_smul, v]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        push_cast
        ring_nf
    have hIc : ∀ a b, IntegrableOn (fun u : EuclideanPoint (n + n) =>
        ((euclideanNorm u ^ (-((n + n : ℕ) : ℝ)) * (kernelOmega n a b ((euclideanNorm u)⁻¹ • u) *
          φ (euclideanSpaceEquiv (n + n) y - u)) : ℝ) : ℂ)) {u | ε < euclideanNorm u} :=
      fun a b => by exact (hI a b).ofReal
    rw [setIntegral_congr_fun hS hpt]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (hIc a b).smul_const _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hIc a b).smul_const _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_smul_const, integral_complex_ofReal]
  refine Tendsto.congr' (Filter.EventuallyEq.symm ?_) ((tendsto_finsetSum _ fun a _ =>
    tendsto_finsetSum _ fun b _ => (((hasPrincipalValueFourier_kernelOmega hn a b).tendsto_fourierInv
      hφ hcs y).smul_const (v a b))).const_smul (kConst n))
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [hint ε hε]

end Kernel

/-! ## The printed kernel fails -/

section Printed

private theorem cliffordLift_injective (m : ℕ) : Function.Injective (cliffordLift m) := by
  intro L M h
  rw [cliffordLift_apply, cliffordLift_apply] at h
  have h1 := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset (Fin (m + 1)))).injective h
  refine (LinearMap.toMatrixAlgEquiv (euclideanCliffordBasis (m + 1))).injective ?_
  ext A B
  have := congrFun (congrFun h1 A) B
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.coe_algebraMap,
    Complex.ofReal_inj] using this

variable {n : ℕ}

local notation "Cl" => EuclideanCliffordAlgebra (n + n + 1)

local notation "ιJ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1))

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))

/-- **`∑ⱼ eⱼe_{n+j} ≠ 0`**: conjugating by `e₁` flips the sign of every term but the first. -/
theorem hermE_ne_zero (hn : 0 < n) : hermE n ≠ 0 := by
  set j0 : Fin n := ⟨0, hn⟩
  set g := ιJ (standardBasisVector (Fin.castAdd n j0).succ)
  set T : Fin n → Cl := fun j => ιJ (standardBasisVector (Fin.castAdd n j).succ) *
    ιJ (standardBasisVector (Fin.natAdd n j).succ)
  have hg : g * g = -1 := euclideanCliffordGenerator_sq _
  have hT : ∀ j, g * T j * g + T j = if j = j0 then (2 : ℝ) • T j0 else 0 := fun j => by
    split_ifs with hj
    · subst hj
      simp only [T, g]
      rw [show ιJ (standardBasisVector (Fin.castAdd n j0).succ) *
          (ιJ (standardBasisVector (Fin.castAdd n j0).succ) *
            ιJ (standardBasisVector (Fin.natAdd n j0).succ)) *
          ιJ (standardBasisVector (Fin.castAdd n j0).succ) =
        (ιJ (standardBasisVector (Fin.castAdd n j0).succ) *
          ιJ (standardBasisVector (Fin.castAdd n j0).succ)) *
          (ιJ (standardBasisVector (Fin.natAdd n j0).succ) *
            ιJ (standardBasisVector (Fin.castAdd n j0).succ)) by noncomm_ring,
        ι_std_mul_ι_std_anticomm (castAdd_succ_ne_natAdd_succ j0 j0).symm]
      change (euclideanCliffordGenerator _ * euclideanCliffordGenerator _) * _ + _ = _
      rw [euclideanCliffordGenerator_sq, two_smul]
      noncomm_ring
    · have h1 : (Fin.castAdd n j0).succ ≠ (Fin.castAdd n j).succ := fun e =>
        hj (Fin.castAdd_injective _ _ (Fin.succ_injective _ e)).symm
      have h2 := castAdd_succ_ne_natAdd_succ j0 j
      simp only [T, g]
      rw [show ιJ (standardBasisVector (Fin.castAdd n j0).succ) *
          (ιJ (standardBasisVector (Fin.castAdd n j).succ) *
            ιJ (standardBasisVector (Fin.natAdd n j).succ)) *
          ιJ (standardBasisVector (Fin.castAdd n j0).succ) =
        (ιJ (standardBasisVector (Fin.castAdd n j0).succ) *
          ιJ (standardBasisVector (Fin.castAdd n j).succ)) *
          (ιJ (standardBasisVector (Fin.natAdd n j).succ) *
            ιJ (standardBasisVector (Fin.castAdd n j0).succ)) by noncomm_ring,
        ι_std_mul_ι_std_anticomm h1, ι_std_mul_ι_std_anticomm h2.symm]
      rw [show -(ιJ (standardBasisVector (Fin.castAdd n j).succ) *
          ιJ (standardBasisVector (Fin.castAdd n j0).succ)) *
          -(ιJ (standardBasisVector (Fin.castAdd n j0).succ) *
            ιJ (standardBasisVector (Fin.natAdd n j).succ)) =
        ιJ (standardBasisVector (Fin.castAdd n j).succ) *
          (ιJ (standardBasisVector (Fin.castAdd n j0).succ) *
            ιJ (standardBasisVector (Fin.castAdd n j0).succ)) *
          ιJ (standardBasisVector (Fin.natAdd n j).succ) by noncomm_ring]
      change _ * (euclideanCliffordGenerator _ * euclideanCliffordGenerator _) * _ + _ = _
      rw [euclideanCliffordGenerator_sq]
      noncomm_ring
  have hsum : g * hermE n * g + hermE n = (2 : ℝ) • T j0 := by
    have e : g * hermE n * g + hermE n = ∑ j, (g * T j * g + T j) := by
      rw [hermE, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [e, Finset.sum_congr rfl fun j _ => hT j, Finset.sum_ite_eq' Finset.univ j0]
    simp only [Finset.mem_univ, ite_true]
  intro h0
  rw [h0, mul_zero, zero_mul, add_zero] at hsum
  have hT0 : T j0 = 0 := by
    have := congrArg (fun x => (1 / 2 : ℝ) • x) hsum
    simpa [smul_smul] using this.symm
  have hTT : T j0 * T j0 = -1 := by
    simp only [T]
    rw [show ιJ (standardBasisVector (Fin.castAdd n j0).succ) *
        ιJ (standardBasisVector (Fin.natAdd n j0).succ) *
        (ιJ (standardBasisVector (Fin.castAdd n j0).succ) *
          ιJ (standardBasisVector (Fin.natAdd n j0).succ)) =
      ιJ (standardBasisVector (Fin.castAdd n j0).succ) *
        (ιJ (standardBasisVector (Fin.natAdd n j0).succ) *
          ιJ (standardBasisVector (Fin.castAdd n j0).succ)) *
        ιJ (standardBasisVector (Fin.natAdd n j0).succ) by noncomm_ring,
      ι_std_mul_ι_std_anticomm (castAdd_succ_ne_natAdd_succ j0 j0).symm]
    change euclideanCliffordGenerator _ * -(euclideanCliffordGenerator _ *
      euclideanCliffordGenerator _) * euclideanCliffordGenerator _ = _
    rw [mul_neg, neg_mul, ← mul_assoc, euclideanCliffordGenerator_sq, mul_assoc,
      euclideanCliffordGenerator_sq]
    noncomm_ring
  rw [hT0, mul_zero] at hTT
  exact euclideanClifford_one_ne_zero (neg_eq_zero.1 hTT.symm)

private theorem exists_cliffordLift_hermE_ne_zero (hn : 0 < n) :
    ∃ w : CliffordC (n + n), cliffordLift (n + n) (Algebra.lmul ℝ Cl (hermE n)) w ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  have h : cliffordLift (n + n) (Algebra.lmul ℝ Cl (hermE n)) = cliffordLift (n + n) 0 :=
    ContinuousLinearMap.ext fun w => by rw [hne w, map_zero, zero_apply]
  have h1 : (Algebra.lmul ℝ Cl (hermE n)) 1 = (0 : Module.End ℝ Cl) 1 := by
    rw [cliffordLift_injective (n + n) h]
  rw [LinearMap.zero_apply] at h1
  change hermE n * 1 = 0 at h1
  rw [mul_one] at h1
  exact hermE_ne_zero hn h1

/-- **The printed kernel fails** [BDKDeSDeSS07, p. 8]: `𝒦ψ = K ∗ ψ` with the printed
`K(X̲) = i(n−1)!/πⁿ Pv(n X̲X̲|/|X̲|^{2n+2} + ∑ⱼeⱼe_{n+j}/|X̲|^{2n})` does not hold on every test
function; the point mass `(i/n)∑ⱼeⱼe_{n+j} δ` is missing (`tendsto_kernelPrinted`). -/
theorem not_forall_tendsto_kernelPrinted (hn : 0 < n) :
    ¬ ∀ (φ : EuclideanPoint (n + n) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
      (w : CliffordC (n + n)), ∀ᵐ y : 𝔼, Tendsto (fun ε : ℝ => kConst n •
        ∫ u in {u : EuclideanPoint (n + n) | ε < euclideanNorm u},
          cliffordLift (n + n) (Algebra.lmul ℝ Cl (kernelPrinted n u))
            (((φ (euclideanSpaceEquiv (n + n) y - u) : ℝ) : ℂ) • w)) (𝓝[>] 0)
        (𝓝 ((kOp (hilbertXL2 n) (hilbertXJL2 n) ((testClifford hφ hcs w).toLp 2) :
          𝔼 → CliffordC (n + n)) y)) := by
  intro h
  obtain ⟨w, hw⟩ := exists_cliffordLift_hermE_ne_zero hn
  let b : ContDiffBump (0 : 𝔼) := ⟨1, 2, one_pos, one_lt_two⟩
  set φ : EuclideanPoint (n + n) → ℝ := fun u => b ((euclideanSpaceEquiv (n + n)).symm u)
  have hφ : ContDiff ℝ ∞ φ := b.contDiff.comp (euclideanSpaceEquiv (n + n)).symm.contDiff
  have hcs : HasCompactSupport φ :=
    b.hasCompactSupport.comp_homeomorph (euclideanSpaceEquiv (n + n)).symm.toHomeomorph
  have h3 : (fun y : 𝔼 => φ (euclideanSpaceEquiv (n + n) y)) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [h φ hφ hcs w, tendsto_kernelPrinted hn hφ hcs w] with y hy1 hy2
    have e := tendsto_nhds_unique hy1 hy2
    rw [eq_sub_iff_add_eq, add_eq_left, map_smul, smul_smul] at e
    rcases smul_eq_zero.1 e with e | e
    · have hI : Complex.I / n ≠ 0 := div_ne_zero Complex.I_ne_zero (by exact_mod_cast hn.ne')
      exact_mod_cast (mul_eq_zero.1 e).resolve_left hI
    · exact absurd e hw
  have hc : Continuous fun y : 𝔼 => φ (euclideanSpaceEquiv (n + n) y) :=
    hφ.continuous.comp (euclideanSpaceEquiv (n + n)).continuous
  have h4 := congrFun ((hc.ae_eq_iff_eq volume continuous_const).1 h3) 0
  simp only [φ, map_zero] at h4
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at h4
  exact one_ne_zero h4

end Printed

end CliffordAnalysis
