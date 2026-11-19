/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.InnerFlux

/-!
# The derivatives of the Cauchy kernel through harmonic polynomials

[BDS82, 11.4.4, pp. 79–81]: the derivatives `W_{l₁…lₖ} = (−1)ᵏ ∂_{x_{l₁}} ⋯ ∂_{x_{lₖ}} E` of the
Cauchy kernel are `D̄[H_{l₁…lₖ}/|x|^{m+2k−1}]`, `H_{l₁…lₖ}` a real spherical harmonic of order
`k`, and `W_{l₁…lₖ} = H_{k+1}/|x|^{m+2k+1}` with `H_{k+1}` a harmonic homogeneous polynomial of
degree `k + 1` with values in `span{e₀, …, e_m}` and
`D H_{k+1} = (m + 2k + 1) x H_{k+1}/|x|²`, `H_{k+1} D = (m + 2k + 1) H_{k+1} x/|x|²`.

In this library's model, `ℝⁿ` with `Cl_{0,n}`, `n = m + 1 ≥ 3`, the kernel is
`E(x) = x/|x|ⁿ = −(n − 2)⁻¹ D |x|^{2−n}`, the Dirac operator `D = ∑ⱼ eⱼ ∂ⱼ`, and the derivatives
are `∂ᵢ E = ∂_{i₀} ⋯ ∂_{i_{k−1}} E` (`smoothPartialWord` of the word `i`, the `cauchyKernelPartial` of
`FunctionTheory/OuterBasis.lean`). With `|x|^{−b}` for `(∑ xⱼ²)^{−b/2}`:

* `smoothScalarPartialWord_radialPower` — **`∂ᵢ |x|^{2−n} = Hᵢ(x)/|x|^{n+2k−2}`** off the origin, `Hᵢ`
  (`cauchyKernelHarmonicPoly`) real, homogeneous of degree `k` and harmonic
  (`isHomogeneous_cauchyKernelHarmonicPoly`, `scalarLaplacian_cauchyKernelHarmonicPoly`).
* `smoothPartialWord_cauchyKernel_eq_dirac` — **`∂ᵢ E = −(n − 2)⁻¹ D gᵢ`**,
  `gᵢ = Hᵢ/|x|^{n+2k−2}`.
* `smoothPartialWord_cauchyKernel` — **`∂ᵢ E = H_{k+1}/|x|^{n+2k} = ∑ⱼ Hᵢⱼ(x)/|x|^{n+2k} eⱼ`**, the
  `Hᵢⱼ` (`cauchyKernelOuterPoly`) real, homogeneous of degree `k + 1` and harmonic, so `H_{k+1}`
  takes values in `span{e₁, …, eₙ}`.
* `euclideanNormSq_smul_smoothDirac_cauchyKernelOuterFn`,
  `euclideanNormSq_smul_smoothRightDirac_cauchyKernelOuterFn` —
  **`|x|² D H_{k+1} = (n + 2k) x H_{k+1}` and `|x|² H_{k+1} D = (n + 2k) H_{k+1} x`**: `H_{k+1}`
  is not monogenic.

The section on 11.5.3 (ii):

* `ballFluxMul_laurentKernel_eq_ite` — **the orthogonality relation** [BDS82, 11.5.3 (ii),
  p. 83]: for `V` entire monogenic and homogeneous of degree `l`, `(−σ⁻¹) ∫_{|y|=R} qₜ(x, y) dσ_y
  V(y) = δₜₗ V(x)`, `qₜ(x, y)` the `t`-th term of the expansion `E(y − x) = ∑ₜ qₜ(x, y)`
  (`laurentKernel`, `hasSum_laurentKernel`). The kernel is `qₜ(x, y) = ∑ᵢ (∏ⱼ −x_{iⱼ})/t! ∂ᵢ E(y)`
  (`laurentKernel_eq_sum_iteratedFDeriv`), the flux is linear in it (`ballFluxMul_sum_smul_left`),
  and the fluxes of the `∂ᵢ E` against `V` are those of `FunctionTheory/InnerFlux.lean`. The source
  substitutes the particular inner spherical monogenic `K_{l,m+1,u}/|u|^{m+1}` into (11.14); here
  any entire homogeneous monogenic `V`, and the source's normalized kernel `(1/ω_{m+1}) C(k+m−1,
  k+1) K_{k,m+1,y}(x)/|y|^{m+k}` is the library's `qₜ(x, y)` with the factor `−σ⁻¹` of its
  fundamental solution.

## The argument

Everything is a polynomial identity. One derivative of `P |x|^{−b}` is `T_b^i P |x|^{−(b+2)}`,
`T_b^i P = |x|² ∂ᵢ P − b xᵢ P` (`radialPartialStep`, `hasDerivAt_radialFn_update`), so the
`k`-th derivatives of `|x|^{2−n}` and of the coordinates `xⱼ |x|^{−n}` of `E` are iterated steps
(`radialPartialWord`). For `P` homogeneous of degree `d` and `b = n + 2d − 2`,
`Δ(T_b^i P) = (2n + 4(d − 1) − 2b) ∂ᵢ P + |x|² ∂ᵢ ΔP − b xᵢ ΔP` (Euler's identity), which vanishes
with `ΔP`: this is the source's `Δ(H/|x|^{m+2k−1}) = ΔH/|x|^{m+2k−1}`, here without the harmonicity
of `g`. The steps commute, `T_{b+2}^i T_b^j = T_{b+2}^j T_b^i` (`radialPartialStep_comm`), so
`∂ᵢ E` and `D gᵢ` have the same polynomials. The matrix `|x|² ∂ₐ Hᵢⱼ − (n + 2k) xₐ Hᵢⱼ` is
`−(n − 2)⁻¹ T_{b+2}^a T_b^j Hᵢ`, symmetric, with trace `b (b + 2 − n − 2k) |x|² Hᵢ = 0`
(`sum_radialPartialStep_radialPartialStep`); its frame contraction `∑ₐⱼ Mₐⱼ eₐeⱼ = −∑ₐ Mₐₐ`
gives the last two identities.

## Deviations

The source works on `ℝ^{m+1}` with `e₀ = 1`, `E(x) = x̄/(ω_{m+1}|x|^{m+1})` and `D̄`; here
`n = m + 1`, `E(x) = x/|x|ⁿ` (`−A_n` times the kernel of [DSS92], see `Smooth/CauchyKernel.lean`)
and `D` replaces `D̄`, so the constant `(−1)^{k+1}/((m − 1) ω_{m+1})` becomes `−(n − 2)⁻¹` and the
sign `(−1)ᵏ` of `W` is dropped. The polynomials are given explicitly as iterated steps; the
source's `H_{k+1} = |x|² D̄ H − (m + 2k − 1) x̄ H` is the vector `(T_b^j Hᵢ)ⱼ` up to the same
constant. In the summary line of p. 80 the exponent is printed `m + 2 − 1`; the derivation two
lines above it has `m + 2k − 1`, used here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Filter Topology MeasureTheory Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- One step of the derivatives of `P(x)/|x|^b`:
`∂ᵢ (P |x|^{−b}) = (|x|² ∂ᵢ P − b xᵢ P) |x|^{−(b+2)}`. -/
def radialPartialStep (b : ℝ) (i : Fin n) (P : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  scalarRadiusSq n * pderiv i P - C b * X i * P

@[deprecated (since := "2026-11-18")] alias normSqPoly := scalarRadiusSq
@[deprecated (since := "2026-11-18")] alias pderiv_normSqPoly := ClassicalAnalysis.pderiv_polyRadiusSq
@[deprecated (since := "2026-11-18")] alias eval_normSqPoly := eval_scalarRadiusSq
@[deprecated (since := "2026-11-18")] alias isHomogeneous_normSqPoly :=
  ClassicalAnalysis.isHomogeneous_polyRadiusSq

/-- The step is linear over constants. -/
theorem radialPartialStep_C_mul (b c : ℝ) (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    radialPartialStep b i (C c * P) = C c * radialPartialStep b i P := by
  simp only [radialPartialStep, Derivation.leibniz, pderiv_C, smul_eq_mul]
  ring

/-- The step raises the degree of a homogeneous polynomial by one. -/
theorem isHomogeneous_radialPartialStep {P : MvPolynomial (Fin n) ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d)
    (b : ℝ) (i : Fin n) : (radialPartialStep b i P).IsHomogeneous (d + 1) := by
  unfold CliffordAnalysis.radialPartialStep
  have h2 : (C b * X i * P).IsHomogeneous (d + 1) := by
    have := ((isHomogeneous_C (Fin n) b).mul (isHomogeneous_X ℝ i)).mul hP
    simpa [add_comm] using this
  refine IsHomogeneous.sub ?_ h2
  rcases d with _ | d
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
    rw [hP, pderiv_C, mul_zero]
    exact isHomogeneous_zero _ _ _
  · have := (ClassicalAnalysis.isHomogeneous_polyRadiusSq (𝕜 := ℝ)).mul (hP.pderiv (i := i))
    rwa [show 2 + (d + 1 - 1) = d + 1 + 1 by omega] at this

/-- Two steps commute: the polynomials of `∂ᵢ ∂ⱼ (P |x|^{−b})` and `∂ⱼ ∂ᵢ (P |x|^{−b})` agree. -/
theorem radialPartialStep_comm (b : ℝ) (i j : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    radialPartialStep (b + 2) i (radialPartialStep b j P) =
      radialPartialStep (b + 2) j (radialPartialStep b i P) := by
  classical
  simp only [radialPartialStep, map_sub, Derivation.leibniz, ClassicalAnalysis.pderiv_polyRadiusSq, pderiv_C, pderiv_X,
    smul_eq_mul, mvPolynomial_pderiv_comm i j P, C_add, show (C 2 : MvPolynomial (Fin n) ℝ) = 2 from
      map_ofNat C 2]
  by_cases hij : i = j
  · subst hij; ring
  · simp only [Pi.single_apply, hij, Ne.symm hij, ite_false]
    ring

/-- The Laplacian of `|x|² Q`: `Δ(|x|² Q) = 2n Q + 4 ∑ⱼ xⱼ ∂ⱼ Q + |x|² Δ Q`. -/
theorem scalarLaplacian_scalarRadiusSq_mul (Q : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian (scalarRadiusSq n * Q) =
      C (2 * n : ℝ) * Q + 4 * ∑ j, X j * pderiv j Q + scalarRadiusSq n * scalarLaplacian Q := by
  classical
  simp only [scalarLaplacian_apply, Derivation.leibniz, ClassicalAnalysis.pderiv_polyRadiusSq, smul_eq_mul, map_add,
    pderiv_X, Pi.single_eq_same]
  rw [Finset.mul_sum, Finset.mul_sum, show C (2 * n : ℝ) * Q = ∑ _k : Fin n, 2 * Q from ?_,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : pderiv j (2 : MvPolynomial (Fin n) ℝ) = 0 := by
      rw [show (2 : MvPolynomial (Fin n) ℝ) = C 2 from (map_ofNat C 2).symm, pderiv_C]
    rw [h2]
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, map_mul, map_natCast,
      show (C 2 : MvPolynomial (Fin n) ℝ) = 2 from map_ofNat C 2]
    ring

@[deprecated (since := "2026-11-18")]
alias scalarLaplacian_normSqPoly_mul := scalarLaplacian_scalarRadiusSq_mul


/-- **The step keeps harmonic polynomials harmonic** for the exponent `b = n + 2d − 2`: for `P`
homogeneous of degree `d` with `Δ P = 0`,
`Δ(|x|² ∂ᵢ P − b xᵢ P) = (2n + 4(d − 1) − 2b) ∂ᵢ P = 0`. -/
theorem scalarLaplacian_radialPartialStep {P : MvPolynomial (Fin n) ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) (hΔ : scalarLaplacian P = 0) (i : Fin n) :
    scalarLaplacian (radialPartialStep ((n : ℝ) + 2 * d - 2) i P) = 0 := by
  have hΔi : scalarLaplacian (pderiv i P) = 0 := by
    rw [scalarLaplacian_apply] at hΔ ⊢
    rw [show ∑ j, pderiv j (pderiv j (pderiv i P)) = pderiv i (∑ j, pderiv j (pderiv j P)) by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mvPolynomial_pderiv_comm j i, mvPolynomial_pderiv_comm j i], hΔ, map_zero]
  rw [radialPartialStep, map_sub, mul_assoc, C_mul', map_smul, scalarLaplacian_scalarRadiusSq_mul,
    scalarLaplacian_X_mul, hΔi, hΔ, mul_zero, mul_zero, add_zero, add_zero, smul_eq_C_mul]
  rcases d with _ | e
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
    rw [hP, pderiv_C]
    simp
  · have hE := (hP.pderiv (i := i)).sum_X_mul_pderiv
    rw [show e + 1 - 1 = e by omega] at hE
    rw [hE, nsmul_eq_mul]
    simp only [map_sub, map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_one, C_1,
      show (C 2 : MvPolynomial (Fin n) ℝ) = 2 from map_ofNat C 2]
    ring

/-- The iterated steps, ordered as `smoothPartialWord (List.ofFn i)`: `i 0` is applied last. -/
def radialPartialWord (b : ℝ) : {k : ℕ} → (Fin k → Fin n) → MvPolynomial (Fin n) ℝ →
    MvPolynomial (Fin n) ℝ
  | 0, _, P => P
  | k + 1, i, P => radialPartialStep (b + 2 * k) (i 0) (radialPartialWord b (Fin.tail i) P)

@[deprecated (since := "2026-11-18")] alias radialPartialIter := radialPartialWord

/-- `k` steps raise the degree of a homogeneous polynomial by `k`. -/
theorem isHomogeneous_radialPartialWord {P : MvPolynomial (Fin n) ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) (b : ℝ) :
    ∀ {k : ℕ} (i : Fin k → Fin n), (radialPartialWord b i P).IsHomogeneous (d + k)
  | 0, _ => hP
  | k + 1, i => by
    have := isHomogeneous_radialPartialStep (isHomogeneous_radialPartialWord hP b (Fin.tail i))
      (b + 2 * k) (i 0)
    rwa [← add_assoc]

@[deprecated (since := "2026-11-18")]
alias isHomogeneous_radialPartialIter := isHomogeneous_radialPartialWord

/-- **`k` steps keep harmonic polynomials harmonic**, starting from the exponent `n + 2d − 2`. -/
theorem scalarLaplacian_radialPartialWord {P : MvPolynomial (Fin n) ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) (hΔ : scalarLaplacian P = 0) :
    ∀ {k : ℕ} (i : Fin k → Fin n),
      scalarLaplacian (radialPartialWord ((n : ℝ) + 2 * d - 2) i P) = 0
  | 0, _ => hΔ
  | k + 1, i => by
    have h := scalarLaplacian_radialPartialStep (isHomogeneous_radialPartialWord hP
      ((n : ℝ) + 2 * d - 2) (Fin.tail i)) (scalarLaplacian_radialPartialWord hP hΔ (Fin.tail i))
      (i 0)
    rw [radialPartialWord]
    convert h using 3
    push_cast
    ring

@[deprecated (since := "2026-11-18")]
alias scalarLaplacian_radialPartialIter := scalarLaplacian_radialPartialWord

/-- The iterated steps are linear over constants. -/
theorem radialPartialWord_C_mul (b c : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    ∀ {k : ℕ} (i : Fin k → Fin n), radialPartialWord b i (C c * P) = C c * radialPartialWord b i P
  | 0, _ => rfl
  | k + 1, i => by
    rw [radialPartialWord, radialPartialWord_C_mul b c P (Fin.tail i), radialPartialStep_C_mul]
    rfl

@[deprecated (since := "2026-11-18")] alias radialPartialIter_C_mul := radialPartialWord_C_mul

/-- **The steps commute**: `k` steps after a step `j` are the step `j` after the `k` steps. -/
theorem radialPartialWord_radialPartialStep (b : ℝ) (j : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    ∀ {k : ℕ} (i : Fin k → Fin n), radialPartialWord (b + 2) i (radialPartialStep b j P) =
      radialPartialStep (b + 2 * k) j (radialPartialWord b i P)
  | 0, _ => by simp [radialPartialWord]
  | k + 1, i => by
    rw [radialPartialWord, radialPartialWord_radialPartialStep b j P (Fin.tail i),
      show b + 2 + 2 * (k : ℝ) = b + 2 * k + 2 by ring, radialPartialStep_comm, radialPartialWord]
    congr 1
    push_cast
    ring

@[deprecated (since := "2026-11-18")]
alias radialPartialIter_radialPartialStep := radialPartialWord_radialPartialStep

/-! ### Functions `P(x) |x|^{−b}` -/

/-- `P(x) |x|^{−b}`, with `|x|^{−b} = (∑ xᵢ²)^{−b/2}`. -/
def radialFn (P : MvPolynomial (Fin n) ℝ) (b : ℝ) (x : EuclideanPoint n) : ℝ :=
  eval x P * euclideanNormSq x ^ (-b / 2)

/-- `∂ᵢ (P |x|^{−b}) = (|x|² ∂ᵢ P − b xᵢ P) |x|^{−(b+2)}` off the origin. -/
theorem hasDerivAt_radialFn_update (P : MvPolynomial (Fin n) ℝ) (b : ℝ) {x : EuclideanPoint n}
    (hx : x ≠ 0) (i : Fin n) :
    HasDerivAt (fun t : ℝ => radialFn P b (Function.update x i t))
      (radialFn (radialPartialStep b i P) (b + 2) x) (x i) := by
  have hN := euclideanNormSq_ne_zero hx
  have hρ := (hasDerivAt_euclideanNormSq_update x i).rpow_const (p := -b / 2)
    (Or.inl (by rw [Function.update_eq_self]; exact hN))
  have h := (mvPolynomial_hasDerivAt_update P i x).mul hρ
  simp only [Function.update_eq_self] at h
  have h' : HasDerivAt (fun t : ℝ => radialFn P b (Function.update x i t)) _ (x i) := h
  refine h'.congr_deriv ?_
  simp only [radialFn, radialPartialStep, map_sub, map_mul, eval_scalarRadiusSq, eval_C, eval_X]
  rw [show -(b + 2) / 2 = -b / 2 - 1 by ring, Real.rpow_sub_one hN]
  field_simp
  ring

/-- The iterated coordinate derivatives `∂_{i₀} ⋯ ∂_{i_{k−1}}` of a real function. -/
def smoothScalarPartialWord : {k : ℕ} → (Fin k → Fin n) → (EuclideanPoint n → ℝ) → EuclideanPoint n → ℝ
  | 0, _, f => f
  | _ + 1, i, f => smoothScalarPartial (i 0) (smoothScalarPartialWord (Fin.tail i) f)

@[deprecated (since := "2026-11-18")] alias scalarPartialIter := smoothScalarPartialWord

/-- The coordinate line through `x` tends to `x`. -/
theorem tendsto_update_nhds (x : EuclideanPoint n) (i : Fin n) :
    Tendsto (Function.update x i) (𝓝 (x i)) (𝓝 x) := by
  have h := (hasDerivAt_update x i (x i)).continuousAt.tendsto
  rwa [Function.update_eq_self] at h

/-- **`∂_{i₀} ⋯ ∂_{i_{k−1}} (P |x|^{−b}) = Hᵢ(x) |x|^{−(b+2k)}`** off the origin, `Hᵢ` the iterated
steps applied to `P`. -/
theorem smoothScalarPartialWord_radialFn (P : MvPolynomial (Fin n) ℝ) (b : ℝ) :
    ∀ {k : ℕ} (i : Fin k → Fin n) {x : EuclideanPoint n}, x ≠ 0 →
      smoothScalarPartialWord i (radialFn P b) x = radialFn (radialPartialWord b i P) (b + 2 * k) x
  | 0, _, x, _ => by simp [smoothScalarPartialWord, radialPartialWord]
  | k + 1, i, x, hx => by
    have hev : (fun t : ℝ =>
        smoothScalarPartialWord (Fin.tail i) (radialFn P b) (Function.update x (i 0) t))
        =ᶠ[𝓝 (x (i 0))] fun t => radialFn (radialPartialWord b (Fin.tail i) P) (b + 2 * k)
          (Function.update x (i 0) t) := by
      filter_upwards [tendsto_update_nhds x (i 0) (isOpen_compl_singleton.mem_nhds hx)] with t ht
      exact smoothScalarPartialWord_radialFn P b (Fin.tail i) ht
    have hd := (hasDerivAt_radialFn_update (radialPartialWord b (Fin.tail i) P) (b + 2 * k) hx
      (i 0)).congr_of_eventuallyEq hev
    show deriv _ _ = _
    rw [hd.deriv, radialPartialWord]
    congr 1
    push_cast
    ring

@[deprecated (since := "2026-11-18")]
alias scalarPartialIter_radialFn := smoothScalarPartialWord_radialFn


/-! ### The potential `|x|^{2−n}` and the Cauchy kernel -/

/-- `Hᵢ`, the polynomial of `∂_{i₀} ⋯ ∂_{i_{k−1}} |x|^{2−n} = Hᵢ(x)/|x|^{n+2k−2}`. -/
def cauchyKernelHarmonicPoly (n : ℕ) {k : ℕ} (i : Fin k → Fin n) : MvPolynomial (Fin n) ℝ :=
  radialPartialWord ((n : ℝ) - 2) i 1

/-- The coordinates `Hᵢⱼ` of the vector-valued polynomial `H_{k+1}` of
`∂_{i₀} ⋯ ∂_{i_{k−1}} E = ∑ⱼ Hᵢⱼ(x)/|x|^{n+2k} eⱼ`. -/
def cauchyKernelOuterPoly (n : ℕ) {k : ℕ} (i : Fin k → Fin n) (j : Fin n) :
    MvPolynomial (Fin n) ℝ :=
  radialPartialWord (n : ℝ) i (X j)

/-- `Hᵢ` is homogeneous of degree `k`. -/
theorem isHomogeneous_cauchyKernelHarmonicPoly {k : ℕ} (i : Fin k → Fin n) :
    (cauchyKernelHarmonicPoly n i).IsHomogeneous k := by
  have := isHomogeneous_radialPartialWord (isHomogeneous_one (Fin n) ℝ) ((n : ℝ) - 2) i
  rwa [zero_add] at this

/-- **`Hᵢ` is harmonic** [BDS82, 11.4.4, p. 80]: a spherical harmonic of order `k`. -/
theorem scalarLaplacian_cauchyKernelHarmonicPoly {k : ℕ} (i : Fin k → Fin n) :
    scalarLaplacian (cauchyKernelHarmonicPoly n i) = 0 := by
  have := scalarLaplacian_radialPartialWord (isHomogeneous_one (Fin n) ℝ)
    (by simp [scalarLaplacian_apply]) i
  simpa [cauchyKernelHarmonicPoly] using this

/-- `Hᵢⱼ` is homogeneous of degree `k + 1`. -/
theorem isHomogeneous_cauchyKernelOuterPoly {k : ℕ} (i : Fin k → Fin n) (j : Fin n) :
    (cauchyKernelOuterPoly n i j).IsHomogeneous (k + 1) := by
  have := isHomogeneous_radialPartialWord (isHomogeneous_X ℝ j) (n : ℝ) i
  rwa [add_comm] at this

/-- **`Hᵢⱼ` is harmonic** [BDS82, 11.4.4, p. 80]. -/
theorem scalarLaplacian_cauchyKernelOuterPoly {k : ℕ} (i : Fin k → Fin n) (j : Fin n) :
    scalarLaplacian (cauchyKernelOuterPoly n i j) = 0 := by
  have := scalarLaplacian_radialPartialWord (isHomogeneous_X ℝ j)
    (by
      rw [scalarLaplacian_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [pderiv_X, Pi.single_apply]
      split_ifs <;> simp) i
  simpa [cauchyKernelOuterPoly] using this

/-- **The derivatives of the potential** [BDS82, 11.4.4, p. 80]:
`∂_{i₀} ⋯ ∂_{i_{k−1}} |x|^{2−n} = Hᵢ(x)/|x|^{n+2k−2}` off the origin, `Hᵢ` a real homogeneous
polynomial of degree `k` (`isHomogeneous_cauchyKernelHarmonicPoly`) and harmonic
(`scalarLaplacian_cauchyKernelHarmonicPoly`), a spherical harmonic of order `k`. -/
theorem smoothScalarPartialWord_radialPower {k : ℕ} (i : Fin k → Fin n) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    smoothScalarPartialWord i (fun y => euclideanNormSq y ^ (-((n : ℝ) - 2) / 2)) x =
      eval x (cauchyKernelHarmonicPoly n i) * euclideanNormSq x ^ (-((n : ℝ) + 2 * k - 2) / 2) := by
  have h : (fun y : EuclideanPoint n => euclideanNormSq y ^ (-((n : ℝ) - 2) / 2)) =
      radialFn 1 ((n : ℝ) - 2) := by
    funext y; simp [radialFn]
  rw [h, smoothScalarPartialWord_radialFn _ _ i hx, radialFn, cauchyKernelHarmonicPoly]
  congr 2
  ring

@[deprecated (since := "2026-11-18")]
alias scalarPartialIter_radialPower := smoothScalarPartialWord_radialPower

/-- **The derivatives of the Cauchy kernel** [BDS82, 11.4.4, p. 80]:
`∂_{i₀} ⋯ ∂_{i_{k−1}} E(x) = H_{k+1}(x)/|x|^{n+2k} = ∑ⱼ Hᵢⱼ(x)/|x|^{n+2k} eⱼ` off the origin,
`Hᵢⱼ` real homogeneous of degree `k + 1` (`isHomogeneous_cauchyKernelOuterPoly`) and harmonic
(`scalarLaplacian_cauchyKernelOuterPoly`). -/
theorem smoothPartialWord_cauchyKernel :
    ∀ {k : ℕ} (i : Fin k → Fin n) {x : EuclideanPoint n}, x ≠ 0 →
      smoothPartialWord (List.ofFn i) (cauchyKernel n) x = ∑ j, (eval x (cauchyKernelOuterPoly n i j) *
        euclideanNormSq x ^ (-((n : ℝ) + 2 * k) / 2)) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)
  | 0, _, x, _ => by
    simp [cauchyKernelOuterPoly, radialPartialWord, cauchyKernel,
      cauchyKernelCoeff]
  | k + 1, i, x, hx => by
    have hev : smoothPartialWord (List.ofFn (Fin.tail i)) (cauchyKernel n) =ᶠ[𝓝 x] fun y =>
        ∑ j, radialFn (cauchyKernelOuterPoly n (Fin.tail i) j) ((n : ℝ) + 2 * k) y •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact smoothPartialWord_cauchyKernel (Fin.tail i) hy
    rw [smoothPartialWord_ofFn_succ, smoothPartial_congr_of_eventuallyEq (i 0) hev, smoothPartial_sum_smul_apply (i 0) x _ _ _
      fun j => hasDerivAt_radialFn_update _ _ hx (i 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [radialFn, cauchyKernelOuterPoly, radialPartialWord]
    congr 3
    push_cast
    ring

@[deprecated (since := "2026-11-18")]
alias smoothPartialIter_cauchyKernel := smoothPartialWord_cauchyKernel

/-- **`W = D g` with `g` the derivative of the potential** [BDS82, 11.4.4, p. 80], `n ≥ 3`:
`∂_{i₀} ⋯ ∂_{i_{k−1}} E = −(n − 2)⁻¹ D gᵢ = −(n − 2)⁻¹ ∑ⱼ eⱼ ∂ⱼ gᵢ` off the origin, with
`gᵢ(x) = Hᵢ(x)/|x|^{n+2k−2}` (`smoothScalarPartialWord_radialPower`). -/
theorem smoothPartialWord_cauchyKernel_eq_dirac (hn : 3 ≤ n) {k : ℕ} (i : Fin k → Fin n)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothPartialWord (List.ofFn i) (cauchyKernel n) x = (-((n : ℝ) - 2)⁻¹) • ∑ j,
      smoothScalarPartial j (fun y => eval y (cauchyKernelHarmonicPoly n i) *
        euclideanNormSq y ^ (-((n : ℝ) + 2 * k - 2) / 2)) x •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) := by
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hg : (fun y => eval y (cauchyKernelHarmonicPoly n i) *
      euclideanNormSq y ^ (-((n : ℝ) + 2 * k - 2) / 2)) =
      radialFn (cauchyKernelHarmonicPoly n i) ((n : ℝ) - 2 + 2 * k) := by
    funext y
    rw [radialFn]
    congr 2
    ring
  have hstep : ∀ j : Fin n, radialPartialStep ((n : ℝ) - 2) j (1 : MvPolynomial (Fin n) ℝ) =
      C (-((n : ℝ) - 2)) * X j := by
    intro j
    simp [radialPartialStep]
    ring
  rw [smoothPartialWord_cauchyKernel i hx, hg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smoothScalarPartial, (hasDerivAt_radialFn_update _ _ hx j).deriv, cauchyKernelHarmonicPoly,
    ← radialPartialWord_radialPartialStep, hstep, radialPartialWord_C_mul, smul_smul,
    show (n : ℝ) - 2 + 2 = n by ring]
  congr 1
  simp only [radialFn, map_mul, eval_C, cauchyKernelOuterPoly]
  field_simp
  ring_nf

@[deprecated (since := "2026-11-18")]
alias smoothPartialIter_cauchyKernel_eq_dirac := smoothPartialWord_cauchyKernel_eq_dirac

/-- **The printed summary of [BDS82, 11.4.4, p. 80] fails**, `n ≥ 3`: with the exponent of
`W = D̄[H/|x|^{m+2−1}]`, `∂_{i₀} ⋯ ∂_{i_{k−1}} E = −(n − 2)⁻¹ D[Hᵢ/|x|ⁿ]` fails at `k = 2`,
`i₀ = i₁` the first coordinate and `x` its unit vector, where the coordinates of the two sides along
that generator differ by `2(n − 2)⁻¹ H(x) = 2(n − 1)`; the exponent is
`|x|^{m+2k−1} = |x|^{n+2k−2}`, as in `smoothPartialWord_cauchyKernel_eq_dirac`. -/
theorem exists_smoothPartialWord_cauchyKernel_ne_printed (hn : 3 ≤ n) :
    ∃ (i : Fin 2 → Fin n) (x : EuclideanPoint n), x ≠ 0 ∧
      smoothPartialWord (List.ofFn i) (cauchyKernel n) x ≠ (-((n : ℝ) - 2)⁻¹) • ∑ j,
        smoothScalarPartial j (fun y => eval y (cauchyKernelHarmonicPoly n i) *
          euclideanNormSq y ^ (-(n : ℝ) / 2)) x •
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) := by
  set i₀ : Fin n := ⟨0, by omega⟩
  set x : EuclideanPoint n := standardBasisVector i₀
  have hx : x ≠ 0 := fun h => by simpa [x, standardBasisVector] using congrFun h i₀
  have hN : euclideanNormSq x = 1 := by
    simp [x, euclideanNormSq, standardBasisVector, Pi.single_apply]
  refine ⟨fun _ => i₀, x, hx, fun h => ?_⟩
  set H := cauchyKernelHarmonicPoly n (fun _ : Fin 2 => i₀)
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [smoothPartialWord_cauchyKernel_eq_dirac hn _ hx] at h
  have h' := smul_right_injective _ (neg_ne_zero.mpr (inv_ne_zero hn2)) h
  simp only [← map_smul, ← map_sum] at h'
  have h0 := congrFun (ι_euclidean_injective h') i₀
  simp only [Finset.sum_apply, Pi.smul_apply, standardBasisVector, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h0
  have hg : (fun y => eval y H * euclideanNormSq y ^ (-((n : ℝ) + 2 * ((2 : ℕ) : ℝ) - 2) / 2)) =
      radialFn H ((n : ℝ) + 2) := by
    funext y
    rw [radialFn]
    congr 2
    push_cast
    ring
  rw [hg, smoothScalarPartial, (hasDerivAt_radialFn_update _ _ hx i₀).deriv,
    show (fun y => eval y H * euclideanNormSq y ^ (-(n : ℝ) / 2)) = radialFn H n from rfl,
    smoothScalarPartial, (hasDerivAt_radialFn_update _ _ hx i₀).deriv] at h0
  simp only [radialFn, hN, Real.one_rpow, mul_one, radialPartialStep, map_sub, map_mul, eval_C,
    eval_X] at h0
  have hxi : x i₀ = 1 := by simp [x, standardBasisVector]
  have hH : eval x H = ((n : ℝ) - 2) * ((n : ℝ) - 1) := by
    simp only [H, cauchyKernelHarmonicPoly, radialPartialWord, radialPartialStep, Fin.tail,
      mul_one, mul_zero, map_mul, pderiv_C, pderiv_X_self, map_sub,
      eval_C, eval_X, eval_scalarRadiusSq, hN, hxi, Derivation.leibniz, smul_eq_mul]
    simp only [Derivation.map_one_eq_zero, map_zero, mul_zero, add_zero, map_add, eval_C]
    simp only [zero_mul, map_zero]
    ring
  rw [hxi, hH] at h0
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

@[deprecated (since := "2026-11-18")]
alias exists_smoothPartialIter_cauchyKernel_ne_printed :=
  exists_smoothPartialWord_cauchyKernel_ne_printed

/-! ### `D H_{k+1} = (n + 2k) x H_{k+1}/|x|²` -/

/-- The trace of two steps on a harmonic polynomial vanishes: `∑ₐ` of the polynomials of
`∂ₐ ∂ₐ (G |x|^{−b})`, `b = n + 2k − 2`, is `b (b + 2 − n − 2k) |x|² G = 0`. -/
theorem sum_radialPartialStep_radialPartialStep {G : MvPolynomial (Fin n) ℝ} {k : ℕ}
    (hG : G.IsHomogeneous k) (hΔ : scalarLaplacian G = 0) :
    ∑ a, radialPartialStep ((n : ℝ) + 2 * k - 2 + 2) a
      (radialPartialStep ((n : ℝ) + 2 * k - 2) a G) = 0 := by
  classical
  set b : ℝ := (n : ℝ) + 2 * k - 2 with hb
  have hterm : ∀ a : Fin n, radialPartialStep (b + 2) a (radialPartialStep b a G) =
      scalarRadiusSq n ^ 2 * pderiv a (pderiv a G) +
        C (-2 * b) * scalarRadiusSq n * (X a * pderiv a G) - C b * scalarRadiusSq n * G +
          C (b * (b + 2)) * G * X a ^ 2 := by
    intro a
    simp only [radialPartialStep, map_sub, Derivation.leibniz, ClassicalAnalysis.pderiv_polyRadiusSq, pderiv_C,
      pderiv_X, Pi.single_eq_same, smul_eq_mul, C_add, C_mul, mul_zero, map_neg,
      show (C 2 : MvPolynomial (Fin n) ℝ) = 2 from map_ofNat C 2]
    ring
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← scalarLaplacian_apply, hΔ, hG.sum_X_mul_pderiv, ← ClassicalAnalysis.polyRadiusSq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  rw [hb]
  simp only [map_sub, map_add, map_mul, map_natCast, map_neg,
    show (C 2 : MvPolynomial (Fin n) ℝ) = 2 from map_ofNat C 2]
  ring

/-- The polynomial of `∂ₐ` of the `j`-th coordinate of `∂_{i₀} ⋯ ∂_{i_{k−1}} E`, times `−(n − 2)`,
is that of `∂ₐ ∂ⱼ gᵢ`, `gᵢ = Hᵢ/|x|^{n+2k−2}`. -/
theorem radialPartialStep_cauchyKernelOuterPoly {k : ℕ} (i : Fin k → Fin n)
    (a j : Fin n) :
    C (-((n : ℝ) - 2)) * radialPartialStep ((n : ℝ) + 2 * k) a (cauchyKernelOuterPoly n i j) =
      radialPartialStep ((n : ℝ) + 2 * k - 2 + 2) a
        (radialPartialStep ((n : ℝ) + 2 * k - 2) j (cauchyKernelHarmonicPoly n i)) := by
  have hstep : radialPartialStep ((n : ℝ) - 2) j (1 : MvPolynomial (Fin n) ℝ) =
      C (-((n : ℝ) - 2)) * X j := by
    simp [radialPartialStep]
    ring
  rw [← radialPartialStep_C_mul, cauchyKernelOuterPoly, ← radialPartialWord_C_mul, ← hstep,
    show ((n : ℝ) + 2 * k - 2 + 2) = (n : ℝ) + 2 * k by ring,
    show ((n : ℝ) + 2 * k - 2) = (n : ℝ) - 2 + 2 * k by ring, cauchyKernelHarmonicPoly,
    ← radialPartialWord_radialPartialStep ((n : ℝ) - 2) j 1 i, show (n : ℝ) - 2 + 2 = n by ring]

/-- The vector-valued polynomial `H_{k+1} = ∑ⱼ Hᵢⱼ eⱼ` as a function. -/
def cauchyKernelOuterFn (n : ℕ) {k : ℕ} (i : Fin k → Fin n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  ∑ j, eval x (cauchyKernelOuterPoly n i j) •
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)

/-- `∂ₐ H_{k+1} = ∑ⱼ ∂ₐ Hᵢⱼ eⱼ`. -/
theorem smoothPartial_cauchyKernelOuterFn {k : ℕ} (i : Fin k → Fin n) (a : Fin n)
    (x : EuclideanPoint n) :
    smoothPartial a (cauchyKernelOuterFn n i) x =
      ∑ j, eval x (pderiv a (cauchyKernelOuterPoly n i j)) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) :=
  smoothPartial_sum_smul_apply a x _ _ _ fun _ => mvPolynomial_hasDerivAt_update _ a x

/-- The matrix `Mₐⱼ = |x|² ∂ₐ Hᵢⱼ − (n + 2k) xₐ Hᵢⱼ` is symmetric with zero trace, `n ≥ 3`. -/
theorem cauchyKernelOuterPoly_matrix (hn : 3 ≤ n) {k : ℕ} (i : Fin k → Fin n)
    (x : EuclideanPoint n) :
    (∀ a j : Fin n, eval x (radialPartialStep ((n : ℝ) + 2 * k) a (cauchyKernelOuterPoly n i j)) =
      eval x (radialPartialStep ((n : ℝ) + 2 * k) j (cauchyKernelOuterPoly n i a))) ∧
    ∑ a, eval x (radialPartialStep ((n : ℝ) + 2 * k) a (cauchyKernelOuterPoly n i a)) = 0 := by
  have hn2 : -((n : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hM : ∀ a j : Fin n, eval x (radialPartialStep ((n : ℝ) + 2 * k) a
      (cauchyKernelOuterPoly n i j)) = (-((n : ℝ) - 2))⁻¹ * eval x (radialPartialStep
        ((n : ℝ) + 2 * k - 2 + 2) a (radialPartialStep ((n : ℝ) + 2 * k - 2) j
          (cauchyKernelHarmonicPoly n i))) := by
    intro a j
    rw [← radialPartialStep_cauchyKernelOuterPoly i a j, map_mul, eval_C, inv_mul_cancel_left₀ hn2]
  refine ⟨fun a j => by rw [hM, hM, radialPartialStep_comm], ?_⟩
  simp only [hM, ← Finset.mul_sum, ← map_sum]
  rw [sum_radialPartialStep_radialPartialStep (isHomogeneous_cauchyKernelHarmonicPoly i)
    (scalarLaplacian_cauchyKernelHarmonicPoly i), map_zero, mul_zero]

/-- **`D H_{k+1} = (n + 2k) x H_{k+1}/|x|²`** [BDS82, 11.4.4, p. 81], `n ≥ 3`, as
`|x|² D H_{k+1}(x) = (n + 2k) x H_{k+1}(x)`, `x = ∑ₐ xₐ eₐ`: the matrix of
`|x|² ∂ₐ Hᵢⱼ − (n + 2k) xₐ Hᵢⱼ`
is symmetric with zero trace (`cauchyKernelOuterPoly_matrix`), so its frame contraction vanishes. -/
theorem euclideanNormSq_smul_smoothDirac_cauchyKernelOuterFn (hn : 3 ≤ n) {k : ℕ}
    (i : Fin k → Fin n) (x : EuclideanPoint n) :
    euclideanNormSq x • smoothDirac (cauchyKernelOuterFn n i) x =
      ((n : ℝ) + 2 * k) • ((∑ a, x a • CliffordAlgebra.ι (euclideanQuadraticForm n)
        (standardBasisVector a)) * cauchyKernelOuterFn n i x) := by
  set e : Fin n → EuclideanCliffordAlgebra n := fun j =>
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) with he
  set M : Fin n → Fin n → ℝ := fun a j =>
    eval x (radialPartialStep ((n : ℝ) + 2 * k) a (cauchyKernelOuterPoly n i j)) with hMdef
  obtain ⟨hsymm, htr⟩ := cauchyKernelOuterPoly_matrix hn i x
  have key := (standardCliffordFrame n).sum_smul_mul_of_symm M hsymm
  have hMe : ∀ a j, M a j = euclideanNormSq x * eval x (pderiv a (cauchyKernelOuterPoly n i j)) -
      ((n : ℝ) + 2 * k) * (x a * eval x (cauchyKernelOuterPoly n i j)) := fun a j => by
    simp only [hMdef, radialPartialStep, map_sub, map_mul, eval_scalarRadiusSq, eval_C, eval_X]
    ring
  rw [← sub_eq_zero]
  have hL : euclideanNormSq x • smoothDirac (cauchyKernelOuterFn n i) x = ∑ a, ∑ j,
      (euclideanNormSq x * eval x (pderiv a (cauchyKernelOuterPoly n i j))) • (e a * e j) := by
    simp only [smoothDirac, smoothPartial_cauchyKernelOuterFn, Finset.mul_sum, Finset.smul_sum,
      smul_eq_mul, mul_smul_comm, smul_smul, he]
  have hR : ((n : ℝ) + 2 * k) • ((∑ a, x a • e a) * cauchyKernelOuterFn n i x) = ∑ a, ∑ j,
      (((n : ℝ) + 2 * k) * (x a * eval x (cauchyKernelOuterPoly n i j))) • (e a * e j) := by
    simp only [cauchyKernelOuterFn, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_smul,
      smul_smul, he]
    rw [Finset.sum_comm]
  rw [hL, hR, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_smul, ← hMe]
  have : ∑ a, ∑ j, M a j • (e a * e j) =
      -algebraMap ℝ (EuclideanCliffordAlgebra n) (∑ a, M a a) := key
  rw [this, htr, map_zero, neg_zero]

/-- **`H_{k+1} D = (n + 2k) H_{k+1} x/|x|²`** [BDS82, 11.4.4, p. 81], `n ≥ 3`, as
`|x|² (H_{k+1} D)(x) = (n + 2k) H_{k+1}(x) x`: the transposed contraction of the same symmetric,
trace-free matrix. -/
theorem euclideanNormSq_smul_smoothRightDirac_cauchyKernelOuterFn (hn : 3 ≤ n) {k : ℕ}
    (i : Fin k → Fin n) (x : EuclideanPoint n) :
    euclideanNormSq x • smoothRightDirac (cauchyKernelOuterFn n i) x =
      ((n : ℝ) + 2 * k) • (cauchyKernelOuterFn n i x * ∑ a, x a •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector a)) := by
  set e : Fin n → EuclideanCliffordAlgebra n := fun j =>
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) with he
  set M : Fin n → Fin n → ℝ := fun a j =>
    eval x (radialPartialStep ((n : ℝ) + 2 * k) a (cauchyKernelOuterPoly n i j)) with hMdef
  obtain ⟨hsymm, htr⟩ := cauchyKernelOuterPoly_matrix hn i x
  have key := (standardCliffordFrame n).sum_smul_mul_of_symm (fun j a => M a j)
    fun j a => hsymm a j
  have hMe : ∀ a j, M a j = euclideanNormSq x * eval x (pderiv a (cauchyKernelOuterPoly n i j)) -
      ((n : ℝ) + 2 * k) * (eval x (cauchyKernelOuterPoly n i j) * x a) := fun a j => by
    simp only [hMdef, radialPartialStep, map_sub, map_mul, eval_scalarRadiusSq, eval_C, eval_X]
    ring
  rw [← sub_eq_zero]
  have hL : euclideanNormSq x • smoothRightDirac (cauchyKernelOuterFn n i) x = ∑ j, ∑ a,
      (euclideanNormSq x * eval x (pderiv a (cauchyKernelOuterPoly n i j))) • (e j * e a) := by
    simp only [smoothRightDirac, smoothPartial_cauchyKernelOuterFn, Finset.sum_mul, Finset.smul_sum,
      smul_mul_assoc, smul_smul, he]
    rw [Finset.sum_comm]
  have hR : ((n : ℝ) + 2 * k) • (cauchyKernelOuterFn n i x * ∑ a, x a • e a) = ∑ j, ∑ a,
      (((n : ℝ) + 2 * k) * (eval x (cauchyKernelOuterPoly n i j) * x a)) • (e j * e a) := by
    simp only [cauchyKernelOuterFn, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_smul,
      smul_smul, he]
    rw [Finset.sum_comm]
  rw [hL, hR, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_smul, ← hMe]
  have : ∑ j, ∑ a, M a j • (e j * e a) =
      -algebraMap ℝ (EuclideanCliffordAlgebra n) (∑ j, M j j) := key
  rw [this, htr, map_zero, neg_zero]

/-! ### The orthogonality relation of 11.5.3 (ii) -/

/-- The flux is real linear in its left factor over finite sums. -/
theorem ballFluxMul_sum_smul_left {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 ≤ R)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    {G : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : ∀ i, ContinuousOn (cliffordCoordinates (G i)) {y | euclideanNorm (y - c) = R})
    (hf : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R}) :
    ballFluxMul c R (fun y => ∑ i ∈ s, a i • G i y) f = ∑ i ∈ s, a i • ballFluxMul c R (G i) f := by
  have hint : ∀ i ∈ s, Integrable (fun u : unitSphere (n + 1) => a i • (R ^ n • cliffordCoordinates
      (fun y => G i y * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
        (euclideanSpaceEquiv (n + 1) u) * f y) (c + R • euclideanSpaceEquiv (n + 1) u)))
      (sphereMeasure (n + 1)) := fun i _ =>
    integrable_sphereMeasure_of_continuous
      ((continuous_ballFluxMul_integrand hR (hG i) hf).const_smul (a i))
  unfold ballFluxMul
  simp_rw [← integral_smul]
  rw [← integral_finsetSum s hint]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
    Finset.smul_sum, smul_comm (R ^ n)]

/-- **The orthogonality relation** [BDS82, 11.5.3 (ii), p. 83], `n ≥ 1`: for `V` entire monogenic
and homogeneous of degree `l`, the flux over `|y| = R` of the `t`-th term `qₜ(x, y)` of
`E(y − x) = ∑ₜ qₜ(x, y)` (`hasSum_laurentKernel`) against `V` is
`(−σ⁻¹) ∫_{|y|=R} qₜ(x, y) dσ_y V(y) = δₜₗ V(x)`. -/
theorem ballFluxMul_laurentKernel_eq_ite (hn : 1 ≤ n) {l t : ℕ}
    {V : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hVc : CliffordContDiffOn 1 V univ) (hVD : ∀ x, smoothDirac V x = 0)
    (hVh : ∀ s : ℝ, 0 < s → ∀ y, V (s • y) = s ^ l • V y) {R : ℝ} (hR : 0 < R)
    (x : EuclideanPoint (n + 1)) :
    (-((sphereMeasure (n + 1)).real univ)⁻¹) • ballFluxMul 0 R (fun y =>
      (euclideanCliffordCoordinateEquiv (n + 1)).symm (laurentKernel (n + 1) t
        ((euclideanSpaceEquiv (n + 1)).symm x) ((euclideanSpaceEquiv (n + 1)).symm y))) V =
      if t = l then cliffordCoordinates V x else 0 := by
  classical
  have hS0 : ∀ y ∈ {y : EuclideanPoint (n + 1) | euclideanNorm (y - 0) = R},
      y ∈ ({0}ᶜ : Set (EuclideanPoint (n + 1))) := fun y hy h0 => by
    rw [Set.mem_singleton_iff.mp h0] at hy
    simp only [sub_zero, Set.mem_ofPred_eq] at hy
    rw [show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
      simp [euclideanNorm, euclideanNormSq]] at hy
    exact hR.ne hy
  have hcongr : ballFluxMul 0 R (fun y =>
      (euclideanCliffordCoordinateEquiv (n + 1)).symm (laurentKernel (n + 1) t
        ((euclideanSpaceEquiv (n + 1)).symm x) ((euclideanSpaceEquiv (n + 1)).symm y))) V =
      ballFluxMul 0 R (fun y => ∑ i : Fin t → Fin (n + 1),
        ((t.factorial : ℝ)⁻¹ * ∏ m, -x (i m)) • cauchyKernelPartial t i 0 1 y) V := by
    refine ballFluxMul_congr fun u => ⟨?_, rfl⟩
    have hy : (0 : EuclideanPoint (n + 1)) + R • euclideanSpaceEquiv (n + 1) u ≠
        euclideanSpaceEquiv (n + 1) 0 := by
      rw [map_zero]
      exact hS0 _ (show euclideanNorm _ = R by
        rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR.le])
    rw [laurentKernel_eq_sum_iteratedFDeriv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    simp only [cauchyKernelPartial, hy, ↓reduceIte, mul_one, sub_zero]
    rfl
  have hG : ∀ i : Fin t → Fin (n + 1),
      ContinuousOn (cliffordCoordinates (cauchyKernelPartial t i 0 1))
        {y | euclideanNorm (y - 0) = R} := by
    intro i
    have hs := cliffordSmoothOn_iff.1
      ((cliffordSmoothOn_cauchyKernel_compl (n := n)).smoothPartialWord isOpen_compl_singleton (List.ofFn i))
    refine (hs.continuousOn.mono hS0).congr fun y hy => ?_
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply,
      cauchyKernelPartial_eq_smoothPartialWord i 1 (hS0 y hy), mul_one]
  rw [hcongr, ballFluxMul_sum_smul_left hR.le _ _ hG (hVc.continuousOn.mono (subset_univ _)),
    Finset.smul_sum]
  split_ifs with htl
  · subst htl
    rw [cliffordCoordinates_eq_sum_ballFluxMul_cauchyKernelPartial_of_pos hn hVc hVD hVh hR x]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  · exact Finset.sum_eq_zero fun i _ => by
      rw [ballFluxMul_cauchyKernelPartial_eq_zero_of_ne hn i hVc hVD hVh htl hR, smul_zero,
        smul_zero]

end CliffordAnalysis
