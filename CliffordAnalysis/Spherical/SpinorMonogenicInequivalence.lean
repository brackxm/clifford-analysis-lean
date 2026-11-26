/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SpinorMonogenicIrreducibility
public import CliffordAnalysis.Spherical.SpinorDimension
public import ClassicalAnalysis.Calculus.FiniteDimensionalCurve

/-!
# The spinor-valued spherical monogenics `M_k(S)` are mutually inequivalent

[BDS10, §4]: "all `Pin(m)`-modules `M_k(ℝ^m; S)` are irreducible and mutually inequivalent".
The irreducibility is `Spherical/SpinorMonogenicIrreducibility.lean`; here the inequivalence: for
`k ≠ l` a complex linear map `M_k(S) → M_l(S)` commuting with the action of `Spin(m)` is zero
(`eq_zero_of_spin_equivariant_spinorMonogenic`), hence also one commuting with `Pin(m)`, in the
library's action and in the source's (`eq_zero_of_pinHat_equivariant_spinorMonogenic`).
Dimensions do not suffice: on `ℝ²` every `M_k(S)` has dimension `dim S`.

## The argument

The Casimir operator `C_B(L) = ∑_{i<j} dL(½ eᵢ eⱼ)²` acts on `M_k` by
`−k(k + m − 1) − m(m − 1)/8` (`polynomialCasimirL_polynomialPositionPower`), distinct for distinct
`k`.  An equivariant `T` commutes with every generator `dL(½ eᵢ eⱼ)`, the derivative at `t = 0` of
`L(s(t))` along the rotor `s(t) = cos(t/2) + sin(t/2) eᵢ eⱼ`: the curve `t ↦ L(s(t)) f` stays in the
finite-dimensional `M_k(S)`, its values are tested by the real point-coordinate functionals of the
real and imaginary parts (`complexPointCoordinate`), which separate the polynomials, and these
are differentiable along the rotor (`hasDerivAt_complexPointCoordinate_spinRotor`); so the curve
is differentiable (`ClassicalAnalysis.exists_hasDerivAt_of_finiteDimensional`), its derivative
`dL f` lies in `M_k(S)`, and `T` passes through the derivative
(`spinGenerator_mem_and_commute`).  Hence `T C = C T` on `M_k(S)` and
`(λ_k − λ_l) T f = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The generator `dL(½ eᵢ eⱼ) = −L_{ij} + ½ eᵢ eⱼ` as a real linear map. -/
def polynomialSpinGeneratorLinearMap (i j : Fin n) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  -(polynomialAngularMomentum i j).restrictScalars ℝ +
    (1 / 2 : ℝ) • DistribSMul.toLinearMap ℝ (CliffordPolynomial n)
      (euclideanCliffordGenerator i * euclideanCliffordGenerator j)

/-- The Casimir operator `C_B(L)` on `ℂ_n`-valued polynomials. -/
def complexCasimirL (n : ℕ) : ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
    (polynomialSpinGeneratorLinearMap i j).baseChange ℂ ∘ₗ
      (polynomialSpinGeneratorLinearMap i j).baseChange ℂ

/-- `C_B(L)` acts on `M_k(ℂ_n)` by `−k(k + n − 1) − n(n − 1)/8`. -/
theorem complexCasimirL_of_mem {k : ℕ} {f : ComplexCliffordPolynomial n}
    (hf : f ∈ complexMonogenicSubmodule n k) :
    complexCasimirL n f = (-((k : ℝ) * (k + n - 1)) - (n : ℝ) * (n - 1) / 8) • f := by
  have hreal : ∀ g ∈ homogeneousMonogenicSubmodule n k,
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        polynomialSpinGeneratorLinearMap i j (polynomialSpinGeneratorLinearMap i j g)) =
        (-((k : ℝ) * (k + n - 1)) - (n : ℝ) * (n - 1) / 8) • g := fun g hg => by
    have h := polynomialCasimirL_polynomialPositionPower
      ((mem_homogeneousMonogenicSubmodule g).1 hg).1 ((mem_homogeneousMonogenicSubmodule g).1 hg).2 0
    rwa [polynomialPositionPower_zero, polynomialCasimirL] at h
  refine complexify_ext ?_ ?_
  · simp only [complexCasimirL, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, map_sum,
      complexifyRe_baseChange, LinearMap.map_smul_of_tower]
    exact hreal _ hf.1
  · simp only [complexCasimirL, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, map_sum,
      complexifyIm_baseChange, LinearMap.map_smul_of_tower]
    exact hreal _ hf.2

/-! ### Point-coordinate functionals -/

/-- The real functional `f ↦` the `A`-th coordinate of `(Re f)(x)` (`b = true`) or of `(Im f)(x)`
(`b = false`). -/
def complexPointCoordinate (p : EuclideanPoint n × Finset (Fin n) × Bool) :
    ComplexCliffordPolynomial n →ₗ[ℝ] ℝ :=
  LinearMap.proj p.2.1 ∘ₗ (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
    LinearMap.proj p.1 ∘ₗ cliffordPolynomialRealize n ∘ₗ
      (if p.2.2 then complexifyRe else complexifyIm)

/-- The point-coordinate functionals separate the `ℂ_n`-valued polynomials. -/
theorem eq_zero_of_complexPointCoordinate {f : ComplexCliffordPolynomial n}
    (h : ∀ p, complexPointCoordinate p f = 0) : f = 0 := by
  have key : ∀ b : Bool, (if b then complexifyRe else complexifyIm) f = 0 := fun b => by
    refine cliffordPolynomialRealize_injective n ?_
    rw [map_zero]
    funext x
    refine (euclideanCliffordCoordinateEquiv n).injective ?_
    funext A
    simpa [complexPointCoordinate] using h (x, A, b)
  exact eq_zero_of_complexifyRe_of_complexifyIm (by simpa using key true)
    (by simpa using key false)

/-- **The point coordinates are differentiable along the rotor**, with derivative the coordinates
of `dL(½ eᵢ eⱼ) f` (`hasDerivAt_spinAction_spinRotor`, on real and imaginary parts). -/
theorem hasDerivAt_complexPointCoordinate_spinRotor {i j : Fin n} (hij : i ≠ j)
    (f : ComplexCliffordPolynomial n) (p : EuclideanPoint n × Finset (Fin n) × Bool) :
    HasDerivAt
      (fun t => complexPointCoordinate p ((spinActionLinear (spinRotor hij t)).baseChange ℂ f))
      (complexPointCoordinate p ((polynomialSpinGeneratorLinearMap i j).baseChange ℂ f)) 0 := by
  obtain ⟨x, A, b⟩ := p
  have hpart : ∀ P : CliffordPolynomial n, HasDerivAt
      (fun t => euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (spinActionLinear (spinRotor hij t) P) x) A)
      (euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (polynomialSpinGeneratorLinearMap i j P) x) A) 0 :=
    fun P => by
      have h := hasDerivAt_pi.mp (hasDerivAt_spinAction_spinRotor hij P x) A
      simp only [cliffordCoordinates_apply] at h
      exact h
  cases b
  · simpa [complexPointCoordinate, complexifyIm_baseChange] using hpart (complexifyIm f)
  · simpa [complexPointCoordinate, complexifyRe_baseChange] using hpart (complexifyRe f)

/-- **An equivariant map commutes with the generators**: for a finite-dimensional complex
subspace `W` kept by `Spin(n)` and `T` commuting with `Spin(n)` on `W`, `dL(½ eᵢ eⱼ)` keeps `W`
and `T dL f = dL T f`, `f ∈ W`. -/
theorem spinGenerator_mem_and_commute {W : Submodule ℂ (ComplexCliffordPolynomial n)}
    [FiniteDimensional ℂ W]
    (hW : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ W,
      (spinActionLinear s).baseChange ℂ f ∈ W)
    (T : ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n)
    (hT : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ W,
      T ((spinActionLinear s).baseChange ℂ f) = (spinActionLinear s).baseChange ℂ (T f))
    {i j : Fin n} (hij : i ≠ j) {f : ComplexCliffordPolynomial n} (hf : f ∈ W) :
    (polynomialSpinGeneratorLinearMap i j).baseChange ℂ f ∈ W ∧
      T ((polynomialSpinGeneratorLinearMap i j).baseChange ℂ f) =
        (polynomialSpinGeneratorLinearMap i j).baseChange ℂ (T f) := by
  have : FiniteDimensional ℝ W := Module.Finite.trans ℂ W
  have : FiniteDimensional ℝ (W.restrictScalars ℝ) :=
    Module.Finite.equiv ((Submodule.restrictScalarsEquiv ℝ ℂ _ W).restrictScalars ℝ).symm
  set G := (polynomialSpinGeneratorLinearMap i j).baseChange ℂ
  obtain ⟨w, hwW, hw⟩ := exists_hasDerivAt_of_finiteDimensional (W.restrictScalars ℝ)
    complexPointCoordinate (fun w _ h => eq_zero_of_complexPointCoordinate h)
    (γ := fun t => (spinActionLinear (spinRotor hij t)).baseChange ℂ f)
    (fun t => hW _ f hf) (fun p => hasDerivAt_complexPointCoordinate_spinRotor hij f p)
  have hGw : G f = w := sub_eq_zero.mp <| eq_zero_of_complexPointCoordinate fun p => by
    rw [map_sub, (hasDerivAt_complexPointCoordinate_spinRotor hij f p).unique
      (hw (complexPointCoordinate p)), sub_self]
  refine ⟨hGw ▸ hwW, sub_eq_zero.mp <| eq_zero_of_complexPointCoordinate fun p => ?_⟩
  have h1 := hw (complexPointCoordinate p ∘ₗ T.restrictScalars ℝ)
  have h2 := hasDerivAt_complexPointCoordinate_spinRotor hij (T f) p
  have hfun : (fun t => (complexPointCoordinate p ∘ₗ T.restrictScalars ℝ)
      ((spinActionLinear (spinRotor hij t)).baseChange ℂ f)) =
      fun t => complexPointCoordinate p ((spinActionLinear (spinRotor hij t)).baseChange ℂ (T f)) :=
    funext fun t => by
      rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hT _ f hf]
  rw [hfun] at h1
  rw [map_sub, hGw]
  exact sub_eq_zero.mpr (h1.unique h2)

/-- **The `M_k(S)` are mutually inequivalent under `Spin(n)`** [BDS10, §4], `n ≥ 1`: for `k ≠ l`, a
complex linear `T` mapping `M_k(S)` into `M_l(S)` and commuting there with every `L(s)`,
`s ∈ Spin(n)`, vanishes on `M_k(S)`. -/
theorem eq_zero_of_spin_equivariant_spinorMonogenic (hn : 0 < n)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} {k l : ℕ} (hkl : k ≠ l)
    (T : ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n)
    (hT : ∀ f ∈ spinorMonogenicSubmodule I k, T f ∈ spinorMonogenicSubmodule I l)
    (hA : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ spinorMonogenicSubmodule I k,
      T ((spinActionLinear s).baseChange ℂ f) = (spinActionLinear s).baseChange ℂ (T f)) :
    ∀ f ∈ spinorMonogenicSubmodule I k, T f = 0 := by
  have : FiniteDimensional ℂ (spinorMonogenicSubmodule I k) :=
    Submodule.finiteDimensional_inf_left _ _
  have hW : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ spinorMonogenicSubmodule I k,
      (spinActionLinear s).baseChange ℂ f ∈ spinorMonogenicSubmodule I k := fun s f hf => by
    rw [← pinActionLinear_toPin]
    exact pinActionLinear_baseChange_mem_spinorMonogenicSubmodule _ hf
  -- `T` commutes with the Casimir operator
  have hC : ∀ f ∈ spinorMonogenicSubmodule I k, T (complexCasimirL n f) = complexCasimirL n (T f) :=
    fun f hf => by
      simp only [complexCasimirL, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
        map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
      obtain ⟨h1, h2⟩ := spinGenerator_mem_and_commute hW T hA hij hf
      rw [(spinGenerator_mem_and_commute hW T hA hij h1).2, h2]
  intro f hf
  have h := hC f hf
  rw [complexCasimirL_of_mem hf.1, complexCasimirL_of_mem (hT f hf).1,
    LinearMap.map_smul_of_tower, ← sub_eq_zero, ← sub_smul] at h
  refine (smul_eq_zero.mp h).resolve_left fun h0 => hkl ?_
  have hk : ((k : ℝ) - l) * (k + l + n - 1) = 0 := by linear_combination -h0
  rcases mul_eq_zero.mp hk with h' | h'
  · exact_mod_cast sub_eq_zero.mp h'
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hk0 : (k : ℝ) = 0 := by linarith
    have hl0 : (l : ℝ) = 0 := by linarith
    exact_mod_cast hk0.trans hl0.symm

/-! ### The source's `Pin(m)` action -/

/-- `X^p` raises the degree of `ℂ_n`-valued polynomials by `p`. -/
theorem complexPolynomialPositionPower_mem_complexHomogeneous {k : ℕ} (p : ℕ)
    {g : ComplexCliffordPolynomial n} (hg : g ∈ complexHomogeneousSubmodule n k) :
    complexPolynomialPositionPower n p g ∈ complexHomogeneousSubmodule n (k + p) :=
  ⟨by rw [complexPolynomialPositionPower, complexifyRe_baseChange,
      polynomialPositionPowerLinearMap_apply]; exact polynomialPositionPower_mem_homogeneous p hg.1,
    by rw [complexPolynomialPositionPower, complexifyIm_baseChange,
      polynomialPositionPowerLinearMap_apply]; exact polynomialPositionPower_mem_homogeneous p hg.2⟩

/-- **Each `X^p M_k(S)` is irreducible under the source's action** `L(s) P(X) = s P(ŝ⁻¹ X s)`
[BDS10, §4], `n ≥ 1`, `I` primitive: on the homogeneous `X^p M_k(S)` it is `±` the library's. -/
theorem spinorPositionMonogenic_eq_bot_or_eq_of_pinHat_invariant (hn : 0 < n)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} (hI : I * I = I)
    (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n, ∃ z : ℂ, I * c * I = z • I) {k p : ℕ}
    {V : Submodule ℂ (ComplexCliffordPolynomial n)}
    (hV : V ≤ (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower n p))
    (hL : ∀ s : pinGroup (euclideanQuadraticForm n), ∀ f ∈ V,
      (pinHatActionLinear s).baseChange ℂ f ∈ V) :
    V = ⊥ ∨ V = (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower n p) := by
  refine spinorPositionMonogenic_eq_bot_or_eq_of_pin_invariant hn hI hprim hV fun s f hf => ?_
  obtain ⟨g, hg, hgf⟩ := hV hf
  have hhom : f ∈ complexHomogeneousSubmodule n (k + p) :=
    hgf ▸ complexPolynomialPositionPower_mem_complexHomogeneous p
      (mem_complexMonogenicSubmodule.mp hg.1).1
  have h := V.smul_of_tower_mem (pinParity s ^ (k + p)) (hL s f hf)
  rwa [pinHatActionLinear_baseChange_of_mem s hhom, smul_smul, ← mul_pow, pinParity_mul_self,
    one_pow, one_smul] at h

/-- **The `M_k(S)` are mutually inequivalent under the source's `Pin(m)` action** [BDS10, §4],
`n ≥ 1`: for `k ≠ l`, a complex linear `T` mapping `M_k(S)` into `M_l(S)` and commuting there with
every `L(s) P(X) = s P(ŝ⁻¹ X s)`, `s ∈ Pin(n)`, vanishes on `M_k(S)`. -/
theorem eq_zero_of_pinHat_equivariant_spinorMonogenic (hn : 0 < n)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} {k l : ℕ} (hkl : k ≠ l)
    (T : ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n)
    (hT : ∀ f ∈ spinorMonogenicSubmodule I k, T f ∈ spinorMonogenicSubmodule I l)
    (hA : ∀ s : pinGroup (euclideanQuadraticForm n), ∀ f ∈ spinorMonogenicSubmodule I k,
      T ((pinHatActionLinear s).baseChange ℂ f) = (pinHatActionLinear s).baseChange ℂ (T f)) :
    ∀ f ∈ spinorMonogenicSubmodule I k, T f = 0 :=
  eq_zero_of_spin_equivariant_spinorMonogenic hn hkl T hT fun s f hf => by
    simpa only [pinHatActionLinear_toPin] using hA ⟨(s : EuclideanCliffordAlgebra n), s.2.1⟩ f hf

end CliffordAnalysis
