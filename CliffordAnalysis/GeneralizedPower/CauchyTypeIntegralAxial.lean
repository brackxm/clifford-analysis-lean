/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.CauchyTypeIntegral
public import CliffordAnalysis.Axial.PolarAxialMonogenic

/-!
# The Cauchy type integrals in polar form: (3.1) and (3.3)

[DSS92, III.3.1, pp. 333–334] writes the Cauchy type integral of a density `f` as an axial
function, `Λ_k^± f(x₀, x) = A_k^± f(x₀, ρ) + ω B_k^± f(x₀, ρ)` (3.1), so that
`Λ_k^± f Pₖ(x)` is monogenic, and reads (3.2), `∂ₓ(Λ_k^± f Pₖ) = ±Λ_k^± f' Pₖ`, through
`∂ₓ = ω(∂_ρ + Γ_ω/ρ)` as

`(3.3)  ω ∂_ρ Λ_k^± f − (2k + m − 1)/ρ B_k^± f = ±Λ_k^± f'`.

Here, on the segment `[0, R]` of `GeneralizedPower/CauchyTypeIntegral.lean`, with `ε` for `±` and `m
= n`:

* `cauchyTypeKernelA`, `cauchyTypeKernelB` — the scalar and vector parts of
  `Eₖ(y₀, x)/Pₖ(x) = (y₀ − x)/|(y₀, x)|^{n+1+2k}`; `generalizedCauchyKernel_eq_axialPolarMul` — off
  the axis, `Eₖ = (a + ω b) ρᵏ Pₖ(ω)`.
* `cauchyTypeA`, `cauchyTypeB` — the source's `A_k f`, `B_k f`;
  `cauchyTypeIntegral_eq_axialPolarMul` — **(3.1)**: off the axis,
  `∫₀ᴿ f(t) Eₖ(x₀ + εt, x) dt = (A_k f + ω B_k f) ρᵏ Pₖ(ω)`.
* `cauchyTypeA_cauchyTypeB_relations` — **(3.3)**: for `0 < n` and `f` with a continuous
  derivative on `[0, R]`, `A_k f`, `B_k f` are smooth on `ρ > 0` and there
  `ε ∂_ρ A_k f = B_k f' + f(0) b − f(R) b(· + εR)`,
  `ε (−∂_ρ B_k f − (2k + n − 1)/ρ B_k f) = A_k f' + f(0) a − f(R) a(· + εR)`.
* `axialPolarMul_apply_smul_of_sqrt`, `axialRadialDeriv_pow_mul` — evaluation on a ray and the
  product rule for `ρᵏ A`.

The proof compares the polar form of the spatial Dirac operator
(`smoothCKSpatialDirac_axialPolarMul`) with (3.2) (`smul_smoothCKSpatialDirac_cauchyTypeIntegral`)
along a ray `ρ w` with `Pₖ(w) ≠ 0`; the smoothness of `A_k f`, `B_k f` comes from that of the
integral (`contDiffOn_of_eqOn_axialPolarMul`).

## Deviations from the source

The density lives on `[0, R]`, not the source's half line with its "suitable class", so (3.3)
carries the boundary terms of the integration by parts of
`GeneralizedPower/CauchyTypeIntegral.lean`, here the kernel's parts at `(x₀, ρ)` and `(x₀ + εR, ρ)`;
they vanish for `f(0) = f(R) = 0`, the source's implicit case. The factor `±1/A_{m+1}` of the
source's `Λ_k^±` is dropped, and `ε` is any real number (the source's `±1`, where `ε (·) = Λ f'` is
`(·) = ±Λ f'`). The two components of (3.3) are stated separately, as scalar identities. The
degree-`k` polynomial `Pₖ ≠ 0` and `0 < n` enter only the proof. Distributions `T_t` are not
treated.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The scalar part `y₀ (y₀² + ρ²)^{−(n+1)/2−k}` of the generalized Cauchy kernel
`Eₖ = x̄ Pₖ(x)/|x|^{n+1+2k}` divided by `Pₖ(x)`, at `(y₀, ρ)`. -/
def cauchyTypeKernelA (n k : ℕ) (q : ℝ × ℝ) : ℝ :=
  q.1 * (q.1 ^ 2 + q.2 ^ 2) ^ (-((n : ℝ) + 1) / 2 - k)

/-- The vector part `−ρ (y₀² + ρ²)^{−(n+1)/2−k}` of the generalized Cauchy kernel divided by
`Pₖ(x)`, at `(y₀, ρ)`. -/
def cauchyTypeKernelB (n k : ℕ) (q : ℝ × ℝ) : ℝ :=
  -(q.2 * (q.1 ^ 2 + q.2 ^ 2) ^ (-((n : ℝ) + 1) / 2 - k))

/-- **The source's `A_k^± f`** [DSS92, III.3.1, (3.1), p. 333], without the factor `±1/A_{m+1}`:
`∫₀ᴿ f(t) (x₀ + εt) ((x₀ + εt)² + ρ²)^{−(n+1)/2−k} dt`. -/
def cauchyTypeA (n k : ℕ) (f : ℝ → ℝ) (R ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..R, f t * cauchyTypeKernelA n k (q.1 + ε * t, q.2)

/-- **The source's `B_k^± f`** [DSS92, III.3.1, (3.1), p. 333], without the factor `±1/A_{m+1}`:
`−ρ ∫₀ᴿ f(t) ((x₀ + εt)² + ρ²)^{−(n+1)/2−k} dt`. -/
def cauchyTypeB (n k : ℕ) (f : ℝ → ℝ) (R ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..R, f t * cauchyTypeKernelB n k (q.1 + ε * t, q.2)

variable {k : ℕ} {P : CliffordPolynomial n}

/-- **The generalized Cauchy kernel in polar form**: off the axis,
`Eₖ(y₀, x) = (a(y₀, ρ) + ω b(y₀, ρ)) ρᵏ Pₖ(ω)` with `a`, `b` the kernels above. -/
theorem generalizedCauchyKernel_eq_axialPolarMul (hP : P ∈ homogeneousCliffordSubmodule n k)
    (y₀ : ℝ)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    generalizedCauchyKernel k P (y₀, x) =
      axialPolarMul n (fun q => q.2 ^ k * cauchyTypeKernelA n k q)
        (fun q => q.2 ^ k * cauchyTypeKernelB n k q) (cliffordPolynomialRealize n P) (y₀, x) := by
  have hρ : 0 < √(euclideanSqNorm x) := sqrt_euclideanSqNorm_pos hx
  set ρ := √(euclideanSqNorm x) with hρdef
  have hρ2 : euclideanSqNorm x = ρ ^ 2 := (Real.sq_sqrt (euclideanSqNorm_nonneg x)).symm
  have hxω : x = ρ • (ρ⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hQ : cliffordPolynomialRealize n P x =
      ρ ^ k • cliffordPolynomialRealize n P (ρ⁻¹ • x) := by
    conv_lhs => rw [hxω]
    exact cliffordPolynomialRealize_smul_of_mem_homogeneous hP ρ _
  have hι : CliffordAlgebra.ι (euclideanQuadraticForm n) x =
      ρ • CliffordAlgebra.ι (euclideanQuadraticForm n) (ρ⁻¹ • x) := by
    conv_lhs => rw [hxω]
    exact map_smul _ _ _
  simp only [generalizedCauchyKernel, ckSqNorm, ckParavectorConj, axialPolarMul, cauchyTypeKernelA,
    cauchyTypeKernelB]
  rw [← hρdef, hρ2, hQ, hι, Algebra.algebraMap_eq_smul_one]
  simp only [sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2 <;> ring

/-- The kernels are continuous on `ρ > 0`. -/
theorem continuousAt_cauchyTypeKernelA {q : ℝ × ℝ} (hq : 0 < q.2) :
    ContinuousAt (cauchyTypeKernelA n k) q := by
  have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := by positivity
  unfold cauchyTypeKernelA
  exact continuousAt_fst.mul (((continuousAt_fst.pow 2).add (continuousAt_snd.pow 2)).rpow_const
    (Or.inl hpos.ne'))

theorem continuousAt_cauchyTypeKernelB {q : ℝ × ℝ} (hq : 0 < q.2) :
    ContinuousAt (cauchyTypeKernelB n k) q := by
  have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := by positivity
  unfold cauchyTypeKernelB
  exact (continuousAt_snd.mul (((continuousAt_fst.pow 2).add (continuousAt_snd.pow 2)).rpow_const
    (Or.inl hpos.ne'))).neg

/-- Along the segment the kernels are continuous in `t`, for `ρ > 0`. -/
theorem continuous_cauchyTypeKernelA_shift {x₀ ρ : ℝ} (hρ : 0 < ρ) (ε : ℝ) :
    Continuous fun t : ℝ => cauchyTypeKernelA n k (x₀ + ε * t, ρ) :=
  continuous_iff_continuousAt.2 fun t =>
    (continuousAt_cauchyTypeKernelA (n := n) (k := k) (q := (x₀ + ε * t, ρ)) hρ).comp
      (f := fun t : ℝ => (x₀ + ε * t, ρ)) (by fun_prop)

theorem continuous_cauchyTypeKernelB_shift {x₀ ρ : ℝ} (hρ : 0 < ρ) (ε : ℝ) :
    Continuous fun t : ℝ => cauchyTypeKernelB n k (x₀ + ε * t, ρ) :=
  continuous_iff_continuousAt.2 fun t =>
    (continuousAt_cauchyTypeKernelB (n := n) (k := k) (q := (x₀ + ε * t, ρ)) hρ).comp
      (f := fun t : ℝ => (x₀ + ε * t, ρ)) (by fun_prop)

/-- **(3.1): the Cauchy type integral in polar form** [DSS92, III.3.1, (3.1), p. 333]: off the
axis, `∫₀ᴿ f(t) Eₖ(x₀ + εt, x) dt = (A_k f(x₀, ρ) + ω B_k f(x₀, ρ)) ρᵏ Pₖ(ω)`. -/
theorem cauchyTypeIntegral_eq_axialPolarMul (hP : P ∈ homogeneousCliffordSubmodule n k)
    {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 R)) (ε : ℝ)
    {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0) :
    (𝔈).symm (∫ t in (0 : ℝ)..R,
        f t • ckCoordinates (generalizedCauchyKernel k P) (p.1 + ε * t, p.2)) =
      axialPolarMul n (fun q => q.2 ^ k * cauchyTypeA n k f R ε q)
        (fun q => q.2 ^ k * cauchyTypeB n k f R ε q) (cliffordPolynomialRealize n P) p := by
  obtain ⟨x₀, x⟩ := p
  have hρ : 0 < √(euclideanSqNorm x) := sqrt_euclideanSqNorm_pos hp
  set ρ := √(euclideanSqNorm x) with hρdef
  set w := ρ⁻¹ • x
  set v := 𝔈 (cliffordPolynomialRealize n P w)
  set u := 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) w * cliffordPolynomialRealize n P w)
  have hker : ∀ t : ℝ, ckCoordinates (generalizedCauchyKernel k P) (x₀ + ε * t, x) =
      (ρ ^ k * cauchyTypeKernelA n k (x₀ + ε * t, ρ)) • v +
        (ρ ^ k * cauchyTypeKernelB n k (x₀ + ε * t, ρ)) • u := fun t => by
    simp only [ckCoordinates]
    rw [generalizedCauchyKernel_eq_axialPolarMul hP _ hp, axialPolarMul, map_add, map_smul 𝔈,
      map_smul 𝔈, ← hρdef]
  have hcA : ContinuousOn (fun t => f t * cauchyTypeKernelA n k (x₀ + ε * t, ρ)) (Icc 0 R) :=
    hf.mul (continuous_cauchyTypeKernelA_shift hρ ε).continuousOn
  have hcB : ContinuousOn (fun t => f t * cauchyTypeKernelB n k (x₀ + ε * t, ρ)) (Icc 0 R) :=
    hf.mul (continuous_cauchyTypeKernelB_shift hρ ε).continuousOn
  have hint : ∫ t in (0 : ℝ)..R, f t • ckCoordinates (generalizedCauchyKernel k P) (x₀ + ε * t, x) =
      (ρ ^ k * cauchyTypeA n k f R ε (x₀, ρ)) • v +
        (ρ ^ k * cauchyTypeB n k f R ε (x₀, ρ)) • u := by
    have hfun : (fun t => f t • ckCoordinates (generalizedCauchyKernel k P) (x₀ + ε * t, x)) =
        fun t => (ρ ^ k * (f t * cauchyTypeKernelA n k (x₀ + ε * t, ρ))) • v +
          (ρ ^ k * (f t * cauchyTypeKernelB n k (x₀ + ε * t, ρ))) • u := funext fun t => by
      rw [hker, smul_add, smul_smul, smul_smul]
      congr 2 <;> ring
    have hiA : IntervalIntegrable
        (fun t => (ρ ^ k * (f t * cauchyTypeKernelA n k (x₀ + ε * t, ρ))) • v) volume 0 R :=
      ContinuousOn.intervalIntegrable_of_Icc hR
        ((continuousOn_const.mul hcA).smul continuousOn_const)
    have hiB : IntervalIntegrable
        (fun t => (ρ ^ k * (f t * cauchyTypeKernelB n k (x₀ + ε * t, ρ))) • u) volume 0 R :=
      ContinuousOn.intervalIntegrable_of_Icc hR
        ((continuousOn_const.mul hcB).smul continuousOn_const)
    rw [hfun, intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  rw [hint]
  simp only [axialPolarMul, ← hρdef, map_add, map_smul, LinearEquiv.symm_apply_apply, v, u, w]

/-- `(A + ωB) Q(ω)` at `(x₀, ρ w)`, `|ρ w| = ρ > 0`, is `A(x₀, ρ) Q(w) + B(x₀, ρ) w Q(w)`. -/
theorem axialPolarMul_apply_smul_of_sqrt (A B : ℝ × ℝ → ℝ)
    (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) (x₀ : ℝ) {w : EuclideanPoint n} {ρ : ℝ}
    (hρ : 0 < ρ) (hsq : √(euclideanSqNorm (ρ • w)) = ρ) :
    axialPolarMul n A B Q (x₀, ρ • w) =
      A (x₀, ρ) • Q w + B (x₀, ρ) • (CliffordAlgebra.ι (euclideanQuadraticForm n) w * Q w) := by
  simp only [axialPolarMul, hsq, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]

/-- `∂_ρ (ρᵏ A) = k ρ^{k−1} A + ρᵏ ∂_ρ A`. -/
theorem axialRadialDeriv_pow_mul {A : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hA : DifferentiableAt ℝ A q)
    (hA' : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.2 ^ k * A q) q) :
    axialRadialDeriv (fun q : ℝ × ℝ => q.2 ^ k * A q) q =
      (k : ℝ) * q.2 ^ (k - 1) * A q + q.2 ^ k * axialRadialDeriv A q := by
  obtain ⟨t, ρ⟩ := q
  exact axialRadialDeriv_eq_of_hasDerivAt hA'
    ((hasDerivAt_pow k ρ).mul (hasDerivAt_axialRadialDeriv hA))

/-- **(3.3): the Cauchy type integrals in polar form satisfy**
`ε ∂_ρ A_k f = B_k f' + f(0) b − f(R) b(· + εR)` and
`ε (−∂_ρ B_k f − (2k + n − 1)/ρ B_k f) = A_k f' + f(0) a − f(R) a(· + εR)`
[DSS92, III.3.1, (3.3), p. 334], for `0 < n`, `Pₖ ≠ 0` homogeneous monogenic of degree `k` (which
the identities do not involve), `f` with a continuous derivative on `[0, R]`, on the half plane
`ρ > 0`; `a`, `b` are the scalar and vector parts of the kernel, the boundary terms of the
integration by parts.  `A_k f` and `B_k f` are smooth there.  Read as one identity,
`ε (ω ∂_ρ Λ_k f − (2k + n − 1)/ρ B_k f) = Λ_k f' + f(0) Λ⁰ − f(R) Λ⁰(· + εR)`,
`Λ_k f = A_k f + ω B_k f`: the source's `ω ∂_ρ Λ_k^± f − (2k + m − 1)/ρ B_k^± f = ±Λ_k^± f'`. -/
theorem cauchyTypeA_cauchyTypeB_relations (hn : 0 < n)
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (hP0 : P ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Icc 0 R, HasDerivWithinAt f (f' t) (Icc 0 R) t)
    (hf' : ContinuousOn f' (Icc 0 R)) (ε : ℝ) :
    ContDiffOn ℝ ∞ (cauchyTypeA n k f R ε) {q : ℝ × ℝ | 0 < q.2} ∧
      ContDiffOn ℝ ∞ (cauchyTypeB n k f R ε) {q : ℝ × ℝ | 0 < q.2} ∧
      ∀ q : ℝ × ℝ, 0 < q.2 →
        ε * axialRadialDeriv (cauchyTypeA n k f R ε) q =
            cauchyTypeB n k f' R ε q + f 0 * cauchyTypeKernelB n k q -
              f R * cauchyTypeKernelB n k (q.1 + ε * R, q.2) ∧
          ε * (-axialRadialDeriv (cauchyTypeB n k f R ε) q -
              (2 * (k : ℝ) + n - 1) / q.2 * cauchyTypeB n k f R ε q) =
            cauchyTypeA n k f' R ε q + f 0 * cauchyTypeKernelA n k q -
              f R * cauchyTypeKernelA n k (q.1 + ε * R, q.2) := by
  obtain ⟨hPk, hmono⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  set V : Set (ℝ × ℝ) := {q | 0 < q.2}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_snd
  have hVpos : ∀ q ∈ V, 0 < q.2 := fun q hq => hq
  have hO := isOpen_axialPolarDomain (n := n) hV hVpos
  have hfc : ContinuousOn f (Icc 0 R) := fun t ht => (hf t ht).continuousWithinAt
  set F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun p => (𝔈).symm
    (∫ t in (0 : ℝ)..R, f t • ckCoordinates (generalizedCauchyKernel k P) (p.1 + ε * t, p.2))
  set A' : ℝ × ℝ → ℝ := fun q => q.2 ^ k * cauchyTypeA n k f R ε q
  set B' : ℝ × ℝ → ℝ := fun q => q.2 ^ k * cauchyTypeB n k f R ε q
  have hnz : ∀ p ∈ axialPolarDomain n V, p.2 ≠ 0 := fun p hp h => by
    simp only [axialPolarDomain, V, Set.mem_ofPred_eq, h] at hp
    simp [euclideanSqNorm, euclideanNormSq] at hp
  have hseg : ∀ p ∈ axialPolarDomain n V, p ∈ (axisSegment n ε R)ᶜ := fun p hp ⟨t, _, ht⟩ =>
    hnz p hp (by rw [← ht])
  have hFm := smoothCKMonogenicOnNhd_cauchyTypeIntegral hP hR hfc ε
  have hFs : ContDiffOn ℝ ∞ (ckCoordinates F) (axialPolarDomain n V) :=
    ((smoothCKMonogenicOnNhd_iff_of_isOpen (isOpen_axisSegment_compl ε R)).1 hFm).1.mono hseg
  have hFeq : Set.EqOn F (axialPolarMul n A' B' (cliffordPolynomialRealize n P))
      (axialPolarDomain n V) := fun p hp =>
    cauchyTypeIntegral_eq_axialPolarMul hPk hR hfc ε (hnz p hp)
  obtain ⟨hA', hB'⟩ := contDiffOn_of_eqOn_axialPolarMul hn hVpos hPk hP0 hFs hFeq
  have hdiv : ∀ {G : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => q.2 ^ k * G q) V →
      ContDiffOn ℝ ∞ G V := fun {G} hG =>
    (hG.div (contDiffOn_snd.pow k) fun q hq => pow_ne_zero _ (hVpos q hq).ne').congr
      fun q hq => by rw [Pi.div_apply]; field_simp [pow_ne_zero k (hVpos q hq).ne']
  have hA := hdiv hA'
  have hB := hdiv hB'
  refine ⟨hA, hB, fun q hq => ?_⟩
  obtain ⟨x₀, ρ⟩ := q
  have hρ : 0 < ρ := hq
  obtain ⟨u, hu⟩ := exists_unitSphere_realize_ne_zero hn hPk hP0
  set w := euclideanSpaceEquiv n u.1
  have hw : euclideanSqNorm w = 1 := by
    simpa [w, euclideanSqNorm, euclideanNormSq, euclideanSpaceEquiv] using
      sum_sq_of_mem_unitSphere u.2
  have hsq : √(euclideanSqNorm (ρ • w)) = ρ := sqrt_euclideanSqNorm_smul_unitSphere u hρ.le
  set p : ℝ × EuclideanPoint n := (x₀, ρ • w)
  have hpV : p ∈ axialPolarDomain n V := by
    show (x₀, √(euclideanSqNorm (ρ • w))) ∈ V
    rwa [hsq]
  have hp2 : p.2 ≠ 0 := hnz p hpV
  -- the spatial Dirac operator, through the polar formula
  have hgerm : F =ᶠ[𝓝 p] axialPolarMul n A' B' (cliffordPolynomialRealize n P) :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hpV) hFeq
  have hS := smoothCKSpatialDirac_axialPolarMul hV hVpos hPk hmono hA' hB' hpV
  rw [← smoothCKSpatialDirac_congr_of_eventuallyEq hgerm] at hS
  -- the spatial Dirac operator, through (3.2)
  have hL := smul_smoothCKSpatialDirac_cauchyTypeIntegral hP hR hf hf' ε (hseg p hpV)
  rw [hS, cauchyTypeIntegral_eq_axialPolarMul hPk hR hf' ε hp2,
    generalizedCauchyKernel_eq_axialPolarMul hPk _ hp2,
        generalizedCauchyKernel_eq_axialPolarMul hPk _ hp2] at hL
  simp only [p, axialPolarMul_apply_smul_of_sqrt _ _ _ _ hρ hsq] at hL
  set Y := cliffordPolynomialRealize n P w
  set Z := CliffordAlgebra.ι (euclideanQuadraticForm n) w * Y
  -- differentiability of the coefficients at `(x₀, ρ)`
  have hqV : (x₀, ρ) ∈ V := hρ
  have hdA := (hA.contDiffAt (hV.mem_nhds hqV)).differentiableAt (n := ∞) (by simp)
  have hdB := (hB.contDiffAt (hV.mem_nhds hqV)).differentiableAt (n := ∞) (by simp)
  have hdA' := (hA'.contDiffAt (hV.mem_nhds hqV)).differentiableAt (n := ∞) (by simp)
  have hdB' := (hB'.contDiffAt (hV.mem_nhds hqV)).differentiableAt (n := ∞) (by simp)
  have hrA := axialRadialDeriv_pow_mul (k := k) hdA hdA'
  have hrB := axialRadialDeriv_pow_mul (k := k) hdB hdB'
  have hkpow := natCast_mul_pow_sub_one_eq k hρ.ne'
  set a := cauchyTypeA n k f R ε (x₀, ρ)
  set b := cauchyTypeB n k f R ε (x₀, ρ)
  set da := axialRadialDeriv (cauchyTypeA n k f R ε) (x₀, ρ)
  set db := axialRadialDeriv (cauchyTypeB n k f R ε) (x₀, ρ)
  set c1 : ℝ := ε * (ρ ^ k * (-db - (2 * (k : ℝ) + n - 1) / ρ * b)) -
    (ρ ^ k * cauchyTypeA n k f' R ε (x₀, ρ) + f 0 * (ρ ^ k * cauchyTypeKernelA n k (x₀, ρ)) -
      f R * (ρ ^ k * cauchyTypeKernelA n k (x₀ + ε * R, ρ)))
  set c2 : ℝ := ε * (ρ ^ k * da) -
    (ρ ^ k * cauchyTypeB n k f' R ε (x₀, ρ) + f 0 * (ρ ^ k * cauchyTypeKernelB n k (x₀, ρ)) -
      f R * (ρ ^ k * cauchyTypeKernelB n k (x₀ + ε * R, ρ)))
  have hX1 : -axialRadialDeriv B' (x₀, ρ) - ((n : ℝ) + k - 1) / ρ * B' (x₀, ρ) =
      ρ ^ k * (-db - (2 * (k : ℝ) + n - 1) / ρ * b) := by
    rw [hrB, hkpow]; simp only [B']; field_simp; ring
  have hX2 : axialRadialDeriv A' (x₀, ρ) - k / ρ * A' (x₀, ρ) = ρ ^ k * da := by
    rw [hrA, hkpow]; simp only [A']; field_simp; ring
  simp only [hX1, hX2] at hL
  have h0 : c1 • Y + c2 • Z = 0 := by
    have : c1 • Y + c2 • Z =
        ε • ((ρ ^ k * (-db - (2 * (k : ℝ) + n - 1) / ρ * b)) • Y + (ρ ^ k * da) • Z) -
          (((ρ ^ k * cauchyTypeA n k f' R ε (x₀, ρ)) • Y +
              (ρ ^ k * cauchyTypeB n k f' R ε (x₀, ρ)) • Z) +
            f 0 • ((ρ ^ k * cauchyTypeKernelA n k (x₀, ρ)) • Y +
              (ρ ^ k * cauchyTypeKernelB n k (x₀, ρ)) • Z) -
            f R • ((ρ ^ k * cauchyTypeKernelA n k (x₀ + ε * R, ρ)) • Y +
              (ρ ^ k * cauchyTypeKernelB n k (x₀ + ε * R, ρ)) • Z)) := by
      simp only [c1, c2]
      module
    rw [this, hL, sub_self]
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_add_smul_ι_mul_eq_zero hw hu h0
  have hρk : ρ ^ k ≠ 0 := pow_ne_zero _ hρ.ne'
  simp only [c1, c2] at h1 h2
  exact ⟨mul_left_cancel₀ hρk (by linear_combination h2),
    mul_left_cancel₀ hρk (by linear_combination h1)⟩

end CliffordAnalysis
