/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.FueterSceLocal

/-!
# Axially monogenic functions of degree `k` in polar form

[DSS92, III.2.1, pp. 310–311] reduces the CK extension of an `SO(n)`-invariant analytic datum
to functions `(A(x₀, ρ) + ω B(x₀, ρ)) Pₖ(ω)`, `ρ = |x|`, `ω = x/ρ`, `Pₖ` an inner spherical
monogenic of degree `k`, and states that these are monogenic for the Cauchy–Riemann operator
`∂ₓ₀ + ∂ₓ` exactly when `A`, `B` solve the plane elliptic system

`(II)'  ∂ₓ₀A − ∂_ρB = (k + m − 1)/ρ · B,   ∂ₓ₀B + ∂_ρA = k/ρ · A`,

the system of the axially monogenic functions of degree `k`.  Here, with `m = n`:

* `axialPolarMul` — the function `(A(x₀, ρ) + ω B(x₀, ρ)) Q(ω)`; `axialPolarDomain n V` — the
  points with `(x₀, |x|) ∈ V`, for `V` a set of the half plane `ρ > 0`.
* `axialPolarMul_eq_smoothAxialMul` — off the axis it is the `(x₀, |x|²)` form
  `(a + x b) Pₖ(x)` of `Axial/Sommen.lean`, `a = A/ρᵏ`, `b = B/ρ^{k+1}` (`axialPolarCoeff`).
* `smoothCKDirac_smoothAxialMul_of_contDiffOn` — the Dirac formula of
  `smoothCKDirac_smoothAxialMul` for coefficients smooth on an open set only, with no
  Cauchy–Riemann hypothesis.
* `smoothCKDirac_axialPolarMul` — **the Cauchy–Riemann operator on the polar form**: for `A`,
  `B` smooth on an open `V ⊆ {ρ > 0}`,
  `(∂ₓ₀ + ∂ₓ)[(A + ωB) Pₖ(ω)] = [(∂₀A − ∂_ρB − (k + n − 1)/ρ B) + ω (∂₀B + ∂_ρA − k/ρ A)] Pₖ(ω)`
  on `axialPolarDomain n V`.
* `smoothCKTimeDerivative_axialPolarMul`, `smoothCKSpatialDirac_axialPolarMul` — its two parts:
  `∂₀[(A + ωB) Pₖ(ω)] = (∂₀A + ω ∂₀B) Pₖ(ω)` and
  `∂ₓ[(A + ωB) Pₖ(ω)] = [(−∂_ρB − (k + n − 1)/ρ B) + ω (∂_ρA − k/ρ A)] Pₖ(ω)`, the source's
  `∂ₓ = ω(∂_ρ + Γ_ω/ρ)` with `Γ_ω Pₖ(ω) = −k Pₖ(ω)`, `Γ_ω(ω Pₖ(ω)) = (k + m − 1) ω Pₖ(ω)`
  [DSS92, III.3.1, p. 334].
* `eq_zero_of_smul_add_smul_ι_mul_eq_zero` — `Y`, `ωY` are independent over `ℝ` for `|ω| = 1`,
  `Y ≠ 0`.
* `smoothCKMonogenicOnNhd_axialPolarMul` — `(II)'` on `V` makes `(A + ωB) Pₖ(ω)` monogenic on
  `axialPolarDomain n V`.
* `smoothCKMonogenicOnNhd_axialPolarMul_iff` — **the CK-extension principle in axial form**: for
  `0 < n` and `Pₖ ≠ 0`, `(A + ωB) Pₖ(ω)` is monogenic on `axialPolarDomain n V` if and only if
  `(II)'` holds on `V`.
* `contDiffOn_of_eqOn_axialPolarMul`, `axialPolarCauchyRiemann_of_smoothCKMonogenicOnNhd` —
  **no regularity of `A`, `B` is needed for the "only if"**: a smooth `F = (A + ωB) Pₖ(ω)` has
  smooth coefficients (along a ray `x = ρw` with `Pₖ(w) ≠ 0`, `(A, B)` is a linear image of
  `F`), so every monogenic `F` of this form has `A`, `B` smooth and solving `(II)'`.

## Deviations from the source

The source works on an `SO(m)`-invariant open set with real-analytic data and writes the
Cauchy–Riemann operator through `ℝ_{0,m}` ([DSS92, III.2, p. 310]); here `A`, `B` are `C^∞` on an
open set `V` of the half plane `ρ > 0`, so the statement is off the axis, and monogenicity is
`SmoothCKMonogenicOnNhd` for `∂₀ + D` in `Cl_{0,n}`, `m = n`.  The source's `Pₖ(ω)` is the
realization of a homogeneous monogenic polynomial `Pₖ` read at `ω = x/|x|`; `Pₖ ≠ 0` and `0 < n`
are needed for the "only if", which the source asserts without comment.  The source's
decomposition of an analytic `f(x)` into finitely many such terms per degree, from
`dim M⁺(m; k; V) < ∞`, is not restated here.  `∂_ρ` is `axialRadialDeriv`, the partial derivative
in the second variable of the plane, here the variable `ρ` (in `Axial/Basic.lean` it is applied
to the variable `s = ρ²`).  The `(x₀, |x|²)` form of the "only if", for `a`, `b` smooth on an
open set of the coefficient plane and including the axis, is
`axialCauchyRiemann_of_smoothCKMonogenicOnNhd_smoothAxialMul`
(`CKSmooth/AxialUniquenessDegree.lean`, a higher layer); here the source's polar form, off the
axis, where `A`, `B` need not come from such `a`, `b`.

See the reference key in `references.md`.
-/

@[expose] public section

open scoped ContDiff Topology
open Filter

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Polar axial functions -/

/-- **The polar axial function** `(A(x₀, ρ) + ω B(x₀, ρ)) Q(ω)`, `ρ = |x|`, `ω = x/ρ`, for real
coefficients `A`, `B` of `(x₀, ρ)` and a Clifford-valued `Q` of the spatial variable.  For `Q` a
homogeneous monogenic polynomial `Pₖ` these are the functions `A_{k,ω} + ω B_{k,ω}` of
[DSS92, III.2.1, p. 311].  On the axis `x = 0` the formula reads `A(x₀, 0) Q(0)`; nothing here
uses it there. -/
def axialPolarMul (n : ℕ) (A B : ℝ × ℝ → ℝ) (Q : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  A (p.1, √(euclideanSqNorm p.2)) • Q ((√(euclideanSqNorm p.2))⁻¹ • p.2) +
    B (p.1, √(euclideanSqNorm p.2)) •
      (CliffordAlgebra.ι (euclideanQuadraticForm n) ((√(euclideanSqNorm p.2))⁻¹ • p.2) *
        Q ((√(euclideanSqNorm p.2))⁻¹ • p.2))

/-- **The axially symmetric set over `V`** in polar coordinates: the points `(x₀, x)` with
`(x₀, |x|) ∈ V`, for `V` a set of the half plane `(x₀, ρ)`. -/
def axialPolarDomain (n : ℕ) (V : Set (ℝ × ℝ)) : Set (ℝ × EuclideanPoint n) :=
  {p | (p.1, √(euclideanSqNorm p.2)) ∈ V}

/-- The set of the coefficient plane `(x₀, s)`, `s = ρ²`, over `V`: `s > 0` and `(x₀, √s) ∈ V`. -/
def axialPolarSquare (V : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q | 0 < q.2 ∧ (q.1, √q.2) ∈ V}

/-- The coefficient `A(x₀, √s)/(√s)ʲ` of the coefficient plane `(x₀, s)`, `s = |x|²`, which
turns `A(x₀, ρ)` times a factor homogeneous of degree `j` in `ω` into one of degree `0` in `x`. -/
def axialPolarCoeff (j : ℕ) (A : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => A (q.1, √q.2) * ((√q.2) ^ j)⁻¹

variable {V : Set (ℝ × ℝ)}

theorem isOpen_axialPolarSquare (hV : IsOpen V) : IsOpen (axialPolarSquare V) :=
  (isOpen_lt continuous_const continuous_snd).inter
    (hV.preimage (continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd)))

/-- Over a set of the open half plane `ρ > 0`, the polar axial set is the axial set over its
image in the coefficient plane. -/
theorem axialPolarDomain_eq (hV : ∀ q ∈ V, 0 < q.2) :
    axialPolarDomain n V = axialDomain n (axialPolarSquare V) := by
  ext p
  simp only [axialPolarDomain, axialDomain, axialPolarSquare, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨Real.sqrt_pos.1 (hV _ h), h⟩, fun h => h.2⟩

theorem isOpen_axialPolarDomain (hV : IsOpen V) (hVpos : ∀ q ∈ V, 0 < q.2) :
    IsOpen (axialPolarDomain n V) := by
  rw [axialPolarDomain_eq hVpos]
  exact isOpen_axialDomain (isOpen_axialPolarSquare hV)

/-- Off the axis, `ρ = √|x|² > 0`. -/
theorem sqrt_euclideanSqNorm_pos {x : EuclideanPoint n} (hx : x ≠ 0) :
    0 < √(euclideanSqNorm x) :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (euclideanSqNorm_nonneg x)
    (fun h => hx (euclideanSqNorm_eq_zero_iff.1 h.symm)))

/-- **Off the axis the polar form is the `(x₀, |x|²)` form**: for `Q = Pₖ` homogeneous of degree
`k`, `(A + ωB) Pₖ(ω) = (a + x b) Pₖ(x)` with `a = A(x₀, ρ)/ρᵏ`, `b = B(x₀, ρ)/ρ^{k+1}`. -/
theorem axialPolarMul_eq_smoothAxialMul {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (A B : ℝ × ℝ → ℝ) {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) :
    axialPolarMul n A B (cliffordPolynomialRealize n P) p =
      smoothAxialMul n (axialPolarCoeff k A) (axialPolarCoeff (k + 1) B)
        (cliffordPolynomialRealize n P) p := by
  obtain ⟨t, x⟩ := p
  have hρ : 0 < √(euclideanSqNorm x) := sqrt_euclideanSqNorm_pos hp
  set ρ := √(euclideanSqNorm x) with hρdef
  have hx : x = ρ • (ρ⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hQ : cliffordPolynomialRealize n P x =
      ρ ^ k • cliffordPolynomialRealize n P (ρ⁻¹ • x) := by
    conv_lhs => rw [hx]
    exact cliffordPolynomialRealize_smul_of_mem_homogeneous hP ρ _
  have hι : CliffordAlgebra.ι (euclideanQuadraticForm n) x =
      ρ • CliffordAlgebra.ι (euclideanQuadraticForm n) (ρ⁻¹ • x) := by
    conv_lhs => rw [hx]
    exact map_smul _ _ _
  simp only [axialPolarMul, smoothAxialMul_apply, axialPolarCoeff]
  rw [← hρdef, hQ, hι, smul_smul, smul_mul_smul_comm, smul_smul]
  have h1 : A (t, ρ) * (ρ ^ k)⁻¹ * ρ ^ k = A (t, ρ) := by field_simp
  have h2 : B (t, ρ) * (ρ ^ (k + 1))⁻¹ * (ρ * ρ ^ k) = B (t, ρ) := by
    rw [← pow_succ']
    field_simp
  rw [h1, h2]

/-- The coefficients `axialPolarCoeff` are smooth on `axialPolarSquare V` when `A` is smooth on
`V`. -/
theorem contDiffOn_axialPolarCoeff (j : ℕ) {A : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ ∞ A V) :
    ContDiffOn ℝ ∞ (axialPolarCoeff j A) (axialPolarSquare V) := by
  have hsqrt : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => √q.2) (axialPolarSquare V) := fun q hq =>
    ((Real.contDiffAt_sqrt hq.1.ne').comp q contDiffAt_snd).contDiffWithinAt
  have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (q.1, √q.2)) (axialPolarSquare V) :=
    contDiffOn_fst.prodMk hsqrt
  exact (hA.comp hmap fun q hq => hq.2).mul
    ((hsqrt.pow j).inv fun q hq => pow_ne_zero _ (Real.sqrt_pos.2 hq.1).ne')

/-- `∂₀` of `axialPolarCoeff j A` is `∂₀A/ρʲ`. -/
theorem axialTimeDeriv_axialPolarCoeff (j : ℕ) {A : ℝ × ℝ → ℝ} {t s : ℝ}
    (hA : DifferentiableAt ℝ A (t, √s)) (hc : DifferentiableAt ℝ (axialPolarCoeff j A) (t, s)) :
    axialTimeDeriv (axialPolarCoeff j A) (t, s) = axialTimeDeriv A (t, √s) * ((√s) ^ j)⁻¹ :=
  axialTimeDeriv_eq_of_hasDerivAt hc (show HasDerivAt (fun t' => A (t', √s) * ((√s) ^ j)⁻¹) _ t
    from (hasDerivAt_axialTimeDeriv hA).mul_const _)

/-- `∂_s` of `axialPolarCoeff j A`, by the chain rule through `ρ = √s`. -/
theorem axialRadialDeriv_axialPolarCoeff (j : ℕ) {A : ℝ × ℝ → ℝ} {t s : ℝ} (hs : 0 < s)
    (hA : DifferentiableAt ℝ A (t, √s)) (hc : DifferentiableAt ℝ (axialPolarCoeff j A) (t, s)) :
    axialRadialDeriv (axialPolarCoeff j A) (t, s) =
      axialRadialDeriv A (t, √s) * (1 / (2 * √s)) * ((√s) ^ j)⁻¹ +
        A (t, √s) * (-((j : ℝ) * (√s) ^ (j - 1) * (1 / (2 * √s))) / ((√s) ^ j) ^ 2) := by
  have h1 : HasDerivAt (fun s' => A (t, √s')) (axialRadialDeriv A (t, √s) * (1 / (2 * √s))) s :=
    (hasDerivAt_axialRadialDeriv hA).comp s (Real.hasDerivAt_sqrt hs.ne')
  have h2 : HasDerivAt (fun s' : ℝ => ((√s') ^ j)⁻¹)
      (-((j : ℝ) * (√s) ^ (j - 1) * (1 / (2 * √s))) / ((√s) ^ j) ^ 2) s :=
    ((Real.hasDerivAt_sqrt hs.ne').pow j).inv (pow_ne_zero _ (Real.sqrt_pos.2 hs).ne')
  exact axialRadialDeriv_eq_of_hasDerivAt hc (h1.mul h2)

/-! ### The Dirac operator on `(a + x b) Q` with coefficients smooth on an open set -/

section Local

variable {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ} {lam : ℝ}
  {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}

/-- **`(∂₀ + D)(F Q) = ((∂₀a − (n + 2λ) b − 2s ∂_s b) + x (∂₀b + 2 ∂_s a)) Q` on
`axialDomain n U`** for coefficients smooth on the open set `U`, with no Cauchy–Riemann
hypothesis: `smoothCKDirac_smoothAxialMul`, localized. -/
theorem smoothCKDirac_smoothAxialMul_of_contDiffOn (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = lam • Q x)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialDomain n U) :
    smoothCKDirac (smoothAxialMul n a b Q) p =
      smoothAxialMul n
        (fun q => axialTimeDeriv a q - ((n : ℝ) + 2 * lam) * b q - 2 * q.2 * axialRadialDeriv b q)
        (fun q => axialTimeDeriv b q + 2 * axialRadialDeriv a q) Q p := by
  obtain ⟨a', ha', haa'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn ha hU hp
  obtain ⟨b', hb', hbb'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn hb hU hp
  rw [smoothCKDirac_congr_of_eventuallyEq (smoothAxialMul_eventuallyEq_of_eventuallyEq haa' hbb'),
    smoothCKDirac_smoothAxialMul (ha'.of_le (by simp)) (hb'.of_le (by simp)) hQ hE]
  refine smoothAxialMul_congr_apply Q ?_ ?_
  · rw [← (axialTimeDeriv_eventuallyEq haa').eq_of_nhds, ← hbb'.eq_of_nhds,
      ← (axialRadialDeriv_eventuallyEq hbb').eq_of_nhds]
  · rw [← (axialTimeDeriv_eventuallyEq hbb').eq_of_nhds,
      ← (axialRadialDeriv_eventuallyEq haa').eq_of_nhds]

end Local

/-! ### The axial Cauchy–Riemann system in polar form -/

/-- `k ρ^{k−1} = k ρᵏ/ρ`, also at `k = 0`. -/
theorem natCast_mul_pow_sub_one_eq (k : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (k : ℝ) * ρ ^ (k - 1) = k * ρ ^ k / ρ := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp

variable {k : ℕ} {P : CliffordPolynomial n} {A B : ℝ × ℝ → ℝ}

/-- Points over `axialPolarSquare V` are off the axis. -/
private theorem snd_ne_zero_of_mem_axialDomain {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n (axialPolarSquare V)) : p.2 ≠ 0 := fun h => by
  have := hp.1
  rw [h] at this
  simp [euclideanSqNorm, euclideanNormSq] at this

/-- Near a point over `axialPolarSquare V` the polar form is the `(x₀, |x|²)` form. -/
private theorem axialPolarMul_eventuallyEq (hV : IsOpen V)
    (hP : P ∈ homogeneousCliffordSubmodule n k) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n (axialPolarSquare V)) :
    axialPolarMul n A B (cliffordPolynomialRealize n P) =ᶠ[𝓝 p]
      smoothAxialMul n (axialPolarCoeff k A) (axialPolarCoeff (k + 1) B)
        (cliffordPolynomialRealize n P) := by
  filter_upwards [(isOpen_axialDomain (isOpen_axialPolarSquare hV)).mem_nhds hp] with p' hp'
  exact axialPolarMul_eq_smoothAxialMul hP A B (snd_ne_zero_of_mem_axialDomain hp')

/-- **The polar axial function is smooth on `axialPolarDomain n V`** when `A`, `B` are smooth
on `V ⊆ {ρ > 0}`. -/
theorem contDiffOn_ckCoordinates_axialPolarMul (hVpos : ∀ q ∈ V, 0 < q.2)
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hA : ContDiffOn ℝ ∞ A V)
    (hB : ContDiffOn ℝ ∞ B V) :
    ContDiffOn ℝ ∞ (ckCoordinates (axialPolarMul n A B (cliffordPolynomialRealize n P)))
      (axialPolarDomain n V) := by
  rw [axialPolarDomain_eq hVpos]
  refine (contDiffOn_ckCoordinates_smoothAxialMul (contDiffOn_axialPolarCoeff k hA)
    (contDiffOn_axialPolarCoeff (k + 1) hB) (cliffordPolynomialRealize_smooth P)).congr
    fun p hp => ?_
  simp only [ckCoordinates,
    axialPolarMul_eq_smoothAxialMul hP A B (snd_ne_zero_of_mem_axialDomain hp)]

/-- **`(∂ₓ₀ + ∂ₓ)[(A + ωB) Pₖ(ω)] = [(∂₀A − ∂_ρB − (k + n − 1)/ρ B) + ω (∂₀B + ∂_ρA − k/ρ A)]
Pₖ(ω)`** off the axis, for `A`, `B` smooth on an open `V ⊆ {ρ > 0}` and `Pₖ` homogeneous
monogenic of degree `k` [DSS92, III.2.1, p. 311]: the Cauchy–Riemann operator maps the polar
axial functions of degree `k` to polar axial functions of degree `k`.  Here `∂₀` and `∂_ρ` are
`axialTimeDeriv` and `axialRadialDeriv`, the partial derivatives in the two variables of the
half plane `(x₀, ρ)`. -/
theorem smoothCKDirac_axialPolarMul (hV : IsOpen V) (hVpos : ∀ q ∈ V, 0 < q.2)
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P)
    (hA : ContDiffOn ℝ ∞ A V) (hB : ContDiffOn ℝ ∞ B V) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialPolarDomain n V) :
    smoothCKDirac (axialPolarMul n A B (cliffordPolynomialRealize n P)) p =
      axialPolarMul n
        (fun q => axialTimeDeriv A q - axialRadialDeriv B q - ((n : ℝ) + k - 1) / q.2 * B q)
        (fun q => axialTimeDeriv B q + axialRadialDeriv A q - k / q.2 * A q)
        (cliffordPolynomialRealize n P) p := by
  set U := axialPolarSquare V
  have hU : IsOpen U := isOpen_axialPolarSquare hV
  have hpU : p ∈ axialDomain n U := by rwa [← axialPolarDomain_eq hVpos]
  have hgerm := axialPolarMul_eventuallyEq (A := A) (B := B) hV hP hpU
  have hcA := contDiffOn_axialPolarCoeff k hA
  have hcB := contDiffOn_axialPolarCoeff (k + 1) hB
  rw [smoothCKDirac_congr_of_eventuallyEq hgerm,
    smoothCKDirac_smoothAxialMul_of_contDiffOn hU hcA hcB
      (polynomialMonogenic_realize_smoothMonogenic hmono)
      (smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous hP) hpU,
    axialPolarMul_eq_smoothAxialMul hP _ _ (snd_ne_zero_of_mem_axialDomain hpU)]
  obtain ⟨t, x⟩ := p
  have hs : 0 < euclideanSqNorm x := hpU.1
  have hqV : (t, √(euclideanSqNorm x)) ∈ V := hpU.2
  set s := euclideanSqNorm x with hsdef
  have hρ : 0 < √s := Real.sqrt_pos.2 hs
  have hρs : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hdA : DifferentiableAt ℝ A (t, √s) :=
    (hA.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simp)
  have hdB : DifferentiableAt ℝ B (t, √s) :=
    (hB.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simp)
  have hdcA : DifferentiableAt ℝ (axialPolarCoeff k A) (t, s) :=
    (hcA.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hdcB : DifferentiableAt ℝ (axialPolarCoeff (k + 1) B) (t, s) :=
    (hcB.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  refine smoothAxialMul_congr_apply _ ?_ ?_
  · simp only
    rw [axialTimeDeriv_axialPolarCoeff k hdA hdcA,
      axialRadialDeriv_axialPolarCoeff (k + 1) hs hdB hdcB, Nat.add_sub_cancel]
    simp only [axialPolarCoeff, ← hsdef]
    generalize √s = ρ at hρ hρs ⊢
    rw [← hρs]
    field_simp
    push_cast
    ring
  · simp only
    rw [axialTimeDeriv_axialPolarCoeff (k + 1) hdB hdcB,
      axialRadialDeriv_axialPolarCoeff k hs hdA hdcA, natCast_mul_pow_sub_one_eq k hρ.ne']
    simp only [axialPolarCoeff, ← hsdef]
    field_simp
    ring

/-- **`∂₀[(A + ωB) Pₖ(ω)] = (∂₀A + ω ∂₀B) Pₖ(ω)`** off the axis, for `A`, `B` smooth on an open
`V ⊆ {ρ > 0}`. -/
theorem smoothCKTimeDerivative_axialPolarMul (hV : IsOpen V) (hVpos : ∀ q ∈ V, 0 < q.2)
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hA : ContDiffOn ℝ ∞ A V)
    (hB : ContDiffOn ℝ ∞ B V) {p : ℝ × EuclideanPoint n} (hp : p ∈ axialPolarDomain n V) :
    smoothCKTimeDerivative (axialPolarMul n A B (cliffordPolynomialRealize n P)) p =
      axialPolarMul n (axialTimeDeriv A) (axialTimeDeriv B) (cliffordPolynomialRealize n P) p := by
  set U := axialPolarSquare V
  have hU : IsOpen U := isOpen_axialPolarSquare hV
  have hpU : p ∈ axialDomain n U := by rwa [← axialPolarDomain_eq hVpos]
  have hgerm := axialPolarMul_eventuallyEq (A := A) (B := B) hV hP hpU
  have hcA := contDiffOn_axialPolarCoeff k hA
  have hcB := contDiffOn_axialPolarCoeff (k + 1) hB
  obtain ⟨a', ha', haa'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn hcA hU hpU
  obtain ⟨b', hb', hbb'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn hcB hU hpU
  rw [smoothCKTimeDerivative_congr_of_eventuallyEq hgerm,
    smoothCKTimeDerivative_congr_of_eventuallyEq
      (smoothAxialMul_eventuallyEq_of_eventuallyEq haa' hbb'),
    smoothCKTimeDerivative_smoothAxialMul (ha'.differentiable (by simp))
      (hb'.differentiable (by simp)),
    axialPolarMul_eq_smoothAxialMul hP _ _ (snd_ne_zero_of_mem_axialDomain hpU)]
  obtain ⟨t, x⟩ := p
  have hs : 0 < euclideanSqNorm x := hpU.1
  have hqV : (t, √(euclideanSqNorm x)) ∈ V := hpU.2
  have hdA : DifferentiableAt ℝ A (t, √(euclideanSqNorm x)) :=
    (hA.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simp)
  have hdB : DifferentiableAt ℝ B (t, √(euclideanSqNorm x)) :=
    (hB.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simp)
  have hdcA : DifferentiableAt ℝ (axialPolarCoeff k A) (t, euclideanSqNorm x) :=
    (hcA.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hdcB : DifferentiableAt ℝ (axialPolarCoeff (k + 1) B) (t, euclideanSqNorm x) :=
    (hcB.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  refine smoothAxialMul_congr_apply _ ?_ ?_
  · rw [← (axialTimeDeriv_eventuallyEq haa').eq_of_nhds,
      axialTimeDeriv_axialPolarCoeff k hdA hdcA]
    rfl
  · rw [← (axialTimeDeriv_eventuallyEq hbb').eq_of_nhds,
      axialTimeDeriv_axialPolarCoeff (k + 1) hdB hdcB]
    rfl

/-- `axialPolarMul` is additive in the coefficient pair. -/
theorem axialPolarMul_sub_apply (A B A' B' : ℝ × ℝ → ℝ)
    (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    axialPolarMul n A B Q p - axialPolarMul n A' B' Q p =
      axialPolarMul n (fun q => A q - A' q) (fun q => B q - B' q) Q p := by
  simp only [axialPolarMul, sub_smul]
  abel

/-- **The spatial Dirac operator on the polar form**:
`∂ₓ[(A + ωB) Pₖ(ω)] = [(−∂_ρB − (k + n − 1)/ρ B) + ω (∂_ρA − k/ρ A)] Pₖ(ω)` off the axis, for
`A`, `B` smooth on an open `V ⊆ {ρ > 0}`: `∂ₓ = ω(∂_ρ + Γ/ρ)` with `Γ Pₖ(ω) = −k Pₖ(ω)`,
`Γ(ω Pₖ(ω)) = (k + n − 1) ω Pₖ(ω)` [DSS92, III.3.1, p. 334]. -/
theorem smoothCKSpatialDirac_axialPolarMul (hV : IsOpen V) (hVpos : ∀ q ∈ V, 0 < q.2)
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P)
    (hA : ContDiffOn ℝ ∞ A V) (hB : ContDiffOn ℝ ∞ B V) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialPolarDomain n V) :
    smoothCKSpatialDirac (axialPolarMul n A B (cliffordPolynomialRealize n P)) p =
      axialPolarMul n (fun q => -axialRadialDeriv B q - ((n : ℝ) + k - 1) / q.2 * B q)
        (fun q => axialRadialDeriv A q - k / q.2 * A q) (cliffordPolynomialRealize n P) p := by
  have h := smoothCKDirac_axialPolarMul hV hVpos hP hmono hA hB hp
  rw [smoothCKDirac, smoothCKTimeDerivative_axialPolarMul hV hVpos hP hA hB hp] at h
  rw [eq_sub_of_add_eq' h, axialPolarMul_sub_apply]
  congr 1 <;> funext q <;> ring

/-- **`Y` and `ωY` are independent over `ℝ`** for a unit vector `ω` and `Y ≠ 0`: if
`c Y + d ωY = 0` then `c = d = 0`, since `(c − dω)(c + dω) = c² + d²`. -/
theorem eq_zero_of_smul_add_smul_ι_mul_eq_zero {w : EuclideanPoint n}
    (hw : euclideanSqNorm w = 1) {Y : EuclideanCliffordAlgebra n} (hY : Y ≠ 0) {c d : ℝ}
    (h : c • Y + d • (CliffordAlgebra.ι (euclideanQuadraticForm n) w * Y) = 0) :
    c = 0 ∧ d = 0 := by
  set W := CliffordAlgebra.ι (euclideanQuadraticForm n) w
  have hWW : W * W = (-1 : ℝ) • (1 : EuclideanCliffordAlgebra n) := by
    rw [ι_mul_ι_self, hw]
  have hprod : (c • (1 : EuclideanCliffordAlgebra n) - d • W) * (c • Y + d • (W * Y)) =
      (c ^ 2 + d ^ 2) • Y := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, ← mul_assoc, hWW]
    module
  rw [h, mul_zero] at hprod
  have hcd : c ^ 2 + d ^ 2 = 0 := (smul_eq_zero.1 hprod.symm).resolve_right hY
  constructor <;> nlinarith [sq_nonneg c, sq_nonneg d]

/-- **`(II)'` is sufficient**: for `Pₖ` homogeneous monogenic of degree `k` and `A`, `B` smooth on
an open `V ⊆ {ρ > 0}` solving `∂₀A − ∂_ρB = (k + n − 1)/ρ B`, `∂₀B + ∂_ρA = k/ρ A` on `V`,
`(A + ωB) Pₖ(ω)` is monogenic on `axialPolarDomain n V` [DSS92, III.2.1, p. 311]. -/
theorem smoothCKMonogenicOnNhd_axialPolarMul (hV : IsOpen V) (hVpos : ∀ q ∈ V, 0 < q.2)
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P)
    (hA : ContDiffOn ℝ ∞ A V) (hB : ContDiffOn ℝ ∞ B V)
    (hsys : ∀ q ∈ V, axialTimeDeriv A q - axialRadialDeriv B q = ((n : ℝ) + k - 1) / q.2 * B q ∧
      axialTimeDeriv B q + axialRadialDeriv A q = k / q.2 * A q) :
    SmoothCKMonogenicOnNhd (axialPolarMul n A B (cliffordPolynomialRealize n P))
      (axialPolarDomain n V) := by
  rw [smoothCKMonogenicOnNhd_iff_of_isOpen (isOpen_axialPolarDomain hV hVpos)]
  refine ⟨contDiffOn_ckCoordinates_axialPolarMul hVpos hP hA hB, fun p hp => ?_⟩
  rw [smoothCKDirac_axialPolarMul hV hVpos hP hmono hA hB hp]
  obtain ⟨h1, h2⟩ := hsys _ hp
  simp only [axialPolarMul, h1, h2, sub_self, zero_smul, add_zero, Pi.zero_apply]

/-- A nonzero homogeneous polynomial does not vanish on the whole sphere. -/
theorem exists_unitSphere_realize_ne_zero (hn : 0 < n)
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hP0 : P ≠ 0) :
    ∃ u : unitSphere n, cliffordPolynomialRealize n P (euclideanSpaceEquiv n u.1) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hP0 (eq_zero_of_sphereRestrict_eq_zero hn hP (funext fun u => by
    rw [sphereRestrict_apply, hcon u]
    rfl))

/-- A point of the sphere has `|w|² = 1`. -/
private theorem euclideanSqNorm_unitSphere (u : unitSphere n) :
    euclideanSqNorm (euclideanSpaceEquiv n u.1) = 1 := by
  simpa [euclideanSqNorm, euclideanNormSq, euclideanSpaceEquiv] using
    sum_sq_of_mem_unitSphere u.2

/-- A point of the sphere has `|w|² = 1`, and `|ρ w| = ρ` for `ρ ≥ 0`. -/
theorem sqrt_euclideanSqNorm_smul_unitSphere (u : unitSphere n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    √(euclideanSqNorm (ρ • euclideanSpaceEquiv n u.1)) = ρ := by
  have hw := euclideanSqNorm_unitSphere u
  simp only [euclideanSqNorm, euclideanNormSq] at hw
  simp only [euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum, hw, mul_one, Real.sqrt_sq hρ]

/-- **The CK-extension principle in axial form** [DSS92, III.2.1, (II)', p. 311]: for `0 < n`,
`Pₖ ≠ 0` homogeneous monogenic of degree `k`, and `A`, `B` smooth on an open `V ⊆ {ρ > 0}`,
`(A(x₀, ρ) + ω B(x₀, ρ)) Pₖ(ω)` is monogenic on `{(x₀, x) : (x₀, |x|) ∈ V}` if and only if
`∂₀A − ∂_ρB = (k + n − 1)/ρ B` and `∂₀B + ∂_ρA = k/ρ A` on `V`: the plane elliptic system of the
axially monogenic functions of degree `k`. -/
theorem smoothCKMonogenicOnNhd_axialPolarMul_iff (hn : 0 < n) (hV : IsOpen V)
    (hVpos : ∀ q ∈ V, 0 < q.2) (hP : P ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic P) (hP0 : P ≠ 0) (hA : ContDiffOn ℝ ∞ A V)
    (hB : ContDiffOn ℝ ∞ B V) :
    SmoothCKMonogenicOnNhd (axialPolarMul n A B (cliffordPolynomialRealize n P))
        (axialPolarDomain n V) ↔
      ∀ q ∈ V, axialTimeDeriv A q - axialRadialDeriv B q = ((n : ℝ) + k - 1) / q.2 * B q ∧
        axialTimeDeriv B q + axialRadialDeriv A q = k / q.2 * A q := by
  rw [smoothCKMonogenicOnNhd_iff_of_isOpen (isOpen_axialPolarDomain hV hVpos)]
  constructor
  · rintro ⟨-, hD⟩ ⟨t, ρ⟩ hq
    have hρ : 0 < ρ := hVpos _ hq
    obtain ⟨u, hu⟩ := exists_unitSphere_realize_ne_zero hn hP hP0
    have hw := euclideanSqNorm_unitSphere u
    have hnorm := sqrt_euclideanSqNorm_smul_unitSphere u hρ.le
    set w := euclideanSpaceEquiv n u.1
    have hpt : ((t, ρ • w) : ℝ × EuclideanPoint n) ∈ axialPolarDomain n V := by
      simpa [axialPolarDomain, hnorm] using hq
    have h0 := hD hpt
    rw [smoothCKDirac_axialPolarMul hV hVpos hP hmono hA hB hpt] at h0
    simp only [axialPolarMul, hnorm, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul] at h0
    obtain ⟨h1, h2⟩ := eq_zero_of_smul_add_smul_ι_mul_eq_zero hw hu h0
    exact ⟨by rw [sub_eq_zero.1 h1], by rw [sub_eq_zero.1 h2]⟩
  · intro hsys
    exact (smoothCKMonogenicOnNhd_iff_of_isOpen (isOpen_axialPolarDomain hV hVpos)).1
      (smoothCKMonogenicOnNhd_axialPolarMul hV hVpos hP hmono hA hB hsys)

/-! ### Regularity of the coefficients -/

/-- **The coefficients of a smooth polar axial function are smooth**: for `0 < n`, `Pₖ ≠ 0`
homogeneous of degree `k` and `V ⊆ {ρ > 0}` open, if `F = (A + ωB) Pₖ(ω)` on
`axialPolarDomain n V` and `F` is smooth there, then `A` and `B` are smooth on `V`.  Along a ray
`x = ρ w` with `Pₖ(w) ≠ 0`, `(A, B)` is a linear image of `F`, since `Pₖ(w)` and `w Pₖ(w)` are
independent. -/
theorem contDiffOn_of_eqOn_axialPolarMul (hn : 0 < n) (hVpos : ∀ q ∈ V, 0 < q.2)
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hP0 : P ≠ 0)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) (axialPolarDomain n V))
    (hFeq : Set.EqOn F (axialPolarMul n A B (cliffordPolynomialRealize n P))
      (axialPolarDomain n V)) :
    ContDiffOn ℝ ∞ A V ∧ ContDiffOn ℝ ∞ B V := by
  obtain ⟨u, hu⟩ := exists_unitSphere_realize_ne_zero hn hP hP0
  set w := euclideanSpaceEquiv n u.1
  set Y := cliffordPolynomialRealize n P w
  have hw : euclideanSqNorm w = 1 := euclideanSqNorm_unitSphere u
  set L : ℝ × ℝ →ₗ[ℝ] EuclideanCliffordAlgebra n :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight Y +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (CliffordAlgebra.ι (euclideanQuadraticForm n) w * Y)
  have hL : ∀ c : ℝ × ℝ,
      L c = c.1 • Y + c.2 • (CliffordAlgebra.ι (euclideanQuadraticForm n) w * Y) := fun c => by
    simp [L]
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 fun c hc =>
    Prod.ext_iff.2 (eq_zero_of_smul_add_smul_ι_mul_eq_zero hw hu (by rwa [hL] at hc))
  obtain ⟨Linv, hLinv⟩ := L.exists_leftInverse_of_injective hker
  set G : EuclideanCliffordCoordinates n →L[ℝ] ℝ × ℝ :=
    LinearMap.toContinuousLinearMap
      (Linv ∘ₗ (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)
  set φ : ℝ × ℝ → ℝ × EuclideanPoint n := fun q => (q.1, q.2 • w)
  have hφ : ContDiff ℝ ∞ φ := contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)
  have hsq : ∀ {ρ : ℝ}, 0 ≤ ρ → √(euclideanSqNorm (ρ • w)) = ρ := fun hρ =>
    sqrt_euclideanSqNorm_smul_unitSphere u hρ
  have hmaps : Set.MapsTo φ V (axialPolarDomain n V) := fun q hq => by
    show (q.1, √(euclideanSqNorm (q.2 • w))) ∈ V
    rw [hsq (hVpos q hq).le]
    exact hq
  have hcomp : ContDiffOn ℝ ∞ (fun q => G (ckCoordinates F (φ q))) V :=
    G.contDiff.comp_contDiffOn (hF.comp hφ.contDiffOn hmaps)
  have hval : ∀ q ∈ V, G (ckCoordinates F (φ q)) = (A q, B q) := fun q hq => by
    have hρ := hVpos q hq
    have hF' : F (φ q) = L (A q, B q) := by
      rw [hFeq (hmaps hq), hL]
      simp only [axialPolarMul, φ, hsq hρ.le, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      rfl
    simp only [G, ckCoordinates, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply, hF']
    rw [← LinearMap.comp_apply, hLinv, LinearMap.id_apply]
  exact ⟨(contDiff_fst.comp_contDiffOn hcomp).congr fun q hq =>
      (congrArg Prod.fst (hval q hq)).symm,
    (contDiff_snd.comp_contDiffOn hcomp).congr fun q hq => (congrArg Prod.snd (hval q hq)).symm⟩

/-- **Every monogenic function of the polar axial form solves `(II)'`**, with no regularity
assumed of `A` and `B` [DSS92, III.2.1, p. 311]: for `0 < n`, `Pₖ ≠ 0` homogeneous monogenic of
degree `k`, `V ⊆ {ρ > 0}` open and `F` monogenic on `axialPolarDomain n V` with
`F = (A + ωB) Pₖ(ω)` there, `A` and `B` are smooth on `V` and satisfy
`∂₀A − ∂_ρB = (k + n − 1)/ρ B`, `∂₀B + ∂_ρA = k/ρ A`. -/
theorem axialPolarCauchyRiemann_of_smoothCKMonogenicOnNhd (hn : 0 < n) (hV : IsOpen V)
    (hVpos : ∀ q ∈ V, 0 < q.2) (hP : P ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic P) (hP0 : P ≠ 0)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F (axialPolarDomain n V))
    (hFeq : Set.EqOn F (axialPolarMul n A B (cliffordPolynomialRealize n P))
      (axialPolarDomain n V)) :
    ContDiffOn ℝ ∞ A V ∧ ContDiffOn ℝ ∞ B V ∧
      ∀ q ∈ V, axialTimeDeriv A q - axialRadialDeriv B q = ((n : ℝ) + k - 1) / q.2 * B q ∧
        axialTimeDeriv B q + axialRadialDeriv A q = k / q.2 * A q := by
  have hO := isOpen_axialPolarDomain (n := n) hV hVpos
  rw [smoothCKMonogenicOnNhd_iff_of_isOpen hO] at hF
  obtain ⟨hA, hB⟩ := contDiffOn_of_eqOn_axialPolarMul hn hVpos hP hP0 hF.1 hFeq
  refine ⟨hA, hB, (smoothCKMonogenicOnNhd_axialPolarMul_iff hn hV hVpos hP hmono hP0 hA hB).1 ?_⟩
  rw [smoothCKMonogenicOnNhd_iff_of_isOpen hO]
  refine ⟨contDiffOn_ckCoordinates_axialPolarMul hVpos hP hA hB, fun p hp => ?_⟩
  have hgerm : F =ᶠ[𝓝 p] axialPolarMul n A B (cliffordPolynomialRealize n P) :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hp) hFeq
  rw [← smoothCKDirac_congr_of_eventuallyEq hgerm]
  exact hF.2 hp

end CliffordAnalysis
