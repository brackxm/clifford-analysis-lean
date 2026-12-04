/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphereAngularSymmetry
public import CliffordAnalysis.Harmonic.MonogenicSpace
public import CliffordAnalysis.Spherical.DiracSpherical
public import CliffordAnalysis.Euclidean.Grade

/-!
# A spherical factorization of the Laplace operator

[BDeS04, §3]: with the Euler operator `E` (`smoothEuler`) and the spherical Dirac operator
`Γ = −xD − E` (`smoothAngular`), for smooth `f` on `ℝᵐ`,

`r² Δ f = (E + Γ)(m − 2 + E − Γ) f`

(`euclideanNormSq_smul_smoothLaplacian`): `(E + Γ) g = −x D g` by the definition of `Γ`, and for
`g = (m − 2) f + E f − Γ f = (m − 2) f + 2 E f + x D f`, `D(x Df) = −x D²f − 2 E Df − m Df` and
`E D f = D E f − D f` give `D g = −x D² f`, so `(E + Γ) g = x² D² f = r² Δ f`; in the other order
(`euclideanNormSq_smul_smoothLaplacian'`) with `E` additive (`smoothEuler_add_apply`, in
`Smooth/Euler.lean`), and `E` and `Γ` commute (`smoothEuler_smoothAngular`).

[BDeS04, Example 3]: for `u` harmonic with `E u = λ u` on an open set, `u − Γ[u]/(λ + m − 2)` is
monogenic there (`smoothDirac_sub_smoothAngular_eqOn_zero`): for `u` homogeneous of degree `k` on
`ℝᵐ`, `(1/(m + k − 2))(m + k − 2 − Γ)[u]` (`smoothDirac_sub_smoothAngular_div_eq_zero`), and of
degree `−(m + k − 2)` on `ℝᵐ ∖ {0}`, `u + Γ[u]/k` (`smoothDirac_add_smoothAngular_div_eq_zero`).
The objects of §5, `Δ* = Γ(m − 2 − Γ)` (`smoothLaplaceBeltrami`), the radial derivative
(`radialDeriv`) and the potential `h` (`sphericalConjugatePotential`), close the file; the
construction of Theorem 3 and Corollary 4 is `FunctionTheory/SphericalConjugatePotential.lean`'s.

The paper's own statements: `Literature/BrackxDeSchepper2004ConjugateHarmonicSpherical.lean`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- `E + Γ = −x D`. -/
theorem smoothEuler_add_smoothAngular (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) :
    smoothEuler f x + smoothAngular f x = -(ιₙ x * smoothDirac f x) := by
  simp only [smoothAngular]
  abel

/-- **[BDeS04, Lemma 1]**: `r² Δ = (E + Γ)(m − 2 + E − Γ)` on smooth functions. -/
theorem euclideanNormSq_smul_smoothLaplacian {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (x : EuclideanPoint n) :
    euclideanNormSq x • smoothLaplacian f x =
      smoothEuler (fun y => ((n : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x +
        smoothAngular (fun y => ((n : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x := by
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun y => ((n : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y
  have hE := hf.smoothEuler
  have hD := hf.smoothDirac
  have hA := hf.smoothAngular
  have hfd := hf.differentiable_cliffordCoordinates
  have hEd := hE.differentiable_cliffordCoordinates
  have hDd := hD.differentiable_cliffordCoordinates
  have hAd := hA.differentiable_cliffordCoordinates
  have hsd : Differentiable ℝ (cliffordCoordinates fun y => ((n : ℝ) - 2) • f y) := by
    have : cliffordCoordinates (fun y => ((n : ℝ) - 2) • f y) =
        ((n : ℝ) - 2) • cliffordCoordinates f := by
      funext y; simp [cliffordCoordinates]
    rw [this]; exact hfd.const_smul _
  have hs2d : Differentiable ℝ
      (cliffordCoordinates fun y => ((n : ℝ) - 2) • f y + smoothEuler f y) := by
    have : cliffordCoordinates (fun y => ((n : ℝ) - 2) • f y + smoothEuler f y) =
        cliffordCoordinates (fun y => ((n : ℝ) - 2) • f y) +
          cliffordCoordinates (smoothEuler f) := by
      funext y; simp [cliffordCoordinates]
    rw [this]; exact hsd.add hEd
  -- `D g = −x D² f`
  have hDg : smoothDirac g x = -(ιₙ x * smoothDirac (smoothDirac f) x) := by
    have h1 : smoothDirac g x = ((n : ℝ) - 2) • smoothDirac f x + smoothDirac (smoothEuler f) x -
        smoothDirac (smoothAngular f) x := by
      have e : g = fun y => (((n : ℝ) - 2) • f y + smoothEuler f y) + -smoothAngular f y := by
        funext y; simp [g, sub_eq_add_neg]
      rw [e, smoothDirac_add_apply (hs2d x) ((hAd.neg) x |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [cliffordCoordinates])),
        smoothDirac_add_apply (hsd x) (hEd x), smoothDirac_neg_apply (hAd x),
        smoothDirac_const_smul_apply (hfd x)]
      abel
    have h2 : smoothDirac (smoothAngular f) x =
        ιₙ x * smoothDirac (smoothDirac f) x + (2 : ℝ) • smoothEuler (smoothDirac f) x +
          (n : ℝ) • smoothDirac f x - smoothDirac (smoothEuler f) x := by
      have e : smoothAngular f = fun y => -smoothPosition (smoothDirac f) y + -smoothEuler f y := by
        funext y; simp [smoothAngular, smoothPosition, sub_eq_add_neg]
      have hPd : Differentiable ℝ (cliffordCoordinates (smoothPosition (smoothDirac f))) :=
        (cliffordSmooth_smoothPosition hD).differentiable_cliffordCoordinates
      rw [e, smoothDirac_add_apply ((hPd.neg) x |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by simp [cliffordCoordinates]))
        ((hEd.neg) x |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by simp [cliffordCoordinates])),
        smoothDirac_neg_apply (hPd x), smoothDirac_neg_apply (hEd x)]
      have h3 := eq_sub_of_add_eq (smoothDirac_smoothPosition_add (hDd x))
      rw [h3]
      module
    have h4 := smoothEuler_smoothDirac hf x
    rw [h1, h2, h4]
    module
  rw [smoothEuler_add_smoothAngular, hDg, mul_neg, neg_neg, ← mul_assoc,
    ι_mul_ι_self_eq_neg_sq_euclideanNorm, smoothDirac_sq hf, sq_euclideanNorm, Pi.neg_apply,
    smul_mul_assoc, one_mul, smul_neg, neg_smul, neg_neg]

/-- **`E` and `Γ` commute** [BDeS04, §3] on smooth functions. -/
theorem smoothEuler_smoothAngular {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (x : EuclideanPoint n) :
    smoothEuler (smoothAngular f) x = smoothAngular (smoothEuler f) x := by
  have hE := hf.smoothEuler
  have hD := hf.smoothDirac
  have hEd := hE.differentiable_cliffordCoordinates
  have hDd := hD.differentiable_cliffordCoordinates
  have hPd : Differentiable ℝ (cliffordCoordinates (smoothPosition (smoothDirac f))) :=
    (cliffordSmooth_smoothPosition hD).differentiable_cliffordCoordinates
  have e : smoothAngular f = fun y => -smoothPosition (smoothDirac f) y + -smoothEuler f y := by
    funext y; simp [smoothAngular, smoothPosition, sub_eq_add_neg]
  rw [e, smoothEuler_add_apply ((hPd.neg) x |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [cliffordCoordinates]))
    ((hEd.neg) x |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [cliffordCoordinates])),
    smoothEuler_neg_apply (hPd x), smoothEuler_neg_apply (hEd x),
    smoothEuler_smoothPosition (hDd x), smoothEuler_smoothDirac hf x]
  simp only [smoothAngular, mul_sub]
  abel

/-- **[BDeS04, Lemma 1]**, the other order: `r² Δ = (m − 2 + E − Γ)(E + Γ)` on smooth
functions. -/
theorem euclideanNormSq_smul_smoothLaplacian' {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (x : EuclideanPoint n) :
    euclideanNormSq x • smoothLaplacian f x =
      ((n : ℝ) - 2) • (smoothEuler f x + smoothAngular f x) +
        smoothEuler (fun y => smoothEuler f y + smoothAngular f y) x -
        smoothAngular (fun y => smoothEuler f y + smoothAngular f y) x := by
  have hD := hf.smoothDirac
  have hDd := hD.differentiable_cliffordCoordinates
  have hPd : Differentiable ℝ (cliffordCoordinates (smoothPosition (smoothDirac f))) :=
    (cliffordSmooth_smoothPosition hD).differentiable_cliffordCoordinates
  have hk : (fun y => smoothEuler f y + smoothAngular f y) =
      fun y => -smoothPosition (smoothDirac f) y := by
    funext y; rw [smoothEuler_add_smoothAngular]; rfl
  have hkd : DifferentiableAt ℝ (cliffordCoordinates fun y => -smoothPosition (smoothDirac f) y)
      x := by
    rw [cliffordCoordinates_neg]; exact (hPd x).neg
  have hEk : smoothEuler (fun y => -smoothPosition (smoothDirac f) y) x =
      -(ιₙ x * smoothDirac f x + ιₙ x * smoothEuler (smoothDirac f) x) := by
    rw [smoothEuler_neg_apply (hPd x), smoothEuler_smoothPosition (hDd x)]
  have hDk : smoothDirac (fun y => -smoothPosition (smoothDirac f) y) x =
      ιₙ x * smoothDirac (smoothDirac f) x + (2 : ℝ) • smoothEuler (smoothDirac f) x +
        (n : ℝ) • smoothDirac f x := by
    rw [smoothDirac_neg_apply (hPd x), eq_sub_of_add_eq (smoothDirac_smoothPosition_add (hDd x))]
    abel
  rw [hk, smoothEuler_add_smoothAngular f x]
  simp only [smoothAngular]
  rw [hEk, hDk, mul_add, mul_add, ← mul_assoc, ι_mul_ι_self_eq_neg_sq_euclideanNorm,
    smoothDirac_sq hf, sq_euclideanNorm, Pi.neg_apply, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_smul_comm]
  module

/-- **`D(u − Γ[u]/(λ + m − 2)) = 0`** on an open `Ω` for `u` smooth and harmonic there with
`E u = λ u`, `λ + m − 2 ≠ 0`: `Γ u = −x D u − λ u` gives `D(Γ u) = x D²u + D(E u) + (m − 2) D u
= (λ + m − 2) D u`, locally through a smooth extension of `u`. -/
theorem smoothDirac_sub_smoothAngular_eqOn_zero {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n} (hu : CliffordSmoothOn u Ω)
    (hΔ : ∀ x ∈ Ω, smoothLaplacian u x = 0) {lam : ℝ} (hE : ∀ x ∈ Ω, smoothEuler u x = lam • u x)
    (hl : lam + (n : ℝ) - 2 ≠ 0) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    smoothDirac (fun y => u y - (lam + (n : ℝ) - 2)⁻¹ • smoothAngular u y) x = 0 := by
  obtain ⟨g, hg, hug⟩ := hu.exists_cliffordSmooth_eventuallyEq hΩ hx
  have hnear : ∀ᶠ y in nhds x, u =ᶠ[nhds y] g := hug.eventually_nhds
  have hΩx : ∀ᶠ y in nhds x, y ∈ Ω := hΩ.mem_nhds hx
  have hgd := hg.differentiable_cliffordCoordinates
  have hD := hg.smoothDirac
  have hDd := hD.differentiable_cliffordCoordinates
  have hEg := hg.smoothEuler
  have hEgd := hEg.differentiable_cliffordCoordinates
  have hPd : Differentiable ℝ (cliffordCoordinates (smoothPosition (smoothDirac g))) :=
    (cliffordSmooth_smoothPosition hD).differentiable_cliffordCoordinates
  set c := (lam + (n : ℝ) - 2)⁻¹
  -- the function, near `x`, in terms of `g`
  have hf : (fun y => u y - c • smoothAngular u y) =ᶠ[nhds x]
      fun y => g y + c • smoothPosition (smoothDirac g) y + c • smoothEuler g y := by
    filter_upwards [hnear] with y hy
    simp only [smoothAngular, smoothPosition, smoothDirac_congr_of_eventuallyEq hy,
      smoothEuler_congr_of_eventuallyEq hy, hy.eq_of_nhds]
    module
  -- `E g = λ g` near `x`
  have hEn : smoothEuler g =ᶠ[nhds x] fun y => lam • g y := by
    filter_upwards [hnear, hΩx] with y hy hyΩ
    rw [← smoothEuler_congr_of_eventuallyEq hy, hE y hyΩ, hy.eq_of_nhds]
  have hDE : smoothDirac (smoothEuler g) x = lam • smoothDirac g x := by
    rw [smoothDirac_congr_of_eventuallyEq hEn, smoothDirac_const_smul_apply (hgd x)]
  have hDD : smoothDirac (smoothDirac g) x = 0 := by
    have h1 := (hu.cliffordContDiffOn 2).smoothDirac_smoothDirac_eqOn hΩ hx
    have hDug : smoothDirac u =ᶠ[nhds x] smoothDirac g := by
      filter_upwards [hnear] with y hy
      exact smoothDirac_congr_of_eventuallyEq hy
    rw [← smoothDirac_congr_of_eventuallyEq hDug, h1, Pi.neg_apply, hΔ x hx, neg_zero]
  have hcg : Differentiable ℝ
      (cliffordCoordinates fun y => c • smoothPosition (smoothDirac g) y) := by
    have : cliffordCoordinates (fun y => c • smoothPosition (smoothDirac g) y) =
        c • cliffordCoordinates (smoothPosition (smoothDirac g)) := by
      funext y; simp [cliffordCoordinates]
    rw [this]; exact hPd.const_smul _
  have hce : Differentiable ℝ (cliffordCoordinates fun y => c • smoothEuler g y) := by
    have : cliffordCoordinates (fun y => c • smoothEuler g y) =
        c • cliffordCoordinates (smoothEuler g) := by
      funext y; simp [cliffordCoordinates]
    rw [this]; exact hEgd.const_smul _
  have hsum : Differentiable ℝ
      (cliffordCoordinates fun y => g y + c • smoothPosition (smoothDirac g) y) := by
    rw [cliffordCoordinates_add]; exact hgd.add hcg
  rw [smoothDirac_congr_of_eventuallyEq hf, smoothDirac_add_apply (hsum x) (hce x),
    smoothDirac_add_apply (hgd x) (hcg x), smoothDirac_const_smul_apply (hPd x),
    smoothDirac_const_smul_apply (hEgd x),
    eq_sub_of_add_eq (smoothDirac_smoothPosition_add (hDd x)), smoothEuler_smoothDirac hg x, hDE,
    hDD, mul_zero]
  have h1 : 1 + c * (-(2 * (lam - 1)) - n) + c * lam = 0 := by
    simp only [c]; field_simp; ring
  calc smoothDirac g x + c • (-((2 : ℝ) • (lam • smoothDirac g x - smoothDirac g x)) -
        (n : ℝ) • smoothDirac g x - 0) + c • lam • smoothDirac g x
      = (1 + c * (-(2 * (lam - 1)) - n) + c * lam) • smoothDirac g x := by module
    _ = 0 := by rw [h1, zero_smul]

/-- **[BDeS04, Example 3]**: for `u` smooth, harmonic in `ℝᵐ` and positively homogeneous of
degree `k`, with `m + k − 2 ≠ 0`, the function
`f = u − Γ[u]/(m + k − 2) = (1/(m + k − 2))(m + k − 2 − Γ)[u]` is monogenic. -/
theorem smoothDirac_sub_smoothAngular_div_eq_zero
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : CliffordSmooth u) (hΔ : ∀ x, smoothLaplacian u x = 0) {k : ℝ}
    (hhom : ∀ x, ∀ t : ℝ, 0 < t → u (t • x) = t ^ k • u x) (hk : (n : ℝ) + k - 2 ≠ 0)
    (x : EuclideanPoint n) :
    smoothDirac (fun y => u y - ((n : ℝ) + k - 2)⁻¹ • smoothAngular u y) x = 0 := by
  have hE : ∀ y ∈ (Set.univ : Set (EuclideanPoint n)), smoothEuler u y = k • u y := fun y _ =>
    smoothEuler_eq_smul_of_homogeneous (hhom y) (hu.differentiable_cliffordCoordinates y)
  have hl : k + (n : ℝ) - 2 ≠ 0 := by rwa [show k + (n : ℝ) - 2 = (n : ℝ) + k - 2 by ring]
  have h := smoothDirac_sub_smoothAngular_eqOn_zero isOpen_univ hu.contDiffOn
    (fun y _ => hΔ y) hE hl (Set.mem_univ x)
  rwa [show k + (n : ℝ) - 2 = (n : ℝ) + k - 2 by ring] at h

/-- **[BDeS04, Example 3]**, the outer case: for `u` smooth and harmonic in `ℝᵐ ∖ {0}` and
positively homogeneous of degree `−(m + k − 2)`, `k ≠ 0`, `f = u + Γ[u]/k` is monogenic there. -/
theorem smoothDirac_add_smoothAngular_div_eq_zero
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : CliffordSmoothOn u {x | x ≠ 0}) (hΔ : ∀ x, x ≠ 0 → smoothLaplacian u x = 0) {k : ℝ}
    (hk : k ≠ 0)
    (hhom : ∀ x, x ≠ 0 → ∀ t : ℝ, 0 < t → u (t • x) = t ^ (-((n : ℝ) + k - 2)) • u x)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothDirac (fun y => u y + k⁻¹ • smoothAngular u y) x = 0 := by
  have hΩ : IsOpen {x : EuclideanPoint n | x ≠ 0} := isOpen_ne
  have hE : ∀ y ∈ {x : EuclideanPoint n | x ≠ 0},
      smoothEuler u y = (-((n : ℝ) + k - 2)) • u y := fun y hy =>
    smoothEuler_eq_smul_of_homogeneous (hhom y hy)
      (((show ContDiffOn ℝ _ (cliffordCoordinates u) _ from hu).contDiffAt
        (hΩ.mem_nhds hy)).differentiableAt (by simp))
  have hl : -((n : ℝ) + k - 2) + (n : ℝ) - 2 ≠ 0 := by
    intro h; apply hk; linarith
  have h := smoothDirac_sub_smoothAngular_eqOn_zero hΩ hu (fun y hy => hΔ y hy) hE hl hx
  have he : (-((n : ℝ) + k - 2) + (n : ℝ) - 2)⁻¹ = -k⁻¹ := by
    rw [show -((n : ℝ) + k - 2) + (n : ℝ) - 2 = -k by ring, inv_neg]
  rw [he] at h
  have hfun : (fun y => u y - (-k⁻¹) • smoothAngular u y) =
      fun y => u y + k⁻¹ • smoothAngular u y := by
    funext y; rw [neg_smul, sub_neg_eq_add]
  rwa [hfun] at h

/-! ## The objects of [BDeS04, §5] -/

/-- The Laplace–Beltrami operator in its factored form `Δ* = Γ(m − 2 − Γ)` [BDeS04, (4)]. -/
def smoothLaplaceBeltrami (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  smoothAngular (fun y => ((n : ℝ) - 2) • f y - smoothAngular f y)

/-- The radial derivative `∂_r u(x) = Du(x)(x/|x|)` of a real function. -/
def radialDeriv (u : EuclideanPoint n → ℝ) (x : EuclideanPoint n) : ℝ :=
  fderiv ℝ u x ((euclideanNorm x)⁻¹ • x)

/-- **The potential `h` of [BDeS04, Theorem 3]**:
`h(rω) = r^{2−m} (∫_c^r ρ^{m−3} u(ρω) dρ + C(ω))`. -/
def sphericalConjugatePotential (u C : EuclideanPoint n → ℝ) (c : ℝ) (x : EuclideanPoint n) : ℝ :=
  euclideanNorm x ^ (2 - (n : ℤ)) *
    ((∫ ρ in c..euclideanNorm x, ρ ^ ((n : ℤ) - 3) * u ((ρ / euclideanNorm x) • x)) + C x)

end CliffordAnalysis
