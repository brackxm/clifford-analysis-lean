/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.AxisLift
public import ClassicalAnalysis.Calculus.PlanarHarmonic
public import CliffordAnalysis.Smooth.NormalConjugatedDirac

/-!
# Fueter's theorem for axial monogenics along a variable axis `t ∈ S^{p−1}`

[PS15, §2]: on `ℝ^{p+q} = ℝᵖ ⊕ ℝ^q`, for a unit vector `t ∈ S^{p−1}`, `θ = ⟨x, t⟩`, `ρ = |y|`,
`ν = y/ρ` and `Pℓ` homogeneous monogenic of degree `ℓ` in `ℝ^q`:

* `axisDirac_axisMul_eq_zero_iff` — **[PS15, Lemma 1]**: `(M − tνN) Pℓ`, `M`, `N` of class `C¹`,
  is a null solution of `⟨t, ∂ₓ⟩ − t∂_y` iff `∂_θM − ∂_ρN = ((2ℓ + q − 1)/ρ) N`,
  `∂_ρM + ∂_θN = 0` (3).
* `smoothDirac_axisMul_eq_zero_of_axisDirac` — **[PS15, Remark 1]**: such a null solution is
  monogenic, `∂ₓ = t⟨t, ∂ₓ⟩` on functions of `(θ, y)`.
* `axisLaplacian_iterate_axisMul_of_harmonic` — **[PS15, Lemma 3]**:
  `(⟨t, ∂ₓ⟩² + Δ_y)ⁿ (h Pℓ) = ∏ⱼ (2ℓ + q − (2j − 1)) (ρ⁻¹∂_ρ)ⁿ h Pℓ`, and the same with `ν Pℓ` and
  `(∂_ρ ρ⁻¹)ⁿ`, for `h` harmonic.
* `axisDirac_axisLaplacian_iterate_axisMul_holomorphic` — **[PS15, Theorem 2]**: for odd `q` and
  `u + iv` holomorphic, `(⟨t, ∂ₓ⟩² + Δ_y)^{ℓ+(q−1)/2} [(u − tνv) Pℓ]` is a null solution of
  `⟨t, ∂ₓ⟩ − t∂_y`, and (`smoothMonogenicOnNhd_smoothLaplacian_iterate_axisMul_holomorphic`)
  `(Δₓ + Δ_y)^{ℓ+(q−1)/2} [(u − tνv) Pℓ]` is monogenic.

The proofs read these on `ℝ^{1+q}` through `Polyaxial/AxisLift.lean`, where they are the axial
results of `Axial/RadialVariable.lean` and `GeneralizedPower/FueterHigherOrder.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {p q : ℕ}

/-! ## The algebra of `a − tνb` -/

private theorem secondBlockHom_ι_mul_self (y : EuclideanPoint q) :
    secondBlockHom p q (CliffordAlgebra.ι _ y) * secondBlockHom p q (CliffordAlgebra.ι _ y) =
      algebraMap ℝ _ (-euclideanNormSq y) := by
  rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes, euclideanQuadraticForm_eq_neg_sum]
  rfl

/-- `ν² = −1` off `y = 0`. -/
theorem secondBlockUnit_mul_self {X : EuclideanPoint (p + q)}
    (hX : euclideanNormSq (secondBlockPart p X) ≠ 0) :
    secondBlockUnit p X * secondBlockUnit p X = -1 := by
  have h0 := euclideanNormSq_nonneg (secondBlockPart p X)
  have hr : Real.sqrt (euclideanNormSq (secondBlockPart p X)) ≠ 0 :=
    (Real.sqrt_pos.2 (lt_of_le_of_ne h0 (Ne.symm hX))).ne'
  rw [secondBlockUnit, smul_mul_smul_comm, secondBlockHom_ι_mul_self, ← mul_inv,
    Real.mul_self_sqrt h0, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_eq_div, neg_div,
    div_self hX, neg_one_smul]

private theorem axisVector_mul_secondBlockUnit (t : unitSphere p) (X : EuclideanPoint (p + q)) :
    axisVector q t * secondBlockUnit p X = -(secondBlockUnit p X * axisVector q t) := by
  rw [secondBlockUnit, mul_smul_comm, smul_mul_assoc, axisVector_mul_secondBlockHom,
    CliffordAlgebra.involute_ι, map_neg, neg_mul, smul_neg]

/-- `(tν)² = −1`. -/
private theorem axisVector_mul_secondBlockUnit_sq (t : unitSphere p) {X : EuclideanPoint (p + q)}
    (hX : euclideanNormSq (secondBlockPart p X) ≠ 0) :
    axisVector q t * secondBlockUnit p X * (axisVector q t * secondBlockUnit p X) = -1 := by
  rw [mul_assoc, ← mul_assoc (secondBlockUnit p X),
      ← neg_neg (secondBlockUnit p X * axisVector q t),
    ← axisVector_mul_secondBlockUnit, neg_mul, mul_assoc, secondBlockUnit_mul_self hX, mul_neg,
    ← mul_assoc, mul_neg, mul_one, axisVector_mul_self, neg_neg]

/-- **`(a − tνb) c = 0` with `c ≠ 0` forces `a = b = 0`**: `(a + tνb)(a − tνb) = a² + b²`. -/
private theorem eq_zero_of_sub_axisVector_mul_eq_zero (t : unitSphere p) {X : EuclideanPoint (p + q)}
    (hX : euclideanNormSq (secondBlockPart p X) ≠ 0) {a b : ℝ}
    {c : EuclideanCliffordAlgebra (p + q)} (hc : c ≠ 0)
    (h : (a • 1 - b • (axisVector q t * secondBlockUnit p X)) * c = 0) : a = 0 ∧ b = 0 := by
  set J := axisVector q t * secondBlockUnit p X
  have hJ : J * J = -1 := axisVector_mul_secondBlockUnit_sq t hX
  have key : (a • 1 + b • J) * (a • 1 - b • J) = (a ^ 2 + b ^ 2)
      • (1 : EuclideanCliffordAlgebra (p + q)) := by
    simp only [add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, hJ]
    module
  have h2 : (a ^ 2 + b ^ 2) • c = 0 := by
    rw [← one_mul c, ← smul_mul_assoc, ← key, mul_assoc, h, mul_zero]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  · exact absurd h3 hc

/-- The point `X = θt + y` of `ℝ^{p+q}`. -/
def axisPoint (t : unitSphere p) (θ : ℝ) (y : EuclideanPoint q) : EuclideanPoint (p + q) :=
  Fin.append (θ • spherePoint t) y

private theorem axisProj_axisPoint (t : unitSphere p) (θ : ℝ) (y : EuclideanPoint q) :
    axisProj q t (axisPoint t θ y) = (θ, y) := by
  rw [axisProj_apply]
  refine Prod.ext ?_ (funext fun j => by simp [axisPoint])
  simp only [axisPoint, Fin.append_left, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [← mul_one θ, ← euclideanNormSq_euclideanSpaceEquiv t, euclideanNormSq,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [spherePoint]; ring

private theorem secondBlockPart_axisPoint (t : unitSphere p) (θ : ℝ) (y : EuclideanPoint q) :
    secondBlockPart p (axisPoint t θ y) = y := by
  funext j; simp [secondBlockPart, axisPoint]

/-- A nonzero homogeneous polynomial does not vanish at some point of each sphere `|y| = r`. -/
theorem exists_euclideanNormSq_eq_realize_ne_zero (hq : 0 < q) {ℓ : ℕ}
    {P : CliffordPolynomial q} (hP : P ∈ homogeneousCliffordSubmodule q ℓ) (hP0 : P ≠ 0) {r : ℝ}
    (hr : 0 < r) : ∃ y, euclideanNormSq y = r ^ 2 ∧ cliffordPolynomialRealize q P y ≠ 0 := by
  have hne : cliffordPolynomialRealize q P ≠ 0 := fun h =>
    hP0 (cliffordPolynomialRealize_injective q (by rw [h, map_zero]))
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, cliffordPolynomialRealize q P y₁ ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨y₂, hy₂0, hy₂⟩ : ∃ y₂, y₂ ≠ 0 ∧ cliffordPolynomialRealize q P y₂ ≠ 0 := by
    by_cases h0 : y₁ = 0
    · refine ⟨standardBasisVector ⟨0, hq⟩, fun h => ?_, fun h => hy₁ ?_⟩
      · have := congrFun h ⟨0, hq⟩; simp [standardBasisVector] at this
      · have e := cliffordPolynomialRealize_smul_of_mem_homogeneous hP 0
          (standardBasisVector ⟨0, hq⟩)
        rw [zero_smul, h, smul_zero] at e
        rw [h0, e]
    · exact ⟨y₁, h0, hy₁⟩
  have hs : 0 < euclideanNormSq y₂ :=
    lt_of_le_of_ne (euclideanNormSq_nonneg _)
        (Ne.symm fun h => hy₂0 (euclideanNormSq_eq_zero_iff.1 h))
  set c := r / Real.sqrt (euclideanNormSq y₂)
  have hc : 0 < c := div_pos hr (Real.sqrt_pos.2 hs)
  refine ⟨c • y₂, ?_, ?_⟩
  · rw [euclideanNormSq_smul, div_pow, Real.sq_sqrt hs.le, div_mul_cancel₀ _ hs.ne']
  · rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP]
    exact smul_ne_zero (pow_ne_zero _ hc.ne') hy₂

section LemmaOne

variable {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1) {ℓ : ℕ}
  {P : CliffordPolynomial q} (hP : P ∈ homogeneousMonogenicSubmodule q ℓ) (t : unitSphere p)
  {M N : (Fin 2 → ℝ) → ℝ} (hM : ContDiffOn ℝ 1 M Ξ) (hN : ContDiffOn ℝ 1 N Ξ)
include hΞ hpos hP hM hN

/-- **[PS15, Lemma 1]**: for `M`, `N` of class `C¹` on `Ξ` and `Pℓ ≠ 0` homogeneous monogenic of
degree `ℓ` in `ℝ^q`, `q ≥ 1`, `(M(θ, ρ) − tν N(θ, ρ)) Pℓ(y)` is a null solution of
`⟨t, ∂ₓ⟩ − t∂_y` on `Ω` iff `∂_θM − ∂_ρN = ((2ℓ + q − 1)/ρ) N` and `∂_ρM + ∂_θN = 0` on `Ξ` (3). -/
theorem axisDirac_axisMul_eq_zero_iff (hq : 0 < q) (hP0 : P ≠ 0) :
    (∀ X ∈ axisDomain q t Ξ, axisDirac t (axisMul t M N (cliffordPolynomialRealize q P)) X = 0) ↔
      (∀ s ∈ Ξ, coordDeriv 0 M s - coordDeriv 1 N s = (2 * ℓ + q - 1) / s 1 * N s) ∧
        ∀ s ∈ Ξ, coordDeriv 1 M s + coordDeriv 0 N s = 0 := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have hD := axisDirac_axisMul hΞ hpos hQ hE t hM hN
  constructor
  · intro h
    have key : ∀ s ∈ Ξ, (coordDeriv 0 M s - coordDeriv 1 N s - (q + 2 * ℓ - 1) / s 1 * N s = 0) ∧
        coordDeriv 0 N s + coordDeriv 1 M s = 0 := fun s hs => by
      obtain ⟨y, hy, hPy⟩ := exists_euclideanNormSq_eq_realize_ne_zero hq
        ((mem_homogeneousMonogenicSubmodule _).1 hP).1 hP0 (hpos s hs)
      have hρ : Real.sqrt (euclideanNormSq y) = s 1 := by
        rw [hy, Real.sqrt_sq (hpos s hs).le]
      have hs' : radialPlanePoint (s 0) (s 1) = s := by ext i; fin_cases i <;> rfl
      have hX : axisPoint t (s 0) y ∈ axisDomain q t Ξ := by
        show radialPlanePoint _ _ ∈ Ξ
        rw [axisProj_axisPoint, hρ, hs']; exact hs
      have e := h _ hX
      rw [hD hX, axisMul, axisProj_axisPoint, secondBlockPart_axisPoint, hρ, hs'] at e
      have hy0 : euclideanNormSq (secondBlockPart p (axisPoint t (s 0) y)) ≠ 0 := by
        rw [secondBlockPart_axisPoint, hy]; exact pow_ne_zero _ (hpos s hs).ne'
      have hc : secondBlockHom p q (cliffordPolynomialRealize q P y) ≠ 0 := fun h0 =>
        hPy (cliffordMap_coordExtend_injective (e := Fin.natAddEmb p) (Fin.strictMono_natAdd p)
          (by rw [h0, map_zero]))
      exact eq_zero_of_sub_axisVector_mul_eq_zero t hy0 hc e
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have := (key s hs).1; rw [show (q : ℝ) + 2 * ℓ - 1 = 2 * ℓ + q - 1 by ring] at this
      linarith
    · linarith [(key s hs).2]
  · rintro ⟨h₁, h₂⟩ X hX
    rw [hD hX, axisMul]
    have hs := hX
    simp only [axisDomain, radialAxialDomain, mem_preimage, Set.mem_ofPred_eq, axisProj_snd] at hs
    rw [show coordDeriv 0 M _ - coordDeriv 1 N _ - ((q : ℝ) + 2 * ℓ - 1) / _ * N _ = 0 by
      rw [h₁ _ hs]; ring, show coordDeriv 0 N _ + coordDeriv 1 M _ = 0 by linarith [h₂ _ hs]]
    simp

/-- **[PS15, Remark 1]**: a null solution of `⟨t, ∂ₓ⟩ − t∂_y` of the form `(M − tνN) Pℓ` is a
null solution of `∂ₓ + ∂_y`, as `∂ₓ = t⟨t, ∂ₓ⟩ + ∑ⱼ sⱼ⟨sⱼ, ∂ₓ⟩` and `⟨sⱼ, ∂ₓ⟩` kills functions of
`(θ, ρ)` (4). -/
theorem smoothDirac_axisMul_eq_zero_of_axisDirac
    (h : ∀ X ∈ axisDomain q t Ξ, axisDirac t (axisMul t M N (cliffordPolynomialRealize q P))
        X = 0) :
    ∀ X ∈ axisDomain q t Ξ, smoothDirac (axisMul t M N (cliffordPolynomialRealize q P)) X = 0 :=
  fun X hX => by
    obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
    have e := smoothDirac_axisMul hΞ hpos hQ hE t hM hN hX
    rw [e]; dsimp only
    rw [← axisDirac_axisMul hΞ hpos hQ hE t hM hN hX, h X hX, mul_zero]

end LemmaOne

/-- `(u − tνv) Q` on `Ω` only depends on `u`, `v` on `Ξ`. -/
theorem axisMul_congr {Ξ : Set (Fin 2 → ℝ)} {u v u' v' : (Fin 2 → ℝ) → ℝ} (hu : EqOn u u' Ξ)
    (hv : EqOn v v' Ξ) (t : unitSphere p) (Q : EuclideanPoint q → EuclideanCliffordAlgebra q) :
    EqOn (axisMul t u v Q) (axisMul t u' v' Q) (axisDomain q t Ξ) := fun X hX => by
  have hs : radialPlanePoint (axisProj q t X).1
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))) ∈ Ξ := by
    have := hX; simpa [axisDomain, radialAxialDomain, axisProj_snd] using this
  simp only [axisMul, hu hs, hv hs]

private theorem axisDirac_congr_of_eventuallyEq (t : unitSphere p)
    {f g : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q)} {X : EuclideanPoint (p + q)}
    (h : f =ᶠ[𝓝 X] g) : axisDirac t f X = axisDirac t g X := by
  simp only [axisDirac, smoothBlockDirac, axisDeriv_congr_of_eventuallyEq t h,
    smoothPartial_congr_of_eventuallyEq _ h]

/-- `a − tνb` with `a = b = 0` on `Ξ` vanishes on `Ω`. -/
private theorem axisMul_eq_zero {Ξ : Set (Fin 2 → ℝ)} {a b : (Fin 2 → ℝ) → ℝ}
    (ha : ∀ s ∈ Ξ, a s = 0) (hb : ∀ s ∈ Ξ, b s = 0) (t : unitSphere p)
    (Q : EuclideanPoint q → EuclideanCliffordAlgebra q) {X : EuclideanPoint (p + q)}
    (hX : X ∈ axisDomain q t Ξ) : axisMul t a b Q X = 0 := by
  rw [axisMul_congr ha hb t Q hX]
  simp [axisMul]

/-- Right multiplication by a constant `c` commutes with `Δ` on an open set where `f` is smooth. -/
private theorem smoothLaplacian_mul_const_eqOn {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {W : Set (EuclideanPoint n)} (hW : IsOpen W) (hf : CliffordSmoothOn f W)
    (c : EuclideanCliffordAlgebra n) :
    EqOn (smoothLaplacian fun Y => f Y * c) (fun Y => smoothLaplacian f Y * c) W := fun Y hY => by
  have h := smoothLaplacian_sub_mul_eqOn hW (cliffordSmoothOn_const 0 W) hf (-c) hY
  simp only [zero_sub, mul_neg, neg_neg, smoothLaplacian_const] at h
  simpa using h

private theorem smoothLaplacian_iterate_mul_const_eqOn {n : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {W : Set (EuclideanPoint n)}
    (hW : IsOpen W) (hf : CliffordSmoothOn f W) (c : EuclideanCliffordAlgebra n) (k : ℕ) :
    EqOn (smoothLaplacian^[k] fun Y => f Y * c) (fun Y => smoothLaplacian^[k] f Y * c) W := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
      intro Y hY
      rw [Function.iterate_succ_apply', smoothLaplacian_congr_of_eventuallyEq
        (ih.eventuallyEq_of_mem (hW.mem_nhds hY)), smoothLaplacian_mul_const_eqOn hW
        (hf.smoothLaplacian_iterate hW k) c hY, Function.iterate_succ_apply']

private theorem CliffordSmoothOn.mul_const {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {W : Set (EuclideanPoint n)} (hf : CliffordSmoothOn f W) (c : EuclideanCliffordAlgebra n) :
    CliffordSmoothOn (fun Y => f Y * c) W :=
  hf.comp_linearMap (LinearMap.mulRight ℝ c)

private theorem two_mul_cast' {M ℓ : ℕ} (hqM : q = 2 * M + 1) :
    (q : ℝ) + 2 * (ℓ : ℝ) - 1 = 2 * ((ℓ + M : ℕ) : ℝ) := by
  subst hqM; push_cast; ring

section TheoremTwo

variable {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1) {M ℓ : ℕ}
  (hqM : q = 2 * M + 1) {P : CliffordPolynomial q} (hP : P ∈ homogeneousMonogenicSubmodule q ℓ)
  (t : unitSphere p) {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ) (hv : ContDiffOn ℝ ∞ v Ξ)
  (h₁ : ∀ s ∈ Ξ, coordDeriv 0 u s - coordDeriv 1 v s = 0)
  (h₂ : ∀ s ∈ Ξ, coordDeriv 0 v s + coordDeriv 1 u s = 0)
include hΞ hpos hqM hP hu hv h₁ h₂

/-- **[PS15, proof of Theorem 2]**: for `q = 2M + 1` and `u + iv` satisfying the Cauchy–Riemann
equations, on `Ω`, `(⟨t, ∂ₓ⟩² + Δ_y)^{ℓ+M} [(u − tνv) Pℓ] = (2ℓ + q − 1)!! (A − tνB) Pℓ` with
`A = (ρ⁻¹∂_ρ)^{ℓ+M} u`, `B = (∂_ρ ρ⁻¹)^{ℓ+M} v`, `(2ℓ + q − 1)!! = d(ℓ + M)`. -/
theorem axisLaplacian_iterate_axisMul_eqOn_of_cauchyRiemann :
    EqOn ((axisLaplacian t)^[ℓ + M] (axisMul t u v (cliffordPolynomialRealize q P)))
      (axisMul t (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) * (invCoordDeriv 1)^[ℓ + M] u s)
        (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) * (derivInvCoord 1)^[ℓ + M] v s)
        (cliffordPolynomialRealize q P)) (axisDomain q t Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have hpos' : ∀ s ∈ Ξ, s 1 ≠ 0 := fun s hs => (hpos s hs).ne'
  refine (axisLaplacian_iterate_axisMul hΞ hpos hQ hE t hu hv _).trans ?_
  rw [two_mul_cast' hqM]
  have e1 := planeRadialLaplacian_iterate_eqOn_of_cauchyRiemann hΞ hpos' hu hv
    (p := 0) (by simpa using h₁) (by simpa using h₂) (ℓ + M)
  have e2 := planeRadialLaplacian'_iterate_eqOn_of_cauchyRiemann hΞ hpos' hu hv
    (p := 0) (by simpa using h₁) (by simpa using h₂) (ℓ + M)
  simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one, Function.iterate_zero,
    id_eq] at e1 e2
  exact axisMul_congr e1 e2 t _

omit hP in
/-- **[PS15, proof of Theorem 2]**, the Vekua-type system (3) for `A`, `B`, in the form
`∂_θ A − ∂_ρ B − ((2ℓ + q − 1)/ρ) B = 0`, `∂_θ B + ∂_ρ A = 0`. -/
private theorem vekua_holomorphic :
    (∀ s ∈ Ξ, coordDeriv 0 (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
        (invCoordDeriv 1)^[ℓ + M] u s) s -
      coordDeriv 1 (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
        (derivInvCoord 1)^[ℓ + M] v s) s - (q + 2 * ℓ - 1) / s 1 *
      (lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) * (derivInvCoord 1)^[ℓ + M] v s) = 0) ∧
    ∀ s ∈ Ξ, coordDeriv 0 (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
        (derivInvCoord 1)^[ℓ + M] v s) s +
      coordDeriv 1 (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
        (invCoordDeriv 1)^[ℓ + M] u s) s = 0 := by
  have hpos' : ∀ s ∈ Ξ, s 1 ≠ 0 := fun s hs => (hpos s hs).ne'
  obtain ⟨hA, -⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ hpos' hu (ℓ + M) 0
  obtain ⟨-, hB⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ hpos' hv (ℓ + M) 0
  obtain ⟨vk₁, vk₂⟩ := vekua_of_cauchyRiemann hΞ hpos' hu hv (p := 0) (by simpa using h₁)
    (by simpa using h₂) (ℓ + M)
  simp only [Function.iterate_zero, id_eq] at hA hB vk₁ vk₂
  have hd : ∀ {w : (Fin 2 → ℝ) → ℝ}, ContDiffOn ℝ ∞ w Ξ → ∀ {s}, s ∈ Ξ →
      DifferentiableAt ℝ w s := fun hw _ hs =>
    (hw.contDiffAt (hΞ.mem_nhds hs)).differentiableAt (by simp)
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [coordDeriv_const_mul_apply _ _ (hd hA hs), coordDeriv_const_mul_apply _ _ (hd hB hs),
      two_mul_cast' (ℓ := ℓ) hqM, ← mul_sub, vk₁ s hs]
    ring
  · rw [coordDeriv_const_mul_apply _ _ (hd hB hs), coordDeriv_const_mul_apply _ _ (hd hA hs),
      ← mul_add, vk₂ s hs, mul_zero]

/-- **[PS15, Theorem 2]**: for `q = 2M + 1` odd and `u + iv` satisfying the Cauchy–Riemann equations
on `Ξ`, `(⟨t, ∂ₓ⟩² + Δ_y)^{ℓ+(q−1)/2} [(u(θ, ρ) − tν v(θ, ρ)) Pℓ(y)]` is a null solution of
`⟨t, ∂ₓ⟩ − t∂_y` on `Ω`. -/
theorem axisDirac_axisLaplacian_iterate_axisMul_of_cauchyRiemann :
    ∀ X ∈ axisDomain q t Ξ,
      axisDirac t ((axisLaplacian t)^[ℓ + M] (axisMul t u v (cliffordPolynomialRealize q P)))
          X = 0 :=
  fun X hX => by
    obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
    have hpos' : ∀ s ∈ Ξ, s 1 ≠ 0 := fun s hs => (hpos s hs).ne'
    obtain ⟨hA, -⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ hpos' hu (ℓ + M) 0
    obtain ⟨-, hB⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ hpos' hv (ℓ + M) 0
    simp only [Function.iterate_zero, id_eq] at hA hB
    rw [axisDirac_congr_of_eventuallyEq t
      ((axisLaplacian_iterate_axisMul_eqOn_of_cauchyRiemann hΞ hpos hqM hP t hu hv h₁
          h₂).eventuallyEq_of_mem
        ((isOpen_axisDomain hΞ hpos t).mem_nhds hX)),
      axisDirac_axisMul hΞ hpos hQ hE t ((contDiffOn_const.mul hA).of_le (by simp))
        ((contDiffOn_const.mul hB).of_le (by simp)) hX]
    exact axisMul_eq_zero (vekua_holomorphic hΞ hpos hqM hu hv h₁ h₂).1
      (vekua_holomorphic hΞ hpos hqM hu hv h₁ h₂).2 t _ hX

/-- **[PS15, proof of Theorem 2]** in `Δ = Δₓ + Δ_y`, with a constant right factor `c`: on `Ω`,
`(Δₓ + Δ_y)^{ℓ+M} [(u − tνv) Pℓ c] = (2ℓ + q − 1)!! (A − tνB) Pℓ c`, `A = (ρ⁻¹∂_ρ)^{ℓ+M} u`,
`B = (∂_ρ ρ⁻¹)^{ℓ+M} v`. -/
theorem smoothLaplacian_iterate_axisMul_mul_eqOn_of_cauchyRiemann
    (c : EuclideanCliffordAlgebra (p + q)) :
    EqOn (smoothLaplacian^[ℓ + M]
      fun X => axisMul t u v (cliffordPolynomialRealize q P) X * c)
      (fun X => axisMul t
        (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) * (invCoordDeriv 1)^[ℓ + M] u s)
        (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) * (derivInvCoord 1)^[ℓ + M] v s)
        (cliffordPolynomialRealize q P) X * c) (axisDomain q t Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have hpos' : ∀ s ∈ Ξ, s 1 ≠ 0 := fun s hs => (hpos s hs).ne'
  have hΩ := isOpen_axisDomain (q := q) hΞ hpos t
  have hcl : EqOn (smoothLaplacian^[ℓ + M] (axisMul t u v (cliffordPolynomialRealize q P)))
      (axisMul t (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) * (invCoordDeriv 1)^[ℓ + M] u s)
        (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) * (derivInvCoord 1)^[ℓ + M] v s)
        (cliffordPolynomialRealize q P)) (axisDomain q t Ξ) := by
    refine (smoothLaplacian_iterate_axisMul hΞ hpos hQ hE t hu hv _).trans ?_
    rw [two_mul_cast' hqM]
    have e1 := planeRadialLaplacian_iterate_eqOn_of_cauchyRiemann hΞ hpos' hu hv
      (p := 0) (by simpa using h₁) (by simpa using h₂) (ℓ + M)
    have e2 := planeRadialLaplacian'_iterate_eqOn_of_cauchyRiemann hΞ hpos' hu hv
      (p := 0) (by simpa using h₁) (by simpa using h₂) (ℓ + M)
    simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one, Function.iterate_zero,
      id_eq] at e1 e2
    exact axisMul_congr e1 e2 t _
  intro X hX
  rw [smoothLaplacian_iterate_mul_const_eqOn hΩ (cliffordSmoothOn_axisMul hpos hQ t hu hv) c _ hX]
  dsimp only
  rw [hcl hX]

/-- **[PS15, Theorem 2] with [PS15, Remark 1]**, in `Δ = Δₓ + Δ_y` and with a constant right factor
`c`: for `q = 2M + 1` and `u + iv` satisfying the Cauchy–Riemann equations on `Ξ`,
`(Δₓ + Δ_y)^{ℓ+M} [(u − tνv) Pℓ c]` is monogenic on `Ω`. -/
theorem smoothMonogenicOnNhd_smoothLaplacian_iterate_axisMul_mul_of_cauchyRiemann
    (c : EuclideanCliffordAlgebra (p + q)) :
    SmoothMonogenicOnNhd (smoothLaplacian^[ℓ + M]
      fun X => axisMul t u v (cliffordPolynomialRealize q P) X * c) (axisDomain q t Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have hpos' : ∀ s ∈ Ξ, s 1 ≠ 0 := fun s hs => (hpos s hs).ne'
  obtain ⟨hA, -⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ hpos' hu (ℓ + M) 0
  obtain ⟨-, hB⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ hpos' hv (ℓ + M) 0
  simp only [Function.iterate_zero, id_eq] at hA hB
  have hΩ := isOpen_axisDomain (q := q) hΞ hpos t
  rw [smoothMonogenicOnNhd_congr hΩ (smoothLaplacian_iterate_axisMul_mul_eqOn_of_cauchyRiemann hΞ
    hpos hqM hP t hu hv h₁ h₂ c), smoothMonogenicOnNhd_iff_of_isOpen hΩ]
  have hA' : ContDiffOn ℝ ∞ (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
      (invCoordDeriv 1)^[ℓ + M] u s) Ξ := contDiffOn_const.mul hA
  have hB' : ContDiffOn ℝ ∞ (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
      (derivInvCoord 1)^[ℓ + M] v s) Ξ := contDiffOn_const.mul hB
  have hsmA := cliffordSmoothOn_axisMul hpos hQ t hA' hB'
  refine ⟨hsmA.mul_const c, fun X hX => ?_⟩
  rw [smoothDirac_mul_const_apply (hsmA.differentiableAt hΩ hX) c,
    smoothDirac_axisMul hΞ hpos hQ hE t (hA'.of_le (by simp)) (hB'.of_le (by simp)) hX]
  dsimp only
  rw [axisMul_eq_zero (vekua_holomorphic hΞ hpos hqM hu hv h₁ h₂).1
    (vekua_holomorphic hΞ hpos hqM hu hv h₁ h₂).2 t _ hX, mul_zero, zero_mul]
  rfl

/-- **[PS15, Theorem 2] with [PS15, Remark 1]**, in `Δ = Δₓ + Δ_y`: for `q = 2M + 1` and `u + iv`
satisfying the Cauchy–Riemann equations on `Ξ`, `(Δₓ + Δ_y)^{ℓ+M} [(u − tνv) Pℓ]` is monogenic on
`Ω`. -/
theorem smoothMonogenicOnNhd_smoothLaplacian_iterate_axisMul_of_cauchyRiemann :
    SmoothMonogenicOnNhd (smoothLaplacian^[ℓ + M]
      (axisMul t u v (cliffordPolynomialRealize q P))) (axisDomain q t Ξ) := by
  simpa using smoothMonogenicOnNhd_smoothLaplacian_iterate_axisMul_mul_of_cauchyRiemann hΞ hpos
    hqM hP t hu hv h₁ h₂ 1

end TheoremTwo

/-! ## [PS15, Lemma 3] -/

/-- **The function `h(θ, ρ) ν Q(y)`** of [PS15, Lemma 3]. -/
def axisUnitMul (t : unitSphere p) (h : (Fin 2 → ℝ) → ℝ)
    (Q : EuclideanPoint q → EuclideanCliffordAlgebra q) (X : EuclideanPoint (p + q)) :
    EuclideanCliffordAlgebra (p + q) :=
  h (radialPlanePoint (axisProj q t X).1 (Real.sqrt (euclideanNormSq (secondBlockPart p X)))) •
    (secondBlockUnit p X * secondBlockHom p q (Q (secondBlockPart p X)))

/-- `h ν Q = t (0 − tν h) Q`. -/
theorem axisUnitMul_eq (t : unitSphere p) (h : (Fin 2 → ℝ) → ℝ)
    (Q : EuclideanPoint q → EuclideanCliffordAlgebra q) :
    axisUnitMul t h Q = fun X => axisVector q t * axisMul t 0 h Q X := by
  funext X
  simp only [axisUnitMul, axisMul, Pi.zero_apply, zero_smul, zero_sub, neg_mul, mul_neg,
    smul_mul_assoc, mul_smul_comm, ← mul_assoc, axisVector_mul_self, one_mul, smul_neg, neg_neg]

section LemmaThree

variable {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1) {ℓ : ℕ}
  {P : CliffordPolynomial q} (hP : P ∈ homogeneousMonogenicSubmodule q ℓ) (t : unitSphere p)
include hΞ hpos hP

omit hΞ hpos hP in
private theorem coeff_cast : (q : ℝ) + 2 * (ℓ : ℝ) - 1 = 2 * ℓ + q - 1 := by ring

omit hP in
/-- The lifts of the even and odd parts are `C²` near `π_t X` for `C²` coefficients. -/
private theorem contDiffAt_radialAxialMul_parts {Q : EuclideanPoint q → EuclideanCliffordAlgebra q}
    (hQ : SmoothMonogenic Q) {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ 2 u Ξ)
    (hv : ContDiffOn ℝ 2 v Ξ) {X : EuclideanPoint (p + q)} (hX : X ∈ axisDomain q t Ξ) :
    ContDiffAt ℝ 2 (ckCoordinates (radialAxialMul q u v (evenPart Q))) (axisProj q t X) ∧
      ContDiffAt ℝ 2 (ckCoordinates (radialAxialMul q u v (oddPart Q))) (axisProj q t X) :=
  ⟨(contDiffOn_ckCoordinates_radialAxialMul (k := 2) hpos hu hv (smoothMonogenic_evenPart hQ).1)
      |>.contDiffAt ((isOpen_radialAxialDomain hΞ hpos).mem_nhds hX),
    (contDiffOn_ckCoordinates_radialAxialMul (k := 2) hpos hu hv (smoothMonogenic_oddPart hQ).1)
      |>.contDiffAt ((isOpen_radialAxialDomain hΞ hpos).mem_nhds hX)⟩

/-- **[PS15, (5)]**: `(⟨t, ∂ₓ⟩² + Δ_y)(g Pℓ) = (∂²_θ g + ∂²_ρ g + (2ℓ + q − 1) ∂_ρ g/ρ) Pℓ` on `Ω`,
for `g` of class `C²`. -/
theorem axisLaplacian_axisMul_left {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ 2 g Ξ) :
    EqOn (axisLaplacian t (axisMul t g 0 (cliffordPolynomialRealize q P)))
      (axisMul t (planeRadialLaplacian (2 * ℓ + q - 1) g) 0 (cliffordPolynomialRealize q P))
      (axisDomain q t Ξ) := fun X hX => by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have h0 : ContDiffOn ℝ 2 (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  obtain ⟨h₁, h₂⟩ := contDiffAt_radialAxialMul_parts hΞ hpos t hQ hg h0 hX
  have e : axisMul t g 0 (cliffordPolynomialRealize q P) = fun Y =>
      1 * axisPull t (radialAxialMul q g 0 (evenPart (cliffordPolynomialRealize q P))) Y -
        1 * axisPull t (radialAxialMul q g 0 (oddPart (cliffordPolynomialRealize q P))) Y *
          axisVector q t := by
    rw [axisMul_eq_sub]; simp only [one_mul]
  rw [e, axisLaplacian_axisPull_mul_sub_mul h₁ h₂, axisMul_eq_sub]
  simp only [one_mul, axisPull]
  rw [smoothCKLaplacian_radialAxialMul_of_contDiffOn_two hΞ hpos hg h0
      (smoothMonogenic_evenPart hQ) (smoothEuler_evenPart hQ.1 hE) hX,
    smoothCKLaplacian_radialAxialMul_of_contDiffOn_two hΞ hpos hg h0
      (smoothMonogenic_oddPart hQ) (smoothEuler_oddPart hQ.1 hE) hX, coeff_cast,
    show planeRadialLaplacian' (2 * ℓ + q - 1) (0 : (Fin 2 → ℝ) → ℝ) = 0 from
      planeRadialLaplacian'_iterate_zero _ 1]

/-- **[PS15, (6)]**: `(⟨t, ∂ₓ⟩² + Δ_y)(g ν Pℓ) = (∂²_θ g + ∂²_ρ g + (2ℓ + q − 1) ∂_ρ (g/ρ)) ν Pℓ`
on `Ω`, for `g` of class `C²`. -/
theorem axisLaplacian_axisUnitMul {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ 2 g Ξ) :
    EqOn (axisLaplacian t (axisUnitMul t g (cliffordPolynomialRealize q P)))
      (axisUnitMul t (planeRadialLaplacian' (2 * ℓ + q - 1) g) (cliffordPolynomialRealize q P))
      (axisDomain q t Ξ) := fun X hX => by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have h0 : ContDiffOn ℝ 2 (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  obtain ⟨h₁, h₂⟩ := contDiffAt_radialAxialMul_parts hΞ hpos t hQ h0 hg hX
  have e : ∀ w : (Fin 2 → ℝ) → ℝ, axisUnitMul t w (cliffordPolynomialRealize q P) = fun Y =>
      axisVector q t * axisPull t (radialAxialMul q 0 w
          (evenPart (cliffordPolynomialRealize q P))) Y -
        axisVector q t * axisPull t (radialAxialMul q 0 w
            (oddPart (cliffordPolynomialRealize q P))) Y *
          axisVector q t := fun w => by
    rw [axisUnitMul_eq, axisMul_eq_sub]; funext Y; simp only [mul_sub, mul_assoc]
  rw [e, axisLaplacian_axisPull_mul_sub_mul h₁ h₂, e]
  simp only [axisPull]
  rw [smoothCKLaplacian_radialAxialMul_of_contDiffOn_two hΞ hpos h0 hg
      (smoothMonogenic_evenPart hQ) (smoothEuler_evenPart hQ.1 hE) hX,
    smoothCKLaplacian_radialAxialMul_of_contDiffOn_two hΞ hpos h0 hg
      (smoothMonogenic_oddPart hQ) (smoothEuler_oddPart hQ.1 hE) hX, coeff_cast,
    show planeRadialLaplacian (2 * ℓ + q - 1) (0 : (Fin 2 → ℝ) → ℝ) = 0 from
      planeRadialLaplacian_iterate_zero _ 1]

/-- **[PS15, Lemma 3]**, first formula: for `h` harmonic on `Ξ` (of class `C²`, `Δ_z h = 0`),
`(⟨t, ∂ₓ⟩² + Δ_y)ⁿ (h Pℓ) = ∏ⱼ₌₁ⁿ (2ℓ + q − (2j − 1)) ((ρ⁻¹∂_ρ)ⁿ h) Pℓ` on `Ω`. -/
theorem axisLaplacian_iterate_axisMul_of_harmonic {h : (Fin 2 → ℝ) → ℝ}
    (hh : ContDiffOn ℝ 2 h Ξ) (hΔ : ∀ s ∈ Ξ, planarLaplacian h s = 0) (n : ℕ) :
    EqOn ((axisLaplacian t)^[n] (axisMul t h 0 (cliffordPolynomialRealize q P)))
      (axisMul t (fun s => lemmaTwoCoeff (2 * ℓ + q - 1) n * (invCoordDeriv 1)^[n] h s) 0
        (cliffordPolynomialRealize q P)) (axisDomain q t Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have h0 : ContDiffOn ℝ ∞ (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  have hs := contDiffOn_of_planarLaplacian_eq_zero hΞ hh hΔ
  refine (axisLaplacian_iterate_axisMul hΞ hpos hQ hE t hs (h0)
    n).trans ?_
  rw [coeff_cast, planeRadialLaplacian'_iterate_zero]
  exact axisMul_congr (planeRadialLaplacian_iterate_eqOn_of_harmonic hΞ
    (fun s hs => (hpos s hs).ne') hs hΔ _ n).1 (fun _ _ => rfl) t _

/-- **[PS15, Lemma 3]**, second formula: for `h` harmonic on `Ξ`,
`(⟨t, ∂ₓ⟩² + Δ_y)ⁿ (h ν Pℓ) = ∏ⱼ₌₁ⁿ (2ℓ + q − (2j − 1)) ((∂_ρ ρ⁻¹)ⁿ h) ν Pℓ` on `Ω`. -/
theorem axisLaplacian_iterate_axisUnitMul_of_harmonic {h : (Fin 2 → ℝ) → ℝ}
    (hh : ContDiffOn ℝ 2 h Ξ) (hΔ : ∀ s ∈ Ξ, planarLaplacian h s = 0) (n : ℕ) :
    EqOn ((axisLaplacian t)^[n] (axisUnitMul t h (cliffordPolynomialRealize q P)))
      (axisUnitMul t (fun s => lemmaTwoCoeff (2 * ℓ + q - 1) n * (derivInvCoord 1)^[n] h s)
        (cliffordPolynomialRealize q P)) (axisDomain q t Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have h0 : ContDiffOn ℝ ∞ (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  have hs := contDiffOn_of_planarLaplacian_eq_zero hΞ hh hΔ
  have hpos' : ∀ s ∈ Ξ, s 1 ≠ 0 := fun s hs => (hpos s hs).ne'
  have hΩ := isOpen_axisDomain (q := q) hΞ hpos t
  have key : EqOn ((axisLaplacian t)^[n] (axisUnitMul t h (cliffordPolynomialRealize q P)))
      (axisUnitMul t ((planeRadialLaplacian' (2 * ℓ + q - 1))^[n] h)
        (cliffordPolynomialRealize q P)) (axisDomain q t Ξ) := by
    induction n with
    | zero => intro X _; rfl
    | succ n ih =>
        intro X hX
        rw [Function.iterate_succ_apply', axisLaplacian_congr_of_eventuallyEq t
          (ih.eventuallyEq_of_mem (hΩ.mem_nhds hX)), axisLaplacian_axisUnitMul hΞ hpos hP t
            ((contDiffOn_planeRadialLaplacian_iterate hΞ hpos' hs _ n).2.of_le (by simp)) hX,
          Function.iterate_succ_apply']
  refine key.trans fun X hX => ?_
  rw [axisUnitMul_eq, axisUnitMul_eq]
  dsimp only
  rw [axisMul_congr (fun _ _ => rfl) (planeRadialLaplacian_iterate_eqOn_of_harmonic hΞ hpos' hs
    hΔ _ n).2 t _ hX]

end LemmaThree

/-! ## The displays of [PS15, §1–§2] -/

/-- **[PS15, p. 3]**, the axial Vekua-type system: if `(A(x₀, r) + ω B(x₀, r)) Pₖ(x)`, `A`, `B` of
class `C¹`, is a null solution of `∂ₓ₀ + ∂ₓ` on `Ω̃` and `Pₖ ≠ 0`, `m ≥ 1`, then
`∂ₓ₀A − ∂ᵣB = ((2k + m − 1)/r) B` and `∂ᵣA + ∂ₓ₀B = 0` on `Ξ`. -/
theorem axialVekua_of_smoothCKDirac_radialAxialMul_eq_zero {m k : ℕ} (hm : 0 < m)
    {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hP0 : P ≠ 0) {A B : (Fin 2 → ℝ) → ℝ}
    (hA : ContDiffOn ℝ 1 A Ξ) (hB : ContDiffOn ℝ 1 B Ξ)
    (h : ∀ p ∈ radialAxialDomain m Ξ,
      smoothCKDirac (radialAxialMul m A B (cliffordPolynomialRealize m P)) p = 0) :
    (∀ s ∈ Ξ, coordDeriv 0 A s - coordDeriv 1 B s = (2 * k + m - 1) / s 1 * B s) ∧
      ∀ s ∈ Ξ, coordDeriv 1 A s + coordDeriv 0 B s = 0 := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have key : ∀ s ∈ Ξ, (coordDeriv 0 A s - coordDeriv 1 B s - (m + 2 * k - 1) / s 1 * B s = 0) ∧
      coordDeriv 0 B s + coordDeriv 1 A s = 0 := fun s hs => by
    obtain ⟨x, hx, hPx⟩ := exists_euclideanNormSq_eq_realize_ne_zero hm
      ((mem_homogeneousMonogenicSubmodule _).1 hP).1 hP0 (hpos s hs)
    have hρ : Real.sqrt (euclideanNormSq x) = s 1 := by rw [hx, Real.sqrt_sq (hpos s hs).le]
    have hs' : radialPlanePoint (s 0) (s 1) = s := by ext i; fin_cases i <;> rfl
    have hX : ((s 0, x) : ℝ × EuclideanPoint m) ∈ radialAxialDomain m Ξ := by
      show radialPlanePoint _ _ ∈ Ξ
      rw [hρ, hs']; exact hs
    have e := h _ hX
    rw [smoothCKDirac_radialAxialMul hΞ hpos hA hB hQ hE hX, radialAxialMul] at e
    simp only [hρ, hs'] at e
    set a := coordDeriv 0 A s - coordDeriv 1 B s - (m + 2 * (k : ℝ) - 1) / s 1 * B s
    set b := coordDeriv 0 B s + coordDeriv 1 A s
    set w := (s 1)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x
    have hω : w * w = -1 := by
      have hx0 : euclideanNormSq x ≠ 0 := by rw [hx]; exact pow_ne_zero _ (hpos s hs).ne'
      simp only [w, smul_mul_smul_comm, CliffordAlgebra.ι_sq_scalar,
        euclideanQuadraticForm_eq_neg_sum, ← mul_inv]
      rw [show ∑ i, x i ^ 2 = euclideanNormSq x from rfl, hx, map_neg,
          Algebra.algebraMap_eq_smul_one,
        smul_neg, smul_smul, ← sq, inv_mul_cancel₀ (pow_ne_zero _ (hpos s hs).ne'), one_smul]
    have key : (a • 1 - b • w) * (a • 1 + b • w) = (a ^ 2 + b ^ 2)
        • (1 : EuclideanCliffordAlgebra m) := by
      simp only [mul_add, sub_mul, smul_mul_smul_comm, one_mul, mul_one, hω]
      module
    have h2 : (a ^ 2 + b ^ 2) • cliffordPolynomialRealize m P x = 0 := by
      rw [← one_mul (cliffordPolynomialRealize m P x), ← smul_mul_assoc, ← key, mul_assoc, e,
        mul_zero]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
    · exact absurd h3 hPx
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have := (key s hs).1; rw [show (m : ℝ) + 2 * k - 1 = 2 * k + m - 1 by ring] at this
    linarith
  · linarith [(key s hs).2]

/-- **`∂_X = ∂ₓ + ∂_y`** [PS15, p. 3]. -/
theorem smoothDirac_eq_firstBlock_add_secondBlock
    (f : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q)) (X : EuclideanPoint (p + q)) :
    smoothDirac f X = smoothBlockDirac (firstBlock p q) f X
        + smoothBlockDirac (secondBlock p q) f X := by
  simp only [smoothDirac, smoothBlockDirac, firstBlock, secondBlock, Finset.sum_map, smul_eq_mul,
    Fin.sum_univ_add, Fin.castAddEmb_apply, Fin.natAddEmb_apply, euclideanCliffordGenerator]

/-- **[PS15, (4)]**: `⟨s, ∂ₓ⟩ f(θ, y) = ⟨s, t⟩ ∂_θ f`, which vanishes for `s ⊥ t`. -/
theorem sum_smul_smoothPartial_axisPull {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X)) (s : EuclideanPoint p) :
    ∑ i, s i • smoothPartial (Fin.castAdd q i) (axisPull t F) X =
      (s ⬝ᵥ spherePoint t) • axisPull t (ckDirDeriv F (1, 0)) X := by
  simp only [smoothPartial_castAdd_axisPull hF, smul_smul, ← Finset.sum_smul, dotProduct]
  rfl

/-! ## [PS15, Theorem 2] for holomorphic data -/

section Holomorphic

variable {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im) {f : ℂ → ℂ}
  (hf : DifferentiableOn ℂ f Ξc) (hq : Odd q) {ℓ : ℕ} {P : CliffordPolynomial q}
  (hP : P ∈ homogeneousMonogenicSubmodule q ℓ) (t : unitSphere p)
include hΞ hΞc hf hq hP

omit hΞ hf hq hP in
private theorem pos_of_mem_planeToC_preimage : ∀ s ∈ planeToC ⁻¹' Ξc, 0 < s 1 := fun s hs => by
  simpa [planeToC] using hΞc _ hs

/-- **[PS15, Theorem 2]**: for `q` odd and `u + iv` holomorphic on an open `Ξ` of the upper half
plane, `(⟨t, ∂ₓ⟩² + Δ_y)^{ℓ+(q−1)/2} [(u(θ, ρ) − tν v(θ, ρ)) Pℓ(y)]` is a null solution of
`⟨t, ∂ₓ⟩ − t∂_y` on `Ω = {(x, y) : (θ, ρ) ∈ Ξ}`. -/
theorem axisDirac_axisLaplacian_iterate_axisMul_holomorphic :
    ∀ X ∈ axisDomain q t (planeToC ⁻¹' Ξc), axisDirac t ((axisLaplacian t)^[ℓ + (q - 1) / 2]
      (axisMul t (holPlaneRe f) (holPlaneIm f) (cliffordPolynomialRealize q P))) X = 0 := by
  obtain ⟨M, hM⟩ := hq
  rw [show (q - 1) / 2 = M by omega]
  exact axisDirac_axisLaplacian_iterate_axisMul_of_cauchyRiemann (isOpen_preimage_planeToC hΞ)
    (pos_of_mem_planeToC_preimage hΞc) hM hP t (contDiffOn_holPlaneRe hΞ hf)
    (contDiffOn_holPlaneIm hΞ hf) (fun s hs => (holPlane_cauchyRiemann hΞ hf hs).1)
    (fun s hs => (holPlane_cauchyRiemann hΞ hf hs).2)

/-- **[PS15, Theorem 2] with [PS15, Remark 1]**: for `q` odd and `u + iv` holomorphic,
`(Δₓ + Δ_y)^{ℓ+(q−1)/2} [(u − tνv) Pℓ]` is monogenic on `Ω`. -/
theorem smoothMonogenicOnNhd_smoothLaplacian_iterate_axisMul_holomorphic :
    SmoothMonogenicOnNhd (smoothLaplacian^[ℓ + (q - 1) / 2]
      (axisMul t (holPlaneRe f) (holPlaneIm f) (cliffordPolynomialRealize q P)))
      (axisDomain q t (planeToC ⁻¹' Ξc)) := by
  obtain ⟨M, hM⟩ := hq
  rw [show (q - 1) / 2 = M by omega]
  exact smoothMonogenicOnNhd_smoothLaplacian_iterate_axisMul_of_cauchyRiemann
    (isOpen_preimage_planeToC hΞ) (pos_of_mem_planeToC_preimage hΞc) hM hP t
    (contDiffOn_holPlaneRe hΞ hf) (contDiffOn_holPlaneIm hΞ hf)
    (fun s hs => (holPlane_cauchyRiemann hΞ hf hs).1)
    (fun s hs => (holPlane_cauchyRiemann hΞ hf hs).2)

end Holomorphic

end CliffordAnalysis
