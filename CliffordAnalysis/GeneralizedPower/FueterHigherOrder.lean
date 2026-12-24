/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.RadialVariable
public import CliffordAnalysis.GeneralizedPower.FueterSceQianHolomorphic
public import CliffordAnalysis.GeneralizedPower.SliceFueterSce
public import ClassicalAnalysis.Calculus.PlanarPolyanalytic

/-!
# Fueter's theorem of higher order and with a monogenic factor `Pₖ(x₀, x)`

[PS10]: for odd `m = 2M + 1`, `Ξ` open in the half plane `{(t₁, t₂) : t₂ > 0}`,
`Ω̃ = {(x₀, x) : (x₀, |x|) ∈ Ξ}` and `K = k + M = k + (m − 1)/2`:

* **[PS10, Lemma 2]** — on `Ω̃`, `Δⁿ [g(x₀, r) Pₖ(x)] = [∑ⱼ d(j) C(n, j) D^r(j) Δ_zⁿ⁻ʲ g] Pₖ` and
  `Δⁿ [g ω Pₖ] = [∑ⱼ d(j) C(n, j) D̄^r(j) Δ_zⁿ⁻ʲ g] ω Pₖ`, `d(j) = (2k + m − 1)(2k + m − 3)⋯`
  (`smoothCKLaplacian_iterate_radialAxialMul_left`,
  `smoothCKLaplacian_iterate_radialAxialMul_right`);
* **[PS10, Proposition 1]** — `Δ_zᵖ g = 0` on `Ξ` gives `Δᵖ Δᴷ [g Pₖ] = 0` and `Δᵖ Δᴷ [g ω Pₖ] = 0`
  on `Ω̃` (`smoothCKLaplacian_iterate_radialAxialMul_eq_zero`);
* **[PS10, Theorem 2]** — if `f = u + iv` satisfies `∂_z̄ Δ_zᵖ f = 0` on `Ξ`, then
  `Δ^{p+K} [(u + ωv) Pₖ] = (2K)!! C(p + K, K) (A + ωB) Pₖ` with `A = Dᴷ Δ_zᵖ u`, `B = D̄ᴷ Δ_zᵖ v`
  (`smoothCKLaplacian_iterate_radialAxialMul_eqOn_of_cauchyRiemann`), monogenic on `Ω̃`
  (`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul`);
* **[PS10, Theorem 1]** = [Som00, Theorem 1] off the axis, the case `p = 0`, for `f` holomorphic
  (`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul_holomorphic`);
* **[PS10, Theorem 5]** — for `f` holomorphic and `Pₖ(x₀, x)` a homogeneous CK-monogenic
  polynomial of degree `k` in `ℝ^{m+1}`, `Δᴷ [(u + ωv) Pₖ(x₀, x)]` is monogenic on `Ω̃`
  (`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic_mul_ckRealize`).

## The proof of Theorem 5

`Pₖ = ∑ₛ CK[xˢ P_{k−s}]` (`iSup_ckPositionMonogenicPiece`), and
`CK[xˢ M] = ∑ⱼ cⱼ x₀ʲ xˢ⁻ʲ M` (`ckExtension_polynomialPositionPower`).  Off the axis `x = r ω` with
`ω² = −1`, so `z ↦ Re z + ω Im z` is an algebra map `ℂ → Cl_{0,m}` (`axialLift`) sending `ir` to
`x`: `(u + ωv) CK[xˢ M] = (u' + ω v') M`, `u' + iv' = g f`, `g = ∑ⱼ cⱼ t₁ʲ (it₂)ˢ⁻ʲ`
(`holomorphic_mul_ckRealize_piece_eqOn`).  Then `∂_z̄ Δ_zˢ (gf) = 0`
(`cauchyRiemann_planarLaplacian_iterate_planeMul`) and Theorem 2 with `p = s` applies to each piece;
the pieces add, `Δ` being additive on functions smooth on `Ω̃`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {Ξ : Set (Fin 2 → ℝ)}

/-! ## [PS10, Lemma 2] and [PS10, Proposition 1] -/

section LemmaTwo

variable (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1) {m k : ℕ} {P : CliffordPolynomial m}
  (hP : P ∈ homogeneousMonogenicSubmodule m k)
include hΞ hpos hP

omit hΞ hpos in
/-- A homogeneous monogenic polynomial of degree `k` realizes as a smooth monogenic function with
`E Pₖ = k Pₖ`. -/
theorem realize_smoothMonogenic_smoothEuler :
    SmoothMonogenic (cliffordPolynomialRealize m P) ∧ ∀ x,
      smoothEuler (cliffordPolynomialRealize m P) x = (k : ℝ) • cliffordPolynomialRealize m P x :=
  ⟨polynomialMonogenic_realize_smoothMonogenic ((mem_homogeneousMonogenicSubmodule _).1 hP).2,
    smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 hP).1⟩

/-- **[PS10, Lemma 2 (i)]**: `Δⁿ [g(x₀, r) Pₖ] = [∑ⱼ d(j) C(n, j) D^r(j) Δ_zⁿ⁻ʲ g] Pₖ` on `Ω̃`. -/
theorem smoothCKLaplacian_iterate_radialAxialMul_left {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ξ) (n : ℕ) :
    EqOn (smoothCKLaplacian^[n] (radialAxialMul m g 0 (cliffordPolynomialRealize m P)))
      (radialAxialMul m (fun t => ∑ j ∈ Finset.range (n + 1), lemmaTwoCoeff (2 * k + m - 1) j *
        n.choose j * (invCoordDeriv 1)^[j] (planarLaplacian^[n - j] g) t) 0
        (cliffordPolynomialRealize m P)) (radialAxialDomain m Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  refine (smoothCKLaplacian_iterate_radialAxialMul hΞ hpos (v := 0) hg contDiff_zero_fun.contDiffOn hQ hE n).trans ?_
  rw [planeRadialLaplacian'_iterate_zero]
  refine radialAxialMul_congr ?_ (fun _ _ => rfl) _
  rw [show (m : ℝ) + 2 * k - 1 = 2 * k + m - 1 by ring]
  exact planeRadialLaplacian_iterate_eqOn hΞ (fun t ht => (hpos t ht).ne') hg _ n

/-- **[PS10, Lemma 2 (ii)]**: `Δⁿ [g(x₀, r) ω Pₖ] = [∑ⱼ d(j) C(n, j) D̄^r(j) Δ_zⁿ⁻ʲ g] ω Pₖ` on
`Ω̃`. -/
theorem smoothCKLaplacian_iterate_radialAxialMul_right {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ξ) (n : ℕ) :
    EqOn (smoothCKLaplacian^[n] (radialAxialMul m 0 g (cliffordPolynomialRealize m P)))
      (radialAxialMul m 0 (fun t => ∑ j ∈ Finset.range (n + 1), lemmaTwoCoeff (2 * k + m - 1) j *
        n.choose j * (derivInvCoord 1)^[j] (planarLaplacian^[n - j] g) t)
        (cliffordPolynomialRealize m P)) (radialAxialDomain m Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  refine (smoothCKLaplacian_iterate_radialAxialMul hΞ hpos (u := 0) contDiff_zero_fun.contDiffOn hg hQ hE n).trans ?_
  rw [planeRadialLaplacian_iterate_zero]
  refine radialAxialMul_congr (fun _ _ => rfl) ?_ _
  rw [show (m : ℝ) + 2 * k - 1 = 2 * k + m - 1 by ring]
  exact planeRadialLaplacian'_iterate_eqOn hΞ (fun t ht => (hpos t ht).ne') hg _ n

/-- **[PS10, (1)]**: `Δ [g(x₀, r) Pₖ] = [∂²ₓ₀ g + ∂²ᵣ g + (2k + m − 1) D^r(1){g}] Pₖ` on `Ω̃`. -/
theorem smoothCKLaplacian_radialAxialMul_left {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) :
    EqOn (smoothCKLaplacian (radialAxialMul m g 0 (cliffordPolynomialRealize m P)))
      (radialAxialMul m (planeRadialLaplacian (2 * k + m - 1) g) 0
        (cliffordPolynomialRealize m P)) (radialAxialDomain m Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have h := smoothCKLaplacian_iterate_radialAxialMul hΞ hpos (v := 0) hg
    contDiff_zero_fun.contDiffOn hQ hE 1
  rwa [planeRadialLaplacian'_iterate_zero, Function.iterate_one, Function.iterate_one,
    show (m : ℝ) + 2 * k - 1 = 2 * k + m - 1 by ring] at h

/-- **[PS10, (2)]**: `Δ [g(x₀, r) ω Pₖ] = [∂²ₓ₀ g + ∂²ᵣ g + (2k + m − 1) D̄^r(1){g}] ω Pₖ` on `Ω̃`.
-/
theorem smoothCKLaplacian_radialAxialMul_right {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) :
    EqOn (smoothCKLaplacian (radialAxialMul m 0 g (cliffordPolynomialRealize m P)))
      (radialAxialMul m 0 (planeRadialLaplacian' (2 * k + m - 1) g)
        (cliffordPolynomialRealize m P)) (radialAxialDomain m Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have h := smoothCKLaplacian_iterate_radialAxialMul hΞ hpos (u := 0)
    contDiff_zero_fun.contDiffOn hg hQ hE 1
  rwa [planeRadialLaplacian_iterate_zero, Function.iterate_one, Function.iterate_one,
    show (m : ℝ) + 2 * k - 1 = 2 * k + m - 1 by ring] at h

end LemmaTwo

section PropositionOne

variable (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1) {M k : ℕ}
  {P : CliffordPolynomial (2 * M + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
include hΞ hpos hP

omit hΞ hpos hP in
private theorem two_mul_cast (M k : ℕ) :
    (((2 * M + 1 : ℕ) : ℝ) + 2 * (k : ℝ) - 1) = 2 * ((k + M : ℕ) : ℝ) := by
  push_cast; ring

/-- **[PS10, Proposition 1]**: for odd `m = 2M + 1` and `Δ_zᵖ g = 0` on `Ξ`,
`Δᵖ Δᴷ [g Pₖ] = 0` and `Δᵖ Δᴷ [g ω Pₖ] = 0` on `Ω̃`, `K = k + M`. -/
theorem smoothCKLaplacian_iterate_radialAxialMul_eq_zero {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ξ) (p : ℕ) (h : ∀ t ∈ Ξ, planarLaplacian^[p] g t = 0) :
    EqOn (smoothCKLaplacian^[p] (smoothCKLaplacian^[k + M]
        (radialAxialMul (2 * M + 1) g 0 (cliffordPolynomialRealize (2 * M + 1) P))))
      0 (radialAxialDomain (2 * M + 1) Ξ) ∧
    EqOn (smoothCKLaplacian^[p] (smoothCKLaplacian^[k + M]
        (radialAxialMul (2 * M + 1) 0 g (cliffordPolynomialRealize (2 * M + 1) P))))
      0 (radialAxialDomain (2 * M + 1) Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have hz := planeRadialLaplacian_iterate_eqOn_zero hΞ (fun t ht => (hpos t ht).ne') hg p (k + M) h
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
  constructor
  · refine (smoothCKLaplacian_iterate_radialAxialMul hΞ hpos (v := 0) hg contDiff_zero_fun.contDiffOn hQ hE _).trans ?_
    rw [two_mul_cast, planeRadialLaplacian'_iterate_zero]
    intro q hq
    rw [radialAxialMul_congr hz.1 (fun _ _ => rfl) _ hq]
    simp [radialAxialMul]
  · refine (smoothCKLaplacian_iterate_radialAxialMul hΞ hpos (u := 0) contDiff_zero_fun.contDiffOn hg hQ hE _).trans ?_
    rw [two_mul_cast, planeRadialLaplacian_iterate_zero]
    intro q hq
    rw [radialAxialMul_congr (fun _ _ => rfl) hz.2 _ hq]
    simp [radialAxialMul]

end PropositionOne

/-! ## [PS10, Theorem 2] -/

section TheoremTwo

variable (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1) {M k : ℕ}
  {P : CliffordPolynomial (2 * M + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
  {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ) (hv : ContDiffOn ℝ ∞ v Ξ) {p : ℕ}
  (h₁ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] u) t - coordDeriv 1 (planarLaplacian^[p] v) t = 0)
  (h₂ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] v) t + coordDeriv 1 (planarLaplacian^[p] u) t = 0)
include hΞ hpos hP hu hv h₁ h₂

/-- **The proof of [PS10, Theorem 2]**, the closed form: on `Ω̃`,
`Δ^{p+K} [(u + ωv) Pₖ] = d(K) C(p + K, K) (A + ωB) Pₖ`, `d(K) = (2k + m − 1)!! = (2K)!!`,
`A = Dᴷ Δ_zᵖ u`, `B = D̄ᴷ Δ_zᵖ v`, `K = k + M`. -/
theorem smoothCKLaplacian_iterate_radialAxialMul_eqOn_of_cauchyRiemann :
    EqOn (smoothCKLaplacian^[p + (k + M)]
        (radialAxialMul (2 * M + 1) u v (cliffordPolynomialRealize (2 * M + 1) P)))
      (radialAxialMul (2 * M + 1)
        (fun t => lemmaTwoCoeff (2 * (k + M : ℕ)) (k + M) * (p + (k + M)).choose (k + M) *
          (invCoordDeriv 1)^[k + M] (planarLaplacian^[p] u) t)
        (fun t => lemmaTwoCoeff (2 * (k + M : ℕ)) (k + M) * (p + (k + M)).choose (k + M) *
          (derivInvCoord 1)^[k + M] (planarLaplacian^[p] v) t)
        (cliffordPolynomialRealize (2 * M + 1) P)) (radialAxialDomain (2 * M + 1) Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have hpos' : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).ne'
  refine (smoothCKLaplacian_iterate_radialAxialMul hΞ hpos hu hv hQ hE _).trans ?_
  rw [two_mul_cast]
  exact radialAxialMul_congr
    (planeRadialLaplacian_iterate_eqOn_of_cauchyRiemann hΞ hpos' hu hv h₁ h₂ (k + M))
    (planeRadialLaplacian'_iterate_eqOn_of_cauchyRiemann hΞ hpos' hu hv h₁ h₂ (k + M)) _

/-- **[PS10, Theorem 2]**: for odd `m = 2M + 1`, `f = u + iv` with `∂_z̄ Δ_zᵖ f = 0` on `Ξ` (the
Cauchy–Riemann equations for `Δ_zᵖ u`, `Δ_zᵖ v`) and `Pₖ` homogeneous monogenic of degree `k`,
`Δ^{p+k+M} [(u + ωv) Pₖ]` is monogenic on `Ω̃`. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[p + (k + M)]
        (radialAxialMul (2 * M + 1) u v (cliffordPolynomialRealize (2 * M + 1) P)))
      (radialAxialDomain (2 * M + 1) Ξ) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have hpos' : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).ne'
  set C := lemmaTwoCoeff (2 * (k + M : ℕ)) (k + M) * (p + (k + M)).choose (k + M)
  obtain ⟨hA, -⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ hpos' hu (k + M) p
  obtain ⟨-, hB⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ hpos' hv (k + M) p
  obtain ⟨vk₁, vk₂⟩ := vekua_of_cauchyRiemann hΞ hpos' hu hv h₁ h₂ (k + M)
  have hd : ∀ {w : (Fin 2 → ℝ) → ℝ}, ContDiffOn ℝ ∞ w Ξ → ∀ {t}, t ∈ Ξ →
      DifferentiableAt ℝ w t := fun hw _ ht =>
    (hw.contDiffAt (hΞ.mem_nhds ht)).differentiableAt (by simp)
  refine SmoothCKMonogenicOnNhd.congr_of_eqOn (isOpen_radialAxialDomain hΞ hpos) ?_
    (smoothCKLaplacian_iterate_radialAxialMul_eqOn_of_cauchyRiemann hΞ hpos hP hu hv h₁ h₂).symm
  refine smoothCKMonogenicOnNhd_radialAxialMul hΞ hpos (contDiffOn_const.mul hA)
    (contDiffOn_const.mul hB) (fun t ht => ?_) (fun t ht => ?_) hQ hE
  · rw [coordDeriv_const_mul_apply _ _ (hd hA ht),
      coordDeriv_const_mul_apply _ _ (hd hB ht), ← mul_sub,
      vk₁ t ht]
    push_cast
    ring
  · rw [coordDeriv_const_mul_apply _ _ (hd hB ht),
      coordDeriv_const_mul_apply _ _ (hd hA ht), ← mul_add,
      vk₂ t ht, mul_zero]

end TheoremTwo

/-! ## [PS10, Theorem 1] -/

/-- The half-plane condition for `Ξ = {t : t₁ + it₂ ∈ Ξc}`, `Ξc` in the upper half plane. -/
private theorem pos_of_mem_preimage_planeToC {Ξc : Set ℂ} (hΞc : ∀ z ∈ Ξc, 0 < z.im) :
    ∀ t ∈ planeToC ⁻¹' Ξc, 0 < t 1 := fun t ht => by
  simpa [planeToC] using hΞc _ ht

/-- **[PS10, Theorem 1]** ([Som00, Theorem 1] off the axis): for odd `m = 2M + 1`,
`f = u + iv` holomorphic on an open `Ξ` of the upper half plane and `Pₖ` homogeneous monogenic of
degree `k`, `Δ^{k+M} [(u(x₀, r) + ω v(x₀, r)) Pₖ(x)]` is monogenic on
`Ω̃ = {(x₀, x) : x₀ + i|x| ∈ Ξ}`. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul_holomorphic {M k : ℕ}
    {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ξc) {P : CliffordPolynomial (2 * M + 1)}
    (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + M]
        (radialAxialMul (2 * M + 1) (holPlaneRe f) (holPlaneIm f)
          (cliffordPolynomialRealize (2 * M + 1) P)))
      (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) := by
  have h := smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul
    (isOpen_preimage_planeToC hΞ) (pos_of_mem_preimage_planeToC hΞc) hP
    (contDiffOn_holPlaneRe hΞ hf) (contDiffOn_holPlaneIm hΞ hf) (p := 0)
    (fun t ht => (holPlane_cauchyRiemann hΞ hf ht).1)
    (fun t ht => (holPlane_cauchyRiemann hΞ hf ht).2)
  rwa [zero_add] at h

/-! ## [PS10, Theorem 5] -/

section TheoremFive

variable {m : ℕ}

/-- `ω = x/|x|` squares to `−1` off the axis. -/
private theorem omega_mul_omega {x : EuclideanPoint m} (hx : euclideanNormSq x ≠ 0) :
    ((Real.sqrt (euclideanNormSq x))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
      ((Real.sqrt (euclideanNormSq x))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x) = -1 := by
  have hs : 0 ≤ euclideanNormSq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  rw [smul_mul_smul_comm, ι_mul_ι_self, smul_smul,
    show (Real.sqrt (euclideanNormSq x))⁻¹ * (Real.sqrt (euclideanNormSq x))⁻¹ *
      -euclideanNormSq x = -1 by rw [← mul_inv, Real.mul_self_sqrt hs]; field_simp, neg_one_smul]

/-- **`z ↦ Re z + ω Im z`**, an algebra map `ℂ → Cl_{0,m}` off the axis. -/
private def axialLift (x : EuclideanPoint m) (hx : euclideanNormSq x ≠ 0) :
    ℂ →ₐ[ℝ] EuclideanCliffordAlgebra m :=
  Complex.liftAux _ (omega_mul_omega hx)

private theorem axialLift_apply (x : EuclideanPoint m) (hx : euclideanNormSq x ≠ 0) (z : ℂ) :
    axialLift x hx z = z.re • (1 : EuclideanCliffordAlgebra m) +
      z.im • ((Real.sqrt (euclideanNormSq x))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x) := by
  rw [axialLift, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]

/-- `ir ↦ x`. -/
private theorem axialLift_I_mul (x : EuclideanPoint m) (hx : euclideanNormSq x ≠ 0) :
    axialLift x hx (I * (Real.sqrt (euclideanNormSq x) : ℂ)) =
      CliffordAlgebra.ι (euclideanQuadraticForm m) x := by
  have hs : 0 ≤ euclideanNormSq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hr : Real.sqrt (euclideanNormSq x) ≠ 0 := by
    rw [Real.sqrt_ne_zero hs]; exact hx
  rw [axialLift_apply]
  simp [smul_smul, hr]

/-- `(u + ωv) Q = (Re w + ω Im w) Q` evaluated through `axialLift`. -/
private theorem radialAxialMul_eq_axialLift (u v : (Fin 2 → ℝ) → ℝ)
    (Q : EuclideanPoint m → EuclideanCliffordAlgebra m) {p : ℝ × EuclideanPoint m}
    (hx : euclideanNormSq p.2 ≠ 0) :
    radialAxialMul m u v Q p = axialLift p.2 hx
      ((u (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2))) : ℂ) +
        (v (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2))) : ℂ) * I) * Q p.2 := by
  rw [axialLift_apply, radialAxialMul]
  simp

/-- **The pieces of [PS10, Theorem 5]**: off the axis,
`(u + ωv) ∑ⱼ cⱼ x₀ʲ xˢ⁻ʲ Q = (u' + ω v') Q` with `u' + iv' = g (u + iv)`,
`g = ∑ⱼ cⱼ t₁ʲ (it₂)ˢ⁻ʲ`. -/
theorem radialAxialMul_mul_sum_eq (u v : (Fin 2 → ℝ) → ℝ) (c : ℕ → ℝ) (s : ℕ)
    (Q : EuclideanPoint m → EuclideanCliffordAlgebra m) {p : ℝ × EuclideanPoint m}
    (hx : euclideanNormSq p.2 ≠ 0) :
    radialAxialMul m u v (fun _ => 1) p * ∑ j ∈ Finset.range (s + 1),
        c j • (p.1 ^ j • (CliffordAlgebra.ι (euclideanQuadraticForm m) p.2 ^ (s - j) * Q p.2)) =
      radialAxialMul m (planeMulRe (planePolyFactor c s) u v)
        (planeMulIm (planePolyFactor c s) u v) Q p := by
  set t := radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2))
  have hsum : ∑ j ∈ Finset.range (s + 1),
      c j • (p.1 ^ j • (CliffordAlgebra.ι (euclideanQuadraticForm m) p.2 ^ (s - j) * Q p.2)) =
      axialLift p.2 hx (planePolyFactor c s t) * Q p.2 := by
    rw [planePolyFactor, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← axialLift_I_mul p.2 hx]
    simp only [t, radialPlanePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (c j : ℂ) = algebraMap ℝ ℂ (c j) from rfl,
      show (p.1 : ℂ) = algebraMap ℝ ℂ p.1 from rfl, AlgHom.commutes, AlgHom.commutes,
      mul_assoc, mul_assoc, ← Algebra.smul_def]
    congr 1
    rw [Algebra.smul_def, map_pow]
  rw [hsum, radialAxialMul_eq_axialLift _ _ _ hx, radialAxialMul_eq_axialLift _ _ _ hx, mul_one,
    ← mul_assoc, ← map_mul]
  congr 2
  apply Complex.ext <;> simp [planeMulRe, planeMulIm, t, mul_comm]

/-- The coefficient `cⱼ = κ(s) κ(s − 1) ⋯ κ(s − j + 1)/j!` of `CK[xˢ M] = ∑ⱼ cⱼ x₀ʲ xˢ⁻ʲ M`, `M` of
degree `l`. -/
def ckPieceCoeff (m l s j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range j, positionPowerDiracConstant m l (s - i)) / (j.factorial : ℝ)

/-- **[PS10, Theorem 5, proof]**: off the axis, `CK[xˢ M](x₀, x) = (U(x₀, r) + ω V(x₀, r)) M(x)`
with `U + iV = g = ∑ⱼ cⱼ t₁ʲ (it₂)ˢ⁻ʲ`, homogeneous of degree `s` (`planePolyFactor_smul`). -/
theorem ckRealize_ckExtension_polynomialPositionPower_eq_radialAxialMul {l : ℕ}
    {M : CliffordPolynomial m} (hM : M ∈ homogeneousMonogenicSubmodule m l) (s : ℕ)
    {p : ℝ × EuclideanPoint m} (hx : euclideanNormSq p.2 ≠ 0) :
    ckRealize m (ckExtension (polynomialPositionPower s M)) p =
      radialAxialMul m (fun t => (planePolyFactor (ckPieceCoeff m l s) s t).re)
        (fun t => (planePolyFactor (ckPieceCoeff m l s) s t).im) (cliffordPolynomialRealize m M) p := by
  obtain ⟨hMh, hMmono⟩ := (mem_homogeneousMonogenicSubmodule _).1 hM
  have h := radialAxialMul_mul_sum_eq 1 0 (ckPieceCoeff m l s) s (cliffordPolynomialRealize m M) hx
  have h1 : radialAxialMul m 1 0 (fun _ => 1) p = 1 := by simp [radialAxialMul]
  rw [h1, one_mul] at h
  rw [ckRealize_ckExtension_polynomialPositionPower hMh hMmono s p]
  simp only [cliffordPolynomialRealize_polynomialPositionPower, mul_smul]
  convert h using 2
  all_goals first | rfl | (funext t; simp [planeMulRe, planeMulIm])

/-- The iterated Laplacians only see a function on an open set. -/
theorem smoothCKLaplacian_iterate_congr {F G : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {V : Set (ℝ × EuclideanPoint m)} (hV : IsOpen V) (h : EqOn F G V) (j : ℕ) :
    EqOn (smoothCKLaplacian^[j] F) (smoothCKLaplacian^[j] G) V := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      smoothCKLaplacian_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hV.mem_nhds hp))]

/-- `Δ` is additive at the points of an open set where both functions are smooth. -/
private theorem smoothCKLaplacian_add_eqOn
    {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {V : Set (ℝ × EuclideanPoint m)} (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ (ckCoordinates F₁) V)
    (hG : ContDiffOn ℝ ∞ (ckCoordinates F₂) V) :
    EqOn (smoothCKLaplacian fun p => F₁ p + F₂ p)
      (fun p => smoothCKLaplacian F₁ p + smoothCKLaplacian F₂ p) V := fun p hp => by
  let H : Fin 2 → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m := fun i =>
    if i = 0 then F₁ else F₂
  have hH : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ContDiffOn ℝ ∞ (ckCoordinates (H i)) V := by
    intro i _
    by_cases hi : i = 0 <;> simp [H, hi, hF, hG]
  have h := smoothCKLaplacian_sum_mul_const Finset.univ (fun _ => 1) hV hH hp
  simpa [H, Fin.sum_univ_two] using h

/-- `Δʲ` is additive at the points of an open set where all `ΔⁱF`, `ΔⁱG` are smooth. -/
theorem smoothCKLaplacian_iterate_add_eqOn
    {F G : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {V : Set (ℝ × EuclideanPoint m)}
    (hV : IsOpen V) (hF : ∀ i, ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[i] F)) V)
    (hG : ∀ i, ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[i] G)) V) (j : ℕ) :
    EqOn (smoothCKLaplacian^[j] fun p => F p + G p)
      (fun p => smoothCKLaplacian^[j] F p + smoothCKLaplacian^[j] G p) V := by
  induction j with
  | zero => intro p _; rfl
  | succ j ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      smoothCKLaplacian_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hV.mem_nhds hp))]
    exact smoothCKLaplacian_add_eqOn hV (hF j) (hG j) hp

/-- The iterated Laplacians of `(u + ωv) Q` are smooth on `Ω̃`, for `Q` smooth monogenic with
`E Q = λ Q`. -/
theorem contDiffOn_smoothCKLaplacian_iterate_radialAxialMul (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hv : ContDiffOn ℝ ∞ v Ξ) {lam : ℝ} {Q : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = lam • Q x) (i : ℕ) :
    ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[i] (radialAxialMul m u v Q)))
      (radialAxialDomain m Ξ) := by
  have hpos' : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).ne'
  have h := contDiffOn_ckCoordinates_smoothAxialMul (n := m)
    (contDiffOn_radialA (contDiffOn_planeRadialLaplacian_iterate hΞ hpos' hu (m + 2 * lam - 1) i).1)
    (contDiffOn_radialB (contDiffOn_planeRadialLaplacian_iterate hΞ hpos' hv (m + 2 * lam - 1) i).2)
    hQ.1
  rw [← radialAxialMul_eq_smoothAxialMul, ← radialAxialDomain_eq hpos] at h
  refine h.congr fun p hp => ?_
  simp only [ckCoordinates]
  rw [smoothCKLaplacian_iterate_radialAxialMul hΞ hpos hu hv hQ hE i hp]

/-- **[PS10, Theorem 5]**: for odd `m = 2M + 1`, `f = u + iv` holomorphic on an open `Ξ` of the
upper half plane and `Pₖ(x₀, x)` a homogeneous monogenic polynomial of degree `k` in `ℝ^{m+1}`,
`Δ^{k+M} [(u(x₀, r) + ω v(x₀, r)) Pₖ(x₀, x)]` is monogenic on `Ω̃ = {(x₀, x) : x₀ + i|x| ∈ Ξ}`. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic_mul_ckRealize {M k : ℕ}
    {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ξc) {P : CKPolynomial (2 * M + 1)}
    (hP : P ∈ homogeneousCKMonogenicSubmodule (2 * M + 1) k) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + M] fun p =>
        radialAxialMul (2 * M + 1) (holPlaneRe f) (holPlaneIm f) (fun _ => 1) p *
          ckRealize (2 * M + 1) P p)
      (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) := by
  set Ξ := planeToC ⁻¹' Ξc
  set Ω := radialAxialDomain (2 * M + 1) Ξ
  have hΞ' : IsOpen Ξ := isOpen_preimage_planeToC hΞ
  have hpos := pos_of_mem_preimage_planeToC hΞc
  have hΩ : IsOpen Ω := isOpen_radialAxialDomain hΞ' hpos
  have hu := contDiffOn_holPlaneRe hΞ hf
  have hv := contDiffOn_holPlaneIm hΞ hf
  have h₁ : ∀ t ∈ Ξ, coordDeriv 0 (holPlaneRe f) t - coordDeriv 1 (holPlaneIm f) t = 0 :=
    fun t ht => (holPlane_cauchyRiemann hΞ hf ht).1
  have h₂ : ∀ t ∈ Ξ, coordDeriv 0 (holPlaneIm f) t + coordDeriv 1 (holPlaneRe f) t = 0 :=
    fun t ht => (holPlane_cauchyRiemann hΞ hf ht).2
  let F : CKPolynomial (2 * M + 1) → ℝ × EuclideanPoint (2 * M + 1) →
      EuclideanCliffordAlgebra (2 * M + 1) := fun Q p =>
    radialAxialMul (2 * M + 1) (holPlaneRe f) (holPlaneIm f) (fun _ => 1) p *
      ckRealize (2 * M + 1) Q p
  let Φ : CKPolynomial (2 * M + 1) → Prop := fun Q =>
    (∀ i, ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[i] (F Q))) Ω) ∧
      SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + M] (F Q)) Ω
  have hmem : P ∈ ⨆ s, ckPositionMonogenicPiece (2 * M + 1) k s := by
    rw [iSup_ckPositionMonogenicPiece (by omega)]; exact hP
  refine (Submodule.iSup_induction _ (motive := Φ) hmem ?_ ?_ ?_).2
  · -- the pieces `CK[xˢ P_{k−s}]`
    intro s Q hQ
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hQ
    obtain ⟨Mm, hMm, rfl⟩ := mem_positionMonogenicPiece.1 hg
    rw [ckExtensionRealLinearMap_apply]
    set c := ckPieceCoeff (2 * M + 1) (k - s) s
    obtain ⟨hu', hv', c₁, c₂⟩ := cauchyRiemann_planarLaplacian_iterate_planeMul hΞ' hu hv h₁ h₂ c s
    have hEq : EqOn (F (ckExtension (polynomialPositionPower s Mm)))
        (radialAxialMul (2 * M + 1)
          (planeMulRe (planePolyFactor c s) (holPlaneRe f) (holPlaneIm f))
          (planeMulIm (planePolyFactor c s) (holPlaneRe f) (holPlaneIm f))
          (cliffordPolynomialRealize (2 * M + 1) Mm)) Ω := fun p hp => by
      have hx : euclideanNormSq p.2 ≠ 0 := by
        have hp' : p ∈ radialAxialDomain (2 * M + 1) Ξ := hp
        rw [radialAxialDomain_eq hpos] at hp'; exact hp'.1.ne'
      obtain ⟨hMh, hMmono⟩ := (mem_homogeneousMonogenicSubmodule _).1 hMm
      simp only [F]
      rw [ckRealize_ckExtension_polynomialPositionPower hMh hMmono s p]
      simp only [cliffordPolynomialRealize_polynomialPositionPower, mul_smul]
      exact radialAxialMul_mul_sum_eq _ _ c _ _ hx
    refine ⟨fun i => ?_, ?_⟩
    · exact (contDiffOn_smoothCKLaplacian_iterate_radialAxialMul hΞ' hpos hu' hv'
        (realize_smoothMonogenic_smoothEuler hMm).1 (realize_smoothMonogenic_smoothEuler hMm).2 i).congr
        fun p hp => by
          simp only [ckCoordinates]
          rw [smoothCKLaplacian_iterate_congr hΩ hEq i hp]
    · have h := smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul hΞ' hpos hMm hu' hv'
        c₁ c₂
      rw [show s + (k - s + M) = k + M by have := s.2; omega] at h
      exact h.congr_of_eqOn hΩ (smoothCKLaplacian_iterate_congr hΩ hEq _).symm
  · -- zero
    have h0 : F 0 = ckRealize (2 * M + 1) 0 := by funext p; simp [F]
    have hz : ∀ i, smoothCKLaplacian^[i] (F 0) = fun _ => 0 := fun i => by
      rw [h0, smoothCKLaplacian_iterate_ckRealize,
        Function.iterate_fixed
          (show ckLaplacian (0 : CKPolynomial (2 * M + 1)) = 0 by simp [ckLaplacian])]
      funext p; simp
    refine ⟨fun i => ?_, ?_⟩
    · rw [hz]
      exact (contDiff_const (c := (0 : EuclideanCliffordCoordinates (2 * M + 1)))).contDiffOn.congr
        fun p _ => by simp [ckCoordinates]
    · rw [hz]
      exact smoothCKMonogenicOnNhd_zero
  · -- sums
    intro Q₁ Q₂ h₁' h₂'
    have hF : F (Q₁ + Q₂) = fun p => F Q₁ p + F Q₂ p := by
      funext p; simp [F, mul_add]
    have hadd := smoothCKLaplacian_iterate_add_eqOn hΩ h₁'.1 h₂'.1
    refine ⟨fun i => ?_, ?_⟩
    · rw [hF]
      refine ((h₁'.1 i).add (h₂'.1 i)).congr fun p hp => ?_
      simp only [ckCoordinates]
      rw [hadd i hp, map_add]
    · rw [hF]
      exact (h₁'.2.add hΩ h₂'.2).congr_of_eqOn hΩ (hadd _).symm

end TheoremFive

end CliffordAnalysis
