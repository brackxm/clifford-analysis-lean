/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterHigherOrder
public import CliffordAnalysis.GeneralizedPower.TwoSidedAxial
public import ClassicalAnalysis.Calculus.InverseCoordinateExamples

/-!
# The Fueter transform `Ft[f(z), Pₖ(x)]`

[PS09, §3, pp. 4–7]. For odd `m`, `f = u + iv` holomorphic on an open `Ξ` of the upper half plane
and `Pₖ` a homogeneous monogenic polynomial of degree `k`,

`Ft[f(z), Pₖ(x)](x) = Δₓ^{k+(m−1)/2} [(u(x₀, r) + ω v(x₀, r)) Pₖ(x)]`   (`fueterTransform m k f P`)

on `Ω̃ = {x : (x₀, r) ∈ Ξ}`, `r = |x|`, `ω = x/r`. The library has Sommen's theorem (Ft is monogenic,
[PS10, Theorem 1]) and the closed form of [PQS06]; here:

* `smoothCKMonogenicOnNhd_fueterTransform` — Fueter's theorem;
* `fueterTransform_eqOn` — `Ft[f, Pₖ] = (2k + m − 1)!! (D_r(K){u} + ω D^r(K){v}) Pₖ`, `K = k + (m−1)/2`,
  and `fueterTransform_eqOn_sum` — the same through the complex derivatives of `f`,
  `D_r(K){u} = ∑_ν a_ν^{(K)} Re(iᵛ f⁽ᵛ⁾(x₀ + ir))/r^{2K−ν}` and
  `D^r(K){v} = ∑_ν a_{ν+1}^{(K+1)} Im(iᵛ f⁽ᵛ⁾(x₀ + ir))/r^{2K−ν}`;
* `fueterTransform_const_smul`, `fueterTransform_add` — `Ft` is real-linear (p. 7);
* `smoothCKRightDirac_fueterTransform_one` — for `k = 0`, `Ft[f, 1]` is two-sided monogenic
  (p. 7): it is a scalar plus a vector, fixed by the reversion;
* `smoothCKMonogenicOnNhd_radialAxialMul_iff` — the axial functions `(A + ωB) Pₖ` are monogenic if
  and only if `A`, `B` solve the Vekua-type system (3) (p. 5).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex Finset
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m k : ℕ}

/-- **The Fueter transform** `Ft[f(z), Pₖ(x)] = Δₓ^{k+(m−1)/2} [(u(x₀, r) + ω v(x₀, r)) Pₖ(x)]`,
`f = u + iv` [PS09, p. 5]. -/
def fueterTransform (m k : ℕ) (f : ℂ → ℂ) (P : CliffordPolynomial m) :
    ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m :=
  smoothCKLaplacian^[k + (m - 1) / 2]
    (radialAxialMul m (holPlaneRe f) (holPlaneIm f) (cliffordPolynomialRealize m P))

variable {Ξ : Set ℂ} {f g : ℂ → ℂ} {P : CliffordPolynomial m}

theorem pos_of_mem_planeToC_preimage (hΞpos : ∀ z ∈ Ξ, 0 < z.im) :
    ∀ t ∈ planeToC ⁻¹' Ξ, 0 < t 1 := fun t ht => by
  simpa [planeToC] using hΞpos _ ht

/-- **Fueter's theorem** [PS09, p. 5] ([Som00, Theorem 1]): for odd `m`, `Ft[f, Pₖ]` is monogenic
in `Ω̃`. -/
theorem smoothCKMonogenicOnNhd_fueterTransform (hm : Odd m) (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) (hf : DifferentiableOn ℂ f Ξ)
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    SmoothCKMonogenicOnNhd (fueterTransform m k f P) (radialAxialDomain m (planeToC ⁻¹' Ξ)) := by
  obtain ⟨M, rfl⟩ := hm
  rw [fueterTransform, show (2 * M + 1 - 1) / 2 = M by omega]
  exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul_holomorphic hΞ hΞpos hf hP

private theorem doubleFactorial_two_mul_eq (K : ℕ) :
    (((2 * K)‼ : ℕ) : ℝ) = lemmaTwoCoeff (2 * K) K := by
  rw [lemmaTwoCoeff_two_mul_self, Nat.doubleFactorial_two_mul]
  push_cast; ring

/-- **The closed form** [PS09, pp. 5–6] ([PQS06]): on `Ω̃`,
`Ft[f, Pₖ] = (2k + m − 1)!! (D_r(K){u} + ω D^r(K){v}) Pₖ`, `K = k + (m − 1)/2`. -/
theorem fueterTransform_eqOn (hm : Odd m) (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    (hf : DifferentiableOn ℂ f Ξ) (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    EqOn (fueterTransform m k f P)
      (radialAxialMul m
        (fun t => ((2 * k + m - 1)‼ : ℝ) * (invCoordDeriv 1)^[k + (m - 1) / 2] (holPlaneRe f) t)
        (fun t => ((2 * k + m - 1)‼ : ℝ) * (derivInvCoord 1)^[k + (m - 1) / 2] (holPlaneIm f) t)
        (cliffordPolynomialRealize m P)) (radialAxialDomain m (planeToC ⁻¹' Ξ)) := by
  obtain ⟨M, rfl⟩ := hm
  have hΞ' := isOpen_preimage_planeToC hΞ
  have e := smoothCKLaplacian_iterate_radialAxialMul_eqOn_of_cauchyRiemann (p := 0) hΞ'
    (pos_of_mem_planeToC_preimage hΞpos) hP
    (contDiffOn_holPlaneRe hΞ hf) (contDiffOn_holPlaneIm hΞ hf)
    (fun t ht => by simpa using (holPlane_cauchyRiemann hΞ hf ht).1)
    (fun t ht => by simpa using (holPlane_cauchyRiemann hΞ hf ht).2)
  rw [fueterTransform, show (2 * M + 1 - 1) / 2 = M by omega,
    show 2 * k + (2 * M + 1) - 1 = 2 * (k + M) by omega, doubleFactorial_two_mul_eq]
  simpa using e

/-- **The closed form through the derivatives of `f`**: on `Ω̃`, with `z = x₀ + ir`,
`Ft[f, Pₖ] = (2k + m − 1)!! (∑_ν a_ν^{(K)} Re(iᵛ f⁽ᵛ⁾(z))/r^{2K−ν}
+ ω ∑_ν a_{ν+1}^{(K+1)} Im(iᵛ f⁽ᵛ⁾(z))/r^{2K−ν}) Pₖ`. -/
theorem fueterTransform_eqOn_sum (hm : Odd m) (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    (hf : DifferentiableOn ℂ f Ξ) (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    EqOn (fueterTransform m k f P)
      (radialAxialMul m
        (fun t => ((2 * k + m - 1)‼ : ℝ) * ∑ ν ∈ range (k + (m - 1) / 2 + 1),
          invCoordDerivCoeff (k + (m - 1) / 2) ν *
            (I ^ ν * iteratedDeriv ν f (planeToC t)).re / t 1 ^ (2 * (k + (m - 1) / 2) - ν))
        (fun t => ((2 * k + m - 1)‼ : ℝ) * ∑ ν ∈ range (k + (m - 1) / 2 + 1),
          invCoordDerivCoeff (k + (m - 1) / 2 + 1) (ν + 1) *
            (I ^ ν * iteratedDeriv ν f (planeToC t)).im / t 1 ^ (2 * (k + (m - 1) / 2) - ν))
        (cliffordPolynomialRealize m P)) (radialAxialDomain m (planeToC ⁻¹' Ξ)) := by
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hj : ∀ t ∈ planeToC ⁻¹' Ξ, t 1 ≠ 0 := fun t ht => (pos_of_mem_planeToC_preimage hΞpos t ht).ne'
  refine (fueterTransform_eqOn hm hΞ hΞpos hf hP).trans (radialAxialMul_congr ?_ ?_ _)
  · intro t ht
    simp only
    rw [invCoordDeriv_iterate_eqOn_sum hΞ' hj (contDiffOn_holPlaneRe hΞ hf) _ ht]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [coordDeriv_one_iterate_holPlaneRe hΞ hf ν ht]
    rfl
  · intro t ht
    simp only
    rw [derivInvCoord_iterate_eqOn_sum hΞ' hj (contDiffOn_holPlaneIm hΞ hf) _ ht]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [coordDeriv_one_iterate_holPlaneIm hΞ hf ν ht]
    rfl

/-! ## Linearity -/

private theorem RealizesOn.eqOn_add {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {op : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)} {T : Module.End ℝ (smoothOnZero Ω)}
    (h : RealizesOn Ω op T) {u w : (Fin d → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) : EqOn (op (u + w)) (op u + op w) Ω := fun t ht => by
  have h1 := h (f := u + w) (F := smoothOnZeroOf u hu + smoothOnZeroOf w hw) fun s hs => by
    simp [← eqOn_smoothOnZeroOf u hu hs, ← eqOn_smoothOnZeroOf w hw hs]
  rw [h1 ht, map_add, Submodule.coe_add, Pi.add_apply, Pi.add_apply,
    (h (eqOn_smoothOnZeroOf u hu) ht), (h (eqOn_smoothOnZeroOf w hw) ht)]

private theorem radialAxialMul_add (u v u' v' : (Fin 2 → ℝ) → ℝ)
    (Q : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    radialAxialMul m (u + u') (v + v') Q = radialAxialMul m u v Q + radialAxialMul m u' v' Q := by
  funext p
  simp only [radialAxialMul, Pi.add_apply, add_smul, ← add_mul]
  congr 1
  abel

private theorem radialAxialMul_smul (c : ℝ) (u v : (Fin 2 → ℝ) → ℝ)
    (Q : EuclideanPoint m → EuclideanCliffordAlgebra m) (p : ℝ × EuclideanPoint m) :
    radialAxialMul m (c • u) (c • v) Q p = c • radialAxialMul m u v Q p := by
  simp only [radialAxialMul, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, mul_smul, ← smul_add,
    smul_mul_assoc]

/-- **`Ft[cf, Pₖ] = c Ft[f, Pₖ]`**, `c ∈ ℝ` [PS09, p. 7], on `Ω̃`. -/
theorem fueterTransform_const_smul (hm : Odd m) (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    (hf : DifferentiableOn ℂ f Ξ) (hP : P ∈ homogeneousMonogenicSubmodule m k) (c : ℝ) :
    EqOn (fueterTransform m k (fun z => c * f z) P) (c • fueterTransform m k f P)
      (radialAxialDomain m (planeToC ⁻¹' Ξ)) := by
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hj : ∀ t ∈ planeToC ⁻¹' Ξ, t 1 ≠ 0 := fun t ht => (pos_of_mem_planeToC_preimage hΞpos t ht).ne'
  have hcf : DifferentiableOn ℂ (fun z => c * f z) Ξ := hf.const_mul _
  have hre : holPlaneRe (fun z => (c : ℂ) * f z) = c • holPlaneRe f := by
    funext t; simp [holPlaneRe]
  have him : holPlaneIm (fun z => (c : ℂ) * f z) = c • holPlaneIm f := by
    funext t; simp [holPlaneIm]
  intro p hp
  rw [fueterTransform_eqOn hm hΞ hΞpos hcf hP hp, Pi.smul_apply,
    fueterTransform_eqOn hm hΞ hΞpos hf hP hp, ← radialAxialMul_smul]
  refine radialAxialMul_congr (Ξ := planeToC ⁻¹' Ξ) (fun t ht => ?_) (fun t ht => ?_) _ hp
  · simp only [Pi.smul_apply, smul_eq_mul, hre]
    rw [((realizesOn_invCoordDeriv hΞ' hj).iterate _).eqOn_const_smul c
      (contDiffOn_holPlaneRe hΞ hf) ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, him]
    rw [((realizesOn_derivInvCoord hΞ' hj).iterate _).eqOn_const_smul c
      (contDiffOn_holPlaneIm hΞ hf) ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- **`Ft[f + g, Pₖ] = Ft[f, Pₖ] + Ft[g, Pₖ]`** [PS09, p. 7], on `Ω̃`. -/
theorem fueterTransform_add (hm : Odd m) (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    (hf : DifferentiableOn ℂ f Ξ) (hg : DifferentiableOn ℂ g Ξ)
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    EqOn (fueterTransform m k (fun z => f z + g z) P)
      (fueterTransform m k f P + fueterTransform m k g P)
      (radialAxialDomain m (planeToC ⁻¹' Ξ)) := by
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hj : ∀ t ∈ planeToC ⁻¹' Ξ, t 1 ≠ 0 := fun t ht => (pos_of_mem_planeToC_preimage hΞpos t ht).ne'
  have hfg : DifferentiableOn ℂ (fun z => f z + g z) Ξ := hf.add hg
  have hre : holPlaneRe (fun z => f z + g z) = holPlaneRe f + holPlaneRe g := by
    funext t; simp [holPlaneRe]
  have him : holPlaneIm (fun z => f z + g z) = holPlaneIm f + holPlaneIm g := by
    funext t; simp [holPlaneIm]
  intro p hp
  rw [fueterTransform_eqOn hm hΞ hΞpos hfg hP hp, Pi.add_apply,
    fueterTransform_eqOn hm hΞ hΞpos hf hP hp, fueterTransform_eqOn hm hΞ hΞpos hg hP hp,
    ← Pi.add_apply (radialAxialMul m _ _ _), ← radialAxialMul_add]
  refine radialAxialMul_congr (Ξ := planeToC ⁻¹' Ξ) (fun t ht => ?_) (fun t ht => ?_) _ hp
  · simp only [Pi.add_apply, hre]
    rw [RealizesOn.eqOn_add ((realizesOn_invCoordDeriv hΞ' hj).iterate _)
      (contDiffOn_holPlaneRe hΞ hf) (contDiffOn_holPlaneRe hΞ hg) ht, Pi.add_apply]
    ring
  · simp only [Pi.add_apply, him]
    rw [RealizesOn.eqOn_add ((realizesOn_derivInvCoord hΞ' hj).iterate _)
      (contDiffOn_holPlaneIm hΞ hf) (contDiffOn_holPlaneIm hΞ hg) ht, Pi.add_apply]
    ring

/-! ## `k = 0`: two-sided monogenic functions -/

private theorem reverse_radialAxialMul_one (u v : (Fin 2 → ℝ) → ℝ) (p : ℝ × EuclideanPoint m) :
    CliffordAlgebra.reverse (radialAxialMul m u v (fun _ => 1) p) = radialAxialMul m u v (fun _ => 1) p := by
  simp [radialAxialMul, CliffordAlgebra.reverse_ι]

/-- **For `k = 0`, Fueter's theorem gives two-sided monogenic functions** [PS09, p. 7]:
`Ft[f, 1] ∂ₓ = 0` in `Ω̃` (and `∂ₓ Ft[f, 1] = 0`, `smoothCKMonogenicOnNhd_fueterTransform`). -/
theorem smoothCKRightDirac_fueterTransform_one (hm : Odd m) (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) (hf : DifferentiableOn ℂ f Ξ) {p : ℝ × EuclideanPoint m}
    (hp : p ∈ radialAxialDomain m (planeToC ⁻¹' Ξ)) :
    smoothCKRightDirac (fueterTransform m 0 f 1) p = 0 := by
  have hΩ := isOpen_radialAxialDomain (m := m) (isOpen_preimage_planeToC hΞ)
    (pos_of_mem_planeToC_preimage hΞpos)
  have hmono := smoothCKMonogenicOnNhd_fueterTransform hm hΞ hΞpos hf
    one_mem_homogeneousMonogenicSubmodule
  set F := fueterTransform m 0 f ((1 : CliffordPolynomial m))
  have hrev : ∀ q ∈ radialAxialDomain m (planeToC ⁻¹' Ξ), CliffordAlgebra.reverse (F q) = F q := by
    intro q hq
    change CliffordAlgebra.reverse (fueterTransform m 0 f 1 q) = fueterTransform m 0 f 1 q
    rw [fueterTransform_eqOn hm hΞ hΞpos hf one_mem_homogeneousMonogenicSubmodule hq]
    have : cliffordPolynomialRealize m ((1 : CliffordPolynomial m)) =
        fun _ => 1 := funext cliffordPolynomialRealize_ofClifford_one
    rw [this]
    exact reverse_radialAxialMul_one _ _ q
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun x => F (p.1, x)) p.2 := by
    have hc := ((hmono p hp).1.differentiableAt (by simp))
    have hl : DifferentiableAt ℝ (fun x : EuclideanPoint m => ((p.1, x) : ℝ × EuclideanPoint m)) p.2 :=
      (differentiableAt_const _).prodMk differentiableAt_id
    exact hc.comp (f := fun x : EuclideanPoint m => ((p.1, x) : ℝ × EuclideanPoint m)) p.2 hl
  rw [smoothCKRightDirac_eq_reverse_smoothCKDirac hd,
    smoothCKDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) hrev),
    (hmono p hp).2, map_zero]

/-! ## The Vekua-type system -/

/-- **[PS09, (3)], p. 5**: for `Pₖ ≠ 0` homogeneous monogenic of degree `k`, `m ≥ 1`, and `A`, `B`
smooth on an open `Ξ` of the half plane `r > 0`, `(A(x₀, r) + ω B(x₀, r)) Pₖ(x)` is monogenic in
`Ω̃` if and only if `∂ₓ₀A − ∂ᵣB = ((2k + m − 1)/r) B` and `∂ₓ₀B + ∂ᵣA = 0` on `Ξ`. -/
theorem smoothCKMonogenicOnNhd_radialAxialMul_iff (hm : 1 ≤ m) {Ξ : Set (Fin 2 → ℝ)}
    (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1) (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (hP0 : P ≠ 0) {A B : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ ∞ A Ξ) (hB : ContDiffOn ℝ ∞ B Ξ) :
    SmoothCKMonogenicOnNhd (radialAxialMul m A B (cliffordPolynomialRealize m P))
        (radialAxialDomain m Ξ) ↔
      ∀ t ∈ Ξ, coordDeriv 0 A t - coordDeriv 1 B t = (2 * k + m - 1) / t 1 * B t ∧
        coordDeriv 0 B t + coordDeriv 1 A t = 0 := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  refine ⟨fun h => vekua_of_smoothCKDirac_radialAxialMul_eq_zero hm hΞ hpos hQ
      (fun s x => cliffordPolynomialRealize_smul_of_mem_homogeneous
        ((mem_homogeneousMonogenicSubmodule _).1 hP).1 s x) ?_ (hA.of_le (by simp))
      (hB.of_le (by simp)) fun p hp => (h p hp).2, fun h => ?_⟩
  · intro h0
    exact hP0 (cliffordPolynomialRealize_injective m (h0.trans (map_zero _).symm))
  · refine smoothCKMonogenicOnNhd_radialAxialMul hΞ hpos hA hB (fun t ht => ?_)
      (fun t ht => (h t ht).2) hQ hE
    rw [(h t ht).1]
    ring

end CliffordAnalysis
