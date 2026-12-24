/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.BiaxialFueter
public import CliffordAnalysis.Hardy.HelmholtzBessel
public import CliffordAnalysis.AnalyticFunctional.DualFischer

/-!
# Fueter's theorem in biaxially symmetric domains with homogeneous factors

[PSS17, §3]: for `p`, `q` odd, `w = u + iv` antiholomorphic on an open `Ξ` of the quadrant and
`Hₖ`, `Hℓ` homogeneous polynomials of degrees `k`, `ℓ` in `ℝᵖ`, `ℝ^q` (not necessarily monogenic),
`Ft^±_{p,q}[w, Hₖ, Hℓ] = Δ^{k+ℓ+(m−2)/2} [(u + ωνv) Hₖ Hℓ]`, resp. `Δ^{k+ℓ+(m−2)/2}
[(ωu + νv) Hₖ Hℓ]`, is monogenic in `Ω = {(x, y) : (|x|, |y|) ∈ Ξ}`
(`smoothMonogenicOnNhd_biaxialFueter_homogeneous`, [PSS17, Theorem 5]).

The proof is the paper's. The Fischer decomposition `Hₖ = ∑ xⁿ¹ P_{k−n₁}`, `Hℓ = ∑ yⁿ² P_{ℓ−n₂}`
splits `Ft^±` into the terms `Δ^N [(u + ωνv) xⁿ¹ P y^{n₂} Q]`. Moving `y^{n₂}` past `P` turns `P`
into `P̂^{n₂}` (`P̂` the grade involution, `P = P⁺ + P⁻` of [PSS17, Remark 1]), and
`(u + ωνv) ω^{n₁} ν^{n₂}` is `(U + ωνV)` or `(ωU + νV)` for `U + iV = w h`, `h = c t₁^{n₁} t₂^{n₂}`,
`c ∈ {±1, ±i}` (the `h^±` of the paper): `a + ωνb ↦ a + ib` is multiplicative. As `∂_z w = 0` and
`h` is a polynomial of degree `n₁ + n₂`, `w h` solves `∂_z Δ₂^{n₁+n₂} (w h) = 0` (2), and
[PSS17, Theorem 3] applies with `μ = n₁ + n₂`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Finite sums -/

section Sums

variable {n : ℕ} {Ω : Set (EuclideanPoint n)} {ι : Type*}
  {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}

private theorem cliffordSmoothOn_finset_sum (s : Finset ι)
    (hF : ∀ i ∈ s, CliffordSmoothOn (F i) Ω) :
    CliffordSmoothOn (fun X => ∑ i ∈ s, F i X) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cliffordSmoothOn_const (0 : EuclideanCliffordAlgebra n) Ω
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem smoothLaplacian_finset_sum_apply (hΩ : IsOpen Ω) (s : Finset ι)
    (hF : ∀ i ∈ s, CliffordSmoothOn (F i) Ω) {X : EuclideanPoint n} (hX : X ∈ Ω) :
    smoothLaplacian (fun Y => ∑ i ∈ s, F i Y) X = ∑ i ∈ s, smoothLaplacian (F i) X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have : (fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) =
        fun Y => (0 : ℝ) • (0 : EuclideanCliffordAlgebra n) + (0 : ℝ) • 0 := by
      funext Y; simp
    rw [this, smoothLaplacian_add_smul_apply_of_contDiffOn hΩ (f := fun _ => 0) (g := fun _ => 0)
      (cliffordSmoothOn_const 0 Ω |>.cliffordContDiffOn 2)
      (cliffordSmoothOn_const 0 Ω |>.cliffordContDiffOn 2) 0 0 hX]
    simp
  | insert a s ha ih =>
    have hs : CliffordSmoothOn (fun X => ∑ i ∈ s, F i X) Ω :=
      cliffordSmoothOn_finset_sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have e : (fun Y => ∑ i ∈ insert a s, F i Y) =
        fun Y => (1 : ℝ) • F a Y + (1 : ℝ) • ∑ i ∈ s, F i Y := by
      funext Y; simp [Finset.sum_insert ha]
    rw [e, smoothLaplacian_add_smul_apply_of_contDiffOn hΩ
      ((hF a (Finset.mem_insert_self a s)).cliffordContDiffOn 2) (hs.cliffordContDiffOn 2) 1 1 hX,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha, one_smul, one_smul]

private theorem smoothLaplacian_iterate_finset_sum_eqOn (hΩ : IsOpen Ω) (s : Finset ι)
    (hF : ∀ i ∈ s, CliffordSmoothOn (F i) Ω) (N : ℕ) :
    EqOn (smoothLaplacian^[N] (fun Y => ∑ i ∈ s, F i Y))
      (fun Y => ∑ i ∈ s, smoothLaplacian^[N] (F i) Y) Ω := by
  induction N with
  | zero => exact fun _ _ => rfl
  | succ N ih =>
    intro X hX
    rw [Function.iterate_succ_apply', smoothLaplacian_eqOn_of_eqOn hΩ ih hX,
      smoothLaplacian_finset_sum_apply hΩ s
        (fun i hi => (hF i hi).smoothLaplacian_iterate hΩ N) hX]
    simp only [Function.iterate_succ_apply']

private theorem smoothMonogenicOnNhd_finset_sum (hΩ : IsOpen Ω) (s : Finset ι)
    (hF : ∀ i ∈ s, SmoothMonogenicOnNhd (F i) Ω) :
    SmoothMonogenicOnNhd (fun X => ∑ i ∈ s, F i X) Ω := by
  classical
  have hF' := fun i hi => (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 (hF i hi)
  rw [smoothMonogenicOnNhd_iff_of_isOpen hΩ]
  refine ⟨cliffordSmoothOn_finset_sum s fun i hi => (hF' i hi).1, fun X hX => ?_⟩
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun (smoothDirac_zero (n := n)) X
  | insert a s ha ih =>
    have ha' := hF' a (Finset.mem_insert_self a s)
    have hs : CliffordSmoothOn (fun X => ∑ i ∈ s, F i X) Ω :=
      cliffordSmoothOn_finset_sum s fun i hi => (hF' i (Finset.mem_insert_of_mem hi)).1
    simp only [Finset.sum_insert ha]
    rw [smoothDirac_add_apply ((ha'.1.contDiffAt (hΩ.mem_nhds hX)).differentiableAt (by simp))
      ((hs.contDiffAt (hΩ.mem_nhds hX)).differentiableAt (by simp)), ha'.2 hX,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
        (fun i hi => hF' i (Finset.mem_insert_of_mem hi))]
    simp

end Sums

/-! ## [PSS17, Remark 1] and the Fischer decomposition of `Hₖ(x) Hℓ(y)` -/

section Remark1

variable {n : ℕ}

/-- **[PSS17, Remark 1]**, the decomposition: `Q = Q⁺ + Q⁻` with `Q⁺ = (Q + Q̂)/2` even-valued
and `Q⁻ = (Q − Q̂)/2` odd-valued, and this decomposition is unique. -/
theorem evenPart_oddPart_unique (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    (∀ y, evenPart Q y + oddPart Q y = Q y) ∧
      (∀ y, CliffordAlgebra.involute (evenPart Q y) = evenPart Q y) ∧
      (∀ y, CliffordAlgebra.involute (oddPart Q y) = -oddPart Q y) ∧
      ∀ E O : EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ y, CliffordAlgebra.involute (E y) = E y) →
        (∀ y, CliffordAlgebra.involute (O y) = -O y) → (∀ y, E y + O y = Q y) →
        E = evenPart Q ∧ O = oddPart Q := by
  refine ⟨evenPart_add_oddPart Q, fun y => ?_, fun y => ?_, fun E O hE hO h => ?_⟩
  · simp only [evenPart, map_smul, map_add, CliffordAlgebra.involute_involute, add_comm]
  · simp only [oddPart, map_smul, map_sub, CliffordAlgebra.involute_involute, ← smul_neg,
      neg_sub]
  · refine ⟨funext fun y => ?_, funext fun y => ?_⟩
    · rw [evenPart, ← h y, map_add, hE, hO]
      module
    · rw [oddPart, ← h y, map_add, hE, hO]
      module

/-- **[PSS17, Remark 1]**, monogenicity: a smooth `Q` is monogenic iff `Q⁺` and `Q⁻` are. -/
theorem smoothMonogenic_iff_evenPart_oddPart
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : CliffordSmooth Q) :
    SmoothMonogenic Q ↔ SmoothMonogenic (evenPart Q) ∧ SmoothMonogenic (oddPart Q) := by
  refine ⟨fun h => ⟨smoothMonogenic_evenPart h, smoothMonogenic_oddPart h⟩, fun ⟨hE, hO⟩ => ?_⟩
  have e : Q = fun y => evenPart Q y + oddPart Q y :=
    funext fun y => (evenPart_add_oddPart Q y).symm
  refine ⟨hQ, funext fun y => ?_⟩
  rw [e, smoothDirac_add_apply (hE.1.differentiable (by simp) y) (hO.1.differentiable (by simp) y),
    congrFun hE.2 y, congrFun hO.2 y]
  simp

end Remark1

section Fischer

variable {p q : ℕ}

/-- **[PSS17, proof of Theorem 5]**: `Hₖ(x) Hℓ(y) = ∑_{n₁ ≤ k} ∑_{n₂ ≤ ℓ} x^{n₁} P_{k−n₁}(x)
y^{n₂} P_{ℓ−n₂}(y)` with `P_{k−n₁}`, `P_{ℓ−n₂}` homogeneous monogenic, by the Fischer
decomposition of each factor. -/
theorem exists_fischer_mul (hp : 0 < p) (hq : 0 < q) {k ℓ : ℕ} {Hk : CliffordPolynomial p}
    (hHk : Hk ∈ homogeneousCliffordSubmodule p k) {Hl : CliffordPolynomial q}
    (hHl : Hl ∈ homogeneousCliffordSubmodule q ℓ) :
    ∃ Nk : ℕ → CliffordPolynomial p, ∃ Nl : ℕ → CliffordPolynomial q,
      (∀ n, Nk n ∈ homogeneousMonogenicSubmodule p (k - n)) ∧
      (∀ n, Nl n ∈ homogeneousMonogenicSubmodule q (ℓ - n)) ∧
      ∀ X : EuclideanPoint (p + q),
        firstBlockHom p q (cliffordPolynomialRealize p Hk (firstBlockPart q X)) *
          secondBlockHom p q (cliffordPolynomialRealize q Hl (secondBlockPart p X)) =
        ∑ n₁ ∈ Finset.range (k + 1), ∑ n₂ ∈ Finset.range (ℓ + 1),
          firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X) ^ n₁ *
              cliffordPolynomialRealize p (Nk n₁) (firstBlockPart q X)) *
            secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X) ^ n₂ *
              cliffordPolynomialRealize q (Nl n₂) (secondBlockPart p X)) := by
  obtain ⟨Nk, hNk, rfl⟩ := exists_fischerComponents hp hHk
  obtain ⟨Nl, hNl, rfl⟩ := exists_fischerComponents hq hHl
  refine ⟨Nk, Nl, hNk, hNl, fun X => ?_⟩
  simp only [map_sum, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum,
    cliffordPolynomialRealize_polynomialPositionPower]
  exact Finset.sum_comm

/-- **[PSS17, proof of Theorem 5]**: for `P` with values in the even subalgebra,
`x^{n₁} P(x) y^{n₂} Q(y) = x^{n₁} y^{n₂} P(x) Q(y)`. -/
theorem firstBlockHom_mul_secondBlockHom_of_involute_eq {a : EuclideanCliffordAlgebra p}
    (ha : CliffordAlgebra.involute a = a) (x : EuclideanPoint p) (y : EuclideanPoint q)
    (b : EuclideanCliffordAlgebra q) (n₁ n₂ : ℕ) :
    firstBlockHom p q (CliffordAlgebra.ι _ x ^ n₁ * a) *
        secondBlockHom p q (CliffordAlgebra.ι _ y ^ n₂ * b) =
      firstBlockHom p q (CliffordAlgebra.ι _ x ^ n₁) *
        secondBlockHom p q (CliffordAlgebra.ι _ y ^ n₂) * firstBlockHom p q a *
          secondBlockHom p q b := by
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (firstBlockHom p q a),
    ← secondBlockHom_mul_firstBlockHom_of_involute_eq ha, mul_assoc, mul_assoc, mul_assoc]

end Fischer

/-! ## The initial functions `w h` -/

section Terms

variable {Ξc : Set ℂ} {w : ℂ → ℂ}

/-- `Re (w(t₁ + it₂) c t₁^{n₁} t₂^{n₂})`. -/
def biaxialTermRe (w : ℂ → ℂ) (c : ℂ) (n₁ n₂ : ℕ) (t : Fin 2 → ℝ) : ℝ :=
  (w (planeToC t) * c * ((t 0 : ℂ) ^ n₁ * (t 1 : ℂ) ^ n₂)).re

/-- `Im (w(t₁ + it₂) c t₁^{n₁} t₂^{n₂})`. -/
def biaxialTermIm (w : ℂ → ℂ) (c : ℂ) (n₁ n₂ : ℕ) (t : Fin 2 → ℝ) : ℝ :=
  (w (planeToC t) * c * ((t 0 : ℂ) ^ n₁ * (t 1 : ℂ) ^ n₂)).im

/-- `w h` as the conjugate of `w̄ g`, `g = ε t₁^{n₁} (it₂)^{n₂}` of [PS10, Theorem 5]. -/
private theorem planePolyFactor_mul_eq (ε : ℝ) (n₁ n₂ : ℕ) (t : Fin 2 → ℝ) :
    planePolyFactor (fun j => if j = n₁ then ε else 0) (n₁ + n₂) t *
        ((holPlaneRe (fun z => starRingEnd ℂ (w z)) t : ℂ) +
          (holPlaneIm (fun z => starRingEnd ℂ (w z)) t : ℂ) * I) =
      starRingEnd ℂ (w (planeToC t) * ((ε : ℂ) * (-I) ^ n₂) *
        ((t 0 : ℂ) ^ n₁ * (t 1 : ℂ) ^ n₂)) := by
  rw [holPlaneRe, holPlaneIm, Complex.re_add_im, planePolyFactor,
    Finset.sum_eq_single n₁ (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
  simp only [↓reduceIte, Nat.add_sub_cancel_left, map_mul, map_pow, map_neg,
    Complex.conj_ofReal, Complex.conj_I, neg_neg]
  ring

/-- **[PSS17, proof of Theorem 5]**: for `w` antiholomorphic on `Ξ` and `h = ε (−i)^{n₂} t₁^{n₁}
t₂^{n₂}`, `w h = U + iV` is smooth and solves `∂_z Δ₂^{n₁+n₂} (U + iV) = 0` (2):
`∂_z^{n₁+n₂+1} h = 0` and `∂_z w = 0`. -/
theorem antiCauchyRiemann_biaxialTerm (hΞ : IsOpen Ξc)
    (hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ (w z)) Ξc) (ε : ℝ) (n₁ n₂ : ℕ) :
    ContDiffOn ℝ ∞ (biaxialTermRe w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂) (planeToC ⁻¹' Ξc) ∧
      ContDiffOn ℝ ∞ (biaxialTermIm w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂) (planeToC ⁻¹' Ξc) ∧
      (∀ s ∈ planeToC ⁻¹' Ξc,
        coordDeriv 0 (planarLaplacian^[n₁ + n₂] (biaxialTermRe w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂)) s +
          coordDeriv 1 (planarLaplacian^[n₁ + n₂]
            (biaxialTermIm w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂)) s = 0) ∧
      ∀ s ∈ planeToC ⁻¹' Ξc,
        coordDeriv 0 (planarLaplacian^[n₁ + n₂] (biaxialTermIm w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂)) s -
          coordDeriv 1 (planarLaplacian^[n₁ + n₂]
            (biaxialTermRe w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂)) s = 0 := by
  set f : ℂ → ℂ := fun z => starRingEnd ℂ (w z)
  have hΞ' := isOpen_preimage_planeToC hΞ
  set c' : ℕ → ℝ := fun j => if j = n₁ then ε else 0
  obtain ⟨hR, hI, cr₁, cr₂⟩ := cauchyRiemann_planarLaplacian_iterate_planeMul hΞ'
    (contDiffOn_holPlaneRe hΞ hw) (contDiffOn_holPlaneIm hΞ hw)
    (fun t ht => (holPlane_cauchyRiemann hΞ hw ht).1)
    (fun t ht => (holPlane_cauchyRiemann hΞ hw ht).2) c' (n₁ + n₂)
  have eR : biaxialTermRe w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂ =
      planeMulRe (planePolyFactor c' (n₁ + n₂)) (holPlaneRe f) (holPlaneIm f) := by
    funext t
    rw [planeMulRe, planePolyFactor_mul_eq, Complex.conj_re]; rfl
  have eI : biaxialTermIm w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂ =
      fun t => -planeMulIm (planePolyFactor c' (n₁ + n₂)) (holPlaneRe f) (holPlaneIm f) t := by
    funext t
    rw [planeMulIm, planePolyFactor_mul_eq, Complex.conj_im, neg_neg]; rfl
  have hneg : EqOn (planarLaplacian^[n₁ + n₂] (biaxialTermIm w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂))
      (fun t => -planarLaplacian^[n₁ + n₂]
        (planeMulIm (planePolyFactor c' (n₁ + n₂)) (holPlaneRe f) (holPlaneIm f)) t)
      (planeToC ⁻¹' Ξc) := by
    intro t ht
    have := ((realizesOn_planarLaplacian hΞ').iterate (n₁ + n₂)).eqOn_const_smul (-1) hI ht
    rw [eI]
    simpa [show (fun t => -planeMulIm (planePolyFactor c' (n₁ + n₂)) (holPlaneRe f)
      (holPlaneIm f) t) = (-1 : ℝ) • planeMulIm (planePolyFactor c' (n₁ + n₂)) (holPlaneRe f)
        (holPlaneIm f) by funext t; simp] using this
  have dneg : ∀ (j : Fin 2) t, t ∈ planeToC ⁻¹' Ξc →
      coordDeriv j (planarLaplacian^[n₁ + n₂] (biaxialTermIm w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂)) t =
        -coordDeriv j (planarLaplacian^[n₁ + n₂]
          (planeMulIm (planePolyFactor c' (n₁ + n₂)) (holPlaneRe f) (holPlaneIm f))) t :=
    fun j t ht => by rw [coordDeriv_congr hΞ' j hneg ht]; simp [coordDeriv]
  refine ⟨eR ▸ hR, eI ▸ hI.neg, fun t ht => ?_, fun t ht => ?_⟩
  · rw [dneg 1 t ht, eR]; linarith [cr₁ t ht]
  · rw [dneg 0 t ht, eR]; linarith [cr₂ t ht]

end Terms


/-! ## `a + ωνb ↦ a + ib` -/

section Complex

variable {p q : ℕ}

/-- `Re z + ων Im z`. -/
private def cEven (X : EuclideanPoint (p + q)) (z : ℂ) : EuclideanCliffordAlgebra (p + q) :=
  z.re • 1 + z.im • (firstBlockUnit q X * secondBlockUnit p X)

/-- `ω Re z + ν Im z`. -/
private def cOdd (X : EuclideanPoint (p + q)) (z : ℂ) : EuclideanCliffordAlgebra (p + q) :=
  z.re • firstBlockUnit q X + z.im • secondBlockUnit p X

/-- `ω^{m₁} ν^{m₂} = (−1)^{⌊m₁/2⌋} i^{m₂}`, read in `1, ων` or in `ω, ν`. -/
def biaxialPowCoeff (m₁ m₂ : ℕ) : ℂ := (-1 : ℂ) ^ (m₁ / 2) * I ^ m₂

/-- `c(m₁, m₂) = ε (−i)^{m₂}` with `ε = (−1)^{⌊m₁/2⌋ + m₂}` real. -/
private theorem biaxialPowCoeff_eq (m₁ m₂ : ℕ) :
    biaxialPowCoeff m₁ m₂ = (((-1 : ℝ) ^ (m₁ / 2 + m₂) : ℝ) : ℂ) * (-I) ^ m₂ := by
  rw [biaxialPowCoeff, neg_pow I]
  push_cast
  rw [pow_add]
  have h : ((-1 : ℂ) ^ m₂) * (-1) ^ m₂ = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-((-1 : ℂ) ^ (m₁ / 2) * I ^ m₂)) * h

private theorem cEven_smul (X : EuclideanPoint (p + q)) (t : ℝ) (z : ℂ) :
    cEven X (z * t) = t • cEven X z := by
  simp only [cEven, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add, smul_add, smul_smul]
  congr 1 <;> rw [mul_comm]

private theorem cOdd_smul (X : EuclideanPoint (p + q)) (t : ℝ) (z : ℂ) :
    cOdd X (z * t) = t • cOdd X z := by
  simp only [cOdd, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add, smul_add, smul_smul]
  congr 1 <;> rw [mul_comm]

variable {X : EuclideanPoint (p + q)} (hx : 0 < euclideanNormSq (firstBlockPart q X))
  (hy : 0 < euclideanNormSq (secondBlockPart p X))
include hx hy

/-- The four products `(a + ωνb) ω`, `(a + ωνb) ν`, `(ωa + νb) ω`, `(ωa + νb) ν`. -/
private theorem cEven_cOdd_mul :
    (∀ z, cEven X z * firstBlockUnit q X = cOdd X z) ∧
      (∀ z, cOdd X z * firstBlockUnit q X = cEven X (-z)) ∧
      (∀ z, cEven X z * secondBlockUnit p X = cOdd X (z * I)) ∧
      ∀ z, cOdd X z * secondBlockUnit p X = cEven X (z * I) := by
  have haa : firstBlockUnit q X * firstBlockUnit q X = -1 := firstBlockUnit_mul_self hx.ne'
  have hbb : secondBlockUnit p X * secondBlockUnit p X = -1 := secondBlockUnit_mul_self hy.ne'
  have hab : firstBlockUnit q X * secondBlockUnit p X =
      -(secondBlockUnit p X * firstBlockUnit q X) := firstBlockUnit_mul_secondBlockUnit X
  have h1 : firstBlockUnit q X * secondBlockUnit p X * firstBlockUnit q X =
      secondBlockUnit p X := by
    rw [hab, neg_mul, mul_assoc, haa, mul_neg, mul_one, neg_neg]
  have h2 : firstBlockUnit q X * secondBlockUnit p X * secondBlockUnit p X =
      -firstBlockUnit q X := by rw [mul_assoc, hbb, mul_neg, mul_one]
  have h3 : secondBlockUnit p X * firstBlockUnit q X =
      -(firstBlockUnit q X * secondBlockUnit p X) := by rw [hab, neg_neg]
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩ <;>
    simp only [cEven, cOdd, add_mul, smul_mul_assoc, one_mul, h1, h2, h3, haa, hbb,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_sub, add_zero] <;>
    module

/-- `(a + ωνb) ω^{2i} = (−1)^i (a + ωνb)` and `(a + ωνb) ω^{2i+1} = (−1)^i (ωa + νb)`. -/
private theorem cEven_mul_firstBlockUnit_pow (z : ℂ) (i : ℕ) :
    cEven X z * firstBlockUnit q X ^ (2 * i) = cEven X (z * (-1) ^ i) ∧
      cEven X z * firstBlockUnit q X ^ (2 * i + 1) = cOdd X (z * (-1) ^ i) := by
  obtain ⟨e1, e2, -, -⟩ := cEven_cOdd_mul hx hy
  have h : cEven X z * firstBlockUnit q X ^ (2 * i) = cEven X (z * (-1) ^ i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc,
        ih, e1, e2, pow_succ]
      congr 1; ring
  exact ⟨h, by rw [pow_succ, ← mul_assoc, h, e1]⟩

/-- `(a + ωνb) ν^m` and `(ωa + νb) ν^m`: `ν` multiplies by `i` and swaps the two forms. -/
private theorem mul_secondBlockUnit_pow (z : ℂ) (m : ℕ) :
    cEven X z * secondBlockUnit p X ^ m =
        (if Even m then cEven X (z * I ^ m) else cOdd X (z * I ^ m)) ∧
      cOdd X z * secondBlockUnit p X ^ m =
        (if Even m then cOdd X (z * I ^ m) else cEven X (z * I ^ m)) := by
  obtain ⟨-, -, e3, e4⟩ := cEven_cOdd_mul hx hy
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc, e3, e4, (ih _).1, (ih _).2]
    by_cases hm : Even m
    · simp [hm, Nat.even_add_one, mul_assoc, ← pow_succ']
    · simp [hm, Nat.even_add_one, mul_assoc, ← pow_succ']

/-- **`(a + ωνb) ω^{m₁} ν^{m₂}`** is `(a' + ωνb')` for `m₁ + m₂` even and `(ωa' + νb')` for
`m₁ + m₂` odd, `a' + ib' = (a + ib) (−1)^{⌊m₁/2⌋} i^{m₂}`. -/
private theorem cEven_mul_pow (z : ℂ) (m₁ m₂ : ℕ) :
    cEven X z * (firstBlockUnit q X ^ m₁ * secondBlockUnit p X ^ m₂) =
      if Even (m₁ + m₂) then cEven X (z * biaxialPowCoeff m₁ m₂)
      else cOdd X (z * biaxialPowCoeff m₁ m₂) := by
  rw [← mul_assoc]
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m₁
  · rw [(cEven_mul_firstBlockUnit_pow hx hy z i).1, (mul_secondBlockUnit_pow hx hy _ m₂).1,
      biaxialPowCoeff, show 2 * i / 2 = i by omega, mul_assoc]
    by_cases hm : Even m₂ <;> simp [hm, Nat.even_add]
  · rw [(cEven_mul_firstBlockUnit_pow hx hy z i).2, (mul_secondBlockUnit_pow hx hy _ m₂).2,
      biaxialPowCoeff, show (2 * i + 1) / 2 = i by omega, mul_assoc]
    by_cases hm : Even m₂ <;> simp [hm, Nat.even_add]

/-- **`(ωa + νb) ω^{m₁} ν^{m₂} = (a + ωνb) ω^{m₁+1} ν^{m₂}`**. -/
private theorem cOdd_mul_pow (z : ℂ) (m₁ m₂ : ℕ) :
    cOdd X z * (firstBlockUnit q X ^ m₁ * secondBlockUnit p X ^ m₂) =
      if Even (m₁ + 1 + m₂) then cEven X (z * biaxialPowCoeff (m₁ + 1) m₂)
      else cOdd X (z * biaxialPowCoeff (m₁ + 1) m₂) := by
  obtain ⟨e1, -, -, -⟩ := cEven_cOdd_mul hx hy
  rw [← e1, mul_assoc, ← mul_assoc (firstBlockUnit q X), ← pow_succ', cEven_mul_pow hx hy]

end Complex

/-! ## [PSS17, Theorem 5] -/

section Theorem5

variable {p q : ℕ}

/-- `a νⁿ = νⁿ âⁿ`, `â` the grade involution. -/
private theorem firstBlockHom_mul_secondBlockUnit_pow (a : EuclideanCliffordAlgebra p)
    (X : EuclideanPoint (p + q)) (n : ℕ) :
    firstBlockHom p q a * secondBlockUnit p X ^ n =
      secondBlockUnit p X ^ n * firstBlockHom p q (CliffordAlgebra.involute^[n] a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h1 : firstBlockHom p q a * secondBlockUnit p X =
        secondBlockUnit p X * firstBlockHom p q (CliffordAlgebra.involute a) := by
      rw [secondBlockUnit_mul_firstBlockHom, CliffordAlgebra.involute_involute]
    rw [pow_succ', ← mul_assoc, h1, mul_assoc, ih, ← mul_assoc, ← pow_succ',
      Function.iterate_succ_apply]

private theorem realize_involuteCoeff_iterate (P : CliffordPolynomial p) (n : ℕ)
    (x : EuclideanPoint p) :
    cliffordPolynomialRealize p ((involuteCoeff p)^[n] P) x =
      CliffordAlgebra.involute^[n] (cliffordPolynomialRealize p P x) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      cliffordPolynomialRealize_involuteCoeff]

private theorem involuteCoeff_iterate_mem {d : ℕ} {P : CliffordPolynomial p}
    (hP : P ∈ homogeneousMonogenicSubmodule p d) (n : ℕ) :
    (involuteCoeff p)^[n] P ∈ homogeneousMonogenicSubmodule p d := by
  induction n generalizing P with
  | zero => exact hP
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (involuteCoeff_mem_homogeneousMonogenicSubmodule hP)

variable {Ξc : Set ℂ} {w : ℂ → ℂ}

/-- The term `(u + ωνv) x^{n₁} P(x) y^{n₂} Q(y)` at a point of `Ω`:
`r^{n₁} ρ^{n₂} (u + ωνv) ω^{n₁} ν^{n₂} P̂^{n₂}(x) Q(y)`. -/
private theorem biaxialMul_positionPower_apply (P : CliffordPolynomial p)
    (Q : CliffordPolynomial q) (n₁ n₂ : ℕ) {X : EuclideanPoint (p + q)}
    (hx : 0 < euclideanNormSq (firstBlockPart q X))
    (hy : 0 < euclideanNormSq (secondBlockPart p X)) :
    biaxialMul q (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p (polynomialPositionPower n₁ P))
        (cliffordPolynomialRealize q (polynomialPositionPower n₂ Q)) X =
      (Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ n₁ *
          Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ n₂) •
        (cEven X (w (planeToC (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
          (Real.sqrt (euclideanNormSq (secondBlockPart p X)))))) *
          (firstBlockUnit q X ^ n₁ * secondBlockUnit p X ^ n₂) *
          firstBlockHom p q (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)
            (firstBlockPart q X)) *
          secondBlockHom p q (cliffordPolynomialRealize q Q (secondBlockPart p X))) := by
  rw [biaxialMul, cliffordPolynomialRealize_polynomialPositionPower,
    cliffordPolynomialRealize_polynomialPositionPower, map_mul, map_mul, map_pow, map_pow,
    firstBlockHom_ι_eq hx, secondBlockHom_ι_eq hy, realize_involuteCoeff_iterate, smul_pow,
    smul_pow]
  have hc : (holPlaneRe w (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X)))) •
          (1 : EuclideanCliffordAlgebra (p + q)) +
      holPlaneIm w (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
        (Real.sqrt (euclideanNormSq (secondBlockPart p X)))) •
        (firstBlockUnit q X * secondBlockUnit p X)) = cEven X (w (planeToC (radialPlanePoint
          (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
          (Real.sqrt (euclideanNormSq (secondBlockPart p X)))))) := rfl
  rw [hc]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  rw [← mul_assoc (firstBlockHom p q _), firstBlockHom_mul_secondBlockUnit_pow, mul_assoc]
  congr 1
  ring

/-- **The terms of [PSS17, proof of Theorem 5], `Ft⁺`**: on `Ω`, `(u + ωνv) x^{n₁} P(x) y^{n₂} Q(y)`
is `(U + ωνV) P̂^{n₂} Q` for `n₁ + n₂` even and `(ωU + νV) P̂^{n₂} Q` for `n₁ + n₂` odd,
`U + iV = w h`, `h = (−1)^{⌊n₁/2⌋} iⁿ² t₁^{n₁} t₂^{n₂}`. -/
theorem biaxialMul_positionPower_eqOn (hΞpos : ∀ z ∈ Ξc, 0 < z.re ∧ 0 < z.im)
    (P : CliffordPolynomial p) (Q : CliffordPolynomial q) (n₁ n₂ : ℕ) :
    EqOn (biaxialMul q (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p (polynomialPositionPower n₁ P))
        (cliffordPolynomialRealize q (polynomialPositionPower n₂ Q)))
      (if Even (n₁ + n₂) then biaxialMul q
          (fun r ρ => biaxialTermRe w (biaxialPowCoeff n₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
          (fun r ρ => biaxialTermIm w (biaxialPowCoeff n₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
          (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)) (cliffordPolynomialRealize q Q)
        else biaxialOddMul q
          (fun r ρ => biaxialTermRe w (biaxialPowCoeff n₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
          (fun r ρ => biaxialTermIm w (biaxialPowCoeff n₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
          (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)) (cliffordPolynomialRealize q Q))
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) := by
  intro X hX
  obtain ⟨hr, hρ⟩ := pos_of_mem_planeToC_preimage_quadrant hΞpos _ hX
  have hx : 0 < euclideanNormSq (firstBlockPart q X) := Real.sqrt_pos.1 hr
  have hy : 0 < euclideanNormSq (secondBlockPart p X) := Real.sqrt_pos.1 hρ
  rw [biaxialMul_positionPower_apply P Q n₁ n₂ hx hy, cEven_mul_pow hx hy]
  have hz : (w (planeToC (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))))) * biaxialPowCoeff n₁ n₂) *
        ((Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ n₁ *
          Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ n₂ : ℝ) : ℂ) =
      w (planeToC (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
        (Real.sqrt (euclideanNormSq (secondBlockPart p X))))) * biaxialPowCoeff n₁ n₂ *
        (((radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
          (Real.sqrt (euclideanNormSq (secondBlockPart p X))) 0 : ℝ) : ℂ) ^ n₁ *
        ((radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
          (Real.sqrt (euclideanNormSq (secondBlockPart p X))) 1 : ℝ) : ℂ) ^ n₂) := by
    simp
  split_ifs
  · rw [← smul_mul_assoc, ← smul_mul_assoc, ← cEven_smul, hz]
    rfl
  · rw [← smul_mul_assoc, ← smul_mul_assoc, ← cOdd_smul, hz]
    rfl

/-- **The terms of [PSS17, proof of Theorem 5], `Ft⁻`**: on `Ω`, `(ωu + νv) x^{n₁} P(x) y^{n₂}
Q(y)` is `(U + ωνV) P̂^{n₂} Q` for `n₁ + n₂` odd and `(ωU + νV) P̂^{n₂} Q` for `n₁ + n₂` even,
`U + iV = w h`, `h = (−1)^{⌊(n₁+1)/2⌋} iⁿ² t₁^{n₁} t₂^{n₂}`. -/
theorem biaxialOddMul_positionPower_eqOn (hΞpos : ∀ z ∈ Ξc, 0 < z.re ∧ 0 < z.im)
    (P : CliffordPolynomial p) (Q : CliffordPolynomial q) (n₁ n₂ : ℕ) :
    EqOn (biaxialOddMul q (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p (polynomialPositionPower n₁ P))
        (cliffordPolynomialRealize q (polynomialPositionPower n₂ Q)))
      (if Even (n₁ + 1 + n₂) then biaxialMul q
          (fun r ρ => biaxialTermRe w (biaxialPowCoeff (n₁ + 1) n₂) n₁ n₂ (radialPlanePoint r ρ))
          (fun r ρ => biaxialTermIm w (biaxialPowCoeff (n₁ + 1) n₂) n₁ n₂ (radialPlanePoint r ρ))
          (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)) (cliffordPolynomialRealize q Q)
        else biaxialOddMul q
          (fun r ρ => biaxialTermRe w (biaxialPowCoeff (n₁ + 1) n₂) n₁ n₂ (radialPlanePoint r ρ))
          (fun r ρ => biaxialTermIm w (biaxialPowCoeff (n₁ + 1) n₂) n₁ n₂ (radialPlanePoint r ρ))
          (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)) (cliffordPolynomialRealize q Q))
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) := by
  intro X hX
  obtain ⟨hr, hρ⟩ := pos_of_mem_planeToC_preimage_quadrant hΞpos _ hX
  have hx : 0 < euclideanNormSq (firstBlockPart q X) := Real.sqrt_pos.1 hr
  have hy : 0 < euclideanNormSq (secondBlockPart p X) := Real.sqrt_pos.1 hρ
  have hodd : biaxialOddMul q (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p (polynomialPositionPower n₁ P))
        (cliffordPolynomialRealize q (polynomialPositionPower n₂ Q)) X =
      (Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ n₁ *
          Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ n₂) •
        (cOdd X (w (planeToC (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
          (Real.sqrt (euclideanNormSq (secondBlockPart p X)))))) *
          (firstBlockUnit q X ^ n₁ * secondBlockUnit p X ^ n₂) *
          firstBlockHom p q (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)
            (firstBlockPart q X)) *
          secondBlockHom p q (cliffordPolynomialRealize q Q (secondBlockPart p X))) := by
    rw [biaxialOddMul, cliffordPolynomialRealize_polynomialPositionPower,
      cliffordPolynomialRealize_polynomialPositionPower, map_mul, map_mul, map_pow, map_pow,
      firstBlockHom_ι_eq hx, secondBlockHom_ι_eq hy, realize_involuteCoeff_iterate, smul_pow,
      smul_pow]
    have hc : (holPlaneRe w (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
        (Real.sqrt (euclideanNormSq (secondBlockPart p X)))) • firstBlockUnit q X +
        holPlaneIm w (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
          (Real.sqrt (euclideanNormSq (secondBlockPart p X)))) • secondBlockUnit p X) =
        cOdd X (w (planeToC (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
          (Real.sqrt (euclideanNormSq (secondBlockPart p X)))))) := rfl
    rw [hc]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [← mul_assoc (firstBlockHom p q _), firstBlockHom_mul_secondBlockUnit_pow, mul_assoc]
    congr 1
    ring
  rw [hodd, cOdd_mul_pow hx hy]
  have hz : (w (planeToC (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))))) * biaxialPowCoeff (n₁ + 1) n₂) *
        ((Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ n₁ *
          Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ n₂ : ℝ) : ℂ) =
      w (planeToC (radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
        (Real.sqrt (euclideanNormSq (secondBlockPart p X))))) * biaxialPowCoeff (n₁ + 1) n₂ *
        (((radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
          (Real.sqrt (euclideanNormSq (secondBlockPart p X))) 0 : ℝ) : ℂ) ^ n₁ *
        ((radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
          (Real.sqrt (euclideanNormSq (secondBlockPart p X))) 1 : ℝ) : ℂ) ^ n₂) := by
    simp
  split_ifs
  · rw [← smul_mul_assoc, ← smul_mul_assoc, ← cEven_smul, hz]
    rfl
  · rw [← smul_mul_assoc, ← smul_mul_assoc, ← cOdd_smul, hz]
    rfl

/-- `(u + ωνv) (∑ fᵢ)(x) (∑ gⱼ)(y) = ∑ᵢⱼ (u + ωνv) fᵢ(x) gⱼ(y)`. -/
private theorem biaxialMul_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (M N : ℝ → ℝ → ℝ)
    (f : ι → EuclideanPoint p → EuclideanCliffordAlgebra p)
    (g : κ → EuclideanPoint q → EuclideanCliffordAlgebra q) :
    biaxialMul q M N (fun x => ∑ i ∈ s, f i x) (fun y => ∑ j ∈ t, g j y) =
      fun X => ∑ ij ∈ s ×ˢ t, biaxialMul q M N (f ij.1) (g ij.2) X := by
  funext X
  simp only [biaxialMul, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_product]
  rw [Finset.sum_comm]

private theorem biaxialOddMul_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (M N : ℝ → ℝ → ℝ)
    (f : ι → EuclideanPoint p → EuclideanCliffordAlgebra p)
    (g : κ → EuclideanPoint q → EuclideanCliffordAlgebra q) :
    biaxialOddMul q M N (fun x => ∑ i ∈ s, f i x) (fun y => ∑ j ∈ t, g j y) =
      fun X => ∑ ij ∈ s ×ˢ t, biaxialOddMul q M N (f ij.1) (g ij.2) X := by
  funext X
  simp only [biaxialOddMul, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_product]
  rw [Finset.sum_comm]

/-- `Δ^N` of a term `w h` with `h` of degree `n₁ + n₂`, through [PSS17, Theorem 3]. -/
private theorem smoothMonogenicOnNhd_term (hp : Odd p) (hq : Odd q) (hΞ : IsOpen Ξc)
    (hΞpos : ∀ z ∈ Ξc, 0 < z.re ∧ 0 < z.im)
    (hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ (w z)) Ξc) {k ℓ n₁ n₂ m₁ : ℕ}
    (h₁ : n₁ ≤ k) (h₂ : n₂ ≤ ℓ) {P : CliffordPolynomial p}
    (hP : P ∈ homogeneousMonogenicSubmodule p (k - n₁)) {Q : CliffordPolynomial q}
    (hQ : Q ∈ homogeneousMonogenicSubmodule q (ℓ - n₂)) :
    SmoothMonogenicOnNhd (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialMul q
        (fun r ρ => biaxialTermRe w (biaxialPowCoeff m₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
        (fun r ρ => biaxialTermIm w (biaxialPowCoeff m₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)) (cliffordPolynomialRealize q Q)))
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) ∧
    SmoothMonogenicOnNhd (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialOddMul q
        (fun r ρ => biaxialTermRe w (biaxialPowCoeff m₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
        (fun r ρ => biaxialTermIm w (biaxialPowCoeff m₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)) (cliffordPolynomialRealize q Q)))
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) := by
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hpos := pos_of_mem_planeToC_preimage_quadrant hΞpos
  rw [biaxialPowCoeff_eq]
  obtain ⟨hU, hV, c₁, c₂⟩ := antiCauchyRiemann_biaxialTerm hΞ hw ((-1) ^ (m₁ / 2 + n₂)) n₁ n₂
  have e : k + ℓ + (p + q - 2) / 2 = n₁ + n₂ + (k - n₁) + (ℓ - n₂) + (p + q - 2) / 2 := by
    omega
  have hU1 := hU.of_le (m := (2 * (n₁ + n₂) + 1 : ℕ)) (WithTop.coe_le_coe.2 le_top)
  have hV1 := hV.of_le (m := (2 * (n₁ + n₂) + 1 : ℕ)) (WithTop.coe_le_coe.2 le_top)
  rw [e]
  exact ⟨smoothMonogenicOnNhd_biaxialFueterPlus hΞ' hpos hU1 hV1 c₁ c₂
      (involuteCoeff_iterate_mem hP n₂) hQ hp hq,
    smoothMonogenicOnNhd_biaxialFueterMinus hΞ' hpos hU1 hV1 c₁ c₂
      (involuteCoeff_iterate_mem hP n₂) hQ hp hq⟩

/-- **[PSS17, Theorem 5]**: for `p`, `q` odd, `w = u + iv` antiholomorphic on an open `Ξ` of the
quadrant `x, y > 0` and `Hₖ`, `Hℓ` homogeneous polynomials of degrees `k`, `ℓ` in `ℝᵖ`, `ℝ^q`
(with values in `ℝ_{0,p}`, `ℝ_{0,q}`), `Ft⁺_{p,q}[w, Hₖ, Hℓ] = Δ^{k+ℓ+(m−2)/2}
[(u + ωνv) Hₖ(x) Hℓ(y)]` and `Ft⁻_{p,q}[w, Hₖ, Hℓ] = Δ^{k+ℓ+(m−2)/2} [(ωu + νv) Hₖ(x) Hℓ(y)]`
are monogenic in `Ω = {(x, y) : (|x|, |y|) ∈ Ξ}`. -/
theorem smoothMonogenicOnNhd_biaxialFueter_homogeneous (hp : Odd p) (hq : Odd q)
    (hΞ : IsOpen Ξc) (hΞpos : ∀ z ∈ Ξc, 0 < z.re ∧ 0 < z.im)
    (hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ (w z)) Ξc) {k ℓ : ℕ}
    {Hk : CliffordPolynomial p} (hHk : Hk ∈ homogeneousCliffordSubmodule p k)
    {Hl : CliffordPolynomial q} (hHl : Hl ∈ homogeneousCliffordSubmodule q ℓ) :
    SmoothMonogenicOnNhd (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialMul q
        (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Hk) (cliffordPolynomialRealize q Hl)))
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) ∧
    SmoothMonogenicOnNhd (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialOddMul q
        (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Hk) (cliffordPolynomialRealize q Hl)))
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) := by
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hU := isOpen_biaxialDomain (p := p) (q := q) hΞ'
  have hpos := pos_of_mem_planeToC_preimage_quadrant hΞpos
  obtain ⟨hu, hv, -, -⟩ := antiholomorphic_holPlane hΞ hw
  have hu' : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ =>
      (fun r ρ => holPlaneRe w (radialPlanePoint r ρ)) (s 0) (s 1)) (planeToC ⁻¹' Ξc) := by
    simpa only [radialPlanePoint_eta] using hu
  have hv' : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ =>
      (fun r ρ => holPlaneIm w (radialPlanePoint r ρ)) (s 0) (s 1)) (planeToC ⁻¹' Ξc) := by
    simpa only [radialPlanePoint_eta] using hv
  obtain ⟨Nk, hNk, rfl⟩ := exists_fischerComponents (by obtain ⟨P, rfl⟩ := hp; omega) hHk
  obtain ⟨Nl, hNl, rfl⟩ := exists_fischerComponents (by obtain ⟨Q, rfl⟩ := hq; omega) hHl
  have rk : cliffordPolynomialRealize p (∑ n ∈ Finset.range (k + 1),
      polynomialPositionPower n (Nk n)) = fun x => ∑ n ∈ Finset.range (k + 1),
        cliffordPolynomialRealize p (polynomialPositionPower n (Nk n)) x := by
    funext x; simp [map_sum]
  have rl : cliffordPolynomialRealize q (∑ n ∈ Finset.range (ℓ + 1),
      polynomialPositionPower n (Nl n)) = fun y => ∑ n ∈ Finset.range (ℓ + 1),
        cliffordPolynomialRealize q (polynomialPositionPower n (Nl n)) y := by
    funext y; simp [map_sum]
  rw [rk, rl, biaxialMul_sum, biaxialOddMul_sum]
  set S := Finset.range (k + 1) ×ˢ Finset.range (ℓ + 1)
  have hmem : ∀ ij ∈ S, ij.1 ≤ k ∧ ij.2 ≤ ℓ := fun ij hij => by
    simp only [S, Finset.mem_product, Finset.mem_range] at hij; omega
  constructor
  · rw [smoothMonogenicOnNhd_congr hU (smoothLaplacian_iterate_finset_sum_eqOn hU S
      (fun ij _ => cliffordSmoothOn_biaxialMul hpos hu' hv' _ _) _)]
    refine smoothMonogenicOnNhd_finset_sum hU S fun ij hij => ?_
    obtain ⟨h₁, h₂⟩ := hmem ij hij
    rw [smoothMonogenicOnNhd_congr hU (smoothLaplacian_iterate_eqOn_of_eqOn hU
      (biaxialMul_positionPower_eqOn hΞpos (Nk ij.1) (Nl ij.2) ij.1 ij.2) _)]
    have ht := smoothMonogenicOnNhd_term (m₁ := ij.1) hp hq hΞ hΞpos hw h₁ h₂ (hNk ij.1)
      (hNl ij.2)
    split_ifs
    · exact ht.1
    · exact ht.2
  · rw [smoothMonogenicOnNhd_congr hU (smoothLaplacian_iterate_finset_sum_eqOn hU S
      (fun ij _ => cliffordSmoothOn_biaxialOddMul hpos hu' hv' _ _) _)]
    refine smoothMonogenicOnNhd_finset_sum hU S fun ij hij => ?_
    obtain ⟨h₁, h₂⟩ := hmem ij hij
    rw [smoothMonogenicOnNhd_congr hU (smoothLaplacian_iterate_eqOn_of_eqOn hU
      (biaxialOddMul_positionPower_eqOn hΞpos (Nk ij.1) (Nl ij.2) ij.1 ij.2) _)]
    have ht := smoothMonogenicOnNhd_term (m₁ := ij.1 + 1) hp hq hΞ hΞpos hw h₁ h₂ (hNk ij.1)
      (hNl ij.2)
    split_ifs
    · exact ht.1
    · exact ht.2

end Theorem5

/-! ## `Ft^±` in closed form -/

section ClosedForm

variable {p q : ℕ} {Ξc : Set ℂ} {w : ℂ → ℂ}

/-- **The term `(n₁, n₂)` of `Ft^±_{p,q}[w, Hₖ, Hℓ]` in closed form**, for the Fischer components
`P ∈ M(k − n₁)`, `Q ∈ M(ℓ − n₂)`: by [PSS17, Theorem 3] with `μ = n₁ + n₂` and `w h`,
`h = c(m₁, n₂) t₁^{n₁} t₂^{n₂}` (`m₁ = n₁` for `Ft⁺`, `n₁ + 1` for `Ft⁻`),
`c (A + ωνB) P̂^{n₂} Q` or `c (ωC + νD) P̂^{n₂} Q`. -/
def biaxialFueterTerm (q : ℕ) (w : ℂ → ℂ) (k ℓ m₁ n₁ n₂ : ℕ) (P : CliffordPolynomial p)
    (Q : CliffordPolynomial q) : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q) :=
  if Even (m₁ + n₂) then biaxialMul q
      (fun r ρ => ((2 * (k - n₁) + p - 1)‼ : ℝ) * (2 * (ℓ - n₂) + q - 1)‼ *
        Nat.multinomial Finset.univ ![k - n₁ + (p - 1) / 2, ℓ - n₂ + (q - 1) / 2, n₁ + n₂] *
        (invCoordDeriv 0)^[k - n₁ + (p - 1) / 2] ((invCoordDeriv 1)^[ℓ - n₂ + (q - 1) / 2]
          (planarLaplacian^[n₁ + n₂] (biaxialTermRe w (biaxialPowCoeff m₁ n₂) n₁ n₂)))
            (radialPlanePoint r ρ))
      (fun r ρ => ((2 * (k - n₁) + p - 1)‼ : ℝ) * (2 * (ℓ - n₂) + q - 1)‼ *
        Nat.multinomial Finset.univ ![k - n₁ + (p - 1) / 2, ℓ - n₂ + (q - 1) / 2, n₁ + n₂] *
        (derivInvCoord 0)^[k - n₁ + (p - 1) / 2] ((derivInvCoord 1)^[ℓ - n₂ + (q - 1) / 2]
          (planarLaplacian^[n₁ + n₂] (biaxialTermIm w (biaxialPowCoeff m₁ n₂) n₁ n₂)))
            (radialPlanePoint r ρ))
      (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)) (cliffordPolynomialRealize q Q)
  else biaxialOddMul q
      (fun r ρ => ((2 * (k - n₁) + p - 1)‼ : ℝ) * (2 * (ℓ - n₂) + q - 1)‼ *
        Nat.multinomial Finset.univ ![k - n₁ + (p - 1) / 2, ℓ - n₂ + (q - 1) / 2, n₁ + n₂] *
        (derivInvCoord 0)^[k - n₁ + (p - 1) / 2] ((invCoordDeriv 1)^[ℓ - n₂ + (q - 1) / 2]
          (planarLaplacian^[n₁ + n₂] (biaxialTermRe w (biaxialPowCoeff m₁ n₂) n₁ n₂)))
            (radialPlanePoint r ρ))
      (fun r ρ => ((2 * (k - n₁) + p - 1)‼ : ℝ) * (2 * (ℓ - n₂) + q - 1)‼ *
        Nat.multinomial Finset.univ ![k - n₁ + (p - 1) / 2, ℓ - n₂ + (q - 1) / 2, n₁ + n₂] *
        (invCoordDeriv 0)^[k - n₁ + (p - 1) / 2] ((derivInvCoord 1)^[ℓ - n₂ + (q - 1) / 2]
          (planarLaplacian^[n₁ + n₂] (biaxialTermIm w (biaxialPowCoeff m₁ n₂) n₁ n₂)))
            (radialPlanePoint r ρ))
      (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)) (cliffordPolynomialRealize q Q)

/-- `Δ^N` of the term `w h`, through the closed forms of [PSS17, Theorem 3]. -/
private theorem smoothLaplacian_iterate_term_eqOn (hp : Odd p) (hq : Odd q) (hΞ : IsOpen Ξc)
    (hΞpos : ∀ z ∈ Ξc, 0 < z.re ∧ 0 < z.im)
    (hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ (w z)) Ξc) {k ℓ n₁ n₂ m₁ : ℕ}
    (h₁ : n₁ ≤ k) (h₂ : n₂ ≤ ℓ) {P : CliffordPolynomial p}
    (hP : P ∈ homogeneousMonogenicSubmodule p (k - n₁)) {Q : CliffordPolynomial q}
    (hQ : Q ∈ homogeneousMonogenicSubmodule q (ℓ - n₂)) :
    EqOn (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (if Even (m₁ + n₂) then biaxialMul q
        (fun r ρ => biaxialTermRe w (biaxialPowCoeff m₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
        (fun r ρ => biaxialTermIm w (biaxialPowCoeff m₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)) (cliffordPolynomialRealize q Q)
      else biaxialOddMul q
        (fun r ρ => biaxialTermRe w (biaxialPowCoeff m₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
        (fun r ρ => biaxialTermIm w (biaxialPowCoeff m₁ n₂) n₁ n₂ (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p ((involuteCoeff p)^[n₂] P)) (cliffordPolynomialRealize q Q)))
      (biaxialFueterTerm q w k ℓ m₁ n₁ n₂ P Q) (biaxialDomain p q (planeToC ⁻¹' Ξc)) := by
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hpos := pos_of_mem_planeToC_preimage_quadrant hΞpos
  have e : k + ℓ + (p + q - 2) / 2 = n₁ + n₂ + (k - n₁) + (ℓ - n₂) + (p + q - 2) / 2 := by
    omega
  have hc := biaxialPowCoeff_eq m₁ n₂
  obtain ⟨hU, hV, c₁, c₂⟩ := antiCauchyRiemann_biaxialTerm hΞ hw ((-1) ^ (m₁ / 2 + n₂)) n₁ n₂
  rw [← hc] at hU hV c₁ c₂
  have hU1 := hU.of_le (m := (2 * (n₁ + n₂) + 1 : ℕ)) (WithTop.coe_le_coe.2 le_top)
  have hV1 := hV.of_le (m := (2 * (n₁ + n₂) + 1 : ℕ)) (WithTop.coe_le_coe.2 le_top)
  rw [e, biaxialFueterTerm]
  split_ifs
  · exact smoothLaplacian_iterate_biaxialFueterPlus_eqOn hΞ' hpos hU1 hV1 c₁ c₂
      (involuteCoeff_iterate_mem hP n₂) hQ hp hq
  · exact smoothLaplacian_iterate_biaxialFueterMinus_eqOn hΞ' hpos hU1 hV1 c₁ c₂
      (involuteCoeff_iterate_mem hP n₂) hQ hp hq

/-- **`Ft⁺_{p,q}[w, Hₖ, Hℓ]` in closed form** ([PSS17, proof of Theorem 5]): for
`Hₖ = ∑ x^{n₁} Nₖ(n₁)`, `Hℓ = ∑ y^{n₂} Nℓ(n₂)` with `Nₖ(n₁) ∈ M(k − n₁)`, `Nℓ(n₂) ∈ M(ℓ − n₂)`,
`Ft⁺` is the sum of the terms `biaxialFueterTerm` with `m₁ = n₁` on `Ω`. -/
theorem smoothLaplacian_iterate_biaxialMul_fischer_eqOn (hp : Odd p) (hq : Odd q)
    (hΞ : IsOpen Ξc) (hΞpos : ∀ z ∈ Ξc, 0 < z.re ∧ 0 < z.im)
    (hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ (w z)) Ξc) {k ℓ : ℕ}
    (Nk : ℕ → CliffordPolynomial p) (Nl : ℕ → CliffordPolynomial q)
    (hNk : ∀ n, Nk n ∈ homogeneousMonogenicSubmodule p (k - n))
    (hNl : ∀ n, Nl n ∈ homogeneousMonogenicSubmodule q (ℓ - n)) :
    EqOn (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialMul q
        (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p (∑ n ∈ Finset.range (k + 1), polynomialPositionPower n (Nk n)))
        (cliffordPolynomialRealize q (∑ n ∈ Finset.range (ℓ + 1),
          polynomialPositionPower n (Nl n)))))
      (fun X => ∑ n₁ ∈ Finset.range (k + 1), ∑ n₂ ∈ Finset.range (ℓ + 1),
        biaxialFueterTerm q w k ℓ n₁ n₁ n₂ (Nk n₁) (Nl n₂) X)
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) := by
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hU := isOpen_biaxialDomain (p := p) (q := q) hΞ'
  have hpos := pos_of_mem_planeToC_preimage_quadrant hΞpos
  obtain ⟨hu, hv, -, -⟩ := antiholomorphic_holPlane hΞ hw
  have hu' : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ =>
      (fun r ρ => holPlaneRe w (radialPlanePoint r ρ)) (s 0) (s 1)) (planeToC ⁻¹' Ξc) := by
    simpa only [radialPlanePoint_eta] using hu
  have hv' : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ =>
      (fun r ρ => holPlaneIm w (radialPlanePoint r ρ)) (s 0) (s 1)) (planeToC ⁻¹' Ξc) := by
    simpa only [radialPlanePoint_eta] using hv
  have rk : cliffordPolynomialRealize p (∑ n ∈ Finset.range (k + 1),
      polynomialPositionPower n (Nk n)) = fun x => ∑ n ∈ Finset.range (k + 1),
        cliffordPolynomialRealize p (polynomialPositionPower n (Nk n)) x := by
    funext x; simp [map_sum]
  have rl : cliffordPolynomialRealize q (∑ n ∈ Finset.range (ℓ + 1),
      polynomialPositionPower n (Nl n)) = fun y => ∑ n ∈ Finset.range (ℓ + 1),
        cliffordPolynomialRealize q (polynomialPositionPower n (Nl n)) y := by
    funext y; simp [map_sum]
  rw [rk, rl, biaxialMul_sum]
  intro X hX
  rw [smoothLaplacian_iterate_finset_sum_eqOn hU _
    (fun ij _ => cliffordSmoothOn_biaxialMul hpos hu' hv' _ _) _ hX]
  beta_reduce
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun n₁ h₁ => Finset.sum_congr rfl fun n₂ h₂ => ?_
  rw [smoothLaplacian_iterate_eqOn_of_eqOn hU
    (biaxialMul_positionPower_eqOn hΞpos (Nk n₁) (Nl n₂) n₁ n₂) _ hX]
  exact smoothLaplacian_iterate_term_eqOn hp hq hΞ hΞpos hw
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 h₁)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 h₂))
    (hNk n₁) (hNl n₂) hX

/-- **`Ft⁻_{p,q}[w, Hₖ, Hℓ]` in closed form** ([PSS17, proof of Theorem 5]): the sum of the terms
`biaxialFueterTerm` with `m₁ = n₁ + 1` on `Ω`. -/
theorem smoothLaplacian_iterate_biaxialOddMul_fischer_eqOn (hp : Odd p) (hq : Odd q)
    (hΞ : IsOpen Ξc) (hΞpos : ∀ z ∈ Ξc, 0 < z.re ∧ 0 < z.im)
    (hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ (w z)) Ξc) {k ℓ : ℕ}
    (Nk : ℕ → CliffordPolynomial p) (Nl : ℕ → CliffordPolynomial q)
    (hNk : ∀ n, Nk n ∈ homogeneousMonogenicSubmodule p (k - n))
    (hNl : ∀ n, Nl n ∈ homogeneousMonogenicSubmodule q (ℓ - n)) :
    EqOn (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialOddMul q
        (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p (∑ n ∈ Finset.range (k + 1), polynomialPositionPower n (Nk n)))
        (cliffordPolynomialRealize q (∑ n ∈ Finset.range (ℓ + 1),
          polynomialPositionPower n (Nl n)))))
      (fun X => ∑ n₁ ∈ Finset.range (k + 1), ∑ n₂ ∈ Finset.range (ℓ + 1),
        biaxialFueterTerm q w k ℓ (n₁ + 1) n₁ n₂ (Nk n₁) (Nl n₂) X)
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) := by
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hU := isOpen_biaxialDomain (p := p) (q := q) hΞ'
  have hpos := pos_of_mem_planeToC_preimage_quadrant hΞpos
  obtain ⟨hu, hv, -, -⟩ := antiholomorphic_holPlane hΞ hw
  have hu' : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ =>
      (fun r ρ => holPlaneRe w (radialPlanePoint r ρ)) (s 0) (s 1)) (planeToC ⁻¹' Ξc) := by
    simpa only [radialPlanePoint_eta] using hu
  have hv' : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ =>
      (fun r ρ => holPlaneIm w (radialPlanePoint r ρ)) (s 0) (s 1)) (planeToC ⁻¹' Ξc) := by
    simpa only [radialPlanePoint_eta] using hv
  have rk : cliffordPolynomialRealize p (∑ n ∈ Finset.range (k + 1),
      polynomialPositionPower n (Nk n)) = fun x => ∑ n ∈ Finset.range (k + 1),
        cliffordPolynomialRealize p (polynomialPositionPower n (Nk n)) x := by
    funext x; simp [map_sum]
  have rl : cliffordPolynomialRealize q (∑ n ∈ Finset.range (ℓ + 1),
      polynomialPositionPower n (Nl n)) = fun y => ∑ n ∈ Finset.range (ℓ + 1),
        cliffordPolynomialRealize q (polynomialPositionPower n (Nl n)) y := by
    funext y; simp [map_sum]
  rw [rk, rl, biaxialOddMul_sum]
  intro X hX
  rw [smoothLaplacian_iterate_finset_sum_eqOn hU _
    (fun ij _ => cliffordSmoothOn_biaxialOddMul hpos hu' hv' _ _) _ hX]
  beta_reduce
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun n₁ h₁ => Finset.sum_congr rfl fun n₂ h₂ => ?_
  rw [smoothLaplacian_iterate_eqOn_of_eqOn hU
    (biaxialOddMul_positionPower_eqOn hΞpos (Nk n₁) (Nl n₂) n₁ n₂) _ hX,
    show n₁ + 1 + n₂ = (n₁ + 1) + n₂ from rfl]
  exact smoothLaplacian_iterate_term_eqOn hp hq hΞ hΞpos hw
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 h₁)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 h₂))
    (hNk n₁) (hNl n₂) hX

end ClosedForm

end CliffordAnalysis
