/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.BiaxialFueterExamples

/-!
# [PSS17]: Fueter's theorem for monogenic functions in biaxial symmetric domains

D. Peña Peña, I. Sabadini and F. Sommen, "Fueter's theorem for monogenic functions in biaxial
symmetric domains," *Results in Mathematics* 72, 1747–1758, 2017, doi:10.1007/s00025-017-0732-2
(read in the preprint arXiv:1611.01324v1; page numbers below are the preprint's).

The paper's numbered results and its claim-making displays, stated as the paper states them, each
proved by one declaration of the library. The setting: `ℝ_{0,m}` (`EuclideanCliffordAlgebra m`);
`ℝ^{m+1} = ℝ × ℝᵐ` with `∂²_{X₀} + Δ_X` (`smoothCKLaplacian`) for Theorem 1, and the biaxial
splitting `ℝ^m = ℝᵖ ⊕ ℝ^q`, `X = x + y`, with `∂_X = ∂ₓ + ∂_y` (`smoothDirac`, the blocks
`smoothBlockDirac (firstBlock p q)`, `smoothBlockDirac (secondBlock p q)`) and `Δ_X`
(`smoothLaplacian`); `r = |x|`, `ρ = |y|`, `ω = x/r` (`firstBlockUnit`), `ν = y/ρ`
(`secondBlockUnit`). `Pₖ`, `Pℓ`, `Hₖ`, `Hℓ` are Clifford polynomials of `ℝᵖ`, `ℝ^q` with values in
`ℝ_{0,p}`, `ℝ_{0,q}`, embedded in `ℝ_{0,p+q}` by `eᵢ ↦ eᵢ`, `e_j ↦ e_{p+j}` (`firstBlockHom`,
`secondBlockHom`). A point `(x, y) = (r, ρ)` of the plane is a function `Fin 2 → ℝ`
(`radialPlanePoint r ρ`), `∂ᵣ`, `∂_ρ` are `coordDeriv 0`, `coordDeriv 1`, `Δ₂` is
`planarLaplacian`, and `(r⁻¹∂ᵣ)ⁿ`, `(∂ᵣr⁻¹)ⁿ`, `(ρ⁻¹∂_ρ)ⁿ`, `(∂_ρρ⁻¹)ⁿ` are the iterates of
`invCoordDeriv 0`, `derivInvCoord 0`, `invCoordDeriv 1`, `derivInvCoord 1`. The functions
`(A(r, ρ) + ων B(r, ρ)) Pₖ(x) Pℓ(y)` and `(ω C(r, ρ) + ν D(r, ρ)) Pₖ(x) Pℓ(y)` are
`biaxialMul q A B Pₖ Pℓ` and `biaxialOddMul q C D Pₖ Pℓ`, `h(r, ρ) ω^{s₁} ν^{s₂} Pₖ Pℓ` is
`biaxialMonomial q s₁ s₂ h Pₖ Pℓ`, and `Ω = {(x, y) : (r, ρ) ∈ Ξ}` is `biaxialDomain p q Ξ`. For
`w : ℂ → ℂ`, `u = Re w(x + iy)`, `v = Im w(x + iy)` are `holPlaneRe w`, `holPlaneIm w`, `w` is
antiholomorphic on `Ξ` when `w̄` is holomorphic there, and `Ξ ⊂ ℂ` is read in the plane as
`planeToC ⁻¹' Ξ`. `Ft^{μ,±}_{p,q}[w, Pₖ, Pℓ]` is written out as
`Δ^{μ+k+ℓ+(m−2)/2} [(u + ωνv) Pₖ Pℓ]`, resp. `Δ^{μ+k+ℓ+(m−2)/2} [(ωu + νv) Pₖ Pℓ]`.

Where the formal statements depart from the paper:

* equation (2), `∂_z Δ₂^μ w = 0`, is stated as the system `∂ₓ Δ₂^μ u + ∂_y Δ₂^μ v = 0`,
  `∂ₓ Δ₂^μ v − ∂_y Δ₂^μ u = 0` it means for `w = u + iv` (`∂_z = (∂ₓ − i∂_y)/2`), with `u`, `v`
  of class `C^{2μ+1}`, the class in which (2) is defined (they are then smooth,
  `contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate`, the class of Lemma 2);
* Lemma 1 (i)–(iv) are stated, as in [PS10], on an open set off `xⱼ = 0` for `f` smooth there,
  where the paper says `C^∞` on `ℝ`; Remark 1 is stated for every smooth `Q` (a polynomial `Pₖ` in
  particular), and `∂ₓPₖ^± ∈ ℝ^∓_p` is used through `smoothMonogenic_evenPart`;
* in Lemma 2 the exponents `s₁, s₂ ∈ {0, 1}` select `(r⁻¹∂ᵣ)`, `(∂ᵣr⁻¹)` by `s₁ == 1`, and
  `D(j₁, j₂)` is written out as its product formula, `D(0, 0) = 1` being the empty product;
* the first steps of the proof of Lemma 2, `∂ₓh = ω∂ᵣh`, `Δₓh = ∂ᵣ²h + ((p − 1)/r)∂ᵣh` and
  `Δₓ(hPₖ) = (∂ᵣ²h + ((2k + p − 1)/r)∂ᵣh)Pₖ` for the block operators, are not stated separately:
  their consequence (5) is proved through `Δ = −∂_X²` on `(A + ωνB)PₖPℓ`
  (`smoothLaplacian_biaxialMul_eqOn`); the paper's induction (the step from (5) and Lemma 1 (i),
  (6), and the regrouping of `T₁ + T₂ + T₃`) is stated for `s₁ = s₂ = 0`, the case the paper
  writes out, while Lemma 2 itself is proved by expanding `(Δ₂ + aEᵣ + bE_ρ)ⁿ` in the ring of
  operators (`Calculus/QuadrantVekua.lean`), where `Δ₂Eⱼ = EⱼΔ₂ − 2Eⱼ²`;
* the Vekua systems of the proof of Theorem 3 are stated for `2K₁ = 2k + p − 1`,
  `2K₂ = 2ℓ + q − 1`;
* in Theorem 4, `m ≥ 1`; in the proof of Theorem 5, the factor `P_{k−n₁}` with odd values (the
  paper's "without loss of generality") becomes `P̂^{n₂}_{k−n₁}`, `P̂` the grade involution, and
  `h^±` is `c t₁^{n₁} t₂^{n₂}` with `c = (−1)^{⌊n₁/2⌋} i^{n₂}` (`biaxialPowCoeff`), the
  paper's four cases; `∂_z^{n₁+n₂+1} (w h^±) = 0` is stated through its consequence (2) with
  `μ = n₁ + n₂`, and "poly-antiholomorphic functions satisfy (2)" (p. 3) for these functions;
* the six examples (p. 9), for `t`, `s` arbitrary, are stated with the constant factor the printed
  right-hand sides lack (`−1536`, `172032`, `110592`, `−9216`, `1548288`, `12165120`), and the
  printed formulas are refuted at `x = t = e₁`, `y = s = e₁` (the `_printed` theorems); the
  vector `x` of the paper is `x = ∑ xᵢeᵢ` read in `ℝ_{0,6}` (`firstBlockHom`), `⟨x, t⟩` is
  `∑ xᵢtᵢ`, and `Hₖ = ⟨x, t⟩ᵏ` is the Clifford polynomial `innerProductMv t ^ k`.

This file is [PSS17]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set Complex
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis.PSS17

/-! ## §1 -/

/-- **[PSS17, p. 1]**: `X² = −|X|²`. -/
theorem section_1_square {m : ℕ} (X : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) X *
        CliffordAlgebra.ι (euclideanQuadraticForm m) X =
      (-euclideanNormSq X) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self X

/-- **[PSS17, p. 2]**: `∂²_X = −Δ_X`. -/
theorem section_1_dirac_sq {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[PSS17, p. 2]**: monogenic functions are harmonic. -/
theorem section_1_harmonic {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : SmoothMonogenic f) : smoothLaplacian f = 0 :=
  hf.smoothLaplacian_eq_zero

/-- **[PSS17, Theorem 1], p. 2** ([Som00, Theorem 1]): for odd `m`, `w = u + iv` holomorphic on
an open `Ξ` of the upper half plane and `P_K` homogeneous monogenic of degree `K`,
`(∂²_{X₀} + Δ_X)^{K+(m−1)/2} [(u(X₀, |X|) + (X/|X|) v(X₀, |X|)) P_K(X)]` is monogenic in
`Ω = {(X₀, X) : (X₀, |X|) ∈ Ξ}`. -/
theorem theorem_1 {m : ℕ} (hm : Odd m) {K : ℕ} {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w Ξ)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m K) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[K + (m - 1) / 2]
      (radialAxialMul m (holPlaneRe w) (holPlaneIm w) (cliffordPolynomialRealize m P)))
      (radialAxialDomain m (planeToC ⁻¹' Ξ)) := by
  obtain ⟨M, rfl⟩ := hm
  rw [show (2 * M + 1 - 1) / 2 = M by omega]
  exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul_holomorphic hΞ hΞpos hw hP

/-- **[PSS17, Theorem 2], p. 3** ([PQS06], [PS10b], [QS03]): for `p`, `q` odd, `w = u + iv`
antiholomorphic in an open subset `Ξ` of `{x, y > 0}` and `Pₖ`, `Pℓ` homogeneous monogenic,
`Ft⁺_{p,q}[w, Pₖ, Pℓ] = Δ^{k+ℓ+(m−2)/2} [(u(|x|, |y|) + (x y/(|x||y|)) v(|x|, |y|)) Pₖ(x) Pℓ(y)]`
and `Ft⁻_{p,q}[w, Pₖ, Pℓ] = Δ^{k+ℓ+(m−2)/2} [((x/|x|) u + (y/|y|) v) Pₖ(x) Pℓ(y)]` are
monogenic. -/
theorem theorem_2 {p q : ℕ} (hp : Odd p) (hq : Odd q) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.re ∧ 0 < z.im) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ (w z)) Ξ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    SmoothMonogenicOnNhd (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialMul q
        (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialDomain p q (planeToC ⁻¹' Ξ)) ∧
    SmoothMonogenicOnNhd (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialOddMul q
        (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialDomain p q (planeToC ⁻¹' Ξ)) :=
  smoothMonogenicOnNhd_biaxialFueter_antiholomorphic hp hq hΞ hΞpos hw hPk hPl

/-! ## §2 -/

/-- **[PSS17, p. 3]** ([PQS06], [PS09]): the function (1) equals
`(2K + m − 1)!! ((R⁻¹∂_R)^{K+(m−1)/2} u(X₀, R) + (X/R) (∂_R R⁻¹)^{K+(m−1)/2} v(X₀, R)) P_K(X)`,
`R = |X|`. -/
theorem section_2_theorem_1_closed_form {m : ℕ} (hm : Odd m) {K : ℕ} {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w Ξ)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m K) :
    EqOn (smoothCKLaplacian^[K + (m - 1) / 2]
        (radialAxialMul m (holPlaneRe w) (holPlaneIm w) (cliffordPolynomialRealize m P)))
      (radialAxialMul m
        (fun t => ((2 * K + m - 1)‼ : ℝ) * (invCoordDeriv 1)^[K + (m - 1) / 2] (holPlaneRe w) t)
        (fun t => ((2 * K + m - 1)‼ : ℝ) * (derivInvCoord 1)^[K + (m - 1) / 2] (holPlaneIm w) t)
        (cliffordPolynomialRealize m P)) (radialAxialDomain m (planeToC ⁻¹' Ξ)) :=
  smoothCKLaplacian_iterate_radialAxialMul_holomorphic_eqOn hm hΞ hΞpos hw hP

/-- **[PSS17, Lemma 1 (i)], p. 3**: `(x⁻¹ d/dx)ⁿ` and `d²/dx²`:
`d²/dx² (x⁻¹ d/dx)ⁿ f = (x⁻¹ d/dx)ⁿ d²/dx² f − 2n (x⁻¹ d/dx)ⁿ⁺¹ f`. -/
theorem lemma_1_i {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (coordDeriv j (coordDeriv j ((invCoordDeriv j)^[n] f)))
      (fun t => (invCoordDeriv j)^[n] (coordDeriv j (coordDeriv j f)) t -
        2 * n * (invCoordDeriv j)^[n + 1] f t) Ω :=
  coordDeriv_coordDeriv_invCoordDeriv_iterate hΩ hj hf n

/-- **[PSS17, Lemma 1 (ii)], p. 3**:
`d²/dx² (d/dx x⁻¹)ⁿ f = (d/dx x⁻¹)ⁿ d²/dx² f − 2n (d/dx x⁻¹)ⁿ⁺¹ f`. -/
theorem lemma_1_ii {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (coordDeriv j (coordDeriv j ((derivInvCoord j)^[n] f)))
      (fun t => (derivInvCoord j)^[n] (coordDeriv j (coordDeriv j f)) t -
        2 * n * (derivInvCoord j)^[n + 1] f t) Ω :=
  coordDeriv_coordDeriv_derivInvCoord_iterate hΩ hj hf n

/-- **[PSS17, Lemma 1 (iii)], p. 4**: `(d/dx x⁻¹)ⁿ d/dx f = d/dx (x⁻¹ d/dx)ⁿ f`. -/
theorem lemma_1_iii {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn ((derivInvCoord j)^[n] (coordDeriv j f)) (coordDeriv j ((invCoordDeriv j)^[n] f)) Ω :=
  derivInvCoord_iterate_coordDeriv hΩ hj hf n

/-- **[PSS17, Lemma 1 (iv)], p. 4**:
`(x⁻¹ d/dx)ⁿ d/dx f − d/dx (d/dx x⁻¹)ⁿ f = 2n x⁻¹ (d/dx x⁻¹)ⁿ f`. -/
theorem lemma_1_iv {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (fun t => (invCoordDeriv j)^[n] (coordDeriv j f) t -
        coordDeriv j ((derivInvCoord j)^[n] f) t)
      (fun t => 2 * n / t j * (derivInvCoord j)^[n] f t) Ω :=
  invCoordDeriv_iterate_coordDeriv_sub hΩ hj hf n

/-- **[PSS17, p. 4]**: `∂_X = ∂ₓ + ∂_y`. -/
theorem section_2_dirac {p q : ℕ} (f : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q))
    (X : EuclideanPoint (p + q)) :
    smoothDirac f X =
      smoothBlockDirac (firstBlock p q) f X + smoothBlockDirac (secondBlock p q) f X :=
  smoothDirac_eq_firstBlock_add_secondBlock f X

/-- **[PSS17, Remark 1], p. 4**, the decomposition: `Pₖ = Pₖ⁺ + Pₖ⁻` with `Pₖ^±` taking values in
`ℝ^±_p`, uniquely. -/
theorem remark_1_decomposition {n : ℕ} (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    (∀ y, evenPart Q y + oddPart Q y = Q y) ∧
      (∀ y, CliffordAlgebra.involute (evenPart Q y) = evenPart Q y) ∧
      (∀ y, CliffordAlgebra.involute (oddPart Q y) = -oddPart Q y) ∧
      ∀ E O : EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ y, CliffordAlgebra.involute (E y) = E y) →
        (∀ y, CliffordAlgebra.involute (O y) = -O y) → (∀ y, E y + O y = Q y) →
        E = evenPart Q ∧ O = oddPart Q :=
  evenPart_oddPart_unique Q

/-- **[PSS17, Remark 1], p. 4**: `Pₖ` is monogenic iff `Pₖ⁺` and `Pₖ⁻` are. -/
theorem remark_1_monogenic {n : ℕ} {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hQ : CliffordSmooth Q) :
    SmoothMonogenic Q ↔ SmoothMonogenic (evenPart Q) ∧ SmoothMonogenic (oddPart Q) :=
  smoothMonogenic_iff_evenPart_oddPart hQ

/-- **[PSS17, Lemma 2], p. 4**: for `h` infinitely differentiable on an open `Ξ ⊂ {x, y > 0}`,
`n ∈ ℕ` and `s₁, s₂ ∈ {0, 1}`, `Δ_Xⁿ (h(r, ρ) ω^{s₁} ν^{s₂} Pₖ(x) Pℓ(y)) =
(∑_{j₁+j₂≤n} C(n; j₁, j₂, n − j₁ − j₂) D(j₁, j₂) W^{s₁,s₂}_{j₁,j₂}(r, ρ)) ω^{s₁} ν^{s₂} Pₖ Pℓ` (4),
`W^{s₁,s₂}_{j₁,j₂} = Eᵣ^{j₁} E_ρ^{j₂} Δ₂^{n−j₁−j₂} h`, `Eᵣ = r⁻¹∂ᵣ` (`s₁ = 0`), `∂ᵣr⁻¹`
(`s₁ = 1`), the same in `ρ`. -/
theorem lemma_2 {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1)
    {k ℓ : ℕ} {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ) {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ 1) (hs₂ : s₂ ≤ 1)
    (n : ℕ) :
    EqOn (smoothLaplacian^[n] (biaxialMonomial q s₁ s₂ h (cliffordPolynomialRealize p Pk)
        (cliffordPolynomialRealize q Pl)))
      (biaxialMonomial q s₁ s₂ (fun t =>
        ∑ j ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun j => j.1 + j.2 ≤ n),
          (Nat.multinomial Finset.univ ![j.1, j.2, n - j.1 - j.2] : ℝ) *
            ((∏ i ∈ Finset.Icc 1 j.1, ((2 * k + p : ℝ) - (2 * i - 1))) *
              ∏ i ∈ Finset.Icc 1 j.2, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
            (quadrantRadialDeriv 0 (s₁ == 1))^[j.1] ((quadrantRadialDeriv 1 (s₂ == 1))^[j.2]
              (planarLaplacian^[n - j.1 - j.2] h)) t)
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) :=
  smoothLaplacian_iterate_biaxialMonomial_eqOn hΞ hpos hPk hPl hh hs₁ hs₂ n

/-- **[PSS17, (5)], p. 5**: `Δ_X(h Pₖ Pℓ) = (Δ₂h + ((2k + p − 1)/r) ∂ᵣh + ((2ℓ + q − 1)/ρ) ∂_ρh)
Pₖ Pℓ`. -/
theorem equation_5 {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ) :
    EqOn (smoothLaplacian (biaxialMul q (fun r ρ => h (radialPlanePoint r ρ)) 0
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialMul q (fun r ρ => planarLaplacian h (radialPlanePoint r ρ) +
          (2 * k + p - 1) / r * coordDeriv 0 h (radialPlanePoint r ρ) +
          (2 * ℓ + q - 1) / ρ * coordDeriv 1 h (radialPlanePoint r ρ)) 0
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) :=
  smoothLaplacian_biaxialMul_left_eqOn hΞ hpos hPk hPl hh

/-- **[PSS17, proof of Lemma 2], p. 5**, by Lemma 1 (i): for `j₁ + j₂ ≤ n`,
`Δ₂ (r⁻¹∂ᵣ)^{j₁} (ρ⁻¹∂_ρ)^{j₂} Δ₂^{n−j₁−j₂} h = (r⁻¹∂ᵣ)^{j₁} (ρ⁻¹∂_ρ)^{j₂} Δ₂^{n+1−j₁−j₂} h
− 2j₁ (r⁻¹∂ᵣ)^{j₁+1} (ρ⁻¹∂_ρ)^{j₂} Δ₂^{n−j₁−j₂} h
− 2j₂ (r⁻¹∂ᵣ)^{j₁} (ρ⁻¹∂_ρ)^{j₂+1} Δ₂^{n−j₁−j₂} h`. -/
theorem lemma_2_proof_lemma_1 {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ)
    {n j₁ j₂ : ℕ} (hj : j₁ + j₂ ≤ n) :
    EqOn (planarLaplacian ((invCoordDeriv 0)^[j₁] ((invCoordDeriv 1)^[j₂]
        (planarLaplacian^[n - j₁ - j₂] h))))
      (fun t => (invCoordDeriv 0)^[j₁] ((invCoordDeriv 1)^[j₂]
          (planarLaplacian^[n + 1 - j₁ - j₂] h)) t -
        2 * j₁ * (invCoordDeriv 0)^[j₁ + 1] ((invCoordDeriv 1)^[j₂]
          (planarLaplacian^[n - j₁ - j₂] h)) t -
        2 * j₂ * (invCoordDeriv 0)^[j₁] ((invCoordDeriv 1)^[j₂ + 1]
          (planarLaplacian^[n - j₁ - j₂] h)) t) Ξ := by
  rw [show n + 1 - j₁ - j₂ = n - j₁ - j₂ + 1 by omega]
  exact planarLaplacian_quadrantRadialDeriv_iterate_eqOn hΞ (fun t ht => (hpos t ht).1.ne')
    (fun t ht => (hpos t ht).2.ne') hh false false j₁ j₂ (n - j₁ - j₂)

/-- **[PSS17, proof of Lemma 2], p. 5**, from (5) and Lemma 1 (i): for `j₁ + j₂ ≤ n`,
`D(j₁, j₂) Δ[(r⁻¹∂ᵣ)^{j₁} (ρ⁻¹∂_ρ)^{j₂} Δ₂^{n−j₁−j₂} h Pₖ Pℓ] =
[D(j₁, j₂) (r⁻¹∂ᵣ)^{j₁} (ρ⁻¹∂_ρ)^{j₂} Δ₂^{n+1−j₁−j₂} h
+ D(j₁ + 1, j₂) (r⁻¹∂ᵣ)^{j₁+1} (ρ⁻¹∂_ρ)^{j₂} Δ₂^{n−j₁−j₂} h
+ D(j₁, j₂ + 1) (r⁻¹∂ᵣ)^{j₁} (ρ⁻¹∂_ρ)^{j₂+1} Δ₂^{n−j₁−j₂} h] Pₖ Pℓ`. -/
theorem lemma_2_proof_equation_5 {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ) {n j₁ j₂ : ℕ} (hj : j₁ + j₂ ≤ n) :
    EqOn (fun X => ((∏ i ∈ Finset.Icc 1 j₁, ((2 * k + p : ℝ) - (2 * i - 1))) *
        ∏ i ∈ Finset.Icc 1 j₂, ((2 * ℓ + q : ℝ) - (2 * i - 1))) •
        smoothLaplacian (biaxialMonomial q 0 0 ((invCoordDeriv 0)^[j₁] ((invCoordDeriv 1)^[j₂]
          (planarLaplacian^[n - j₁ - j₂] h))) (cliffordPolynomialRealize p Pk)
          (cliffordPolynomialRealize q Pl)) X)
      (biaxialMonomial q 0 0 (fun t =>
        (∏ i ∈ Finset.Icc 1 j₁, ((2 * k + p : ℝ) - (2 * i - 1))) *
          (∏ i ∈ Finset.Icc 1 j₂, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
          (invCoordDeriv 0)^[j₁] ((invCoordDeriv 1)^[j₂] (planarLaplacian^[n + 1 - j₁ - j₂] h)) t +
        (∏ i ∈ Finset.Icc 1 (j₁ + 1), ((2 * k + p : ℝ) - (2 * i - 1))) *
          (∏ i ∈ Finset.Icc 1 j₂, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
          (invCoordDeriv 0)^[j₁ + 1] ((invCoordDeriv 1)^[j₂] (planarLaplacian^[n - j₁ - j₂] h)) t +
        (∏ i ∈ Finset.Icc 1 j₁, ((2 * k + p : ℝ) - (2 * i - 1))) *
          (∏ i ∈ Finset.Icc 1 (j₂ + 1), ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
          (invCoordDeriv 0)^[j₁] ((invCoordDeriv 1)^[j₂ + 1] (planarLaplacian^[n - j₁ - j₂] h)) t)
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) :=
  smoothLaplacian_biaxialMonomial_invCoordDeriv_iterate_eqOn hΞ hpos hPk hPl hh hj

/-- **[PSS17, (6)], p. 5**: `Δ_X^{n+1}(h Pₖ Pℓ) = (T₁ + T₂ + T₃) Pₖ Pℓ` with
`T₁ = ∑_{j₁+j₂≤n} C(n; j₁, j₂, n − j₁ − j₂) D(j₁, j₂) (r⁻¹∂ᵣ)^{j₁} (ρ⁻¹∂_ρ)^{j₂} Δ₂^{n+1−j₁−j₂} h`,
`T₂ = ∑_{j₁+j₂≤n+1, j₁≥1} C(n; j₁ − 1, j₂, n + 1 − j₁ − j₂) D(j₁, j₂) ⋯`,
`T₃ = ∑_{j₁+j₂≤n+1, j₂≥1} C(n; j₁, j₂ − 1, n + 1 − j₁ − j₂) D(j₁, j₂) ⋯`. -/
theorem equation_6 {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ) (n : ℕ) :
    EqOn (smoothLaplacian^[n + 1] (biaxialMonomial q 0 0 h (cliffordPolynomialRealize p Pk)
        (cliffordPolynomialRealize q Pl)))
      (biaxialMonomial q 0 0 (fun t =>
        (∑ j ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun j => j.1 + j.2 ≤ n),
          (Nat.multinomial Finset.univ ![j.1, j.2, n - j.1 - j.2] : ℝ) *
            ((∏ i ∈ Finset.Icc 1 j.1, ((2 * k + p : ℝ) - (2 * i - 1))) *
              ∏ i ∈ Finset.Icc 1 j.2, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
            (invCoordDeriv 0)^[j.1] ((invCoordDeriv 1)^[j.2]
              (planarLaplacian^[n + 1 - j.1 - j.2] h)) t) +
        (∑ j ∈ (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
            (fun j => j.1 + j.2 ≤ n + 1 ∧ 1 ≤ j.1),
          (Nat.multinomial Finset.univ ![j.1 - 1, j.2, n + 1 - j.1 - j.2] : ℝ) *
            ((∏ i ∈ Finset.Icc 1 j.1, ((2 * k + p : ℝ) - (2 * i - 1))) *
              ∏ i ∈ Finset.Icc 1 j.2, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
            (invCoordDeriv 0)^[j.1] ((invCoordDeriv 1)^[j.2]
              (planarLaplacian^[n + 1 - j.1 - j.2] h)) t) +
        (∑ j ∈ (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
            (fun j => j.1 + j.2 ≤ n + 1 ∧ 1 ≤ j.2),
          (Nat.multinomial Finset.univ ![j.1, j.2 - 1, n + 1 - j.1 - j.2] : ℝ) *
            ((∏ i ∈ Finset.Icc 1 j.1, ((2 * k + p : ℝ) - (2 * i - 1))) *
              ∏ i ∈ Finset.Icc 1 j.2, ((2 * ℓ + q : ℝ) - (2 * i - 1))) *
            (invCoordDeriv 0)^[j.1] ((invCoordDeriv 1)^[j.2]
              (planarLaplacian^[n + 1 - j.1 - j.2] h)) t))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) :=
  smoothLaplacian_iterate_succ_biaxialMonomial_eqOn hΞ hpos hPk hPl hh n

/-- **[PSS17, proof of Lemma 2], p. 5**: "(6) equals" the sum of (4) for `n + 1`:
`T₁ + T₂ + T₃ = ∑_{j₁+j₂≤n+1} C(n + 1; j₁, j₂, n + 1 − j₁ − j₂) D(j₁, j₂) W_{j₁,j₂}`, for any
coefficients `D` and functions `W`. -/
theorem lemma_2_proof_regroup (n : ℕ) (D W : ℕ → ℕ → ℝ) :
    (∑ j ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun j => j.1 + j.2 ≤ n),
        (Nat.multinomial Finset.univ ![j.1, j.2, n - j.1 - j.2] : ℝ) * D j.1 j.2 * W j.1 j.2) +
      (∑ j ∈ (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
          (fun j => j.1 + j.2 ≤ n + 1 ∧ 1 ≤ j.1),
        (Nat.multinomial Finset.univ ![j.1 - 1, j.2, n + 1 - j.1 - j.2] : ℝ) * D j.1 j.2 *
          W j.1 j.2) +
      (∑ j ∈ (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
          (fun j => j.1 + j.2 ≤ n + 1 ∧ 1 ≤ j.2),
        (Nat.multinomial Finset.univ ![j.1, j.2 - 1, n + 1 - j.1 - j.2] : ℝ) * D j.1 j.2 *
          W j.1 j.2) =
    ∑ j ∈ (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
        (fun j => j.1 + j.2 ≤ n + 1),
      (Nat.multinomial Finset.univ ![j.1, j.2, n + 1 - j.1 - j.2] : ℝ) * D j.1 j.2 * W j.1 j.2 :=
  sum_multinomial_three_succ n D W

/-- **[PSS17, Remark 2], p. 6**, the first system: if `(A(r, ρ) + ων B(r, ρ)) Pₖ(x) Pℓ(y)` is
monogenic, `A`, `B` of class `C¹`, `Pₖ, Pℓ ≠ 0`, then `∂ᵣA + ∂_ρB = −((2ℓ + q − 1)/ρ) B`,
`∂_ρA − ∂ᵣB = ((2k + p − 1)/r) B`. -/
theorem remark_2_even {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {A B : ℝ → ℝ → ℝ}
    (hA : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => A (s 0) (s 1)) Ξ)
    (hB : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => B (s 0) (s 1)) Ξ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k) (hPk0 : Pk ≠ 0)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) (hPl0 : Pl ≠ 0)
    (hmono : ∀ X ∈ biaxialDomain p q Ξ, smoothDirac (biaxialMul q A B
      (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)) X = 0) :
    ∀ s ∈ Ξ, coordDeriv 0 (fun s => A (s 0) (s 1)) s + coordDeriv 1 (fun s => B (s 0) (s 1)) s =
        -((2 * ℓ + q - 1) / s 1 * B (s 0) (s 1)) ∧
      coordDeriv 1 (fun s => A (s 0) (s 1)) s - coordDeriv 0 (fun s => B (s 0) (s 1)) s =
        (2 * k + p - 1) / s 0 * B (s 0) (s 1) :=
  vekua_of_smoothDirac_biaxialMul_eq_zero hp hq hΞ hpos hA hB hPk hPk0 hPl hPl0 hmono

/-- **[PSS17, Remark 2], p. 6**, the second system: if `(ω C(r, ρ) + ν D(r, ρ)) Pₖ(x) Pℓ(y)` is
monogenic, then `∂ᵣC + ∂_ρD = −((2k + p − 1)/r) C − ((2ℓ + q − 1)/ρ) D`, `∂_ρC − ∂ᵣD = 0`. -/
theorem remark_2_odd {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {C D : ℝ → ℝ → ℝ}
    (hC : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => C (s 0) (s 1)) Ξ)
    (hD : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => D (s 0) (s 1)) Ξ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k) (hPk0 : Pk ≠ 0)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) (hPl0 : Pl ≠ 0)
    (hmono : ∀ X ∈ biaxialDomain p q Ξ, smoothDirac (biaxialOddMul q C D
      (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)) X = 0) :
    ∀ s ∈ Ξ, coordDeriv 0 (fun s => C (s 0) (s 1)) s + coordDeriv 1 (fun s => D (s 0) (s 1)) s =
        -((2 * k + p - 1) / s 0 * C (s 0) (s 1)) - (2 * ℓ + q - 1) / s 1 * D (s 0) (s 1) ∧
      coordDeriv 1 (fun s => C (s 0) (s 1)) s - coordDeriv 0 (fun s => D (s 0) (s 1)) s = 0 :=
  vekua_of_smoothDirac_biaxialOddMul_eq_zero hp hq hΞ hpos hC hD hPk hPk0 hPl hPl0 hmono

/-- **[PSS17, Theorem 3], p. 7**: for `p`, `q` odd and `w = u + iv` satisfying (2) on an open
`Ξ ⊂ {x, y > 0}`, `Ft^{μ,+}_{p,q}[w, Pₖ, Pℓ] = Δ^{μ+k+ℓ+(m−2)/2} [(u(r, ρ) + ων v(r, ρ)) Pₖ Pℓ]`
is monogenic in `Ω`. -/
theorem theorem_3_plus {p q : ℕ} (hp : Odd p) (hq : Odd q) {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {μ : ℕ} {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ (2 * μ + 1 : ℕ) u Ξ)
    (hv : ContDiffOn ℝ (2 * μ + 1 : ℕ) v Ξ)
    (h₁ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] u) s +
      coordDeriv 1 (planarLaplacian^[μ] v) s = 0)
    (h₂ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] v) s -
      coordDeriv 1 (planarLaplacian^[μ] u) s = 0)
    {k ℓ : ℕ} {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    SmoothMonogenicOnNhd (smoothLaplacian^[μ + k + ℓ + (p + q - 2) / 2] (biaxialMul q
        (fun r ρ => u (radialPlanePoint r ρ)) (fun r ρ => v (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialDomain p q Ξ) :=
  smoothMonogenicOnNhd_biaxialFueterPlus hΞ hpos hu hv h₁ h₂ hPk hPl hp hq

/-- **[PSS17, Theorem 3], p. 7**: under the same hypotheses,
`Ft^{μ,−}_{p,q}[w, Pₖ, Pℓ] = Δ^{μ+k+ℓ+(m−2)/2} [(ω u(r, ρ) + ν v(r, ρ)) Pₖ Pℓ]` is monogenic. -/
theorem theorem_3_minus {p q : ℕ} (hp : Odd p) (hq : Odd q) {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {μ : ℕ} {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ (2 * μ + 1 : ℕ) u Ξ)
    (hv : ContDiffOn ℝ (2 * μ + 1 : ℕ) v Ξ)
    (h₁ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] u) s +
      coordDeriv 1 (planarLaplacian^[μ] v) s = 0)
    (h₂ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] v) s -
      coordDeriv 1 (planarLaplacian^[μ] u) s = 0)
    {k ℓ : ℕ} {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    SmoothMonogenicOnNhd (smoothLaplacian^[μ + k + ℓ + (p + q - 2) / 2] (biaxialOddMul q
        (fun r ρ => u (radialPlanePoint r ρ)) (fun r ρ => v (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialDomain p q Ξ) :=
  smoothMonogenicOnNhd_biaxialFueterMinus hΞ hpos hu hv h₁ h₂ hPk hPl hp hq

/-- **[PSS17, proof of Theorem 3], p. 7**: `w` also satisfies `Δ₂^{μ+1} w = 0`. -/
theorem theorem_3_proof_laplacian {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) {μ : ℕ}
    {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ (2 * μ + 1 : ℕ) u Ξ)
    (hv : ContDiffOn ℝ (2 * μ + 1 : ℕ) v Ξ)
    (h₁ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] u) s +
      coordDeriv 1 (planarLaplacian^[μ] v) s = 0)
    (h₂ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] v) s -
      coordDeriv 1 (planarLaplacian^[μ] u) s = 0) :
    (∀ s ∈ Ξ, planarLaplacian^[μ + 1] u s = 0) ∧ ∀ s ∈ Ξ, planarLaplacian^[μ + 1] v s = 0 :=
  planarLaplacian_iterate_succ_eq_zero_of_antiCauchyRiemann_of_contDiffOn hΞ hu hv h₁ h₂

/-- **[PSS17, proof of Theorem 3], p. 7**: for `p` odd, `D(j₁, j₂) = 0` for
`j₁ ≥ k + (p + 1)/2`. -/
theorem theorem_3_proof_D {p k j : ℕ} (hp : Odd p) (hj : k + (p + 1) / 2 ≤ j) :
    ∏ s ∈ Finset.Icc 1 j, ((2 * k + p : ℝ) - (2 * s - 1)) = 0 :=
  prod_Icc_two_mul_add_sub_eq_zero hp hj

/-- **[PSS17, proof of Theorem 3], p. 7**: `Ft^{μ,+}_{p,q}[w, Pₖ, Pℓ] = (2k + p − 1)!!
(2ℓ + q − 1)!! C(μ + k + ℓ + (m−2)/2; k + (p−1)/2, ℓ + (q−1)/2, μ) (A + ωνB) Pₖ Pℓ`,
`A = (r⁻¹∂ᵣ)^{k+(p−1)/2} (ρ⁻¹∂_ρ)^{ℓ+(q−1)/2} Δ₂^μ u`,
`B = (∂ᵣr⁻¹)^{k+(p−1)/2} (∂_ρρ⁻¹)^{ℓ+(q−1)/2} Δ₂^μ v`. -/
theorem theorem_3_proof_plus {p q : ℕ} (hp : Odd p) (hq : Odd q) {Ξ : Set (Fin 2 → ℝ)}
    (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {μ : ℕ} {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ (2 * μ + 1 : ℕ) u Ξ)
    (hv : ContDiffOn ℝ (2 * μ + 1 : ℕ) v Ξ)
    (h₁ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] u) s +
      coordDeriv 1 (planarLaplacian^[μ] v) s = 0)
    (h₂ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] v) s -
      coordDeriv 1 (planarLaplacian^[μ] u) s = 0)
    {k ℓ : ℕ} {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    EqOn (smoothLaplacian^[μ + k + ℓ + (p + q - 2) / 2] (biaxialMul q
        (fun r ρ => u (radialPlanePoint r ρ)) (fun r ρ => v (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialMul q
        (fun r ρ => ((2 * k + p - 1)‼ : ℝ) * (2 * ℓ + q - 1)‼ *
          Nat.multinomial Finset.univ ![k + (p - 1) / 2, ℓ + (q - 1) / 2, μ] *
          (invCoordDeriv 0)^[k + (p - 1) / 2] ((invCoordDeriv 1)^[ℓ + (q - 1) / 2]
            (planarLaplacian^[μ] u)) (radialPlanePoint r ρ))
        (fun r ρ => ((2 * k + p - 1)‼ : ℝ) * (2 * ℓ + q - 1)‼ *
          Nat.multinomial Finset.univ ![k + (p - 1) / 2, ℓ + (q - 1) / 2, μ] *
          (derivInvCoord 0)^[k + (p - 1) / 2] ((derivInvCoord 1)^[ℓ + (q - 1) / 2]
            (planarLaplacian^[μ] v)) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) :=
  smoothLaplacian_iterate_biaxialFueterPlus_eqOn hΞ hpos hu hv h₁ h₂ hPk hPl hp hq

/-- **[PSS17, proof of Theorem 3], pp. 7–8**: `Ft^{μ,−}_{p,q}[w, Pₖ, Pℓ] = (2k + p − 1)!!
(2ℓ + q − 1)!! C(μ + k + ℓ + (m−2)/2; k + (p−1)/2, ℓ + (q−1)/2, μ) (ωC + νD) Pₖ Pℓ`,
`C = (∂ᵣr⁻¹)^{k+(p−1)/2} (ρ⁻¹∂_ρ)^{ℓ+(q−1)/2} Δ₂^μ u`,
`D = (r⁻¹∂ᵣ)^{k+(p−1)/2} (∂_ρρ⁻¹)^{ℓ+(q−1)/2} Δ₂^μ v`. -/
theorem theorem_3_proof_minus {p q : ℕ} (hp : Odd p) (hq : Odd q) {Ξ : Set (Fin 2 → ℝ)}
    (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {μ : ℕ} {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ (2 * μ + 1 : ℕ) u Ξ)
    (hv : ContDiffOn ℝ (2 * μ + 1 : ℕ) v Ξ)
    (h₁ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] u) s +
      coordDeriv 1 (planarLaplacian^[μ] v) s = 0)
    (h₂ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] v) s -
      coordDeriv 1 (planarLaplacian^[μ] u) s = 0)
    {k ℓ : ℕ} {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    EqOn (smoothLaplacian^[μ + k + ℓ + (p + q - 2) / 2] (biaxialOddMul q
        (fun r ρ => u (radialPlanePoint r ρ)) (fun r ρ => v (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl)))
      (biaxialOddMul q
        (fun r ρ => ((2 * k + p - 1)‼ : ℝ) * (2 * ℓ + q - 1)‼ *
          Nat.multinomial Finset.univ ![k + (p - 1) / 2, ℓ + (q - 1) / 2, μ] *
          (derivInvCoord 0)^[k + (p - 1) / 2] ((invCoordDeriv 1)^[ℓ + (q - 1) / 2]
            (planarLaplacian^[μ] u)) (radialPlanePoint r ρ))
        (fun r ρ => ((2 * k + p - 1)‼ : ℝ) * (2 * ℓ + q - 1)‼ *
          Nat.multinomial Finset.univ ![k + (p - 1) / 2, ℓ + (q - 1) / 2, μ] *
          (invCoordDeriv 0)^[k + (p - 1) / 2] ((derivInvCoord 1)^[ℓ + (q - 1) / 2]
            (planarLaplacian^[μ] v)) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q Ξ) :=
  smoothLaplacian_iterate_biaxialFueterMinus_eqOn hΞ hpos hu hv h₁ h₂ hPk hPl hp hq

/-- **[PSS17, proof of Theorem 3], p. 7**: `(A, B)` solves the first system of Remark 2:
`∂ᵣA + ∂_ρB = −(2K₂/ρ) B`, `∂_ρA − ∂ᵣB = (2K₁/r) B`, `2K₁ = 2k + p − 1`, `2K₂ = 2ℓ + q − 1`. -/
theorem theorem_3_proof_vekua_plus {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (h₀ : ∀ t ∈ Ξ, t 0 ≠ 0) (h₁' : ∀ t ∈ Ξ, t 1 ≠ 0) {U V : (Fin 2 → ℝ) → ℝ}
    (hU : ContDiffOn ℝ ∞ U Ξ) (hV : ContDiffOn ℝ ∞ V Ξ)
    (hc₁ : ∀ t ∈ Ξ, coordDeriv 0 U t + coordDeriv 1 V t = 0)
    (hc₂ : ∀ t ∈ Ξ, coordDeriv 0 V t - coordDeriv 1 U t = 0) (K₁ K₂ : ℕ) :
    (∀ t ∈ Ξ, coordDeriv 0 ((invCoordDeriv 0)^[K₁] ((invCoordDeriv 1)^[K₂] U)) t +
        coordDeriv 1 ((derivInvCoord 0)^[K₁] ((derivInvCoord 1)^[K₂] V)) t =
      -(2 * K₂ / t 1 * (derivInvCoord 0)^[K₁] ((derivInvCoord 1)^[K₂] V) t)) ∧
    (∀ t ∈ Ξ, coordDeriv 1 ((invCoordDeriv 0)^[K₁] ((invCoordDeriv 1)^[K₂] U)) t -
        coordDeriv 0 ((derivInvCoord 0)^[K₁] ((derivInvCoord 1)^[K₂] V)) t =
      2 * K₁ / t 0 * (derivInvCoord 0)^[K₁] ((derivInvCoord 1)^[K₂] V) t) :=
  quadrantVekua_even hΞ h₀ h₁' hU hV hc₁ hc₂ K₁ K₂

/-- **[PSS17, proof of Theorem 3], p. 8**: `(C, D)` solves the second system of Remark 2:
`∂ᵣC + ∂_ρD = −(2K₁/r) C − (2K₂/ρ) D`, `∂_ρC − ∂ᵣD = 0`. -/
theorem theorem_3_proof_vekua_minus {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (h₀ : ∀ t ∈ Ξ, t 0 ≠ 0) (h₁' : ∀ t ∈ Ξ, t 1 ≠ 0) {U V : (Fin 2 → ℝ) → ℝ}
    (hU : ContDiffOn ℝ ∞ U Ξ) (hV : ContDiffOn ℝ ∞ V Ξ)
    (hc₁ : ∀ t ∈ Ξ, coordDeriv 0 U t + coordDeriv 1 V t = 0)
    (hc₂ : ∀ t ∈ Ξ, coordDeriv 0 V t - coordDeriv 1 U t = 0) (K₁ K₂ : ℕ) :
    (∀ t ∈ Ξ, coordDeriv 0 ((derivInvCoord 0)^[K₁] ((invCoordDeriv 1)^[K₂] U)) t +
        coordDeriv 1 ((invCoordDeriv 0)^[K₁] ((derivInvCoord 1)^[K₂] V)) t =
      -(2 * K₁ / t 0 * (derivInvCoord 0)^[K₁] ((invCoordDeriv 1)^[K₂] U) t) -
        2 * K₂ / t 1 * (invCoordDeriv 0)^[K₁] ((derivInvCoord 1)^[K₂] V) t) ∧
    (∀ t ∈ Ξ, coordDeriv 1 ((derivInvCoord 0)^[K₁] ((invCoordDeriv 1)^[K₂] U)) t -
        coordDeriv 0 ((invCoordDeriv 0)^[K₁] ((derivInvCoord 1)^[K₂] V)) t = 0) :=
  quadrantVekua_odd hΞ h₀ h₁' hU hV hc₁ hc₂ K₁ K₂

/-- **[PSS17, proof of Theorem 3], p. 7**: a pair `(A, B)` of class `C¹` solving the first system
of Remark 2 gives a monogenic `(A + ωνB) Pₖ Pℓ`. -/
theorem theorem_3_proof_monogenic_plus {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {A B : ℝ → ℝ → ℝ}
    (hA : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => A (s 0) (s 1)) Ξ)
    (hB : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => B (s 0) (s 1)) Ξ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    (h : ∀ s ∈ Ξ, coordDeriv 0 (fun s => A (s 0) (s 1)) s +
        coordDeriv 1 (fun s => B (s 0) (s 1)) s = -((2 * ℓ + q - 1) / s 1 * B (s 0) (s 1)) ∧
      coordDeriv 1 (fun s => A (s 0) (s 1)) s - coordDeriv 0 (fun s => B (s 0) (s 1)) s =
        (2 * k + p - 1) / s 0 * B (s 0) (s 1)) :
    ∀ X ∈ biaxialDomain p q Ξ, smoothDirac (biaxialMul q A B (cliffordPolynomialRealize p Pk)
      (cliffordPolynomialRealize q Pl)) X = 0 :=
  smoothDirac_biaxialMul_eq_zero_of_vekua hΞ hpos hA hB hPk hPl h

/-- **[PSS17, proof of Theorem 3], p. 8**: a pair `(C, D)` of class `C¹` solving the second system
of Remark 2 gives a monogenic `(ωC + νD) Pₖ Pℓ`. -/
theorem theorem_3_proof_monogenic_minus {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 0 ∧ 0 < s 1) {C D : ℝ → ℝ → ℝ}
    (hC : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => C (s 0) (s 1)) Ξ)
    (hD : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => D (s 0) (s 1)) Ξ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    (h : ∀ s ∈ Ξ, coordDeriv 0 (fun s => C (s 0) (s 1)) s +
        coordDeriv 1 (fun s => D (s 0) (s 1)) s =
          -((2 * k + p - 1) / s 0 * C (s 0) (s 1)) - (2 * ℓ + q - 1) / s 1 * D (s 0) (s 1) ∧
      coordDeriv 1 (fun s => C (s 0) (s 1)) s - coordDeriv 0 (fun s => D (s 0) (s 1)) s = 0) :
    ∀ X ∈ biaxialDomain p q Ξ, smoothDirac (biaxialOddMul q C D (cliffordPolynomialRealize p Pk)
      (cliffordPolynomialRealize q Pl)) X = 0 :=
  smoothDirac_biaxialOddMul_eq_zero_of_vekua hΞ hpos hC hD hPk hPl h

/-! ## §3 -/

/-- **[PSS17, Theorem 4], p. 8 (Fischer decomposition)**: every homogeneous polynomial `H_K` of
degree `K` in `ℝᵐ` is `∑_{n ≤ K} Xⁿ P_{K−n}(X)` with `P_{K−n}` homogeneous monogenic. -/
theorem theorem_4 {m : ℕ} (hm : 0 < m) {K : ℕ} {H : CliffordPolynomial m}
    (hH : H ∈ homogeneousCliffordSubmodule m K) :
    ∃ P : ℕ → CliffordPolynomial m, (∀ n, P n ∈ homogeneousMonogenicSubmodule m (K - n)) ∧
      H = ∑ n ∈ Finset.range (K + 1), polynomialPositionPower n (P n) :=
  exists_fischerComponents hm hH

/-- **[PSS17, Theorem 5], p. 8**: for `p`, `q` odd, `w = u + iv` antiholomorphic in an open
`Ξ ⊂ {x, y > 0}` and `Hₖ`, `Hℓ` homogeneous polynomials, `Ft⁺_{p,q}[w, Hₖ, Hℓ]` and
`Ft⁻_{p,q}[w, Hₖ, Hℓ]` are monogenic in `Ω`. -/
theorem theorem_5 {p q : ℕ} (hp : Odd p) (hq : Odd q) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.re ∧ 0 < z.im) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ (w z)) Ξ) {k ℓ : ℕ}
    {Hk : CliffordPolynomial p} (hHk : Hk ∈ homogeneousCliffordSubmodule p k)
    {Hl : CliffordPolynomial q} (hHl : Hl ∈ homogeneousCliffordSubmodule q ℓ) :
    SmoothMonogenicOnNhd (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialMul q
        (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Hk) (cliffordPolynomialRealize q Hl)))
      (biaxialDomain p q (planeToC ⁻¹' Ξ)) ∧
    SmoothMonogenicOnNhd (smoothLaplacian^[k + ℓ + (p + q - 2) / 2] (biaxialOddMul q
        (fun r ρ => holPlaneRe w (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm w (radialPlanePoint r ρ))
        (cliffordPolynomialRealize p Hk) (cliffordPolynomialRealize q Hl)))
      (biaxialDomain p q (planeToC ⁻¹' Ξ)) :=
  smoothMonogenicOnNhd_biaxialFueter_homogeneous hp hq hΞ hΞpos hw hHk hHl

/-- **[PSS17, proof of Theorem 5], p. 8**: `Hₖ(x) Hℓ(y) = ∑_{n₁ ≤ k} ∑_{n₂ ≤ ℓ} x^{n₁}
P_{k−n₁}(x) y^{n₂} P_{ℓ−n₂}(y)` with homogeneous monogenic `P_{k−n₁}`, `P_{ℓ−n₂}`. -/
theorem theorem_5_proof_fischer {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {k ℓ : ℕ}
    {Hk : CliffordPolynomial p} (hHk : Hk ∈ homogeneousCliffordSubmodule p k)
    {Hl : CliffordPolynomial q} (hHl : Hl ∈ homogeneousCliffordSubmodule q ℓ) :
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
              cliffordPolynomialRealize q (Nl n₂) (secondBlockPart p X)) :=
  exists_fischer_mul hp hq hHk hHl

/-- **[PSS17, proof of Theorem 5], p. 8**: for `P_{k−n₁}` with values in `ℝ⁺_p`,
`x^{n₁} P_{k−n₁}(x) y^{n₂} P_{ℓ−n₂}(y) = x^{n₁} y^{n₂} P_{k−n₁}(x) P_{ℓ−n₂}(y)`. -/
theorem theorem_5_proof_even {p q : ℕ} {a : EuclideanCliffordAlgebra p}
    (ha : CliffordAlgebra.involute a = a) (x : EuclideanPoint p) (y : EuclideanPoint q)
    (b : EuclideanCliffordAlgebra q) (n₁ n₂ : ℕ) :
    firstBlockHom p q (CliffordAlgebra.ι _ x ^ n₁ * a) *
        secondBlockHom p q (CliffordAlgebra.ι _ y ^ n₂ * b) =
      firstBlockHom p q (CliffordAlgebra.ι _ x ^ n₁) *
        secondBlockHom p q (CliffordAlgebra.ι _ y ^ n₂) * firstBlockHom p q a *
          secondBlockHom p q b :=
  firstBlockHom_mul_secondBlockHom_of_involute_eq ha x y b n₁ n₂

/-- **[PSS17, proof of Theorem 5], pp. 8–9**: `(u + ωνv) x^{n₁} P(x) y^{n₂} Q(y) =
(U + ωνV) P̂^{n₂}(x) Q(y)` for `n₁ + n₂` even and `(ωU + νV) P̂^{n₂}(x) Q(y)` for `n₁ + n₂` odd,
`U + iV = w h^±`, `h^± = c x^{n₁} y^{n₂}` (`c = (−1)^{⌊n₁/2⌋} i^{n₂}`): so the term of `Ft⁺` is
`Ft^{n₁+n₂,±}_{p,q}[w h^±, P̂^{n₂}, Q]`. -/
theorem theorem_5_proof_plus {p q : ℕ} {Ξ : Set ℂ} (hΞpos : ∀ z ∈ Ξ, 0 < z.re ∧ 0 < z.im)
    {w : ℂ → ℂ} (P : CliffordPolynomial p) (Q : CliffordPolynomial q) (n₁ n₂ : ℕ) :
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
      (biaxialDomain p q (planeToC ⁻¹' Ξ)) :=
  biaxialMul_positionPower_eqOn hΞpos P Q n₁ n₂

/-- **[PSS17, proof of Theorem 5], p. 8**, for `Ft⁻`: `(ωu + νv) x^{n₁} P(x) y^{n₂} Q(y)` is
`(U + ωνV) P̂^{n₂} Q` for `n₁ + n₂` odd and `(ωU + νV) P̂^{n₂} Q` for `n₁ + n₂` even,
`U + iV = w c x^{n₁} y^{n₂}`, `c = (−1)^{⌊(n₁+1)/2⌋} i^{n₂}`. -/
theorem theorem_5_proof_minus {p q : ℕ} {Ξ : Set ℂ} (hΞpos : ∀ z ∈ Ξ, 0 < z.re ∧ 0 < z.im)
    {w : ℂ → ℂ} (P : CliffordPolynomial p) (Q : CliffordPolynomial q) (n₁ n₂ : ℕ) :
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
      (biaxialDomain p q (planeToC ⁻¹' Ξ)) :=
  biaxialOddMul_positionPower_eqOn hΞpos P Q n₁ n₂

/-- **[PSS17, proof of Theorem 5], p. 9**: `∂_z^{n₁+n₂+1} (w h^±) = w ∂_z^{n₁+n₂+1} h^± = 0`, so
`w h^±` solves (2) with `μ = n₁ + n₂`, for `h^± = ε (−i)^{n₂} x^{n₁} y^{n₂}`, `ε` real. -/
theorem theorem_5_proof_dbar {Ξ : Set ℂ} (hΞ : IsOpen Ξ) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ (w z)) Ξ) (ε : ℝ) (n₁ n₂ : ℕ) :
    ContDiffOn ℝ ∞ (biaxialTermRe w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂) (planeToC ⁻¹' Ξ) ∧
      ContDiffOn ℝ ∞ (biaxialTermIm w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂) (planeToC ⁻¹' Ξ) ∧
      (∀ s ∈ planeToC ⁻¹' Ξ,
        coordDeriv 0 (planarLaplacian^[n₁ + n₂] (biaxialTermRe w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂)) s +
          coordDeriv 1 (planarLaplacian^[n₁ + n₂]
            (biaxialTermIm w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂)) s = 0) ∧
      ∀ s ∈ planeToC ⁻¹' Ξ,
        coordDeriv 0 (planarLaplacian^[n₁ + n₂] (biaxialTermIm w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂)) s -
          coordDeriv 1 (planarLaplacian^[n₁ + n₂]
            (biaxialTermRe w ((ε : ℂ) * (-I) ^ n₂) n₁ n₂)) s = 0 :=
  antiCauchyRiemann_biaxialTerm hΞ hw ε n₁ n₂


/-! ### The examples, p. 9 -/

/-- **[PSS17, p. 9]**, corrected: `Ft^+_{3,3}[z̄⁵, ⟨x, t⟩, ⟨y, s⟩]` for `p = q = 3` and `x, y ≠ 0`
is `-1536` times the printed right-hand side (erratum; `section_3_example_conj_pow_5_printed`). -/
theorem section_3_example_conj_pow_5 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 5) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 5) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (-1536 : ℝ) •
        ((10 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (6 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 5 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (-2 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3 *
            (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        ((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 3 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 5 *
                    (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (-((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s))))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_conjPow5 t s

/-- **[PSS17, p. 9]**, as printed: the formula for `Ft^+_{3,3}[z̄⁵, ⟨x, t⟩, ⟨y, s⟩]` fails at `x = t
= e₁`, `y = s = e₁`. -/
theorem section_3_example_conj_pow_5_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 5) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 5) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (10 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (6 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 5 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (-2 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3 *
            (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        ((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 3 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 5 *
                    (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (-((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_conjPow5_printed

/-- **[PSS17, p. 9]**, corrected: `Ft^+_{3,3}[z̄⁸, ⟨x, t⟩, ⟨y, s⟩]` for `p = q = 3` and `x, y ≠ 0`
is `172032` times the printed right-hand side (erratum; `section_3_example_conj_pow_8_printed`). -/
theorem section_3_example_conj_pow_8 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 8) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 8) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (172032 : ℝ) •
        ((10 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (-2 * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (2 * (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s))))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_conjPow8 t s

/-- **[PSS17, p. 9]**, as printed: the formula for `Ft^+_{3,3}[z̄⁸, ⟨x, t⟩, ⟨y, s⟩]` fails at `x = t
= e₁`, `y = s = e₁`. -/
theorem section_3_example_conj_pow_8_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 8) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 8) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (10 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (-2 * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (2 * (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_conjPow8_printed

/-- **[PSS17, p. 9]**, corrected: `Ft^+_{3,3}[z̄¹⁰, ⟨x, t⟩, ⟨y, s⟩]` for `p = q = 3` and `x, y ≠ 0`
is `110592` times the printed right-hand side (erratum; `section_3_example_conj_pow_10_printed`). -/
theorem section_3_example_conj_pow_10 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 10) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 10) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (110592 : ℝ) •
        ((140 * (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (-56 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (-4 * (7 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 4 - 14 *
            Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 5 *
                    Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 4) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s))))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_conjPow10 t s

/-- **[PSS17, p. 9]**, as printed: the formula for `Ft^+_{3,3}[z̄¹⁰, ⟨x, t⟩, ⟨y, s⟩]` fails at `x =
t = e₁`, `y = s = e₁`. -/
theorem section_3_example_conj_pow_10_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 10) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 10) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (140 * (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (-56 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (-4 * (7 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 4 - 14 *
            Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 5 *
                    Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 4) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_conjPow10_printed

/-- **[PSS17, p. 9]**, corrected: `Ft^-_{3,3}[i z̄⁶, ⟨x, t⟩, ⟨y, s⟩]` for `p = q = 3` and `x, y ≠ 0`
is `-9216` times the printed right-hand side (erratum; `section_3_example_i_conj_pow_6_printed`). -/
theorem section_3_example_i_conj_pow_6 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[4] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => I * starRingEnd ℂ z ^ 6) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => I * starRingEnd ℂ z ^ 6) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (-9216 : ℝ) •
        ((2 / Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-((3 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 5 *
                    (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i))) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
                    (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
                    (∑ i, firstBlockPart 3 X i * t i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_iConjPow6 t s

/-- **[PSS17, p. 9]**, as printed: the formula for `Ft^-_{3,3}[i z̄⁶, ⟨x, t⟩, ⟨y, s⟩]` fails at `x =
t = e₁`, `y = s = e₁`. -/
theorem section_3_example_i_conj_pow_6_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[4] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => I * starRingEnd ℂ z ^ 6) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => I * starRingEnd ℂ z ^ 6) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (2 / Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-((3 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 5 *
                    (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i))) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
                    (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
                    (∑ i, firstBlockPart 3 X i * t i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_iConjPow6_printed

/-- **[PSS17, p. 9]**, corrected: `Ft^-_{3,3}[z̄⁹, ⟨x, t⟩, ⟨y, s⟩]` for `p = q = 3` and `x, y ≠ 0`
is `1548288` times the printed right-hand side (erratum; `section_3_example_conj_pow_9_printed`). -/
theorem section_3_example_conj_pow_9 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[4] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 9) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 9) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (1548288 : ℝ) •
        ((2 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-2 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_conjPow9 t s

/-- **[PSS17, p. 9]**, as printed: the formula for `Ft^-_{3,3}[z̄⁹, ⟨x, t⟩, ⟨y, s⟩]` fails at `x = t
= e₁`, `y = s = e₁`. -/
theorem section_3_example_conj_pow_9_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[4] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 9) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 9) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (2 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-2 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_conjPow9_printed

/-- **[PSS17, p. 9]**, corrected: `Ft^-_{3,3}[z̄¹¹, ⟨x, t⟩², ⟨y, s⟩]` for `p = q = 3` and `x, y ≠ 0`
is `12165120` times the printed right-hand side (erratum; `section_3_example_conj_pow_11_printed`).
-/
theorem section_3_example_conj_pow_11 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[5] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 11) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 11) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t ^ 2)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (12165120 : ℝ) •
        ((40 * (∑ i, firstBlockPart 3 X i * t i) ^ 2 * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-56 * (∑ i, firstBlockPart 3 X i * t i) ^ 2 * (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        (-4 * (7 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) * euclideanNormSq t *
                (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        (8 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) * euclideanNormSq t *
                (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) ^ 2) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s) +
        ((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 4 - 14 *
            Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 5 *
                    Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 4) * euclideanNormSq t) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_conjPow11 t s

/-- **[PSS17, p. 9]**, as printed: the formula for `Ft^-_{3,3}[z̄¹¹, ⟨x, t⟩², ⟨y, s⟩]` fails at `x =
t = e₁`, `y = s = e₁`. -/
theorem section_3_example_conj_pow_11_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[5] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 11) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 11) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t ^ 2)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (40 * (∑ i, firstBlockPart 3 X i * t i) ^ 2 * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-56 * (∑ i, firstBlockPart 3 X i * t i) ^ 2 * (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        (-4 * (7 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) * euclideanNormSq t *
                (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        (8 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) * euclideanNormSq t *
                (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) ^ 2) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s) +
        ((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 4 - 14 *
            Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 5 *
                    Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 4) * euclideanNormSq t) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) :=
  biaxialFueter_three_three_conjPow11_printed


end CliffordAnalysis.PSS17
