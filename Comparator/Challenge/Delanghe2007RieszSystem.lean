/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Axial.RieszPotentialIntegral
public import CliffordAnalysis.Ball.StandardMonogenicBasis
public import CliffordAnalysis.CK.FueterRearrangement
public import CliffordAnalysis.CK.QuaternionicFueterBasis
public import CliffordAnalysis.CKSmooth.Quaternionic
public import ClassicalAnalysis.PolynomialFischer.PlaneHarmonic

/-!
# The comparator challenge: [Del07]

Generated from `CliffordAnalysis/Literature/Delanghe2007RieszSystem.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MvPolynomial

open ClassicalAnalysis

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.Del07

open ClassicalAnalysis

/-! ### §1–§2 -/

/-- **[Del07, (1.3)], p. 1049**: a vector field `F = ∑ᵢ eᵢ Fᵢ`, `F⃗ = (F₀, F₁, …, F_m)`, is
monogenic, `∂ₓF = 0`, iff `div F⃗ = 0` and `curl F⃗ = 0`. -/
theorem equation_1_3 {m : ℕ} (F : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ) :
    polynomialDirac (cliffordVectorField F) = 0 ↔
      ∑ i, pderiv i (F i) = 0 ∧ ∀ i j, pderiv i (F j) = pderiv j (F i) := sorry

/-- **[Del07, (1.4)], p. 1049**: a field `F⃗ = (F₀, F₁, …, F_m)` solves the Riesz system,
`div F⃗ = 0` and `curl F⃗ = 0`, iff its paravector `F₀ + e₀ ∑ⱼ ēⱼ Fⱼ` is monogenic. -/
theorem equation_1_4 {n : ℕ} (F : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) :
    ckDirac (ckParavectorField (rieszField F)) = 0 ↔ RieszSystem F := sorry

/-- **[Del07, (2.1)], p. 1051**: `∂ₓ` and `P ↦ P ē₀` give
`dim H(R^{m+1}; k + 1) = dim M⁺(R^{m+1}; R_{0,m+1}; k) = dim M⁺(R^{m+1}; R ⊕ ē₀R_{0,m}; k)`. -/
theorem equation_2_1 (m k : ℕ) :
    Module.finrank ℝ (scalarHarmonicSubmodule (m + 1) (k + 1)) =
        Module.finrank ℝ (vectorMonogenicSubmodule (m + 1) k) ∧
      Module.finrank ℝ (vectorMonogenicSubmodule (m + 1) k) =
        Module.finrank ℝ (euclideanParavectorMonogenicSubmodule m k) := sorry

/-- **[Del07, (2.1)], p. 1051**, the closed form: for `m ≥ 1`,
`N(m + 1; k + 1) = dim H(R^{m+1}; k + 1) = (m + 2k + 1)(m + k − 1)!/((m − 1)!(k + 1)!)`. -/
theorem equation_2_1_closed_form {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (Module.finrank ℝ (scalarHarmonicSubmodule (m + 1) (k + 1)) : ℝ) =
      ((m + 2 * k + 1 : ℕ) * (m + k - 1).factorial : ℝ) /
        ((m - 1).factorial * (k + 1).factorial : ℝ) := sorry

/-- **[Del07, (2.2)], p. 1051**: for `P = ∑ᵢ eᵢ Pᵢ ∈ M⁺(R^{m+1}; R_{0,m+1}; k)`,
`H = (k + 1)⁻¹ ∑ᵢ xᵢ Pᵢ` is a solid harmonic of degree `k + 1` with `∂ₓ H = P`. -/
theorem equation_2_2 {m k : ℕ} {P : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ}
    (hk : ∀ i, (P i).IsHomogeneous k) (hD : polynomialDirac (cliffordVectorField P) = 0) :
    ((k : ℝ) + 1)⁻¹ • ∑ i, X i * P i ∈ scalarHarmonicSubmodule (m + 1) (k + 1) ∧
      polynomialDirac (CliffordPolynomial.ofMvPolynomial (((k : ℝ) + 1)⁻¹ • ∑ i, X i * P i)) =
        cliffordVectorField P := sorry

/-- **[Del07, Lemma 2.1], p. 1052**, for `∂ₓ`: every `P ∈ M⁺(R^{m+1}; R_{0,m+1}; k)` is `∂ₓ H` for a
unique `H ∈ H(R^{m+1}; k + 1)`. -/
theorem lemma_2_1 {m k : ℕ} {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ vectorMonogenicSubmodule (m + 1) k) :
    ∃! H, H ∈ scalarHarmonicSubmodule (m + 1) (k + 1) ∧
      polynomialDirac (CliffordPolynomial.ofMvPolynomial H) = P := sorry

/-- **[Del07, Lemma 2.1], p. 1052**, for `D̄ₓ`: every `P* ∈ M⁺(R^{m+1}; R ⊕ e₀R_{0,m}; k)` is
`D̄ₓ H` for a unique `H ∈ H(R^{m+1}; k + 1)`. -/
theorem lemma_2_1_paravector {n k : ℕ} {F : CKPolynomial n}
    (hF : F ∈ paravectorMonogenicSubmodule n k) :
    ∃! H, H ∈ solidHarmonicSubmodule n (k + 1) ∧
      ckConjugateDirac (CKPolynomial.ofMvPolynomial H) = F := sorry

/-- **[Del07, (2.3)], p. 1052**: for `m ≥ 1`, every `U ∈ H(R^{m+1}; k)` is `∂₀ H̃` for some
`H̃ ∈ H(R^{m+1}; k + 1)`. -/
theorem equation_2_3 {n k : ℕ} (hn : 1 ≤ n) {U : MvPolynomial (Option (Fin n)) ℝ}
    (hU : U ∈ solidHarmonicSubmodule n k) :
    ∃ H ∈ solidHarmonicSubmodule n (k + 1), pderiv none H = U := sorry

/-- **[Del07, (2.3)], p. 1052**, the correction `h̃_{k+1}`: for `m ≥ 1` and `U_k ∈ H(R^{m+1}; k)`,
there is a unique real homogeneous polynomial `u′_{k−1}` of degree `k − 1` in `R^m` with
`Δₓ(x² u′_{k−1}) = ∂₀U_k(0, x)`, `x² = −|x|²`; for `k = 0` it is `u′ = 0`. -/
theorem equation_2_3_correction {n k : ℕ} (hn : 1 ≤ n) {U : MvPolynomial (Option (Fin n)) ℝ}
    (hU : U ∈ solidHarmonicSubmodule n k) :
    ∃! u : MvPolynomial (Fin n) ℝ, u.IsHomogeneous (k - 1) ∧
      scalarLaplacian (-(∑ j, X j ^ 2) * u) =
        aeval (fun v : Option (Fin n) => Option.elim v (0 : MvPolynomial (Fin n) ℝ) X)
          (pderiv none U) := sorry

/-- **[Del07, (2.3)], p. 1052**: for `U_k ∈ H(R^{m+1}; k)` and `h̃_{k+1} = x² u′_{k−1}` as in
`equation_2_3_correction`, `H̃_{k+1}(x) = ∫₀^{x₀} U_k(t, x) dt − h̃_{k+1}(x)` is a solid harmonic
of degree `k + 1` with `∂₀H̃_{k+1} = U_k`. -/
theorem equation_2_3_formula {n k : ℕ} {U : MvPolynomial (Option (Fin n)) ℝ}
    (hU : U ∈ solidHarmonicSubmodule n k) {u : MvPolynomial (Fin n) ℝ}
    (hu : u.IsHomogeneous (k - 1))
    (hΔ : scalarLaplacian (-(∑ j, X j ^ 2) * u) =
      aeval (fun v : Option (Fin n) => Option.elim v (0 : MvPolynomial (Fin n) ℝ) X)
        (pderiv none U)) :
    ∃ H ∈ solidHarmonicSubmodule n (k + 1),
      (∀ y : Option (Fin n) → ℝ, eval y H =
        (∫ t in (0 : ℝ)..y none, eval (Function.update y none t) U) -
          eval (fun j => y (some j)) (-(∑ j, X j ^ 2) * u)) ∧
      pderiv none H = U := sorry

/-- **[Del07, the algorithm, p. 1053]**: for a basis `U` of `H(R^{m+1}; k)`, lifts `Ũ` with
`∂₀ Ũ_p = U_p` in `H(R^{m+1}; k + 1)` and a basis `W` of `H(R^m; k + 1)`, `Ũ ∪ W` is a basis of
`H(R^{m+1}; k + 1)`. -/
theorem algorithm {n k : ℕ} {ι κ : Type*} (U : Module.Basis ι ℝ (solidHarmonicSubmodule n k))
    (Ũ : ι → solidHarmonicSubmodule n (k + 1))
    (hŨ : ∀ p, pderiv none (Ũ p : MvPolynomial (Option (Fin n)) ℝ) = U p)
    (W : Module.Basis κ ℝ (scalarHarmonicSubmodule n (k + 1))) :
    ∃ b : Module.Basis (ι ⊕ κ) ℝ (solidHarmonicSubmodule n (k + 1)),
      ∀ i, (b i : MvPolynomial (Option (Fin n)) ℝ) =
        Sum.elim (fun p => (Ũ p : MvPolynomial (Option (Fin n)) ℝ))
          (fun q => rename some (W q : MvPolynomial (Fin n) ℝ)) i := sorry

/-- **[Del07, the algorithm, p. 1053]**, its second half: for a basis `U` of `H(R^{m+1}; k)`, lifts
`Ũ` with `∂₀ Ũ_p = U_p` in `H(R^{m+1}; k + 1)` and a basis `W` of `H(R^m; k + 1)`,
`D̄ₓ(Ũ ∪ W)` is a basis of `M⁺(R^{m+1}; R ⊕ ē₀R_{0,m}; k)`. -/
theorem algorithm_monogenic {n k : ℕ} {ι κ : Type*}
    (U : Module.Basis ι ℝ (solidHarmonicSubmodule n k))
    (Ũ : ι → solidHarmonicSubmodule n (k + 1))
    (hŨ : ∀ p, pderiv none (Ũ p : MvPolynomial (Option (Fin n)) ℝ) = U p)
    (W : Module.Basis κ ℝ (scalarHarmonicSubmodule n (k + 1))) :
    ∃ b : Module.Basis (ι ⊕ κ) ℝ (paravectorMonogenicSubmodule n k),
      ∀ i, (b i : CKPolynomial n) = ckConjugateDirac (CKPolynomial.ofMvPolynomial
        (Sum.elim (fun p => (Ũ p : MvPolynomial (Option (Fin n)) ℝ))
          (fun q => rename some (W q : MvPolynomial (Fin n) ℝ)) i)) := sorry

/-- **[Del07, §2, Remark 1], pp. 1053–1054**: for `k ≥ 1`, `W(2; k) = {Re zᵏ, Im zᵏ}`,
`z = x₁ + i x₂`, is a basis of `H(R²; k)`. -/
theorem remark_1 {k : ℕ} (hk : 1 ≤ k) :
    ∃ b : Module.Basis (Fin 2) ℝ (scalarHarmonicSubmodule 2 k),
      ∀ i, (b i : MvPolynomial (Fin 2) ℝ) = ![planeRe k, planeIm k] i := sorry

/-! ### §3 -/

/-- **[Del07, (3.3)], p. 1054**: the harmonic potential `H̃_α` of `V_α`, `|α| = k` — the
`H ∈ H(R^{m+1}; k + 1)` with `D̄ₓ H = V_α` — is `H̃_α(x₀, x) = ∫₀^{x₀} u_α(t, x) dt`. -/
theorem equation_3_3 {n k : ℕ} (α : HomogeneousExponent n k) {H : MvPolynomial (Option (Fin n)) ℝ}
    (hH : H ∈ solidHarmonicSubmodule n (k + 1))
    (hD : ckConjugateDirac (CKPolynomial.ofMvPolynomial H) = ckFueterMonomial 1 α.1)
    (y : Option (Fin n) → ℝ) :
    eval y H = ∫ t in (0 : ℝ)..y none,
      eval (Function.update y none t) (ckCoord ∅ (ckFueterMonomial 1 α.1)) := sorry

/-- **[Del07, (3.4)], p. 1055**: `u_α = ∑ₗ x₀^{2l}/(2l)! (−Δₓ)ˡ x^α`. -/
theorem equation_3_4 {n k : ℕ} (α : HomogeneousExponent n k) :
    ckCoord ∅ (ckFueterMonomial 1 α.1) =
      ∑ l ∈ Finset.range (k + 1), C ((-1) ^ l / ((2 * l).factorial : ℝ)) * X none ^ (2 * l) *
        rename some (scalarLaplacian^[l] (monomial α.1 1)) := sorry

/-- **[Del07, (3.5)], p. 1055**: `H̃_α = ∑ₗ x₀^{2l+1}/(2l+1)! (−Δₓ)ˡ x^α` is the harmonic
potential of `V_α`: a solid harmonic of degree `k + 1` with `D̄ₓ H̃_α = V_α`. -/
theorem equation_3_5 {n k : ℕ} (α : HomogeneousExponent n k) :
    (∑ l ∈ Finset.range (k + 1), C ((-1) ^ l / ((2 * l + 1).factorial : ℝ)) *
        X none ^ (2 * l + 1) * rename some (scalarLaplacian^[l] (monomial α.1 1))) ∈
        solidHarmonicSubmodule n (k + 1) ∧
      ckConjugateDirac (CKPolynomial.ofMvPolynomial
        (∑ l ∈ Finset.range (k + 1), C ((-1) ^ l / ((2 * l + 1).factorial : ℝ)) *
          X none ^ (2 * l + 1) * rename some (scalarLaplacian^[l] (monomial α.1 1)))) =
        ckFueterMonomial 1 α.1 := sorry

/-- **[Del07, (3.6)], p. 1055**: the `eⱼ`-coordinate of the vector part of `V_α` is
`−∑ₗ x₀^{2l+1}/(2l+1)! ∂ⱼ (−Δₓ)ˡ x^α`. -/
theorem equation_3_6 {n k : ℕ} (α : HomogeneousExponent n k) (j : Fin n) :
    ckCoord {j} (ckFueterMonomial 1 α.1) =
      -∑ l ∈ Finset.range (k + 1), C ((-1) ^ l / ((2 * l + 1).factorial : ℝ)) *
        X none ^ (2 * l + 1) * rename some (pderiv j (scalarLaplacian^[l] (monomial α.1 1))) := sorry

/-- **[Del07, (3.7)], p. 1056**: `dim M⁺(R^{m+1}; R ⊕ e₀R_{0,m}; k) = N(m + 1; k + 1) =
K(m, k) + K(m, k + 1)`, `K(m, k)` the number of `α ∈ ℕᵐ` with `|α| = k`. -/
theorem equation_3_7 (n k : ℕ) :
    Module.finrank ℝ (paravectorMonogenicSubmodule n k) =
        Module.finrank ℝ (solidHarmonicSubmodule n (k + 1)) ∧
      Module.finrank ℝ (paravectorMonogenicSubmodule n k) =
        Nat.card (HomogeneousExponent n k) + Nat.card (HomogeneousExponent n (k + 1)) := sorry

/-- **[Del07, Lemma 3.1], p. 1056**, in degree `k + 1`: the `u_β`, `|β| = k + 1`, are linearly
independent. -/
theorem lemma_3_1 (n k : ℕ) :
    LinearIndependent ℝ fun β : HomogeneousExponent n (k + 1) =>
      ckCoord ∅ (ckFueterMonomial 1 β.1) := sorry

/-- **[Del07, Lemma 3.1], p. 1056**, in degree `0`: the single `u₀ = 1` is linearly independent
(the `Literature` file states the degrees `k + 1`). -/
theorem lemma_3_1_zero (n : ℕ) :
    LinearIndependent ℝ fun α : HomogeneousExponent n 0 => ckCoord ∅ (ckFueterMonomial 1 α.1) := sorry

/-- **[Del07, Corollary 3.2], p. 1056**: the `H̃_α`, `|α| = k`, are linearly independent. -/
theorem corollary_3_2 (n k : ℕ) :
    LinearIndependent ℝ fun α : HomogeneousExponent n k =>
      ∑ l ∈ Finset.range (k + 1), C ((-1) ^ l / ((2 * l + 1).factorial : ℝ)) *
        X none ^ (2 * l + 1) * rename some (scalarLaplacian^[l] (monomial α.1 1)) := sorry

/-- **[Del07, Lemma 3.3], p. 1056**: the `D̄ₓ V_β`, `|β| = k + 1`, are linearly independent. -/
theorem lemma_3_3 (n k : ℕ) :
    LinearIndependent ℝ fun β : HomogeneousExponent n (k + 1) =>
      ckConjugateDirac (ckFueterMonomial 1 β.1) := sorry

/-- **[Del07, Theorem 3.4], p. 1057**: for `m ≥ 1`, `B_k ∪ D̄ₓ B_{k+1}` — the `V_α`, `|α| = k`, and
the `D̄ₓ V_β`, `|β| = k + 1` — is a basis of `M⁺(R^{m+1}; R ⊕ e₀R_{0,m}; k)`. -/
theorem theorem_3_4 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ b : Module.Basis (HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1)) ℝ
        (paravectorMonogenicSubmodule n k),
      ∀ i, (b i : CKPolynomial n) =
        Sum.elim (fun α : HomogeneousExponent n k => ckFueterMonomial 1 α.1)
          (fun β : HomogeneousExponent n (k + 1) => ckConjugateDirac (ckFueterMonomial 1 β.1)) i := sorry

/-- **[Del07, p. 1057]**: `H*_β = 2u_β` is the harmonic potential of `D̄ₓ V_β`, `|β| = k + 1`: a
solid harmonic of degree `k + 1` with `D̄ₓ H*_β = D̄ₓ V_β`. -/
theorem potential_conjugateDirac {n k : ℕ} (β : HomogeneousExponent n (k + 1)) :
    (2 : ℝ) • ckCoord ∅ (ckFueterMonomial 1 β.1) ∈ solidHarmonicSubmodule n (k + 1) ∧
      ckConjugateDirac (CKPolynomial.ofMvPolynomial ((2 : ℝ) • ckCoord ∅ (ckFueterMonomial 1 β.1)))
        = ckConjugateDirac (ckFueterMonomial 1 β.1) := sorry

/-- **[Del07, Theorem 3.5], pp. 1057–1058**: for `m ≥ 1`, `(H̃_α, ∂₀ H̃_β : |α| = k, |β| = k + 1)`
is a basis of `H(R^{m+1}; k + 1)`, `H̃_α` the potential (3.5) of `V_α`. -/
theorem theorem_3_5 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ b : Module.Basis (HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1)) ℝ
        (solidHarmonicSubmodule n (k + 1)),
      ∀ i, (b i : MvPolynomial (Option (Fin n)) ℝ) =
        Sum.elim (fun α : HomogeneousExponent n k => rieszPotentialClosedForm k α.1)
          (fun β : HomogeneousExponent n (k + 1) =>
            pderiv none (rieszPotentialClosedForm (k + 1) β.1)) i := sorry

/-- **[Del07, Remark 3], p. 1058**: for `|α| = k`,
`Re(V_{α+e_l} ē₀ e_l) = (α_l + 1) ∑ⱼ x₀^{2j+1}/(2j+1)! (−Δₓ)ʲ x^α = (α_l + 1) H̃_α`. -/
theorem remark_3 {n k : ℕ} (α : HomogeneousExponent n k) (l : Fin n) :
    -ckCoord {l} (ckFueterMonomial 1 (α.1 + Finsupp.single l 1)) =
      ((α.1 l : ℝ) + 1) • rieszPotentialClosedForm k α.1 := sorry

/-- **[Del07, Remark 3], p. 1058**, the rephrased Theorem 3.5: for each `l`,
`{Re(V_{α+e_l} ē₀ e_l), Re V_β : |α| = k, |β| = k + 1}` is a basis of `H(R^{m+1}; k + 1)`. -/
theorem remark_3_basis {n : ℕ} (l : Fin n) (k : ℕ) :
    ∃ b : Module.Basis (HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1)) ℝ
        (solidHarmonicSubmodule n (k + 1)),
      ∀ i, (b i : MvPolynomial (Option (Fin n)) ℝ) =
        Sum.elim (fun α : HomogeneousExponent n k =>
            -ckCoord {l} (ckFueterMonomial 1 (α.1 + Finsupp.single l 1)))
          (fun β : HomogeneousExponent n (k + 1) => ckCoord ∅ (ckFueterMonomial 1 β.1)) i := sorry

/-- **[Del07, Remark 3], p. 1058**, in the plane: with `z₁ = x₁ − x₀ ē₀e₁`, `Re z₁^{k+1}` and
`Re(z₁^{k+1} ē₀e₁)` are a basis of `H(R²; k + 1)`. -/
theorem remark_3_plane (k : ℕ) :
    ∃ b : Module.Basis (Fin 2) ℝ (solidHarmonicSubmodule 1 (k + 1)),
      ∀ i, (b i : MvPolynomial (Option (Fin 1)) ℝ) =
        ![ckCoord ∅ (ckFueterVariable 0 ^ (k + 1)),
          -ckCoord {0} (ckFueterVariable 0 ^ (k + 1))] i := sorry

/-- **[Del07, Remark 4], p. 1058**: through `Cl_{0,2} ≅ ℍ`, `F` is monogenic at `p` iff its
`ℍ`-valued image is annihilated by the Fueter operator `∂₀ + i∂₁ + j∂₂`. -/
theorem remark_4 {F : ℝ × EuclideanPoint 2 → EuclideanCliffordAlgebra 2} {p : ℝ × EuclideanPoint 2}
    (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    smoothCKDirac F p = 0 ↔ quaternionFueter (fun q => cliffordQuaternionEquiv (F q)) p = 0 := sorry

/-- **[Del07, Remark 5], p. 1059**: in `R³`, `D̄ₓ Y/√(n + 1)` for the standard orthonormal
spherical harmonics `Y = U⁰_{n+1}, U^m_{n+1}, V^m_{n+1}` is a basis of
`M⁺(R³; R ⊕ ē₀R_{0,2}; n)`, orthonormal for the real part of `(f, g)_B = ∫_B f̄ g`. -/
theorem remark_5 (k : ℕ) :
    ∃ b : Module.Basis (StandardIndex (k + 1)) ℝ (euclideanParavectorMonogenicSubmodule 2 k),
      (∀ i, (b i : CliffordPolynomial 3) =
        polynomialRightMul (cliffordConj (euclideanCliffordGenerator 0))
          ((√((k : ℝ) + 1))⁻¹ • polynomialDirac
            (CliffordPolynomial.ofMvPolynomial (standardOrthonormalHarmonic (k + 1) i)))) ∧
      ∀ i j, cliffordScalarCoord 3 (gegenbauerInner 0 (b i) (b j)) = if i = j then 1 else 0 := sorry

/-- **[Del07, Remark 6], p. 1059**: the Fueter polynomials `F^l_n`, `l ≤ n`, and the
`F^l_n ē₀e₁ + F^{l−1}_n ē₀e₂`, `l ≤ n + 1`, are a basis of `M⁺(R³; R ⊕ e₀R_{0,2}; n)`. -/
theorem remark_6 (k : ℕ) :
    ∃ b : Module.Basis (Fin (k + 1) ⊕ Fin (k + 2)) ℝ (paravectorMonogenicSubmodule 2 k),
      ∀ i, (b i : CKPolynomial 2) =
        Sum.elim (fun l : Fin (k + 1) => quaternionicFueter k l)
          (fun l : Fin (k + 2) => quaternionicFueterPair k l) i := sorry

/-- **[Del07, Remark 7 (i)], p. 1060**, corrected: for real harmonics `sⱼ` of degree `k + 1` whose
restrictions are an orthonormal basis of the spherical harmonics on `S^m`, the `√(2k + m + 3) sⱼ`
are a basis of `H(R^{m+1}; k + 1)`, orthonormal for the real part of `(f, g)_B`. -/
theorem remark_7_i {m k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → MvPolynomial (Fin (m + 1)) ℝ} (hs : ∀ i, s i ∈ scalarHarmonicSubmodule (m + 1) (k + 1))
    (hON : ∀ i j, sphereScalarInner
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule (m + 1) (k + 1))) :
    ∃ b : Module.Basis ι ℝ (scalarHarmonicSubmodule (m + 1) (k + 1)),
      (∀ i, (b i : MvPolynomial (Fin (m + 1)) ℝ) = √(2 * (k : ℝ) + m + 3) • s i) ∧
      ∀ i j, cliffordScalarCoord (m + 1) (gegenbauerInner 0
        (CliffordPolynomial.ofMvPolynomial (b i : MvPolynomial (Fin (m + 1)) ℝ))
        (CliffordPolynomial.ofMvPolynomial (b j : MvPolynomial (Fin (m + 1)) ℝ))) =
          if i = j then 1 else 0 := sorry

/-- **[Del07, Remark 7 (ii)], p. 1060**, corrected: for `sⱼ` as in (i), the `∂ₓ sⱼ/√(k + 1)` are a
basis of `M⁺(R^{m+1}; R_{0,m+1}; k)`, orthonormal for the real part of `(f, g)_B`. -/
theorem remark_7_ii {m k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → MvPolynomial (Fin (m + 1)) ℝ} (hs : ∀ i, s i ∈ scalarHarmonicSubmodule (m + 1) (k + 1))
    (hON : ∀ i j, sphereScalarInner
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule (m + 1) (k + 1))) :
    ∃ b : Module.Basis ι ℝ (vectorMonogenicSubmodule (m + 1) k),
      (∀ i, (b i : CliffordPolynomial (m + 1)) =
        (√((k : ℝ) + 1))⁻¹ • polynomialDirac (CliffordPolynomial.ofMvPolynomial (s i))) ∧
      ∀ i j, cliffordScalarCoord (m + 1) (gegenbauerInner 0 (b i) (b j)) = if i = j then 1 else 0 := sorry

/-- **[Del07, Remark 7 (iii)], p. 1060**, corrected: for `sⱼ` as in (i), the
`P*ⱼ = (∂ₓ sⱼ/√(k + 1)) ē₀` are a basis of `M⁺(R^{m+1}; R ⊕ ē₀R_{0,m}; k)`, orthonormal for the
real part of `(f, g)_B`. -/
theorem remark_7_iii {m k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → MvPolynomial (Fin (m + 1)) ℝ} (hs : ∀ i, s i ∈ scalarHarmonicSubmodule (m + 1) (k + 1))
    (hON : ∀ i j, sphereScalarInner
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (sphericalHarmonicSubmodule (m + 1) (k + 1))) :
    ∃ b : Module.Basis ι ℝ (euclideanParavectorMonogenicSubmodule m k),
      (∀ i, (b i : CliffordPolynomial (m + 1)) =
        polynomialRightMul (cliffordConj (euclideanCliffordGenerator 0))
          ((√((k : ℝ) + 1))⁻¹ • polynomialDirac (CliffordPolynomial.ofMvPolynomial (s i)))) ∧
      ∀ i j, cliffordScalarCoord (m + 1) (gegenbauerInner 0 (b i) (b j)) = if i = j then 1 else 0 := sorry

/-- **[Del07, p. 1055]**: the Fueter polynomial `F_α = (1/k!) ∑_{σ ∈ S} z_{σ(l₁)} ⋯ z_{σ(l_k)}`,
`zⱼ = xⱼ − x₀ē₀eⱼ`, of the sequence `(l₁, …, l_k)` attached to `α`, `|α| = k`, is `V_α/α!`; `S` is
read as the distinct rearrangements of the sequence, the `s : {1, …, k} → {1, …, m}` taking each
value `j` exactly `αⱼ` times (with all `k!` permutations the sum would be `α!` times larger). -/
theorem fueter_eq_inv_factorial_smul {n k : ℕ} (α : HomogeneousExponent n k) :
    ((k.factorial : ℝ)⁻¹ • ∑ s ∈ Finset.univ.filter
        (fun s : Fin k → Fin n => ∑ i, Finsupp.single (s i) 1 = α.1),
      (List.ofFn fun i => CKPolynomial.spatialCoordinate (s i) -
        CKPolynomial.tmul (euclideanCliffordGenerator (s i)) (X none)).prod) =
      (α.1.prod fun _ a => (a.factorial : ℝ))⁻¹ • ckFueterMonomial 1 α.1 := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[Del07, (3.5)], p. 1055**, as printed: `H̃_α = ∑ₗ x^{2l+1}/(2l+1)! (−Δₓ)ˡ x^α` with `x` the
paravector fails; for `|α| = 0` and `m ≥ 1` the sum is `x`, which no real-valued `H` (in particular
not `H̃_α`) equals. -/
theorem equation_3_5_printed {n : ℕ} (hn : 0 < n) (α : HomogeneousExponent n 0)
    (H : MvPolynomial (Option (Fin n)) ℝ) :
    CKPolynomial.ofMvPolynomial H ≠
      ∑ l ∈ Finset.range (0 + 1), CKPolynomial.ofMvPolynomial
        (C ((-1) ^ l / ((2 * l + 1).factorial : ℝ))) * ckPosition n ^ (2 * l + 1) *
          CKPolynomial.ofMvPolynomial (rename some (scalarLaplacian^[l] (monomial α.1 1))) := sorry

/-- **[Del07, Remark 7 (i)], p. 1060**, as printed: for a real harmonic `s` of degree `k + 1` with
`∫_{S^m} s² = 1`, `√(2k + m + 1) s`, here `√(n + 2d − 2) s` with `n = m + 1`, `d = k + 1`, is not
normalized for the real part of `(f, g)_B`. -/
theorem remark_7_i_printed {m k : ℕ} {s : MvPolynomial (Fin (m + 1)) ℝ}
    (hs : s ∈ scalarHarmonicSubmodule (m + 1) (k + 1))
    (h1 : sphereScalarInner (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial s))
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial s)) = 1) :
    cliffordScalarCoord (m + 1) (gegenbauerInner 0
      (Real.sqrt (((m + 1 : ℕ) : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2) • CliffordPolynomial.ofMvPolynomial s)
      (Real.sqrt (((m + 1 : ℕ) : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2) •
        CliffordPolynomial.ofMvPolynomial s)) ≠ 1 := sorry

/-- **[Del07, Remark 7 (ii)], p. 1060**, as printed: for `s` as in (i) and `m ≥ 1`,
`√((2k + m + 1)/(k + 1)) ∂ₓ s`, here `√((n + 2d − 2)/d) ∂ₓ s`, is not normalized for the real part
of `(f, g)_B`. -/
theorem remark_7_ii_printed {m k : ℕ} (hm : 1 ≤ m) {s : MvPolynomial (Fin (m + 1)) ℝ}
    (hs : s ∈ scalarHarmonicSubmodule (m + 1) (k + 1))
    (h1 : sphereScalarInner (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial s))
      (sphereRestrict (m + 1) (CliffordPolynomial.ofMvPolynomial s)) = 1) :
    cliffordScalarCoord (m + 1) (gegenbauerInner 0
      (Real.sqrt ((((m + 1 : ℕ) : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2) / ((k + 1 : ℕ) : ℝ)) •
        polynomialDirac (CliffordPolynomial.ofMvPolynomial s))
      (Real.sqrt ((((m + 1 : ℕ) : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2) / ((k + 1 : ℕ) : ℝ)) •
        polynomialDirac (CliffordPolynomial.ofMvPolynomial s))) ≠ 1 := sorry

end CliffordAnalysis.Comparator.Del07
