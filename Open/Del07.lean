/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.RieszPotentialIntegral
public import CliffordAnalysis.Ball.HarmonicOrthonormalBasis
public import CliffordAnalysis.CK.FueterMonomial
public import CliffordAnalysis.CK.SolidHarmonicLift

/-!
# [Del07], the open results

The results of [Del07] that `CliffordAnalysis/Literature/Del07.lean` does not yet state, stated as
the paper states them and proved by `sorry`: the specification of what is left.  The setting is
that file's: the vector-valued results in the paper's own model, real polynomials on `ℝ^{m+1}`
with values in `Cl_{0,m+1}` (`polynomialDirac`, `cliffordVectorField`), the paravector-valued
ones in the library's CK model, `Cl_{0,m}`-valued polynomials in `(x₀, x)` with `Dₓ = ∂₀ + ∂ₓ`
(`ckDirac`) and `D̄ₓ = ∂₀ − ∂ₓ` (`ckConjugateDirac`), the paper's `ē₀eⱼ` read as `eⱼ`; the library's
`n` is the paper's `m`, `V_α` is `ckFueterMonomial 1 α`, `H(R^{m+1}; k)` is `solidHarmonicSubmodule`
in the CK model and `scalarHarmonicSubmodule (m + 1)` in the paper's.  As there, everything is
stated for polynomials, the paper's subject.  When a result here is proved, it moves to the
`Literature` file (decision D24).

This module is not part of the library: it lives in the `Open` library, outside the default build
target, and nothing imports it.

Not stated here: (1.5), (1.6) and (3.1), which the paper quotes from its references [3], [4] and
[7] (as the `Literature` file, which does not restate them); (3.1) would also need the dimension of
`M⁺(k)` as a right `R_{0,m+1}`-module, which the library does not define.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace CliffordAnalysis.Del07.Open

/-- **[Del07, (1.3)], p. 1049**: a vector field `F = ∑ᵢ eᵢ Fᵢ`, `F⃗ = (F₀, F₁, …, F_m)`, is
monogenic, `∂ₓF = 0`, iff `div F⃗ = 0` and `curl F⃗ = 0`; the library proves `⟹` only
(`div_curl_of_polynomialDirac_cliffordVectorField_eq_zero`). -/
theorem equation_1_3 {m : ℕ} (F : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ) :
    polynomialDirac (cliffordVectorField F) = 0 ↔
      ∑ i, pderiv i (F i) = 0 ∧ ∀ i j, pderiv i (F j) = pderiv j (F i) :=
  sorry

/-- **[Del07, (2.1)], p. 1051**, the closed form: for `m ≥ 1`,
`N(m + 1; k + 1) = dim H(R^{m+1}; k + 1) = (m + 2k + 1)(m + k − 1)!/((m − 1)!(k + 1)!)`. -/
theorem equation_2_1_closed_form {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (Module.finrank ℝ (scalarHarmonicSubmodule (m + 1) (k + 1)) : ℝ) =
      ((m + 2 * k + 1 : ℕ) * (m + k - 1).factorial : ℝ) /
        ((m - 1).factorial * (k + 1).factorial : ℝ) :=
  sorry

/-- **[Del07, (2.3)], p. 1052**, the correction `h̃_{k+1}`: for `m ≥ 1` and `U_k ∈ H(R^{m+1}; k)`,
there is a unique real homogeneous polynomial `u′_{k−1}` of degree `k − 1` in `R^m` with
`Δₓ(x² u′_{k−1}) = ∂₀U_k(0, x)`, `x² = −|x|²`; for `k = 0` it is `u′ = 0`. -/
theorem equation_2_3_correction {n k : ℕ} (hn : 1 ≤ n) {U : MvPolynomial (Option (Fin n)) ℝ}
    (hU : U ∈ solidHarmonicSubmodule n k) :
    ∃! u : MvPolynomial (Fin n) ℝ, u.IsHomogeneous (k - 1) ∧
      scalarLaplacian (-(∑ j, X j ^ 2) * u) =
        aeval (fun v : Option (Fin n) => Option.elim v (0 : MvPolynomial (Fin n) ℝ) X)
          (pderiv none U) :=
  sorry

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
      pderiv none H = U :=
  sorry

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
          (fun q => rename some (W q : MvPolynomial (Fin n) ℝ)) i)) :=
  sorry

/-- **[Del07, p. 1055]**: the Fueter polynomial `F_α = (1/k!) ∑_{σ ∈ S} z_{σ(l₁)} ⋯ z_{σ(l_k)}`,
`zⱼ = xⱼ − x₀ē₀eⱼ`, of the sequence `(l₁, …, l_k)` attached to `α`, `|α| = k`, is `V_α/α!`; `S` is
read as the distinct rearrangements of the sequence, the `s : {1, …, k} → {1, …, m}` taking each
value `j` exactly `αⱼ` times (with all `k!` permutations the sum would be `α!` times larger). -/
theorem fueter_eq_inv_factorial_smul {n k : ℕ} (α : HomogeneousExponent n k) :
    ((k.factorial : ℝ)⁻¹ • ∑ s ∈ Finset.univ.filter
        (fun s : Fin k → Fin n => ∑ i, Finsupp.single (s i) 1 = α.1),
      (List.ofFn fun i => CKPolynomial.spatialCoordinate (s i) -
        CKPolynomial.tmul (euclideanCliffordGenerator (s i)) (X none)).prod) =
      (α.1.prod fun _ a => (a.factorial : ℝ))⁻¹ • ckFueterMonomial 1 α.1 :=
  sorry

/-- **[Del07, Lemma 3.1], p. 1056**, in degree `0`: the single `u₀ = 1` is linearly independent
(the `Literature` file states the degrees `k + 1`). -/
theorem lemma_3_1_zero (n : ℕ) :
    LinearIndependent ℝ fun α : HomogeneousExponent n 0 => ckCoord ∅ (ckFueterMonomial 1 α.1) :=
  sorry

end CliffordAnalysis.Del07.Open
