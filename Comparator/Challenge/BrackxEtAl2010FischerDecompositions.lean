/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.SphericalHarmonics.UnitaryInvariantPolynomial
public import CliffordAnalysis.Spherical.HarmonicPolynomialComplexIrreducibility
public import CliffordAnalysis.Spherical.SpinorMonogenicInequivalence
public import CliffordAnalysis.Spherical.Spin.PinInvariantPolynomial
public import CliffordAnalysis.Hermitian.SpinorDegreeDimension

/-!
# The comparator challenge: [BDS10]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2010FischerDecompositions.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis TensorProduct

namespace CliffordAnalysis.Comparator.BDS10

/-! ### §2: Clifford algebra, the basics -/

/-- **[BDS10, §2], p. 3**: `e_α² = −1` and `e_α e_β + e_β e_α = 0` for `α ≠ β`, as
`e_α e_β + e_β e_α = −2δ_{αβ}`. -/
theorem section_2_relations {m : ℕ} (α β : Fin m) :
    euclideanCliffordGenerator α * euclideanCliffordGenerator β +
        euclideanCliffordGenerator β * euclideanCliffordGenerator α =
      if α = β then -2 else 0 := sorry

/-- **[BDS10, §2], p. 3**: for `m ≥ 1` every `s ∈ Pin(m)` is a product `ω₁ ⋯ ω_k` of unit
vectors. -/
theorem section_2_pin {m : ℕ} (hm : 0 < m) (s : pinGroup (euclideanQuadraticForm m)) :
    ∃ w : List (Fin m → ℝ), (∀ u ∈ w, ∑ k, u k ^ 2 = 1) ∧
      (s : EuclideanCliffordAlgebra m) =
        (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod := sorry

/-- **[BDS10, §2], p. 3**: for `m ≥ 1` every `s ∈ Spin(m)` is a product `ω₁ ⋯ ω_{2k}` of an even
number of unit vectors. -/
theorem section_2_spin {m : ℕ} (hm : 0 < m) (s : spinGroup (euclideanQuadraticForm m)) :
    ∃ w : List (Fin m → ℝ), Even w.length ∧ (∀ u ∈ w, ∑ k, u k ^ 2 = 1) ∧
      (s : EuclideanCliffordAlgebra m) =
        (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod := sorry

/-- **[BDS10, §2], p. 3**: `Spin(m)` covers `SO(m)`: every `g ∈ SO(m)` is `X ↦ s_g X s_g⁻¹` for some
`s_g ∈ Spin(m)` (`spinOrthogonal s`, the matrix of `X ↦ s X s̄`, `s̄ = s⁻¹`). -/
theorem section_2_covering {m : ℕ} (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).det = 1) :
    ∃ s : spinGroup (euclideanQuadraticForm m), spinOrthogonal s = A := sorry

/-- **[BDS10, §2], p. 4**: `[∂, L(s)] = 0` for the `L`-representation `L(s) F(X) = s F(s⁻¹ X s)`,
`s ∈ Pin(m)` ("a similar observation applies to `Pin(E)`"), `s⁻¹ = s̄`. -/
theorem section_2_dirac_L {m : ℕ} (s : pinGroup (euclideanQuadraticForm m))
    (f : CliffordPolynomial m) :
    polynomialDirac (pinActionLinear s f) = pinActionLinear s (polynomialDirac f) := sorry

/-- **[BDS10, §2], p. 4**: `[∂, H(s)] = 0` for the `H`-representation
`H(s) F(X) = s F(s⁻¹ X s) s⁻¹`, `s ∈ Spin(m)`. -/
theorem section_2_dirac_H {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (f : CliffordPolynomial m) :
    polynomialDirac (spinConj s f) = spinConj s (polynomialDirac f) := sorry

/-! ### §3–§4: the Fischer decompositions; §7: dimensional analysis -/

/-- **[BDS10, (4)], p. 7**, with (1), p. 1, degree by degree (the display after (4)): for `m ≥ 1`,
`P_k(ℝ^m) = ⨁_{p=0}^{⌊k/2⌋} r^{2p} H_{k−2p}(ℝ^m)`, the pieces independent and spanning. -/
theorem equation_4 {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (radialHarmonicPiece n d) ∧
      ⨆ j, radialHarmonicPiece n d j =
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ d := sorry

/-- **[BDS10, (4)], p. 7**, the irreducibility: every `O(m)`-invariant subspace of `H_k(ℝ^m)` is
`0` or `H_k(ℝ^m)`; read for real-valued polynomials. -/
theorem equation_4_irreducible {n k : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hV : V ≤ scalarHarmonicSubmodule n k)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ V →
      scalarLinearSubst (orthogonalMatrix A) p ∈ V) :
    V = ⊥ ∨ V = scalarHarmonicSubmodule n k := sorry

/-- **[BDS10, (4)], p. 7**, the inequivalence: for `k ≠ l`, a linear map `H_k(ℝ^m) → H_l(ℝ^m)`
commuting with `O(m)` is zero; read for real-valued polynomials. -/
theorem equation_4_inequivalent {n k l : ℕ} (hkl : k ≠ l)
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (hT : ∀ p ∈ scalarHarmonicSubmodule n k, T p ∈ scalarHarmonicSubmodule n l)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ scalarHarmonicSubmodule n k →
      T (scalarLinearSubst (orthogonalMatrix A) p) = scalarLinearSubst (orthogonalMatrix A) (T p)) :
    ∀ p ∈ scalarHarmonicSubmodule n k, T p = 0 := sorry

/-- **[BDS10, §3], p. 7**: for `n ≥ 1`, the polynomials on `ℝ^{2n}` invariant under
`O_J(2n) = {G ∈ O(2n) : GJ = JG} ≅ U(n)`, `J = [[0, 1ₙ], [−1ₙ, 0]]`, have the basis
`1, r², r⁴, …`; read for real-valued polynomials. -/
theorem section_3_unitary_invariant {n : ℕ} (hn : 1 ≤ n) (p : MvPolynomial (Fin (2 * n)) ℝ) :
    (∀ A : Matrix.orthogonalGroup (Fin (2 * n)) ℝ,
        (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) *
            Matrix.of (fun i j : Fin (2 * n) =>
              if (j : ℕ) = i + n then (1 : ℝ) else if (i : ℕ) = j + n then -1 else 0) =
          Matrix.of (fun i j : Fin (2 * n) =>
              if (j : ℕ) = i + n then (1 : ℝ) else if (i : ℕ) = j + n then -1 else 0) *
            (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) →
        scalarLinearSubst (orthogonalMatrix A) p = p) ↔
      ∃ (N : ℕ) (c : ℕ → ℝ),
        p = ∑ j ∈ Finset.range N, MvPolynomial.C (c j) * scalarRadiusSq (2 * n) ^ j := sorry

/-- **[BDS10, (6)], p. 9**, with (2), p. 2, degree by degree: for `m ≥ 1`,
`P_k(ℝ^m; Cl_{0,m}) = ⨁_{p=0}^{k} X^p M_{k−p}(ℝ^m; Cl_{0,m})`, the pieces independent and
spanning. -/
theorem equation_6 {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (positionMonogenicPiece n d) ∧
      ⨆ s, positionMonogenicPiece n d s =
        (homogeneousCliffordSubmodule n d).restrictScalars ℝ := sorry

/-- **[BDS10, (7)], p. 9**, with (3), p. 2: for `m ≥ 1`, `H_{k+1} = M_{k+1} ⊕ X M_k`, the sum
direct. -/
theorem equation_7 {n k : ℕ} (hn : 0 < n) :
    homogeneousHarmonicSubmodule n (k + 1) =
        homogeneousMonogenicSubmodule n (k + 1) ⊔
          homogeneousMonogenicPositionSubmodule n k ∧
      Disjoint
        (homogeneousMonogenicSubmodule n (k + 1))
        (homogeneousMonogenicPositionSubmodule n k) := sorry

/-- **[BDS10, p. 9]**, the display after (7): for `m ≥ 1`, `H_k ∈ H_k` and `m + 2k − 2 ≠ 0`, the
first term of `H_k = (1 + X∂/(m + 2k − 2)) H_k − X∂/(m + 2k − 2) H_k` is in `M_k`. -/
theorem equation_7_projection {n k : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousHarmonicSubmodule n k) (hc : (2 * k + n - 2 : ℝ) ≠ 0) :
    f + ((2 * k + n - 2 : ℝ))⁻¹ • polynomialPosition (polynomialDirac f) ∈
      homogeneousMonogenicSubmodule n k := sorry

/-- **[BDS10, §7], p. 17**: `dim P_k(ℝ^m; Cl_{0,m}) = 2^m D^k_m`, `D^k_m = C(m + k − 1, k)`. -/
theorem dim_P (n d : ℕ) :
    Module.finrank ℝ (HomogeneousCliffordPolynomial n d) =
      2 ^ n * (n + d - 1).choose d := sorry

/-- **[BDS10, §7], p. 18**, from (1): for `m ≥ 1` and `k ≥ 2`,
`h_k = dim P_k − dim P_{k−2}`. -/
theorem dim_H {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n (d + 2)) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial n (d + 2)) -
        Module.finrank ℝ (HomogeneousCliffordPolynomial n d) := sorry

/-- **[BDS10, §7], p. 18**, the closed form: for `m ≥ 1` and `k ≥ 2`,
`h_k = 2^m (D^k_m − D^{k−2}_m)`. -/
theorem dim_H_closedForm {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n k) =
      2 ^ n * ((n + k - 1).choose k - (n + k - 3).choose (k - 2)) := sorry

/-- **[BDS10, §7], p. 18**, the second closed form: for `m ≥ 1` and `k ≥ 2`,
`h_k = 2^m (m + 2k − 2)/(m + k − 2) C(m + k − 2, k)` (the paper's
`2ⁿ (2n + 2k − 2)/(2n + k − 2) C(2n + k − 2, k)` on `ℝ^{2n}`). -/
theorem dim_H_closedForm_quotient {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    (Module.finrank ℝ (HomogeneousHarmonicPolynomial n k) : ℝ) =
      2 ^ n * (((n + 2 * k - 2 : ℕ) : ℝ) / ((n + k - 2 : ℕ) : ℝ)) * ((n + k - 2).choose k : ℝ) := sorry

/-- **[BDS10, §7], p. 18**: `h_0 = 2^m` for `m ≥ 1`. -/
theorem dim_H_zero {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n 0) = 2 ^ n := sorry

/-- **[BDS10, §7], p. 18**: `h_1 = 2^m m` for `m ≥ 1` (the paper's `2^{n+1} n` on `ℝ^{2n}`). -/
theorem dim_H_one {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n 1) = 2 ^ n * n := sorry

/-- **[BDS10, §7], p. 18**, from (2): for `m ≥ 1` and `k ≥ 1`,
`m_k = dim P_k − dim P_{k−1}`. -/
theorem dim_M {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n (d + 1)) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial n (d + 1)) -
        Module.finrank ℝ (HomogeneousCliffordPolynomial n d) := sorry

/-- **[BDS10, §7], p. 18**, the closed form: for `m ≥ 1`, `m_k = 2^m D^k_{m−1}`,
`D^k_{m−1} = C(m + k − 2, k)`; `m_0 = 2^m` included. -/
theorem dim_M_closedForm {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n d) =
      2 ^ n * (n + d - 2).choose d := sorry

/-- **[BDS10, §7], p. 18**, in accordance with (7): for `m ≥ 1`,
`dim M_{k+1} + dim M_k = dim H_{k+1}`. -/
theorem dim_M_add_dim_M {n k : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n (k + 1)) +
        Module.finrank ℝ (HomogeneousMonogenicPolynomial n k) =
      Module.finrank ℝ (HomogeneousHarmonicPolynomial n (k + 1)) := sorry


/-! ### §3: complex-valued polynomials -/

/-- **[BDS10, (4)], p. 7**, with (1), p. 1: `P(ℝ^m; ℂ) = ⨁_k ⨁_p r^{2p} H_k(ℝ^m; ℂ)`, an internal
direct sum. -/
theorem equation_4_complex (m : ℕ) : DirectSum.IsInternal (harmonicLayer ℂ m) := sorry

/-- **[BDS10, §3], p. 7**, the display after (4):
`P_k(ℝ^m; ℂ) = ⨁_{p=0}^{⌊k/2⌋} r^{2p} H_{k−2p}(ℝ^m; ℂ)`, the pieces independent and spanning. -/
theorem section_3_P_k_complex (m k : ℕ) :
    iSupIndep (fun p : Fin (k / 2 + 1) => harmonicLayer ℂ m (k - 2 * (p : ℕ), (p : ℕ))) ∧
      ⨆ p : Fin (k / 2 + 1), harmonicLayer ℂ m (k - 2 * (p : ℕ), (p : ℕ)) =
        MvPolynomial.homogeneousSubmodule (Fin m) ℂ k := sorry

/-- **[BDS10, (4)], p. 7**: each `O(m)`-module `H_k(ℝ^m; ℂ)` is irreducible: an `O(m)`-invariant
complex subspace is `0` or `H_k(ℝ^m; ℂ)`. -/
theorem equation_4_complex_irreducible {m k : ℕ} (V : Submodule ℂ (MvPolynomial (Fin m) ℂ))
    (hV : V ≤ harmonicSubmodule ℂ m k)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) p, p ∈ V →
      complexLinearSubst (orthogonalMatrix A) p ∈ V) :
    V = ⊥ ∨ V = harmonicSubmodule ℂ m k := sorry

/-- **[BDS10, (4)], p. 7**: the `H_k(ℝ^m; ℂ)` are mutually inequivalent: for `k ≠ l` a complex
linear map `H_k → H_l` commuting with `O(m)` is zero. -/
theorem equation_4_complex_inequivalent {m k l : ℕ} (hkl : k ≠ l)
    (T : MvPolynomial (Fin m) ℂ →ₗ[ℂ] MvPolynomial (Fin m) ℂ)
    (hT : ∀ p ∈ harmonicSubmodule ℂ m k, T p ∈ harmonicSubmodule ℂ m l)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) p, p ∈ harmonicSubmodule ℂ m k →
      T (complexLinearSubst (orthogonalMatrix A) p) =
        complexLinearSubst (orthogonalMatrix A) (T p)) :
    ∀ p ∈ harmonicSubmodule ℂ m k, T p = 0 := sorry

/-! ### §4: spinor-valued polynomials -/

/-- **[BDS10, §4], p. 8**: `ŝ⁻¹ = s̃` for `s ∈ Pin(m)`, `ŝ` the main involution. -/
theorem section_4_hat_inv {m : ℕ} (s : pinGroup (euclideanQuadraticForm m)) :
    CliffordAlgebra.involute (s : EuclideanCliffordAlgebra m) *
      CliffordAlgebra.reverse (s : EuclideanCliffordAlgebra m) = 1 := sorry

/-- **[BDS10, §4], p. 8**: the `L`-action `L(s) P(X) = s P(ŝ⁻¹ X s)` of `Pin(m)`: since
`ŝ⁻¹ X s = ±s̄ X s`, on polynomials of degree `d` it is `(±1)^d` times `s P(s̄ X s)` (§2). -/
theorem section_4_L_action {m d : ℕ} (s : pinGroup (euclideanQuadraticForm m))
    {f : CliffordPolynomial m} (hf : f ∈ homogeneousCliffordSubmodule m d) :
    pinHatActionLinear s f = pinParity s ^ d • pinActionLinear s f := sorry

/-- **[BDS10, §4], p. 9**, corrected: for `m ≥ 2`, the polynomials invariant under the graded
action `s f₀(ŝ⁻¹ X s) s⁻¹ + s f₁(ŝ⁻¹ X s) ŝ⁻¹` of `Pin(m)` have the basis `1, X, X², …`; read for
`Cl_{0,m}`-valued polynomials. -/
theorem section_4_invariants {m : ℕ} (hm : 2 ≤ m) (f : CliffordPolynomial m) :
    PinGradedInvariantFun (cliffordPolynomialRealize m f) ↔
      ∃ (N : ℕ) (a : ℕ → ℝ), f = ∑ p ∈ Finset.range N,
        polynomialPositionPower p (CliffordPolynomial.ofClifford (algebraMap ℝ _ (a p))) := sorry

/-- **[BDS10, §4], p. 9**: the superalgebra `span(1, X², X⁴, …) ⊕ span(X, X³, X⁵, …)`: `Xᵖ` lies
in the even part for even `p` and in the odd part for odd `p`. -/
theorem section_4_superalgebra {m : ℕ} (x : EuclideanPoint m) (p : ℕ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ p ∈
      CliffordAlgebra.evenOdd (euclideanQuadraticForm m) (p : ZMod 2) := sorry

/-- **[BDS10, (6)], p. 9**, with (2), p. 2, degree by degree, spinor-valued: for `m ≥ 1`,
`P_d(ℝ^m; S) = ⨁_{p=0}^{d} X^p M_{d−p}(ℝ^m; S)`, the pieces independent and spanning. -/
theorem equation_6_spinor {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (d : ℕ) :
    iSupIndep (spinorPositionMonogenicPiece I d) ∧
      ⨆ s, spinorPositionMonogenicPiece I d s = spinorHomogeneousSubmodule I d := sorry

/-- **[BDS10, §4], p. 9**: for `m ≥ 1` and `I` primitive, each `X^p M_k(ℝ^m; S)` is an irreducible
invariant subspace under the action `L(s) P(X) = s P(ŝ⁻¹ X s)` of `Pin(m)`. -/
theorem equation_6_irreducible {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I)
    (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m, ∃ z : ℂ, I * c * I = z • I) {k p : ℕ}
    {V : Submodule ℂ (ComplexCliffordPolynomial m)}
    (hV : V ≤ (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower m p))
    (hL : ∀ s : pinGroup (euclideanQuadraticForm m), ∀ f ∈ V,
      (pinHatActionLinear s).baseChange ℂ f ∈ V) :
    V = ⊥ ∨ V = (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower m p) := sorry

/-- **[BDS10, (6)], p. 9**: the `Pin(m)`-modules `M_k(ℝ^m; S)` are mutually inequivalent, `m ≥ 1`:
for `k ≠ l`, a complex linear map `M_k(S) → M_l(S)` commuting with every `L(s)` is zero. -/
theorem equation_6_inequivalent {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    {k l : ℕ} (hkl : k ≠ l) (T : ComplexCliffordPolynomial m →ₗ[ℂ] ComplexCliffordPolynomial m)
    (hT : ∀ f ∈ spinorMonogenicSubmodule I k, T f ∈ spinorMonogenicSubmodule I l)
    (hA : ∀ s : pinGroup (euclideanQuadraticForm m), ∀ f ∈ spinorMonogenicSubmodule I k,
      T ((pinHatActionLinear s).baseChange ℂ f) = (pinHatActionLinear s).baseChange ℂ (T f)) :
    ∀ f ∈ spinorMonogenicSubmodule I k, T f = 0 := sorry

/-- **[BDS10, (7)], p. 9**, spinor-valued, with (3), p. 2: for `m ≥ 1`,
`H_{k+1}(S) = M_{k+1}(S) ⊕ X M_k(S)`, the sum direct. -/
theorem equation_7_spinor {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (k : ℕ) :
    spinorHarmonicSubmodule I (k + 1) =
        spinorMonogenicSubmodule I (k + 1) ⊔ spinorMonogenicPositionSubmodule I k ∧
      Disjoint (spinorMonogenicSubmodule I (k + 1)) (spinorMonogenicPositionSubmodule I k) := sorry

/-- **[BDS10, (7)], p. 9**: `H_k(ℝ^m; S) = H_k(ℝ^m; ℂ) ⊗ S`, as dimensions, `m ≥ 1`. -/
theorem equation_7_tensor {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (k : ℕ) :
    Module.finrank ℂ (spinorHarmonicSubmodule I k) =
      Module.finrank ℂ (harmonicSubmodule ℂ m k) * Module.finrank ℂ (spinorSpace I) := sorry

/-- **[BDS10, p. 9]**, the display after (7), spinor-valued: for `m ≥ 1` and `H_k ∈ H_k(ℝ^m; S)`,
`H_k = (1 + X∂/(m + 2k − 2)) H_k − X∂/(m + 2k − 2) H_k` with the first term in `M_k(S)` and the
second in `X M_{k−1}(S)`; stated in degree `k + 1`. -/
theorem equation_7_projection_spinor {m k : ℕ} (hm : 0 < m)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m} {f : ComplexCliffordPolynomial m}
    (hf : f ∈ spinorHarmonicSubmodule I (k + 1)) (hc : (2 * ((k + 1 : ℕ) : ℝ) + m - 2) ≠ 0) :
    f + (2 * ((k + 1 : ℕ) : ℝ) + m - 2)⁻¹ •
        complexPolynomialPosition m (complexPolynomialDirac m f) ∈
      spinorMonogenicSubmodule I (k + 1) ∧
    (2 * ((k + 1 : ℕ) : ℝ) + m - 2)⁻¹ • complexPolynomialPosition m (complexPolynomialDirac m f) ∈
      spinorMonogenicPositionSubmodule I k := sorry

/-! ### §7: dimensional analysis, spinor-valued -/

/-- **[BDS10, §7], p. 17**: `dim P_k(ℝ^m; ℂ) = D^k_m = C(m + k − 1, k)`. -/
theorem dim_P_complex (m k : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ k) = (m + k - 1).choose k := sorry

/-- **[BDS10, §7], p. 17**: `dim S = 2ⁿ` on `ℝ^{2n}`, for the spinor space `S = ℂ_{2n} I` of a
primitive idempotent. -/
theorem dim_S {n : ℕ} {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)} (hI0 : I ≠ 0)
    (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) :
    Module.finrank ℂ (spinorSpace I) = 2 ^ n := sorry

/-- **[BDS10, §7], p. 17**: `dim P_k(ℝ^{2n}; S) = 2ⁿ D^k_{2n}`. -/
theorem dim_P_spinor {n : ℕ} {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)} (hI : I * I = I)
    (hI0 : I ≠ 0) (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) (k : ℕ) :
    Module.finrank ℂ (spinorHomogeneousSubmodule I k) = 2 ^ n * (2 * n + k - 1).choose k := sorry

/-- **[BDS10, §7], p. 18**, from (1): `P_k(ℝ^m; S) = H_k(ℝ^m; S) ⊕ r² P_{k−2}(ℝ^m; S)`, `m ≥ 1`,
stated in degree `d + 2`. -/
theorem section_7_harmonic_fischer {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (d : ℕ) :
    spinorHomogeneousSubmodule I (d + 2) =
        spinorHarmonicSubmodule I (d + 2) ⊔
          (spinorHomogeneousSubmodule I d).map (complexPolynomialRadiusSq m) ∧
      Disjoint (spinorHarmonicSubmodule I (d + 2))
        ((spinorHomogeneousSubmodule I d).map (complexPolynomialRadiusSq m)) := sorry

/-- **[BDS10, §7], p. 18**: for `n ≥ 1` and `k ≥ 2`, `h_k = dim P_k − dim P_{k−2}
= 2ⁿ (D^k_{2n} − D^{k−2}_{2n}) = 2ⁿ (2n + 2k − 2)/(2n + k − 2) C(2n + k − 2, k)`. -/
theorem dim_H_spinor {n : ℕ} (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)}
    (hI : I * I = I) (hI0 : I ≠ 0) (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) {k : ℕ}
    (hk : 2 ≤ k) :
    Module.finrank ℂ (spinorHarmonicSubmodule I k) =
        Module.finrank ℂ (spinorHomogeneousSubmodule I k) -
          Module.finrank ℂ (spinorHomogeneousSubmodule I (k - 2)) ∧
      Module.finrank ℂ (spinorHarmonicSubmodule I k) =
        2 ^ n * ((2 * n + k - 1).choose k - (2 * n + (k - 2) - 1).choose (k - 2)) ∧
      (Module.finrank ℂ (spinorHarmonicSubmodule I k) : ℝ) =
        2 ^ n * (((2 * n + 2 * k - 2 : ℕ) : ℝ) / ((2 * n + k - 2 : ℕ) : ℝ)) *
          ((2 * n + k - 2).choose k : ℝ) := sorry

/-- **[BDS10, §7], p. 18**: `h₀ = 2ⁿ`, `h₁ = 2^{n+1} n`. -/
theorem dim_H_spinor_zero_one {n : ℕ} {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)}
    (hI : I * I = I) (hI0 : I ≠ 0) (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) :
    Module.finrank ℂ (spinorHarmonicSubmodule I 0) = 2 ^ n ∧
      Module.finrank ℂ (spinorHarmonicSubmodule I 1) = 2 ^ (n + 1) * n := sorry

/-- **[BDS10, §7], p. 18**, from (2): `P_k(ℝ^m; S) = M_k(ℝ^m; S) ⊕ X P_{k−1}(ℝ^m; S)`, `m ≥ 1`,
stated in degree `d + 1`. -/
theorem section_7_monogenic_fischer {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (d : ℕ) :
    spinorHomogeneousSubmodule I (d + 1) =
        spinorMonogenicSubmodule I (d + 1) ⊔
          (spinorHomogeneousSubmodule I d).map (complexPolynomialPosition m) ∧
      Disjoint (spinorMonogenicSubmodule I (d + 1))
        ((spinorHomogeneousSubmodule I d).map (complexPolynomialPosition m)) := sorry

/-- **[BDS10, §7], p. 18**: for `n ≥ 1` and `k > 0`, `m_k = dim P_k − dim P_{k−1}
= 2ⁿ (D^k_{2n} − D^{k−1}_{2n}) = 2ⁿ D^k_{2n−1} = 2ⁿ C(2n + k − 2, k)`, while `m₀ = h₀ = 2ⁿ`. -/
theorem dim_M_spinor {n : ℕ} (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)}
    (hI : I * I = I) (hI0 : I ≠ 0) (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) :
    (∀ k, 0 < k →
      Module.finrank ℂ (spinorMonogenicSubmodule I k) =
          Module.finrank ℂ (spinorHomogeneousSubmodule I k) -
            Module.finrank ℂ (spinorHomogeneousSubmodule I (k - 1)) ∧
        Module.finrank ℂ (spinorMonogenicSubmodule I k) =
          2 ^ n * ((2 * n + k - 1).choose k - (2 * n + (k - 1) - 1).choose (k - 1)) ∧
        Module.finrank ℂ (spinorMonogenicSubmodule I k) =
          2 ^ n * ((2 * n - 1) + k - 1).choose k ∧
        Module.finrank ℂ (spinorMonogenicSubmodule I k) = 2 ^ n * (2 * n + k - 2).choose k) ∧
      Module.finrank ℂ (spinorMonogenicSubmodule I 0) = 2 ^ n ∧
      Module.finrank ℂ (spinorMonogenicSubmodule I 0) =
        Module.finrank ℂ (spinorHarmonicSubmodule I 0) := sorry

/-- **[BDS10, §7], p. 18**, in accordance with (7): for `n ≥ 1` and `k ≥ 2`,
`dim M_k + dim M_{k−1} = 2ⁿ (D^k_{2n} − D^{k−2}_{2n}) = dim H_k`. -/
theorem dim_M_add_dim_M_spinor {n : ℕ} (hn : 0 < n)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)} (hI : I * I = I) (hI0 : I ≠ 0)
    (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank ℂ (spinorMonogenicSubmodule I k) +
        Module.finrank ℂ (spinorMonogenicSubmodule I (k - 1)) =
      2 ^ n * ((2 * n + k - 1).choose k - (2 * n + (k - 2) - 1).choose (k - 2)) ∧
    Module.finrank ℂ (spinorMonogenicSubmodule I k) +
        Module.finrank ℂ (spinorMonogenicSubmodule I (k - 1)) =
      Module.finrank ℂ (spinorHarmonicSubmodule I k) := sorry

/-- **[BDS10, §7], p. 18**, in accordance with (7), every degree: for `m ≥ 1`,
`dim H_{k+1}(S) = dim M_{k+1}(S) + dim M_k(S)`. -/
theorem dim_M_add_dim_M_spinor_succ {m : ℕ} (hm : 0 < m)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m} (hI : I * I = I) (k : ℕ) :
    Module.finrank ℂ (spinorHarmonicSubmodule I (k + 1)) =
      Module.finrank ℂ (spinorMonogenicSubmodule I (k + 1)) +
        Module.finrank ℂ (spinorMonogenicSubmodule I k) := sorry

/-! ### Hermitean Clifford analysis (§§2–3, 5–6) -/

/-- **[BDS10, §2], pp. 5–6**: the Witt basis `𝔣ⱼ = ½(eⱼ − i e_{n+j})`, `𝔣ⱼ† = −½(eⱼ + i e_{n+j})`,
the Grassmann relations `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0 = 𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ†` and the duality
`𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ`. -/
theorem section_2_witt {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))
    (j k : Fin n) :
    S.witt j = (1 / 2 : ℂ) • (S.G (Fin.castAdd n j) - Complex.I • S.G (Fin.natAdd n j)) ∧
    S.wittDagger j = -((1 / 2 : ℂ) • (S.G (Fin.castAdd n j) + Complex.I • S.G (Fin.natAdd n j))) ∧
    S.witt j * S.witt k + S.witt k * S.witt j = 0 ∧
    S.wittDagger j * S.wittDagger k + S.wittDagger k * S.wittDagger j = 0 ∧
    S.witt j * S.wittDagger k + S.wittDagger k * S.witt j = if j = k then 1 else 0 := sorry

/-- **[BDS10, §2], p. 6**: `X = z − z†`, `∂ = 2(∂_z† − ∂_z)`, `∂_J = −2i(∂_z† + ∂_z)` (equivalently
`2∂_z† = ½∂ + (i/2)∂_J`, `2∂_z = −½∂ + (i/2)∂_J`), `z² = (z†)² = ∂_z² = (∂_z†)² = 0`,
`Δ = 4(∂_z∂_z† + ∂_z†∂_z)` and `z z† + z† z = |z|²`. -/
theorem section_2_hermitean {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) :
    S.pos = S.hz - S.hzDagger ∧ S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
    S.twistedDirac = (-2 * Complex.I) • (S.hDiracDagger + S.hDirac) ∧
    S.hz * S.hz = 0 ∧ S.hzDagger * S.hzDagger = 0 ∧ S.hDirac * S.hDirac = 0 ∧
    S.hDiracDagger * S.hDiracDagger = 0 ∧
    S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) ∧
    S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq := sorry

/-- **[BDS10, (5)], p. 8**: `P(ℝ^{2n}; ℂ) = ⨁_{p,a,b} r^{2p} H_{a,b}`, for `n ≥ 1`. -/
theorem equation_5 {n : ℕ} (hn : 0 < n) :
    ⨆ x : ℕ × ℕ × ℕ, hPolyRadial ℂ n x.1 x.2.1 x.2.2 = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ => hPolyRadial ℂ n x.1 x.2.1 x.2.2 := sorry

section Hermitean

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n))

/-- **[BDS10, §2], p. 6**: `h`-monogenicity, `∂F = 0 = ∂_J F`, is `∂_z F = 0 = ∂_z† F`. -/
theorem section_2_h_monogenic (F : HPoly A n) :
    (hPolyDW 𝔊).dirac • F = 0 ∧ (hPolyDW 𝔊).twistedDirac • F = 0 ↔
      (hPolyDW 𝔊).hDirac • F = 0 ∧ (hPolyDW 𝔊).hDiracDagger • F = 0 := sorry

/-- **[BDS10, §5], p. 10**: `P(ℝ^{2n}; S) = ⨁_{a,b} ⨁_{v=0}^{n} P^{(v)}_{a,b}`: the pieces are
independent, span, and `P_{a,b} = ⨁_{v=0}^{n} P^{(v)}_{a,b}`. -/
theorem section_5_decomposition :
    DirectSum.IsInternal (fun x : ℤ × ℤ × ℤ => hPolySpin 𝔊 x.1 x.2.1 x.2.2) ∧
    ∀ a b : ℤ, hPolyHom A n a b ≤ ⨆ v ∈ Finset.Icc 0 (n : ℤ), hPolySpin 𝔊 a b v := sorry

/-- **[BDS10, §5], p. 10**, the Fischer decomposition of [BDeSES10]: the polynomials of degree
`(k, l)` are the direct sum of the `M_{·,·,j}` and the `w_s^{(i)} M_{·,·,j}`. -/
theorem section_5_fischer [FiniteDimensional ℂ A] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (k l : ℤ) :
    ⨆ x : ℕ × Bool × ℕ, hPolyWordPiece 𝔊 k l x.1 x.2.1 x.2.2 = hPolyHom A n k l ∧
      iSupIndep fun x : ℕ × Bool × ℕ => hPolyWordPiece 𝔊 k l x.1 x.2.1 x.2.2 := sorry

/-- **[BDS10, (8)], p. 11**: `H^{(v)}_{a,b} = M^{(v)}_{a,b} ⊕ z M^{(v−1)}_{a−1,b} ⊕
z† M^{(v+1)}_{a,b−1} ⊕ (z z†/(b − 1 + v) − z† z/(a − 1 + n − v)) M^{(v)}_{a−1,b−1}`, reduced to
`z z† M` when `b − 1 + v = 0` and to `z† z M` when `a − 1 + n − v = 0`. -/
theorem equation_8 (a b v : ℤ) :
    hHarmSpin 𝔊 a b v = hMonSpin 𝔊 a b v ⊔ (hMonSpin 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz ⊔
      (hMonSpin 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger ⊔
        (hMonSpin 𝔊 (a - 1) (b - 1) v).map (hTop 𝔊 a b v) ∧
    ∀ {x₁ x₂ x₃ x₄ : HPoly A n}, x₁ ∈ hMonSpin 𝔊 a b v →
      x₂ ∈ (hMonSpin 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz →
      x₃ ∈ (hMonSpin 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger →
      x₄ ∈ (hMonSpin 𝔊 (a - 1) (b - 1) v).map (hTop 𝔊 a b v) → x₁ + x₂ + x₃ + x₄ = 0 →
        x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 := sorry

/-- **[BDS10, §5], p. 11**: for `v = 0` `h`-monogenicity means holomorphy (`b = 0`), for `v = n`
anti-holomorphy (`a = 0`). -/
theorem section_5_holomorphic (a b : ℤ) :
    (b ≠ 0 → hMonSpin 𝔊 a b 0 = ⊥) ∧ (a ≠ 0 → hMonSpin 𝔊 a b n = ⊥) := sorry

/-- **[BDS10, §5], p. 11, `v = 0`**: `H^{(0)}_{a,0} = M^{(0)}_{a,0}`,
`H^{(0)}_{a,1} = z† M^{(1)}_{a,0} ⊕ z z† M^{(0)}_{a−1,0}`, `H^{(0)}_{a,b} = z† M^{(1)}_{a,b−1}`
(`b ≠ 0, 1`). -/
theorem section_5_v_zero (a b : ℤ) :
    hHarmSpin 𝔊 a 0 0 = hMonSpin 𝔊 a 0 0 ∧
    hHarmSpin 𝔊 a 1 0 = (hMonSpin 𝔊 a 0 1).map (hPolyDW 𝔊).hzDagger ⊔
      (hMonSpin 𝔊 (a - 1) 0 0).map ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) ∧
    (b ≠ 0 → b ≠ 1 → hHarmSpin 𝔊 a b 0 = (hMonSpin 𝔊 a (b - 1) 1).map (hPolyDW 𝔊).hzDagger) := sorry

/-- **[BDS10, §5], p. 11, `v = n`** (`n ≥ 1`): `H^{(n)}_{0,b} = M^{(n)}_{0,b}`,
`H^{(n)}_{1,b} = z M^{(n−1)}_{0,b} ⊕ z† z M^{(n)}_{0,b−1}`, `H^{(n)}_{a,b} = z M^{(n−1)}_{a−1,b}`
(`a ≠ 0, 1`). -/
theorem section_5_v_n (hn : 0 < n) (a b : ℤ) :
    hHarmSpin 𝔊 0 b n = hMonSpin 𝔊 0 b n ∧
    hHarmSpin 𝔊 1 b n = (hMonSpin 𝔊 0 b (n - 1)).map (hPolyDW 𝔊).hz ⊔
      (hMonSpin 𝔊 0 (b - 1) n).map ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) ∧
    (a ≠ 0 → a ≠ 1 → hHarmSpin 𝔊 a b n = (hMonSpin 𝔊 (a - 1) b (n - 1)).map (hPolyDW 𝔊).hz) := sorry

/-- **[BDS10, (9)], p. 12**: a polynomial of degree `k` is the sum of its components
`P^{(v)}_{a,k−a}`, `a ≤ k`, `v ≤ n`; `∂_z` maps `P^{(v)}_{a,b}` to `P^{(v−1)}_{a−1,b}` and `∂_z†`
to `P^{(v+1)}_{a,b−1}`. -/
theorem equation_9 {k : ℤ} {f : HPoly A n} (hf : f ∈ hPolyDeg A n k) :
    f = ∑ a ∈ Finset.Icc 0 k, ∑ v ∈ Finset.Icc 0 (n : ℤ), hComp 𝔊 (a, k - a, v) f ∧
    (∀ x, hComp 𝔊 x f ∈ hPolySpin 𝔊 x.1 x.2.1 x.2.2) ∧
    ∀ {a b v : ℤ} {g : HPoly A n}, g ∈ hPolySpin 𝔊 a b v →
      (hPolyDW 𝔊).hDirac g ∈ hPolySpin 𝔊 (a - 1) b (v - 1) ∧
        (hPolyDW 𝔊).hDiracDagger g ∈ hPolySpin 𝔊 a (b - 1) (v + 1) := sorry

/-- **[BDS10, Lemma 1], p. 12**: on each `P_{a,b}` monogenicity and `h`-monogenicity coincide. -/
theorem lemma_1 {a b : ℤ} {f : HPoly A n} (hf : f ∈ hPolyHom A n a b) :
    (hPolyDW 𝔊).dirac f = 0 ↔ (hPolyDW 𝔊).hDirac f = 0 ∧ (hPolyDW 𝔊).hDiracDagger f = 0 := sorry

/-- **[BDS10, (10)], p. 12**: `⨁_{a ≤ k} ⨁_{v ≤ n} M^{(v)}_{a,k−a} ⊂ HM_k ⊂ M_k`. -/
theorem equation_10 (k : ℤ) :
    (⨆ a ∈ Finset.Icc 0 k, ⨆ v ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) v) ≤
        hHMonDeg 𝔊 k ∧ hHMonDeg 𝔊 k ≤ hMonDeg 𝔊 k := sorry

/-- **[BDS10, Proposition 1], p. 12**: `HM_k = Ker ∂̃_z = Ker ∂̃_z† = ⨁_{a=0}^{k} ⨁_{v=0}^{n}
M^{(v)}_{a,k−a}`, the sum direct. -/
theorem proposition_1 (k : ℤ) :
    hHMonDeg 𝔊 k = hMonDeg 𝔊 k ⊓ LinearMap.ker (hPolyDW 𝔊).hDirac ∧
    hHMonDeg 𝔊 k = hMonDeg 𝔊 k ⊓ LinearMap.ker (hPolyDW 𝔊).hDiracDagger ∧
    hHMonDeg 𝔊 k = ⨆ a ∈ Finset.Icc 0 k, ⨆ v ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) v ∧
    iSupIndep fun x : ℤ × ℤ × ℤ => hMonSpin 𝔊 x.1 x.2.1 x.2.2 := sorry

/-- **[BDS10, Remark 1], p. 13**: the components of a spherical monogenic are in `Ker ∂_z∂_z†`
and in `Ker ∂_z†∂_z`. -/
theorem remark_1 {k : ℤ} {f : HPoly A n} (hf : f ∈ hMonDeg 𝔊 k) (x : ℤ × ℤ × ℤ) :
    (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger (hComp 𝔊 x f)) = 0 ∧
      (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac (hComp 𝔊 x f)) = 0 := sorry

/-- **[BDS10, Lemma 2, (11)], p. 13**: for `M_k ∈ M_k` with components `P^{(v)}_{a,b}`:
`∂_z P^{(1)}_{a+1,k−a−1} = 0`, `∂_z† P^{(n−1)}_{a,k−a} = 0`,
`∂_z P^{(v+1)}_{a+1,k−a−1} = ∂_z† P^{(v−1)}_{a,k−a} ∈ M^{(v)}_{a,k−a−1}`, and
`Im ∂̃_z ⊂ ⨁_{a=0}^{k−1} ⨁_{v=1}^{n−1} M^{(v)}_{a,k−a−1}`. -/
theorem lemma_2 {k : ℤ} {f : HPoly A n} (hf : f ∈ hMonDeg 𝔊 k) (a v : ℤ) :
    (hPolyDW 𝔊).hDirac (hComp 𝔊 (a + 1, k - a - 1, 1) f) = 0 ∧
    (hPolyDW 𝔊).hDiracDagger (hComp 𝔊 (a, k - a, n - 1) f) = 0 ∧
    ((hPolyDW 𝔊).hDirac (hComp 𝔊 (a + 1, k - a - 1, v + 1) f) =
        (hPolyDW 𝔊).hDiracDagger (hComp 𝔊 (a, k - a, v - 1) f) ∧
      (hPolyDW 𝔊).hDirac (hComp 𝔊 (a + 1, k - a - 1, v + 1) f) ∈ hMonSpin 𝔊 a (k - a - 1) v) ∧
    (hMonDeg 𝔊 k).map (hPolyDW 𝔊).hDirac ≤
      ⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ v ∈ Finset.Icc 1 ((n : ℤ) - 1), hMonSpin 𝔊 a (k - a - 1) v := sorry

/-- **[BDS10, Lemma 3], p. 14**: for `φ ∈ M^{(v)}_{a,k−a−1}` and nonzero denominators,
`ψ = (z/(a + n − v) + z†/(k − a − 1 + v)) φ` is in `M_k` with `∂_z ψ = ∂_z† ψ = φ`; with the
anticommutators `{∂_z, z} = E_z + n − β^c`, `{∂_z, z†} = 0 = {∂_z†, z}`,
`{∂_z†, z†} = E_{z†} + β^c` (`β = n − β^c`). -/
theorem lemma_3 {k a v : ℤ} {φ : HPoly A n} (hφ : φ ∈ hMonSpin 𝔊 a (k - a - 1) v)
    (h₁ : (a : ℂ) + n - v ≠ 0) (h₂ : (k : ℂ) - a - 1 + v ≠ 0) :
    (hPsi 𝔊 k a v φ ∈ hMonDeg 𝔊 k ∧ (hPolyDW 𝔊).hDirac (hPsi 𝔊 k a v φ) = φ ∧
      (hPolyDW 𝔊).hDiracDagger (hPsi 𝔊 k a v φ) = φ) ∧
    ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hDirac + (hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz =
        (hPolyDW 𝔊).spinEuler + (hPolyDW 𝔊).hEuler ∧
      (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hDirac + (hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hzDagger = 0 ∧
      (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hDiracDagger + (hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hz = 0 ∧
      (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hDiracDagger +
          (hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger =
        ((n : Module.End ℂ (HPoly A n)) - (hPolyDW 𝔊).spinEuler) + (hPolyDW 𝔊).hEulerDagger) := sorry

/-- **[BDS10, Proposition 2], p. 14**: `Im ∂̃_z = Im ∂̃_z† = ⨁_{a=0}^{k−1} ⨁_{v=1}^{n−1}
M^{(v)}_{a,k−a−1}`. -/
theorem proposition_2 (k : ℤ) :
    (hMonDeg 𝔊 k).map (hPolyDW 𝔊).hDirac = (hMonDeg 𝔊 k).map (hPolyDW 𝔊).hDiracDagger ∧
    (hMonDeg 𝔊 k).map (hPolyDW 𝔊).hDirac =
      ⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ v ∈ Finset.Icc 1 ((n : ℤ) - 1), hMonSpin 𝔊 a (k - a - 1) v := sorry

/-- **[BDS10, Theorem 1, (12)], p. 15**: `M_k = (⨁_{a=0}^{k} ⨁_{v=0}^{n} M^{(v)}_{a,k−a}) ⊕
⨁_{a=0}^{k−1} ⨁_{v=1}^{n−1} (z/(a + n − v) + z†/(k − a − 1 + v)) M^{(v)}_{a,k−a−1}`, every sum
direct. -/
theorem theorem_1 (k : ℤ) :
    hMonDeg 𝔊 k = hHMonDeg 𝔊 k ⊔ hPsiSum 𝔊 k ∧ Disjoint (hHMonDeg 𝔊 k) (hPsiSum 𝔊 k) ∧
    hHMonDeg 𝔊 k = ⨆ a ∈ Finset.Icc 0 k, ⨆ v ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) v ∧
    iSupIndep (fun x : ℤ × ℤ × ℤ => hMonSpin 𝔊 x.1 x.2.1 x.2.2) ∧
    iSupIndep fun x : {x : ℤ × ℤ //
        x.1 ∈ Finset.Icc 0 (k - 1) ∧ x.2 ∈ Finset.Icc 1 ((n : ℤ) - 1)} =>
      (hMonSpin 𝔊 x.1.1 (k - x.1.1 - 1) x.1.2).map (hPsi 𝔊 k x.1.1 x.1.2) := sorry

/-- **[BDS10, §6], p. 15**, the projections of Theorem 1: for the component `P^{(v)}_{a,k−a}` of
`M_k ∈ M_k`, `g^{(v−1)}_{a−1,k−a} = ∂_z P^{(v)}_{a,k−a}`,
`g^{(v+1)}_{a,k−a−1} = ∂_z† P^{(v)}_{a,k−a}` and
`f^{(v)}_{a,k−a} = (1 − z∂_z/(a + n − v) − z†∂_z†/(k − a + v)) P^{(v)}_{a,k−a}` are spherical
Hermitean monogenics. -/
theorem theorem_1_projection {k : ℤ} {f : HPoly A n} (hf : f ∈ hMonDeg 𝔊 k) (a v : ℤ) :
    (hPolyDW 𝔊).hDirac (hComp 𝔊 (a, k - a, v) f) ∈ hMonSpin 𝔊 (a - 1) (k - a) (v - 1) ∧
    (hPolyDW 𝔊).hDiracDagger (hComp 𝔊 (a, k - a, v) f) ∈ hMonSpin 𝔊 a (k - a - 1) (v + 1) ∧
    hComp 𝔊 (a, k - a, v) f -
        ((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDirac (hComp 𝔊 (a, k - a, v) f)) -
        ((k : ℂ) - a + v)⁻¹ •
          (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger (hComp 𝔊 (a, k - a, v) f)) ∈
      hMonSpin 𝔊 a (k - a) v := sorry

/-- **[BDS10, §6], pp. 16–17**, (8) from (7) and (12), with the projections: for
`H ∈ H^{(v)}_{a,b}`, `k = a + b`, `u = (∂_z† ∧ ∂_z) H/(k + n − 1)`,
`G₁ = (∂_z − z†/(b − 1 + v) ∂_z† ∧ ∂_z) H/(a + n − v)`,
`G₂ = (∂_z† + z/(a − 1 + n − v) ∂_z† ∧ ∂_z) H/(b + v)` and
`f = H − z G₁ − z† G₂ − (z z†/(b − 1 + v) − z† z/(a − 1 + n − v)) u` are in
`M^{(v)}_{a−1,b−1}`, `M^{(v−1)}_{a−1,b}`, `M^{(v+1)}_{a,b−1}`, `M^{(v)}_{a,b}`. -/
theorem section_6_projection_8 {a b v : ℤ} {H : HPoly A n} (hH : H ∈ hHarmSpin 𝔊 a b v) :
    ((a : ℂ) + b + n - 1)⁻¹ • (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H) ∈
        hMonSpin 𝔊 (a - 1) (b - 1) v ∧
    ((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac H - ((b : ℂ) - 1 + v)⁻¹ •
        (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H))) ∈
        hMonSpin 𝔊 (a - 1) b (v - 1) ∧
    ((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger H + ((a : ℂ) - 1 + n - v)⁻¹ •
        (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H))) ∈
        hMonSpin 𝔊 a (b - 1) (v + 1) ∧
    H - (hPolyDW 𝔊).hz (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac H - ((b : ℂ) - 1 + v)⁻¹ •
        (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H)))) -
      (hPolyDW 𝔊).hzDagger (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger H +
        ((a : ℂ) - 1 + n - v)⁻¹ •
          (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H)))) -
      hTop 𝔊 a b v (((a : ℂ) + b + n - 1)⁻¹ •
        (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H)) ∈ hMonSpin 𝔊 a b v := sorry

end Hermitean

/-! ### §7: the Hermitean dimensions, in `ℂ[z, zᶜ] ⊗ ℂ_{2n}` with `S = ℂ_{2n} I` -/

section HermiteanDimensions

variable {n : ℕ}

/-- **[BDS10, §7], p. 17**: `dim S^{(v)} = C(n, v)`, `S^{(v)}` the part of `S = ℂ_{2n} I` where
`β` acts as `n − v`. -/
theorem dim_S_v {v : ℕ} (hv : v ≤ n) :
    Module.finrank ℂ (spinorPart (complexEucGens (n + n)) (complexEucGens (n + n)).hermIdem v) =
      n.choose v := sorry

/-- **[BDS10, §7], p. 17**: `dim P^{(v)}_{a,b} = D^a_n D^b_n dim S^{(v)} = C(n, v) D^a_n D^b_n`,
`D^a_n = C(n + a − 1, a)`. -/
theorem dim_P_v {v : ℕ} (hv : v ≤ n) (a b : ℕ) :
    Module.finrank ℂ ↥(hPolySpin (complexEucGens (n + n)) a b v ⊓
        hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) =
      (n + a - 1).choose a * (n + b - 1).choose b *
        Module.finrank ℂ (spinorPart (complexEucGens (n + n)) (complexEucGens (n + n)).hermIdem v) ∧
    Module.finrank ℂ ↥(hPolySpin (complexEucGens (n + n)) a b v ⊓
        hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) =
      n.choose v * (n + a - 1).choose a * (n + b - 1).choose b := sorry

/-- **[BDS10, §7], p. 18**, from (4) of [BDeSES10]: for `n ≥ 1` and `a, b > 0`,
`h^{(v)}_{a,b} = dim H^{(v)}_{a,b}(ℝ^{2n}; S) = C(n, v) (D^a_n D^b_n − D^{a−1}_n D^{b−1}_n)`. -/
theorem dim_H_v (hn : 0 < n) {v : ℕ} (hv : v ≤ n) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Module.finrank ℂ ↥(hHarmSpin (complexEucGens (n + n)) a b v ⊓
        hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) =
      n.choose v * ((n + a - 1).choose a * (n + b - 1).choose b -
        (n + (a - 1) - 1).choose (a - 1) * (n + (b - 1) - 1).choose (b - 1)) := sorry

/-- **[BDS10, §7], p. 18, (13), corrected**: from (8), for `a, b ≥ 0`, `0 ≤ v ≤ n`,
`h^{(v)}_{a,b} = m^{(v)}_{a,b} + m^{(v−1)}_{a−1,b} + m^{(v+1)}_{a,b−1} + m^{(v)}_{a−1,b−1}`, the
last term dropped when `b − 1 + v = 0` or `a − 1 + n − v = 0`. -/
theorem equation_13 {a b v : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv0 : 0 ≤ v) (hvn : v ≤ n) :
    Module.finrank ℂ ↥(hHarmSpin (complexEucGens (n + n)) a b v ⊓
        hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) =
      Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) a b v ⊓
          hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) +
        Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) (a - 1) b (v - 1) ⊓
          hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) +
        Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) a (b - 1) (v + 1) ⊓
          hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) +
        (if b - 1 + v = 0 ∨ a - 1 + n - v = 0 then 0 else
          Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) (a - 1) (b - 1) v ⊓
            hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem)) := sorry

/-- **[BDS10, §7], p. 20**: for `n ≥ 1` and `0 < v < n`,
`m^{(v)}_{a,b} = (a + b + n)/(a + n − v) · C(b + v − 1, b) C(b + n − 1, n − v − 1) C(a + n − 1, a)`,
the closed form the paper obtains from the Weyl dimension formula with hook numbers and checks
against (13). -/
theorem section_7_closed_form (hn : 0 < n) {a b v : ℕ} (hv : 0 < v) (hvn : v < n) :
    (Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) a b v ⊓
        hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) : ℚ) =
      ((a : ℚ) + b + n) / ((a : ℚ) + n - v) * ((b + v - 1).choose b : ℚ) *
        ((b + n - 1).choose (n - v - 1) : ℚ) * ((a + n - 1).choose a : ℚ) := sorry

/-- **[BDS10, §7], p. 20**: `m^{(0)}_{a,0} = dim P^{(0)}_{a,0} = D^a_n = C(a + n − 1, a)` and
`m^{(n)}_{0,b} = dim P^{(n)}_{0,b} = D^b_n = C(b + n − 1, b)`, `n ≥ 1`. -/
theorem section_7_zero_top (hn : 0 < n) (a b : ℕ) :
    Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) a 0 0 ⊓
        hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) = (a + n - 1).choose a ∧
      Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) 0 b n ⊓
        hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) = (b + n - 1).choose b := sorry

end HermiteanDimensions

/-! ### Errata -/

/-- **[BDS10, §4], p. 9, as printed — false**: for `m ≥ 1`, the polynomials invariant under
`[s · f](X) = s f(ŝ⁻¹ X s) ŝ⁻¹` are not those with basis `1, X, X², …`: `1` is not invariant,
`e₁ · 1 · ê₁⁻¹ = −1`.  Corrected in `section_4_invariants`. -/
theorem section_4_invariants_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ f : CliffordPolynomial m, PinInvariantFunPrinted (cliffordPolynomialRealize m f) ↔
      ∃ (N : ℕ) (a : ℕ → ℝ), f = ∑ p ∈ Finset.range N,
        polynomialPositionPower p (CliffordPolynomial.ofClifford (algebraMap ℝ _ (a p))) := sorry

/-- **[BDS10, §7], p. 18, (13) as printed — false**: for `n ≥ 1`, `h^{(v)}_{a,b} =
m^{(v)}_{a,b} + m^{(v−1)}_{a−1,b} + m^{(v+1)}_{a,b−1} + m^{(v)}_{a−1,b−1}` fails at `a = b = 1`,
`v = 0`, where the last term counts `z z† M^{(0)}_{0,0}`, which is `{0}`, with
`m^{(0)}_{0,0} = 1`.  Corrected in `equation_13`. -/
theorem equation_13_printed {n : ℕ} (hn : 0 < n) :
    ¬ ∀ a b v : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ v → v ≤ n →
      Module.finrank ℂ ↥(hHarmSpin (complexEucGens (n + n)) a b v ⊓
          hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) =
        Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) a b v ⊓
            hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) +
          Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) (a - 1) b (v - 1) ⊓
            hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) +
          Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) a (b - 1) (v + 1) ⊓
            hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) +
          Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) (a - 1) (b - 1) v ⊓
            hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) := sorry

end CliffordAnalysis.Comparator.BDS10
