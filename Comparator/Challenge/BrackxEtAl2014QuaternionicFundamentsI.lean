/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Quaternionic.QuaternionicSpin
public import CliffordAnalysis.Quaternionic.QuaternionicDiracInvariance
public import CliffordAnalysis.Quaternionic.SymplecticSpinorModules
public import ClassicalAnalysis.Algebra.QuaternionicLinear

/-!
# The comparator challenge: [BDeSELS14]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2014QuaternionicFundamentsI.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Finset Module Matrix

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

open scoped Quaternion

namespace CliffordAnalysis.Comparator.BDeSELS14

/-! ## §2: Clifford algebra -/

/-- **[BDeSELS14, (1)], p. 2**: `eₐ e_b + e_b eₐ = −2δ_{ab}` in `ℝ_{0,m}`. -/
theorem display_1 {m : ℕ} (a b : Fin m) :
    euclideanCliffordGenerator a * euclideanCliffordGenerator b +
      euclideanCliffordGenerator b * euclideanCliffordGenerator a = if a = b then -2 else 0 := sorry

/-! ## §3.1: the complex structure -/

section ComplexStructure

variable {m n : ℕ}

/-- **[BDeSELS14, p. 3]**: `γ_p = α_{2p} ∘ β_p` sends `q = q₀ + q₁i + q₂j + q₃k` to
`(q₀, q₁, q₂, q₃)`. -/
theorem display_p3_gamma {p : ℕ} (q : Fin p → ℍ[ℝ]) (j : Fin p) :
    quaternionToRealVec p q (0, Fin.castAdd p j) = (q j).re ∧
      quaternionToRealVec p q (1, Fin.castAdd p j) = (q j).imI ∧
      quaternionToRealVec p q (0, Fin.natAdd p j) = (q j).imJ ∧
      quaternionToRealVec p q (1, Fin.natAdd p j) = (q j).imK := sorry

/-- **[BDeSELS14, p. 3] as printed** fails: `γ_p(q₀ + q₁i + q₂j + q₃ik, …) = (q₀, q₁, q₂, q₃, …)`
cannot hold, `ik = −j`: for `(q₀, q₁, q₂, q₃) = (0, 0, 0, 1)` the quaternion is `−j`, whose last
coordinate is `0`. The intended quaternion is `q₀ + q₁i + q₂j + q₃k`. -/
theorem display_p3_gamma_printed :
    ¬ ∀ q₀ q₁ q₂ q₃ : ℝ, quaternionToRealVec 1 (fun _ => (⟨q₀, q₁, q₂, 0⟩ : ℍ[ℝ]) +
      q₃ • ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 0, 1⟩)) (1, Fin.natAdd 1 0) = q₃ := sorry

/-- **[BDeSELS14, p. 3]**: the diagram of `φ_{2p}`, `α(z A) = α(z) φ(A)`. -/
theorem display_p3_phi (z : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    complexToRealVec m (z ᵥ* A) = complexToRealVec m z ᵥ* complexToRealBlock A := sorry

/-- **[BDeSELS14, p. 3]**: the diagram of `φ_{2p} ∘ ψ_p`, `γ_p(q A) = γ_p(q) φ_{2p}(ψ_p(A))`. -/
theorem display_p3_phi_psi {p : ℕ} (q : Fin p → ℍ[ℝ]) (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) :
    quaternionToRealVec p (q ᵥ* A) = quaternionToRealVec p q ᵥ* complexToRealBlock
      (quaternionicToComplex p A) := sorry

/-- **[BDeSELS14, p. 3]**: `φ_{2p}` is multiplicative and `ψ_p` is injective. -/
theorem display_p3_homomorphisms {p : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ) :
    complexToRealBlock (U * V) = complexToRealBlock U * complexToRealBlock V ∧
      Function.Injective (quaternionicToComplex p) := sorry

/-- **[BDeSELS14, Definition 1], p. 4**: `I_{4p} = φ_{2p}(iE)`, `I_{4p}² = −E`, `I_{4p} ∈ SO(4p)`. -/
theorem definition_1_complex :
    complexToRealBlock (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) = standardComplexStructure m ∧
      standardComplexStructure m * standardComplexStructure m = -1 ∧
      standardComplexStructure m ∈ specialOrthogonalGroup (Fin 2 × Fin m) ℝ := sorry

/-- **[BDeSELS14, Proposition 1], p. 4**: a real matrix is complex linear iff
`α⁻¹ ∘ T_B ∘ α` is `ℂ`-linear iff `B` commutes with `I_{4p}`. -/
theorem proposition_1 (B : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) :
    [B ∈ Set.range complexToRealBlock,
      ∀ (c : ℂ) (z : Fin m → ℂ), (complexToRealVec m).symm (complexToRealVec m (c • z) ᵥ* B) =
        c • (complexToRealVec m).symm (complexToRealVec m z ᵥ* B),
      B * standardComplexStructure m = standardComplexStructure m * B].TFAE := sorry

/-- **[BDeSELS14, Proposition 2], p. 4**: `φ_{2p}(U(2p)) = SO_I(4p)`. -/
theorem proposition_2 :
    complexToRealBlock '' (unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) =
      {B | ∃ A ∈ specialOrthogonalJ (standardComplexStructure m), A.1 = B} := sorry

/-- **[BDeSELS14, Proposition 3], p. 5**, the matrix half: `φ_{2p}(u(2p)) = so_I(4p)`. -/
theorem proposition_3 :
    complexToRealBlock '' {U : Matrix (Fin m) (Fin m) ℂ | Uᴴ = -U} =
      {B | Bᵀ = -B ∧ B * standardComplexStructure m = standardComplexStructure m * B} := sorry

/-- **[BDeSELS14, Proposition 3], p. 5**, the bivector half: `spin_I(4p) ≅ so_I(4p)`, a bivector
commutes with `σ_I` iff its skew map commutes with `I_{4p}`. -/
theorem proposition_3_spin {B : EuclideanCliffordAlgebra (n + n)}
    (hB : B ∈ euclideanGrade (n + n) 2) :
    Commute B (sigmaI n) ↔ bivectorAdRaw (n + n) B * complexI n = complexI n * bivectorAdRaw (n + n) B := sorry

/-- **[BDeSELS14, Remark 1], p. 6**: `exp(t I_{4p}) = cos t E + sin t I_{4p}`, and
`exp((π/2) I_{4p}) = I_{4p}`. -/
theorem remark_1 (t : ℝ) :
    NormedSpace.exp (t • standardComplexStructure m) =
        Real.cos t • (1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) +
          Real.sin t • standardComplexStructure m ∧
      NormedSpace.exp ((Real.pi / 2) • standardComplexStructure m) = standardComplexStructure m := sorry

/-- **[BDeSELS14, (2)], p. 5**: `s_I = s₁ ⋯ s_{2p} ∈ Spin(4p)` corresponds to `I_{4p}`:
`s_I X s̄_I = I[X]`. -/
theorem display_2 (v : Fin (n + n) → ℝ) :
    sI n ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧
      sI n * CliffordAlgebra.ι (euclideanQuadraticForm (n + n)) v * star (sI n) =
        CliffordAlgebra.ι (euclideanQuadraticForm (n + n)) (complexI n v) := sorry

/-- **[BDeSELS14, p. 5]**: `exp σ_I = s_I`, and `σ_I` corresponds to `(π/2) I_{4p} = log I_{4p}`. -/
theorem display_p5_sigmaI :
    ((List.finRange n).map fun k => (spinRotor (CliffordGens.castAdd_ne_natAdd k k)
      (Real.pi / 2) : EuclideanCliffordAlgebra (n + n))).prod = sI n ∧
      bivectorAdRaw (n + n) (sigmaI n) = (Real.pi / 2) • complexI n := sorry

/-- **[BDeSELS14, p. 5]**: `Spin_I(4p)`, the spin elements commuting with `s_I`, is the preimage of
`SO_I(4p)`. -/
theorem display_p5_spinI (s : spinGroup (euclideanQuadraticForm (n + n))) :
    (s : EuclideanCliffordAlgebra (n + n)) ∈ spinGroupI n ↔
      (spinHom s : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) * LinearMap.toMatrix' (complexI n) =
        LinearMap.toMatrix' (complexI n) * (spinHom s : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) := sorry

/-- **[BDeSELS14, p. 5]**: `Spin_I(4p) → SO_I(4p)` is onto. -/
theorem display_p5_spinI_onto (A : orthogonalGroup (Fin (n + n)) ℝ)
    (hdet : (A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ).det = 1)
    (hA : (A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) * LinearMap.toMatrix' (complexI n) =
      LinearMap.toMatrix' (complexI n) * (A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)) :
    ∃ s : spinGroup (euclideanQuadraticForm (n + n)),
      (s : EuclideanCliffordAlgebra (n + n)) ∈ spinGroupI n ∧ spinHom s = A := sorry

/-- **[BDeSELS14, p. 5]**: the generators `sⱼ = exp σⱼ`, `exp σⱼₖ`, `exp σ̃ⱼₖ` (`j ≠ k`) lie in
`Spin_I(4p)`, and the bivectors `σⱼ`, `σⱼₖ`, `σ̃ⱼₖ` in `spin_I(4p)`. -/
theorem display_p5_generators {j k : Fin n} (hjk : j ≠ k) :
    (quarterRotor (Fin.castAdd n j) (Fin.natAdd n j) ∈ spinGroupI n ∧
      spinIGenOne j k ∈ spinGroupI n ∧ spinIGenTwo j k ∈ spinGroupI n) ∧
    Commute (sigmaIOne n j) (sigmaI n) ∧ Commute (sigmaITwo n j k) (sigmaI n) ∧
      Commute (sigmaIThree n j k) (sigmaI n) := sorry

end ComplexStructure

/-! ## §3.2: the quaternionic structure -/

section QuaternionicStructure

variable {p : ℕ}

/-- **[BDeSELS14, p. 7]**: `J_{4p} ∈ SO(4p)`, `J_{4p}² = −E`, `J_{4p}` anticommutes with `I_{4p}`;
the schemes `γ_p(i q) = γ_p(q) I_{4p}`, `γ_p(j q) = γ_p(q) J_{4p}`. -/
theorem display_p7_J (q : Fin p → ℍ[ℝ]) :
    ClassicalAnalysis.quaternionicJ p ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ ∧
      ClassicalAnalysis.quaternionicJ p * ClassicalAnalysis.quaternionicJ p = -1 ∧
      quaternionToRealVec p ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) • q) =
        quaternionToRealVec p q ᵥ* standardComplexStructure (p + p) ∧
      quaternionToRealVec p ((⟨0, 0, 1, 0⟩ : ℍ[ℝ]) • q) =
        quaternionToRealVec p q ᵥ* ClassicalAnalysis.quaternionicJ p := sorry

/-- **[BDeSELS14, p. 7]**: neither `I_{4p}` nor `J_{4p}` is quaternionic linear, and `J_{4p}` is
not complex linear (`p ≠ 0`). -/
theorem display_p7_not_linear (hp : p ≠ 0) :
    (¬∃ A, complexToRealBlock (quaternionicToComplex p A) = standardComplexStructure (p + p)) ∧
      (¬∃ A, complexToRealBlock (quaternionicToComplex p A) = ClassicalAnalysis.quaternionicJ p) ∧
      ClassicalAnalysis.quaternionicJ p ∉ Set.range complexToRealBlock := sorry

/-- **[BDeSELS14, Definition 1], p. 7**: `I_{4p}` and `J_{4p}` are anticommuting `SO(4p)`-matrices,
a quaternionic structure. -/
theorem definition_1_quaternionic :
    standardComplexStructure (p + p) * ClassicalAnalysis.quaternionicJ p =
        -(ClassicalAnalysis.quaternionicJ p * standardComplexStructure (p + p)) ∧
      standardComplexStructure (p + p) ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ ∧
      ClassicalAnalysis.quaternionicJ p ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ := sorry

/-- **[BDeSELS14, Remark 2], p. 7**: `K_{4p} = I_{4p}J_{4p} = −J_{4p}I_{4p}`, `K_{4p}² = −E`,
`K_{4p}` anticommutes with `I_{4p}`, `J_{4p}` and lies in `SO(4p)`. -/
theorem remark_2 :
    (ClassicalAnalysis.quaternionicK p =
        standardComplexStructure (p + p) * ClassicalAnalysis.quaternionicJ p ∧
      ClassicalAnalysis.quaternionicK p =
        -(ClassicalAnalysis.quaternionicJ p * standardComplexStructure (p + p))) ∧
    ClassicalAnalysis.quaternionicK p * ClassicalAnalysis.quaternionicK p = -1 ∧
    (ClassicalAnalysis.quaternionicK p * standardComplexStructure (p + p) =
        -(standardComplexStructure (p + p) * ClassicalAnalysis.quaternionicK p) ∧
      ClassicalAnalysis.quaternionicK p * ClassicalAnalysis.quaternionicJ p =
        -(ClassicalAnalysis.quaternionicJ p * ClassicalAnalysis.quaternionicK p)) ∧
    ClassicalAnalysis.quaternionicK p ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ := sorry

/-- **[BDeSELS14, Remark 2], pp. 7–8**: the scheme `γ_p((−k)q) = γ_p(q) K_{4p}`, `−k = ji`, and
`T_{K_{4p}} = T_{J_{4p}} ∘ T_{I_{4p}}`. -/
theorem remark_2_scheme (q : Fin p → ℍ[ℝ]) (x : Fin 2 × Fin (p + p) → ℝ) :
    quaternionToRealVec p ((⟨0, 0, 0, -1⟩ : ℍ[ℝ]) • q) =
        quaternionToRealVec p q ᵥ* ClassicalAnalysis.quaternionicK p ∧
      x ᵥ* ClassicalAnalysis.quaternionicK p =
        x ᵥ* standardComplexStructure (p + p) ᵥ* ClassicalAnalysis.quaternionicJ p := sorry

/-- **[BDeSELS14, Proposition 4], p. 8**: a real matrix is quaternionic linear iff
`γ_p⁻¹ ∘ T_B ∘ γ_p` is left `ℍ`-linear iff `B` commutes with `I_{4p}`, `J_{4p}`, `K_{4p}`. -/
theorem proposition_4 (B : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ) :
    [∃ A, complexToRealBlock (quaternionicToComplex p A) = B,
      ∀ (a : ℍ[ℝ]) (q : Fin p → ℍ[ℝ]),
        (quaternionToRealVec p).symm (quaternionToRealVec p (a • q) ᵥ* B) =
          a • (quaternionToRealVec p).symm (quaternionToRealVec p q ᵥ* B),
      B * standardComplexStructure (p + p) = standardComplexStructure (p + p) * B ∧
        B * ClassicalAnalysis.quaternionicJ p = ClassicalAnalysis.quaternionicJ p * B ∧
        B * ClassicalAnalysis.quaternionicK p = ClassicalAnalysis.quaternionicK p * B].TFAE := sorry

/-- **[BDeSELS14, Proposition 5], p. 8**: `SO_Q(4p)` is a subgroup of `SO_I(4p)` and
`φ_{2p} ∘ ψ_p` maps `Sp(p)` isomorphically onto it. -/
theorem proposition_5 :
    specialOrthogonalQ p ≤ specialOrthogonalJ (standardComplexStructure (p + p)) ∧
      Nonempty (unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]) ≃* specialOrthogonalQ p) := sorry

/-- **[BDeSELS14, p. 8]**: `ψ_p(Sp(p)) = φ_{2p}⁻¹(SO_Q(4p))` and `ψ_p(Sp(p)) ⊆ SU(2p)`. -/
theorem display_p8 {A : Matrix (Fin p) (Fin p) ℍ[ℝ]} (hA : A ∈ unitary (Matrix (Fin p) (Fin p) ℍ[ℝ])) :
    quaternionicToComplex p '' (unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]) :
        Set (Matrix (Fin p) (Fin p) ℍ[ℝ])) =
      complexToRealBlock ⁻¹' {B | ∃ A ∈ specialOrthogonalQ p, A.1 = B} ∧
    quaternionicToComplex p A ∈ specialUnitaryGroup (Fin (p + p)) ℂ := sorry

/-- **[BDeSELS14, (3)], p. 9**: `s_J = s̃₁ ⋯ s̃ₚ ∈ Spin(4p)` corresponds to `J_{4p}`:
`s_J X s̄_J = J[X]`. -/
theorem display_3 (v : Fin ((p + p) + (p + p)) → ℝ) :
    sQJ p ∈ spinGroup (euclideanQuadraticForm ((p + p) + (p + p))) ∧
      sQJ p * CliffordAlgebra.ι (euclideanQuadraticForm ((p + p) + (p + p))) v * star (sQJ p) =
        CliffordAlgebra.ι (euclideanQuadraticForm ((p + p) + (p + p)))
          (quaternionicJMap p v) := sorry

/-- **[BDeSELS14, p. 9]**: `Spin_Q(4p)`, the spin elements commuting with `s_I` and `s_J`, is the
preimage of the rotations commuting with `I_{4p}` and `J_{4p}`. -/
theorem display_p9_spinQ (s : spinGroup (euclideanQuadraticForm ((p + p) + (p + p)))) :
    (s : EuclideanCliffordAlgebra ((p + p) + (p + p))) ∈ spinGroupQ p ↔
      (spinHom s : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) *
          LinearMap.toMatrix' (complexI (p + p)) =
        LinearMap.toMatrix' (complexI (p + p)) * (spinHom s : Matrix _ (Fin ((p + p) + (p + p))) ℝ) ∧
      (spinHom s : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) *
          LinearMap.toMatrix' (quaternionicJMap p) =
        LinearMap.toMatrix' (quaternionicJMap p) *
          (spinHom s : Matrix _ (Fin ((p + p) + (p + p))) ℝ) := sorry

/-- **[BDeSELS14, p. 9]**: the rotation of `s ∈ Spin_Q(4p)` commutes with `K_{4p}`. -/
theorem display_p9_spinQ_K {s : spinGroup (euclideanQuadraticForm ((p + p) + (p + p)))}
    (hs : (s : EuclideanCliffordAlgebra ((p + p) + (p + p))) ∈ spinGroupQ p) :
    (spinHom s : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) *
        LinearMap.toMatrix' (quaternionicKMap p) =
      LinearMap.toMatrix' (quaternionicKMap p) *
        (spinHom s : Matrix _ (Fin ((p + p) + (p + p))) ℝ) := sorry

/-- **[BDeSELS14, p. 9]**: `Spin_Q(4p) → SO_Q(4p)` is onto. -/
theorem display_p9_spinQ_onto (A : orthogonalGroup (Fin ((p + p) + (p + p))) ℝ)
    (hdet : (A : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ).det = 1)
    (hI : (A : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) *
        LinearMap.toMatrix' (complexI (p + p)) =
      LinearMap.toMatrix' (complexI (p + p)) * (A : Matrix _ (Fin ((p + p) + (p + p))) ℝ))
    (hJ : (A : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) *
        LinearMap.toMatrix' (quaternionicJMap p) =
      LinearMap.toMatrix' (quaternionicJMap p) *
        (A : Matrix _ (Fin ((p + p) + (p + p))) ℝ)) :
    ∃ s : spinGroup (euclideanQuadraticForm ((p + p) + (p + p))),
      (s : EuclideanCliffordAlgebra ((p + p) + (p + p))) ∈ spinGroupQ p ∧ spinHom s = A := sorry

/-- **[BDeSELS14, (4)], p. 9**: `ψ_p(A)ᵀ Ω + Ω ψ_p(A) = 0` for `A ∈ sp(p)`. -/
theorem display_4 {A : Matrix (Fin p) (Fin p) ℍ[ℝ]} (hA : A + star A = 0) :
    (quaternionicToComplex p A)ᵀ * quaternionicOmega ℂ p +
      quaternionicOmega ℂ p * quaternionicToComplex p A = 0 := sorry

/-- **[BDeSELS14, Proposition 6], p. 9**: `ψ_p(sp(p)) = sp_{2p}(ℂ) ∩ u(2p)`. -/
theorem proposition_6 :
    quaternionicToComplex p '' {A | A + star A = 0} =
      {U | Uᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U = 0 ∧ Uᴴ = -U} := sorry

/-- **[BDeSELS14, p. 9]**: `sp_{2p}(ℂ) = (sp_{2p}(ℂ) ∩ u(2p)) ⊕ i (sp_{2p}(ℂ) ∩ u(2p))`. -/
theorem display_p9_decomposition {U : Matrix (Fin (p + p)) (Fin (p + p)) ℂ}
    (hU : Uᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U = 0) :
    ∃! V : Matrix (Fin (p + p)) (Fin (p + p)) ℂ × Matrix (Fin (p + p)) (Fin (p + p)) ℂ,
      (V.1ᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * V.1 = 0 ∧ V.1ᴴ = -V.1) ∧
        (V.2ᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * V.2 = 0 ∧ V.2ᴴ = -V.2) ∧
        U = V.1 + Complex.I • V.2 := sorry

/-- **[BDeSELS14, p. 10]**: `φ_{2p}(ψ_p(sp(p))) = so_Q(4p)`. -/
theorem display_p10_soQ :
    (fun A => complexToRealBlock (quaternionicToComplex p A)) '' {A | A + star A = 0} =
      {B | Bᵀ = -B ∧ B * standardComplexStructure (p + p) = standardComplexStructure (p + p) * B ∧
        B * ClassicalAnalysis.quaternionicJ p = ClassicalAnalysis.quaternionicJ p * B} := sorry

/-- **[BDeSELS14, p. 10]**: `exp σ_J = s_J`, and `σ_J` corresponds to `(π/2) J_{4p}`. -/
theorem display_p10_sigmaJ :
    bivectorAdRaw ((p + p) + (p + p)) (sigmaQJ p) = (Real.pi / 2) • quaternionicJMap p := sorry

/-- **[BDeSELS14, p. 10]**: `spin_Q(4p) ≅ so_Q(4p)`: a bivector commutes with `σ_I` and `σ_J` iff
its skew map commutes with `I_{4p}` and `J_{4p}`. -/
theorem display_p10_spinQ {B : EuclideanCliffordAlgebra ((p + p) + (p + p))}
    (hB : B ∈ euclideanGrade ((p + p) + (p + p)) 2) :
    Commute B (sigmaI (p + p)) ∧ Commute B (sigmaQJ p) ↔
      bivectorAdRaw _ B * complexI (p + p) = complexI (p + p) * bivectorAdRaw _ B ∧
        bivectorAdRaw _ B * quaternionicJMap p =
          quaternionicJMap p * bivectorAdRaw _ B := sorry

/-- **[BDeSELS14, p. 10]**: the listed basis of `spin_Q(4p)` lies in `spin_Q(4p)`, is linearly
independent and spans a space of dimension `p(2p + 1)`. -/
theorem display_p10_basis (i : QuatBivectorIndex p) :
    (Commute (quatBivector i) (sigmaI (p + p)) ∧ Commute (quatBivector i) (sigmaQJ p)) ∧
      LinearIndependent ℝ (quatBivector (p := p)) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (quatBivector (p := p)))) = p * (2 * p + 1) := sorry

end QuaternionicStructure

/-! ## §4: the spinor space and the symplectic cells -/

section Spinor

variable {p : ℕ}

local notation "𝔚" => fockWitt (p + p)
local notation "𝕊" => symplecticSpinor p

/-- **[BDeSELS14, (5)], p. 13**: `Sʳ` is spanned by the `f†_A I`, `|A| = r`, and
`dim Sʳ = C(2p, r)`. -/
theorem display_5 (r : ℕ) :
    (𝕊).S r = Submodule.span ℂ (fockBasis (p + p) '' {A | A.card = r}) ∧
      finrank ℂ ((𝕊).S r) = (2 * p).choose r := sorry

/-- **[BDeSELS14, p. 16]**: the Cartan elements `H_j^{sympl}` of `𝔰𝔭_{2p}(ℂ)` act on `f†_A I` by
`[2j − 1 ∈ A] − [2j ∈ A]`. -/
theorem display_p16_cartan (j : Fin p) (A : Finset (Fin (p + p))) :
    (𝔚).spCartan j (fockBasis (p + p) A) =
      ((if Fin.castAdd p j ∈ A then 1 else 0) - (if Fin.natAdd p j ∈ A then 1 else 0) : ℂ) •
        fockBasis (p + p) A := sorry

/-- **[BDeSELS14, Lemma 1], p. 18**: `[P, Q] = p − β`, `[P, β] = 2P`, `[Q, β] = −2Q`. -/
theorem lemma_1 :
    (𝔚).sympP * (𝔚).sympQ - (𝔚).sympQ * (𝔚).sympP = (p : ℂ) • 1 - (𝔚).spinEuler ∧
      (𝔚).sympP * (𝔚).spinEuler - (𝔚).spinEuler * (𝔚).sympP = (2 : ℂ) • (𝔚).sympP ∧
      (𝔚).sympQ * (𝔚).spinEuler - (𝔚).spinEuler * (𝔚).sympQ = (-2 : ℂ) • (𝔚).sympQ := sorry

/-- **[BDeSELS14, Lemma 2], p. 18**: `P` and `Q` (and `β`) commute with `𝔰𝔭_{2p}(ℂ)`. -/
theorem lemma_2 {x : Module.End ℂ (FockSpace (p + p))} (hx : x ∈ (𝔚).spGens) :
    (𝔚).sympP * x = x * (𝔚).sympP ∧ (𝔚).sympQ * x = x * (𝔚).sympQ ∧
      (𝔚).spinEuler * x = x * (𝔚).spinEuler := sorry

/-- **[BDeSELS14, Lemma 3], p. 18**: `ker P ∩ Sʳ = 0` for `r > p`, `ker Q ∩ Sʳ = 0` for `r < p`,
`ker P ∩ Sᵖ = ker Q ∩ Sᵖ`. -/
theorem lemma_3 {r : ℕ} {x : FockSpace (p + p)} (hx : x ∈ (𝕊).S r) :
    (p < r → (𝕊).P x = 0 → x = 0) ∧ (r < p → (𝕊).Q x = 0 → x = 0) ∧
      LinearMap.ker (𝕊).P ⊓ (𝕊).S p = LinearMap.ker (𝕊).Q ⊓ (𝕊).S p := sorry

/-- **[BDeSELS14, p. 18]**: the two definitions of the cells agree,
`Pᵏ(ker Q ∩ S^{2p−s}) = Q^{p−s−k}(ker P ∩ Sˢ)`. -/
theorem display_p18_cells {s k : ℕ} (hs : s ≤ p) (hk : k ≤ p - s) :
    (𝕊).swap.cell s k = (𝕊).cell s (p - s - k) := sorry

/-- **[BDeSELS14, Lemma 4], p. 18**: `ker P = ⊕_{r ≤ p} S^r_r`, `ker Q = ⊕_{r ≤ p} S^{2p−r}_r`. -/
theorem lemma_4 :
    LinearMap.ker (𝕊).P = ⨆ s : Fin (p + 1), (𝕊).cell s 0 ∧
      LinearMap.ker (𝕊).Q = ⨆ s : Fin (p + 1), (𝕊).cell s (p - s) := sorry

/-- **[BDeSELS14, Lemma 5 (i)], pp. 18–19**: for `s + k < p`, `Q : S^{s+2k}_s → S^{s+2k+2}_s` is an
isomorphism with inverse `(α_s^k)⁻¹ P`, `α_s^k = (k + 1)(p − s − k) = α_s^{p−s−k−1}`. -/
theorem lemma_5_i {s k : ℕ} (h : s + k < p) :
    ((𝕊).cell s k).map (𝕊).Q = (𝕊).cell s (k + 1) ∧
      (∀ x ∈ (𝕊).cell s k, ((𝕊).alpha s k)⁻¹ • (𝕊).P ((𝕊).Q x) = x) ∧
      (∀ x ∈ (𝕊).cell s (k + 1), (𝕊).Q (((𝕊).alpha s k)⁻¹ • (𝕊).P x) = x) ∧
      (𝕊).alpha s k = (𝕊).alpha s (p - s - k - 1) := sorry

/-- **[BDeSELS14, Lemma 5 (ii)], pp. 18–19**: for `s + k < p`, `P` maps the mirrored cell
`S^{2p−s−2k}_s = Pᵏ(ker Q ∩ S^{2p−s})` isomorphically onto `S^{2p−s−2k−2}_s` with inverse
`(α_s^k)⁻¹ Q`. -/
theorem lemma_5_ii {s k : ℕ} (h : s + k < p) :
    ((𝕊).swap.cell s k).map (𝕊).P = (𝕊).swap.cell s (k + 1) ∧
      (∀ x ∈ (𝕊).swap.cell s k, ((𝕊).alpha s k)⁻¹ • (𝕊).Q ((𝕊).P x) = x) ∧
      ∀ x ∈ (𝕊).swap.cell s (k + 1), (𝕊).P (((𝕊).alpha s k)⁻¹ • (𝕊).Q x) = x := sorry

/-- **[BDeSELS14, Corollary 1], p. 19**: `PQ = α_s^k` on `S^{s+2k}_s` and on the mirrored
`S^{2p−s−2k−2}_s`, `QP = α_s^k` on `S^{s+2k+2}_s` and on `S^{2p−s−2k}_s`. -/
theorem corollary_1 {s k : ℕ} :
    (∀ x ∈ (𝕊).cell s k, (𝕊).P ((𝕊).Q x) = (𝕊).alpha s k • x) ∧
      (∀ x ∈ (𝕊).swap.cell s (k + 1), (𝕊).P ((𝕊).Q x) = (𝕊).alpha s k • x) ∧
      (∀ x ∈ (𝕊).cell s (k + 1), (𝕊).Q ((𝕊).P x) = (𝕊).alpha s k • x) ∧
      ∀ x ∈ (𝕊).swap.cell s k, (𝕊).Q ((𝕊).P x) = (𝕊).alpha s k • x := sorry

/-- **[BDeSELS14, Lemma 6], p. 20**: `P` and `Q` are adjoint for the Fischer product,
`⟨Pλ, μ⟩ = ⟨λ, Qμ⟩`. -/
theorem lemma_6 (x y : FockSpace (p + p)) : (𝕊).form ((𝕊).P x) y = (𝕊).form x ((𝕊).Q y) := sorry

/-- **[BDeSELS14, Proposition 7], p. 20**: `Sʳ = S^r_r ⊕ Q Sʳ⁻²` orthogonally, `r ≤ p`. -/
theorem proposition_7 {r : ℕ} (hr : r ≤ p) :
    LinearMap.ker (𝕊).P ⊓ (𝕊).S r ⊔ ((𝕊).S ((r : ℂ) - 2)).map (𝕊).Q = (𝕊).S r ∧
      LinearMap.ker (𝕊).P ⊓ (𝕊).S r ⊓ ((𝕊).S ((r : ℂ) - 2)).map (𝕊).Q = ⊥ ∧
      (∀ x ∈ (𝕊).S r, (∀ y ∈ ((𝕊).S ((r : ℂ) - 2)).map (𝕊).Q, (𝕊).form y x = 0) ↔ (𝕊).P x = 0) := sorry

/-- **[BDeSELS14, Proposition 8], p. 20**: `S^{2p−r} = S^{2p−r}_r ⊕ P S^{2p−r+2}` orthogonally,
`r ≤ p`; here `(𝕊).swap.S c = S^{2p−c}` (`GradedSlTwo.swap_S`). -/
theorem proposition_8 {r : ℕ} (hr : r ≤ p) :
    LinearMap.ker (𝕊).Q ⊓ (𝕊).swap.S r ⊔ ((𝕊).swap.S ((r : ℂ) - 2)).map (𝕊).P = (𝕊).swap.S r ∧
      LinearMap.ker (𝕊).Q ⊓ (𝕊).swap.S r ⊓ ((𝕊).swap.S ((r : ℂ) - 2)).map (𝕊).P = ⊥ ∧
      (∀ x ∈ (𝕊).swap.S r, (∀ y ∈ ((𝕊).swap.S ((r : ℂ) - 2)).map (𝕊).P, (𝕊).form y x = 0) ↔
        (𝕊).Q x = 0) := sorry

/-- **[BDeSELS14, Proposition 9], p. 20**: every `Sʳ` is the direct sum of its cells. -/
theorem proposition_9 (r : ℕ) :
    (𝕊).S r = (𝕊).degCells r ∧ iSupIndep fun sk : ℕ × ℕ => (𝕊).cell sk.1 sk.2 := sorry

/-- **[BDeSELS14, Corollary 2], p. 20**: for `s + k ≤ p`, `dim S^{s+2k}_s = C(2p, s) − C(2p, s − 2)`
and `dim S^{2p−s−2k}_s = dim S^{s+2k}_s`. -/
theorem corollary_2 {s k : ℕ} (h : s + k ≤ p) :
    finrank ℂ ((𝕊).cell s k) = (2 * p).choose s - (if 2 ≤ s then (2 * p).choose (s - 2) else 0) ∧
      finrank ℂ ((𝕊).cell s (p - s - k)) = finrank ℂ ((𝕊).cell s k) := sorry

/-- **[BDeSELS14, Theorem 1] and (9), p. 21**, given the theorem of the highest weight and Weyl's
dimension formula: for `r ≤ p`, `Sʳ = Sʳ_r ⊕ Sʳ_{r−2} ⊕ ⋯` is an `𝔰𝔭_{2p}(ℂ)`-irreducible
decomposition, `Sʳ_{r−2j} ≅ (1^{r−2j})_s` with highest weight vector `Qʲ f†₁f†₃ ⋯ I`. -/
theorem theorem_1 (H : SpHighestWeightTheory p) {r : ℕ} (hr : r ≤ p) :
    (∀ j ≤ r / 2, IsSpIrreducible p ((𝕊).cell (r - 2 * j) j) ∧
      ((𝕊).Q ^ j) (spinorVec p (r - 2 * j)) ∈ (𝕊).cell (r - 2 * j) j ∧
      IsSpHighestWeight p (((𝕊).Q ^ j) (spinorVec p (r - 2 * j))) (spHighestWeight p (r - 2 * j))) ∧
    (𝕊).S r = ⨆ j : Fin (r / 2 + 1), (𝕊).cell (r - 2 * j) j ∧
    iSupIndep fun j : Fin (r / 2 + 1) => (𝕊).cell (r - 2 * j) j := sorry

/-- **[BDeSELS14, Theorem 2], p. 21**, given the theorem of the highest weight and Weyl's
dimension formula: for `r ≤ p`, `S^{2p−r} = S^{2p−r}_r ⊕ S^{2p−r}_{r−2} ⊕ ⋯` is an
`𝔰𝔭_{2p}(ℂ)`-irreducible decomposition, `S^{2p−r}_{r−2j} = Q^{p−r+j} S^{r−2j}_{r−2j}
≅ (1^{r−2j})_s`. -/
theorem theorem_2 (H : SpHighestWeightTheory p) {r : ℕ} (hr : r ≤ p) :
    (∀ j ≤ r / 2, IsSpIrreducible p ((𝕊).cell (r - 2 * j) (p - r + j)) ∧
      ((𝕊).Q ^ (p - r + j)) (spinorVec p (r - 2 * j)) ∈ (𝕊).cell (r - 2 * j) (p - r + j) ∧
      IsSpHighestWeight p (((𝕊).Q ^ (p - r + j)) (spinorVec p (r - 2 * j)))
        (spHighestWeight p (r - 2 * j))) ∧
    (𝕊).S ((2 * p - r : ℕ)) = ⨆ j : Fin (r / 2 + 1), (𝕊).cell (r - 2 * j) (p - r + j) ∧
    iSupIndep fun j : Fin (r / 2 + 1) => (𝕊).cell (r - 2 * j) (p - r + j) := sorry

/-- **[BDeSELS14, Remark 3], p. 21**, given the hypothesis: the cells are irreducible modules for
the compact real form `𝔰𝔭(p) ≅ 𝔰𝔭_{2p}(ℂ) ∩ 𝔲(2p)`. -/
theorem remark_3 (H : SpHighestWeightTheory p) {s k : ℕ} (h : s + k ≤ p) :
    (𝕊).cell s k ≠ ⊥ ∧ IsSpCompactInvariant p ((𝕊).cell s k) ∧
      ∀ U' ≤ (𝕊).cell s k, IsSpCompactInvariant p U' → U' = ⊥ ∨ U' = (𝕊).cell s k := sorry

/-- **[BDeSELS14, Examples p = 1, 2], pp. 22–23**: the dimensions of the cells. -/
theorem examples_p_one_two :
    (finrank ℂ ((symplecticSpinor 1).cell 0 0) = 1 ∧ finrank ℂ ((symplecticSpinor 1).cell 1 0) = 2 ∧
      finrank ℂ ((symplecticSpinor 1).cell 0 1) = 1) ∧
    (finrank ℂ ((symplecticSpinor 2).cell 0 0) = 1 ∧ finrank ℂ ((symplecticSpinor 2).cell 0 1) = 1 ∧
      finrank ℂ ((symplecticSpinor 2).cell 0 2) = 1 ∧
      finrank ℂ ((symplecticSpinor 2).cell 1 0) = 4 ∧
      finrank ℂ ((symplecticSpinor 2).cell 1 1) = 4 ∧
      finrank ℂ ((symplecticSpinor 2).cell 2 0) = 5) := sorry

/-- **[BDeSELS14, Example p = 3], p. 23**: `dim S⁰₀ = dim S²₀ = dim S⁴₀ = dim S⁶₀ = 1`,
`dim S¹₁ = dim S³₁ = dim S⁵₁ = 6`, `dim S²₂ = dim S⁴₂ = 14`, `dim S³₃ = 14`. -/
theorem example_p_three :
    (finrank ℂ ((symplecticSpinor 3).cell 0 0) = 1 ∧ finrank ℂ ((symplecticSpinor 3).cell 0 1) = 1 ∧
      finrank ℂ ((symplecticSpinor 3).cell 0 2) = 1 ∧ finrank ℂ ((symplecticSpinor 3).cell 0 3) = 1) ∧
    (finrank ℂ ((symplecticSpinor 3).cell 1 0) = 6 ∧ finrank ℂ ((symplecticSpinor 3).cell 1 1) = 6 ∧
      finrank ℂ ((symplecticSpinor 3).cell 1 2) = 6) ∧
    (finrank ℂ ((symplecticSpinor 3).cell 2 0) = 14 ∧
      finrank ℂ ((symplecticSpinor 3).cell 2 1) = 14) ∧
    finrank ℂ ((symplecticSpinor 3).cell 3 0) = 14 := sorry

/-! ### §4.4: projections on the cells -/

/-- **[BDeSELS14, (10), (11)], p. 25**: `QʲPʲ = ∏_{i<j} α_s^i` on `S^{s+2j}_s` and `= 0` on the cells
`S^{s'+2k}_{s'}` with `k < j`; so `(∏_{i<j} α_s^i)⁻¹ QʲPʲ` is the projection of `S^{s+2j}` on
`S^{s+2j}_s` for `s = 0, 1` (the only cells of that degree with `k ≥ j` being `S^{s+2j}_s`). -/
theorem display_10_11 {s j s' k : ℕ} (hk : k < j) {x y : FockSpace (p + p)}
    (hx : x ∈ (𝕊).cell s j) (hy : y ∈ (𝕊).cell s' k) :
    ((𝕊).Q ^ j) (((𝕊).P ^ j) x) = (∏ i ∈ range j, (𝕊).alpha s i) • x ∧
      ((𝕊).Q ^ j) (((𝕊).P ^ j) y) = 0 := sorry

/-- **[BDeSELS14, p. 25]**: the Casimir operator `C = QP + ¼H(H + 2)`, `H = p − β`, is
`c_s = ¼(p − s)(p + 2 − s)` on every cell `S^{s+2k}_s`. -/
theorem display_p25_casimir {s k : ℕ} {x : FockSpace (p + p)} (hx : x ∈ (𝕊).cell s k) :
    (𝕊).casimir x = (𝕊).casimirValue s • x := sorry

/-- **[BDeSELS14, (12)], p. 26**: on `Sʳ`, `r ≤ p`, the product `∏_{t ≠ s} (C − c_t)/(c_s − c_t)` over
the rows `t = r − 2i` is the projection on `Sʳ_s`. -/
theorem display_12 {r s t k : ℕ} (hr : r ≤ p) (hs : s ∈ GradedSlTwo.degRows r) (htk : t + 2 * k = r)
    {x : FockSpace (p + p)} (hx : x ∈ (𝕊).cell t k) :
    (𝕊).lagrange (GradedSlTwo.degRows r) s x = if t = s then x else 0 := sorry

/-! ### §4.5: the Witt basis on the cells -/

/-- **[BDeSELS14, Lemma 7 (i)], p. 27**: `[P, 𝔣ⱼ] = 0 = [Q, 𝔣ⱼ†]`. -/
theorem lemma_7_i (k : Fin (p + p)) :
    (𝔚).sympP * (𝔚).f k = (𝔚).f k * (𝔚).sympP ∧ (𝔚).sympQ * (𝔚).fp k = (𝔚).fp k * (𝔚).sympQ := sorry

/-- **[BDeSELS14, Lemma 7 (ii)], p. 27, corrected**: `[Q², 𝔣ⱼ] = 2[Q, 𝔣ⱼ]Q` and
`[P², 𝔣ⱼ†] = 2[P, 𝔣ⱼ†]P`, which vanish on `ker Q`, resp. `ker P`. -/
theorem lemma_7_ii (k : Fin (p + p)) :
    (𝔚).sympQ * (𝔚).sympQ * (𝔚).f k - (𝔚).f k * ((𝔚).sympQ * (𝔚).sympQ) =
        (2 : ℂ) • ((𝔚).sympQComm k * (𝔚).sympQ) ∧
      (𝔚).sympP * (𝔚).sympP * (𝔚).fp k - (𝔚).fp k * ((𝔚).sympP * (𝔚).sympP) =
        (2 : ℂ) • ((𝔚).sympPComm k * (𝔚).sympP) := sorry

/-- **[BDeSELS14, Lemma 7 (ii)], p. 27, as printed** fails for `p ≥ 2`: `[Q², 𝔣₁] ≠ 0`. -/
theorem lemma_7_ii_printed (hp : 2 ≤ p) :
    (𝔚).sympQ * (𝔚).sympQ * (𝔚).f (Fin.castAdd p ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hp⟩) -
      (𝔚).f (Fin.castAdd p ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hp⟩) * ((𝔚).sympQ * (𝔚).sympQ) ≠ 0 := sorry

/-- **[BDeSELS14, Proposition 10], p. 27**: `𝔣ⱼ† : S^{s+2k}_s → S^{s+2k+1}_{s−1} ⊕ S^{s+2k+1}_{s+1}`
and `𝔣ⱼ : S^{s+2k}_s → S^{s+2k−1}_{s−1} ⊕ S^{s+2k−1}_{s+1}`. -/
theorem proposition_10 (j : Fin (p + p)) {s k : ℕ} {x : FockSpace (p + p)}
    (hx : x ∈ (𝕊).cell s k) :
    (∃ u v, u ∈ (𝕊).cell (s - 1) (k + 1) ∧ (s = 0 → u = 0) ∧ v ∈ (𝕊).cell (s + 1) k ∧
      fockCreate j x = u + v) ∧
    ∃ u v, u ∈ (𝕊).cell (s - 1) k ∧ (s = 0 → u = 0) ∧ v ∈ (𝕊).cell (s + 1) (k - 1) ∧
      (k = 0 → v = 0) ∧ fockAnnihilate j x = u + v := sorry

/-- **[BDeSELS14, Lemma 8], p. 28**: `𝔣ⱼ₋𝔣ₖ₋ + 𝔣ₖ₋𝔣ⱼ₋ = 0`, `𝔣ⱼ₊𝔣ₖ₊ + 𝔣ₖ₊𝔣ⱼ₊ = 0`,
`𝔣ⱼ₋𝔣ₖ₊ + 𝔣ⱼ₊𝔣ₖ₋ + 𝔣ₖ₋𝔣ⱼ₊ + 𝔣ₖ₊𝔣ⱼ₋ = 0`, and `𝔣ⱼ₋² = 𝔣ⱼ₊² = 0`, `𝔣ⱼ₊𝔣ⱼ₋ + 𝔣ⱼ₋𝔣ⱼ₊ = 0`. -/
theorem lemma_8 (j k : Fin (p + p)) :
    ((𝕊).lowPart (fockAnnihilate j) * (𝕊).lowPart (fockAnnihilate k) +
        (𝕊).lowPart (fockAnnihilate k) * (𝕊).lowPart (fockAnnihilate j) = 0 ∧
      (𝕊).highPart (fockAnnihilate j) * (𝕊).highPart (fockAnnihilate k) +
        (𝕊).highPart (fockAnnihilate k) * (𝕊).highPart (fockAnnihilate j) = 0 ∧
      (𝕊).lowPart (fockAnnihilate j) * (𝕊).highPart (fockAnnihilate k) +
        (𝕊).highPart (fockAnnihilate j) * (𝕊).lowPart (fockAnnihilate k) +
        (𝕊).lowPart (fockAnnihilate k) * (𝕊).highPart (fockAnnihilate j) +
        (𝕊).highPart (fockAnnihilate k) * (𝕊).lowPart (fockAnnihilate j) = (0 : ℂ) • 1) ∧
    ((𝕊).lowPart (fockAnnihilate j) * (𝕊).lowPart (fockAnnihilate j) = 0 ∧
      (𝕊).highPart (fockAnnihilate j) * (𝕊).highPart (fockAnnihilate j) = 0 ∧
      (𝕊).highPart (fockAnnihilate j) * (𝕊).lowPart (fockAnnihilate j) +
        (𝕊).lowPart (fockAnnihilate j) * (𝕊).highPart (fockAnnihilate j) = 0) := sorry

/-- **[BDeSELS14, Lemma 9], p. 28**: the same for the `𝔣ⱼ†`. -/
theorem lemma_9 (j k : Fin (p + p)) :
    ((𝕊).lowPart (fockCreate j) * (𝕊).lowPart (fockCreate k) +
        (𝕊).lowPart (fockCreate k) * (𝕊).lowPart (fockCreate j) = 0 ∧
      (𝕊).highPart (fockCreate j) * (𝕊).highPart (fockCreate k) +
        (𝕊).highPart (fockCreate k) * (𝕊).highPart (fockCreate j) = 0 ∧
      (𝕊).lowPart (fockCreate j) * (𝕊).highPart (fockCreate k) +
        (𝕊).highPart (fockCreate j) * (𝕊).lowPart (fockCreate k) +
        (𝕊).lowPart (fockCreate k) * (𝕊).highPart (fockCreate j) +
        (𝕊).highPart (fockCreate k) * (𝕊).lowPart (fockCreate j) = (0 : ℂ) • 1) ∧
    ((𝕊).lowPart (fockCreate j) * (𝕊).lowPart (fockCreate j) = 0 ∧
      (𝕊).highPart (fockCreate j) * (𝕊).highPart (fockCreate j) = 0 ∧
      (𝕊).highPart (fockCreate j) * (𝕊).lowPart (fockCreate j) +
        (𝕊).lowPart (fockCreate j) * (𝕊).highPart (fockCreate j) = 0) := sorry

/-- **[BDeSELS14, Lemmas 10–11], p. 28**: for `𝔣ⱼ`, `𝔣ₖ†` the same relations with right-hand
side `δⱼₖ`: `𝔣ⱼ₋𝔣ₖ₋† + 𝔣ₖ₋†𝔣ⱼ₋ = 0`, `𝔣ⱼ₊𝔣ₖ₊† + 𝔣ₖ₊†𝔣ⱼ₊ = 0`,
`𝔣ⱼ₋𝔣ₖ₊† + 𝔣ⱼ₊𝔣ₖ₋† + 𝔣ₖ₋†𝔣ⱼ₊ + 𝔣ₖ₊†𝔣ⱼ₋ = δⱼₖ`. -/
theorem lemma_10_11 (j k : Fin (p + p)) :
    (𝕊).lowPart (fockAnnihilate j) * (𝕊).lowPart (fockCreate k) +
        (𝕊).lowPart (fockCreate k) * (𝕊).lowPart (fockAnnihilate j) = 0 ∧
      (𝕊).highPart (fockAnnihilate j) * (𝕊).highPart (fockCreate k) +
        (𝕊).highPart (fockCreate k) * (𝕊).highPart (fockAnnihilate j) = 0 ∧
      (𝕊).lowPart (fockAnnihilate j) * (𝕊).highPart (fockCreate k) +
        (𝕊).highPart (fockAnnihilate j) * (𝕊).lowPart (fockCreate k) +
        (𝕊).lowPart (fockCreate k) * (𝕊).highPart (fockAnnihilate j) +
        (𝕊).highPart (fockCreate k) * (𝕊).lowPart (fockAnnihilate j) =
          (if j = k then (1 : ℂ) else 0) • 1 := sorry

/-- **[BDeSELS14, Proposition 11 and Corollary 3], pp. 29–30**, on the cells of `Sʳ`: for
`x ∈ S^{s+2k}_s`, `1 ≤ s`, `s + k ≤ p`, the component of `𝔣ⱼ† x` in `S^{s+2k+1}_{s−1}` is
`(1/γ) Q^{k+1}P^{k+1}𝔣ⱼ† x`, `γ = ∏_{i ≤ k} α_{s−1}^i`, the rest is the component in
`S^{s+2k+1}_{s+1}`; that of `𝔣ⱼ x` in `S^{s+2k−1}_{s−1}` is `(1/γ') QᵏPᵏ𝔣ⱼ x`,
`γ' = ∏_{i<k} α_{s−1}^i`. -/
theorem proposition_11 (j : Fin (p + p)) {s k : ℕ} (hs : 1 ≤ s) (hsk : s + k ≤ p)
    {x : FockSpace (p + p)} (hx : x ∈ (𝕊).cell s k) :
    ((∏ i ∈ range (k + 1), (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).Q ^ (k + 1)) (((𝕊).P ^ (k + 1)) (fockCreate j x)) ∈ (𝕊).cell (s - 1) (k + 1) ∧
      fockCreate j x - (∏ i ∈ range (k + 1), (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).Q ^ (k + 1)) (((𝕊).P ^ (k + 1)) (fockCreate j x)) ∈ (𝕊).cell (s + 1) k) ∧
    ((∏ i ∈ range k, (𝕊).alpha (s - 1) i)⁻¹ • ((𝕊).Q ^ k) (((𝕊).P ^ k) (fockAnnihilate j x)) ∈
        (𝕊).cell (s - 1) k ∧
      fockAnnihilate j x - (∏ i ∈ range k, (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).Q ^ k) (((𝕊).P ^ k) (fockAnnihilate j x)) ∈ (𝕊).cell (s + 1) (k - 1)) := sorry

/-- **[BDeSELS14, Proposition 11 and Corollary 3], pp. 29–30**, on the cells of `S^{2p−r}`: on
the mirrored cell `S^{2p−s−2k}_s`, the component of `𝔣ⱼ† x` in `S^{2p−s−2k+1}_{s−1}` is
`(1/γ) PᵏQᵏ𝔣ⱼ† x`, `γ = ∏_{i<k} α_{s−1}^i`, that of `𝔣ⱼ x` in `S^{2p−s−2k−1}_{s−1}` is
`(1/γ') P^{k+1}Q^{k+1}𝔣ⱼ x`, `γ' = ∏_{i ≤ k} α_{s−1}^i`, and the rests are the other components. -/
theorem proposition_11_mirror (j : Fin (p + p)) {s k : ℕ} (hs : 1 ≤ s) (hsk : s + k ≤ p)
    {x : FockSpace (p + p)} (hx : x ∈ (𝕊).swap.cell s k) :
    ((∏ i ∈ range k, (𝕊).alpha (s - 1) i)⁻¹ • ((𝕊).P ^ k) (((𝕊).Q ^ k) (fockCreate j x)) ∈
        (𝕊).swap.cell (s - 1) k ∧
      fockCreate j x - (∏ i ∈ range k, (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).P ^ k) (((𝕊).Q ^ k) (fockCreate j x)) ∈ (𝕊).swap.cell (s + 1) (k - 1)) ∧
    ((∏ i ∈ range (k + 1), (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).P ^ (k + 1)) (((𝕊).Q ^ (k + 1)) (fockAnnihilate j x)) ∈ (𝕊).swap.cell (s - 1) (k + 1) ∧
      fockAnnihilate j x - (∏ i ∈ range (k + 1), (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).P ^ (k + 1)) (((𝕊).Q ^ (k + 1)) (fockAnnihilate j x)) ∈ (𝕊).swap.cell (s + 1) k) := sorry

/-! ### §4.6: the alternative proof of Theorem 1 -/

/-- **[BDeSELS14, Lemma 12], p. 30**: for `r < 2p`, `dim S^{2p−r} = C(2p, r) = dim Λʳℂ^{2p}`, and
`f†_{r+1} ⋯ f†_{2p} I ∈ S^{2p−r}` has the `𝔰𝔩_{2p}(ℂ)`-weight `(1ʳ, 0^{2p−1−r})`. -/
theorem lemma_12 {r : ℕ} (hr : r < p + p) :
    finrank ℂ ((𝕊).S ((2 * p - r : ℕ))) = (2 * p).choose r ∧
      fockBasis (p + p) (topSet (p + p) r) ∈ (𝕊).S ((2 * p - r : ℕ)) ∧
      ∀ j : Fin (p + p), fockSlCartan j (fockBasis (p + p) (topSet (p + p) r)) =
        (if j.val < r then 1 else 0 : ℂ) • fockBasis (p + p) (topSet (p + p) r) := sorry

/-- **[BDeSELS14, Lemma 12], p. 30**: `S^{2p−r} ≅ Λʳℂ^{2p}` as `𝔰𝔩_{2p}(ℂ)`-modules, `r ≤ 2p`:
the complement map `ξ ↦ ξ ⌋ Ω` is a linear isomorphism of `S` carrying `S^{2p−r}` onto `⋀ʳ ℂ^{2p}`
and the bivectors `𝔣ⱼ𝔣ₖ† = aⱼa†ₖ` (all `j`, `k`) to the standard action `a†ⱼaₖ`. -/
theorem lemma_12_module {r : ℕ} (hr : r ≤ 2 * p) :
    ∃ e : FockSpace (p + p) ≃ₗ[ℂ] FockSpace (p + p),
      ((𝕊).S ((2 * p - r : ℕ))).map e.toLinearMap = ⋀[ℂ]^r (Fin (p + p) → ℂ) ∧
      ∀ (j k : Fin (p + p)) (ξ : FockSpace (p + p)),
        e ((fockAnnihilate j * fockCreate k) ξ) = (fockCreate j * fockAnnihilate k) (e ξ) := sorry

/-- **[BDeSELS14, Lemma 13], p. 31**: `ℂ^{2p} ≅ S^{2p−1} = V ⊕ V̄`, with highest weight vectors of
`𝔰𝔩_p(ℂ)`-weights `(1, 0, …, 0)` (`f†₂` omitted) and `(1, …, 1)` (`f†_{2p−1}` omitted). -/
theorem lemma_13 (hp : 1 < p) (j : Fin p) :
    ((𝕊).S ((2 * p - 1 : ℕ)) = wittV p ⊔ wittVbar p ∧ Disjoint (wittV p) (wittVbar p)) ∧
    slPCartan j (fockBasis (p + p) (univ.erase (Fin.natAdd p ⟨0, Nat.zero_lt_of_lt hp⟩))) =
      (if j.val = 0 then 1 else 0 : ℂ) • fockBasis (p + p) (univ.erase (Fin.natAdd p ⟨0, Nat.zero_lt_of_lt hp⟩)) ∧
    slPCartan j (fockBasis (p + p) (univ.erase (Fin.castAdd p ⟨p - 1, Nat.sub_lt (Nat.zero_lt_of_lt hp) Nat.one_pos⟩))) =
      (if j.val < p - 1 then 1 else 0 : ℂ) •
        fockBasis (p + p) (univ.erase (Fin.castAdd p ⟨p - 1, Nat.sub_lt (Nat.zero_lt_of_lt hp) Nat.one_pos⟩)) := sorry

/-- **[BDeSELS14, Lemma 13], p. 31**, given the hypothesis `SlHighestWeightTheory p`: `V` and `V̄`
are irreducible `𝔰𝔩_p(ℂ)`-modules, generated by their highest weight vectors of weights
`(1, 0, …, 0)` and `(1, …, 1)`. -/
theorem lemma_13_module (H : SlHighestWeightTheory p) (hp : 1 < p) :
    (IsSlIrreducible p (wittV p) ∧
      wittV p = slSpan p (fockBasis (p + p) (univ.erase (Fin.natAdd p ⟨0, Nat.zero_lt_of_lt hp⟩))) ∧
      IsSlHighestWeight p (fockBasis (p + p) (univ.erase (Fin.natAdd p ⟨0, Nat.zero_lt_of_lt hp⟩)))
        (fun j => if j.val = 0 then 1 else 0)) ∧
    (IsSlIrreducible p (wittVbar p) ∧
      wittVbar p = slSpan p (fockBasis (p + p) (univ.erase (Fin.castAdd p ⟨p - 1, Nat.sub_lt (Nat.zero_lt_of_lt hp) Nat.one_pos⟩))) ∧
      IsSlHighestWeight p (fockBasis (p + p) (univ.erase (Fin.castAdd p ⟨p - 1, Nat.sub_lt (Nat.zero_lt_of_lt hp) Nat.one_pos⟩)))
        (fun j => if j.val < p - 1 then 1 else 0)) := sorry

/-- **[BDeSELS14, p. 32]**, after Lemma 13: `S^{2p−r} ≅ Λʳℂ^{2p} = ⊕_{a+b=r} ΛᵃV ⊗ ΛᵇV̄`,
`r ≤ 2p`: `S^{2p−r}` is the sum of the products `ΛᵃV · ΛᵇV̄`, `a, b ≤ p`, `a + b = r`, the
realization of `ΛᵃV ⊗ ΛᵇV̄` as the span of the `w_A` with `p − a` even and `p − b` odd labels. -/
theorem display_p32 {r : ℕ} (hr : r ≤ 2 * p) :
    (𝕊).S ((2 * p - r : ℕ)) = ⨆ (a : Fin (p + 1)) (b : Fin (p + 1)) (_ : a.val + b.val = r),
        wedgeV p a * wedgeVbar p b ∧
      ∀ a b, wedgeV p a * wedgeVbar p b = fockSpan (bidegFamily p (p - a) (p - b)) := sorry

/-- **[BDeSELS14, Lemma 14], p. 32**: `f†_{2p}f†_{2p−2} ⋯ f†_{2a+2} I` has the `𝔰𝔩_p`-weight
`(1ᵃ, 0^{p−a−1})`, `a < p`, and `f†₁f†₃ ⋯ f†_{2(p−b)−1} I` the weight `(1^{p−b}, 0^{b−1})`,
`1 ≤ b ≤ p`. -/
theorem lemma_14 (j : Fin p) {a b : ℕ} (ha : a < p) (hb : 1 ≤ b) (hbp : b ≤ p) :
    slPCartan j (fockBasis (p + p) (evenSet p a)) =
        (if j.val < a then 1 else 0 : ℂ) • fockBasis (p + p) (evenSet p a) ∧
      slPCartan j (spinorVec p (p - b)) =
        (if j.val < p - b then 1 else 0 : ℂ) • spinorVec p (p - b) := sorry

/-- **[BDeSELS14, Lemma 14], p. 32**, given the hypothesis `SlHighestWeightTheory p`: `ΛᵃV`
(`a < p`) and `ΛᵇV̄` (`1 ≤ b ≤ p`) are irreducible `𝔰𝔩_p(ℂ)`-modules generated by the highest
weight vectors `f†_{2p}f†_{2p−2} ⋯ f†_{2a+2} I` and `f†₁f†₃ ⋯ f†_{2(p−b)−1} I`. -/
theorem lemma_14_module (H : SlHighestWeightTheory p) {a b : ℕ} (ha : a < p) (hb : 1 ≤ b)
    (hbp : b ≤ p) :
    (IsSlIrreducible p (wedgeV p a) ∧ wedgeV p a = slSpan p (fockBasis (p + p) (evenSet p a)) ∧
      IsSlHighestWeight p (fockBasis (p + p) (evenSet p a)) (fun j => if j.val < a then 1 else 0)) ∧
    (IsSlIrreducible p (wedgeVbar p b) ∧ wedgeVbar p b = slSpan p (spinorVec p (p - b)) ∧
      IsSlHighestWeight p (spinorVec p (p - b)) (fun j => if j.val < p - b then 1 else 0)) := sorry

/-- **[BDeSELS14, Lemma 14 (ii)], p. 32, as printed** fails: the printed `f†₁f†₃ ⋯ f†_{2(p−b)+1} I`
does not have the weight `(1^{p−b}, 0^{b−1})` (`p = b = 2`). -/
theorem lemma_14_ii_printed :
    ¬ ∀ p b : ℕ, 1 ≤ b → b ≤ p → ∀ j : Fin p, slPCartan j (spinorVec p (p - b + 1)) =
      (if j.val < p - b then 1 else 0 : ℂ) • spinorVec p (p - b + 1) := sorry

/-- **[BDeSELS14, Lemma 15], p. 33**: `α = f†_{2p} ⋯ f†_{2a+2}f†₁f†₃ ⋯ f†_{2(p−b)−1} I` has the
`𝔰𝔩_p`-weight `(1ᵃ, 0^{p−a−1}) + (1^{p−b}, 0^{b−1})` and is killed by the positive root vectors of
`𝔰𝔩_p(ℂ)`. -/
theorem lemma_15 {a b : ℕ} (ha : a < p) (hb : 1 ≤ b) (hbp : b ≤ p) :
    (∀ j : Fin p, slPCartan j (cartanVec p a b) =
      ((if j.val < a then 1 else 0) + (if j.val < p - b then 1 else 0) : ℂ) • cartanVec p a b) ∧
    ∀ j k : Fin p, j < k → (𝔚).spRootDiff j k (cartanVec p a b) = 0 := sorry

/-- **[BDeSELS14, Lemma 15], p. 33**, given the hypothesis `SlHighestWeightTheory p`: the Cartan
product `ΛᵃV ⊠ ΛᵇV̄`, the `𝔰𝔩_p(ℂ)`-module generated by `α` inside `ΛᵃV ⊗ ΛᵇV̄`, is irreducible
with highest weight the sum of those of `ΛᵃV` and `ΛᵇV̄`. -/
theorem lemma_15_module (H : SlHighestWeightTheory p) {a b : ℕ} (ha : a < p) (hb : 1 ≤ b)
    (hbp : b ≤ p) :
    IsSlIrreducible p (slSpan p (cartanVec p a b)) ∧
      IsSlHighestWeight p (cartanVec p a b)
        (fun j => (if j.val < a then 1 else 0) + (if j.val < p - b then 1 else 0)) ∧
      slSpan p (cartanVec p a b) ≤ wedgeV p a * wedgeVbar p b := sorry

/-- **[BDeSELS14, Lemma 16], pp. 33–34**: for `a + b = r ≤ p`, `α ∈ S^{2p−r} ∩ ker Q = S^{2p−r}_r`,
with the `𝔰𝔩_p(ℂ)`-module it generates. -/
theorem lemma_16 {a b : ℕ} (hab : a + b ≤ p) :
    cartanVec p a b ∈ (𝕊).S ((2 * p - (a + b) : ℕ)) ∧ (𝕊).Q (cartanVec p a b) = 0 ∧
      cartanVec p a b ∈ (𝕊).cell (a + b) (p - (a + b)) ∧
      slSpan p (cartanVec p a b) ≤ (𝕊).cell (a + b) (p - (a + b)) := sorry

/-- **[BDeSELS14, p. 34]**: `f†_{2p} ⋯ f†_{2r+2}f†₁f†₃ ⋯ f†_{2p−1} I` is a highest weight vector of
`𝔰𝔭_{2p}(ℂ)` of weight `(1ʳ, 0^{p−r})`. -/
theorem display_p34 (r : ℕ) : IsSpHighestWeight p (cartanVec p r 0) (spHighestWeight p r) := sorry

/-- **[BDeSELS14, Lemma 17], pp. 34–36**: Weyl's product for `(1ʳ, 0^{p−r})` is
`(2/r!)(2p + 1)(2p) ⋯ (2p + 3 − r)(p − r + 1) = C(2p, r) − C(2p, r − 2)`, `1 ≤ r ≤ p`. -/
theorem lemma_17 {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ p) :
    spWeylDim p (spHighestWeight p r) =
        2 / (r.factorial : ℚ) * ((2 * p + 1).descFactorial (r - 1) : ℕ) * ((p : ℚ) - r + 1) ∧
      spWeylDim p (spHighestWeight p r) =
        ((2 * p).choose r : ℚ) - (if 2 ≤ r then ((2 * p).choose (r - 2) : ℚ) else 0) := sorry

/-- **[BDeSELS14, Lemma 17], p. 34**, given the hypothesis: the `𝔰𝔭_{2p}(ℂ)`-module `M` generated by
`f†_{2p} ⋯ f†_{2r+2}f†₁f†₃ ⋯ f†_{2p−1} I` has `dim M = dim S^{2p−r}_r`, whence `M = S^{2p−r}_r`. -/
theorem lemma_17_module (H : SpHighestWeightTheory p) {r : ℕ} (hr : r ≤ p) :
    finrank ℂ (spSpan p (cartanVec p r 0)) = finrank ℂ ((𝕊).cell r (p - r)) ∧
      spSpan p (cartanVec p r 0) = (𝕊).cell r (p - r) := sorry

/-- **[BDeSELS14, Lemma 18], p. 36**, given the hypothesis: every `S^{2p−r}_{r−2j}` is an irreducible
`𝔰𝔭_{2p}(ℂ)`-module. -/
theorem lemma_18 (H : SpHighestWeightTheory p) {r j : ℕ} (hr : r ≤ p) (hj : j ≤ r / 2) :
    IsSpIrreducible p ((𝕊).cell (r - 2 * j) (p - r + j)) := sorry

end Spinor

/-! ## §5: Euclidean, Hermitean and quaternionic Clifford analysis -/

/-- **[BDeSELS14, p. 36]**: `X| = 𝕀[X] = ∑ₖ (−yₖ e_{2k−1} + xₖ e_{2k})` and
`∂| = 𝕀[∂] = ∑ₖ (−∂_{yₖ} e_{2k−1} + ∂_{xₖ} e_{2k})`. -/
theorem display_p36 {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ} (S : DiracWeylSystem R (n + n)) :
    (S.twistPos (twistI n) = ∑ k, (-(S.G (Fin.castAdd n k) * S.X (Fin.natAdd n k)) +
        S.G (Fin.natAdd n k) * S.X (Fin.castAdd n k)) ∧
      S.twistPos (twistI n) = -S.twistedPos) ∧
    (S.twistDirac (twistI n) = ∑ k, (-(S.G (Fin.castAdd n k) * S.D (Fin.natAdd n k)) +
        S.G (Fin.natAdd n k) * S.D (Fin.castAdd n k)) ∧
      S.twistDirac (twistI n) = -S.twistedDirac) := sorry

/-- **[BDeSELS14, (13) ⇔ (14)], p. 37**: `∂F = 0 = ∂|F` iff `∂_z F = 0 = ∂_z† F`. -/
theorem display_13_14 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] (F : V) :
    S.dirac • F = 0 ∧ S.twistDirac (twistI n) • F = 0 ↔
      S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 := sorry

/-- **[BDeSELS14, p. 37]**: `∂_z` raises and `∂_z†` lowers the spinor degree by one; on one degree
monogenic and Hermitean monogenic coincide. -/
theorem display_p37 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] {F : V} {r : ℂ} (h : S.spinEuler • F = r • F) :
    S.spinEuler • (S.hDirac • F) = (r + 1) • (S.hDirac • F) ∧
      S.spinEuler • (S.hDiracDagger • F) = (r - 1) • (S.hDiracDagger • F) ∧
      (S.dirac • F = 0 ↔ S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0) := sorry

/-- **[BDeSELS14, Proposition 12], p. 38**: `F = ∑ Fʳ`, `Fʳ` of spinor degree `r`, is Hermitean
monogenic iff every `Fʳ` is monogenic. -/
theorem proposition_12 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] {F : ℕ → V}
    (hβ : ∀ r ∈ range (n + 1), S.spinEuler • F r = (r : ℂ) • F r) :
    S.hDirac • ∑ r ∈ range (n + 1), F r = 0 ∧ S.hDiracDagger • ∑ r ∈ range (n + 1), F r = 0 ↔
      ∀ r ∈ range (n + 1), S.dirac • F r = 0 := sorry

/-- **[BDeSELS14, p. 38]**: `𝕁[𝔣_{2j−1}] = −𝔣†_{2j}`, `𝕁[𝔣_{2j}] = 𝔣†_{2j−1}`,
`𝕁[𝔣†_{2j−1}] = −𝔣_{2j}`, `𝕁[𝔣†_{2j}] = 𝔣_{2j−1}`, and `∂_z^J`, `∂_z^{†J}` in the Witt basis. -/
theorem display_p38 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
    (S : DiracWeylSystem R (p + p + (p + p))) (j : Fin p) :
    (S.twistWitt (twistJ p) (Fin.castAdd p j) = -S.wittDagger (Fin.natAdd p j) ∧
      S.twistWitt (twistJ p) (Fin.natAdd p j) = S.wittDagger (Fin.castAdd p j) ∧
      S.twistWittDagger (twistJ p) (Fin.castAdd p j) = -S.witt (Fin.natAdd p j) ∧
      S.twistWittDagger (twistJ p) (Fin.natAdd p j) = S.witt (Fin.castAdd p j)) ∧
    S.twistHDirac (twistJ p) = ∑ j, (S.witt (Fin.castAdd p j) * S.dz (Fin.natAdd p j) -
      S.witt (Fin.natAdd p j) * S.dz (Fin.castAdd p j)) ∧
    S.twistHDiracDagger (twistJ p) = ∑ j, (S.wittDagger (Fin.castAdd p j) * S.dzc (Fin.natAdd p j) -
      S.wittDagger (Fin.natAdd p j) * S.dzc (Fin.castAdd p j)) := sorry

/-- **[BDeSELS14, pp. 38–39]**: `∂_z = ¼(1 + i𝕀)[∂]`, `∂_z† = −¼(1 − i𝕀)[∂]`,
`∂_z^J = ¼(𝕁 + i𝕂)[∂]`, `∂_z^{†J} = −¼(𝕁 − i𝕂)[∂]`, and conversely `∂ = 2(∂_z − ∂_z†)`,
`i𝕀[∂] = 2(∂_z + ∂_z†)`, `𝕁[∂] = 2(∂_z^J − ∂_z^{†J})`, `i𝕂[∂] = 2(∂_z^J + ∂_z^{†J})`, in the
library's signs (the four Hermitean operators negated). -/
theorem display_p38_39 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
    (S : DiracWeylSystem R (p + p + (p + p))) :
    (S.hDirac = (-(1 / 4 : ℂ)) • (S.dirac + Complex.I • S.twistDirac (twistI (p + p))) ∧
      S.hDiracDagger = (1 / 4 : ℂ) • (S.dirac - Complex.I • S.twistDirac (twistI (p + p))) ∧
      S.twistHDirac (twistJ p) =
        (-(1 / 4 : ℂ)) • (S.twistDirac (twistJ p) + Complex.I • S.twistDirac (twistK p)) ∧
      S.twistHDiracDagger (twistJ p) =
        (1 / 4 : ℂ) • (S.twistDirac (twistJ p) - Complex.I • S.twistDirac (twistK p))) ∧
    (S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
      Complex.I • S.twistDirac (twistI (p + p)) = (-2 : ℂ) • (S.hDirac + S.hDiracDagger) ∧
      S.twistDirac (twistJ p) =
        (2 : ℂ) • (S.twistHDiracDagger (twistJ p) - S.twistHDirac (twistJ p)) ∧
      Complex.I • S.twistDirac (twistK p) =
        (-2 : ℂ) • (S.twistHDirac (twistJ p) + S.twistHDiracDagger (twistJ p))) := sorry

/-- **[BDeSELS14, Definition 2 and (15)], p. 38**: `F` is quaternionic monogenic iff
`∂F = 𝕀[∂]F = 𝕁[∂]F = 𝕂[∂]F = 0`. -/
theorem definition_2 {R : Type*} [Ring R] [Algebra ℝ R] {p : ℕ}
    (S : DiracWeylSystem R (p + p + (p + p))) {V : Type*} [AddCommGroup V] [Module R V] (F : V) :
    S.IsQuaternionicMonogenic F ↔ S.dirac • F = 0 ∧ S.twistDirac (twistI (p + p)) • F = 0 ∧
      S.twistDirac (twistJ p) • F = 0 ∧ S.twistDirac (twistK p) • F = 0 := sorry

/-- **[BDeSELS14, Proposition 13], p. 39**: `F` is quaternionic monogenic iff
`∂_z F = ∂_z† F = ∂_z^J F = ∂_z^{†J} F = 0`. -/
theorem proposition_13 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
    (S : DiracWeylSystem R (p + p + (p + p))) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module R V] [IsScalarTower ℂ R V] (F : V) :
    S.IsQuaternionicMonogenic F ↔ S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 ∧
      S.twistHDirac (twistJ p) • F = 0 ∧ S.twistHDiracDagger (twistJ p) • F = 0 := sorry

/-- **[BDeSELS14, Proposition 14], p. 39**: `∂_z`, `∂_z†`, `∂_z^J`, `∂_z^{†J}` commute with the
L-action of the spin elements whose rotations commute with `𝕀_{4p}` and `𝕁_{4p}` (`Sp(p)`). -/
theorem proposition_14 {p : ℕ} (s : spinGroup (euclideanQuadraticForm (p + p + (p + p))))
    (hI : (Matrix.of (spinMatrix s)).transpose * twistI (p + p) =
      twistI (p + p) * (Matrix.of (spinMatrix s)).transpose)
    (hJ : (Matrix.of (spinMatrix s)).transpose * twistJ p =
      twistJ p * (Matrix.of (spinMatrix s)).transpose) :
    (smoothDiracWeylC (p + p + (p + p))).hDirac * smoothSpinL s =
        smoothSpinL s * (smoothDiracWeylC (p + p + (p + p))).hDirac ∧
      (smoothDiracWeylC (p + p + (p + p))).hDiracDagger * smoothSpinL s =
        smoothSpinL s * (smoothDiracWeylC (p + p + (p + p))).hDiracDagger ∧
      (smoothDiracWeylC (p + p + (p + p))).twistHDirac (twistJ p) * smoothSpinL s =
        smoothSpinL s * (smoothDiracWeylC (p + p + (p + p))).twistHDirac (twistJ p) ∧
      (smoothDiracWeylC (p + p + (p + p))).twistHDiracDagger (twistJ p) * smoothSpinL s =
        smoothSpinL s * (smoothDiracWeylC (p + p + (p + p))).twistHDiracDagger (twistJ p) := sorry

end CliffordAnalysis.Comparator.BDeSELS14
